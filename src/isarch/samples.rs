//! solve-state 的样本配置与终态适配；算法由 isla-lib 两种模式共用。
use super::target::Target;
use isla_lib::bitvector::BV;
use isla_lib::config::{MergeEnumerationConfig, MergeEnumerationMode, SampleOutputConfig, SampleOutputFormat};
use isla_lib::error::ExecError;
use isla_lib::executor::samples::outputs::{minimum_streaming_bytes, SampleOutputs};
use isla_lib::executor::samples::{Sample, SampleChecker, SamplePath};
use isla_lib::executor::LocalFrame;
use isla_lib::ir::{SharedState, Val};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{sample_witness_seed, smtlib::Exp, Config, Context, Event, Model, Solver};
use isla_lib::source_loc::SourceLoc;
use std::collections::BTreeMap;
use std::path::PathBuf;

/// 入口合成向量寄存器。`struct_field` 为 `Some(name)` 时按 Sail 单字段结构体向量元素写出。
pub struct ReplayVector {
    pub struct_field: Option<&'static str>,
    pub values: Vec<Exp<isla_lib::smt::Sym>>,
}

/// 同一求解模型中确定的附加安装槽。按地址合并，不能覆盖已有的前态或已提交写。
#[derive(Default)]
pub struct ReplayPlan {
    pub slots: Vec<(Exp<isla_lib::smt::Sym>, Exp<isla_lib::smt::Sym>, Exp<isla_lib::smt::Sym>)>,
    pub vectors: BTreeMap<String, ReplayVector>,
}

impl ReplayPlan {
    pub(crate) fn words<B: BV>(&self, model: &mut Model<B>) -> Result<Vec<(u64, u64)>, ExecError> {
        let mut words = BTreeMap::new();
        for (active, address, value) in &self.slots {
            if matches!(model.get_exp(active)?.unwrap_exp(), Exp::Bool(true)) {
                let mut number = |e| -> Result<u64, ExecError> {
                    let Exp::Bits64(v) = model.get_exp(e)?.unwrap_exp() else { panic!("安装槽必须是位向量") };
                    Ok(v.lower_u64())
                };
                let (a, v) = (number(address)?, number(value)?);
                if let Some(previous) = words.insert(a, v) {
                    assert_eq!(previous, v, "同一安装槽有不同初值");
                }
            }
        }
        Ok(words.into_iter().collect())
    }

    pub(crate) fn concretize<B: BV>(&self, sample: &mut Sample, model: &mut Model<B>) -> Result<(), ExecError> {
        use isla_lib::executor::samples::MemoryCell;
        if self.vectors.is_empty() && self.slots.is_empty() {
            return Ok(());
        }
        model.set_complete_model(true);
        for (name, vector_spec) in &self.vectors {
            let mut vector = Vec::new();
            for value in &vector_spec.values {
                let Exp::Bits64(v) = model.get_exp(value)?.unwrap_exp() else {
                    panic!("入口向量元素必须是位向量")
                };
                let bits = serde_json::json!({"bits":format!("{:0width$b}",v.lower_u64(),width=v.len() as usize)});
                vector.push(match vector_spec.struct_field {
                    Some(field) => serde_json::json!({"struct": { field: bits }}),
                    None => bits,
                });
            }
            let reg = serde_json::json!({"vector":vector});
            assert!(sample.pre_registers.insert(name.clone(), reg).is_none());
        }
        let words = self.words(model)?;
        if words.is_empty() {
            return Ok(());
        }
        for (address, value) in words {
            for (offset, b) in value.to_le_bytes().into_iter().enumerate() {
                let a = address + offset as u64;
                let byte = MemoryCell { address: a, value: Some(b), bytes: 1 };
                match sample.pre_memory.iter_mut().find(|c| c.address == a) {
                    Some(cell) => assert_eq!(*cell.value.get_or_insert(b), b, "回放初值与路径读值不一致"),
                    None => sample.pre_memory.push(byte.clone()),
                }
                if !sample.post_memory.iter().any(|c| c.address == a) {
                    sample.post_memory.push(byte);
                }
            }
        }
        sample.pre_memory.sort_by_key(|c| c.address);
        sample.post_memory.sort_by_key(|c| c.address);
        Ok(())
    }
}

/// 链的具体部分与符号部分共用一个安装入口。
#[derive(Default)]
pub struct ReplayContext<'a> {
    pub prefix: Option<&'a Sample>,
    pub suffix: Option<&'a Sample>,
}

#[derive(Default)]
pub struct SampleOptions {
    pub witness_randomization_seed: Option<u64>,
    pub filter_model_exceptions: Vec<String>,
    pub path_cache: super::path_cache::Options,
    pub fuzz: Option<super::fuzz::Options>,
    pub check: Option<PathBuf>,
    pub limit: Option<usize>,
    pub report: Option<PathBuf>,
    pub judge: Option<PathBuf>,
    pub resident: Option<PathBuf>,
    pub resident_out: Option<PathBuf>,
    pub resident_fast: bool,
    pub resident_batch_size: Option<usize>,
}

impl SampleOptions {
    pub fn validate(&self) -> Result<(), String> {
        if self.resident_batch_size == Some(0) {
            return Err("judge resident 批大小必须大于零".into());
        }
        if self.resident_batch_size.is_some() && (self.resident.is_none() || self.resident_fast) {
            return Err("judge resident 批大小仅适用于普通 --judge-resident".into());
        }
        if self.filter_model_exceptions.iter().any(|name| name.trim().is_empty() || name != name.trim()) {
            return Err("异常过滤必须使用非空构造子名称，且不得有首尾空格".into());
        }
        if self.path_cache.dag_only
            && (self.path_cache.write.is_none()
                || self.fuzz.is_some()
                || self.check.is_some()
                || self.resident.is_some())
        {
            return Err("--path-cache-only 只支持独立缓存写出；请读回缓存后导出或认证".into());
        }
        if self.path_cache.write.is_some() && self.resident.is_some() {
            return Err("缓存写出不能与常驻 judge 同时运行".into());
        }
        if self.resident_fast && self.resident.is_none() {
            return Err("--judge-resident-fast 需要 --judge-resident".into());
        }
        if self.resident.is_some() != self.resident_out.is_some() {
            return Err("--judge-resident 与 --judge-resident-out 必须同时指定".into());
        }
        if let Some(input) = &self.resident {
            if self.resident_out.as_ref() == Some(input) || self.check.is_some() || self.judge.is_some() {
                return Err("常驻 judge 必须使用独立输入输出，且不得与 J1 同时运行".into());
            }
        }
        if self.check.is_none() && (self.limit.is_some() || self.report.is_some()) {
            return Err("--check-samples-limit/--check-samples-report 需要 --check-samples".into());
        }
        if self.check.is_none() && self.judge.is_some() {
            return Err("--check-samples-judge 需要 --check-samples".into());
        }
        if self.limit == Some(0) {
            return Err("--check-samples-limit 必须大于零".into());
        }
        if let Some(path) = &self.check {
            if self.report.as_ref() == Some(path) {
                return Err("检查报告不得覆盖样本输入".into());
            }
        }
        if let Some(judge) = &self.judge {
            if self.check.as_ref() == Some(judge) || self.report.as_ref() == Some(judge) {
                return Err("judge 输出不得覆盖样本输入或检查报告".into());
            }
        }
        Ok(())
    }
}

pub struct SampleSession {
    pub witness_randomization_seed: Option<u64>,
    pub filter_model_exceptions: Vec<String>,
    pub path_cache: super::path_cache::Options,
    pub fuzz: Option<super::fuzz::Session>,
    pub writer: Option<SampleOutputs>,
    pub checker: Option<SampleChecker>,
    pub resident: Option<SampleChecker>,
    pub retain_solutions: bool,
    pub resident_fast: bool,
    pub resident_batch_size: Option<usize>,
}
impl SampleSession {
    pub fn new(options: &SampleOptions, enumeration: Option<&MergeEnumerationConfig>) -> Result<Self, String> {
        options.validate()?;
        let counting = enumeration.is_some_and(|config| config.enabled && config.mode != MergeEnumerationMode::Samples);
        let outputs = enumeration.map_or(&[][..], |config| config.outputs.as_slice());
        let mut configured = if counting { Vec::new() } else { outputs.to_vec() };
        if let Some(path) = std::env::var_os("ISLA_EXPORT_SAMPLES").filter(|_| !counting) {
            let path = PathBuf::from(path);
            if configured.iter().any(|output| output.format == SampleOutputFormat::V1Jsonl || output.path == path) {
                return Err("ISLA_EXPORT_SAMPLES 不得与 TOML 输出路径或 v1_jsonl 后端重复".into());
            }
            configured.push(SampleOutputConfig { format: SampleOutputFormat::V1Jsonl, path });
        }
        if options.path_cache.dag_only && !configured.is_empty() {
            return Err("--path-cache-only 不同时导出样本；请读回缓存后枚举".into());
        }
        if options.check.as_ref().is_some_and(|input| configured.iter().any(|output| &output.path == input)) {
            return Err("样本输出不得覆盖检查输入".into());
        }
        if options.report.as_ref().is_some_and(|report| configured.iter().any(|output| &output.path == report)) {
            return Err("检查报告不得覆盖样本输出".into());
        }
        if options.judge.as_ref().is_some_and(|judge| configured.iter().any(|output| &output.path == judge)) {
            return Err("judge 输出不得覆盖样本输出".into());
        }
        for path in [&options.resident, &options.resident_out].into_iter().flatten() {
            if configured.iter().any(|output| &output.path == path) {
                return Err("常驻 judge 输入输出不得与样本输出重叠".into());
            }
        }
        let resident = options
            .resident
            .as_ref()
            .map(|path| {
                SampleChecker::load_judge_inputs(path)?.with_judge_output(options.resident_out.as_ref().unwrap())
            })
            .transpose()?;
        let checker = options
            .check
            .as_ref()
            .map(|path| {
                let checker = SampleChecker::load(path, options.limit)?;
                match &options.judge {
                    Some(judge) => checker.with_judge_output(judge),
                    None => Ok(checker),
                }
            })
            .transpose()?;
        let limit = enumeration.and_then(|config| config.max_output_bytes);
        if let Some(limit) = limit {
            let minimum = minimum_streaming_bytes();
            if limit < minimum {
                return Err(format!("max_output_bytes 至少为 {minimum} 字节，必须容纳文件头、空汇总和正常结束标记"));
            }
        }
        let streaming = configured.len() == 1 && enumeration.is_some_and(MergeEnumerationConfig::streams_binary);
        if limit.is_some() && !counting && !streaming {
            return Err("max_output_bytes 要求只启用一个 binary 后端且 sample_stride=1".into());
        }
        let writer = (!configured.is_empty()).then(|| {
            if streaming {
                SampleOutputs::open_streaming(&configured[0].path, limit)
            } else {
                SampleOutputs::open(&configured)
            }
        });
        Ok(Self {
            witness_randomization_seed: options.witness_randomization_seed,
            filter_model_exceptions: options.filter_model_exceptions.clone(),
            path_cache: options.path_cache.clone(),
            fuzz: options.fuzz.as_ref().map(super::fuzz::Session::new).transpose()?,
            writer,
            checker,
            resident,
            retain_solutions: outputs.is_empty(),
            resident_fast: options.resident_fast,
            resident_batch_size: options.resident_batch_size,
        })
    }
    pub fn enabled(&self) -> bool {
        self.path_cache.enabled()
            || self.fuzz.is_some()
            || self.writer.is_some()
            || self.checker.is_some()
            || self.resident.is_some()
    }
    pub fn finish(&self, options: &SampleOptions, completed: bool) {
        if let Some(writer) = &self.writer {
            writer.finish();
        }
        if let Some(checker) = &self.checker {
            let mut report = checker.report();
            report["completed"] = serde_json::json!(completed);
            let text = serde_json::to_string_pretty(&report).expect("报告序列化失败");
            if let Some(path) = &options.report {
                std::fs::write(path, &text).expect("写入样本报告失败");
            }
            eprintln!("[SAMPLE_CHECK_REPORT] {}", serde_json::to_string(&report).unwrap());
        }
    }
}

pub(crate) fn retirement<B: BV>(
    result: &Val<B>,
    shared: &SharedState<B>,
    isa: &dyn super::isa::Isa,
    solver: &mut Solver<B>,
) -> Result<Exp<isla_lib::smt::Sym>, ExecError> {
    use isla_lib::{executor::program_control, zencode};
    let accepts = |name| isa.outcome_ctor_can_retire(&zencode::decode(shared.symtab.to_str(name)));
    let mut pending = vec![(result, false)];
    let mut values = Vec::new();
    while let Some((value, finish)) = pending.pop() {
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        let condition = match value {
            Val::Unit => Exp::Bool(true),
            Val::Bool(b) => Exp::Bool(*b),
            Val::Symbolic(s) if solver.is_bool(*s) => Exp::Var(*s),
            Val::Ctor(name, _) => Exp::Bool(accepts(*name)),
            Val::Guarded(_, arms) if !finish => {
                pending.extend([(value, true), (&arms.1, false), (&arms.0, false)]);
                continue;
            }
            Val::Guarded(g, _) => {
                let no = values.pop().unwrap();
                let yes = values.pop().unwrap();
                let condition = Exp::Ite(Box::new(Exp::Var(*g)), Box::new(yes), Box::new(no)).eval();
                match condition {
                    Exp::Bool(_) | Exp::Var(_) => condition,
                    _ => Exp::Var(solver.define_const(condition, SourceLoc::unknown())),
                }
            }
            Val::SymbolicCtor(tag, choices) => {
                let mut any = Exp::Bool(false);
                for name in choices.keys() {
                    if program_control::stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    if accepts(*name) {
                        any = Exp::Or(
                            Box::new(any),
                            Box::new(Exp::Eq(Box::new(Exp::Var(*tag)), Box::new(name.to_smt()))),
                        );
                    }
                }
                any.eval()
            }
            _ => Exp::Bool(false),
        };
        values.push(condition);
    }
    Ok(values.pop().unwrap())
}

/// 从真实完成检查点导出，现场帧和缓存使用同一守卫枚举器。
/// 具体样本的生成器独占此求解器，驻留检查点保留模型自身的所有位置约束。
pub(super) fn bind_payload<B: BV>(path: &SamplePath<B>, target: &dyn Target<B>, solver: &mut Solver<B>) {
    if let Some(entry) = target.instruction_entry_registers() {
        if let (Some(pc), Some(Val::Symbolic(symbol))) = (entry.payload_addr, path.pre.get(entry.pc)) {
            let width = solver.length(*symbol).expect("入口地址必须为位向量");
            solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(*symbol), isla_lib::smt::smtlib::bits64(pc, width));
        }
    }
}

pub(super) fn bind_export<B: BV>(
    path: &SamplePath<B>,
    target: &dyn Target<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) -> Result<Option<ReplayPlan>, ExecError> {
    bind_payload(path, target, solver);
    let replay = target.bind_replay(&[path], Default::default(), shared, solver)?;
    Ok(solver.check_sat(SourceLoc::unknown()).is_sat()?.then_some(replay))
}

pub(super) fn idle_preference<B: BV>(
    path: &SamplePath<B>,
    target: &dyn Target<B>,
    shared: &SharedState<B>,
    solver: &Solver<B>,
) -> Option<Exp<isla_lib::smt::Sym>> {
    super::target::idle_register_preference(target.symbolic_csrs(), &shared.symtab, solver, |name| path.pre.get(name))
}

const MAX_SPARSE_CORE_ROUNDS: usize = 32;

/// 收集路径中去重后的非常量符号访存活跃守卫（少于 2 项时零开销跳过）；
/// 命中多条件访存路径时一并纳入回放安装槽的条件守卫，取反并单次 `declare_const` + `assert_batch` 为原子布尔符号。
pub(super) fn sparse_memory_preferences<B: BV>(
    paths: &[&SamplePath<B>],
    replay: &ReplayPlan,
    solver: &mut Solver<B>,
) -> Result<Vec<Exp<isla_lib::smt::Sym>>, ExecError> {
    let info = SourceLoc::unknown();
    let mut guards = Vec::new();
    for path in paths {
        for (index, event) in path.memory.iter().enumerate() {
            isla_lib::smt::check_interruptible_query()?;
            let (count, mut active) = match event {
                Event::ReadMem { bytes, tag_value, .. } => {
                    ((*bytes).max(u32::from(tag_value.is_some())), Exp::Bool(true))
                }
                Event::WriteMem { bytes, value, opts, tag_value, .. } => (
                    (*bytes).max(u32::from(tag_value.is_some())),
                    if opts.is_exclusive() { Exp::Var(*value) } else { Exp::Bool(true) },
                ),
                _ => continue,
            };
            if count == 0 {
                continue;
            }
            if let Some(guard) = path.memory_guards.get(&index) {
                active = Exp::And(Box::new(guard.clone()), Box::new(active));
            }
            let active = active.eval();
            if !matches!(active, Exp::Bool(_)) && !guards.contains(&active) {
                guards.push(active);
            }
        }
    }
    if guards.len() < 2 {
        return Ok(Vec::new());
    }
    for (active, _, _) in &replay.slots {
        let active = active.clone().eval();
        if !matches!(active, Exp::Bool(_)) && !guards.contains(&active) {
            guards.push(active);
        }
    }
    let mut prefs = Vec::with_capacity(guards.len());
    let mut equalities = Vec::new();
    for guard in guards {
        isla_lib::smt::check_interruptible_query()?;
        let neg = match Exp::Not(Box::new(guard)).eval() {
            simple @ (Exp::Var(_) | Exp::Bool(_)) => simple,
            complex => {
                let sym = solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, info);
                equalities.push(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(complex)));
                Exp::Var(sym)
            }
        };
        if !matches!(neg, Exp::Bool(_)) && !prefs.contains(&neg) {
            prefs.push(neg);
        }
    }
    if !equalities.is_empty() {
        solver.assert_batch(equalities)?;
    }
    Ok(prefs)
}

/// 为 `try_witness_preferences_core` 切出独立子预算（`remaining / 4`），
/// 保证即使软偏好 UNSAT-core 收缩耗时偏长，也至少保留 75% 的臂预算给裸 `check_sat_for_witness`。
pub(super) fn sparse_pref_subbudget(remaining: std::time::Duration) -> std::time::Duration {
    remaining / 4
}

pub(super) struct SparseSatResult {
    pub sat: bool,
    pub pref_interrupted: bool,
}

/// 优先利用 `try_witness_preferences_core` 在独立子预算（`remaining / 4`）内抑制非必要条件访存分支，
/// 非常量访存守卫少于 2 项时零开销退化为裸 `check_sat_for_witness(idle)`；
/// 子预算到期（且未触发全局停止）时安全回退裸求解，严禁吞掉取消信号或内部错误。
pub(super) fn check_sat_with_sparse_preference<B: BV>(
    solver: &mut Solver<B>,
    idle: &Option<Exp<isla_lib::smt::Sym>>,
    sparse_mem_prefs: &[Exp<isla_lib::smt::Sym>],
    arm_deadline: Option<std::time::Instant>,
) -> Result<bool, ExecError> {
    check_sat_with_sparse_preference_checked(solver, idle, sparse_mem_prefs, arm_deadline).map(|res| res.sat)
}

/// 与 `check_sat_with_sparse_preference` 等价，同时返回软偏好阶段是否发生子预算超时或未决，
/// 供缓存求解器复用方严格执行防污染驱逐。
pub(super) fn check_sat_with_sparse_preference_checked<B: BV>(
    solver: &mut Solver<B>,
    idle: &Option<Exp<isla_lib::smt::Sym>>,
    sparse_mem_prefs: &[Exp<isla_lib::smt::Sym>],
    arm_deadline: Option<std::time::Instant>,
) -> Result<SparseSatResult, ExecError> {
    let mut pref_interrupted = false;
    if !sparse_mem_prefs.is_empty() {
        let now = std::time::Instant::now();
        let outcome = match arm_deadline {
            Some(d) => {
                let sub_budget = sparse_pref_subbudget(d.saturating_duration_since(now));
                if !sub_budget.is_zero() {
                    // `with_interruptible_query_until` 仅在子时限到期且 `!program_control::stopping()` 时
                    // 将子超时映射为 `Ok(None)`，取消信号与内部错误均原样向上传播。
                    isla_lib::smt::with_interruptible_query_until(now + sub_budget, || {
                        solver
                            .try_witness_preferences_core(sparse_mem_prefs, idle.as_ref(), MAX_SPARSE_CORE_ROUNDS)
                            .map(Some)
                    })?
                } else {
                    None
                }
            }
            None => {
                Some(solver.try_witness_preferences_core(sparse_mem_prefs, idle.as_ref(), MAX_SPARSE_CORE_ROUNDS)?)
            }
        };
        match outcome {
            Some(isla_lib::smt::WitnessPreferenceOutcome::Sat) => {
                return Ok(SparseSatResult { sat: true, pref_interrupted: false });
            }
            Some(isla_lib::smt::WitnessPreferenceOutcome::BaseUnsat) => {
                return Ok(SparseSatResult { sat: false, pref_interrupted: false });
            }
            Some(isla_lib::smt::WitnessPreferenceOutcome::Inconclusive) | None => {
                pref_interrupted = true;
            }
        }
    }
    let sat = solver.check_sat_for_witness(idle.clone())?;
    Ok(SparseSatResult { sat, pref_interrupted })
}

pub enum CachedExport {
    NotEnumerated,
    SlotUnsat,
    Enumerated(serde_json::Value),
}

pub fn export_cached_path<B: BV>(
    path: &super::resident::ResidentPath<B>,
    solver: &mut Solver<B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    limits: &isla_lib::executor::ExecutionOptions,
    writer: Option<&SampleOutputs>,
    checker: Option<&SampleChecker>,
    witness_seed: Option<u64>,
) -> Result<CachedExport, ExecError> {
    use isla_lib::executor::{MergeEnumeration, TaskState};
    if let Some(checker) = checker {
        checker.check_path_with_installation(
            &path.path,
            solver,
            shared,
            path.signature,
            &path.records,
            |sample, model| {
                sample.isa_state = isa_state(target, sample, model, shared)?;
                Ok(())
            },
            |input, judged| {
                if let Some(isa) = target.sample_isa() {
                    isa.restore_replay_inputs(input, judged)
                }
            },
        )?;
    }
    let Some(writer) = writer else { return Ok(CachedExport::NotEnumerated) };
    let Some(replay) = bind_export(&path.path, target, shared, solver)? else { return Ok(CachedExport::SlotUnsat) };
    let output_path = writer.start_path(path.signature);
    let complete = |class, metadata: &serde_json::Value| {
        writer.finish_class(output_path, Some(class), metadata);
        Ok(())
    };
    let state = TaskState::new().with_execution_options(limits.clone());
    let preference = idle_preference(&path.path, target, shared, solver);
    let enumeration = MergeEnumeration {
        records: &path.records,
        pure_definitions: &path.pure_definitions,
        signature: path.signature,
    }
    .enumerate_merges_with_preference(
        solver,
        &state,
        shared,
        &path.path.result,
        &|class, solution, slices, truncated, model| {
            if let Some(reason) = writer.stop_reason() {
                return Err(ExecError::SampleOutputStopped(reason));
            }
            let mut sample = path.path.materialize(model, shared, "merge", path.signature, Some(class))?;
            replay.concretize(&mut sample, model)?;
            sample.clause_id.clone_from(&path.clause_id);
            sample.isa_state = isa_state(target, &sample, model, shared)?;
            sample.truncated = truncated;
            if !writer.append(output_path, solution, slices, sample) {
                return Err(ExecError::SampleOutputStopped(writer.stop_reason().unwrap()));
            }
            Ok(())
        },
        if writer.grouped() { Some(&complete) } else { None },
        false,
        witness_seed,
        preference.as_ref(),
    )?;
    // 关闭枚举时只输出每条缓存路径的一个模型。judge 已使用上方的原路径约束。
    if enumeration.is_none() && writer.stop_reason().is_none() {
        let Some(mut sample) =
            concretize_path_sample(&path.path, solver, shared, target, "merge", path.signature, witness_seed, &replay)?
        else {
            writer.finish_path(output_path, false);
            return Ok(CachedExport::SlotUnsat);
        };
        sample.clause_id.clone_from(&path.clause_id);
        let accepted = writer.append(output_path, 0, &[], sample);
        if writer.grouped() && accepted {
            writer.finish_class(
                output_path,
                None,
                &serde_json::json!({"solution_count":1,"guard_assignment":{},"tested_slices":[],"truncated":false}),
            );
        }
    }
    writer
        .finish_path(output_path, enumeration.as_ref().is_some_and(|value| value["path_truncated"].as_bool().unwrap()));
    Ok(enumeration.map_or(CachedExport::NotEnumerated, CachedExport::Enumerated))
}

/// 未枚举时，现场终态和缓存路径都只具体化一个代表。
pub(super) fn concretize_path_sample<B: BV>(
    path: &SamplePath<B>,
    solver: &mut Solver<B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    mode: &str,
    signature: u64,
    witness_seed: Option<u64>,
    replay: &ReplayPlan,
) -> Result<Option<Sample>, ExecError> {
    let preference = idle_preference(path, target, shared, solver);
    let isolate = preference.is_some();
    let concretize = |solver: &mut Solver<B>, seed| {
        if !solver.check_sat_for_witness(preference)? {
            return Ok(None);
        }
        if let Some(seed) = seed {
            solver.fill_unassigned_witness(seed)?;
        }
        let mut model = Model::new(solver);
        let mut sample = path.materialize(&mut model, shared, mode, signature, None)?;
        replay.concretize(&mut sample, &mut model)?;
        sample.isa_state = isa_state(target, &sample, &mut model, shared)?;
        Ok(Some(sample))
    };
    if let Some(seed) = witness_seed {
        let seed = sample_witness_seed(seed, signature, 0, 0);
        let config = Config::for_sample(true);
        let context = Context::new(config);
        let mut representative_solver = Solver::new_for_randomized_witness(&context, seed);
        for event in solver.trace().to_vec().into_iter().rev() {
            representative_solver.add_event(event.clone());
        }
        return concretize(&mut representative_solver, Some(seed));
    }
    // 现场求解器还会用于后续编码，成功的偏好也只保留到本次具体化结束。
    let tx = isolate.then(|| solver.start_transaction());
    let result = concretize(solver, None);
    if let Some(tx) = tx {
        solver.rollback_transaction(tx);
    }
    result
}

pub fn path<B: BV>(
    target: &dyn Target<B>,
    initial: &RegisterBindings<B>,
    frame: &LocalFrame<B>,
    entry_event_count: usize,
    shared: &SharedState<B>,
    instruction: &Val<B>,
    encoding: &Val<B>,
    result: &Val<B>,
    solver: &mut Solver<B>,
) -> SamplePath<B> {
    let mut pre: BTreeMap<_, _> = initial
        .iter()
        .filter_map(|(name, register)| {
            register
                .read_last_if_initialized()
                .map(|value| (isla_lib::zencode::decode(shared.symtab.to_str(*name)), value.clone()))
        })
        .collect();
    let entry = target.instruction_entry_registers();
    for (name, value) in target.pre_state().iter() {
        let name = isla_lib::zencode::decode(shared.symtab.to_str(*name));
        if entry.as_ref().is_some_and(|entry| name == entry.next_pc && pre.contains_key(&name)) {
            continue;
        }
        pre.insert(name, value.clone());
    }
    // 入口没有初始化的寄存器可能在执行途中首次读取。事件保存的是完整寄存器值，
    // 即使访问了字段也能补齐前态；写入之后的读取不得倒灌成输入。
    let trace = solver.trace().clone();
    let events: Vec<_> = trace.events_with_guards_rev().collect();
    assert!(entry_event_count <= events.len(), "执行迹必须保留入口事件边界");
    let mut written = std::collections::HashMap::new();
    for &(event, guard) in events.iter().rev().skip(entry_event_count) {
        let (name, value) = match event {
            Event::WriteReg(name, ..) => {
                let guard = guard.cloned().unwrap_or(Exp::Bool(true));
                written
                    .entry(*name)
                    .and_modify(|earlier: &mut Exp<_>| {
                        if guard == Exp::Bool(true) {
                            *earlier = Exp::Bool(true);
                        } else if *earlier != Exp::Bool(true) && *earlier != guard {
                            let previous = std::mem::replace(earlier, Exp::Bool(false));
                            *earlier = Exp::Or(Box::new(previous), Box::new(guard.clone()));
                        }
                    })
                    .or_insert(guard);
                continue;
            }
            Event::ReadReg(name, _, value) => (name, value),
            Event::AssumeReg(name, accessor, value) if accessor.is_empty() => (name, value),
            _ => continue,
        };
        let name_string = isla_lib::zencode::decode(shared.symtab.to_str(*name));
        if let std::collections::btree_map::Entry::Vacant(slot) = pre.entry(name_string) {
            let already_written = written.get(name).is_some_and(|condition| {
                let counterexample = Exp::And(
                    Box::new(guard.cloned().unwrap_or(Exp::Bool(true))),
                    Box::new(Exp::Not(Box::new(condition.clone()))),
                )
                .eval();
                solver.proves_infeasible(&counterexample, SourceLoc::unknown())
            });
            if !already_written {
                slot.insert(value.clone());
            }
        }
    }
    let memory: Vec<_> = events
        .into_iter()
        .rev()
        .map(|(event, _)| event)
        .filter(|event| event.is_memory_read_or_write())
        .cloned()
        .collect();
    let mut register_write_guards = BTreeMap::new();
    let post = frame
        .regs()
        .iter()
        .filter_map(|(name, register)| {
            let value = register.read_last_if_initialized()?;
            let decoded = isla_lib::zencode::decode(shared.symtab.to_str(*name));
            if let Some(guard) = written.remove(name) {
                register_write_guards.insert(decoded.clone(), guard);
            } else if pre.contains_key(&decoded) && !shared.untraced_registers.contains(name) {
                register_write_guards.insert(decoded.clone(), Exp::Bool(false));
            }
            Some((decoded, value.clone()))
        })
        .collect();
    pre.insert("$instruction".into(), instruction.clone());
    pre.insert("$encoding".into(), encoding.clone());
    // 注意（ATTENTION）：合并路径的内存读取为并集语义；需要精确内存读序列时不可信。
    // 按访存条件投影实际执行的读写。写后读取由样本校验按字节绑定最近一次写。
    let mut memory_guards: BTreeMap<_, _> = frame
        .region_merge_records()
        .iter()
        .flat_map(|record| record.memory_reads.iter().map(|(index, guard, _)| (*index, guard.clone())))
        .chain(frame.arm_error_memory_guards().iter().cloned())
        .collect();
    // 切点保留已有合并记录。补录来自主迹、尚未由记录覆盖的访存守卫。
    for (index, (_, guard)) in
        trace.events_with_guards_rev().filter(|(event, _)| event.is_memory_read_or_write()).enumerate()
    {
        if let Some(guard) = guard {
            memory_guards.entry(memory.len() - 1 - index).or_insert_with(|| guard.clone());
        }
    }
    SamplePath {
        terminal: if let Some(error) = frame.arm_error() {
            use isla_lib::error::IslaError;
            isla_lib::executor::samples::Terminal::ExecutionError {
                message: error.to_string(),
                location: error.source_loc().location_string(shared.symtab.files()),
            }
        } else {
            match frame.get_exception() {
                Some((_, location)) => {
                    isla_lib::executor::samples::Terminal::SailException { throw_location: location.into() }
                }
                None => isla_lib::executor::samples::Terminal::Normal,
            }
        },
        pre,
        post,
        result: result.clone(),
        memory,
        memory_guards,
        register_write_guards,
    }
}

/// 样本已物化完整前态；复用其值格式化 ISA 状态，避免再抽取同一模型。
pub fn isa_state<B: BV>(
    target: &dyn Target<B>,
    sample: &isla_lib::executor::samples::Sample,
    model: &mut isla_lib::smt::Model<B>,
    shared: &SharedState<B>,
) -> Result<BTreeMap<String, String>, isla_lib::error::ExecError> {
    use isla_lib::error::ExecError;
    use isla_lib::fmtval::FmtVal;
    use isla_lib::smt::smtlib::Exp;
    use isla_lib::zencode;
    fn formatted<B: BV>(
        original: &Val<B>,
        value: &serde_json::Value,
        model: &mut isla_lib::smt::Model<B>,
        shared: &SharedState<B>,
    ) -> Result<Option<FmtVal>, ExecError> {
        match original {
            Val::Symbolic(_) => {
                let expression = if let Some(bits) = value.get("bits") {
                    Exp::Bits(bits.as_str().unwrap().bytes().rev().map(|bit| bit == b'1').collect())
                } else if let Some(value) = value.get("bool") {
                    Exp::Bool(value.as_bool().unwrap())
                } else if let Some(value) = value.get("enum") {
                    let name = shared.symtab.lookup(&zencode::encode(value.as_str().unwrap()));
                    let (member, _, enum_name) = shared.type_info.enum_members[&name];
                    Exp::Enum(isla_lib::smt::EnumMember {
                        enum_id: isla_lib::smt::EnumId::from_name(enum_name),
                        member,
                    })
                } else {
                    panic!("符号标量必须物化为位向量、布尔或枚举");
                };
                Ok(FmtVal::from_exp(&expression))
            }
            Val::Struct(fields) if fields.len() == 1 => {
                let (name, original) = fields.iter().next().unwrap();
                formatted(original, &value["struct"][zencode::decode(shared.symtab.to_str(*name))], model, shared)
            }
            Val::Ctor(_, original) => formatted(original, &value["value"], model, shared),
            // 具体值与混合位串沿用既有格式化，以保留原来的片段语义。
            Val::Bits(_) | Val::Bool(_) | Val::Enum(_) | Val::MixedBits(_) => {
                FmtVal::from_val(original, model).map(Some)
            }
            _ => FmtVal::from_val(original, model).map(Some),
        }
    }
    let mut state = BTreeMap::new();
    for (name, original) in target.pre_state().iter() {
        let name = zencode::decode(shared.symtab.to_str(*name));
        let value = sample.pre_registers.get(&name).expect("完整样本必须包含前态寄存器");
        if let Some(value) = formatted(original, value, model, shared)? {
            state.insert(name, value.to_str(shared));
        }
    }
    // target 的额外标量不在 pre_registers 中，按通用模型绑定查询。
    for (name, symbol) in target.model_bindings() {
        let value = model.get_var(*symbol)?;
        if let Some(value) = FmtVal::from_model_val(&value) {
            if !value.is_arbitrary() {
                state.insert(name.clone(), value.to_str(shared));
            }
        }
    }
    Ok(state)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streaming_budget_accepts_exact_empty_file_minimum() {
        let dir = std::env::temp_dir().join(format!("isarch-stream-minimum-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let path = dir.join("samples.bin");
        let mut enumeration = MergeEnumerationConfig {
            enabled: true,
            outputs: vec![SampleOutputConfig { format: SampleOutputFormat::Binary, path: path.clone() }],
            max_output_bytes: Some(752),
            ..Default::default()
        };
        let options = SampleOptions::default();
        assert_eq!(
            SampleSession::new(&options, Some(&enumeration)).err().unwrap(),
            "max_output_bytes 至少为 753 字节，必须容纳文件头、空汇总和正常结束标记"
        );
        assert!(!path.exists());
        enumeration.max_output_bytes = Some(753);
        SampleSession::new(&options, Some(&enumeration)).unwrap().writer.unwrap().finish();
        assert_eq!(std::fs::metadata(path).unwrap().len(), 753);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn samples_keep_first_reads_from_mutually_exclusive_arms() {
        use isla_lib::bitvector::b64::B64;
        use isla_lib::ir::{Symtab, Ty, UVal, TOP_LEVEL_LET};
        use isla_lib::smt::{
            smtlib::{self, Exp},
            Event,
        };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let [left, right, overwritten] = ["zleft", "zright", "zoverwritten"].map(|name| symtab.intern(name));
        let mut shared = SharedState::<B64>::empty(symtab);
        let mut initial = RegisterBindings::new();
        for register in [left, right, overwritten] {
            shared.registers.insert(register, Ty::Bits(8));
            initial.insert(register, false, UVal::Uninit(&Ty::Bits(8)));
        }
        let mut frame = LocalFrame::new(TOP_LEVEL_LET, &[], &Ty::Unit, None, &[]);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown());
        let bit = |value| Val::Bits(B64::new(value, 8));
        let read = |name, value| Event::ReadReg(name, vec![], bit(value));
        let write = |name| Event::WriteReg(name, vec![], bit(99));
        solver.start_transaction();
        solver.start_transaction_with_guard(Some(Exp::Var(condition)));
        solver.add_event(write(left));
        solver.add_event(write(overwritten));
        solver.add_event(read(left, 99));
        solver.add_event(read(right, 12));
        solver.commit_transaction();
        solver.start_transaction_with_guard(Some(Exp::Not(Box::new(Exp::Var(condition)))));
        solver.add_event(write(right));
        solver.add_event(write(overwritten));
        solver.add_event(read(left, 34));
        solver.commit_transaction();
        solver.add_event(read(overwritten, 99));
        solver.commit_transaction();
        for (register, value) in [
            (left, Val::Guarded(condition, Box::new((bit(99), bit(34))))),
            (right, Val::Guarded(condition, Box::new((bit(12), bit(99))))),
            (overwritten, bit(99)),
        ] {
            frame.regs_mut().insert(register, false, UVal::Init(value));
        }
        let target = super::super::target::RV64::<B64>::default();
        let encoding = Val::Bits(B64::new(0x0085, 16));
        let sample = path(&target, &initial, &frame, 0, &shared, &Val::Unit, &encoding, &Val::Unit, &mut solver);
        assert_eq!(
            sample.pre,
            BTreeMap::from([
                ("$instruction".into(), Val::Unit),
                ("$encoding".into(), encoding),
                ("left".into(), bit(34)),
                ("right".into(), bit(12)),
            ])
        );
        for (active, written, preserved) in [(true, "left", "right"), (false, "right", "left")] {
            let tx = solver.start_transaction();
            solver.assert_eq(Exp::Var(condition), Exp::Bool(active));
            assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
            let concrete = sample.materialize(&mut Model::new(&solver), &shared, "merge", 0, None).unwrap();
            assert_eq!(concrete.checks.written_registers, [written.into(), "overwritten".into()].into());
            assert_eq!(concrete.checks.preserved_registers, [preserved.into()].into());
            assert_eq!(concrete.post_registers[preserved], concrete.pre_registers[preserved]);
            solver.rollback_transaction(tx);
        }
    }

    #[test]
    fn samples_preserve_lazy_register_input_without_treating_writes_as_input() {
        use isla_lib::bitvector::b64::B64;
        use isla_lib::ir::{Bindings, Symtab, Ty, UVal, TOP_LEVEL_LET};
        use isla_lib::smt::{Config, Context, Event, Model, SmtResult, Solver};
        use isla_lib::source_loc::SourceLoc;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let encoded = isla_lib::zencode::encode("lazy_input");
        let register = symtab.intern(&encoded);
        let mut shared = SharedState::<B64>::empty(symtab);
        shared.registers.insert(register, Ty::Bits(64));
        for (read, assume, write) in
            [(true, false, false), (true, false, true), (false, true, true), (false, false, true)]
        {
            let context = Context::new(Config::new());
            let mut solver = Solver::new(&context);
            let mut initial = RegisterBindings::new();
            initial.insert(register, false, UVal::Uninit(&Ty::Bits(64)));
            let mut frame = LocalFrame::new(TOP_LEVEL_LET, &[], &Ty::Unit, None, &[]);
            frame.add_regs(&initial);
            frame.add_lets(&Bindings::default());
            let before = if read || assume {
                let value = frame
                    .regs_mut()
                    .get(register, &shared, &mut solver, SourceLoc::unknown())
                    .unwrap()
                    .unwrap()
                    .clone();
                solver.add_event(if assume {
                    Event::AssumeReg(register, vec![], value.clone())
                } else {
                    Event::ReadReg(register, vec![], value.clone())
                });
                Some(value)
            } else {
                None
            };
            if write {
                let value = Val::Bits(B64::new(7, 64));
                frame.regs_mut().assign(register, value.clone(), &shared);
                solver.add_event(Event::WriteReg(register, vec![], value));
            }
            let target = super::super::target::RV64::<B64>::default();
            let sample = path(
                &target,
                &initial,
                &frame,
                0,
                &shared,
                &Val::Unit,
                &Val::Bits(B64::new(0x0085, 16)),
                &Val::Unit,
                &mut solver,
            );
            assert_eq!(sample.pre.get("lazy_input"), before.as_ref(), "懒初始化读取的原值必须进入样本前态");
            if write {
                assert_eq!(sample.post["lazy_input"], Val::Bits(B64::new(7, 64)));
            }
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
            let concrete = sample.materialize(&mut Model::new(&solver), &shared, "regression", 0, None).unwrap();
            assert_eq!(sample.check(&mut solver, &shared, &concrete).unwrap(), Some(true));
        }
    }

    #[test]
    fn resident_allows_cache_read_but_rejects_cache_write() {
        let mut options = SampleOptions {
            resident: Some("in.jsonl".into()),
            resident_out: Some("out.jsonl".into()),
            ..Default::default()
        };
        options.path_cache.read = Some("cache".into());
        assert!(options.validate().is_ok());
        options.path_cache.write = Some("new-cache".into());
        assert!(options.validate().is_err());
    }

    #[test]
    fn resident_fast_requires_resident_input() {
        assert!(SampleOptions { resident_fast: true, ..Default::default() }.validate().is_err());
        assert!(SampleOptions {
            resident_fast: true,
            resident: Some("in.jsonl".into()),
            resident_out: Some("out.jsonl".into()),
            ..Default::default()
        }
        .validate()
        .is_ok());
    }

    #[test]
    fn samples_复用前态格式化字节与模型查询一致() {
        use isla_lib::bitvector::b129::B129;
        use isla_lib::ir::Symtab;
        use isla_lib::smt::{smtlib, Config, Context, Model, Solver};
        use isla_lib::source_loc::SourceLoc;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&context);
        let mut symtab = Symtab::new();
        let flag = symtab.intern("zflag");
        let wide = symtab.intern("zwide");
        let wrapped = symtab.intern("zwrapped");
        let field = symtab.intern("zbits");
        let list = symtab.intern("zlist");
        let mut target = super::super::target::RV64::<B129>::default();
        target
            .pre_state_mut()
            .insert(flag, Val::Symbolic(solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown())));
        target.pre_state_mut().insert(wide, Val::Symbolic(solver.declare_bitvector(256, SourceLoc::unknown())));
        target.pre_state_mut().insert(
            wrapped,
            Val::Struct(
                [(field, Val::Symbolic(solver.declare_bitvector(64, SourceLoc::unknown())))].into_iter().collect(),
            ),
        );
        // 非零高位与枚举覆盖格式化位序；符号模型绑定仍走模型接口。
        let Val::Symbolic(wide_symbol) = target.pre_state().get(&wide).unwrap() else {
            panic!("宽值必须符号化");
        };
        solver.assert(smtlib::Exp::Eq(
            Box::new(smtlib::Exp::Var(*wide_symbol)),
            Box::new(smtlib::Exp::Bits((0..256).map(|bit| bit % 7 == 0).collect())),
        ));
        let enum_name = symtab.intern("zPrestateEnum");
        let enum_member = symtab.intern("zPrestateMember");
        let enum_register = symtab.intern("zenum_reg");
        let mut shared = SharedState::empty(symtab);
        shared.type_info.enum_members.insert(enum_member, (0, 1, enum_name));
        shared.type_info.enums.insert(enum_name, vec![enum_member]);
        solver.add(smtlib::Def::DefineEnum(enum_name, 1));
        let enum_value =
            solver.declare_const(smtlib::Ty::Enum(isla_lib::smt::EnumId::from_name(enum_name)), SourceLoc::unknown());
        target.pre_state_mut().insert(enum_register, Val::Symbolic(enum_value));
        let model_limit = solver.declare_bitvector(64, SourceLoc::unknown());
        target.model_bindings.push(("platform.timer.limit".into(), model_limit));

        let pre = target
            .pre_state()
            .iter()
            .map(|(name, value)| (isla_lib::zencode::decode(shared.symtab.to_str(*name)), value.clone()))
            .collect();
        let path = SamplePath {
            terminal: Default::default(),
            pre,
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        assert_eq!(solver.check_sat(SourceLoc::unknown()), isla_lib::smt::SmtResult::Sat);
        let mut model = Model::new(&solver);
        let sample = path.materialize(&mut model, &shared, "merge", 0, Some(0)).unwrap();
        let expected = target.solve_pre_state(&mut model, &shared).unwrap();
        let actual = isa_state(&target, &sample, &mut model, &shared).unwrap();
        assert_eq!(serde_json::to_vec(&actual).unwrap(), serde_json::to_vec(&expected).unwrap());
        target.pre_state_mut().insert(list, Val::List(vec![Val::Unit]));
        let mut sample = sample;
        sample.pre_registers.insert("list".into(), serde_json::json!({"list":[{"unit":true}]}));
        assert!(target.solve_pre_state(&mut model, &shared).is_err());
        assert!(isa_state(&target, &sample, &mut model, &shared).is_err(), "样本也必须传播无法格式化的前态错误");
    }

    #[test]
    fn samples_predict_配置后端也不创建样本文件() {
        let root = std::env::temp_dir().join(format!("f12-no-samples-{}", std::process::id()));
        let config = MergeEnumerationConfig {
            enabled: true,
            mode: MergeEnumerationMode::Predict,
            outputs: vec![SampleOutputConfig { format: SampleOutputFormat::Binary, path: root.join("never.bin") }],
            ..Default::default()
        };
        let session = SampleSession::new(&SampleOptions::default(), Some(&config)).unwrap();
        assert!(session.writer.is_none());
        assert!(!root.exists());
    }

    #[test]
    fn samples_单二进制无预算时仍使用流式文件() {
        let root = std::env::temp_dir().join(format!("samples-unlimited-stream-{}", std::process::id()));
        let path = root.join("samples.bin");
        let config = MergeEnumerationConfig {
            enabled: true,
            outputs: vec![SampleOutputConfig { format: SampleOutputFormat::Binary, path: path.clone() }],
            ..Default::default()
        };
        let options = SampleOptions::default();
        let session = SampleSession::new(&options, Some(&config)).unwrap();
        session.finish(&options, true);
        let summary: serde_json::Value =
            serde_json::from_slice(&std::fs::read(path.with_extension("summary.json")).unwrap()).unwrap();
        assert_eq!(summary["max_output_bytes"], serde_json::Value::Null);
        assert_eq!(summary["truncated"], false);
        let bytes = std::fs::read(path).unwrap();
        assert_eq!(u32::from_le_bytes(bytes[8..12].try_into().unwrap()), 2);
        assert_eq!(&bytes[bytes.len() - 8..], &u64::MAX.to_le_bytes());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn samples_报告不得覆盖后端文件() {
        let outputs = MergeEnumerationConfig {
            outputs: vec![SampleOutputConfig { format: SampleOutputFormat::Binary, path: "same.bin".into() }],
            ..Default::default()
        };
        let options = SampleOptions {
            check: Some("unused-input.jsonl".into()),
            limit: None,
            report: Some("same.bin".into()),
            judge: None,
            ..Default::default()
        };
        let error = SampleSession::new(&options, Some(&outputs)).err().unwrap();
        assert!(error.contains("检查报告不得覆盖样本输出"));
        let counting = MergeEnumerationConfig { enabled: true, mode: MergeEnumerationMode::Count, ..outputs };
        let session = SampleSession::new(&SampleOptions::default(), Some(&counting)).unwrap();
        assert!(session.writer.is_none(), "count 不得打开任何输出后端");
    }

    #[test]
    fn samples_judge_options_require_check_and_distinct_outputs() {
        assert!(SampleOptions { judge: Some("judged.jsonl".into()), ..Default::default() }.validate().is_err());
        for (judge, report, valid) in [
            ("input.jsonl", "report.json", false),
            ("report.json", "report.json", false),
            ("judged.jsonl", "report.json", true),
        ] {
            assert_eq!(
                SampleOptions {
                    check: Some("input.jsonl".into()),
                    report: Some(report.into()),
                    judge: Some(judge.into()),
                    ..Default::default()
                }
                .validate()
                .is_ok(),
                valid
            );
        }
        let outputs = MergeEnumerationConfig {
            outputs: vec![SampleOutputConfig { format: SampleOutputFormat::Binary, path: "same.bin".into() }],
            ..Default::default()
        };
        let options =
            SampleOptions { check: Some("unused.jsonl".into()), judge: Some("same.bin".into()), ..Default::default() };
        assert!(SampleSession::new(&options, Some(&outputs)).err().unwrap().contains("judge 输出不得覆盖样本输出"));
    }

    #[test]
    fn samples_options_validate_dependencies_and_limits() {
        assert!(SampleOptions::default().validate().is_ok());
        assert!(SampleOptions { limit: Some(10), ..Default::default() }.validate().is_err());
        assert!(SampleOptions {
            check: Some("samples.jsonl".into()),
            limit: Some(0),
            report: None,
            judge: None,
            ..Default::default()
        }
        .validate()
        .is_err());
        assert!(SampleOptions {
            check: Some("samples.jsonl".into()),
            limit: Some(10),
            report: Some("samples.jsonl".into()),
            judge: None,
            ..Default::default()
        }
        .validate()
        .is_err());
        assert!(SampleOptions {
            check: Some("samples.jsonl".into()),
            limit: Some(10),
            report: Some("report.json".into()),
            judge: None,
            ..Default::default()
        }
        .validate()
        .is_ok());
    }
    #[test]
    fn samples_array_reads_keep_constraints_under_arm_guard() {
        use isla_lib::bitvector::b64::B64;
        use isla_lib::memory::Memory;
        use isla_lib::primop_util::smt_value;
        use isla_lib::smt::smtlib::{bits64, Exp, Ty};
        use isla_lib::smt::{Config, Context, ReadOpts, Solver};
        use isla_lib::source_loc::SourceLoc;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let mut memory = Memory::new();
        memory.add_symbolic_region(0x1000..0x1010);
        isla_lib::memory::install_seq_memory(&mut memory, 64, &mut solver, true);
        let g = solver.declare_const(Ty::Bool, info);
        solver.start_transaction();
        let mut values = Vec::new();
        for (guard, byte) in [(Exp::Var(g), 7), (Exp::Not(Box::new(Exp::Var(g))), 9)] {
            solver.start_transaction_with_guard(Some(guard));
            let value = memory
                .read(Val::Unit, Val::Bits(B64::new(0x1000, 64)), Val::I128(1), &mut solver, false, ReadOpts::default())
                .unwrap();
            solver.assert(Exp::Eq(Box::new(smt_value(&value, info).unwrap()), Box::new(bits64(byte, 8))));
            values.push(value);
            solver.commit_transaction();
        }
        solver.commit_transaction();
        // 同址两臂要求不同内容，只有各自 guard 生效；无条件提交会使整个路径 Unsat。
        for (direction, byte) in [(true, 7), (false, 9)] {
            let guard = Exp::Eq(Box::new(Exp::Var(g)), Box::new(Exp::Bool(direction)));
            assert!(solver.check_sat_with(&guard, info).is_sat().unwrap());
            let tx = solver.start_transaction_with_guard(Some(guard));
            let current = memory
                .read(Val::Unit, Val::Bits(B64::new(0x1000, 64)), Val::I128(1), &mut solver, false, ReadOpts::default())
                .unwrap();
            assert!(solver
                .check_sat_with(
                    &Exp::Neq(Box::new(smt_value(&current, info).unwrap()), Box::new(bits64(byte, 8))),
                    info
                )
                .is_unsat()
                .unwrap());
            solver.rollback_transaction(tx);
        }
        assert_ne!(values[0], values[1], "两次读取必须使用不同的新鲜符号");
    }
}

#[cfg(test)]
mod cache_fuzz_tests {
    use super::*;
    #[test]
    fn cache_fuzz_cached_solve_can_export_and_check() {
        let mut options = SampleOptions::default();
        options.path_cache.read = Some("cache".into());
        options.check = Some("samples.jsonl".into());
        assert!(options.validate().is_ok());
    }
}
