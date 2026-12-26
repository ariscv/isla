//! 竞争认证使用独立的路径检查点，不得带入生成见证时附加的回放约束。
use super::backward::BackwardChainOutcome;
use super::corpus::{incompatible, validate_input, Directory};
use super::io::{canonical_coordinates, write_json, write_lines};
use super::solver_cache::SolverCache;
use super::{Executor, Mode, ReplayScheduler, Scheduler, Session};
use crate::isarch::isa::Isa;
use crate::isarch::resident::{ClausePositionCoverage, ResidentPath};
use crate::isarch::target::Target;
use isla_lib::bitvector::BV;
use isla_lib::error::{ExecError, SmtError};
use isla_lib::executor::samples::{
    fast::FastFacts, CertifyFatal, CertifyOutcome, CertifyResult, JudgeReject, JudgedSample, MemoryCell, Sample,
    UnknownReason,
};
use isla_lib::ir::{BitsSegment, Name, SharedState, Val};
use isla_lib::smt::{smtlib::Exp, Config, Context, ManagedContext, Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::time::{Duration, Instant};

pub(super) type Job = (usize, Sample, bool);
pub(super) type Outcome = (usize, Option<Value>);
const MODEL_BATCH_SIZE: usize = 256;

fn stop_reason_label() -> &'static str {
    isla_lib::executor::program_control::reason().unwrap_or_else(|| {
        if isla_lib::executor::program_control::soft_stop_active() {
            "time-limit"
        } else {
            "程序停止"
        }
    })
}

/// 保护初始语料枚举与认证启动阶段不受无限求解阻塞：
/// 若启动阶段超出 `--fuzz-time-limit`，触发可复位软停止并持续打断在途 Z3 求解；
/// 正常完成时先回收看门狗线程，再由 `SoftStopGuard` 清除软停止，不污染全局退出原因。
struct StartupDeadlineWatchdog {
    stop_tx: Option<crossbeam::channel::Sender<()>>,
    thread: Option<std::thread::JoinHandle<()>>,
    _soft_stop_guard: isla_lib::executor::program_control::SoftStopGuard,
}

impl StartupDeadlineWatchdog {
    fn start(limit: Duration) -> Self {
        let soft_stop_guard = isla_lib::executor::program_control::SoftStopGuard::new();
        let (stop_tx, stop_rx) = crossbeam::channel::bounded::<()>(0);
        let started = Instant::now();
        let thread = std::thread::spawn(move || loop {
            let remaining = limit.saturating_sub(started.elapsed());
            if remaining.is_zero() {
                isla_lib::executor::program_control::request_soft_stop();
                if stop_rx.recv_timeout(Duration::from_millis(20)) != Err(crossbeam::channel::RecvTimeoutError::Timeout)
                {
                    return;
                }
            } else if stop_rx.recv_timeout(remaining) != Err(crossbeam::channel::RecvTimeoutError::Timeout) {
                return;
            }
        });
        Self { stop_tx: Some(stop_tx), thread: Some(thread), _soft_stop_guard: soft_stop_guard }
    }
}

impl Drop for StartupDeadlineWatchdog {
    fn drop(&mut self) {
        self.stop_tx.take();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

fn remaining_class_limit(class_limit: Option<usize>, exported: usize) -> Option<usize> {
    class_limit.map(|limit| limit.checked_sub(exported).expect("初始 corpus 守卫类数不得超过上限"))
}

fn per_path_class_limit(remaining: usize, remaining_paths: usize) -> usize {
    assert!(remaining_paths > 0, "剩余路径数必须大于零");
    remaining.div_ceil(remaining_paths)
}

fn remaining_tier_paths(position: usize, normal_count: usize, total_paths: usize) -> usize {
    if position < normal_count {
        normal_count - position
    } else {
        total_paths - position
    }
}

fn order_paths_normal_first<T>(items: &[T], is_normal: impl Fn(&T) -> bool) -> Vec<usize> {
    let mut indices: Vec<usize> = (0..items.len()).collect();
    indices.sort_by_key(|&index| !is_normal(&items[index]));
    indices
}

fn group_paths_by_clause<T>(
    items: &[T],
    clause_of: impl Fn(&T) -> &str,
    is_normal: impl Fn(&T) -> bool,
) -> Vec<(Vec<usize>, usize)> {
    let mut by_clause: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (index, item) in items.iter().enumerate() {
        by_clause.entry(clause_of(item).to_owned()).or_default().push(index);
    }
    let mut groups = by_clause
        .into_iter()
        .map(|(clause, indices)| {
            let ordered = order_paths_normal_first(&indices, |&index| is_normal(&items[index]))
                .into_iter()
                .map(|i| indices[i])
                .collect::<Vec<_>>();
            let normal_count = ordered.iter().filter(|&&index| is_normal(&items[index])).count();
            (clause, ordered, normal_count)
        })
        .collect::<Vec<_>>();
    // 多子句共享 class_limit 时先枚举路径较少的子句，使未用满的配额自然顺延给大子句，避免 Normal 大子句饿死纯异常子句。
    groups.sort_by(|(left_clause, left_indices, _), (right_clause, right_indices, _)| {
        left_indices.len().cmp(&right_indices.len()).then_with(|| left_clause.cmp(right_clause))
    });
    groups.into_iter().map(|(_, indices, normal_count)| (indices, normal_count)).collect()
}

/// 按子句轮转、正常终态优先构造按需 `pre_state` 符号路径队列（纯元数据遍历，零 SMT）。
#[cfg(test)]
pub(super) fn order_lazy_seed_paths<B: BV>(paths: &[ResidentPath<B>], class_limit: Option<usize>) -> Vec<usize> {
    order_lazy_seed_paths_in_scope(paths, class_limit, &super::options::TargetScope::default())
}

/// 在 `target_scope` 范围内按子句轮转、正常终态优先构造按需 `pre_state` 符号路径队列；
/// 返回的下标严格指向全量 `paths` 切片中的原始位置。
pub(super) fn order_lazy_seed_paths_in_scope<B: BV>(
    paths: &[ResidentPath<B>],
    class_limit: Option<usize>,
    target_scope: &super::options::TargetScope,
) -> Vec<usize> {
    let executable: Vec<(usize, &ResidentPath<B>)> = paths
        .iter()
        .enumerate()
        .filter(|(_, resident)| {
            target_scope.matches_clause(&resident.clause_id)
                && !matches!(resident.path.terminal, isla_lib::executor::samples::Terminal::ExecutionError { .. })
        })
        .collect();
    if executable.is_empty() {
        return Vec::new();
    }
    let groups = group_paths_by_clause(
        &executable,
        |(_, resident)| resident.clause_id.as_str(),
        |(_, resident)| resident.path.terminal == isla_lib::executor::samples::Terminal::Normal,
    );
    let mut normal_queues: Vec<std::collections::VecDeque<usize>> = Vec::with_capacity(groups.len());
    let mut other_queues: Vec<std::collections::VecDeque<usize>> = Vec::with_capacity(groups.len());
    for (ordered, normal_count) in groups {
        let mut normal = std::collections::VecDeque::with_capacity(normal_count);
        let mut other = std::collections::VecDeque::with_capacity(ordered.len() - normal_count);
        for (pos, group_pos) in ordered.into_iter().enumerate() {
            let path_index = executable[group_pos].0;
            if pos < normal_count {
                normal.push_back(path_index);
            } else {
                other.push_back(path_index);
            }
        }
        normal_queues.push(normal);
        other_queues.push(other);
    }
    let mut result = Vec::with_capacity(executable.len());
    for queues in [&mut normal_queues, &mut other_queues] {
        loop {
            let mut progressed = false;
            for queue in queues.iter_mut() {
                if let Some(path_index) = queue.pop_front() {
                    result.push(path_index);
                    progressed = true;
                }
            }
            if !progressed {
                break;
            }
        }
    }
    if let Some(limit) = class_limit {
        result.truncate(limit);
    }
    result
}

fn canonicalize_generated_class_ids(
    samples: &mut [Sample],
    rows: &[Option<Value>],
    scenario: &str,
) -> BTreeMap<(String, u64, usize), usize> {
    let mut identities = rows
        .iter()
        .enumerate()
        .map(|(index, row)| {
            let row = row.as_ref().expect("初始 corpus 的全部样本必须经认证接纳");
            (
                index,
                super::corpus::ClassIdentity {
                    scenario_config_id: scenario.into(),
                    clause_id: row["clause_id"].as_str().unwrap_or_default().into(),
                    path_signature: row["path_signature"].as_u64().expect("认证结果必须包含路径签名"),
                    guard_vector: row["guard_vector"].as_str().expect("认证结果必须包含守卫向量").into(),
                },
            )
        })
        .collect::<Vec<_>>();
    identities.sort_by(|(_, left), (_, right)| left.cmp(right));
    assert!(identities.windows(2).all(|pair| pair[0].1 != pair[1].1), "初始 corpus 守卫类不得重复");
    let mut previous_path = None;
    let mut rank = 0;
    let mut class_ids = BTreeMap::new();
    for (index, identity) in identities {
        let path = (identity.clause_id.clone(), identity.path_signature);
        if previous_path.as_ref() != Some(&path) {
            previous_path = Some(path);
            rank = 0;
        }
        let previous = samples[index].class_id.expect("初始 corpus 枚举样本必须携带类号");
        assert!(
            class_ids.insert((identity.clause_id.clone(), samples[index].path_signature, previous), rank).is_none(),
            "初始 corpus 枚举类号不得重复"
        );
        samples[index].clause_id = identity.clause_id;
        samples[index].class_id = Some(rank);
        rank += 1;
    }
    class_ids
}

fn canonicalize_enumeration_class_ids(enumerations: &mut [Value], class_ids: &BTreeMap<(String, u64, usize), usize>) {
    for entry in enumerations {
        let signature = entry["path_signature"].as_u64().expect("初始 corpus 枚举必须记录路径签名");
        let clause = entry["clause_id"].as_str().unwrap_or_default().to_owned();
        for class in entry["enumeration"]["guard_classes"].as_array_mut().expect("初始 corpus 枚举必须记录守卫类")
        {
            let previous = class["class_id"].as_u64().expect("初始 corpus 枚举守卫类必须有类号") as usize;
            class["class_id"] = json!(class_ids[&(clause.clone(), signature, previous)]);
        }
    }
}

struct ModelExecutor {
    input: crossbeam::channel::Sender<Job>,
    output: crossbeam::channel::Receiver<std::thread::Result<Outcome>>,
    pending: usize,
}
impl Executor for ModelExecutor {
    type Input = Job;
    type Output = Outcome;
    fn submit(&mut self, batch: Vec<Job>) {
        assert_eq!(self.pending, 0, "上一批尚未完成");
        self.pending = batch.len();
        for job in batch {
            self.input.send(job).expect("判定线程异常退出");
        }
    }
    fn drain(&mut self) -> Vec<Outcome> {
        let mut rows = (0..std::mem::take(&mut self.pending))
            .map(|_| match self.output.recv().expect("判定线程异常退出") {
                Ok(row) => row,
                Err(panic) => resume_unwind(panic),
            })
            .collect::<Vec<_>>();
        rows.sort_by_key(|(index, _)| *index);
        rows
    }
}

pub(super) fn classify(
    executor: &mut impl Executor<Input = Job, Output = Outcome>,
    samples: &[Sample],
    certified: bool,
    batch_size: usize,
) -> Vec<Option<Value>> {
    let mut scheduler = ReplayScheduler::new(samples.len());
    let mut rows = Vec::new();
    loop {
        let batch = scheduler.next_batch(batch_size);
        if batch.is_empty() {
            break;
        }
        executor.submit(batch.iter().map(|i| (*i, samples[*i].clone(), certified)).collect());
        let completed = executor.drain();
        assert_eq!(completed.len(), batch.len());
        for ((index, row), expected) in completed.into_iter().zip(&batch) {
            assert_eq!(index, *expected);
            rows.push(row);
        }
        scheduler.on_batch_end(batch.len());
        if batch_size > 1 {
            eprintln!(
                "[FUZZ_PROGRESS] {}",
                json!({"certified":certified,"completed":rows.len(),"total":samples.len()})
            );
        }
    }
    rows
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Classification {
    Fast,
    Certified,
    ExternalCorpus,
}

impl Classification {
    pub(super) fn for_mutant(certified: bool) -> Self {
        if certified {
            Self::Certified
        } else {
            Self::Fast
        }
    }
}

#[cfg(test)]
thread_local! {
    // 直接统计分类次数，不受求解器复用和静态剪枝影响。
    pub(super) static TEST_CLASSIFY_PATHS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    // 分类的当前求解器数、峰值和尝试恢复检查点的次数。
    pub(super) static TEST_SCAN: std::cell::Cell<(usize, usize, usize)> = const { std::cell::Cell::new((0, 0, 0)) };
    pub(super) static TEST_ON_BIND: std::cell::Cell<Option<fn()>> = const { std::cell::Cell::new(None) };
}

pub(super) struct ScanSolver<'ctx, B: BV>(Solver<'ctx, B>);

fn scan_error(error: SmtError) -> ExecError {
    match error {
        SmtError::ProgramStopped => ExecError::ProgramStopped,
        other => ExecError::Smt(other),
    }
}

impl<'ctx, B: BV> ScanSolver<'ctx, B> {
    fn open(ctx: &'ctx Context, path: &ResidentPath<B>) -> Result<Self, ExecError> {
        #[cfg(test)]
        {
            let (active, peak, attempts) = TEST_SCAN.get();
            TEST_SCAN.set((active, peak, attempts + 1));
        }
        isla_lib::smt::check_interruptible_query()?;
        let solver = Solver::from_checkpoint_for_scan(ctx, path.checkpoint.clone()).map_err(scan_error)?;
        isla_lib::smt::check_interruptible_query()?;
        #[cfg(test)]
        {
            let (active, peak, attempts) = TEST_SCAN.get();
            TEST_SCAN.set((active + 1, peak.max(active + 1), attempts));
        }
        Ok(Self(solver))
    }
}

#[cfg(test)]
impl<B: BV> Drop for ScanSolver<'_, B> {
    fn drop(&mut self) {
        let (active, peak, opened) = TEST_SCAN.get();
        TEST_SCAN.set((active - 1, peak, opened));
    }
}

#[cfg(test)]
pub(super) type Classify<'a> = dyn FnMut(&Sample, Classification) -> Result<Option<Value>, ExecError> + 'a;

/// 路径和快档证明按下标配对。子句目录独立保存，也包括没有驻留路径的子句。
#[derive(Clone, Copy)]
pub(super) struct DecodeEnv<'a, B: BV> {
    pub regs: &'a isla_lib::register::RegisterBindings<'a, B>,
    pub lets: &'a isla_lib::ir::Bindings<'a, B>,
}

#[derive(Clone, Copy)]
pub(super) struct ResidentView<'a, B: BV> {
    pub paths: &'a [ResidentPath<B>],
    pub facts: &'a [FastFacts],
    pub clauses: &'a BTreeMap<String, ClausePositionCoverage<B>>,
    pub decode_env: Option<DecodeEnv<'a, B>>,
}

impl<B: BV> ResidentView<'_, B> {
    pub(super) fn complete_at(&self, slot: Option<(u64, &str)>, scope: Option<&str>) -> bool {
        let mut counts = BTreeMap::new();
        for path in self.paths {
            *counts.entry(path.clause_id.as_str()).or_insert(0usize) += 1;
        }
        self.clauses.iter().filter(|(id, _)| scope.is_none_or(|selected| selected == id.as_str())).all(
            |(id, clause)| {
                let c = clause.coverage;
                c.permits(counts.get(id.as_str()).copied().unwrap_or(0))
                    && match slot {
                        Some((pc, name)) => clause.position_matches(c.position, pc, name),
                        None => c.position == crate::isarch::resident::PathPositionSemantics::Independent,
                    }
            },
        )
    }
}

/// 现场探索的入口来自当前目标。读缓存时必须直接使用加载器保留的完整目录。
pub(super) fn live_clauses<B: BV>(
    paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
) -> BTreeMap<String, ClausePositionCoverage<B>> {
    let mut clauses = BTreeMap::new();
    for path in paths {
        if !clauses.contains_key(&path.clause_id) {
            let entry = target
                .pre_state()
                .iter()
                .map(|(name, value)| (zencode::decode(shared.symtab.to_str(*name)), value.clone()))
                .collect();
            let mut coverage = path.coverage;
            if target.pre_state().len() == 0
                && coverage.position == crate::isarch::resident::PathPositionSemantics::EntryOnly
            {
                // 现场独立构造的路径没有共享的固定入口。路径本身仍需证明可平移。
                coverage.position = crate::isarch::resident::PathPositionSemantics::Independent;
                coverage.path_count = paths.iter().filter(|p| p.clause_id == path.clause_id).count();
            }
            clauses.insert(path.clause_id.clone(), ClausePositionCoverage { coverage, entry });
        }
    }
    clauses
}

#[cfg(test)]
pub(super) fn with_campaign_classifier<B: BV, R>(
    paths: &[ResidentPath<B>],
    facts: &[FastFacts],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    replay: Option<&dyn Isa>,
    run: impl FnOnce(&mut Classify<'_>) -> R,
) -> R {
    let clauses = live_clauses(paths, shared, target);
    let view = ResidentView { paths, facts, clauses: &clauses, decode_env: None };
    ManagedContext::new(Config::for_model()).with_context(|ctx| {
        let mut cache = SolverCache::for_scan();
        run(&mut |input, mode| {
            classify_with(input, mode, view, Solvers::Cached(ctx, &mut cache), shared, target, replay)
        })
    })
}

pub(super) enum Solvers<'a, 'ctx, B: BV> {
    Scan(&'a mut ManagedContext),
    Cached(&'ctx Context, &'a mut SolverCache<ScanSolver<'ctx, B>>),
}

impl<'ctx, B: BV> Solvers<'_, 'ctx, B> {
    pub(super) fn reborrow(&mut self) -> Solvers<'_, 'ctx, B> {
        match self {
            Solvers::Scan(context) => Solvers::Scan(context),
            Solvers::Cached(ctx, cache) => Solvers::Cached(ctx, cache),
        }
    }

    pub(super) fn with_path_solver<R>(
        &mut self,
        path: &ResidentPath<B>,
        visit: impl FnOnce(&mut Solver<B>) -> Result<R, ExecError>,
        can_reuse: impl FnOnce(&R) -> bool,
    ) -> Result<R, ExecError> {
        match self {
            Solvers::Scan(context) => context.with_context(|ctx| visit(&mut ScanSolver::open(ctx, path)?.0)),
            Solvers::Cached(ctx, cache) => cache.with(
                (&path.clause_id, path.signature),
                || ScanSolver::open(ctx, path),
                |ScanSolver(solver)| {
                    let outcome = visit(solver)?;
                    assert_eq!(solver.transaction_depth(), 0, "竞争认证遗留了未关闭的事务");
                    Ok(outcome)
                },
                can_reuse,
            ),
        }
    }

    #[cfg(feature = "fuzz-shadow")]
    pub(super) fn with_checkpoint_solver<R>(
        &mut self,
        path: &ResidentPath<B>,
        run: impl FnOnce(&mut Solver<B>) -> Result<R, ExecError>,
        can_reuse: impl FnOnce(&R) -> bool,
    ) -> Result<R, ExecError> {
        self.with_path_solver(
            path,
            |solver| {
                assert_eq!(solver.transaction_depth(), 0, "检查点求解必须在顶层事务外发起");
                let tx = solver.start_transaction();
                let outcome = run(solver);
                solver.rollback_transaction(tx);
                outcome
            },
            can_reuse,
        )
    }
}

#[cfg(test)]
pub(super) fn classify_input<B: BV>(
    input: &Sample,
    mode: Classification,
    paths: &[ResidentPath<B>],
    context: &mut ManagedContext,
    facts: &[FastFacts],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    replay: Option<&dyn Isa>,
) -> Result<Option<Value>, ExecError> {
    let clauses = live_clauses(paths, shared, target);
    let view = ResidentView { paths, facts, clauses: &clauses, decode_env: None };
    classify_with(input, mode, view, Solvers::Scan(context), shared, target, replay)
}

fn bv_matches_bits<B: BV>(bv: B, bits: &str) -> bool {
    let len = bv.len() as usize;
    if bits.len() != len {
        return false;
    }
    let bytes = bits.as_bytes();
    for i in 0..len {
        let bit = bv.slice((len - 1 - i) as u32, 1).unwrap().lower_u64() == 1;
        let expected = match bytes[i] {
            b'0' => false,
            b'1' => true,
            // 非法位串交由 bind/decode 报错，不静默剪枝。
            _ => return true,
        };
        if bit != expected {
            return false;
        }
    }
    true
}

fn mixed_bits_may_match<B: BV>(segments: &[BitsSegment<B>], bits: &str) -> bool {
    let total = bits.len();
    let mut prefix = 0usize;
    let mut first_sym = None;
    for (idx, seg) in segments.iter().enumerate() {
        match seg {
            BitsSegment::Concrete(bv) => {
                let w = bv.len() as usize;
                if prefix + w > total || !bv_matches_bits(*bv, &bits[prefix..prefix + w]) {
                    return false;
                }
                prefix += w;
            }
            BitsSegment::Symbolic(_) => {
                first_sym = Some(idx);
                break;
            }
        }
    }
    let Some(first_sym) = first_sym else {
        return prefix == total;
    };
    let mut suffix_end = total;
    let mut last_sym = first_sym;
    for (idx, seg) in segments.iter().enumerate().skip(first_sym).rev() {
        match seg {
            BitsSegment::Concrete(bv) => {
                let w = bv.len() as usize;
                if suffix_end < prefix + w || !bv_matches_bits(*bv, &bits[suffix_end - w..suffix_end]) {
                    return false;
                }
                suffix_end -= w;
            }
            BitsSegment::Symbolic(_) => {
                last_sym = idx;
                break;
            }
        }
    }
    let middle_concrete: usize = segments[first_sym..=last_sym]
        .iter()
        .filter_map(|seg| match seg {
            BitsSegment::Concrete(bv) => Some(bv.len() as usize),
            BitsSegment::Symbolic(_) => None,
        })
        .sum();
    prefix + middle_concrete <= suffix_end
}

/// 纯内存静态前态兼容检查：仅在数学上必然 UNSAT 时返回 `false`，任何符号项或无法静态判定的结构一律返回 `true`。
pub(super) fn val_may_match<B: BV>(reg_val: &Val<B>, input_val: &Value, shared: &SharedState<B>) -> bool {
    visit_matching_value(reg_val, input_val, shared, &mut |_, _| {})
}

fn visit_matching_value<'a, B: BV>(
    reg_val: &Val<B>,
    input_val: &'a Value,
    shared: &SharedState<B>,
    bind: &mut dyn FnMut(Sym, &'a Value),
) -> bool {
    match reg_val {
        Val::Symbolic(symbol) => {
            bind(*symbol, input_val);
            true
        }
        Val::Poison => false,
        // 只有与分支选择无关的输入才能用于反证。
        Val::Guarded(_, values) => {
            val_may_match(&values.0, input_val, shared) || val_may_match(&values.1, input_val, shared)
        }
        Val::Bits(bv) => match input_val.get("bits").and_then(Value::as_str) {
            Some(bits) => bv_matches_bits(*bv, bits),
            None => true,
        },
        Val::MixedBits(segments) => match input_val.get("bits").and_then(Value::as_str) {
            Some(bits) => mixed_bits_may_match(segments, bits),
            None => true,
        },
        Val::SymBits { cap, .. } => match input_val.get("bits").and_then(Value::as_str) {
            Some(bits) => bits.len() <= *cap as usize,
            None => true,
        },
        Val::Bool(b) => match input_val.get("bool").and_then(Value::as_bool) {
            Some(ib) => *b == ib,
            None => true,
        },
        Val::I64(n) => match input_val.get("i64").and_then(Value::as_str).and_then(|s| s.parse::<i64>().ok()) {
            Some(m) => *n == m,
            None => true,
        },
        Val::I128(n) => match input_val.get("i128").and_then(Value::as_str).and_then(|s| s.parse::<i128>().ok()) {
            Some(m) => *n == m,
            None => true,
        },
        Val::String(s) => match input_val.get("string").and_then(Value::as_str) {
            Some(is) => s == is,
            None => true,
        },
        Val::Enum(e) => match input_val.get("enum").and_then(Value::as_str) {
            Some(name) => zencode::decode(shared.symtab.to_str(e.to_name(shared))) == name,
            None => true,
        },
        Val::Ctor(id, inner) => match (input_val.get("ctor").and_then(Value::as_str), input_val.get("value")) {
            (Some(ctor_name), Some(inner_val)) => {
                zencode::decode(shared.symtab.to_str(*id)) == ctor_name
                    && visit_matching_value(inner, inner_val, shared, bind)
            }
            _ => true,
        },
        Val::Struct(fields) => match input_val.get("struct").and_then(Value::as_object) {
            Some(map) if map.len() == fields.len() => fields.iter().all(|(id, field_val)| {
                let key = zencode::decode(shared.symtab.to_str(*id));
                map.get(&key).is_none_or(|iv| visit_matching_value(field_val, iv, shared, bind))
            }),
            _ => true,
        },
        Val::Vector(vals) => match input_val.get("vector").and_then(Value::as_array) {
            Some(arr) => {
                vals.len() == arr.len() && vals.iter().zip(arr).all(|(v, iv)| visit_matching_value(v, iv, shared, bind))
            }
            None => true,
        },
        Val::List(vals) => match input_val.get("list").and_then(Value::as_array) {
            Some(arr) => {
                vals.len() == arr.len() && vals.iter().zip(arr).all(|(v, iv)| visit_matching_value(v, iv, shared, bind))
            }
            None => true,
        },
        Val::VectorPrefix { slots, .. } => match input_val.get("vector").and_then(Value::as_array) {
            Some(arr) => {
                arr.len() <= slots.len()
                    && slots.iter().zip(arr).all(|(slot, iv)| visit_matching_value(slot, iv, shared, bind))
            }
            None => true,
        },
        _ => true,
    }
}

fn pre_state_may_match<'a, B: BV>(
    path: &ResidentPath<B>,
    input: &'a Sample,
    shared: &SharedState<B>,
    forbidden: Option<&BTreeSet<String>>,
    relocating: Option<&dyn Isa>,
    mut bind: impl FnMut(Sym, &'a Value),
) -> bool {
    for (name, reg_val) in &path.path.pre {
        // 非确定寄存器的任意字段见证都不能用于静态剪枝。位置寄存器在平移后再比较。
        if forbidden.is_some_and(|names| names.contains(name))
            || relocating.is_some_and(|isa| isa.is_program_counter_register(name))
        {
            continue;
        }
        let Some(input_val) = input.pre_registers.get(name) else {
            continue;
        };
        if !visit_matching_value(reg_val, input_val, shared, &mut bind) {
            return false;
        }
    }
    true
}

pub(super) fn classification_row(row: &JudgedSample, clause_id: &str, step_classes: &[super::DagClassKey]) -> Value {
    let mut row = serde_json::to_value(row).unwrap();
    row["clause_id"] = json!(clause_id);
    if !step_classes.is_empty() {
        row["chain_step_classes"] = json!(step_classes);
    }
    canonical_coordinates(&mut row);
    row
}

pub(super) fn classify_with<B: BV>(
    input: &Sample,
    mode: Classification,
    view: ResidentView<'_, B>,
    solvers: Solvers<'_, '_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    replay: Option<&dyn Isa>,
) -> Result<Option<Value>, ExecError> {
    match classify_paths(input, mode, view, solvers, shared, target, replay)? {
        CertifyOutcome::Accepted((row, clause, steps)) => Ok(Some(classification_row(&row, &clause, &steps))),
        CertifyOutcome::Rejected(JudgeReject::AmbiguousCrossPath) => {
            Err(ExecError::Type(format!("输入 {} 被多条路径接纳", input.sample_id), SourceLoc::unknown()))
        }
        CertifyOutcome::Rejected(JudgeReject::PostStateMismatch) if mode == Classification::ExternalCorpus => {
            Err(ExecError::Type("非确定寄存器的联合见证不可达".into(), SourceLoc::unknown()))
        }
        CertifyOutcome::Rejected(_) | CertifyOutcome::Unknown(_) => Ok(None),
    }
}

/// 语料导入和倒接重验共用同一分类、校验及错误边界。
pub(super) fn certify_input<B: BV, T>(
    input: &Sample,
    mode: Classification,
    view: ResidentView<'_, B>,
    solvers: Solvers<'_, '_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    replay: Option<&dyn Isa>,
    allow_prelude: bool,
    check_identity: Option<&str>,
    accept: impl FnOnce(JudgedSample, Vec<super::DagClassKey>, Value) -> T,
) -> CertifyResult<T> {
    let isa = replay.or_else(|| target.sample_isa());
    for path in view.paths {
        if let Err(error) = isla_lib::smt::check_interruptible_query() {
            return CertifyOutcome::from_error(error);
        }
        if input.clause_id.is_empty() || input.clause_id == path.clause_id {
            if let Err(error) = validate_input(input, &path.path.pre, shared, isa, allow_prelude) {
                return Ok(CertifyOutcome::Rejected(JudgeReject::InvalidInput(error)));
            }
        }
    }
    let (row, clause, steps) = match classify_paths(input, mode, view, solvers, shared, target, replay) {
        Ok(CertifyOutcome::Accepted(result)) => result,
        Ok(CertifyOutcome::Rejected(reason)) => return Ok(CertifyOutcome::Rejected(reason)),
        Ok(CertifyOutcome::Unknown(reason)) => return Ok(CertifyOutcome::Unknown(reason)),
        Err(error) => return CertifyOutcome::from_error(error),
    };
    if mode == Classification::ExternalCorpus
        && (input.pre_tags != row.sample.pre_tags || input.post_tags != row.sample.post_tags)
    {
        return Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch));
    }
    let value = Some(classification_row(&row, &clause, &steps));
    if let Some(scenario) = check_identity {
        if let Err(error) = Directory::checked_identity(scenario, input, &value, isa) {
            return Ok(CertifyOutcome::Rejected(JudgeReject::InvalidInput(error)));
        }
    }
    Ok(CertifyOutcome::Accepted(accept(row, steps, value.unwrap())))
}

#[cfg(feature = "fuzz-shadow")]
impl<B: BV> super::shadow::ChainQuery<'_, '_, B> {
    pub fn certify_with_steps(
        &mut self,
        input: &Sample,
        mode: Classification,
    ) -> CertifyResult<(JudgedSample, Vec<super::DagClassKey>)> {
        if let Some(error) = &self.facts_error {
            return CertifyOutcome::from_error(error.clone());
        }
        certify_input(
            input,
            mode,
            ResidentView { paths: &self.paths, facts: &self.facts, clauses: &self.clauses, decode_env: None },
            Solvers::Scan(&mut self.context),
            self.shared,
            self.target,
            Some(self.isa),
            true,
            (mode == Classification::ExternalCorpus).then_some(self.scenario),
            |row, steps, _| (row, steps),
        )
    }
    pub fn certify(&mut self, input: &Sample, mode: Classification) -> CertifyResult<JudgedSample> {
        Ok(match self.certify_with_steps(input, mode)? {
            CertifyOutcome::Accepted((row, _)) => CertifyOutcome::Accepted(row),
            CertifyOutcome::Rejected(reason) => CertifyOutcome::Rejected(reason),
            CertifyOutcome::Unknown(reason) => CertifyOutcome::Unknown(reason),
        })
    }
}

fn classify_paths<B: BV>(
    input: &Sample,
    mode: Classification,
    view: ResidentView<'_, B>,
    mut solvers: Solvers<'_, '_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    replay: Option<&dyn Isa>,
) -> Result<CertifyOutcome<(JudgedSample, String, Vec<super::DagClassKey>)>, ExecError> {
    #[cfg(test)]
    TEST_CLASSIFY_PATHS.set(TEST_CLASSIFY_PATHS.get() + 1);
    let chained = input.shadow.as_ref().is_some_and(|s| s.is_chained());
    let isa = replay.or_else(|| target.sample_isa());
    if chained {
        if super::corpus::validate_sample_prelude(input, isa, true).is_err() {
            return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
        }
        #[cfg(not(feature = "fuzz-shadow"))]
        {
            let _ = (view.clauses, &mut solvers, shared, target, replay, mode);
            return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
        }
        #[cfg(feature = "fuzz-shadow")]
        {
            let Some(isa) = isa else { return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch)) };
            let proved = super::shadow::prove_chain_with_steps_and_context(
                input,
                mode == Classification::ExternalCorpus,
                view,
                shared,
                target,
                isa,
                replay,
                solvers.reborrow(),
            )?;
            return Ok(match proved {
                CertifyOutcome::Accepted(proof) => {
                    let clause = proof.judged.sample.clause_id.clone();
                    CertifyOutcome::Accepted((proof.judged, clause, proof.chain_step_classes))
                }
                CertifyOutcome::Rejected(r) => CertifyOutcome::Rejected(r),
                CertifyOutcome::Unknown(r) => CertifyOutcome::Unknown(r),
            });
        }
    } else {
        super::corpus::validate_sample_prelude(input, isa, true)
            .map_err(|error| ExecError::Type(error, SourceLoc::unknown()))?;
    }
    let mut expanded = installed_input(input, isa);
    let mut classify = |entry: &Sample| classify_step(entry, mode, view, solvers.reborrow(), shared, target, isa, None);
    let mut outcome = classify(&expanded)?;
    // 生成父样本时可以只给寄存器。若首次发现纯写足迹，用它建立安装入口，再独立扫描完整路径池。
    // 已声明的内存（包括显式空初值）绝不能用此次见证改写。
    if let CertifyOutcome::Accepted((_, candidate, _)) = &outcome {
        if mode != Classification::ExternalCorpus
            && input.pre_memory.is_empty()
            && input.post_memory.is_empty()
            && input.checks.written_memory.is_empty()
            && !candidate.sample.pre_memory.is_empty()
            && candidate.sample.pre_memory.iter().all(|cell| cell.value.is_none())
        {
            expanded.pre_memory = installed_input(&candidate.sample, isa).pre_memory;
            outcome = classify(&expanded)?;
        }
    }
    Ok(match outcome {
        CertifyOutcome::Accepted((_, mut row, _)) => {
            if let Some(isa) = isa {
                isa.restore_replay_inputs(input, &mut row.sample);
            }
            if isa.is_some_and(|isa| !isa.layout_allowed(&row.sample)) {
                return Ok(CertifyOutcome::Rejected(JudgeReject::UninstallableLayout));
            }
            // 首次访问为写时具体化只记录空初值。保留输入明确给出的字节，空初值仍按最终写入值安装。
            if row.sample.pre_memory.iter().any(|cell| cell.value.is_none()) {
                let explicit: BTreeMap<_, _> =
                    input.pre_memory.iter().filter_map(|cell| cell.value.map(|byte| (cell.address, byte))).collect();
                for cell in &mut row.sample.pre_memory {
                    if cell.value.is_none() {
                        cell.value = explicit.get(&cell.address).copied();
                    }
                }
            }
            if !installation_matches(&expanded, &row.sample, isa) {
                return Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict));
            }
            let clause = row.sample.clause_id.clone();
            CertifyOutcome::Accepted((row, clause, vec![]))
        }
        CertifyOutcome::Rejected(r) => CertifyOutcome::Rejected(r),
        CertifyOutcome::Unknown(r) => CertifyOutcome::Unknown(r),
    })
}

pub(super) fn installed_input(input: &Sample, isa: Option<&dyn Isa>) -> Sample {
    let mut expanded = input.clone();
    if let Some(platform) = isa.and_then(|isa| isa.installation()) {
        expanded.pre_memory = platform
            .installed_bytes(input)
            .into_iter()
            .map(|(address, b)| MemoryCell { address, bytes: 1, value: Some(b) })
            .collect();
    }
    expanded
}

pub(super) fn installation_matches(installed: &Sample, sample: &Sample, isa: Option<&dyn Isa>) -> bool {
    let actual = installed_input(sample, isa);
    let cells = |cell: &MemoryCell| (cell.address, cell.bytes, cell.value);
    actual.pre_memory.iter().map(cells).eq(installed.pre_memory.iter().map(cells))
        && actual.pre_tags == installed.pre_tags
}

pub(super) type PreservedFields = BTreeMap<String, BTreeSet<Vec<Name>>>;

/// 入口绑定与后缀重验共用完整路径池。先检查子句覆盖，再逐路径核对位置和输入。
pub(super) fn classify_step<B: BV>(
    input: &Sample,
    mode: Classification,
    view: ResidentView<'_, B>,
    mut solvers: Solvers<'_, '_, B>,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    isa: Option<&dyn Isa>,
    forbidden: Option<&BTreeSet<String>>,
) -> Result<CertifyOutcome<(usize, JudgedSample, PreservedFields)>, ExecError> {
    use crate::isarch::resident::PathPositionSemantics as Position;
    use CertifyOutcome::*;
    let ResidentView { paths, facts, clauses, decode_env } = view;
    assert_eq!(paths.len(), facts.len());
    let mut decoded_input = std::borrow::Cow::Borrowed(input);
    if let Some(env) = decode_env {
        if let Some(encoding_bits) =
            input.pre_registers.get("$encoding").and_then(|v| v.get("bits")).and_then(Value::as_str)
        {
            if let Some(decoded) = crate::isarch::exec::decode_concrete_instruction_json(
                encoding_bits,
                &input.pre_registers,
                forbidden,
                shared,
                target,
                env.regs,
                env.lets,
            )? {
                match input.pre_registers.get("$instruction") {
                    Some(existing) => {
                        if !isla_lib::executor::samples::concrete_json_eq(existing, &decoded) {
                            return Ok(Rejected(JudgeReject::NoMatch));
                        }
                    }
                    None => {
                        decoded_input.to_mut().pre_registers.insert("$instruction".into(), decoded);
                    }
                }
            }
        }
    }
    let input = decoded_input.as_ref();
    let slot = isa.and_then(|isa| Some((isa.chain_start_pc(input)?, isa.chain_entry_registers()?.0)));
    // 无编码的通用样本只选择自身子句。有无具体位置都必须检查该语义域的覆盖。
    let scope = (!input.pre_registers.contains_key("$encoding") && !input.clause_id.is_empty())
        .then_some(input.clause_id.as_str());
    if !view.complete_at(slot, scope) {
        return Ok(Unknown(UnknownReason::IncompleteCoverage));
    }
    let mut accepted = None;
    let mut unknown = None;
    let mut rejection = None;
    for (index, (path, fact)) in paths.iter().zip(facts).enumerate() {
        isla_lib::smt::check_interruptible_query()?;
        if scope.is_some_and(|id| id != path.clause_id) {
            continue;
        }
        if !pre_state_may_match(path, input, shared, forbidden, isa, |_, _| {}) {
            continue;
        }
        let clause = &clauses[&path.clause_id];
        let mut local = std::borrow::Cow::Borrowed(input);
        let mut translated = None;
        if slot.is_some_and(|(pc, name)| !clause.position_matches(path.coverage.position, pc, name)) {
            if let (Some((_, name)), Some(isa)) = (slot, isa) {
                let (_, next) = isa.chain_entry_registers().unwrap();
                if path.coverage.position == Position::EntryOnly
                    && clause.coverage.position == Position::Independent
                    && path.pc_independent(shared, isa)
                {
                    if let (Some(Val::Bits(old)), Some(Val::Bits(old_next))) =
                        (path.path.pre.get(name), path.path.pre.get(next))
                    {
                        let len = input.pre_registers["$encoding"]["bits"].as_str().unwrap().len() / 8;
                        if old.lower_u64().checked_add(len as u64) != Some(old_next.lower_u64()) {
                            continue;
                        }
                        for (reg, v) in [(name, old), (next, old_next)] {
                            local.to_mut().pre_registers.insert(
                                reg.into(),
                                json!({"bits":format!("{:0width$b}",v.lower_u64(),width=v.len() as usize)}),
                            );
                        }
                        translated = Some((name, next));
                    }
                }
                if translated.is_none() {
                    unknown = Some(UnknownReason::Relocation);
                    continue;
                }
            }
        }
        // 非确定写的具体见证不能筛掉读取另一取值的路径。未读的常量占位也不约束该见证。
        if let Some(names) = forbidden.filter(|set| !set.is_empty()) {
            for name in names {
                if path.path.pre.get(name).is_some_and(Val::is_concrete) {
                    local.to_mut().pre_registers.remove(name);
                }
            }
            // 链式禁读可能要求按不同字段集重验，只检查平移后的兼容性。
            if !pre_state_may_match(path, &local, shared, forbidden, None, |_, _| {}) {
                continue;
            }
        } else {
            let mut leaves = ahash::AHashMap::new();
            if !pre_state_may_match(path, &local, shared, None, None, |sym, value| {
                #[cfg(test)]
                if let Some(on_bind) = TEST_ON_BIND.take() {
                    on_bind();
                }
                leaves.insert(sym, value);
            }) {
                continue;
            }
            if !leaves.is_empty()
                && path
                    .checkpoint
                    .refutes_input(|sym, ty| {
                        isla_lib::executor::samples::leaf_json_to_exp(ty, leaves.get(&sym)?, shared)
                    })
                    .map_err(scan_error)?
            {
                continue;
            }
        }
        let mut preserved = PreservedFields::new();
        let visit = |solver: &mut Solver<B>| {
            if let Some(names) = forbidden.filter(|set| !set.is_empty()) {
                let (read, partial) = path.register_access_conditions(shared, names);
                if read != Exp::Bool(false) || !partial.is_empty() {
                    let mut known = local.as_ref().clone();
                    known.pre_registers.retain(|name, _| !names.contains(name));
                    if path.path.permits_read(solver, shared, &known, read)? {
                        return Ok(Unknown(UnknownReason::StateConflict));
                    }
                    for (name, fields) in partial {
                        for (field, uncovered) in fields {
                            if uncovered != Exp::Bool(true) {
                                if !path.path.permits_read(solver, shared, &known, uncovered.clone())? {
                                    continue;
                                }
                                // 同一入口下写与不写都可达时，不能用某个模型决定字段来源。
                                let written = Exp::Not(Box::new(uncovered)).eval();
                                if path.path.permits_read(solver, shared, &known, written)? {
                                    return Ok(Unknown(UnknownReason::StateConflict));
                                }
                            }
                            preserved.entry(name.clone()).or_default().insert(field);
                        }
                    }
                }
            }
            let mut tag_writes_allowed = true;
            let consume = |sample: &mut Sample, model: &mut isla_lib::smt::Model<B>| {
                if let Some(platform) = isa.and_then(|isa| isa.installation()) {
                    tag_writes_allowed = path.path.tag_writes_allowed(model, |a| platform.slot_allowed(a, true))?;
                }
                sample.clause_id.clone_from(&path.clause_id);
                sample.shadow.clone_from(&input.shadow);
                sample.isa_state = crate::isarch::samples::isa_state(target, sample, model, shared)?;
                Ok(())
            };
            let mut outcome = path.path.judge_typed(
                solver,
                shared,
                &local,
                &path.records,
                path.signature,
                (mode == Classification::Fast).then_some(fact),
                consume,
            )?;
            if let Accepted(row) = &mut outcome {
                let checks = &mut row.sample.checks;
                preserved.retain(|name, _| checks.written_registers.contains(name));
                checks.nondeterministic_registers.extend(preserved.keys().cloned());
                if !tag_writes_allowed {
                    return Ok(Rejected(JudgeReject::UninstallableLayout));
                }
                if let Some((name, next)) = translated {
                    for reg in [name, next] {
                        row.sample.pre_registers.insert(reg.into(), input.pre_registers[reg].clone());
                        row.sample.post_registers.insert(reg.into(), input.pre_registers[reg].clone());
                    }
                }
                if mode == Classification::ExternalCorpus {
                    let names = &input.checks.nondeterministic_registers;
                    if *names != row.sample.checks.nondeterministic_registers
                        || names.iter().any(|name| {
                            !input.post_registers.get(name).is_some_and(|value| {
                                super::corpus::value_shape(value, path.path.post.get(name), shared)
                            })
                        })
                        || !path.path.check_register_witness(solver, shared, &local)?
                    {
                        return Ok(Rejected(JudgeReject::PostStateMismatch));
                    }
                    for name in names {
                        row.sample.post_registers.get_mut(name).unwrap().clone_from(&input.post_registers[name]);
                    }
                }
            }
            Ok::<_, ExecError>(outcome)
        };
        let outcome = solvers.with_path_solver(path, visit, |outcome| !matches!(outcome, Unknown(_)))?;
        match outcome {
            Accepted(row) => {
                if accepted.is_some() {
                    return Ok(Rejected(JudgeReject::AmbiguousCrossPath));
                }
                accepted = Some((index, row, preserved));
            }
            Unknown(reason) => unknown = Some(reason),
            Rejected(JudgeReject::NoMatch) => (),
            Rejected(reason) => rejection = Some(reason),
        }
    }
    // 最后一条路径也可能在证伪输入时耗尽预算，此后不会再进入循环头。
    isla_lib::smt::check_interruptible_query()?;
    if let Some(reason) = unknown {
        return Ok(Unknown(reason));
    }
    if let Some(reason) = rejection {
        return Ok(if accepted.is_some() { Unknown(UnknownReason::StateConflict) } else { Rejected(reason) });
    }
    Ok(match accepted {
        Some(row) => Accepted(row),
        None => Rejected(JudgeReject::NoMatch),
    })
}

/// 只在当前分类器已返回完整证明后调用。跨 JSON 边界不复制任何认证位。
pub(super) fn record_chain_proof(sample: &mut Sample, installed: bool) {
    if let Some(spec) = sample.shadow.as_mut().filter(|s| s.is_chained()) {
        spec.main_certified = true;
        spec.chain_certified = true;
        spec.actual_certified = true;
        spec.installed = installed;
    }
}

// 只隔离明确拒绝的外部链式序列，保持条目原编号和认证次序。
fn certify_corpus_with<T>(
    corpus: &mut Vec<Sample>,
    isolate_chained: bool,
    rejected: &mut BTreeMap<u64, Value>,
    mut certify: impl FnMut(&Sample) -> CertifyResult<T>,
) -> BackwardChainOutcome<Vec<T>> {
    use BackwardChainOutcome::*;
    let checks = isla_lib::executor::program_control::CheckScope::enter(true);
    let mut rows = Vec::with_capacity(corpus.len());
    let mut updates = rejected.clone();
    let mut skipped = 0;
    for batch in corpus.chunks(MODEL_BATCH_SIZE) {
        for input in batch {
            let row = certify(input);
            if let Err(error @ CertifyFatal::Internal(_)) = row {
                return CancelledOrError(error);
            }
            if isla_lib::executor::program_control::stopping() {
                return CancelledOrError(CertifyFatal::Stopped);
            }
            match row {
                Ok(CertifyOutcome::Accepted(value)) => {
                    rows.push(value);
                    updates.remove(&input.sample_id);
                }
                Ok(CertifyOutcome::Rejected(reason)) => {
                    let error = match reason {
                        JudgeReject::InvalidInput(error) => error,
                        reason => format!("样本 {} 被拒绝：{reason:?}", input.sample_id),
                    };
                    if !isolate_chained || !input.shadow.as_ref().is_some_and(|s| s.is_chained()) {
                        return CancelledOrError(CertifyFatal::InvalidCorpus(error));
                    }
                    skipped += 1;
                    updates.insert(input.sample_id, json!({"sample_id":input.sample_id,"reason":error}));
                }
                Ok(CertifyOutcome::Unknown(reason)) => return Unknown(reason),
                Err(error) => return CancelledOrError(error),
            }
        }
        eprintln!("[FUZZ_PROGRESS] {}", json!({"certified":true,"completed":rows.len()+skipped,"total":corpus.len()}));
    }
    drop(checks);
    *rejected = updates;
    if skipped > 0 {
        corpus.retain(|s| !rejected.contains_key(&s.sample_id));
    }
    if corpus.is_empty() {
        return CancelledOrError(CertifyFatal::InvalidCorpus(incompatible("重认证后没有可用的语料条目")));
    }
    Sat(rows)
}

fn corpus_rows<T>(outcome: BackwardChainOutcome<Vec<T>>) -> Result<Vec<T>, String> {
    use BackwardChainOutcome::*;
    match outcome {
        Sat(rows) => Ok(rows),
        CancelledOrError(CertifyFatal::Stopped) => {
            Err(format!("初始 corpus 认证因 {} 停止，未发布正式文件", stop_reason_label()))
        }
        CancelledOrError(CertifyFatal::InvalidCorpus(error)) => Err(error),
        CancelledOrError(CertifyFatal::Internal(error)) => Err(format!("初始 corpus 认证失败：{error}")),
        Unknown(reason) => Err(format!("初始 corpus 认证未决：{reason:?}")),
        BudgetExhausted { .. } | ProvenUnsat => unreachable!("语料认证不枚举倒接候选"),
    }
}

#[cfg(test)]
fn certify_corpus(
    corpus: &mut Vec<Sample>,
    isolate_chained: bool,
    rejected: &mut BTreeMap<u64, Value>,
    mut certify: impl FnMut(&Sample) -> Result<Option<Value>, String>,
) -> Result<Vec<Option<Value>>, String> {
    corpus_rows(certify_corpus_with(corpus, isolate_chained, rejected, |input| {
        Ok(match certify(input) {
            Ok(row) => CertifyOutcome::Accepted(row),
            Err(error) => CertifyOutcome::Rejected(JudgeReject::InvalidInput(error)),
        })
    }))
}

/// 每个工作线程独占求解状态，按语料原顺序收集类型化认证结果。
pub fn certify_corpus_parallel<T: Send, S, M, F>(
    corpus: &mut Vec<Sample>,
    isolate_chained: bool,
    rejected: &mut BTreeMap<u64, Value>,
    workers: usize,
    make_state: M,
    certify_one: F,
) -> BackwardChainOutcome<Vec<T>>
where
    M: Fn() -> S + Sync,
    F: Fn(&mut S, &Sample) -> CertifyResult<T> + Sync,
{
    if workers <= 1 {
        let mut state = make_state();
        return certify_corpus_with(corpus, isolate_chained, rejected, |input| certify_one(&mut state, input));
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let outcomes: std::sync::Mutex<Vec<Option<CertifyResult<T>>>> =
        std::sync::Mutex::new((0..corpus.len()).map(|_| None).collect());
    std::thread::scope(|scope| {
        let corpus_ref = &*corpus;
        let next = &next;
        let outcomes = &outcomes;
        let make_state = &make_state;
        let certify_one = &certify_one;
        for _ in 0..workers {
            scope.spawn(move || {
                let mut state = make_state();
                let _checks = isla_lib::executor::program_control::CheckScope::enter(true);
                loop {
                    if isla_lib::executor::program_control::stopping() {
                        break;
                    }
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= corpus_ref.len() {
                        break;
                    }
                    let res = certify_one(&mut state, &corpus_ref[idx]);
                    outcomes.lock().unwrap()[idx] = Some(res);
                }
            });
        }
    });
    let mut outcomes = outcomes.into_inner().unwrap();
    for result in &mut outcomes {
        if matches!(result, Some(Err(CertifyFatal::Internal(_)))) {
            return BackwardChainOutcome::CancelledOrError(result.take().unwrap().err().unwrap());
        }
    }
    if outcomes.iter().any(|result| matches!(result, None | Some(Err(CertifyFatal::Stopped)))) {
        return BackwardChainOutcome::CancelledOrError(CertifyFatal::Stopped);
    }
    let mut outcomes = outcomes.into_iter();
    certify_corpus_with(corpus, isolate_chained, rejected, |_| {
        outcomes.next().expect("认证结果与语料行数不一致").expect("已检查全部工作线程结果")
    })
}

pub fn run<B: BV>(
    session: &Session,
    mut paths: Vec<ResidentPath<B>>,
    shared: &SharedState<B>,
    regs: &isla_lib::register::RegisterBindings<B>,
    lets: &isla_lib::ir::Bindings<B>,
    target: &dyn Target<B>,
    threads: usize,
    exploration_seconds: f64,
    mut cache: crate::isarch::path_cache::Run<B>,
    execution_options: &isla_lib::executor::ExecutionOptions,
    witness_seed: Option<u64>,
) -> Result<(), String> {
    assert!(threads > 0);
    let options = &session.options;
    let replay = options.difftest.as_ref().map(|d| d.platform.isa());
    let effective_isa = replay.or_else(|| target.sample_isa());
    paths.sort_by(|a, b| (&a.clause_id, a.signature).cmp(&(&b.clause_id, b.signature)));
    options.target_scope.validate_against_paths(&paths)?;
    if paths.is_empty() {
        if cache.options.write.is_some() {
            crate::isarch::path_cache::save(
                &cache.options,
                &cache.clause,
                cache.coverage.expect("现场探索缺少子句覆盖"),
                &paths,
                &[],
                shared,
                target,
                cache.memory_layout.clone(),
                &cache.summary.json(),
                &crate::isarch::path_cache::current_source(&cache.options),
                &mut Default::default(),
                &cache.stages,
            );
        }
        return super::campaign::finish_empty(options, &cache.summary, &paths, "no-paths", std::time::Duration::ZERO);
    }
    let startup_watchdog =
        options.time_limit_seconds.map(|secs| StartupDeadlineWatchdog::start(Duration::from_secs(secs as u64)));
    let output = &options.output;
    let lazy_prestate = matches!(options.mode, Mode::Campaign) && options.corpus.is_none();
    let mut lazy_seed_paths = Vec::new();
    let mut generated_initial_corpus = None;
    let mut corpus = if options.corpus.is_some() {
        let mut loaded = session.corpus.clone();
        if !options.target_scope.is_empty() {
            loaded
                .retain(|sample| sample.clause_id.is_empty() || options.target_scope.matches_clause(&sample.clause_id));
            if loaded.is_empty() {
                return Err(format!(
                    "外部 --fuzz-corpus 经 --fuzz-target-scope ({}) 过滤后为空，没有任何目标范围内的父种子",
                    options.target_scope.display_list()
                ));
            }
        }
        loaded
    } else if lazy_prestate {
        if cache.loaded.is_none() {
            return Err("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus".into());
        }
        lazy_seed_paths = order_lazy_seed_paths_in_scope(&paths, options.class_limit, &options.target_scope);
        if lazy_seed_paths.is_empty() {
            return super::campaign::finish_empty(
                options,
                &cache.summary,
                &paths,
                "no-corpus",
                std::time::Duration::ZERO,
            );
        }
        eprintln!(
            "[FUZZ_LAZY_PRESTATE] {}",
            json!({
                "skipped_pre_enumeration": true,
                "symbolic_seed_paths": lazy_seed_paths.len(),
                "total_paths": paths.len(),
                "class_limit": options.class_limit,
                "target_scope": options.target_scope.specs(),
            })
        );
        cache.stages.record(
            "initial_corpus_enumeration",
            0.0,
            json!({
                "skipped": true,
                "mode": "lazy_on_demand",
                "symbolic_seed_paths": lazy_seed_paths.len(),
                "total_paths": paths.len(),
                "class_limit": options.class_limit,
                "target_scope": options.target_scope.specs(),
            }),
        );
        Vec::new()
    } else {
        if cache.loaded.is_none() {
            return Err("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus".into());
        }
        let started = Instant::now();
        let path = output.join("initial-corpus.jsonl");
        let temporary_path = output.join("initial-corpus.jsonl.tmp");
        for stale in [&path, &temporary_path] {
            if stale.exists() {
                std::fs::remove_file(stale).expect("删除遗留的初始 corpus 文件失败");
            }
        }
        let writer =
            isla_lib::executor::samples::outputs::SampleOutputs::open(&[isla_lib::config::SampleOutputConfig {
                format: isla_lib::config::SampleOutputFormat::V1Jsonl,
                path: temporary_path.clone(),
            }]);
        let mut limits = execution_options.clone();
        limits.path_merge.merge_enumeration.enabled = true;
        limits.path_merge.merge_enumeration.mode = isla_lib::config::MergeEnumerationMode::Samples;
        limits.path_merge.merge_enumeration.class_cap = Some(1);
        limits.path_merge.merge_enumeration.bounded_class_dfs = true;
        limits.path_merge.merge_enumeration.path_cap = None;
        limits.path_merge.merge_enumeration.sample_stride = 1;
        limits.path_merge.merge_enumeration.enumeration_threads =
            limits.path_merge.merge_enumeration.enumeration_threads.min(threads);
        limits.path_merge.merge_enumeration.max_output_bytes = None;
        let mut context = ManagedContext::new(Config::new());
        let mut enumerations = Vec::new();
        let mut exported = 0;
        let mut stopped_by_class_limit = false;
        let _checks = isla_lib::executor::program_control::CheckScope::enter(true);
        let scoped_refs: Vec<(usize, &ResidentPath<B>)> = paths
            .iter()
            .enumerate()
            .filter(|(_, resident)| options.target_scope.matches_clause(&resident.clause_id))
            .collect();
        let clause_groups = group_paths_by_clause(
            &scoped_refs,
            |(_, resident)| resident.clause_id.as_str(),
            |(_, resident)| resident.path.terminal == isla_lib::executor::samples::Terminal::Normal,
        );
        let total_clauses = clause_groups.len();
        'clauses: for (clause_position, (ordered, normal_count)) in clause_groups.into_iter().enumerate() {
            let clause_budget = remaining_class_limit(options.class_limit, exported).map(|global_remaining| {
                if global_remaining == 0 {
                    0
                } else {
                    per_path_class_limit(global_remaining, total_clauses - clause_position)
                }
            });
            if clause_budget == Some(0) {
                stopped_by_class_limit = true;
                break;
            }
            let mut clause_exported = 0usize;
            for (position, &group_pos) in ordered.iter().enumerate() {
                let path_index = scoped_refs[group_pos].0;
                if isla_lib::executor::program_control::stopping() {
                    drop(writer);
                    std::fs::remove_file(&temporary_path).expect("删除已取消的初始 corpus 临时文件失败");
                    return Err(format!("初始 corpus 枚举因 {} 停止，未将未认证输出作为 corpus", stop_reason_label()));
                }
                let resident = &paths[path_index];
                if let Some(budget) = clause_budget {
                    let remaining = budget.checked_sub(clause_exported).expect("子句初始 corpus 守卫类数不得超过配额");
                    if remaining == 0 {
                        break;
                    }
                    let remaining_paths = remaining_tier_paths(position, normal_count, ordered.len());
                    limits.path_merge.merge_enumeration.path_cap =
                        Some(per_path_class_limit(remaining, remaining_paths));
                }
                use crate::isarch::samples::CachedExport;
                let enumeration = match context.with_solver(&resident.checkpoint, |solver| {
                    crate::isarch::samples::export_cached_path(
                        resident,
                        solver,
                        shared,
                        target,
                        &limits,
                        Some(&writer),
                        None,
                        witness_seed,
                    )
                }) {
                    Ok(CachedExport::Enumerated(enumeration)) => enumeration,
                    Ok(CachedExport::SlotUnsat) => continue,
                    Ok(CachedExport::NotEnumerated) => panic!("初始 corpus 必须开启枚举"),
                    Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => {
                        drop(writer);
                        std::fs::remove_file(&temporary_path).expect("删除已取消的初始 corpus 临时文件失败");
                        return Err(format!(
                            "初始 corpus 枚举因 {} 停止，未将未认证输出作为 corpus",
                            stop_reason_label()
                        ));
                    }
                    Err(error) => panic!("缓存初始 corpus 枚举失败：{error}"),
                };
                let exported_by_path =
                    enumeration["exported_samples"].as_u64().expect("初始 corpus 枚举必须记录导出样本数") as usize;
                clause_exported = clause_exported.checked_add(exported_by_path).expect("子句初始 corpus 守卫类数溢出");
                exported = exported.checked_add(exported_by_path).expect("初始 corpus 守卫类数溢出");
                if let Some(limit) = options.class_limit {
                    assert!(exported <= limit, "初始 corpus 守卫类数不得超过上限");
                    if exported == limit {
                        stopped_by_class_limit = true;
                    }
                }
                enumerations.push(
                    json!({"clause_id":resident.clause_id,"path_signature":resident.signature,"enumeration":enumeration}),
                );
                if exported == options.class_limit.unwrap_or(usize::MAX) {
                    break 'clauses;
                }
            }
        }
        writer.finish();
        let generated = isla_lib::executor::samples::SampleChecker::load(&temporary_path, None)
            .expect("读取生成的初始 corpus 失败")
            .samples;
        assert_eq!(generated.len(), exported, "初始 corpus 条目数必须与枚举导出数一致");
        if generated.is_empty() {
            std::fs::remove_file(&temporary_path).expect("删除空的初始 corpus 临时文件失败");
            if enumerations.iter().any(|row| {
                let result = &row["enumeration"];
                !result["stop_reason"].is_null() || result["path_truncated"] != false
            }) {
                return Err("初始 corpus 枚举未正常完成".into());
            }
            return super::campaign::finish_empty(options, &cache.summary, &paths, "no-corpus", started.elapsed());
        }
        generated_initial_corpus = Some((temporary_path, path, enumerations, stopped_by_class_limit, started));
        generated
    };
    // 枚举和重认证之间的路径索引、DAG 导出单独计时。
    let enumeration = generated_initial_corpus.as_ref().map_or(std::time::Duration::ZERO, |entry| entry.4.elapsed());
    let index_start = Instant::now();
    let mut cache_timing = cache.loaded.as_mut().map(|loaded| std::mem::take(&mut loaded.timing)).unwrap_or_default();
    cache_timing.paths = paths.len();
    if cache.loaded.is_none() || cache.options.export_dag {
        let started = Instant::now();
        cache_timing.dag_replay_seconds = super::dag::export(&paths, shared, output, threads);
        let wall_seconds = started.elapsed().as_secs_f64();
        cache_timing.dag_seconds = (wall_seconds - cache_timing.dag_replay_seconds).max(0.0);
        cache.stages.record("dag", wall_seconds, json!({"paths":paths.len(),"z3_replay_seconds":cache_timing.dag_replay_seconds,"export_seconds":cache_timing.dag_seconds}));
    }
    let facts_started = Instant::now();
    let facts = if let Some(loaded) = &cache.loaded {
        assert_eq!(paths.iter().map(|p| p.signature).collect::<Vec<_>>(), loaded.path_signatures, "缓存路径顺序变化");
        if cache.options.recompute_facts {
            crate::isarch::path_cache::recompute_facts(&paths, &loaded.facts, &mut cache_timing)
        } else {
            crate::isarch::path_cache::restored_facts(&paths, &loaded.facts)
        }
    } else {
        crate::isarch::path_cache::analyze(&paths, &mut cache_timing)
    }
    .map_err(|e| e.to_string())?;
    let live;
    let clauses = if let Some(loaded) = &cache.loaded {
        &loaded.clauses
    } else {
        live = live_clauses(&paths, shared, target);
        &live
    };
    let view = ResidentView { paths: &paths, facts: &facts, clauses, decode_env: Some(DecodeEnv { regs, lets }) };
    cache.stages.record("fast_facts", facts_started.elapsed().as_secs_f64(), json!({"paths":paths.len(),"recomputed":cache.loaded.is_none() || cache.options.recompute_facts,"z3_replay_seconds":cache_timing.facts_replay_seconds,"analysis_seconds":cache_timing.facts_seconds}));
    if cache.options.enabled() {
        let source = crate::isarch::path_cache::current_source(&cache.options);
        if cache.options.write.is_some() {
            crate::isarch::path_cache::save(
                &cache.options,
                &cache.clause,
                cache.coverage.expect("现场探索缺少子句覆盖"),
                &paths,
                &facts,
                shared,
                target,
                cache.memory_layout.clone(),
                &cache.summary.json(),
                &source,
                &mut cache_timing,
                &cache.stages,
            );
        }
        crate::isarch::path_cache::write_provenance(
            output,
            cache.loaded.as_ref().map(|l| &l.manifest),
            &source,
            &cache.options,
        );
    }
    write_json(
        &output.join("path-index.json"),
        &paths
            .iter()
            .zip(&facts)
            .map(|(p, f)| json!({"clause_id":p.clause_id,"path_signature":p.signature,"facts":f}))
            .collect::<Vec<_>>(),
    );
    let index_seconds = index_start.elapsed().as_secs_f64();
    let started = Instant::now();
    #[cfg(feature = "fuzz-ablation")]
    let allow_prelude = options.ablation.prelude_enabled;
    #[cfg(not(feature = "fuzz-ablation"))]
    let allow_prelude = true;
    let external = options.corpus.is_some();
    let isolate_chained = external && matches!(options.mode, Mode::Campaign);
    let mut rejected =
        if isolate_chained { super::report::rejected_chained_sequences(output) } else { BTreeMap::new() };
    let result = if lazy_prestate {
        Ok(Vec::new())
    } else {
        let mode = if external { Classification::ExternalCorpus } else { Classification::Certified };
        let workers = threads.max(1).min(corpus.len().max(1));
        corpus_rows(certify_corpus_parallel(
            &mut corpus,
            isolate_chained,
            &mut rejected,
            workers,
            || ManagedContext::new(Config::for_model()),
            |context, input| {
                let check_identity = (isolate_chained && input.shadow.as_ref().is_some_and(|s| s.is_chained()))
                    .then_some(options.scenario.as_str());
                certify_input(
                    input,
                    mode,
                    view,
                    Solvers::Scan(context),
                    shared,
                    target,
                    replay,
                    allow_prelude,
                    check_identity,
                    |_, _, row| Some(row),
                )
            },
        ))
    };
    let mut corpus_rows = match result {
        Ok(rows) => rows,
        Err(error) => {
            if let Some((temporary_path, ..)) = &generated_initial_corpus {
                std::fs::remove_file(temporary_path).expect("删除认证失败的初始 corpus 临时文件失败");
            }
            return Err(error);
        }
    };
    if external && !options.target_scope.is_empty() {
        let mut filtered_corpus = Vec::with_capacity(corpus.len());
        let mut filtered_rows = Vec::with_capacity(corpus_rows.len());
        for (sample, row) in corpus.into_iter().zip(corpus_rows.into_iter()) {
            let in_scope = row.as_ref().and_then(|r| r["clause_id"].as_str()).map_or_else(
                || options.target_scope.matches_clause(&sample.clause_id),
                |cid| options.target_scope.matches_clause(cid),
            );
            if in_scope {
                filtered_corpus.push(sample);
                filtered_rows.push(row);
            }
        }
        if filtered_corpus.is_empty() {
            return Err(format!(
                "外部 --fuzz-corpus 经认证与 --fuzz-target-scope ({}) 过滤后为空，没有任何目标范围内的父种子",
                options.target_scope.display_list()
            ));
        }
        corpus = filtered_corpus;
        corpus_rows = filtered_rows;
    }
    if isolate_chained {
        write_json(&output.join("rejected-chained-sequence.json"), &rejected.into_values().collect::<Vec<_>>());
    }
    if let Some((temporary_path, _, enumerations, _, _)) = &mut generated_initial_corpus {
        // 枚举阶段只有单个见证。仅新生成的语料在第一次认证时补齐非确定集合，外部语料必须原样复核。
        for (sample, row) in corpus.iter_mut().zip(&corpus_rows) {
            let row = row.as_ref().expect("初始 corpus 的全部样本必须经认证接纳");
            if let Some(names) = row["sample"]["checks"].get("nondeterministic_registers") {
                sample.checks.nondeterministic_registers = serde_json::from_value(names.clone()).unwrap();
                for name in &sample.checks.nondeterministic_registers {
                    sample.post_registers.get_mut(name).unwrap().clone_from(&row["sample"]["post_registers"][name]);
                }
            }
        }
        let class_ids = canonicalize_generated_class_ids(&mut corpus, &corpus_rows, &options.scenario);
        write_lines(temporary_path, &corpus);
        canonicalize_enumeration_class_ids(enumerations, &class_ids);
    }
    let directory = match Directory::reconfirm(&options.scenario, &corpus, &corpus_rows, output, effective_isa) {
        Ok(directory) => directory,
        Err(error) => {
            if let Some((temporary_path, ..)) = &generated_initial_corpus {
                std::fs::remove_file(temporary_path).expect("删除认证失败的初始 corpus 临时文件失败");
            }
            return Err(error);
        }
    };
    // 外部语料的类号只用于定位其来源；认证后所有执行路径均使用本地连续类号。
    for sample in &mut corpus {
        record_chain_proof(sample, replay.is_some());
    }
    let source_corpus = corpus.clone();
    for sample in &mut corpus {
        sample.class_id = Some(directory.local_class_id(sample.sample_id));
        sample.clause_id.clone_from(&directory.entry_identity(sample.sample_id).clause_id);
    }
    if let Some((temporary_path, path, enumerations, stopped_by_class_limit, started)) = generated_initial_corpus.take()
    {
        std::fs::rename(&temporary_path, &path).expect("原子发布初始 corpus 失败");
        if let Some(class_limit) = options.class_limit {
            write_json(
                &output.join("initial-corpus-enumeration.json"),
                &json!({"schema_version":1,"class_limit":class_limit,"stopped_by_class_limit":stopped_by_class_limit,
                    "entries":corpus.len(),"paths":enumerations}),
            );
            cache.stages.record(
                "initial_corpus_enumeration",
                started.elapsed().as_secs_f64(),
                json!({"entries":corpus.len(),"class_cap":1,"sample_stride":1,"class_limit":class_limit,
                    "stopped_by_class_limit":stopped_by_class_limit}),
            );
        } else {
            write_json(&output.join("initial-corpus-enumeration.json"), &enumerations);
            cache.stages.record(
                "initial_corpus_enumeration",
                started.elapsed().as_secs_f64(),
                json!({"entries":corpus.len(),"class_cap":1,"sample_stride":1}),
            );
        }
    }
    for row in corpus_rows.iter_mut().flatten() {
        let identity = directory.identity(&options.scenario, row);
        row["sample"]["class_id"] = json!(directory.classes[&identity].0);
    }
    write_lines(
        &output.join("corpus-judged.jsonl"),
        &corpus_rows.iter().map(|r| r.as_ref().unwrap()).collect::<Vec<_>>(),
    );
    let reconfirm = if lazy_prestate { std::time::Duration::ZERO } else { started.elapsed() };
    let reconfirm_seconds = reconfirm.as_secs_f64();
    cache.stages.record(
        "corpus_certification",
        reconfirm_seconds,
        json!({"entries":corpus.len(),"certified":!lazy_prestate,"skipped":lazy_prestate}),
    );
    if isla_lib::executor::program_control::soft_stop_active() {
        return Err(format!("启动阶段因 {} 停止，未进入后续执行", stop_reason_label()));
    }
    // 启动与认证阶段完成后立即卸载启动看门狗并清除软停止：
    // Campaign 将启用独立完整时限，JudgeOnly/ReplayLog 也不再残留后台线程。
    drop(startup_watchdog);
    if matches!(options.mode, Mode::Campaign) {
        cache_timing.to_campaign_seconds = cache.started.elapsed().as_secs_f64();
        write_json(&output.join("path-cache-timing.json"), &cache_timing);
        eprintln!("[PATH_CACHE_READY] {}", serde_json::to_string(&cache_timing).unwrap());
        cache.stages.record("campaign_start", 0.0, json!({"to_campaign_seconds":cache_timing.to_campaign_seconds}));
        let initial_chain_classes: BTreeMap<u64, Vec<super::dag_coverage::DagClassKey>> = corpus
            .iter()
            .zip(&corpus_rows)
            .filter_map(|(sample, row)| {
                let row = row.as_ref()?;
                let parsed = super::dag_coverage::parse_chain_step_classes(row);
                (!parsed.is_empty()).then_some((sample.sample_id, parsed))
            })
            .collect();
        let timing = super::campaign::run_with_chain_classes(
            options,
            session.campaign_history(),
            &corpus,
            &source_corpus,
            &directory,
            &initial_chain_classes,
            view,
            shared,
            target,
            &lazy_seed_paths,
            #[cfg(test)]
            &mut super::campaign::tests::NoModel,
            threads,
            enumeration + reconfirm,
        )?;
        write_json(
            &output.join("timing.json"),
            &json!({"threads":threads,"exploration_seconds":exploration_seconds,
            "index_seconds":index_seconds,"reconfirm_seconds":reconfirm_seconds,
            "lazy_prestate":timing["lazy_prestate"],"auto_balance":timing["auto_balance"],
            "dag_coverage":timing["dag_coverage"],"campaign":timing}),
        );
        cache.stages.record(
            "campaign_end",
            timing["campaign_seconds"].as_f64().unwrap(),
            json!({"mutants":timing["mutants"],"corpus":corpus.len(),"corpus_added":timing["corpus_added"],
                "dag_coverage":timing["dag_coverage"]}),
        );
        eprintln!(
            "[FUZZ_COMPLETE] {}",
            json!({"corpus":corpus.len(),"corpus_added":timing["corpus_added"],"mutants":timing["mutants"],
                "dag_coverage":timing["dag_coverage"]})
        );
        return Ok(());
    }
    let (input_tx, input_rx) = crossbeam::channel::bounded::<Job>(threads * 2);
    let (output_tx, output_rx) = crossbeam::channel::unbounded();
    let (ready_tx, ready_rx) = crossbeam::channel::unbounded();
    std::thread::scope(|scope| {
        let restore = Instant::now();
        for _ in 0..threads {
            let input_rx = input_rx.clone();
            let output_tx = output_tx.clone();
            let ready_tx = ready_tx.clone();
            scope.spawn(move || {
                let work = catch_unwind(AssertUnwindSafe(|| {
                    let mut context = ManagedContext::new(Config::for_model());
                    ready_tx.send(()).unwrap();
                    for (index, input, certified) in input_rx {
                        let accepted = classify_with(
                            &input,
                            Classification::for_mutant(certified),
                            view,
                            Solvers::Scan(&mut context),
                            shared,
                            target,
                            replay,
                        )
                        .expect("fuzz 判定失败");
                        if output_tx.send(Ok((index, accepted))).is_err() {
                            break;
                        }
                    }
                }));
                if let Err(panic) = work {
                    let _ = output_tx.send(Err(panic));
                }
            });
        }
        drop(input_rx);
        drop(output_tx);
        drop(ready_tx);
        for _ in 0..threads {
            crossbeam::channel::select! {
                recv(ready_rx) -> ready => ready.expect("恢复线程异常退出"),
                recv(output_rx) -> result => resume_unwind(result.expect("恢复线程异常退出").expect_err("提交前不应产生模型判定结果")),
            }
        }
        let restore_seconds = restore.elapsed().as_secs_f64();
        cache_timing.replay_seconds = restore_seconds;
        cache.stages.record("checkpoint_restore", restore_seconds, json!({"threads":threads,"paths":paths.len()}));
        let mut executor = ModelExecutor { input: input_tx, output: output_rx, pending: 0 };
        cache_timing.to_campaign_seconds = cache.started.elapsed().as_secs_f64();
        write_json(&output.join("path-cache-timing.json"), &cache_timing);
        eprintln!("[PATH_CACHE_READY] {}", serde_json::to_string(&cache_timing).unwrap());
        cache.stages.record("campaign_start", 0.0, json!({"to_campaign_seconds":cache_timing.to_campaign_seconds}));
        let started = Instant::now();
        let (samples, records, audit) = super::replay::prepare(options, &corpus, &source_corpus, effective_isa);
        write_json(&output.join("input-audit.json"), &audit);
        let mut judged = classify(&mut executor, &samples, options.certify_all, MODEL_BATCH_SIZE);
        let judge_seconds = started.elapsed().as_secs_f64();
        let mut dag_coverage =
            super::dag_coverage::DagCoverageTracker::from_resident_paths(&paths).expect("常驻路径 DAG 守卫结构非法");
        for row in judged.iter_mut().flatten() {
            let identity = directory.identity(&options.scenario, row);
            row["sample"]["class_id"] = json!(directory.classes.get(&identity).map(|(class_id, _)| class_id));
            let chain_steps = super::dag_coverage::parse_chain_step_classes(row);
            let payload_classes = super::dag_coverage::collect_payload_classes(Some(&identity), &chain_steps);
            dag_coverage.record_testcase(&payload_classes);
        }
        let dag_coverage_json = dag_coverage.to_json();
        write_json(&output.join("dag-coverage.json"), &dag_coverage_json);
        super::report::write(options, effective_isa, &directory, &samples, &records, &judged);
        write_json(
            &output.join("timing.json"),
            &json!({"threads":threads,"exploration_seconds":exploration_seconds,"index_seconds":index_seconds,"restore_seconds":restore_seconds,"reconfirm_seconds":reconfirm_seconds,"judge_seconds":judge_seconds,"loop_seconds":started.elapsed().as_secs_f64(),"dag_coverage":dag_coverage_json}),
        );
        cache.stages.record(
            "campaign_end",
            started.elapsed().as_secs_f64(),
            json!({"mutants":samples.len(),"corpus":corpus.len(),"dag_coverage":dag_coverage_json}),
        );
        eprintln!(
            "[FUZZ_COMPLETE] {}",
            json!({"corpus":corpus.len(),"mutants":samples.len(),"judge_seconds":judge_seconds,"dag_coverage":dag_coverage_json})
        );
    });
    Ok(())
}

#[cfg(test)]
pub(super) fn test_executor_order() {
    let (input_tx, input_rx) = crossbeam::channel::unbounded();
    let (output_tx, output_rx) = crossbeam::channel::unbounded();
    let mut executor = ModelExecutor { input: input_tx, output: output_rx, pending: 0 };
    let sample = super::tests::example_sample();
    executor.submit(vec![(0, sample.clone(), false), (1, sample, false)]);
    assert_eq!(input_rx.recv().unwrap().0, 0);
    assert_eq!(input_rx.recv().unwrap().0, 1);
    output_tx.send(Ok((1, Some(json!({"sample_id":1}))))).unwrap();
    output_tx.send(Ok((0, None))).unwrap();
    let rows = executor.drain();
    assert_eq!(rows[0].0, 0);
    assert_eq!(rows[1].0, 1);
    assert_eq!(executor.pending, 0);

    // 另一个发送端仍存活时，主线程也必须先清空进行中计数，再报告原始异常。
    let live_sender = output_tx.clone();
    executor.submit(vec![(2, super::tests::example_sample(), false)]);
    assert_eq!(input_rx.recv().unwrap().0, 2);
    output_tx.send(Err(Box::new("判定夹具异常"))).unwrap();
    let error = catch_unwind(AssertUnwindSafe(|| executor.drain())).unwrap_err();
    assert_eq!(*error.downcast::<&str>().unwrap(), "判定夹具异常");
    assert_eq!(executor.pending, 0);
    drop(live_sender);
}

#[cfg(test)]
#[test]
fn 初始_corpus_类数上限按剩余额度精确分配() {
    assert_eq!(remaining_class_limit(None, 7), None);
    assert_eq!(remaining_class_limit(Some(3), 0), Some(3));
    assert_eq!(remaining_class_limit(Some(3), 2), Some(1));
    assert_eq!(remaining_class_limit(Some(3), 3), Some(0));
    assert_eq!(per_path_class_limit(32, 14), 3);
    assert_eq!(per_path_class_limit(4, 14), 1);
    assert_eq!(per_path_class_limit(10, 5), 2);
    assert_eq!(remaining_tier_paths(0, 2, 14), 2);
    assert_eq!(remaining_tier_paths(1, 2, 14), 1);
    assert_eq!(remaining_tier_paths(2, 2, 14), 12);
    assert_eq!(remaining_tier_paths(0, 0, 14), 14);
    assert_eq!(order_paths_normal_first(&[false, true, false, true], |&normal| normal), vec![1, 3, 0, 2]);
    let mixed = [("zRTYPE", true), ("zLOAD", false), ("zC_ADD", true), ("zLOAD", false), ("zRTYPE", true)];
    assert_eq!(
        group_paths_by_clause(&mixed, |(clause, _)| clause, |(_, normal)| *normal),
        vec![(vec![2], 1), (vec![1, 3], 0), (vec![0, 4], 2)]
    );
    assert!(!isla_lib::config::MergeEnumerationConfig::default().bounded_class_dfs);
}

#[cfg(test)]
#[test]
fn 初始_corpus_报告与正式语料共用规范类号() {
    let mut samples = vec![super::tests::example_sample(); 4];
    for (sample, (path_signature, class_id)) in samples.iter_mut().zip([(20, 0), (10, 0), (10, 1), (10, 2)]) {
        sample.path_signature = path_signature;
        sample.class_id = Some(class_id);
    }
    let rows = vec![
        Some(json!({"path_signature":20,"guard_vector":"1"})),
        Some(json!({"path_signature":10,"guard_vector":"1111"})),
        Some(json!({"path_signature":10,"guard_vector":"0001"})),
        Some(json!({"path_signature":10,"guard_vector":"1011"})),
    ];
    let class_ids = canonicalize_generated_class_ids(&mut samples, &rows, "固定夹具");
    assert_eq!(samples.iter().map(|sample| sample.class_id).collect::<Vec<_>>(), [Some(0), Some(2), Some(0), Some(1)]);

    let mut enumerations = vec![
        json!({"path_signature":20,"enumeration":{"guard_classes":[{"class_id":0}]}}),
        json!({"path_signature":10,"enumeration":{"guard_classes":[{"class_id":0},{"class_id":1},{"class_id":2}]}}),
    ];
    canonicalize_enumeration_class_ids(&mut enumerations, &class_ids);
    assert_eq!(
        enumerations,
        vec![
            json!({"path_signature":20,"enumeration":{"guard_classes":[{"class_id":0}]}}),
            json!({"path_signature":10,"enumeration":{"guard_classes":[{"class_id":2},{"class_id":0},{"class_id":1}]}}),
        ]
    );
}

#[cfg(test)]
#[test]
fn 续跑隔离失效链式序列并保留有效样本() {
    let mut valid = super::tests::example_sample();
    valid.sample_id = 98;
    let mut invalid = valid.clone();
    invalid.sample_id = 99;
    invalid.shadow =
        Some(isla_lib::executor::samples::ShadowSpec { chained_suffix: vec![vec![0]; 2], ..Default::default() });
    let mut corpus = vec![invalid.clone(), valid];
    let mut rejected = BTreeMap::new();
    let rows = certify_corpus(&mut corpus, true, &mut rejected, |sample| {
        if sample.sample_id == 99 {
            Err("拒绝签发".into())
        } else {
            Ok(Some(json!(1)))
        }
    })
    .unwrap();
    assert_eq!(rows, vec![Some(json!(1))]);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [98]);
    assert_eq!(rejected, BTreeMap::from([(99, json!({"sample_id":99,"reason":"拒绝签发"}))]));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = std::env::temp_dir().join(format!("rejected-chained-sequence-{nonce}"));
    std::fs::create_dir(&output).unwrap();
    write_json(&output.join("rejected-chained-sequence.json"), &rejected.values().collect::<Vec<_>>());
    assert_eq!(super::report::next_sample_id(&output, &output.join("difftest"), &corpus, None), 100);
    let mut previous = super::report::rejected_chained_sequences(&output);
    certify_corpus(&mut corpus, true, &mut previous, |_| Ok(Some(json!(1)))).unwrap();
    assert_eq!(previous, rejected);
    corpus.push(invalid);
    certify_corpus(&mut corpus, true, &mut previous, |_| Ok(Some(json!(1)))).unwrap();
    assert!(previous.is_empty());
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [98, 99]);
    std::fs::remove_dir_all(output).unwrap();
    assert_eq!(
        certify_corpus(&mut corpus, true, &mut rejected, |_| Err("主指令不兼容".into())),
        Err("主指令不兼容".into())
    );
}

#[cfg(test)]
#[test]
fn 按需_prestate_符号路径队列按子句轮转且正常终态优先并遵守上限() {
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::{SamplePath, Terminal},
        smt::{checkpoint, Config, Context, Solver},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cp = checkpoint(&mut solver);
    let make = |clause_id: &str, signature: u64, terminal: Terminal| ResidentPath {
        coverage: Default::default(),
        clause_id: clause_id.into(),
        signature,
        checkpoint: cp.clone(),
        path: SamplePath {
            terminal,
            pre: Default::default(),
            post: Default::default(),
            result: isla_lib::ir::Val::Unit,
            memory: Vec::new(),
            memory_guards: Default::default(),
            register_write_guards: Default::default(),
        },
        records: Vec::new().into(),
        pure_definitions: Vec::new(),
    };
    let paths = vec![
        make("zLOAD", 1, Terminal::SailException { throw_location: "trap".into() }),
        make("zLOAD", 2, Terminal::Normal),
        make("zLOAD", 3, Terminal::ExecutionError { message: "err".into(), location: String::new() }),
        make("zSTORE", 10, Terminal::Normal),
        make("zSTORE", 11, Terminal::Normal),
        make("zSTORE", 12, Terminal::SailException { throw_location: "trap".into() }),
    ];
    // 可执行路径：zLOAD=[1(exc), 2(norm)]（共2条），zSTORE=[10(norm), 11(norm), 12(exc)]（共3条）。
    // 子句按路径数升序排列（zLOAD 在前、zSTORE 在后），正常终态先跨子句轮转，再异常终态跨子句轮转。
    assert_eq!(order_lazy_seed_paths(&paths, None), vec![1, 3, 4, 0, 5]);
    assert_eq!(order_lazy_seed_paths(&paths, Some(3)), vec![1, 3, 4]);
    assert_eq!(order_lazy_seed_paths(&paths, Some(1)), vec![1]);
}

#[cfg(test)]
#[test]
fn startup_deadline_watchdog_triggers_soft_stop_and_clears_on_drop() {
    if !super::campaign::tests::run_in_program_control_process(concat!(
        module_path!(),
        "::startup_deadline_watchdog_triggers_soft_stop_and_clears_on_drop"
    )) {
        return;
    }
    let _checks = isla_lib::executor::program_control::CheckScope::enter(true);
    {
        let _watchdog = StartupDeadlineWatchdog::start(Duration::from_millis(25));
        let wait_start = Instant::now();
        while !isla_lib::executor::program_control::soft_stop_active() {
            assert!(wait_start.elapsed() < Duration::from_secs(2), "启动看门狗超时未触发软停止");
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(isla_lib::executor::program_control::stopping());
        assert_eq!(isla_lib::executor::program_control::reason(), None);
        assert_eq!(stop_reason_label(), "time-limit");
    }
    assert!(!isla_lib::executor::program_control::soft_stop_active());
    assert!(!isla_lib::executor::program_control::stopping());
}

#[cfg(test)]
#[test]
fn startup_deadline_aborts_certify_corpus_with_time_limit_reason() {
    if !super::campaign::tests::run_in_program_control_process(concat!(
        module_path!(),
        "::startup_deadline_aborts_certify_corpus_with_time_limit_reason"
    )) {
        return;
    }
    let _checks = isla_lib::executor::program_control::CheckScope::enter(true);
    let _watchdog = StartupDeadlineWatchdog::start(Duration::from_millis(20));
    let mut corpus = vec![super::tests::example_sample(); 4];
    for (idx, sample) in corpus.iter_mut().enumerate() {
        sample.sample_id = idx as u64;
    }
    let mut rejected = BTreeMap::new();
    let mut seen = 0usize;
    let err = certify_corpus(&mut corpus, false, &mut rejected, |_| {
        seen += 1;
        std::thread::sleep(Duration::from_millis(30));
        Ok(Some(json!(1)))
    })
    .unwrap_err();
    assert_eq!(err, "初始 corpus 认证因 time-limit 停止，未发布正式文件");
    assert!(seen < corpus.len(), "看门狗应在处理完全部样本前提前中止认证，实际已处理 {seen}");
}

#[cfg(test)]
#[test]
fn merge_enumeration_respects_soft_stop_during_unbounded_dfs() {
    use isla_lib::{
        bitvector::b64::B64,
        config::MergeEnumerationMode,
        executor::{ExecutionOptions, MergeEnumeration, TaskState},
        ir::{Symtab, Val},
        smt::{Config, Context, Solver},
    };
    if !super::campaign::tests::run_in_program_control_process(concat!(
        module_path!(),
        "::merge_enumeration_respects_soft_stop_during_unbounded_dfs"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let _checks = isla_lib::executor::program_control::CheckScope::enter(true);
    let _watchdog = StartupDeadlineWatchdog::start(Duration::ZERO);
    let wait_start = Instant::now();
    while !isla_lib::executor::program_control::soft_stop_active() {
        assert!(wait_start.elapsed() < Duration::from_secs(2), "零时限看门狗未触发软停止");
        std::thread::sleep(Duration::from_millis(2));
    }
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let shared = SharedState::<B64>::empty(Symtab::new());
    let mut limits = ExecutionOptions::default();
    limits.path_merge.merge_enumeration.enabled = true;
    limits.path_merge.merge_enumeration.mode = MergeEnumerationMode::Samples;
    limits.path_merge.merge_enumeration.class_cap = Some(1);
    limits.path_merge.merge_enumeration.bounded_class_dfs = true;
    limits.path_merge.merge_enumeration.path_cap = None;
    limits.path_merge.merge_enumeration.sample_stride = 1;
    let state = TaskState::new().with_execution_options(limits);
    let result = MergeEnumeration { records: &[], pure_definitions: &[], signature: 7 }.enumerate_merges_output_with(
        &mut solver,
        &state,
        &shared,
        &Val::Unit,
        &|_, _, _, _, _| Ok(()),
        None,
        false,
        None,
    );
    assert!(matches!(result, Err(ExecError::ProgramStopped)), "软停止后初始语料枚举必须立即返回 ProgramStopped");
}

#[cfg(test)]
#[test]
fn multi_worker_certify_corpus_soft_stop_does_not_reject_chained() {
    if !super::campaign::tests::run_in_program_control_process(concat!(
        module_path!(),
        "::multi_worker_certify_corpus_soft_stop_does_not_reject_chained"
    )) {
        return;
    }
    // 故意不在主线程手动进入 CheckScope，验证 certify_corpus_parallel/certify_corpus_with 自行启用检查。
    let _watchdog = StartupDeadlineWatchdog::start(Duration::from_millis(25));
    let mut base = super::tests::example_sample();
    base.shadow =
        Some(isla_lib::executor::samples::ShadowSpec { chained_suffix: vec![vec![0]; 2], ..Default::default() });
    let mut corpus = vec![base; 4];
    for (idx, sample) in corpus.iter_mut().enumerate() {
        sample.sample_id = 100 + idx as u64;
    }
    let mut rejected = BTreeMap::new();
    let err = corpus_rows(certify_corpus_parallel(
        &mut corpus,
        true,
        &mut rejected,
        2,
        || (),
        |_, sample| {
            if sample.sample_id == 100 {
                return Ok(CertifyOutcome::Accepted(Some(json!(1))));
            }
            let wait_start = Instant::now();
            while !isla_lib::executor::program_control::stopping() {
                assert!(wait_start.elapsed() < Duration::from_secs(2), "工作线程未感知启动看门狗软停止");
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(CertifyFatal::Stopped)
        },
    ))
    .unwrap_err();
    assert_eq!(err, "初始 corpus 认证因 time-limit 停止，未发布正式文件");
    assert!(rejected.is_empty(), "软停止中止认证不得把链式序列样本写入 rejected 映射：{rejected:?}");
    assert_eq!(corpus.len(), 4);
}

#[cfg(test)]
#[test]
fn 竞争认证不把守卫分支中的符号当作无条件绑定() {
    let shared = SharedState::<isla_lib::bitvector::b64::B64>::empty(isla_lib::ir::Symtab::new());
    let direct = Sym::from_u32(1);
    let guarded = Val::Guarded(Sym::from_u32(2), Box::new((Val::Symbolic(Sym::from_u32(3)), Val::Bool(false))));
    let reg = Val::Vector(vec![Val::Symbolic(direct), guarded]);
    let input = json!({"vector":[{"bool":true},{"bool":false}]});
    let mut bindings = Vec::new();
    assert!(visit_matching_value(&reg, &input, &shared, &mut |sym, value| bindings.push((sym, value))));
    assert_eq!(bindings, [(direct, &input["vector"][0])]);
}

#[cfg(test)]
#[test]
fn 竞争认证只跳过前态已证伪的断言() {
    let ([mut path], facts) = super::tests::two_bit_input_path();
    let Val::Symbolic(high) = path.path.result else { unreachable!() };
    path.checkpoint = path
        .checkpoint
        .with_extra_assertions(vec![Exp::Eq(Box::new(Exp::Var(high)), Box::new(isla_lib::smt::smtlib::bits64(1, 1)))]);
    let paths = [path];
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::input_plan_tests::TestTarget::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let mut input = super::tests::example_sample();
    input.pre_memory.clear();
    let mut ctx = ManagedContext::new(Config::for_model());
    let mut classify = |sample: &Sample, forbidden: Option<&BTreeSet<String>>| {
        classify_step(
            sample,
            Classification::Certified,
            view,
            Solvers::Scan(&mut ctx),
            &shared,
            &target,
            None,
            forbidden,
        )
        .unwrap()
    };
    TEST_SCAN.set((0, 0, 0));
    input.pre_registers.insert("x".into(), json!({"bits":"01"}));
    for forbidden in [None, Some(&BTreeSet::new())] {
        assert!(matches!(classify(&input, forbidden), CertifyOutcome::Rejected(JudgeReject::NoMatch)));
        assert_eq!(TEST_SCAN.get(), (0, 0, 0));
    }
    TEST_ON_BIND.set(Some(|| panic!("禁读集合非空时不应收集 x")));
    let forbidden = BTreeSet::from(["other".to_owned()]);
    assert!(matches!(classify(&input, Some(&forbidden)), CertifyOutcome::Rejected(JudgeReject::NoMatch)));
    TEST_ON_BIND.take();
    assert_eq!(TEST_SCAN.get(), (0, 1, 1));
    input.pre_registers.insert("x".into(), json!({"bits":"10"}));
    assert!(matches!(classify(&input, None), CertifyOutcome::Accepted(_)));
    input.pre_registers.remove("x");
    assert!(matches!(classify(&input, None), CertifyOutcome::Unknown(UnknownReason::MissingInput)));
    assert_eq!(TEST_SCAN.get(), (0, 1, 3));
}

#[cfg(test)]
#[test]
fn 竞争认证前态证伪停止时不打开或缓存求解器() {
    use isla_lib::executor::program_control::{request_soft_stop, CheckScope, SoftStopGuard};
    if !super::campaign::tests::run_in_program_control_process(concat!(
        module_path!(),
        "::竞争认证前态证伪停止时不打开或缓存求解器"
    )) {
        return;
    }
    let (paths, facts) = super::tests::two_bit_input_path();
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::input_plan_tests::TestTarget::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    let mut input = super::tests::example_sample();
    input.pre_memory.clear();
    // 最后一条路径的位宽不匹配，若丢失停止信号，完整判定会在查询前拒绝输入。
    input.pre_registers.insert("x".into(), json!({"bits":"1"}));
    TEST_SCAN.set((0, 0, 0));
    let mut classify = |sample: &Sample| {
        classify_step(
            sample,
            Classification::Certified,
            view,
            Solvers::Cached(&ctx, &mut cache),
            &shared,
            &target,
            None,
            None,
        )
    };
    let guard = SoftStopGuard::new();
    let checks = CheckScope::enter(true);
    TEST_ON_BIND.set(Some(request_soft_stop));
    assert!(matches!(classify(&input), Err(ExecError::ProgramStopped)));
    assert_eq!(TEST_SCAN.get(), (0, 0, 0));
    drop(checks);
    drop(guard);
    // 停止解除后的首次认证必须重新构造，只有完整求解器可以复用。
    for bits in ["01", "10"] {
        input.pre_registers.insert("x".into(), json!({"bits":bits}));
        assert!(matches!(classify(&input), Ok(CertifyOutcome::Accepted(_))));
        assert_eq!(TEST_SCAN.get(), (1, 1, 1));
    }
}

#[cfg(test)]
#[test]
fn 竞争认证缺失输入后重建并继续复用() {
    let (paths, facts) = super::tests::two_bit_input_path();
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::input_plan_tests::TestTarget::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    let mut input = super::tests::example_sample();
    input.pre_memory.clear();
    TEST_SCAN.set((0, 0, 0));
    let mut classify = |input: &Sample| {
        classify_step(
            input,
            Classification::Certified,
            view,
            Solvers::Cached(&ctx, &mut cache),
            &shared,
            &target,
            None,
            None,
        )
        .unwrap()
    };
    assert!(matches!(classify(&input), CertifyOutcome::Unknown(UnknownReason::MissingInput)));
    assert_eq!(TEST_SCAN.get(), (0, 1, 1));
    for bits in ["01", "10"] {
        input.pre_registers.insert("x".into(), json!({"bits": bits}));
        assert!(matches!(classify(&input), CertifyOutcome::Accepted(_)));
        assert_eq!(TEST_SCAN.get(), (1, 1, 2));
    }
}

#[cfg(test)]
#[test]
fn classify_input_prunes_incompatible_sibling_paths_without_opening_solver() {
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::SamplePath,
        ir::Symtab,
        smt::{checkpoint, Context, EnumId, EnumMember},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

    let mut symtab = Symtab::new();
    let enum_ty = symtab.intern("zMode");
    let mode_a = symtab.intern("zModeA");
    let mode_b = symtab.intern("zModeB");
    let ctor_load = symtab.intern("zLOAD");
    let ctor_store = symtab.intern("zSTORE");
    let mut shared = SharedState::<B64>::empty(symtab);
    shared.type_info.enums.insert(enum_ty, vec![mode_a, mode_b]);
    shared.type_info.enum_members.insert(mode_a, (0, 2, enum_ty));
    shared.type_info.enum_members.insert(mode_b, (1, 2, enum_ty));
    let target = crate::isarch::input_plan_tests::TestTarget::default();

    let ctx = Context::new(Config::for_model());
    let mut s_match = Solver::<B64>::new(&ctx);
    let mid_sym = s_match.declare_bitvector(4, SourceLoc::unknown());
    let cp_match = checkpoint(&mut s_match);

    let mut s_empty = Solver::<B64>::new(&ctx);
    let cp_empty = checkpoint(&mut s_empty);

    let mk_path = |sig: u64, pre: BTreeMap<String, Val<B64>>, cp| ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(5),
        clause_id: "zTEST".into(),
        signature: sig,
        path: SamplePath {
            terminal: Default::default(),
            pre: pre.clone(),
            post: pre,
            result: Val::Bool(true),
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        },
        records: Default::default(),
        pure_definitions: Default::default(),
        checkpoint: cp,
    };

    let enum_a = Val::Enum(EnumMember { enum_id: EnumId::from_name(enum_ty), member: 0 });
    let enum_b = Val::Enum(EnumMember { enum_id: EnumId::from_name(enum_ty), member: 1 });
    let matching_enc = Val::MixedBits(vec![
        BitsSegment::Concrete(B64::new(0b10, 2)),
        BitsSegment::Symbolic(mid_sym),
        BitsSegment::Concrete(B64::new(0b11, 2)),
    ]);
    let wrong_enc = Val::MixedBits(vec![
        BitsSegment::Concrete(B64::new(0b10, 2)),
        BitsSegment::Symbolic(mid_sym),
        BitsSegment::Concrete(B64::new(0b01, 2)),
    ]);

    let paths = vec![
        // 0: 具体 Bits 矛盾 -> 静态剪枝，不打开求解器
        mk_path(
            1,
            BTreeMap::from([
                ("r_bits".into(), Val::Bits(B64::new(0b1111, 4))),
                ("r_enum".into(), enum_a.clone()),
                ("$encoding".into(), matching_enc.clone()),
                ("$instruction".into(), Val::Ctor(ctor_load, Box::new(Val::Unit))),
            ]),
            cp_empty.clone(),
        ),
        // 1: Enum 矛盾 -> 静态剪枝，不打开求解器
        mk_path(
            2,
            BTreeMap::from([
                ("r_bits".into(), Val::Bits(B64::new(0b0101, 4))),
                ("r_enum".into(), enum_b),
                ("$encoding".into(), matching_enc.clone()),
                ("$instruction".into(), Val::Ctor(ctor_load, Box::new(Val::Unit))),
            ]),
            cp_empty.clone(),
        ),
        // 2: MixedBits 尾部编码段矛盾 -> 静态剪枝，不打开求解器
        mk_path(
            3,
            BTreeMap::from([
                ("r_bits".into(), Val::Bits(B64::new(0b0101, 4))),
                ("r_enum".into(), enum_a.clone()),
                ("$encoding".into(), wrong_enc),
                ("$instruction".into(), Val::Ctor(ctor_load, Box::new(Val::Unit))),
            ]),
            cp_empty.clone(),
        ),
        // 3: $instruction 构造器矛盾 -> 静态剪枝，不打开求解器
        mk_path(
            4,
            BTreeMap::from([
                ("r_bits".into(), Val::Bits(B64::new(0b0101, 4))),
                ("r_enum".into(), enum_a.clone()),
                ("$encoding".into(), matching_enc.clone()),
                ("$instruction".into(), Val::Ctor(ctor_store, Box::new(Val::Unit))),
            ]),
            cp_empty,
        ),
        // 4: 完全兼容 -> 唯一允许打开求解器的路径
        mk_path(
            5,
            BTreeMap::from([
                ("r_bits".into(), Val::Bits(B64::new(0b0101, 4))),
                ("r_enum".into(), enum_a),
                ("$encoding".into(), matching_enc),
                ("$instruction".into(), Val::Ctor(ctor_load, Box::new(Val::Unit))),
            ]),
            cp_match,
        ),
    ];
    let facts = paths
        .iter()
        .map(|p| {
            let mut s = Solver::<B64>::from_checkpoint(&ctx, p.checkpoint.clone());
            FastFacts::analyze(&p.path, &mut s, &p.records).unwrap()
        })
        .collect::<Vec<_>>();
    let mut input = super::tests::example_sample();
    input.clause_id = "zTEST".into();
    input.pre_registers = BTreeMap::from([
        ("r_bits".into(), json!({"bits": "0101"})),
        ("r_enum".into(), json!({"enum": "ModeA"})),
        ("$encoding".into(), json!({"bits": "10110011"})),
        ("$instruction".into(), json!({"ctor": "LOAD", "value": {"unit": true}})),
    ]);

    let mut managed = ManagedContext::new(Config::for_model());
    // 通用夹具还带有 8 个字节，纯寄存器路径重新具体化后会丢失这段安装入口。
    let clauses = live_clauses(&paths, &shared, &target);
    assert!(matches!(
        classify_paths(
            &input,
            Classification::Certified,
            ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None },
            Solvers::Scan(&mut managed),
            &shared,
            &target,
            None,
        ),
        Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
    ));
    input.pre_memory.clear();
    TEST_SCAN.set((0, 0, 0));
    let row = classify_input(&input, Classification::Certified, &paths, &mut managed, &facts, &shared, &target, None)
        .unwrap()
        .expect("兼容路径 5 必须接纳输入");
    let (active, peak, opened) = TEST_SCAN.get();
    assert_eq!(active, 0);
    assert_eq!(peak, 1);
    assert_eq!(opened, 1);
    assert_eq!(row["path_signature"], json!(5));
    assert_eq!(row["clause_id"], json!("zTEST"));
}

#[cfg(test)]
#[test]
fn classify_step_skips_decode_when_decode_env_is_none_and_clears_forbidden_base_regs() {
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::SamplePath,
        ir::{Def, IRTypeInfo, Symtab, UVal},
        smt::{checkpoint, Context},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

    let ir_source = r#"
union zinstruction {
  zADD_X6: %bv32,
  zILLEGAL: %bv32
}

register zPC : %bv64
register zcfg_enable : %bv1

let (zdecode_flag: %bv1) {
  zdecode_flag = 0b1;
  end;
}

val zext_decode : (%bv32) -> %union zinstruction
fn zext_decode(zbits) {
  jump @eq(zdecode_flag, 0b1) goto 3;
  return = zILLEGAL(zbits);
  end;
  jump @eq(zcfg_enable, 0b1) goto 6;
  return = zILLEGAL(zbits);
  end;
  return = zADD_X6(zbits);
  end;
}
"#;
    let mut symtab = Symtab::new();
    let arch: &'static mut [Def<Name, B64>] = Box::leak(
        isla_lib::ir_parser::IrParser::new()
            .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(ir_source))
            .expect("解析含全局 let 的译码 IR 失败")
            .into_boxed_slice(),
    );
    let type_info = IRTypeInfo::new(arch);
    let config_toml = include_str!("../../../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    let isa_config = isla_lib::config::ISAConfig::parse(&config_toml, None, &symtab, &type_info).unwrap();
    let isla_lib::init::Initialized { mut regs, lets, shared_state } = isla_lib::init::initialize_architecture(
        arch,
        symtab,
        type_info,
        &isa_config,
        isla_lib::ir::AssertionMode::Pessimistic,
        false,
    );
    let cfg_reg_id = shared_state.symtab.lookup("zcfg_enable");
    regs.insert(cfg_reg_id, false, UVal::Init(Val::Bits(B64::new(1, 1))));

    let ctor_add_x6 = shared_state.symtab.lookup("zADD_X6");
    let enc_word = 0x0202_8313u32;
    let enc_bits = format!("{enc_word:032b}");

    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let enc_sym = solver.declare_bitvector(32, SourceLoc::unknown());
    solver.assert(Exp::Eq(Box::new(Exp::Var(enc_sym)), Box::new(Exp::Bits64(B64::new(enc_word as u64, 32)))));
    let cp = checkpoint(&mut solver);

    let paths = vec![ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(1),
        clause_id: "zADD_X6".into(),
        signature: 77,
        path: SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([
                ("$instruction".into(), Val::Ctor(ctor_add_x6, Box::new(Val::Symbolic(enc_sym)))),
                ("$encoding".into(), Val::Symbolic(enc_sym)),
            ]),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        },
        records: Default::default(),
        pure_definitions: Default::default(),
        checkpoint: cp,
    }];
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let clauses = live_clauses(&paths, &shared_state, &target);

    let mut input = super::tests::example_sample();
    input.clause_id = "zADD_X6".into();
    input.pre_memory.clear();
    input.pre_registers = BTreeMap::from([("$encoding".into(), json!({"bits": enc_bits}))]);

    // 1. decode_env: None 且 codec.decoder 读取全局 let 时，直接跳过译码，绝不报 VariableNotFound。
    let mut managed = ManagedContext::new(Config::for_model());
    let view_none = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let outcome = classify_step(
        &input,
        Classification::Certified,
        view_none,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .expect("decode_env 为 None 时应跳过译码，不得触发 VariableNotFound");
    let CertifyOutcome::Accepted((idx, judged, _)) = outcome else {
        panic!("decode_env 为 None 时应正常接纳路径 0");
    };
    assert_eq!(idx, 0);
    assert_eq!(judged.sample.clause_id, "zADD_X6");
    assert_eq!(judged.sample.path_signature, 77);

    // 2. base_regs 中 cfg_enable 有旧初值 1：非 forbidden 时译出 ADD_X6；
    //    列入 forbidden 后必须置回 Uninit，译码器两条分支返回不同构造子，因此返回 Ok(None)。
    let decoded_allowed = crate::isarch::exec::decode_concrete_instruction_json(
        &enc_bits,
        &BTreeMap::new(),
        None,
        &shared_state,
        &target,
        &regs,
        &lets,
    )
    .unwrap();
    assert_eq!(decoded_allowed, Some(json!({"ctor": "ADD_X6", "value": {"bits": enc_bits}})));

    let forbidden = BTreeSet::from(["cfg_enable".to_owned()]);
    let decoded_forbidden = crate::isarch::exec::decode_concrete_instruction_json(
        &enc_bits,
        &BTreeMap::new(),
        Some(&forbidden),
        &shared_state,
        &target,
        &regs,
        &lets,
    )
    .unwrap();
    assert_eq!(decoded_forbidden, None);
}

#[cfg(test)]
#[test]
fn classify_step_rejects_mismatched_existing_instruction_against_canonical_decode() {
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::SamplePath,
        ir::{Def, IRTypeInfo, Symtab},
        smt::{checkpoint, Context},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

    let ir_source = r#"
union zinstruction {
  zADD_X6: %bv32,
  zILLEGAL: %bv32
}

register zPC : %bv64

val zext_decode : (%bv32) -> %union zinstruction
fn zext_decode(zbits) {
  jump @eq(zbits, 0x02028313) goto 3;
  return = zILLEGAL(zbits);
  end;
  return = zADD_X6(zbits);
  end;
}
"#;
    let mut symtab = Symtab::new();
    let arch: &'static mut [Def<Name, B64>] = Box::leak(
        isla_lib::ir_parser::IrParser::new()
            .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(ir_source))
            .expect("解析有序译码 IR 失败")
            .into_boxed_slice(),
    );
    let type_info = IRTypeInfo::new(arch);
    let config_toml = include_str!("../../../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    let isa_config = isla_lib::config::ISAConfig::parse(&config_toml, None, &symtab, &type_info).unwrap();
    let isla_lib::init::Initialized { regs, lets, shared_state } = isla_lib::init::initialize_architecture(
        arch,
        symtab,
        type_info,
        &isa_config,
        isla_lib::ir::AssertionMode::Pessimistic,
        false,
    );

    let ctor_add_x6 = shared_state.symtab.lookup("zADD_X6");
    let ctor_illegal = shared_state.symtab.lookup("zILLEGAL");
    let add_word = 0x0202_8313u32;
    let illegal_word = 0x0000_0003u32;
    let add_bits = format!("{add_word:032b}");
    let illegal_bits = format!("{illegal_word:032b}");

    let build_path = |clause_id: &str, signature: u64, ctor: Name, fixed_enc: Option<u32>| {
        let ctx = Context::new(Config::for_model());
        let mut solver = Solver::<B64>::new(&ctx);
        let enc_sym = solver.declare_bitvector(32, SourceLoc::unknown());
        if let Some(word) = fixed_enc {
            solver.assert(Exp::Eq(Box::new(Exp::Var(enc_sym)), Box::new(Exp::Bits64(B64::new(word as u64, 32)))));
        }
        ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: clause_id.into(),
            signature,
            path: SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([
                    ("$instruction".into(), Val::Ctor(ctor, Box::new(Val::Symbolic(enc_sym)))),
                    ("$encoding".into(), Val::Symbolic(enc_sym)),
                ]),
                post: BTreeMap::new(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            },
            records: Default::default(),
            pure_definitions: Default::default(),
            checkpoint: checkpoint(&mut solver),
        }
    };

    let paths =
        vec![build_path("zADD_X6", 101, ctor_add_x6, Some(add_word)), build_path("zILLEGAL", 199, ctor_illegal, None)];
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let clauses = live_clauses(&paths, &shared_state, &target);
    let view = ResidentView {
        paths: &paths,
        facts: &facts,
        clauses: &clauses,
        decode_env: Some(DecodeEnv { regs: &regs, lets: &lets }),
    };

    let mut managed = ManagedContext::new(Config::for_model());

    // 1. 合法 ADD_X6 编码但 $instruction 错标为 ILLEGAL：规范译码不一致，精准拒绝 NoMatch。
    let mut wrong_illegal = super::tests::example_sample();
    wrong_illegal.clause_id = "zILLEGAL".into();
    wrong_illegal.pre_memory.clear();
    wrong_illegal.pre_registers = BTreeMap::from([
        ("$encoding".into(), json!({"bits": add_bits})),
        ("$instruction".into(), json!({"ctor": "ILLEGAL", "value": {"bits": add_bits}})),
    ]);
    let outcome = classify_step(
        &wrong_illegal,
        Classification::Certified,
        view,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .unwrap();
    assert!(
        matches!(outcome, CertifyOutcome::Rejected(JudgeReject::NoMatch)),
        "合法编码错标 ILLEGAL 应被规范译码拒绝为 NoMatch"
    );

    // 2. 合法 ADD_X6 编码且 $instruction 正确标为 ADD_X6：接纳路径 0。
    let mut valid_add = super::tests::example_sample();
    valid_add.clause_id = "zADD_X6".into();
    valid_add.pre_memory.clear();
    valid_add.pre_registers = BTreeMap::from([
        ("$encoding".into(), json!({"bits": add_bits})),
        ("$instruction".into(), json!({"ctor": "ADD_X6", "value": {"bits": add_bits}})),
    ]);
    let outcome = classify_step(
        &valid_add,
        Classification::Certified,
        view,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .unwrap();
    let CertifyOutcome::Accepted((idx, judged, _)) = outcome else {
        panic!("合法 ADD_X6 样本应被接纳");
    };
    assert_eq!(idx, 0);
    assert_eq!(judged.sample.clause_id, "zADD_X6");
    assert_eq!(judged.sample.path_signature, 101);
    assert_eq!(judged.sample.pre_registers["$instruction"], json!({"ctor": "ADD_X6", "value": {"bits": add_bits}}));

    // 3. 真正非法编码 0x0000_0003 且 $instruction 标为 ILLEGAL：接纳路径 1。
    let mut valid_illegal = super::tests::example_sample();
    valid_illegal.clause_id = "zILLEGAL".into();
    valid_illegal.pre_memory.clear();
    valid_illegal.pre_registers = BTreeMap::from([
        ("$encoding".into(), json!({"bits": illegal_bits})),
        ("$instruction".into(), json!({"ctor": "ILLEGAL", "value": {"bits": illegal_bits}})),
    ]);
    let outcome = classify_step(
        &valid_illegal,
        Classification::Certified,
        view,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .unwrap();
    let CertifyOutcome::Accepted((idx, judged, _)) = outcome else {
        panic!("真正非法编码的 ILLEGAL 样本应被接纳");
    };
    assert_eq!(idx, 1);
    assert_eq!(judged.sample.clause_id, "zILLEGAL");
    assert_eq!(judged.sample.path_signature, 199);
    assert_eq!(
        judged.sample.pre_registers["$instruction"],
        json!({"ctor": "ILLEGAL", "value": {"bits": illegal_bits}})
    );
}

#[cfg(test)]
#[test]
fn classify_step_accepts_i64_bits64_equivalent_decoded_instruction() {
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::SamplePath,
        ir::{Def, IRTypeInfo, Symtab},
        smt::{checkpoint, Context},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

    let ir_source = r#"
struct zload_args {
  zword_width: %i64,
  zenc: %bv32
}

union zinstruction {
  zLOAD: %struct zload_args
}

register zPC : %bv64

val zext_decode : (%bv32) -> %union zinstruction
fn zext_decode(zbits) {
  return : %union zinstruction;
  args : %struct zload_args;
  args.zword_width = 4 : %i64;
  args.zenc = zbits;
  return = zLOAD(args);
  end;
}
"#;
    let mut symtab = Symtab::new();
    let arch: &'static mut [Def<Name, B64>] = Box::leak(
        isla_lib::ir_parser::IrParser::new()
            .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(ir_source))
            .expect("解析含 %i64 字段的译码 IR 失败")
            .into_boxed_slice(),
    );
    let type_info = IRTypeInfo::new(arch);
    let config_toml = include_str!("../../../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    let isa_config = isla_lib::config::ISAConfig::parse(&config_toml, None, &symtab, &type_info).unwrap();
    let isla_lib::init::Initialized { regs, lets, shared_state } = isla_lib::init::initialize_architecture(
        arch,
        symtab,
        type_info,
        &isa_config,
        isla_lib::ir::AssertionMode::Pessimistic,
        false,
    );

    let ctor_load = shared_state.symtab.lookup("zLOAD");
    let field_word_width = shared_state.symtab.lookup("zword_width");
    let field_enc = shared_state.symtab.lookup("zenc");
    let load_word = 0x0000_2083u32;
    let load_bits = format!("{load_word:032b}");

    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let width_sym = solver.declare_bitvector(64, SourceLoc::unknown());
    let enc_sym = solver.declare_bitvector(32, SourceLoc::unknown());
    solver.assert(Exp::Eq(Box::new(Exp::Var(width_sym)), Box::new(Exp::Bits64(B64::new(4, 64)))));
    solver.assert(Exp::Eq(Box::new(Exp::Var(enc_sym)), Box::new(Exp::Bits64(B64::new(load_word as u64, 32)))));

    let load_struct = Val::Struct(
        [(field_word_width, Val::Symbolic(width_sym)), (field_enc, Val::Symbolic(enc_sym))].into_iter().collect(),
    );
    let paths = vec![ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(1),
        clause_id: "zLOAD".into(),
        signature: 201,
        path: SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([
                ("$instruction".into(), Val::Ctor(ctor_load, Box::new(load_struct))),
                ("$encoding".into(), Val::Symbolic(enc_sym)),
            ]),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        },
        records: Default::default(),
        pure_definitions: Default::default(),
        checkpoint: checkpoint(&mut solver),
    }];
    let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let target = crate::isarch::target::riscv::RV64::<B64>::default();
    let clauses = live_clauses(&paths, &shared_state, &target);
    let view = ResidentView {
        paths: &paths,
        facts: &facts,
        clauses: &clauses,
        decode_env: Some(DecodeEnv { regs: &regs, lets: &lets }),
    };

    let mut managed = ManagedContext::new(Config::for_model());

    // 1. $instruction 中 word_width 为 64 位 bits(4)，与 zext_decode 返回的 i64(4) 语义等价 -> 精准 Accepted。
    let mut matching_sample = super::tests::example_sample();
    matching_sample.clause_id = "zLOAD".into();
    matching_sample.pre_memory.clear();
    matching_sample.pre_registers = BTreeMap::from([
        ("$encoding".into(), json!({"bits": load_bits})),
        (
            "$instruction".into(),
            json!({
                "ctor": "LOAD",
                "value": {
                    "struct": {
                        "word_width": {"bits": format!("{:064b}", 4u64)},
                        "enc": {"bits": load_bits}
                    }
                }
            }),
        ),
    ]);
    let outcome = classify_step(
        &matching_sample,
        Classification::Certified,
        view,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .unwrap();
    let CertifyOutcome::Accepted((idx, judged, _)) = outcome else {
        panic!("bits(64) 编码的 4 与译码返回的 i64(4) 应被判定等价并接纳");
    };
    assert_eq!(idx, 0);
    assert_eq!(judged.sample.clause_id, "zLOAD");
    assert_eq!(judged.sample.path_signature, 201);

    // 2. 将 word_width 改为 64 位 bits(8)，与译码返回的 i64(4) 不等 -> 精准 Rejected(NoMatch)。
    let mut mismatched_sample = matching_sample;
    mismatched_sample.pre_registers.insert(
        "$instruction".into(),
        json!({
            "ctor": "LOAD",
            "value": {
                "struct": {
                    "word_width": {"bits": format!("{:064b}", 8u64)},
                    "enc": {"bits": load_bits}
                }
            }
        }),
    );
    let outcome = classify_step(
        &mismatched_sample,
        Classification::Certified,
        view,
        Solvers::Scan(&mut managed),
        &shared_state,
        &target,
        None,
        None,
    )
    .unwrap();
    assert!(
        matches!(outcome, CertifyOutcome::Rejected(JudgeReject::NoMatch)),
        "bits(64) 编码的 8 与译码返回的 i64(4) 必须精准拒绝为 NoMatch"
    );
}
