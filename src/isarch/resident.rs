//! 完成路径按批恢复；每批判完全部输入后释放 native solver 和 Context。
use super::target::Target;
use isla_lib::bitvector::BV;
use isla_lib::executor::samples::{profile, SampleChecker, SamplePath};
use isla_lib::executor::MergeHistory;
use isla_lib::ir::{Name, SharedState, Val};
use isla_lib::smt::{smtlib::Exp, Checkpoint, Config, Context, Solver, Sym};
use isla_lib::timing::thread_cpu_time;
use serde_json::json;
use std::collections::BTreeMap;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    mpsc,
};
use std::time::Instant;

#[path = "resident_fast.rs"]
mod fast;

/// 未声明位置语义的旧缓存仅可按原入口解释。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum PathPositionSemantics {
    #[default]
    EntryOnly,
    Fixed {
        pc: u64,
    },
    Independent,
}

/// 子句的编码探索范围独立于每条路径的检查点，空编码域也占一项。
#[derive(Clone)]
pub struct ClausePositionCoverage<B: BV> {
    pub coverage: ClauseCoverage,
    pub entry: BTreeMap<String, isla_lib::ir::Val<B>>,
}

impl<B: BV> ClausePositionCoverage<B> {
    pub(super) fn position_matches(&self, position: PathPositionSemantics, pc: u64, name: &str) -> bool {
        match position {
            PathPositionSemantics::Independent => true,
            PathPositionSemantics::Fixed { pc: original } => original == pc,
            PathPositionSemantics::EntryOnly => {
                matches!(self.entry.get(name),Some(isla_lib::ir::Val::Bits(value)) if value.lower_u64()==pc)
            }
        }
    }
}

/// 与每条路径一起搬移，合并多个缓存时不能借用首个子句的完整性。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClauseCoverage {
    /// 早期空子句可能丢失过滤和探索限制。缺少版本的记录不能证明空域。
    #[serde(default)]
    pub proof_version: u32,
    #[serde(default)]
    pub position: PathPositionSemantics,
    pub complete: bool,
    pub filtered: bool,
    pub source_matches: bool,
    pub path_count: usize,
    pub entry_events: usize,
}

impl ClauseCoverage {
    pub(super) const PROOF_VERSION: u32 = 1;

    pub fn complete(path_count: usize) -> Self {
        Self {
            proof_version: Self::PROOF_VERSION,
            position: PathPositionSemantics::EntryOnly,
            complete: true,
            filtered: false,
            source_matches: true,
            path_count,
            entry_events: 0,
        }
    }

    pub fn permits(self, count: usize) -> bool {
        self.complete
            && !self.filtered
            && self.source_matches
            && self.path_count == count
            && (count != 0 || self.proof_version == Self::PROOF_VERSION)
    }
}

#[derive(Clone)]
pub struct ResidentPath<B: BV> {
    pub coverage: ClauseCoverage,
    pub clause_id: String,
    pub checkpoint: Checkpoint<B>,
    pub path: SamplePath<B>,
    pub records: MergeHistory<B>,
    pub signature: u64,
    pub pure_definitions: Vec<(u32, u32)>,
}

pub(super) type FieldConditions = BTreeMap<String, BTreeMap<Vec<Name>, Exp<Sym>>>;

/// 访问检查和见证复核共用从根到叶的字段路径。非结构体寄存器用空路径表示整值。
pub(super) fn register_fields<B: BV>(value: &Val<B>) -> impl Iterator<Item = (Vec<Name>, &Val<B>)> {
    let mut pending = vec![(Vec::new(), value)];
    std::iter::from_fn(move || {
        while let Some((path, value)) = pending.pop() {
            let Val::Struct(fields) = value else { return Some((path, value)) };
            for (field, child) in fields {
                let mut nested = path.clone();
                nested.push(*field);
                pending.push((nested, child));
            }
        }
        None
    })
}

impl<B: BV> ResidentPath<B> {
    /// 返回覆盖前读取的条件，以及写回时各叶字段仍保留入口值的条件。
    pub(super) fn register_access_conditions(
        &self,
        shared: &SharedState<B>,
        names: &std::collections::BTreeSet<String>,
    ) -> (Exp<Sym>, FieldConditions) {
        use isla_lib::{
            smt::{smtlib::Def, Accessor, Event},
            zencode,
        };
        let mut partial = FieldConditions::new();
        if names.is_empty() {
            return (Exp::Bool(false), partial);
        }
        let mut written = FieldConditions::new();
        let mut conflict = Exp::Bool(false);
        let mut traced = BTreeMap::<String, Vec<_>>::new();
        let covered = |writes: &BTreeMap<Vec<Name>, Exp<Sym>>, path: &[Name]| {
            (0..=path.len())
                .filter_map(|len| writes.get(&path[..len]))
                .fold(Exp::Bool(false), |acc, guard| Exp::Or(Box::new(acc), Box::new(guard.clone())).eval())
        };
        let trace = self.checkpoint.trace();
        let events = trace.iter().flat_map(|t| t.events_with_guards_rev()).collect::<Vec<_>>();
        if self.coverage.entry_events > events.len() {
            return (Exp::Bool(true), partial);
        }
        for &(event, guard) in events.iter().rev().skip(self.coverage.entry_events) {
            let (id, fields, write) = match event {
                Event::WriteReg(id, fields, _) => (id, fields, true),
                Event::ReadReg(id, fields, _) | Event::AssumeReg(id, fields, _) => (id, fields, false),
                _ => continue,
            };
            let name = zencode::decode(shared.symtab.to_str(*id));
            if !names.contains(&name) {
                continue;
            }
            let active = guard.cloned().unwrap_or(Exp::Bool(true));
            let writes = written.entry(name.clone()).or_default();
            let mut path: Vec<_> = fields.iter().map(|Accessor::Field(field)| *field).collect();
            if write {
                let guard = writes.entry(path).or_insert(Exp::Bool(false));
                *guard = Exp::Or(Box::new(std::mem::replace(guard, Exp::Bool(false))), Box::new(active)).eval();
            } else {
                // 执行器按从内到外的次序记录读字段，写字段则从根开始。只有祖先或同一字段的写能覆盖读。
                path.reverse();
                let read = Exp::And(Box::new(active), Box::new(Exp::Not(Box::new(covered(writes, &path)))));
                conflict = Exp::Or(Box::new(conflict), Box::new(read)).eval();
                traced.entry(name).or_default().push(path);
            }
        }
        // 读事件只解释该字段及其子树。兄弟字段即使共用一个符号，也要独立追溯。
        let mut untraced = Default::default();
        for name in names {
            let entry = self.path.pre.get(name);
            let writes = written.get(name).filter(|writes| writes.keys().any(|path| !path.is_empty()));
            if writes.is_some() && !matches!(entry, Some(Val::Struct(_))) {
                return (Exp::Bool(true), partial);
            }
            let Some(entry) = entry else { continue };
            let reads = traced.get(name);
            let post: BTreeMap<_, _> = match self.path.register_write_guards.get(name) {
                None | Some(Exp::Bool(false)) => BTreeMap::new(),
                Some(_) => self.path.post.get(name).into_iter().flat_map(register_fields).collect(),
            };
            for (path, value) in register_fields(entry) {
                if !reads.is_some_and(|reads| reads.iter().any(|read| path.starts_with(read))) {
                    value.collect_symbolic_variables(&mut untraced);
                }
                // 整寄存器写也可能原样带回入口符号。跳过这类依赖时，见证必须沿用原步骤的表达式。
                if post.get(&path) == Some(&value) && value.is_symbolic() {
                    partial.entry(name.clone()).or_default().insert(path, Exp::Bool(true));
                } else if let Some(writes) = writes {
                    let uncovered = Exp::Not(Box::new(covered(writes, &path))).eval();
                    partial.entry(name.clone()).or_default().insert(path, uncovered);
                }
            }
        }
        if untraced.is_empty() {
            return (conflict, partial);
        }
        // 部分检查点仅保存 SMT 定义。无读事件时还须追溯访存和路径可达性，单纯保留原值不算读取。
        let mut used = self.path.result.symbolic_variables();
        for (name, value) in &self.path.post {
            // 只收集发生变化的字段。写 A 后原样保留的 B 不是计算依赖。
            let mut pending = vec![(self.path.pre.get(name), value)];
            while let Some((before, after)) = pending.pop() {
                if before == Some(after) {
                    continue;
                }
                if let (Some(Val::Struct(old)), Val::Struct(new)) = (before, after) {
                    pending.extend(new.iter().map(|(field, child)| (old.get(field), child)));
                } else {
                    after.collect_symbolic_variables(&mut used);
                }
            }
        }
        for event in &self.path.memory {
            event.collect_memory_symbolic_variables(&mut used);
        }
        for guard in self.path.register_write_guards.values().chain(self.path.memory_guards.values()) {
            guard.collect_variables(&mut used);
        }
        // 逆序扫描保证先看到使用点，再沿定义回溯到入口符号。
        for (event, guard) in events {
            match event {
                Event::Smt(Def::Assert(exp), ..) => {
                    exp.collect_variables(&mut used);
                    if let Some(guard) = guard {
                        guard.collect_variables(&mut used);
                    }
                }
                Event::Smt(Def::DefineConst(sym, exp), ..) if used.contains(sym) => exp.collect_variables(&mut used),
                _ => (),
            }
        }
        if !untraced.is_disjoint(&used) {
            return (Exp::Bool(true), partial);
        }
        (conflict, partial)
    }

    pub(super) fn pc_independent(&self, shared: &SharedState<B>, isa: &dyn super::isa::Isa) -> bool {
        use isla_lib::{
            smt::{smtlib::Exp, Event},
            zencode,
        };
        let path = &self.path;
        let decode = |name| zencode::decode(shared.symtab.to_str(name));
        let mut reads_pc = false;
        let has_trace = if let Some(trace) = self.checkpoint.trace() {
            let events: Vec<_> = trace.events_with_guards_rev().collect();
            if self.coverage.entry_events <= events.len() {
                for (event, _) in events.into_iter().rev() {
                    if let Event::ReadReg(name, ..) | Event::AssumeReg(name, ..) = event {
                        if isa.is_program_counter_register(&decode(*name)) {
                            reads_pc = true;
                            break;
                        }
                    }
                }
                true
            } else {
                false
            }
        } else {
            false
        };
        let reg_traced = |name: &str| {
            shared.symtab.get(&zencode::encode(name)).is_some_and(|n| !shared.untraced_registers.contains(&n))
        };
        let guard_inactive = |name: &str| matches!(path.register_write_guards.get(name), None | Some(Exp::Bool(false)));
        let pc_preserved = isa.chain_entry_registers().is_some_and(|(pc_name, next_name)| {
            reg_traced(pc_name)
                && reg_traced(next_name)
                && path.pre.get(pc_name).is_some()
                && path.post.get(pc_name) == path.pre.get(pc_name)
                && guard_inactive(pc_name)
                && path.pre.get(next_name).is_some()
                && path.post.get(next_name) == path.pre.get(next_name)
                && guard_inactive(next_name)
        });
        has_trace && !reads_pc && pc_preserved
    }
}

fn thread_cpu_seconds() -> f64 {
    thread_cpu_time().as_secs_f64()
}

pub fn run<B: BV>(
    mut paths: Vec<ResidentPath<B>>,
    checker: &SampleChecker,
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    num_threads: usize,
    exploration_seconds: f64,
    fast: bool,
    batch_size: Option<usize>,
) -> usize {
    paths.sort_by_key(|path| path.signature);
    let status = std::fs::read_to_string("/proc/self/status").expect("读取 RSS 失败");
    let memory: Vec<_> =
        status.lines().filter(|line| line.starts_with("VmRSS:") || line.starts_with("VmHWM:")).collect();
    eprintln!(
        "[JUDGE_RESIDENT_SAVED] {}",
        json!({"paths":paths.len(), "exploration_seconds":exploration_seconds, "memory":memory})
    );
    assert!(!paths.is_empty(), "常驻 judge 没有完成路径");
    if fast {
        fast::run(&paths, checker, shared, target, num_threads);
        return 0;
    }
    let batch_size = batch_size.unwrap_or(num_threads);
    assert!(batch_size > 0, "常驻 judge 批大小必须大于零");
    let live = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let all_started = Instant::now();
    let mut restore_seconds = 0.0;
    let mut judge_seconds = 0.0;
    for (batch_index, paths) in paths.chunks(batch_size).enumerate() {
        let workers = num_threads.min(paths.len());
        assert!(workers > 0);
        let started = Instant::now();
        let (ready_tx, ready_rx) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        std::thread::scope(|scope| {
            let mut inputs = Vec::new();
            for worker in 0..workers {
                let (input_tx, input_rx) = mpsc::channel::<usize>();
                inputs.push(input_tx);
                let ready_tx = ready_tx.clone();
                let done_tx = done_tx.clone();
                let live = &live;
                let peak = &peak;
                scope.spawn(move || {
                profile::reset();
                let timing = profile::Span::new("context");
                let mut config = Config::new();
                config.solver_options.no_smt = false;
                config.set_param_value("model", "true");
                let context = Context::new(config);
                drop(timing);
                let mut restored = Vec::new();
                let mut timings = Vec::new();
                for path in paths.iter().skip(worker).step_by(workers) {
                    let start = Instant::now();
                    let cpu = thread_cpu_seconds();
                    let solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                    timings.push(json!({"path_signature":path.signature, "wall_seconds":start.elapsed().as_secs_f64(), "cpu_seconds":thread_cpu_seconds()-cpu}));
                    restored.push((path, solver));
                    let count = live.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(count, Ordering::SeqCst);
                }
                ready_tx.send((timings, profile::take())).unwrap();
                for index in input_rx {
                    let cpu = thread_cpu_seconds();
                    let wall = Instant::now();
                    let mut by_path = Vec::new();
                    let outcome = restored.iter_mut().try_for_each(|(path, solver)| {
                        profile::reset();
                        let outcome = checker.judge_only(index, &path.path, solver, shared, path.signature, &path.records, |sample, model| {
                            sample.isa_state = super::samples::isa_state(target, sample, model, shared)?;
                            Ok(())
                        }, |input, judged| {
                            if let Some(isa) = target.sample_isa() {
                                isa.restore_replay_inputs(input, judged);
                            }
                        }).map(|judged| drop(judged));
                        by_path.push((path.signature, profile::take()));
                        outcome
                    });
                    let failed = outcome.is_err();
                    done_tx.send((thread_cpu_seconds()-cpu, wall.elapsed().as_secs_f64(), by_path, outcome)).unwrap();
                    if failed {
                        return;
                    }
                }
                let count = restored.len();
                drop(restored);
                live.fetch_sub(count, Ordering::SeqCst);
            });
            }
            drop(ready_tx);
            drop(done_tx);
            let mut restoration = Vec::new();
            let mut startup = profile::Measurements::new();
            for _ in 0..workers {
                let (paths, stages) = ready_rx.recv().expect("恢复线程异常退出");
                restoration.extend(paths);
                profile::add(&mut startup, &stages);
            }
            restoration.sort_by_key(|row| row["path_signature"].as_u64().unwrap());
            restore_seconds += started.elapsed().as_secs_f64();
            eprintln!(
                "[JUDGE_RESIDENT_BATCH_RESTORED] {}",
                json!({"batch_index":batch_index,"resident_solvers":live.load(Ordering::SeqCst),"wall_seconds":started.elapsed().as_secs_f64(), "paths":restoration, "stages":startup})
            );
            let batch = Instant::now();
            let mut measurements = Vec::new();
            let mut total_cpu = 0.0;
            let mut stages = profile::Measurements::new();
            let mut critical_stages = profile::Measurements::new();
            let mut path_totals = BTreeMap::<u64, profile::Measurements>::new();
            let mut main_cpu = 0.0;
            for (index, sample) in checker.samples.iter().enumerate() {
                let wall = Instant::now();
                let main_start = thread_cpu_seconds();
                for input in &inputs {
                    input.send(index).expect("判定线程异常退出");
                }
                let mut cpu = 0.0;
                let mut slowest = 0.0;
                let mut critical = profile::Measurements::new();
                let mut sample_stages = profile::Measurements::new();
                for _ in 0..workers {
                    let (seconds, elapsed, by_path, outcome) = done_rx.recv().expect("判定线程异常退出");
                    let mut worker_stages = profile::Measurements::new();
                    for (signature, timings) in by_path {
                        profile::add(path_totals.entry(signature).or_default(), &timings);
                        profile::add(&mut worker_stages, &timings);
                    }
                    profile::add(&mut sample_stages, &worker_stages);
                    if elapsed > slowest {
                        slowest = elapsed;
                        critical = worker_stages;
                    }
                    outcome.expect("常驻 judge 判定失败");
                    cpu += seconds;
                }
                main_cpu += thread_cpu_seconds() - main_start;
                total_cpu += cpu;
                profile::add(&mut stages, &sample_stages);
                profile::add(&mut critical_stages, &critical);
                measurements.push(
                json!({"sample_id":sample.sample_id, "wall_seconds":wall.elapsed().as_secs_f64(), "cpu_seconds":cpu, "stages":sample_stages, "critical_stages":critical}),
            );
            }
            judge_seconds += batch.elapsed().as_secs_f64();
            eprintln!(
                "[JUDGE_RESIDENT_BATCH_MEASUREMENTS] {}",
                json!({"batch_index":batch_index,"threads":num_threads, "workers":workers, "batch_wall_seconds":batch.elapsed().as_secs_f64(), "batch_cpu_seconds":total_cpu, "samples":measurements, "stages":stages, "critical_stages":critical_stages, "paths":path_totals, "main_cpu_seconds":main_cpu})
            );
        });
        assert_eq!(live.load(Ordering::SeqCst), 0, "批次结束必须释放全部求解器");
    }
    eprintln!(
        "[JUDGE_RESIDENT_MEASUREMENTS] {}",
        json!({
            "threads":num_threads,"batch_size":batch_size,"batches":paths.len().div_ceil(batch_size),
            "peak_resident_solvers":peak.load(Ordering::SeqCst),"paths":paths.len(),
            "restore_wall_seconds":restore_seconds,"batch_wall_seconds":judge_seconds,
            "total_wall_seconds":all_started.elapsed().as_secs_f64()
        })
    );
    eprintln!("[JUDGE_RESIDENT_REPORT] {}", checker.report());
    peak.load(Ordering::SeqCst)
}

#[cfg(test)]
#[path = "resident_tests.rs"]
mod tests;
