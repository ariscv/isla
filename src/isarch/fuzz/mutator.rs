//! 每个热槽在本轮上下文中复用同一求解器和增量阻断历史。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    error::{ExecError, SmtError},
    executor::samples::{
        fast::FastFacts,
        mutation::{ExhaustionReason, GuardTarget, MutationHistory, MutationOutcome, PathMutationSchema, PathMutator},
        CertifyFatal, CertifyOutcome, JudgeReject, JudgedSample, Sample, UnknownReason,
    },
    ir::SharedState,
    log,
    smt::{Context, Model, Solver},
};
use rand::RngCore;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, OnceLock};
#[cfg(test)]
use std::time::Duration;
use std::{
    cell::{Cell, RefCell},
    time::Instant,
};

/// 只有完整目标的不可满足证明允许调度器关闭任务。
pub(super) enum Attempt<T, E> {
    Generated(T),
    ProvenExhausted(E),
    Deferred,
    Stopped,
}

pub(super) fn solve_attempt<T, E>(
    deadline: Instant,
    solve: impl FnOnce() -> Result<Result<T, E>, ExecError>,
) -> Attempt<T, E> {
    match isla_lib::smt::with_interruptible_query_until(deadline, || solve().map(Some)) {
        Ok(Some(Ok(value))) => Attempt::Generated(value),
        Ok(Some(Err(reason))) => Attempt::ProvenExhausted(reason),
        Ok(None)
        | Err(
            ExecError::Smt(
                SmtError::DeferredQuery { purpose: "interruptible_timeout" | "guard_retry_budget", .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            )
            | ExecError::Unproven(
                SmtError::DeferredQuery { purpose: "interruptible_timeout" | "guard_retry_budget", .. }
                | SmtError::Z3ResourceExhausted(_)
                | SmtError::Z3Timeout(_)
                | SmtError::Z3Unknown(_),
            ),
        ) => Attempt::Deferred,
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => Attempt::Stopped,
        Err(error) => panic!("求解器变异失败：{error}"),
    }
}

pub(super) enum MutationMiss<E> {
    Exhausted(E),
    Rejected(JudgeReject),
    Unknown(UnknownReason),
}

/// 拒绝一个见证或求解未决都不能关闭整个变异目标。
pub(super) fn solve_mutation<T, E>(
    deadline: Instant,
    solve: impl FnOnce() -> Result<Result<T, MutationMiss<E>>, ExecError>,
) -> Attempt<T, E> {
    match solve_attempt(deadline, solve) {
        Attempt::Generated(value) => Attempt::Generated(value),
        Attempt::Stopped => Attempt::Stopped,
        Attempt::Deferred => Attempt::Deferred,
        Attempt::ProvenExhausted(MutationMiss::Exhausted(reason)) => Attempt::ProvenExhausted(reason),
        Attempt::ProvenExhausted(MutationMiss::Rejected(reason)) => {
            isla_lib::log!(isla_lib::log::SYM_EXEC, &format!("变异见证被拒绝 {reason:?}"));
            Attempt::Deferred
        }
        Attempt::ProvenExhausted(MutationMiss::Unknown(reason)) => {
            isla_lib::log!(isla_lib::log::SYM_EXEC, &format!("变异认证未决 {reason:?}"));
            Attempt::Deferred
        }
    }
}

pub(super) type PathKey<'a> = (&'a str, u64);
pub(super) type SchemaSlot<B> = OnceLock<Arc<PathMutationSchema<B>>>;

/// 所有生产者共用路径历史表与静态变异骨架。热槽按 LRU 复用求解器，不再为跨路径跳转创建临时 Context。
pub(super) struct HotMutators<'a, 'ctx, 'ir, B: BV> {
    pub(super) isa: Option<&'a dyn crate::isarch::isa::Isa>,
    histories: &'ctx BTreeMap<PathKey<'a>, MutationHistory>,
    schemas: &'ctx BTreeMap<PathKey<'a>, SchemaSlot<B>>,
    mutators: BTreeMap<PathKey<'a>, SolverMutator<'a, 'ctx, 'ir, B>>,
    order: VecDeque<PathKey<'a>>,
    capacity: usize,
    #[cfg(feature = "fuzz-ablation")]
    structured_bitvec: bool,
    #[cfg(test)]
    pub(super) opens: usize,
}

impl<'a, 'ctx, 'ir, B: BV> HotMutators<'a, 'ctx, 'ir, B> {
    const DEFAULT_CAPACITY: usize = 8;

    pub(super) fn new(
        histories: &'ctx BTreeMap<PathKey<'a>, MutationHistory>,
        schemas: &'ctx BTreeMap<PathKey<'a>, SchemaSlot<B>>,
    ) -> Self {
        Self::with_capacity(histories, schemas, Self::DEFAULT_CAPACITY)
    }

    pub(super) fn with_capacity(
        histories: &'ctx BTreeMap<PathKey<'a>, MutationHistory>,
        schemas: &'ctx BTreeMap<PathKey<'a>, SchemaSlot<B>>,
        capacity: usize,
    ) -> Self {
        assert!(capacity > 0, "热槽容量必须大于 0");
        Self {
            isa: None,
            histories,
            schemas,
            mutators: BTreeMap::new(),
            order: VecDeque::with_capacity(capacity),
            capacity,
            #[cfg(feature = "fuzz-ablation")]
            structured_bitvec: true,
            #[cfg(test)]
            opens: 0,
        }
    }

    #[cfg(feature = "fuzz-ablation")]
    pub(super) fn set_structured_bitvec(&mut self, enabled: bool) {
        self.structured_bitvec = enabled;
    }

    pub(super) fn get_or_insert_with(
        &mut self,
        key: PathKey<'a>,
        create: impl FnOnce(MutationHistory, &'ctx SchemaSlot<B>) -> Result<SolverMutator<'a, 'ctx, 'ir, B>, ExecError>,
    ) -> Result<&SolverMutator<'a, 'ctx, 'ir, B>, ExecError> {
        // 本地符号和求解器必须成对重建，已提交的跨生产者阻断历史仍在 histories 中。
        if self.mutators.get(&key).is_some_and(|m| m.invalid.get()) {
            self.mutators.remove(&key).unwrap();
            self.order.remove(self.order.iter().position(|k| *k == key).unwrap()).unwrap();
        }
        if self.mutators.contains_key(&key) {
            if let Some(pos) = self.order.iter().position(|k| *k == key) {
                self.order.remove(pos);
            }
            self.order.push_back(key);
        } else {
            let history = self.histories[&key].clone();
            let schema_slot = &self.schemas[&key];
            let mut mutator = create(history, schema_slot)?;
            if self.isa.is_some() {
                mutator.isa = self.isa;
            }
            if self.mutators.len() == self.capacity {
                let lru = self.order.pop_front().unwrap();
                self.mutators.remove(&lru).unwrap();
            }
            self.mutators.insert(key, mutator);
            self.order.push_back(key);
            #[cfg(test)]
            {
                self.opens += 1;
            }
        }
        Ok(&self.mutators[&key])
    }

    pub(super) fn for_path(
        &mut self,
        path: &'a ResidentPath<B>,
        facts: Option<&'a FastFacts>,
        context: &'ctx Context,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
    ) -> Result<&SolverMutator<'a, 'ctx, 'ir, B>, ExecError> {
        let key = (path.clause_id.as_str(), path.signature);
        #[cfg(feature = "fuzz-ablation")]
        let structured_bitvec = self.structured_bitvec;
        self.get_or_insert_with(key, |history, schema| {
            let m = SolverMutator::new(path, facts, context, history, schema, shared, target)?;
            #[cfg(feature = "fuzz-ablation")]
            m.set_structured_bitvec(structured_bitvec);
            Ok(m)
        })
    }

    /// 复用热槽中该路径已打开的干净 `Solver`（`PathMutator` 的阻断历史仅以 `define_const` 存在，无顶层断言污染）。
    pub(super) fn with_path_solver<R>(
        &mut self,
        path: &'a ResidentPath<B>,
        facts: Option<&'a FastFacts>,
        context: &'ctx Context,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
        f: impl FnOnce(&mut Solver<'ctx, B>) -> Result<Option<CertifyOutcome<R>>, ExecError>,
    ) -> Result<Option<CertifyOutcome<R>>, ExecError> {
        let mutator = self.for_path(path, facts, context, shared, target)?;
        let mut solver = mutator.solver.borrow_mut();
        mutator.invalid.set(true);
        let result = f(&mut solver);
        if !matches!(result, Err(_) | Ok(None | Some(CertifyOutcome::Unknown(_)))) {
            mutator.invalid.set(false);
        }
        result
    }
}

pub struct SolverMutator<'a, 'ctx, 'ir, B: BV> {
    pub path: &'a ResidentPath<B>,
    isa: Option<&'a dyn crate::isarch::isa::Isa>,
    facts: Option<&'a FastFacts>,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    invalid: Cell<bool>,
    solver: RefCell<Solver<'ctx, B>>,
    mutator: RefCell<PathMutator<B>>,
    replay: crate::isarch::samples::ReplayPlan,
}
impl<'a, 'ctx, 'ir, B: BV> SolverMutator<'a, 'ctx, 'ir, B> {
    pub fn new(
        path: &'a ResidentPath<B>,
        facts: Option<&'a FastFacts>,
        context: &'ctx Context,
        history: MutationHistory,
        schema_slot: &SchemaSlot<B>,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
    ) -> Result<Self, ExecError> {
        let mut solver = Solver::try_from_checkpoint(context, path.checkpoint.clone())?;
        crate::isarch::samples::bind_payload(&path.path, target, &mut solver);
        let replay = target.bind_replay(&[&path.path], Default::default(), shared, &mut solver)?;
        isla_lib::smt::check_interruptible_query()?;
        // 各生产者独立遵守自己的预算，只有完整的骨架才能参与发布。
        let schema = match schema_slot.get() {
            Some(schema) => schema,
            None => {
                let built = Arc::new(PathMutationSchema::new(&path.path, &solver, &path.records)?);
                isla_lib::smt::check_interruptible_query()?;
                schema_slot.get_or_init(|| built)
            }
        };
        let mut mutator = PathMutator::from_schema(Arc::clone(schema), &solver, history);
        mutator.witness_preference = crate::isarch::samples::idle_preference(&path.path, target, shared, &solver);
        isla_lib::smt::check_interruptible_query()?;
        Ok(Self {
            path,
            isa: target.sample_isa(),
            facts,
            shared,
            target,
            invalid: Cell::new(false),
            solver: RefCell::new(solver),
            mutator: RefCell::new(mutator),
            replay,
        })
    }

    #[cfg(feature = "fuzz-ablation")]
    pub fn set_structured_bitvec(&self, enabled: bool) {
        self.mutator.borrow_mut().structured_bitvec = enabled;
    }

    fn query<T, E>(
        &self,
        run: impl FnOnce() -> Result<Result<T, MutationMiss<E>>, ExecError>,
    ) -> Result<Result<T, MutationMiss<E>>, ExecError> {
        assert!(!self.invalid.replace(true), "不得使用中断后的变异求解器");
        let result = run();
        if !matches!(result, Err(_) | Ok(Err(MutationMiss::Unknown(_)))) {
            self.invalid.set(false);
        }
        result
    }

    fn finish_sample(&self, sample: &mut Sample, model: &mut Model<B>) -> Result<(), ExecError> {
        self.replay.concretize(sample, model)?;
        sample.clause_id.clone_from(&self.path.clause_id);
        sample.path_signature = self.path.signature;
        sample.mode = if self.path.records.is_empty() { "fork" } else { "merge" }.into();
        sample.class_id = None;
        sample.isa_state = crate::isarch::samples::isa_state(self.target, sample, model, self.shared)?;
        Ok(())
    }

    fn certify_in_place<E>(
        &self,
        solver: &mut Solver<'ctx, B>,
        sample: Sample,
        guard_vector: String,
    ) -> Result<Result<JudgedSample, MutationMiss<E>>, ExecError> {
        let shadow = sample.shadow.clone();
        let consume = |s: &mut Sample, model: &mut Model<B>| {
            s.clause_id.clone_from(&self.path.clause_id);
            s.shadow.clone_from(&shadow);
            s.isa_state = crate::isarch::samples::isa_state(self.target, s, model, self.shared)?;
            Ok(())
        };
        if self.isa.is_some_and(|isa| !isa.layout_allowed(&sample)) {
            return Ok(Err(MutationMiss::Rejected(JudgeReject::UninstallableLayout)));
        }
        // 快档直接返回给定样本。认证前扩展安装字节，导出时保留原始实际访问足迹。
        let input = super::classifier::installed_input(&sample, self.isa);
        match self.path.path.certify_materialized_typed(
            solver,
            self.shared,
            input,
            guard_vector,
            &self.path.records,
            self.path.signature,
            self.facts,
            consume,
        ) {
            Ok(CertifyOutcome::Accepted(mut row)) => {
                if let Some(isa) = self.isa {
                    isa.restore_replay_inputs(&sample, &mut row.sample);
                }
                row.sample.pre_memory = sample.pre_memory;
                Ok(Ok(row))
            }
            Err(CertifyFatal::Internal(error)) => Err(error),
            Err(CertifyFatal::Stopped) => Err(ExecError::ProgramStopped),
            Err(CertifyFatal::InvalidCorpus(_)) => unreachable!("原地认证不读取外部语料"),
            Ok(CertifyOutcome::Rejected(reason)) => Ok(Err(MutationMiss::Rejected(reason))),
            Ok(CertifyOutcome::Unknown(reason)) => Ok(Err(MutationMiss::Unknown(reason))),
        }
    }

    pub(super) fn generate(
        &self,
        parent: &Sample,
        record: &Value,
        rng: &mut ChaCha8Rng,
    ) -> Result<Option<Sample>, ExecError> {
        match self.generate_with_reason(parent, record, rng)? {
            Ok((sample, _, _)) => Ok(Some(sample)),
            Err(_) => Ok(None),
        }
    }

    pub(super) fn generate_with_reason(
        &self,
        parent: &Sample,
        record: &Value,
        rng: &mut ChaCha8Rng,
    ) -> Result<Result<(Sample, JudgedSample, Vec<Value>), MutationMiss<ExhaustionReason>>, ExecError> {
        let identity: ClassIdentity = serde_json::from_value(record["target_identity"].clone()).unwrap();
        assert_eq!(identity.path_key(), (self.path.clause_id.as_str(), self.path.signature));
        assert_eq!(parent.clause_id, identity.clause_id);
        self.query(|| {
            let mut solver = self.solver.borrow_mut();
            let mut mutator = self.mutator.borrow_mut();
            let outcome = mutator.generate_with_model(
                &self.path.path,
                &mut solver,
                self.shared,
                parent,
                &identity.guard_vector,
                record["operator"] == "B",
                &mut || rng.next_u64(),
                |sample, model| self.finish_sample(sample, model),
            );
            if std::env::var_os("ISLA_MUTATION_PROFILE").is_some() {
                eprintln!("[FUZZ_SOLVER_PROFILE] {}", serde_json::to_string(&mutator.profile).unwrap());
            }
            let changed = match outcome? {
                MutationOutcome::Mutated(changed) => changed,
                MutationOutcome::Exhausted(reason) => return Ok(Err(MutationMiss::Exhausted(reason))),
            };
            let mut sample = changed.sample;
            sample.sample_id = record["sample_id"].as_u64().unwrap();
            Ok(self
                .certify_in_place(&mut solver, sample, identity.guard_vector)?
                .map(|judged| (judged.sample.clone(), judged, changed.changes)))
        })
    }

    pub(super) fn generate_cross_path(
        &self,
        parent: &Sample,
        scenario: &str,
        sample_id: u64,
        target: GuardTarget<'_>,
        rng: &mut ChaCha8Rng,
    ) -> Result<Result<(Sample, ClassIdentity, JudgedSample, Vec<Value>), MutationMiss<()>>, ExecError> {
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        self.query(|| {
            let changed = mutator.generate_cross_path_with_model(
                &self.path.path,
                &mut solver,
                self.shared,
                parent,
                target,
                &mut || rng.next_u64(),
                |sample, model| self.finish_sample(sample, model),
            )?;
            if std::env::var_os("ISLA_MUTATION_PROFILE").is_some() {
                eprintln!("[FUZZ_SOLVER_PROFILE] {}", serde_json::to_string(&mutator.profile).unwrap());
            }
            let Some(changed) = changed else {
                return Ok(Err(MutationMiss::Exhausted(())));
            };
            let mut sample = changed.sample;
            sample.sample_id = sample_id;
            let judged = match self.certify_in_place(&mut solver, sample, changed.guard_vector.clone())? {
                Ok(row) => row,
                Err(reason) => return Ok(Err(reason)),
            };
            let realized = ClassIdentity {
                scenario_config_id: scenario.to_owned(),
                clause_id: self.path.clause_id.clone(),
                path_signature: self.path.signature,
                guard_vector: changed.guard_vector,
            };
            Ok(Ok((judged.sample.clone(), realized, judged, changed.changes)))
        })
    }
}

impl<B: BV> Mutator for SolverMutator<'_, '_, '_, B> {
    fn mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Sample {
        self.try_mutate(parent, record, rng).expect("目标类当前可变字段的取值已耗尽")
    }

    fn try_mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Option<Sample> {
        self.generate(parent, record, rng).expect("求解器变异失败")
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "求解器变异失败：SmtError::DeferredQuery: model_or_general")]
fn idle_mutation_does_not_defer_unproven_preference() {
    use isla_lib::{
        bitvector::b64::B64,
        smt::{
            smtlib::{Exp, Ty},
            Config,
        },
        source_loc::SourceLoc,
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&context);
    let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let _: Attempt<bool, ()> = solve_mutation(Instant::now() + Duration::from_secs(60), || {
        solver.with_deferred_region_queries(|solver| solver.check_sat_for_witness(Some(Exp::Var(flag))).map(Ok))
    });
}

#[cfg(test)]
#[test]
fn 冷构建超时不写热槽且恢复预算后只打开一次() {
    let ([path], [fact]) = super::tests::two_bit_input_path();
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(isla_lib::smt::Config::for_model());
    let key = ("", 123);
    let histories = [(key, MutationHistory::default())].into();
    let schemas = [(key, SchemaSlot::new())].into();
    let mut cache = HotMutators::new(&histories, &schemas);
    let expired = isla_lib::smt::with_interruptible_timeout(Duration::ZERO, || {
        cache.with_path_solver(&path, Some(&fact), &ctx, &shared, &target, |_| Ok(Some(CertifyOutcome::Accepted(()))))
    });
    assert!(matches!(expired, Err(ExecError::Smt(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }))));
    assert_eq!((cache.opens, cache.mutators.len(), cache.order.len()), (0, 0, 0));
    assert!(schemas[&key].get().is_none());
    for _ in 0..2 {
        let result = isla_lib::smt::with_interruptible_timeout(Duration::from_secs(3), || {
            cache.with_path_solver(&path, Some(&fact), &ctx, &shared, &target, |_| {
                Ok(Some(CertifyOutcome::Accepted(())))
            })
        });
        assert!(matches!(result, Ok(Some(CertifyOutcome::Accepted(())))));
        assert_eq!((cache.opens, cache.mutators.len(), cache.order.len()), (1, 1, 1));
    }
}

#[cfg(test)]
#[test]
fn 满槽冷构建失败保留原有求解器和驱逐顺序() {
    let ([path], [fact]) = super::tests::two_bit_input_path();
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(isla_lib::smt::Config::for_model());
    let paths = [123, 124, 125].map(|signature| ResidentPath { signature, ..path.clone() });
    let histories = paths.iter().map(|p| (("", p.signature), MutationHistory::default())).collect();
    let schemas = paths.iter().map(|p| (("", p.signature), SchemaSlot::new())).collect();
    let mut cache = HotMutators::with_capacity(&histories, &schemas, 2);
    for resident in &paths[..2] {
        cache.for_path(resident, Some(&fact), &ctx, &shared, &target).unwrap();
    }
    let failed = isla_lib::smt::with_interruptible_timeout(Duration::ZERO, || {
        cache.for_path(&paths[2], Some(&fact), &ctx, &shared, &target)
    });
    assert!(matches!(failed, Err(ExecError::Smt(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }))));
    assert_eq!(cache.order, [("", 123), ("", 124)]);
    assert_eq!(cache.mutators.len(), 2);
    assert!(schemas[&("", 125)].get().is_none());
    cache.get_or_insert_with(("", 123), |_, _| panic!("原热槽不应重建")).unwrap();
    cache.for_path(&paths[2], Some(&fact), &ctx, &shared, &target).unwrap();
    assert_eq!(cache.order, [("", 123), ("", 125)]);
    assert_eq!(cache.opens, 3);
}

#[cfg(test)]
#[test]
fn 热槽在路径认证和变异未决后重建并继续复用() {
    let ([path], [fact]) = super::tests::two_bit_input_path();
    let shared = SharedState::empty(isla_lib::ir::Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(isla_lib::smt::Config::for_model());
    let key = ("", 123);
    let histories = [(key, MutationHistory::default())].into();
    let schemas = [(key, SchemaSlot::new())].into();
    let mut cache = HotMutators::new(&histories, &schemas);
    for (outcome, opens) in [
        (CertifyOutcome::Unknown(UnknownReason::MissingInput), 1),
        (CertifyOutcome::Accepted(()), 2),
        (CertifyOutcome::Accepted(()), 2),
    ] {
        cache.with_path_solver(&path, Some(&fact), &ctx, &shared, &target, |_| Ok(Some(outcome))).unwrap();
        assert_eq!(cache.opens, opens);
    }
    for (outcome, opens) in
        [(Err(MutationMiss::<()>::Unknown(UnknownReason::StateConflict)), 2), (Ok(()), 3), (Ok(()), 3)]
    {
        let slot = cache
            .get_or_insert_with(key, |history, schema| {
                SolverMutator::new(&path, Some(&fact), &ctx, history, schema, &shared, &target)
            })
            .unwrap();
        let expected = outcome.is_ok();
        assert_eq!(slot.query(|| Ok(outcome)).unwrap().is_ok(), expected);
        assert_eq!(cache.opens, opens);
    }
}

#[cfg(test)]
#[test]
fn 热槽按lru驱逐保留后态并复用骨架() {
    use crate::isarch::target::RV64;
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::SamplePath,
        ir::{Symtab, Val},
        smt::{checkpoint, Config, ManagedContext, ScopeAction, Solver},
        source_loc::SourceLoc,
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let shared = SharedState::empty(Symtab::new());
    let target = RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());
    let (paths, facts) = managed.with_context(|ctx| {
        let mut solver = Solver::<B64>::new(ctx);
        let x = solver.declare_bitvector(2, SourceLoc::unknown());
        let point = checkpoint(&mut solver);
        let paths = (0..9)
            .map(|signature| ResidentPath {
                coverage: Default::default(),
                clause_id: String::new(),
                signature,
                checkpoint: point.clone(),
                path: SamplePath {
                    terminal: Default::default(),
                    pre: [("x".into(), Val::Symbolic(x))].into(),
                    post: [("x".into(), Val::Symbolic(x))].into(),
                    result: Val::Symbolic(x),
                    memory: vec![],
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: vec![],
            })
            .collect::<Vec<_>>();
        let facts = paths
            .iter()
            .map(|p| {
                FastFacts::analyze(&p.path, &mut Solver::from_checkpoint(ctx, p.checkpoint.clone()), &p.records)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        (paths, facts)
    });
    let mut parent = super::tests::example_sample();
    parent.pre_memory.clear();
    parent.pre_registers.insert("x".into(), serde_json::json!({"bits":"00"}));
    let record = serde_json::json!({"sample_id":1, "operator":"A", "target_identity":ClassIdentity {
        scenario_config_id:"测试".into(), clause_id:String::new(), path_signature:0, guard_vector:String::new()
    }});
    let histories = paths.iter().map(|p| (("", p.signature), MutationHistory::default())).collect();
    let schemas: BTreeMap<_, _> = paths.iter().map(|p| (("", p.signature), SchemaSlot::new())).collect();
    let mut values = std::collections::BTreeSet::new();
    let mut rounds = 0;
    let result = managed.run_scopes(|ctx, _| {
        rounds += 1;
        let mut cache = HotMutators::with_capacity(&histories, &schemas, 8);
        let mut get = |index: usize, cold: bool| {
            let mut created = false;
            let mutator = cache
                .get_or_insert_with(("", index as u64), |history, schema| {
                    created = true;
                    SolverMutator::new(&paths[index], Some(&facts[index]), ctx, history, schema, &shared, &target)
                })
                .unwrap();
            assert_eq!(created, cold);
            if index == 0 {
                let mut rng = super::random_stream(42, "测试", 0);
                let res = mutator.generate_with_reason(&parent, &record, &mut rng).unwrap();
                if let Ok((sample, judged, _)) = res {
                    // 验证原地保留了 path_signature、后态与完整认证结果
                    assert_eq!(sample.path_signature, 0);
                    assert_eq!(judged.path_signature, 0);
                    assert_eq!(sample.post_registers["x"], sample.pre_registers["x"]);
                    assert_eq!(sample.result, sample.pre_registers["x"]);
                    assert!(judged.guard_unique && judged.post_unique);
                    assert!(values.insert(sample.pre_registers["x"]["bits"].as_str().unwrap().to_owned()));
                } else {
                    assert_eq!(rounds, 2);
                }
            }
        };
        if rounds == 1 {
            for index in 0..8 {
                get(index, true);
            }
            // 访问 0 将其刷新为最新，插入 8 应按 LRU 驱逐 1 而保留 0
            get(0, false);
            get(8, true);
            get(0, false);
            get(1, true);
            ScopeAction::Recycle
        } else {
            get(0, true);
            let mut rng = super::random_stream(42, "测试", 1);
            for step in 0..3 {
                let slot = cache
                    .get_or_insert_with(("", 0), |history, schema| {
                        assert_eq!(step, 1);
                        SolverMutator::new(&paths[0], Some(&facts[0]), ctx, history, schema, &shared, &target)
                    })
                    .unwrap();
                let timeout = if step == 0 { Duration::ZERO } else { Duration::from_secs(3) };
                let outcome = solve_mutation(Instant::now() + timeout, || {
                    slot.generate_cross_path(&parent, "测试", 2, GuardTarget::Any { avoid: &[] }, &mut rng)
                });
                match (step, outcome) {
                    (0, Attempt::Deferred) | (2, Attempt::ProvenExhausted(())) => (),
                    (1, Attempt::Generated((sample, _, judged, _))) => {
                        assert_eq!(sample.pre_registers["x"]["bits"], "00");
                        assert_eq!(sample.post_registers["x"]["bits"], "00");
                        assert_eq!(judged.path_signature, 0);
                    }
                    _ => panic!("跨路径任务没有延续同一路径的阻断历史或后态"),
                }
            }
            assert_eq!(cache.opens, 2, "中断后必须丢弃热槽，成功后继续复用");
            ScopeAction::Done(())
        }
    });
    assert_eq!(result, Some(()));
    assert_eq!(values, ["01", "10", "11"].map(String::from).into());
}

#[cfg(test)]
#[test]
fn solve_attempt_defers_interruptible_timeout_and_resource_exhausted() {
    use isla_lib::{
        error::{Z3QueryFailure, Z3Timeout},
        source_loc::SourceLoc,
    };
    let loc = SourceLoc::unknown();
    let deadline = Instant::now() + Duration::from_secs(60);
    let failure = || Z3QueryFailure {
        reason: "rlimit".into(),
        source_loc: loc,
        purpose: "test",
        wall: Duration::ZERO,
        limit: None,
    };
    for err in [
        ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
        ExecError::Smt(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
        ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "guard_retry_budget" }),
        ExecError::Smt(SmtError::DeferredQuery { source_loc: loc, purpose: "guard_retry_budget" }),
        ExecError::Unproven(SmtError::Z3ResourceExhausted(failure())),
        ExecError::Smt(SmtError::Z3ResourceExhausted(failure())),
        ExecError::Unproven(SmtError::Z3Timeout(Z3Timeout::Native(failure()))),
        ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(failure()))),
        ExecError::Unproven(SmtError::Z3Unknown(failure())),
        ExecError::Smt(SmtError::Z3Unknown(failure())),
    ] {
        let outcome: Attempt<bool, ()> = solve_attempt(deadline, || Err(err.clone()));
        assert!(matches!(outcome, Attempt::Deferred));
        let mut_outcome: Attempt<bool, ()> = solve_mutation(deadline, || Err(err));
        assert!(matches!(mut_outcome, Attempt::Deferred));
    }
}
