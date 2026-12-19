//! 每个热槽在本轮上下文中复用同一求解器和增量阻断历史。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    error::{ExecError, SmtError},
    executor::samples::{
        mutation::{ExhaustionReason, GuardTarget, MutationHistory, MutationOutcome, PathMutator},
        Sample,
    },
    ir::SharedState,
    smt::{Context, Model, Solver},
};
use rand::RngCore;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::collections::{BTreeMap, VecDeque};
use std::{cell::RefCell, time::Duration};

/// 只有完整目标的不可满足证明允许调度器关闭任务。
pub(super) enum Attempt<T, E> {
    Generated(T),
    ProvenExhausted(E),
    Deferred,
    Stopped,
}

pub(super) fn solve_attempt<T, E>(
    limit: Duration,
    solve: impl FnOnce() -> Result<Result<T, E>, ExecError>,
) -> Attempt<T, E> {
    match isla_lib::smt::with_interruptible_query(limit, || solve().map(Some)) {
        Ok(Some(Ok(value))) => Attempt::Generated(value),
        Ok(Some(Err(reason))) => Attempt::ProvenExhausted(reason),
        Ok(None) => Attempt::Deferred,
        Err(ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped)) => Attempt::Stopped,
        Err(error) => panic!("求解器变异失败：{error}"),
    }
}

type PathKey<'a> = (&'a str, u64);

/// 所有生产者共用路径历史表。热槽和隔离任务仅借用同一日志的句柄，求解器与符号留在各自上下文。
pub(super) struct HotMutators<'a, 'ctx, 'ir, B: BV> {
    histories: &'ctx BTreeMap<PathKey<'a>, MutationHistory>,
    mutators: BTreeMap<PathKey<'a>, SolverMutator<'a, 'ctx, 'ir, B>>,
    order: VecDeque<PathKey<'a>>,
}

impl<'a, 'ctx, 'ir, B: BV> HotMutators<'a, 'ctx, 'ir, B> {
    pub(super) fn new(histories: &'ctx BTreeMap<PathKey<'a>, MutationHistory>) -> Self {
        Self { histories, mutators: BTreeMap::new(), order: VecDeque::new() }
    }

    pub(super) fn get_or_insert_with(
        &mut self,
        key: PathKey<'a>,
        create: impl FnOnce(MutationHistory) -> SolverMutator<'a, 'ctx, 'ir, B>,
    ) -> &SolverMutator<'a, 'ctx, 'ir, B> {
        const CAPACITY: usize = 8;
        if !self.mutators.contains_key(&key) {
            if self.mutators.len() == CAPACITY {
                let oldest = self.order.pop_front().unwrap();
                self.mutators.remove(&oldest).unwrap();
            }
            let history = self.histories[&key].clone();
            self.mutators.insert(key, create(history));
            self.order.push_back(key);
        }
        &self.mutators[&key]
    }

    pub(super) fn with_isolated<R>(
        &mut self,
        path: &'a ResidentPath<B>,
        ctx: &Context,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
        run: impl FnOnce(&SolverMutator<'a, '_, 'ir, B>) -> R,
    ) -> R {
        let key = (path.clause_id.as_str(), path.signature);
        let slot = SolverMutator::new(path, ctx, self.histories[&key].clone(), shared, target);
        run(&slot)
    }
}

pub struct SolverMutator<'a, 'ctx, 'ir, B: BV> {
    pub path: &'a ResidentPath<B>,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    solver: RefCell<Solver<'ctx, B>>,
    mutator: RefCell<PathMutator<B>>,
    pub changes: RefCell<Vec<Value>>,
}
impl<'a, 'ctx, 'ir, B: BV> SolverMutator<'a, 'ctx, 'ir, B> {
    pub fn new(
        path: &'a ResidentPath<B>,
        context: &'ctx Context,
        history: MutationHistory,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
    ) -> Self {
        let solver = Solver::from_checkpoint(context, path.checkpoint.clone());
        let mutator = PathMutator::from_history(&path.path, &solver, &path.records, history);
        Self {
            path,
            shared,
            target,
            solver: RefCell::new(solver),
            mutator: RefCell::new(mutator),
            changes: RefCell::new(Vec::new()),
        }
    }

    #[cfg(feature = "fuzz-ablation")]
    pub fn set_structured_bitvec(&self, enabled: bool) {
        self.mutator.borrow_mut().structured_bitvec = enabled;
    }

    fn finish_sample(&self, sample: &mut Sample, model: &mut Model<B>) -> Result<(), ExecError> {
        sample.clause_id.clone_from(&self.path.clause_id);
        sample.isa_state = crate::isarch::samples::isa_state(self.target, sample, model, self.shared)?;
        sample.path_signature = 0;
        sample.class_id = None;
        sample.post_registers.clear();
        sample.post_memory.clear();
        sample.result = Value::Null;
        sample.ret_val.clear();
        Ok(())
    }

    pub(super) fn generate(
        &self,
        parent: &Sample,
        record: &Value,
        rng: &mut ChaCha8Rng,
    ) -> Result<Option<Sample>, ExecError> {
        match self.generate_with_reason(parent, record, rng)? {
            Ok(sample) => Ok(Some(sample)),
            Err(_) => Ok(None),
        }
    }

    pub(super) fn generate_with_reason(
        &self,
        parent: &Sample,
        record: &Value,
        rng: &mut ChaCha8Rng,
    ) -> Result<Result<Sample, ExhaustionReason>, ExecError> {
        let identity: ClassIdentity = serde_json::from_value(record["target_identity"].clone()).unwrap();
        assert_eq!(identity.path_key(), (self.path.clause_id.as_str(), self.path.signature));
        assert_eq!(parent.clause_id, identity.clause_id);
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
            MutationOutcome::Exhausted(reason) => return Ok(Err(reason)),
        };
        *self.changes.borrow_mut() = changed.changes;
        let mut sample = changed.sample;
        sample.sample_id = record["sample_id"].as_u64().unwrap();
        Ok(Ok(sample))
    }

    pub(super) fn generate_cross_path(
        &self,
        parent: &Sample,
        scenario: &str,
        sample_id: u64,
        target: GuardTarget<'_>,
        smt_timeout: Duration,
        rng: &mut ChaCha8Rng,
    ) -> Attempt<(Sample, ClassIdentity), ()> {
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        solve_attempt(smt_timeout, || {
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
                return Ok(Err(()));
            };
            *self.changes.borrow_mut() = changed.changes;
            let mut sample = changed.sample;
            sample.sample_id = sample_id;
            let realized = ClassIdentity {
                scenario_config_id: scenario.to_owned(),
                clause_id: self.path.clause_id.clone(),
                path_signature: self.path.signature,
                guard_vector: changed.guard_vector,
            };
            Ok(Ok((sample, realized)))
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
fn 热槽命中不重建且仅驱逐最早插入的路径() {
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
    let paths = managed.with_context(|ctx| {
        let mut solver = Solver::<B64>::new(ctx);
        let x = solver.declare_bitvector(2, SourceLoc::unknown());
        let point = checkpoint(&mut solver);
        (0..9)
            .map(|signature| ResidentPath {
                coverage: Default::default(),
                clause_id: String::new(),
                signature,
                checkpoint: point.clone(),
                path: SamplePath {
                    terminal: Default::default(),
                    pre: [("x".into(), Val::Symbolic(x))].into(),
                    post: Default::default(),
                    result: Val::Symbolic(x),
                    memory: vec![],
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: vec![],
            })
            .collect::<Vec<_>>()
    });
    let mut parent = super::tests::example_sample();
    parent.pre_memory.clear();
    parent.pre_registers.insert("x".into(), serde_json::json!({"bits":"00"}));
    let record = serde_json::json!({"sample_id":1, "operator":"A", "target_identity":ClassIdentity {
        scenario_config_id:"测试".into(), clause_id:String::new(), path_signature:0, guard_vector:String::new()
    }});
    let histories = paths.iter().map(|p| (("", p.signature), MutationHistory::default())).collect();
    let mut values = std::collections::BTreeSet::new();
    let mut rounds = 0;
    let result = managed.run_scopes(|ctx, _| {
        rounds += 1;
        let mut cache = HotMutators::new(&histories);
        let mut get = |index: usize, cold: bool| {
            let mut created = false;
            let mutator = cache.get_or_insert_with(("", index as u64), |history| {
                created = true;
                SolverMutator::new(&paths[index], ctx, history, &shared, &target)
            });
            assert_eq!(created, cold);
            if index == 0 {
                let mut rng = super::random_stream(42, "测试", 0);
                let sample = mutator.generate(&parent, &record, &mut rng).unwrap();
                if let Some(sample) = sample {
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
            get(0, false);
            get(8, true);
            get(1, false);
            get(0, true);
            ScopeAction::Recycle
        } else {
            get(0, true);
            let cold = ManagedContext::new(Config::for_model());
            let mut rng = super::random_stream(42, "测试", 1);
            for step in 0..3 {
                let outcome = cold.with_ephemeral_context(|isolated| {
                    cache.with_isolated(&paths[0], isolated, &shared, &target, |slot| {
                        let timeout = if step == 0 { Duration::ZERO } else { Duration::from_secs(3) };
                        slot.generate_cross_path(&parent, "测试", 2, GuardTarget::Any { avoid: &[] }, timeout, &mut rng)
                    })
                });
                match (step, outcome) {
                    (0, Attempt::Deferred) | (2, Attempt::ProvenExhausted(())) => (),
                    (1, Attempt::Generated((sample, _))) => assert_eq!(sample.pre_registers["x"]["bits"], "00"),
                    _ => panic!("隔离任务没有延续同一路径的阻断历史"),
                }
            }
            ScopeAction::Done(())
        }
    });
    assert_eq!(result, Some(()));
    assert_eq!(values, ["01", "10", "11"].map(String::from).into());
}
