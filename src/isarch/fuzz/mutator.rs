//! 每个热槽在本轮上下文中复用同一求解器和增量阻断历史。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    error::ExecError,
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

type PathKey<'a> = (&'a str, u64);

/// 同一条路径的持久历史只有一份。驻留时由 PathMutator 同步追加每个新投影，
/// 驱逐或离开作用域时按所有权移回 histories，不复制投影或保留原生对象。
pub(super) struct HotMutators<'a, 'ctx, 'ir, B: BV> {
    histories: &'ctx mut BTreeMap<PathKey<'a>, MutationHistory>,
    mutators: BTreeMap<PathKey<'a>, SolverMutator<'a, 'ctx, 'ir, B>>,
    order: VecDeque<PathKey<'a>>,
}

impl<'a, 'ctx, 'ir, B: BV> HotMutators<'a, 'ctx, 'ir, B> {
    pub(super) fn new(histories: &'ctx mut BTreeMap<PathKey<'a>, MutationHistory>) -> Self {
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
                self.release(oldest);
            }
            let history = std::mem::take(self.histories.entry(key).or_default());
            self.mutators.insert(key, create(history));
            self.order.push_back(key);
        }
        &self.mutators[&key]
    }

    fn release(&mut self, key: PathKey<'a>) {
        let slot = self.mutators.remove(&key).unwrap();
        *self.histories.get_mut(&key).unwrap() = slot.mutator.into_inner().into_history();
    }
}

impl<B: BV> Drop for HotMutators<'_, '_, '_, B> {
    fn drop(&mut self) {
        while let Some(key) = self.order.pop_front() {
            self.release(key);
        }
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
        let outcome = mutator.generate_with_reason(
            &self.path.path,
            &mut solver,
            self.shared,
            parent,
            &identity.guard_vector,
            record["operator"] == "B",
            &mut || rng.next_u64(),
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
        sample.clause_id.clone_from(&self.path.clause_id);
        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        sample.isa_state = crate::isarch::samples::isa_state(self.target, &sample, &mut model, self.shared)?;
        sample.sample_id = record["sample_id"].as_u64().unwrap();
        sample.path_signature = 0;
        sample.class_id = None;
        sample.post_registers.clear();
        sample.post_memory.clear();
        sample.result = Value::Null;
        sample.ret_val.clear();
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
    ) -> Result<Option<(Sample, ClassIdentity)>, ExecError> {
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        isla_lib::smt::with_interruptible_query(smt_timeout, || {
            let changed =
                mutator.generate_cross_path(&self.path.path, &mut solver, self.shared, parent, target, &mut || {
                    rng.next_u64()
                })?;
            if std::env::var_os("ISLA_MUTATION_PROFILE").is_some() {
                eprintln!("[FUZZ_SOLVER_PROFILE] {}", serde_json::to_string(&mutator.profile).unwrap());
            }
            let Some(changed) = changed else {
                return Ok(None);
            };
            *self.changes.borrow_mut() = changed.changes;
            let mut sample = changed.sample;
            sample.clause_id.clone_from(&self.path.clause_id);
            let mut model = Model::new(&solver);
            model.set_complete_model(true);
            sample.isa_state = crate::isarch::samples::isa_state(self.target, &sample, &mut model, self.shared)?;
            sample.sample_id = sample_id;
            sample.path_signature = 0;
            sample.class_id = None;
            sample.post_registers.clear();
            sample.post_memory.clear();
            sample.result = Value::Null;
            sample.ret_val.clear();
            let realized = ClassIdentity {
                scenario_config_id: scenario.to_owned(),
                clause_id: self.path.clause_id.clone(),
                path_signature: self.path.signature,
                guard_vector: changed.guard_vector,
            };
            Ok(Some((sample, realized)))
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
    let mut histories = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeSet::new();
    let mut rounds = 0;
    let result = managed.run_scopes(|ctx, _| {
        rounds += 1;
        let mut cache = HotMutators::new(&mut histories);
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
            ScopeAction::Done(())
        }
    });
    assert_eq!(result, Some(()));
    assert_eq!(values, ["01", "10", "11"].map(String::from).into());
}
