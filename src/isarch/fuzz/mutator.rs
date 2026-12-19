//! 求解器变异器持有常驻求解器；trait 的不可变接收者通过局部可变状态复用事务。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    error::ExecError,
    executor::samples::{
        mutation::{GuardTarget, PathMutator},
        Sample,
    },
    ir::SharedState,
    smt::{Context, Model, Solver},
};
use rand::RngCore;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::{cell::RefCell, time::Duration};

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
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
    ) -> Self {
        let solver = Solver::from_checkpoint(context, path.checkpoint.clone());
        let mutator = PathMutator::new(&path.path, &solver, &path.records);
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
        let identity: ClassIdentity = serde_json::from_value(record["target_identity"].clone()).unwrap();
        assert_eq!(identity.path_key(), (self.path.clause_id.as_str(), self.path.signature));
        assert_eq!(parent.clause_id, identity.clause_id);
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        let changed = mutator.generate(
            &self.path.path,
            &mut solver,
            self.shared,
            parent,
            &identity.guard_vector,
            record["operator"] == "B",
            &mut || rng.next_u64(),
        )?;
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
        sample.sample_id = record["sample_id"].as_u64().unwrap();
        sample.path_signature = 0;
        sample.class_id = None;
        sample.post_registers.clear();
        sample.post_memory.clear();
        sample.result = Value::Null;
        sample.ret_val.clear();
        Ok(Some(sample))
    }

    pub(super) fn generate_cross_path(
        &self,
        parent: &Sample,
        scenario: &str,
        sample_id: u64,
        target: GuardTarget<'_>,
        smt_timeout: Option<Duration>,
        rng: &mut ChaCha8Rng,
    ) -> Result<Option<(Sample, ClassIdentity)>, ExecError> {
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        let run_query = || {
            mutator
                .generate_cross_path(&self.path.path, &mut solver, self.shared, parent, target, &mut || rng.next_u64())
        };
        let changed = match smt_timeout {
            Some(limit) => isla_lib::smt::with_interruptible_timeout(limit, run_query)?,
            None => run_query()?,
        };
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
