//! 变异、读取求解模型与具体化共用一次求解作用域。路径间只保留具体值历史。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    error::ExecError,
    executor::samples::{
        mutation::{ExhaustionReason, MutationHistory, MutationOutcome, PathMutator},
        Sample,
    },
    ir::SharedState,
    smt::{ManagedContext, Model},
};
use rand::RngCore;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::cell::RefCell;

pub struct SolverMutator<'a, 'ir, B: BV> {
    pub path: &'a ResidentPath<B>,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    state: RefCell<(&'a mut ManagedContext, &'a mut MutationHistory)>,
    #[cfg(feature = "fuzz-ablation")]
    structured_bitvec: bool,
    pub changes: RefCell<Vec<Value>>,
}
impl<'a, 'ir, B: BV> SolverMutator<'a, 'ir, B> {
    pub fn new(
        path: &'a ResidentPath<B>,
        context: &'a mut ManagedContext,
        history: &'a mut MutationHistory,
        shared: &'a SharedState<'ir, B>,
        target: &'a dyn Target<B>,
    ) -> Self {
        Self {
            path,
            shared,
            target,
            state: RefCell::new((context, history)),
            #[cfg(feature = "fuzz-ablation")]
            structured_bitvec: true,
            changes: RefCell::new(Vec::new()),
        }
    }

    #[cfg(feature = "fuzz-ablation")]
    pub fn set_structured_bitvec(mut self, enabled: bool) -> Self {
        self.structured_bitvec = enabled;
        self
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
        let mut state = self.state.borrow_mut();
        let (context, history) = &mut *state;
        context.with_solver(&self.path.checkpoint, |solver| {
            let mut mutator =
                PathMutator::from_history(&self.path.path, solver, &self.path.records, std::mem::take(*history));
            #[cfg(feature = "fuzz-ablation")]
            {
                mutator.structured_bitvec = self.structured_bitvec;
            }
            let outcome = mutator.generate_with_reason(
                &self.path.path,
                solver,
                self.shared,
                parent,
                &identity.guard_vector,
                record["operator"] == "B",
                &mut || rng.next_u64(),
            );
            if std::env::var_os("ISLA_MUTATION_PROFILE").is_some() {
                eprintln!("[FUZZ_SOLVER_PROFILE] {}", serde_json::to_string(&mutator.profile).unwrap());
            }
            **history = mutator.into_history();
            let changed = match outcome? {
                MutationOutcome::Mutated(changed) => changed,
                MutationOutcome::Exhausted(reason) => return Ok(Err(reason)),
            };
            *self.changes.borrow_mut() = changed.changes;
            let mut sample = changed.sample;
            sample.clause_id.clone_from(&self.path.clause_id);
            sample.isa_state =
                crate::isarch::samples::isa_state(self.target, &sample, &mut Model::new(solver), self.shared)?;
            sample.sample_id = record["sample_id"].as_u64().unwrap();
            sample.path_signature = 0;
            sample.class_id = None;
            sample.post_registers.clear();
            sample.post_memory.clear();
            sample.result = Value::Null;
            sample.ret_val.clear();
            Ok(Ok(sample))
        })
    }
}

impl<B: BV> Mutator for SolverMutator<'_, '_, B> {
    fn mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Sample {
        self.try_mutate(parent, record, rng).expect("目标类当前可变字段的取值已耗尽")
    }

    fn try_mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Option<Sample> {
        self.generate(parent, record, rng).expect("求解器变异失败")
    }
}
