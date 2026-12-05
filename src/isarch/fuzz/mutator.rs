//! 求解器变异器持有常驻求解器；trait 的不可变接收者通过局部可变状态复用事务。
use super::{corpus::ClassIdentity, Mutator};
use crate::isarch::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    executor::samples::{
        mutation::{PathMutator, ReadPreference},
        Sample,
    },
    ir::SharedState,
    smt::{
        smtlib::{bits64, Exp},
        Context, Model, Solver, Sym,
    },
};
use rand::RngCore;
use rand_chacha::ChaCha8Rng;
use serde_json::Value;
use std::cell::RefCell;

/// 对参与守卫的 RISC-V 64 位读取，在其取值为有效叶页表项时限制物理页号。
fn prefer_leaf_ppn(read: &Exp<Sym>, width: u32) -> Option<ReadPreference> {
    if width != 64 {
        return None;
    }
    let valid = Exp::Eq(Box::new(Exp::Extract(0, 0, Box::new(read.clone()))), Box::new(bits64(1, 1)));
    let permissions = Exp::Neq(Box::new(Exp::Extract(2, 1, Box::new(read.clone()))), Box::new(bits64(2, 2)));
    let leaf =
        Exp::Neq(Box::new(Exp::Bvand(Box::new(read.clone()), Box::new(bits64(0xa, 64)))), Box::new(bits64(0, 64)));
    let when = Exp::And(Box::new(valid), Box::new(Exp::And(Box::new(permissions), Box::new(leaf))));
    Some(ReadPreference { when, bits: 46..54, value: bits64(0, 8) })
}

pub struct SolverMutator<'a, 'ctx, 'ir, B: BV> {
    pub path: &'a ResidentPath<B>,
    shared: &'a SharedState<'ir, B>,
    target: &'a dyn Target<B>,
    solver: RefCell<Solver<'ctx, B>>,
    mutator: RefCell<PathMutator<B>>,
    pub changes: RefCell<Vec<Value>>,
    pub ppn_overflow_retained_for_class: RefCell<bool>,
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
            ppn_overflow_retained_for_class: RefCell::new(false),
        }
    }
}
impl<B: BV> Mutator for SolverMutator<'_, '_, '_, B> {
    fn mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Sample {
        self.try_mutate(parent, record, rng).expect("目标类当前可变字段的取值已耗尽")
    }
    fn try_mutate(&self, parent: &Sample, record: &Value, rng: &mut ChaCha8Rng) -> Option<Sample> {
        let identity: ClassIdentity = serde_json::from_value(record["target_identity"].clone()).unwrap();
        assert_eq!(identity.path_signature, self.path.signature);
        let mut solver = self.solver.borrow_mut();
        let mut mutator = self.mutator.borrow_mut();
        let avoid_overflow = record["avoid_known_ppn_overflow"].as_bool().expect("A/B 请求必须携带 PPN 偏好开关");
        mutator.read_preference = (avoid_overflow && self.target.arch_name() == "riscv").then_some(prefer_leaf_ppn);
        let changed = mutator
            .generate(
                &self.path.path,
                &mut solver,
                self.shared,
                parent,
                &identity.guard_vector,
                record["operator"] == "B",
                &mut || rng.next_u64(),
            )
            .expect("求解器变异失败");
        if std::env::var_os("ISLA_MUTATION_PROFILE").is_some() {
            eprintln!("[FUZZ_SOLVER_PROFILE] {}", serde_json::to_string(&mutator.profile).unwrap());
        }
        *self.ppn_overflow_retained_for_class.borrow_mut() = mutator.read_preference_conflicts_with_class;
        changed.map(|changed| {
            *self.changes.borrow_mut() = changed.changes;
            let mut sample = changed.sample;
            sample.isa_state =
                crate::isarch::samples::isa_state(self.target, &sample, &mut Model::new(&solver), self.shared)
                    .expect("变异前态展示失败");
            sample.sample_id = record["sample_id"].as_u64().unwrap();
            sample.path_signature = 0;
            sample.class_id = None;
            sample.post_registers.clear();
            sample.post_memory.clear();
            sample.result = Value::Null;
            sample.ret_val.clear();
            sample
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::smtlib::{bits64, Exp};
    use isla_lib::smt::{Config, SmtResult};
    use isla_lib::source_loc::SourceLoc;

    #[test]
    fn riscv_preference_selects_only_valid_leaf_entries() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        assert!(prefer_leaf_ppn(&bits64(3, 32), 32).is_none());
        for (flags, leaf) in [(0, false), (1, false), (2, false), (3, true), (5, false), (9, true), (15, true)] {
            let preference = prefer_leaf_ppn(&bits64(0x003f_c000_0000_0000 | flags, 64), 64).unwrap();
            assert_eq!(preference.bits, 46..54);
            assert_eq!(preference.value, bits64(0, 8));
            let condition = Exp::Eq(Box::new(preference.when), Box::new(Exp::Bool(leaf)));
            assert!(matches!(solver.check_sat_with(&condition, SourceLoc::unknown()), SmtResult::Sat));
        }
    }
}
