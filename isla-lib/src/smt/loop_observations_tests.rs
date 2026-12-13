use super::*;
use crate::bitvector::b64::B64;

#[test]
fn round_footprint_includes_buffered_and_native_path_conditions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    assert_eq!(
        solver.observe_path_assertions(std::iter::empty()).map(|row| row["dag_nodes"].as_u64().unwrap()),
        Some(1)
    );
    let c = Exp::Var(solver.declare_const(Ty::Bool, location));
    let tx = solver.start_transaction_with_guard(Some(c.clone()));
    let d = Exp::Var(solver.declare_const(Ty::Bool, location));
    solver.assert(Exp::Or(Box::new(c), Box::new(d)));
    assert_eq!(
        solver.observe_path_assertions(std::iter::empty()).map(|row| row["dag_nodes"].as_u64().unwrap()),
        Some(3)
    );
    solver.rollback_transaction(tx);
    assert_eq!(
        solver.observe_path_assertions(std::iter::empty()).map(|row| row["dag_nodes"].as_u64().unwrap()),
        Some(1)
    );
}

#[test]
fn read_observation_distinguishes_open_and_explicitly_fixed_ite() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    let c = Exp::Var(solver.declare_const(Ty::Bool, location));
    let a = Exp::Var(solver.declare_const(Ty::BitVec(8), location));
    let b = Exp::Var(solver.declare_const(Ty::BitVec(8), location));
    let value = Val::Symbolic(solver.define_const(Exp::Ite(Box::new(c.clone()), Box::new(a), Box::new(b)), location));
    let open = solver.observe_read_choices(&Val::Bits(B64::new(0, 64)), &value);
    assert_eq!((open.ites, open.decided), (1, 0));
    let tx = solver.start_transaction_with_guard(Some(Exp::Not(Box::new(c))));
    let fixed = solver.observe_read_choices(&Val::Bits(B64::new(0, 64)), &value);
    assert_eq!((fixed.ites, fixed.decided, fixed.explicit_conditions), (1, 1, true));
    solver.rollback_transaction(tx);
}

#[test]
fn read_observation_follows_the_sequential_ram_select_equality() {
    use crate::memory::{install_seq_memory, Memory};

    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut memory = Memory::new();
    install_seq_memory(&mut memory, 64, &mut solver, false);
    let location = SourceLoc::unknown();
    let merged = Exp::Var(solver.declare_const(Ty::Bool, location));
    let data = Exp::Var(solver.declare_const(Ty::Bool, location));
    let old = Exp::Var(memory.ram_version().unwrap());
    let address = Val::Bits(B64::new(0, 64));
    let written = Exp::Store(
        Box::new(old.clone()),
        Box::new(smtlib::bits64(0, 61)),
        Box::new(Exp::Ite(Box::new(data), Box::new(smtlib::bits64(1, 64)), Box::new(smtlib::bits64(2, 64)))),
    );
    let array = solver.define_const(Exp::Ite(Box::new(merged.clone()), Box::new(written), Box::new(old)), location);
    memory.set_ram_version(array);

    for (guard, expected) in [(Some(merged), 1), (None, 0)] {
        let tx = solver.start_transaction_with_guard(guard);
        let value =
            memory.read(Val::Unit, address.clone(), Val::I128(1), &mut solver, false, ReadOpts::default()).unwrap();
        let sample = solver.observe_read_choices(&address, &value);
        assert_eq!((sample.ites, sample.decided, sample.incomplete), (2, expected, false));
        solver.rollback_transaction(tx);
    }
}

#[test]
fn read_observation_retains_both_the_asserted_conjunction_and_its_conjuncts() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    let c = Exp::Var(solver.declare_const(Ty::Bool, location));
    let d = Exp::Var(solver.declare_const(Ty::Bool, location));
    let guard = Exp::And(Box::new(c.clone()), Box::new(d));
    let a = Exp::Var(solver.declare_const(Ty::BitVec(8), location));
    let b = Exp::Var(solver.declare_const(Ty::BitVec(8), location));
    let address =
        Val::Symbolic(solver.define_const(Exp::Ite(Box::new(c), Box::new(a.clone()), Box::new(b.clone())), location));
    let value =
        Val::Symbolic(solver.define_const(Exp::Ite(Box::new(guard.clone()), Box::new(a), Box::new(b)), location));
    let tx = solver.start_transaction_with_guard(None);
    solver.assert(guard);
    let sample = solver.observe_read_choices(&address, &value);
    assert_eq!((sample.ites, sample.decided, sample.incomplete), (2, 2, false));
    solver.rollback_transaction(tx);
}
