use super::*;
use crate::bitvector::b64::B64;

#[test]
fn round_footprint_includes_buffered_and_native_path_conditions() {
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    assert_eq!(solver.path_assertion_dag_nodes(), Some(1));
    let c = Exp::Var(solver.declare_const(Ty::Bool, location));
    let tx = solver.start_transaction_with_guard(Some(c.clone()));
    let d = Exp::Var(solver.declare_const(Ty::Bool, location));
    solver.assert(Exp::Or(Box::new(c), Box::new(d)));
    assert_eq!(solver.path_assertion_dag_nodes(), Some(3));
    solver.rollback_transaction(tx);
    assert_eq!(solver.path_assertion_dag_nodes(), Some(1));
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
    configure_tastic(Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let location = SourceLoc::unknown();
    let c = Exp::Var(solver.declare_const(Ty::Bool, location));
    let array_type = Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8)));
    let old_array = Exp::Var(solver.declare_const(array_type.clone(), location));
    let new_array = Exp::Var(solver.declare_const(array_type, location));
    let array = solver.define_const(Exp::Ite(Box::new(c.clone()), Box::new(old_array), Box::new(new_array)), location);
    let value = solver.declare_const(Ty::BitVec(8), location);
    let tx = solver.start_transaction_with_guard(Some(c));
    solver.assert_eq(Exp::Var(value), Exp::Select(Box::new(Exp::Var(array)), Box::new(smtlib::bits64(0, 64))));
    let sample = solver.observe_read_choices(&Val::Bits(B64::new(0, 64)), &Val::Symbolic(value));
    assert_eq!((sample.ites, sample.decided, sample.incomplete), (1, 1, false));
    solver.rollback_transaction(tx);
}
