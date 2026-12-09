use super::*;
use crate::bitvector::b64::B64;
use z3_timeout::test_query_count;

#[test]
fn locked_queries_certify_only_the_original_formula() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (first, second, contradictory, checks, expected) in [
        (true, true, false, 1, Sat),
        (false, true, false, 3, Sat),
        (false, false, false, 5, Sat),
        (true, true, true, 2, Unsat),
    ] {
        let mut solver = Solver::<B64>::new(&ctx);
        let a = solver.declare_const(Ty::Bool, info);
        let b = solver.declare_const(Ty::Bool, info);
        let c = solver.declare_const(Ty::Bool, info);
        solver.remember_witness_inputs(&[
            (a, ConstantValue::Bool(first)),
            (b, ConstantValue::Bool(second)),
            (c, ConstantValue::Bool(false)),
        ]);
        let a = solver.translate_exp(&Exp::Var(a));
        let b = solver.translate_exp(&Exp::Var(b));
        let c = solver.translate_exp(&Exp::Var(c));
        let mut roots = vec![a.z3_ast, b.z3_ast];
        let opposite = c.mk_not();
        if contradictory {
            roots.push(opposite.z3_ast);
        }
        let before = test_query_count();
        assert_eq!(solver.locked_query(&roots, &[c.z3_ast], None, info, Instant::now()), Some(expected.clone()));
        assert_eq!(test_query_count() - before, checks);
        assert!(solver.range_refutations.is_empty());
        assert_eq!(solver.has_stashed_model(), expected == Sat);
        if expected == Sat {
            for term in [a, b, c] {
                assert_eq!(
                    unsafe { evaluate_bool(&ctx, solver.stashed_model.unwrap(), term.z3_ast, false) },
                    Some(true)
                );
            }
        }
    }
}

#[test]
fn locked_query_stops_before_publishing_a_model() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_const(Ty::Bool, loc);
    solver.remember_witness_inputs(&[(x, ConstantValue::Bool(true))]);
    let x = solver.translate_exp(&Exp::Var(x));
    let result =
        program_control::stop_after_checks(0, || solver.locked_query(&[x.z3_ast], &[], None, loc, Instant::now()));
    assert_eq!(result, Some(Error(SmtError::ProgramStopped)));
    assert!(!solver.has_stashed_model());
}

#[test]
fn exit_model_preserves_array_enum_function_and_rollback() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let index = solver.declare_bitvector(8, info);
    let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::Bool)), info);
    let enumeration = solver.get_enum(Name::from_u32(170), 2);
    let tag = solver.declare_const(Ty::Enum(enumeration), info);
    let error_leaf = solver.declare_const(Ty::Bool, info);
    let function = solver.fresh();
    solver.add(Def::DeclareFun(function, vec![Ty::Bool], Ty::Bool));
    solver.remember_witness_inputs(&[
        (index, ConstantValue::Bv64(8, 7)),
        (tag, ConstantValue::Enum(enumeration.first_member())),
    ]);
    let tx = solver.start_transaction();
    let read = Exp::Select(Box::new(Exp::Var(array)), Box::new(Exp::Var(index)));
    let other = Exp::Select(Box::new(Exp::Var(array)), Box::new(Exp::Bits64(B64::new(8, 8))));
    let member = Exp::Enum(EnumMember { enum_id: enumeration, member: 1 });
    let formulas = [
        read,
        Exp::Eq(Box::new(Exp::Var(error_leaf)), Box::new(other.clone())),
        Exp::Not(Box::new(other)),
        Exp::Eq(Box::new(Exp::Var(tag)), Box::new(member)),
        Exp::App(function, vec![Exp::Bool(true)]),
        Exp::Not(Box::new(Exp::App(function, vec![Exp::Bool(false)]))),
    ];
    for formula in &formulas {
        solver.assert(formula.clone());
    }
    let before = test_query_count();
    assert_eq!(solver.check_region_exit(info, true, error_leaf), Some(Sat));
    assert_eq!(solver.cached_bool_value(&Exp::Var(error_leaf)).unwrap(), Some(false));
    assert_eq!(test_query_count() - before, 1);
    assert_eq!(Model::new(&solver).get_var(index).unwrap().unwrap_exp(), Exp::Bits64(B64::new(7, 8)));
    for formula in &formulas {
        assert_eq!(solver.cached_bool_value(formula).unwrap(), Some(true));
    }
    solver.rollback_transaction(tx);
    assert!(!solver.has_stashed_model());
    solver.assert(Exp::Not(Box::new(formulas[0].clone())));
    assert_eq!(solver.check_sat(info), Sat);
    assert_eq!(solver.cached_bool_value(&formulas[0]).unwrap(), Some(false));
}

#[test]
fn checkpoint_supplies_scalar_locks_to_another_worker() {
    if !crate::run_in_test_process(concat!(module_path!(), "::checkpoint_supplies_scalar_locks_to_another_worker")) {
        return;
    }
    configure_tastic(Tactic::Default);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let x = solver.declare_bitvector(8, info);
    let stale = solver.translate_exp(&Exp::Var(x)).mk_eq(&Ast::mk_bv_u64(&ctx, 8, 15));
    let query = solver.query_from_assertions(&[stale.z3_ast]);
    assert_eq!(timeout_Z3_solver_check_assumptions(ctx.z3_ctx, query.z3_solver, &[], info).unwrap(), Z3_L_TRUE);
    solver.record_check_result(&Sat, query.z3_solver);
    let point = checkpoint(&mut solver);
    std::thread::spawn(move || {
        let receiver = Context::new(Config::new());
        let mut worker = Solver::from_checkpoint(&receiver, point);
        let guard = worker.translate_exp(&Exp::Var(x)).mk_eq(&Ast::mk_bv_u64(&receiver, 8, 19));
        let before = test_query_count();
        assert_eq!(worker.locked_query(&[guard.z3_ast], &[], None, info, Instant::now()), Some(Sat));
        assert_eq!(test_query_count() - before, 3);
        assert_eq!(Model::new(&worker).get_var(x).unwrap().unwrap_exp(), Exp::Bits64(B64::new(19, 8)));
    })
    .join()
    .unwrap();
}

#[test]
fn explanation_unknown_and_expired_query_publish_no_proof() {
    configure_tastic(Tactic::Qfaufbv);
    let mut config = Config::new();
    config.set_param_value("timeout", "60000");
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_const(Ty::Bool, info);
    solver.remember_witness_inputs(&[(x, ConstantValue::Bool(false))]);
    let x = solver.translate_exp(&Exp::Var(x));
    let before = test_query_count();
    let result = test_queries::with_results([None, Some(Z3_L_UNDEF)], || {
        solver.locked_query(&[x.z3_ast], &[], None, info, Instant::now())
    });
    assert!(matches!(result, Some(Error(SmtError::Z3Unknown(_)))));
    assert_eq!(test_query_count() - before, 2);
    let expired = Instant::now() - Duration::from_secs(61);
    let Some(Error(SmtError::Z3Timeout(Z3Timeout::Native(failure)))) =
        solver.locked_query(&[x.z3_ast], &[], None, info, expired)
    else {
        panic!("耗尽的单查询预算必须交付原生超时");
    };
    assert_eq!(failure.reason, "timeout");
    assert_eq!(failure.limit, Some(Duration::from_secs(60)));
    assert_eq!(test_query_count() - before, 2);
    assert!(!solver.has_stashed_model());
    assert!(solver.range_refutations.is_empty());
}
