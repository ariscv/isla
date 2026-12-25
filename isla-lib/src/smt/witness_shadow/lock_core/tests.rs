use super::*;
use crate::bitvector::b64::B64;
use z3_timeout::test_query_count;

fn in_default_tactic_process(name: &str, body: impl FnOnce()) {
    const ENV: &str = "ISLA_LOCK_CORE_CHILD";
    if std::env::var_os(ENV).is_some() {
        configure_tastic(Tactic::Default);
        body();
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
        .env(ENV, "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn warm_solver_witness_locks_relax_on_core_and_return_unsat_on_empty_lock_core() {
    in_default_tactic_process(
        "smt::witness_shadow::lock_core::tests::warm_solver_witness_locks_relax_on_core_and_return_unsat_on_empty_lock_core",
        || {
            let ctx = Context::new(Config::new());
            let info = SourceLoc::unknown();
            for (first, second, contradictory, expected_checks, expected) in [
                (true, true, false, 1, Z3_L_TRUE),
                (false, true, false, 2, Z3_L_TRUE),
                (false, false, false, 3, Z3_L_TRUE),
                (true, true, true, 1, Z3_L_FALSE),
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
                let a_ast = solver.translate_exp(&Exp::Var(a));
                let b_ast = solver.translate_exp(&Exp::Var(b));
                let c_ast = solver.translate_exp(&Exp::Var(c));
                unsafe {
                    Z3_solver_assert(ctx.z3_ctx, solver.z3_solver, a_ast.z3_ast);
                    Z3_solver_assert(ctx.z3_ctx, solver.z3_solver, b_ast.z3_ast);
                    if contradictory {
                        let not_c = c_ast.mk_not();
                        Z3_solver_assert(ctx.z3_ctx, solver.z3_solver, not_c.z3_ast);
                    }
                }
                let before = test_query_count();
                let res = solver
                    .check_assumptions_with_witness_locks(
                        solver.z3_solver,
                        &[c_ast.z3_ast],
                        &[c_ast.z3_ast],
                        info,
                        false,
                    )
                    .unwrap();
                assert_eq!(res, expected);
                assert_eq!(test_query_count() - before, expected_checks);
                if expected == Z3_L_TRUE {
                    let model = unsafe { query_model(&ctx, solver.z3_solver) };
                    for term in [&a_ast, &b_ast, &c_ast] {
                        assert_eq!(unsafe { evaluate_bool(&ctx, model.model, term.z3_ast, false) }, Some(true));
                    }
                }
            }
        },
    );
}

#[test]
fn warm_solver_witness_locks_respect_program_stop() {
    in_default_tactic_process(
        "smt::witness_shadow::lock_core::tests::warm_solver_witness_locks_respect_program_stop",
        || {
            let ctx = Context::new(Config::new());
            let info = SourceLoc::unknown();
            let mut solver = Solver::<B64>::new(&ctx);
            let a = solver.declare_const(Ty::Bool, info);
            let b = solver.declare_const(Ty::Bool, info);
            solver.remember_witness_inputs(&[(a, ConstantValue::Bool(false))]);
            let b_ast = solver.translate_exp(&Exp::Var(b));
            let before = test_query_count();
            let res = program_control::stop_after_checks(0, || {
                solver.check_assumptions_with_witness_locks(
                    solver.z3_solver,
                    &[b_ast.z3_ast],
                    &[b_ast.z3_ast],
                    info,
                    false,
                )
            });
            assert_eq!(res, Err(Z3TimeoutError::ProgramStopped));
            assert_eq!(test_query_count() - before, 0);
        },
    );
}

#[test]
fn warm_solver_witness_locks_return_undef_when_soft_deadline_expires_before_assumption_core() {
    in_default_tactic_process(
        "smt::witness_shadow::lock_core::tests::warm_solver_witness_locks_return_undef_when_soft_deadline_expires_before_assumption_core",
        || {
            let ctx = Context::new(Config::new());
            let info = SourceLoc::unknown();
            let mut solver = Solver::<B64>::new(&ctx);
            let a = solver.declare_const(Ty::Bool, info);
            let b = solver.declare_const(Ty::Bool, info);
            let c = solver.declare_const(Ty::Bool, info);
            solver.remember_witness_inputs(&[
                (a, ConstantValue::Bool(false)),
                (b, ConstantValue::Bool(true)),
                (c, ConstantValue::Bool(false)),
            ]);
            let a_ast = solver.translate_exp(&Exp::Var(a));
            let b_ast = solver.translate_exp(&Exp::Var(b));
            let c_ast = solver.translate_exp(&Exp::Var(c));
            unsafe {
                Z3_solver_assert(ctx.z3_ctx, solver.z3_solver, a_ast.z3_ast);
                Z3_solver_assert(ctx.z3_ctx, solver.z3_solver, b_ast.z3_ast);
            }
            let scopes_before = unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };

            let interrupted = z3_timeout::with_interruptible_timeout(Duration::from_secs(60), || {
                z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|_, _| {
                    z3_timeout::expire_soft_deadline_for_test();
                })));
                test_queries::with_results([Some(Z3_L_FALSE)], || {
                    solver.check_assumptions_with_witness_locks(
                        solver.z3_solver,
                        &[c_ast.z3_ast],
                        &[c_ast.z3_ast],
                        info,
                        false,
                    )
                })
            });
            assert_eq!(interrupted, Ok(Z3_L_UNDEF));
            assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.take().is_none());
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, scopes_before);

            let recovered = solver
                .check_assumptions_with_witness_locks(
                    solver.z3_solver,
                    &[c_ast.z3_ast],
                    &[c_ast.z3_ast],
                    info,
                    false,
                )
                .unwrap();
            assert_eq!(recovered, Z3_L_TRUE);
            let model = unsafe { query_model(&ctx, solver.z3_solver) };
            for term in [&a_ast, &b_ast, &c_ast] {
                assert_eq!(unsafe { evaluate_bool(&ctx, model.model, term.z3_ast, false) }, Some(true));
            }
        },
    );
}

#[test]
fn warm_solver_check_sat_with_handles_soft_deadline_at_assumption_core() {
    in_default_tactic_process(
        "smt::witness_shadow::lock_core::tests::warm_solver_check_sat_with_handles_soft_deadline_at_assumption_core",
        || {
            let ctx = Context::new(Config::new());
            let info = SourceLoc::unknown();
            let mut solver = Solver::<B64>::new(&ctx);
            let k = solver.declare_const(Ty::BitVec(8), info);
            let a = solver.declare_const(Ty::BitVec(8), info);
            let c = solver.declare_const(Ty::BitVec(8), info);
            solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(k)), Box::new(bits64(0x11, 8)))));
            solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(a)), Box::new(Exp::Var(k)))));
            solver.remember_witness_inputs(&[(k, ConstantValue::Bv64(8, 0x00))]);
            let goal =
                Exp::Eq(Box::new(Exp::Bvmul(Box::new(Exp::Var(a)), Box::new(Exp::Var(c)))), Box::new(bits64(0x33, 8)));
            let scopes_before = unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };

            let interrupted = z3_timeout::with_interruptible_query(Duration::from_secs(60), || {
                z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|_, _| {
                    z3_timeout::expire_soft_deadline_for_test();
                })));
                test_queries::with_results([Some(Z3_L_FALSE)], || match solver.check_sat_with(&goal, info) {
                    Sat => Ok(Some(true)),
                    Unsat => Ok(Some(false)),
                    Unproven(err) => Err(crate::error::ExecError::Unproven(err)),
                    Error(err) => Err(crate::error::ExecError::Smt(err)),
                })
            });
            assert!(matches!(interrupted, Ok(None)), "软时限在取核前到期应收敛为 Ok(None)，实际为 {interrupted:?}");
            assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.take().is_none());
            assert_eq!(unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) }, scopes_before);

            assert_eq!(solver.check_sat_with(&goal, info), Sat);
        },
    );
}
