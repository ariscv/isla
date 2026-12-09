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
                solver
                    .check_assumptions_with_witness_locks(
                        solver.z3_solver,
                        &[b_ast.z3_ast],
                        &[b_ast.z3_ast],
                        info,
                        false,
                    )
                    .unwrap()
            });
            assert_eq!(res, Z3_L_UNDEF);
            assert_eq!(test_query_count() - before, 0);
        },
    );
}
