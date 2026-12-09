use super::*;

#[test]
fn compound_comparison_guard_preserves_short_circuit_and_exception() {
    let (value, eq, ge, and, lt, guard) =
        (test_name(901), test_name(902), test_name(903), test_name(904), test_name(905), test_name(906));
    let b = |n| Exp::Bits(B64::new(n, 3));
    let decl = |slot| Instr::Decl(slot, Ty::Bool, info());
    let binary = |slot, op, lhs, rhs| Instr::PrimopBinary(Loc::Id(slot), op, lhs, rhs, info());
    let instructions = vec![
        decl(eq),
        binary(eq, primop::eq_bits, Exp::Id(value), b(3)),
        decl(ge),
        binary(ge, primop::gteq_bits_u, Exp::Id(value), b(3)),
        decl(and),
        binary(and, primop::and_bool, Exp::Id(eq), Exp::Id(ge)),
        decl(lt),
        binary(lt, primop::lt_bits_u, Exp::Id(value), b(2)),
        decl(guard),
        binary(guard, primop::or_bool, Exp::Id(and), Exp::Id(lt)),
        Instr::Jump(Exp::Id(guard), 13, info()),
        // 右项只有通过原短路条件才会求值，这里故意触发类型错误。
        binary(RETURN, primop::lt_bits_u, b(1), Exp::Bool(false)),
        Instr::Goto(14),
        Instr::Copy(Loc::Id(RETURN), Exp::I128(41), info()),
        Instr::End,
    ];
    for (concrete_bits, expected) in [(1, Some(41)), (2, None), (3, Some(41)), (4, None)] {
        let mut baseline_checks = None;
        for merge in [false, true] {
            let shared = empty_shared_state();
            let before = crate::smt::thread_smt_check_count();
            let (paths, errors, _) = paths_with_solver_state(
                instructions.clone(),
                &shared,
                0,
                ExecutionLimits::default().with_path_merging(merge),
                crate::memory::Memory::new(),
                |frame, solver| {
                    let symbol = solver.declare_bitvector(3, info());
                    solver.add(Def::Assert(smtlib::Exp::Eq(
                        Box::new(smtlib::Exp::Var(symbol)),
                        Box::new(smtlib::bits64(concrete_bits, 3)),
                    )));
                    frame.vars_mut().insert(value, UVal::Init(Val::Symbolic(symbol)));
                },
                true,
            );
            assert_eq!(errors, usize::from(expected.is_none()));
            assert_eq!(
                paths.into_iter().map(|path| path.value).collect::<Vec<_>>(),
                expected.into_iter().map(Val::I128).collect::<Vec<_>>()
            );
            let checks = crate::smt::thread_smt_check_count() - before;
            if let Some(baseline) = baseline_checks {
                assert!(checks <= baseline, "位向量值 {concrete_bits} 新增了原生查询");
            } else {
                baseline_checks = Some(checks);
            }
        }
    }
}
