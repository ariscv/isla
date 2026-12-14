use super::*;

fn deferred_guard_program(prefix: Vec<Instr<Name, B64>>, guard: Exp<Name>) -> Vec<Instr<Name, B64>> {
    let comparison = test_name(903);
    let mut instructions =
        vec![Instr::Decl(test_name(901), Ty::Bool, info()), Instr::Decl(test_name(902), Ty::Bool, info())];
    instructions.extend(prefix);
    let jump = instructions.len() + 2;
    instructions.extend([
        Instr::Decl(comparison, Ty::Bool, info()),
        Instr::PrimopBinary(Loc::Id(comparison), primop::eq_bool, Exp::Id(test_name(901)), Exp::Bool(true), info()),
        Instr::Jump(guard, jump + 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    instructions
}

fn run_guard(
    program: Vec<Instr<Name, B64>>,
    shared: &SharedState<B64>,
    merge: bool,
) -> Vec<Result<Run<B64>, ExecError>> {
    run_all_with_shared_bindings(
        program,
        ExecutionOptions::default().with_path_merging(merge),
        shared,
        RegisterBindings::new(),
        Bindings::default(),
    )
}

#[test]
fn deferred_guard_preserves_unreachable_prefix() {
    let program = deferred_guard_program(
        vec![Instr::PrimopUnary(Loc::Id(RETURN), primop::assume, Exp::Bool(false), info())],
        Exp::Call(Op::And, vec![Exp::Id(test_name(903)), Exp::Id(test_name(902))]),
    );
    for merge in [false, true] {
        let paths = run_guard(program.clone(), &empty_shared_state(), merge);
        assert!(matches!(paths.as_slice(), [Ok(Run::Dead)]));
    }
}

#[test]
fn deferred_guard_unknown_drops_only_the_indeterminate_side() {
    let mut program =
        deferred_guard_program(vec![], Exp::Call(Op::And, vec![Exp::Id(test_name(903)), Exp::Id(test_name(902))]));
    let source = SourceLoc::new(0, 1, 1, 1, 9);
    let Instr::Jump(_, _, location) = &mut program[4] else { panic!("夹具必须在此处消费守卫") };
    *location = source;
    for (query, expected) in [(0, false), (1, true)] {
        let mut shared = empty_shared_state();
        shared.symtab.set_files(vec!["guard.sail"]);
        let (paths, observed) = path_failure_policy_tests::with_solver_dead(|| {
            crate::smt::test_queries::with_observed_branches(Some(query), || run_guard(program.clone(), &shared, true))
        });
        assert!(matches!(paths.as_slice(), [Ok(Run::Finished(Val::Bool(value)))] if *value == expected));
        assert_eq!(observed.queried, [source; 2]);
        assert_eq!(observed.rejected, Some(source));
        assert_eq!(shared.execution_stats.solver_path_drop_count(), 1);
    }
}

#[test]
fn negated_deferred_guard_keeps_single_native_check_without_a_witness() {
    let (a, b, comparison) = (test_name(901), test_name(902), test_name(903));
    let assume =
        |rhs| Instr::PrimopUnary(Loc::Id(RETURN), primop::assume, Exp::Call(Op::Or, vec![Exp::Id(a), rhs]), info());
    let program = deferred_guard_program(
        vec![assume(Exp::Id(b)), assume(Exp::Call(Op::Not, vec![Exp::Id(b)]))],
        Exp::Call(Op::Not, vec![Exp::Id(comparison)]),
    );
    for merge in [false, true] {
        let before = crate::smt::thread_smt_check_count();
        let paths = run_guard(program.clone(), &empty_shared_state(), merge);
        assert!(matches!(paths.as_slice(), [Ok(Run::Finished(Val::Bool(false)))]));
        assert_eq!(crate::smt::thread_smt_check_count() - before, 1, "路径合并：{merge}");
    }
}

#[test]
fn deferred_boolean_result_cannot_feed_integer_equality() {
    let (a, c, d) = (test_name(901), test_name(903), test_name(904));
    let program = vec![
        Instr::Decl(a, Ty::Bool, info()),
        Instr::PrimopUnary(Loc::Id(RETURN), primop::assume, Exp::Id(a), info()),
        Instr::Decl(c, Ty::Bool, info()),
        Instr::PrimopBinary(Loc::Id(c), primop::eq_bool, Exp::Id(a), Exp::Bool(true), info()),
        Instr::Decl(d, Ty::Bool, info()),
        Instr::PrimopBinary(Loc::Id(d), primop::eq_int, Exp::Id(c), Exp::Id(c), info()),
        Instr::Jump(Exp::Id(d), 8, info()),
        Instr::End,
        Instr::End,
    ];
    for merge in [false, true] {
        let paths = run_guard(program.clone(), &empty_shared_state(), merge);
        assert!(matches!(paths.as_slice(), [Err(ExecError::Type(..))]));
    }
}

#[test]
fn deferred_guard_chain_rejects_external_predecessor_source_overwrite_and_back_edge() {
    use crate::ir::regions::FunctionRegions;

    let (a, c, d) = (test_name(901), test_name(903), test_name(904));
    let body: [Instr<Name, B64>; 6] = [
        Instr::PrimopBinary(Loc::Id(c), primop::eq_bool, Exp::Id(a), Exp::Bool(true), info()),
        Instr::Decl(d, Ty::Bool, info()),
        Instr::PrimopUnary(Loc::Id(d), primop::not_bool, Exp::Id(c), info()),
        Instr::Jump(Exp::Id(d), 5, info()),
        Instr::End,
        Instr::End,
    ];
    let consumer =
        |body: &[Instr<Name, B64>]| FunctionRegions::new(body, HAVE_EXCEPTION).comparison_consumer(0, |_| Some(true));
    assert_eq!(consumer(&body), Some(3));

    let mut external = body.clone();
    external[5] = Instr::Goto(2);
    assert_eq!(consumer(&external), None);

    let mut overwritten = body.clone();
    overwritten[1] = Instr::Copy(Loc::Id(a), Exp::Bool(false), info());
    assert_eq!(consumer(&overwritten), None);

    let mut back_edge = body;
    back_edge[3] = Instr::Jump(Exp::Id(d), 0, info());
    assert_eq!(consumer(&back_edge), None);
}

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
                ExecutionOptions::default().with_path_merging(merge),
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
