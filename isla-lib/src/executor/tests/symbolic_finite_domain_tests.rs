use super::region_merge_tests::run_in_diagnostics_process;
use super::*;
use smtlib::Exp as Formula;

fn equal(symbol: Sym, value: u64) -> Formula<Sym> {
    Formula::Eq(Box::new(Formula::Var(symbol)), Box::new(smtlib::bits64(value, 64)))
}

fn lengths(
    no_smt: bool,
    assertions: impl FnOnce(&mut Solver<B64>, Sym),
) -> (Vec<Result<(u32, Vec<u64>), ExecError>>, usize) {
    run_length_consumer(no_smt, B64::zeros, |solver, symbol, variable| {
        assertions(solver, symbol);
        (symbol, Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["zeros"], Exp::Id(variable), info()))
    })
}

pub(super) fn run_length_consumer(
    no_smt: bool,
    expected_bits: impl Fn(u32) -> B64,
    consumer: impl FnOnce(&mut Solver<B64>, Sym, Name) -> (Sym, Instr<Name, B64>),
) -> (Vec<Result<(u32, Vec<u64>), ExecError>>, usize) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = no_smt;
    let context = Context::new(cfg);
    let verification = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let symbol = solver.declare_bitvector(64, info());
    let variable = test_name(745);
    let (operand, instruction) = consumer(&mut solver, symbol, variable);
    let mut frame = make_frame(vec![instruction, Instr::End]);
    frame.vars_mut().insert(variable, UVal::Init(Val::Symbolic(operand)));
    let state = TaskState::new();
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    queue.push(frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)));
    let mut results = Vec::new();
    let mut queries = 0;
    while let Some(task) = queue.pop() {
        let mut solver = Solver::from_checkpoint(&context, task.checkpoint);
        if let Some((def, event)) = task.fork_cond {
            solver.add_event(event);
            solver.add(def);
        }
        let start = crate::smt::test_query_count();
        let result = run_loop(
            0,
            task.id,
            &mut task.fraction.clone(),
            PathTimeout::unlimited(),
            task.stop_conditions,
            &SingleForkSink { queue: &queue },
            &mut unfreeze_frame(&task.frame),
            &state,
            &shared,
            &mut solver,
        );
        queries += crate::smt::test_query_count() - start;
        match result {
            Ok(Run::Finished(value)) => {
                let mut solver = Solver::from_checkpoint(&verification, checkpoint(&mut solver));
                let width = match value {
                    Val::Bits(bits) => {
                        assert_eq!(bits, expected_bits(bits.len()));
                        bits.len()
                    }
                    Val::Vector(elements) => {
                        assert!(elements.iter().all(|value| *value == Val::I128(37)));
                        u32::try_from(elements.len()).unwrap()
                    }
                    Val::Symbolic(data) => {
                        let width = solver.length(data).expect("路径出口须有定长位向量");
                        let different =
                            Formula::Neq(Box::new(Formula::Var(data)), Box::new(Formula::Bits64(expected_bits(width))));
                        assert!(solver.check_sat_with(&different, info()).is_unsat().unwrap());
                        width
                    }
                    _ => panic!("路径出口须有定长位向量，实际 {value:?}"),
                };
                let values = (0..=9)
                    .filter(|value| solver.check_sat_with(&equal(symbol, *value), info()).is_sat().unwrap())
                    .collect();
                results.push(Ok((width, values)));
            }
            Ok(Run::Dead) => (),
            Ok(Run::Exit) => panic!("长度消费者意外退出"),
            Ok(Run::Suspended) => panic!("长度消费者意外挂起"),
            Err(error) => results.push(Err(error)),
        }
    }
    (results, queries)
}

fn four_lengths(solver: &mut Solver<B64>, symbol: Sym) {
    let domain = [1, 2, 4, 8]
        .into_iter()
        .map(|value| equal(symbol, value))
        .reduce(|a, b| Formula::Or(Box::new(a), Box::new(b)))
        .unwrap();
    let guard = solver.define_const(domain, info());
    solver.assert(Formula::Var(guard));
}

#[test]
fn symbolic_finite_domain_enumerates_length_without_smt() {
    let (results, queries) = lengths(true, four_lengths);
    let mut concrete: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
    concrete.sort();
    assert_eq!(concrete, [(1, vec![1]), (2, vec![2]), (4, vec![4]), (8, vec![8])]);
    assert_eq!(queries, 0);
}

#[test]
fn symbolic_finite_domain_keeps_every_explicit_candidate_above_the_old_limit() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = true;
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let symbol = solver.declare_bitvector(64, info());
    let start = crate::smt::test_query_count();
    assert!(matches!(solver.finite_domain(symbol), crate::smt::FiniteDomain::Unknown));
    let domain =
        (0..65).map(|value| equal(symbol, value)).reduce(|lhs, rhs| Formula::Or(Box::new(lhs), Box::new(rhs))).unwrap();
    solver.assert(domain);
    let crate::smt::FiniteDomain::Known(values) = solver.finite_domain(symbol) else {
        panic!("结构上已知的 65 个具体值必须全部保留");
    };
    assert_eq!(values, (0..65).map(|value| smtlib::bits64(value, 64)).collect::<Vec<_>>());
    assert_eq!(crate::smt::test_query_count() - start, 0);
}

#[test]
fn symbolic_finite_domain_returns_exact_lengths() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::symbolic_finite_domain_returns_exact_lengths")) {
        return;
    }
    let expected = vec![(1, vec![1]), (2, vec![2]), (4, vec![4]), (8, vec![8])];
    let (results, queries) = lengths(true, four_lengths);
    let mut concrete: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
    concrete.sort();
    assert_eq!(concrete, expected);
    assert_eq!(queries, 0);
}

#[test]
fn symbolic_finite_domain_handles_ite_intersection_and_exclusions() {
    let (results, queries) = lengths(true, |solver, symbol| {
        four_lengths(solver, symbol);
        let selector = solver.declare_const(smtlib::Ty::Bool, info());
        let ite = Formula::Ite(
            Box::new(Formula::Var(selector)),
            Box::new(Formula::Or(Box::new(equal(symbol, 1)), Box::new(equal(symbol, 2)))),
            Box::new(Formula::Or(Box::new(equal(symbol, 2)), Box::new(equal(symbol, 4)))),
        );
        solver.assert(Formula::And(Box::new(ite), Box::new(Formula::Not(Box::new(equal(symbol, 2))))));
    });
    let mut concrete: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
    concrete.sort();
    assert_eq!(concrete, [(1, vec![1]), (4, vec![4])]);
    assert_eq!(queries, 0);
}

#[test]
fn pow_int_with_empty_exponent_domain_is_dead_without_smt() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.no_smt = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let exponent = solver.declare_bitvector(64, info());
    solver.assert(equal(exponent, 3));
    solver.assert(Formula::Not(Box::new(equal(exponent, 3))));

    let variable = test_name(745);
    let mut frame = make_frame(vec![
        Instr::PrimopBinary(
            Loc::Id(RETURN),
            primop::binary_primops()["pow_int"],
            Exp::I128(2),
            Exp::Id(variable),
            info(),
        ),
        Instr::End,
    ]);
    frame.vars_mut().insert(variable, UVal::Init(Val::Symbolic(exponent)));
    let state = TaskState::new();
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    let start = crate::smt::test_query_count();
    let result = run_loop(
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &shared,
        &mut solver,
    );
    assert!(matches!(result.unwrap(), Run::Dead));
    assert_eq!(crate::smt::test_query_count() - start, 0);
    assert_eq!(queue.len(), 0);
}

#[test]
fn symbolic_finite_domain_unknown_reports_error_and_does_not_certify() {
    let (results, queries) = lengths(true, |_, _| ());
    assert!(matches!(results.as_slice(), [Err(ExecError::Smt(cause))]
        if cause.reject_reason() == SpeculativeRejectReason::UnknownFiniteDomain));
    assert_eq!(queries, 0);
    let (results, queries) = lengths(true, |solver, symbol| {
        four_lengths(solver, symbol);
        let dependent = solver.declare_bitvector(64, info());
        let expr = Formula::Bvadd(Box::new(Formula::Var(symbol)), Box::new(Formula::Var(dependent)));
        solver.assert_eq(expr, smtlib::bits64(9, 64));
    });
    assert!(matches!(results.as_slice(), [Err(ExecError::Smt(crate::error::SmtError::FiniteDomain { .. }))]));
    assert_eq!(queries, 0);
}

#[test]
fn local_scalar_retry_keeps_the_remaining_candidates_when_merging_is_off() {
    use crate::config::MergeMode;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let symbol = solver.declare_bitvector(64, info());
    four_lengths(&mut solver, symbol);
    let shared = empty_shared_state();
    let state = TaskState::new();
    let frame = make_frame(vec![
        Instr::Jump(super::region_merge_tests::input(0), 2, info()),
        Instr::Goto(3),
        Instr::Goto(3),
        Instr::End,
    ]);
    let region = region_merge::region(&frame, &shared, shared.effect_summaries(), false).unwrap();
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, info());
    let root = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let mut arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
    assert_eq!(region_merge::policy(&arm, &state, info()), MergeMode::Off);
    let queue = Worker::new_lifo();
    solver.with_logical_arm(owner, |solver| {
        solver.with_deferred_region_queries(|solver| {
            let result = symbolic_length::fork_symbolic_value(
                RetryOperandKind::Scalar,
                symbol,
                Some(crate::smt::OperandBounds::Established(0..=8)),
                Some((0, PathTimeout::unlimited())),
                &[Val::Symbolic(symbol)],
                info(),
                TaskId::fresh(),
                &mut Fraction::one(),
                None,
                &SingleForkSink { queue: &queue },
                &mut arm,
                &state,
                solver,
                &shared,
            );
            assert!(matches!(result, Ok(symbolic_length::ValueRetry::Forked)));
        });
    });
    let [selected, other] = arm.region_arrivals.as_slice() else { panic!("局部拆分必须产生两个片段") };
    assert_eq!(selected.retry_remainder, None);
    assert_eq!(
        other.retry_remainder.as_deref(),
        Some(&(symbol, info(), vec![smtlib::bits64(2, 64), smtlib::bits64(4, 64), smtlib::bits64(8, 64),]))
    );
    solver.rollback_transaction(root);
}

#[test]
fn symbolic_finite_domain_region_preserves_retry_and_rollback() {
    if run_in_diagnostics_process(concat!(
        module_path!(),
        "::symbolic_finite_domain_region_preserves_retry_and_rollback"
    )) {
        check_region_retry_and_rollback();
    }
}

fn check_region_retry_and_rollback() {
    use crate::config::MergeMode;
    use crate::smt::FiniteDomain;
    use symbolic_length::ValueRetry;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = true;
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let symbol = solver.declare_bitvector(64, info());
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let guard = Formula::Var(condition);

    let shared = empty_shared_state();
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let frame = make_frame(vec![
        Instr::Jump(super::region_merge_tests::input(0), 2, info()),
        Instr::Goto(3),
        Instr::Goto(3),
        Instr::End,
    ]);
    let summaries = shared.effect_summaries();
    let region = region_merge::region(&frame, &shared, summaries, false).unwrap();
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, info());
    let queue = Worker::new_lifo();
    let mut fraction = Fraction::one();
    let mut retry = |solver: &mut Solver<B64>, arm: &mut LocalFrame<'static, B64>| {
        symbolic_length::fork_symbolic_value(
            RetryOperandKind::Scalar,
            symbol,
            Some(crate::smt::OperandBounds::Established(0..=i128::from(u32::MAX))),
            None,
            &[Val::Symbolic(symbol)],
            info(),
            TaskId::fresh(),
            &mut fraction,
            None,
            &SingleForkSink { queue: &queue },
            arm,
            &state,
            solver,
            &shared,
        )
    };

    // 与实际区域一致，各求解器在根事务内分配逻辑臂，并在带守卫的臂保存点内运行。
    let config = Config::new();
    let query_context = Context::new(config);
    let mut query_solver = Solver::<B64>::new(&query_context);
    assert_eq!(query_solver.declare_bitvector(64, info()), symbol);
    assert_eq!(query_solver.declare_const(smtlib::Ty::Bool, info()), condition);
    let root = query_solver.start_transaction();
    let owner = query_solver.new_logical_arm(query_solver.current_logical_arm());
    let mut arm = region_engine::branch_arm(&base, 2, guard.clone(), owner);
    let tx = query_solver.start_transaction_with_guard(Some(guard.clone()));
    let before = crate::smt::test_query_count();
    query_solver.with_logical_arm(owner, |solver| {
        // 同一个消费者在有 Z3 的延后区域内区分推导不足与普通必需查询。
        solver.with_deferred_region_queries(|solver| {
            let Err(missing) = retry(solver, &mut arm) else { panic!("无有限域的延后枚举必须拒绝") };
            assert_eq!(missing.rejection_reason(), Some(SpeculativeRejectReason::UnknownFiniteDomain));
            assert_eq!(missing.query_failure().unwrap().diagnostic()["symbol"], symbol.as_u32());
            let mandatory = solver.check_sat(info()).is_sat().unwrap_err();
            assert_eq!(mandatory.rejection_reason(), Some(SpeculativeRejectReason::UnknownDeferredMode));
        });
        solver.rollback_transaction(tx);
    });
    query_solver.rollback_transaction(root);
    assert_eq!(crate::smt::test_query_count(), before);

    let root = solver.start_transaction();
    let owner = solver.new_logical_arm(solver.current_logical_arm());
    let mut arm = region_engine::branch_arm(&base, 2, guard.clone(), owner);
    let arm_tx = solver.start_transaction_with_guard(Some(guard.clone()));
    let start = crate::smt::test_query_count();
    solver.with_logical_arm(owner, |solver| {
        let tx = solver.start_transaction();
        four_lengths(solver, symbol);
        let result = retry(solver, &mut arm);
        assert!(matches!(result, Ok(ValueRetry::Forked)));
        let arrivals = std::mem::take(&mut arm.region_arrivals);
        let [selected, remaining] = arrivals.as_slice() else { panic!("重试必须保存两个互补片段") };
        let selected_guard = equal(symbol, 1);
        let remaining_guard = Formula::Neq(Box::new(Formula::Var(symbol)), Box::new(smtlib::bits64(1, 64)));
        assert_ne!(selected.region_arm.unwrap(), remaining.region_arm.unwrap());
        for (part, branch_guard) in [(selected, selected_guard), (remaining, remaining_guard)] {
            assert_ne!(part.region_arm.unwrap(), owner);
            assert_eq!(part.pc, arm.pc);
            let access = part.local_state.speculative_access.as_ref().unwrap();
            assert_eq!(access.guard, Some(Formula::And(Box::new(guard.clone()), Box::new(branch_guard))));
        }
        let inner = solver.start_transaction_with_guard(Some(equal(symbol, 4)));
        assert!(matches!(retry(solver, &mut arm), Ok(ValueRetry::Unique)));
        let zeros = primop::unary_primops::<B64>()["zeros"];
        assert_eq!(zeros(Val::Symbolic(symbol), solver, info()).unwrap(), Val::Bits(B64::zeros(4)));
        solver.rollback_transaction(inner);
        assert!(matches!(solver.finite_domain(symbol), FiniteDomain::Known(values) if values.len() == 4));
        solver.rollback_transaction(tx);
        assert!(matches!(solver.finite_domain(symbol), FiniteDomain::Unknown));
        let after = solver.start_transaction_with_guard(Some(equal(symbol, 9)));
        assert_eq!(zeros(Val::Symbolic(symbol), solver, info()).unwrap(), Val::Bits(B64::zeros(9)));
        solver.rollback_transaction(after);
        solver.rollback_transaction(arm_tx);
    });
    solver.rollback_transaction(root);
    assert!(queue.is_empty());
    assert!(fraction.is_one());
    assert_eq!(crate::smt::test_query_count() - start, 0);
}

#[test]
fn symbolic_finite_domain_does_not_reinterpret_published_assertions_after_rebinding() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let symbol = solver.declare_bitvector(64, info());
    solver.assert(equal(symbol, 1));
    let tx = solver.start_transaction();
    // 已发布等式仍使用旧声明，重新绑定只影响当前符号和新断言。
    solver.add(Def::DefineConst(symbol, smtlib::bits64(2, 64)));
    assert!(solver.check_sat(info()).is_sat().unwrap());
    assert!(matches!(solver.finite_domain(symbol), crate::smt::FiniteDomain::Unknown));
    solver.rollback_transaction(tx);
    assert!(matches!(
        solver.finite_domain(symbol),
        crate::smt::FiniteDomain::Known(values) if values == vec![smtlib::bits64(1, 64)]
    ));
}

#[test]
fn symbolic_finite_domain_prunes_exhaustive_match_default_with_active_guards() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = true;
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let state = solver.declare_bitvector(64, info());
    let field = Formula::Extract(12, 11, Box::new(Formula::Var(state)));
    let alias = solver.define_bitvector(field.clone(), info());
    let equal = |exp, value| Formula::Eq(Box::new(exp), Box::new(smtlib::bits64(value, 2)));
    solver.assert(
        [0, 1, 3]
            .into_iter()
            .map(|value| equal(field.clone(), value))
            .reduce(|lhs, rhs| Formula::Or(Box::new(lhs), Box::new(rhs)))
            .unwrap(),
    );
    let start = crate::smt::test_query_count();
    let invalid = solver.define_const(equal(Formula::Var(alias), 2), info());
    assert!(matches!(
        solver.check_sat_with_for_branch(&Formula::Var(invalid), info(), true),
        Some(crate::smt::SmtResult::Unsat)
    ));
    assert!(solver.check_sat_with_for_branch(&Formula::Not(Box::new(Formula::Var(invalid))), info(), true).is_none());
    let mut txs = Vec::new();
    for value in [0, 1] {
        let cond = Formula::Not(Box::new(equal(Formula::Var(alias), value)));
        txs.push(solver.start_transaction_with_guard(Some(cond)));
    }
    let default = Formula::Not(Box::new(equal(Formula::Var(alias), 3)));
    assert!(matches!(solver.check_sat_with_for_branch(&default, info(), true), Some(crate::smt::SmtResult::Unsat)));
    for tx in txs.into_iter().rev() {
        solver.rollback_transaction(tx);
    }
    assert!(solver.check_sat_with_for_branch(&default, info(), true).is_none());
    assert_eq!(crate::smt::test_query_count() - start, 0);
}

#[test]
fn symbolic_finite_domain_concretizes_scaled_length_and_range() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = true;
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let width = solver.declare_bitvector(64, info());
    four_lengths(&mut solver, width);
    let mut txs = Vec::new();
    for value in [1, 2, 4] {
        txs.push(solver.start_transaction_with_guard(Some(Formula::Not(Box::new(equal(width, value))))));
    }
    // 另一条约束不影响宽度蕴含；结构层无需先认证完整路径。
    let unrelated = solver.declare_bitvector(64, info());
    solver.assert(Formula::Bvule(Box::new(Formula::Var(unrelated)), Box::new(smtlib::bits64(100, 64))));
    let length = solver.define_const(
        Formula::Bvmul(
            Box::new(Formula::SignExtend(64, Box::new(Formula::Var(width)))),
            Box::new(smtlib::bits64(8, 128)),
        ),
        info(),
    );
    let high =
        solver.define_const(Formula::Bvsub(Box::new(Formula::Var(length)), Box::new(smtlib::bits64(1, 128))), info());
    let start = crate::smt::test_query_count();
    let zeros = primop::unary_primops::<B64>()["zeros"];
    let zero_value = zeros(Val::Symbolic(length), &mut solver, info()).unwrap();
    let slice =
        primop::subrange_internal(Val::Bits(B64::ones(64)), Val::Symbolic(high), Val::I128(0), &mut solver, info())
            .unwrap();
    assert_eq!(crate::smt::test_query_count() - start, 0);
    solver.assert_test_bitvector(&zero_value, B64::zeros(64));
    solver.assert_test_bitvector(&slice, B64::ones(64));
    for tx in txs.into_iter().rev() {
        solver.rollback_transaction(tx);
    }
}

#[test]
fn symbolic_finite_domain_vector_allocation_keeps_residual_constraints() {
    for operation in ["vector_init", "undefined_vector"] {
        for (no_smt, constrained, expected) in [
            (true, false, vec![(2, vec![2]), (5, vec![5])]),
            (false, false, vec![(2, vec![2]), (5, vec![5])]),
            (true, true, vec![(2, vec![2]), (5, vec![])]),
            (false, true, vec![(2, vec![2])]),
        ] {
            let (results, queries) = run_length_consumer(no_smt, B64::zeros, |solver, input, variable| {
                solver.assert(Formula::Or(Box::new(equal(input, 2)), Box::new(equal(input, 5))));
                let other = solver.declare_bitvector(64, info());
                solver.assert_eq(
                    Formula::Bvadd(Box::new(Formula::Var(input)), Box::new(Formula::Var(other))),
                    smtlib::bits64(9, 64),
                );
                if constrained {
                    solver.assert(equal(other, 7));
                }
                let size = solver.define_const(Formula::SignExtend(64, Box::new(Formula::Var(input))), info());
                assert!(
                    matches!(solver.finite_domain(size), crate::smt::FiniteDomain::Bounded(values) if values.len() == 2)
                );
                (
                    size,
                    Instr::PrimopBinary(
                        Loc::Id(RETURN),
                        primop::binary_primops()[operation],
                        Exp::Id(variable),
                        Exp::I128(37),
                        info(),
                    ),
                )
            });
            let mut paths: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
            paths.sort();
            assert_eq!(paths, expected);
            if no_smt {
                assert_eq!(queries, 0);
            }
        }
    }
}

#[test]
fn symbolic_finite_domain_vector_allocation_rejects_invalid_bounds() {
    for invalid in [u64::MAX, 0x7fff_ffff_ffff_ffff] {
        let (results, queries) = run_length_consumer(true, B64::zeros, |solver, input, variable| {
            solver.assert(Formula::Or(Box::new(equal(input, 2)), Box::new(equal(input, invalid))));
            let other = solver.declare_bitvector(64, info());
            solver.assert_eq(
                Formula::Bvadd(Box::new(Formula::Var(input)), Box::new(Formula::Var(other))),
                smtlib::bits64(9, 64),
            );
            let size = solver.define_const(Formula::SignExtend(64, Box::new(Formula::Var(input))), info());
            (
                size,
                Instr::PrimopBinary(
                    Loc::Id(RETURN),
                    primop::binary_primops()["vector_init"],
                    Exp::Id(variable),
                    Exp::I128(37),
                    info(),
                ),
            )
        });
        let [Err(ExecError::Smt(crate::error::SmtError::FiniteDomain { width: 128, candidates: Some(values), .. }))] =
            results.as_slice()
        else {
            panic!("不得丢弃不可分配的候选，实际 {results:?}")
        };
        assert_eq!(values.len(), 2);
        assert_eq!(queries, 0);
    }
}

#[test]
fn symbolic_finite_domain_zero_extend_with_bounded_width() {
    let one = |width| B64::new(1, width);
    for (no_smt, constrain_other, input_width, expected) in [
        (true, false, 1, Some(vec![(32, vec![4]), (64, vec![8])])),
        (false, false, 1, Some(vec![(32, vec![4]), (64, vec![8])])),
        (true, true, 1, Some(vec![(32, vec![4]), (64, vec![])])),
        (false, true, 1, Some(vec![(32, vec![4])])),
        (true, true, 40, None),
    ] {
        let (results, queries) = run_length_consumer(no_smt, one, |solver, bytes, variable| {
            let address = solver.declare_bitvector(64, info());
            let is_device = equal(address, 4096);
            // 设备臂的短路条件确保访问宽度是 4 或 8 字节。
            solver.assert(Formula::Ite(
                Box::new(is_device),
                Box::new(Formula::Ite(
                    Box::new(equal(bytes, 8)),
                    Box::new(Formula::Bool(true)),
                    Box::new(equal(bytes, 4)),
                )),
                Box::new(Formula::Bool(false)),
            ));
            let other = solver.declare_bitvector(64, info());
            solver.assert_eq(
                Formula::Bvadd(Box::new(Formula::Var(bytes)), Box::new(Formula::Var(other))),
                smtlib::bits64(8192, 64),
            );
            if constrain_other {
                solver.assert(equal(other, 8188));
            }
            let width = solver.define_const(
                Formula::Bvmul(
                    Box::new(Formula::SignExtend(64, Box::new(Formula::Var(bytes)))),
                    Box::new(smtlib::bits64(8, 128)),
                ),
                info(),
            );
            assert!(matches!(solver.finite_domain(width), crate::smt::FiniteDomain::Bounded(v) if v.len() == 2));
            (
                width,
                Instr::PrimopBinary(
                    Loc::Id(RETURN),
                    primop::binary_primops()["zero_extend"],
                    Exp::Bits(B64::new(1, input_width)),
                    Exp::Id(variable),
                    info(),
                ),
            )
        });
        if let Some(expected) = expected {
            let mut concrete: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
            concrete.sort();
            assert_eq!(concrete, expected);
        } else {
            let [Err(ExecError::Smt(crate::error::SmtError::FiniteDomain { width, candidates: Some(values), .. }))] =
                results.as_slice()
            else {
                panic!("位宽上界不足时必须报告原候选，实际 {results:?}")
            };
            assert_eq!(*width, 128);
            assert_eq!(values.len(), 2);
        }
        if no_smt {
            assert_eq!(queries, 0);
        }
    }
}

#[test]
fn symbolic_finite_domain_subrange_with_guarded_high_bound() {
    for (no_smt, source_width) in [(true, 64), (false, 64), (true, 48), (false, 48)] {
        let (results, queries) = run_length_consumer(no_smt, B64::ones, |solver, mode, high| {
            let is_short = equal(mode, 1);
            solver.assert(Formula::Or(Box::new(is_short.clone()), Box::new(equal(mode, 2))));
            let other = solver.declare_bitvector(64, info());
            solver.assert(Formula::Bvule(Box::new(Formula::Var(other)), Box::new(smtlib::bits64(100, 64))));
            let width = solver.define_const(
                Formula::Ite(Box::new(is_short), Box::new(smtlib::bits64(39, 64)), Box::new(smtlib::bits64(57, 64))),
                info(),
            );
            let upper = solver.define_const(
                Formula::Bvsub(
                    Box::new(Formula::SignExtend(64, Box::new(Formula::Var(width)))),
                    Box::new(smtlib::bits64(1, 128)),
                ),
                info(),
            );
            assert!(matches!(solver.finite_domain(upper), crate::smt::FiniteDomain::Bounded(v) if v.len() == 2));
            (
                upper,
                Instr::PrimopVariadic(
                    Loc::Id(RETURN),
                    primop::variadic_primops()["vector_subrange"],
                    vec![Exp::Bits(B64::ones(source_width)), Exp::Id(high), Exp::I128(0)],
                    info(),
                ),
            )
        });
        if source_width == 64 {
            let mut actual = results.into_iter().collect::<Result<Vec<_>, _>>().unwrap();
            actual.sort();
            assert_eq!(actual, [(39, vec![1]), (57, vec![2])]);
        } else {
            let mut successful = Vec::new();
            let mut errors = Vec::new();
            for result in results {
                match result {
                    Ok(path) => successful.push(path),
                    Err(error) => errors.push(error),
                }
            }
            assert_eq!(successful, [(39, vec![1])]);
            if no_smt {
                assert!(errors.is_empty(), "无 SMT 只发布满足安全约束的候选，实际 {errors:?}");
            } else {
                assert!(
                    matches!(errors.as_slice(), [ExecError::Type(message, _)]
                    if message == "subrange 的长度或范围无效"),
                    "{errors:?}"
                );
            }
        }
        if no_smt {
            assert_eq!(queries, 0);
        }
    }
}

#[test]
fn symbolic_finite_domain_projects_through_integer_conversions() {
    let one = |width| B64::new(1, width);
    let (results, queries) = run_length_consumer(true, one, |solver, bytes, variable| {
        let wide = solver.define_const(Formula::SignExtend(64, Box::new(Formula::Var(bytes))), info());
        let four_or_eight = [4, 8]
            .into_iter()
            .map(|x| Formula::Eq(Box::new(Formula::Var(wide)), Box::new(smtlib::bits64(x, 128))))
            .reduce(|a, b| Formula::Or(Box::new(a), Box::new(b)))
            .unwrap();
        solver.assert(four_or_eight);
        let low = solver.define_const(Formula::Extract(63, 0, Box::new(Formula::Var(wide))), info());
        let width = solver.define_const(
            Formula::Bvmul(
                Box::new(smtlib::bits64(8, 128)),
                Box::new(Formula::SignExtend(64, Box::new(Formula::Var(low)))),
            ),
            info(),
        );
        let low = solver.define_const(Formula::Extract(63, 0, Box::new(Formula::Var(width))), info());
        let width = solver.define_const(Formula::SignExtend(64, Box::new(Formula::Var(low))), info());
        (
            width,
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::binary_primops()["zero_extend"],
                Exp::Bits(B64::new(1, 1)),
                Exp::Id(variable),
                info(),
            ),
        )
    });
    let mut concrete: Vec<_> = results.into_iter().collect::<Result<_, _>>().unwrap();
    concrete.sort();
    assert_eq!(concrete, [(32, vec![4]), (64, vec![8])]);
    assert_eq!(queries, 0);
}
#[test]
fn symbolic_finite_domain_projects_masked_slices_through_ite() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    use Formula::*;
    let bits = smtlib::bits64;
    let equal = |lhs, rhs| Eq(Box::new(lhs), Box::new(rhs));
    let slice = |sym, high, low| Extract(high, low, Box::new(Var(sym)));

    for no_smt in [false, true] {
        let mut cfg = Config::new();
        cfg.solver_options.no_smt = no_smt;
        let context = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&context);
        let a = solver.declare_bitvector(64, info());
        let b = solver.declare_bitvector(64, info());
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let pin = |sym, mask, value| equal(Bvand(Box::new(bits(mask, 64)), Box::new(Var(sym))), bits(value, 64));
        solver.assert(pin(a, 0x0f00_0000_0000_0000, 0x0a00_0000_0000_0000));
        solver.assert(pin(b, 0x0000_000f_0000_0000, 0x0000_000a_0000_0000));
        let merged = solver.define_bitvector(
            Ite(Box::new(Var(condition)), Box::new(slice(a, 59, 58)), Box::new(slice(b, 33, 32))),
            info(),
        );
        let start = crate::smt::test_query_count();
        assert_eq!(solver.finite_domain_bool(&equal(Var(merged), bits(0, 2))), Some(false));
        assert_eq!(solver.finite_domain_bool(&equal(Var(merged), bits(2, 2))), Some(true));
        assert_eq!(solver.finite_domain_bool(&equal(slice(a, 56, 55), bits(0, 2))), None);

        let c = solver.declare_bitvector(64, info());
        let guard = solver.start_transaction_with_guard(Some(pin(c, 3, 2)));
        assert_eq!(solver.finite_domain_bool(&equal(slice(c, 1, 0), bits(2, 2))), Some(true));
        solver.rollback_transaction(guard);
        assert_eq!(solver.finite_domain_bool(&equal(slice(c, 1, 0), bits(2, 2))), None);
        assert_eq!(crate::smt::test_query_count() - start, 0);
    }
}
