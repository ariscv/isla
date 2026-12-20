use super::*;
use crate::config::MergeStrategy;
use crate::smt::FiniteDomain;
use smtlib::Exp as Formula;

const ADDRESS: u64 = 0x1000;

fn equal(symbol: Sym, value: u64, width: u32) -> Formula<Sym> {
    Formula::Eq(Box::new(Formula::Var(symbol)), Box::new(smtlib::bits64(value, width)))
}

#[test]
fn derived_read_size_retries_discard_each_dead_head_once() {
    use Formula::{Bvule, Eq, Or, Var, ZeroExtend};
    if !crate::run_in_test_process(concat!(module_path!(), "::derived_read_size_retries_discard_each_dead_head_once")) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let input = solver.declare_bitvector(8, info());
    solver.assert(
        [4, 8, 2, 1].map(|n| equal(input, n, 8)).into_iter().reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap(),
    );
    // 独立输入的残余约束让前两项不可达，长度本身仍有四值上界。
    let other = solver.declare_bitvector(8, info());
    solver.assert(Eq(Box::new(Var(input)), Box::new(Var(other))));
    solver.assert(Bvule(Box::new(Var(other)), Box::new(smtlib::bits64(2, 8))));
    let bytes = solver.define_const(ZeroExtend(120, Box::new(Var(input))), info());
    let read = primop::variadic_primops()["read_mem"];
    let args = vec![Val::Unit, Val::I128(64), Val::Bits(B64::new(ADDRESS, 64)), Val::Symbolic(bytes)];
    let shared = empty_shared_state();
    let state = TaskState::new();
    let queue = Worker::new_lifo();
    let mut frame = make_frame(vec![Instr::PrimopVariadic(Loc::Id(RETURN), read, vec![], info()), Instr::End]);
    let mut fraction = Fraction::one();
    for expected in [&[4, 8, 2, 1][..], &[8, 2, 1], &[2, 1]] {
        let projections = Solver::<B64>::test_domain_projections();
        let error = read(args.clone(), &mut solver, &mut frame, info()).unwrap_err();
        assert_eq!(
            solver.resolve_scalar(bytes, info()),
            FiniteDomain::Bounded(expected.iter().map(|n| smtlib::bits64(*n, 128)).collect())
        );
        assert!(symbolic_length::retry_symbolic_length(
            error,
            &args,
            Some((0, PathTimeout::unlimited())),
            TaskId::fresh(),
            &mut fraction,
            None,
            &SingleForkSink { queue: &queue },
            &mut frame,
            &state,
            &mut solver,
            &shared,
        )
        .unwrap());
        assert_eq!(frame.pc, 0);
        if expected != [4, 8, 2, 1] {
            assert_eq!(Solver::<B64>::test_domain_projections() - projections, 0, "单侧重试应沿用余集");
        }
        assert_eq!(queue.len(), usize::from(expected == [2, 1]));
        assert!(!solver.trace().to_vec().iter().any(|event| event.is_memory_read_or_write()));
    }
    let child = queue.pop().unwrap();
    let mut remaining = Solver::from_checkpoint(&ctx, child.checkpoint);
    let (def, event) = child.fork_cond.unwrap();
    remaining.add_event(event);
    remaining.add(def);
    for (mut s, mut frame, expected) in [(solver, frame, 2), (remaining, unfreeze_frame(&child.frame), 1)] {
        let projections = Solver::<B64>::test_domain_projections();
        let cached = symbolic_length::eval_operands(&[], &mut frame, &shared, &mut s, info()).unwrap();
        assert_eq!(cached, args);
        read(cached, &mut s, &mut frame, info()).unwrap();
        assert_eq!(Solver::<B64>::test_domain_projections() - projections, 0);
        let reads: Vec<_> = s
            .trace()
            .events_with_guards_rev()
            .filter_map(|(event, _)| match event {
                Event::ReadMem { bytes, .. } => Some(*bytes),
                _ => None,
            })
            .collect();
        assert_eq!(reads, [expected]);
        assert!(s.check_sat(info()).is_sat().unwrap());
        assert!(s
            .check_sat_with(&Formula::Not(Box::new(equal(input, expected.into(), 8))), info())
            .is_unsat()
            .unwrap());
    }
}

#[test]
fn zero_byte_read_is_allowed_when_resolving_memory_width() {
    if !crate::run_in_test_process(concat!(module_path!(), "::zero_byte_read_is_allowed_when_resolving_memory_width")) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut frame = make_frame(vec![Instr::End]);
    let read = primop::variadic_primops()["read_mem"];
    let args = |bytes| vec![Val::Unit, Val::I128(64), Val::Bits(B64::new(ADDRESS, 64)), bytes];

    let unknown = solver.declare_bitvector(128, info());
    assert!(matches!(
        read(args(Val::Symbolic(unknown)), &mut solver, &mut frame, info()),
        Err(ExecError::SymbolicNatural { minimum: 0, .. })
    ));
    let zero = solver.define_const(smtlib::bits64(0, 128), info());
    for bytes in [Val::I128(0), Val::Symbolic(zero)] {
        assert_eq!(read(args(bytes), &mut solver, &mut frame, info()).unwrap(), Val::Bits(B64::zero_width()));
    }
}

fn read_with_finite_size(no_smt: bool, strategy: Option<MergeStrategy>, constrained: bool, excluded: bool) {
    use Formula::{Bvule, Extract, Not, Or, SignExtend, Var, ZeroExtend};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.no_smt = no_smt;
    let context = Context::new(config);
    let verification = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_bitvector(8, info());
    if constrained {
        solver.assert(
            [1, 2, 4, 8].into_iter().map(|n| equal(input, n, 8)).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap(),
        );
        solver.assert(Not(Box::new(equal(input, 2, 8))));
        let independent = solver.declare_bitvector(64, info());
        solver.assert(Bvule(Box::new(Var(independent)), Box::new(smtlib::bits64(100, 64))));
    }
    let wide = solver.define_const(ZeroExtend(120, Box::new(Var(input))), info());
    let machine_int = solver.define_const(Extract(63, 0, Box::new(Var(wide))), info());
    let bytes = solver.define_const(SignExtend(64, Box::new(Var(machine_int))), info());
    if constrained {
        assert!(matches!(solver.finite_domain(bytes), FiniteDomain::Bounded(values) if values.len() == 3));
    } else {
        assert!(matches!(solver.finite_domain(bytes), FiniteDomain::Unknown));
    }

    let length = test_name(1860);
    let data = test_name(1861);
    let mut frame = make_frame(vec![
        Instr::Decl(data, Ty::AnyBits, info()),
        Instr::PrimopVariadic(
            Loc::Id(data),
            primop::variadic_primops()["read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(ADDRESS, 64)), Exp::Id(length)],
            info(),
        ),
        Instr::PrimopBinary(
            Loc::Id(RETURN),
            primop::binary_primops()["zero_extend"],
            Exp::Id(data),
            Exp::I128(64),
            info(),
        ),
        Instr::End,
    ]);
    frame.vars_mut().insert(length, UVal::Init(Val::Symbolic(bytes)));
    if excluded {
        let memory = frame.memory_mut();
        memory.add_excluded_region(ADDRESS + 4..ADDRESS + 8);
        memory.add_concrete_region(ADDRESS..ADDRESS + 8, (0..8).map(|i| (ADDRESS + i, i as u8)).collect());
    }
    let mut limits = ExecutionOptions::default().with_path_merging(strategy.is_some());
    if let Some(strategy) = strategy {
        limits.path_merge.merge_strategy = strategy;
    }
    let state = TaskState::new().with_execution_options(limits);
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    queue.push(frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)));
    let mut queries = 0;
    let mut coverage = [0; 4];
    let mut paths = 0;
    let mut rejected = 0;
    while let Some(mut task) = queue.pop() {
        let mut solver = Solver::from_checkpoint(&context, task.checkpoint);
        if let Some((def, event)) = task.fork_cond {
            solver.add_event(event);
            solver.add(def);
        }
        let start = crate::smt::test_query_count();
        let run = run_loop(
            0,
            task.id,
            &mut task.fraction,
            PathTimeout::unlimited(),
            None,
            &SingleForkSink { queue: &queue },
            &mut unfreeze_frame(&task.frame),
            &state,
            &shared,
            &mut solver,
        );
        queries += crate::smt::test_query_count() - start;
        if !constrained {
            assert!(matches!(run, Err(ExecError::Smt(crate::error::SmtError::FiniteDomain { .. }))));
            assert!(!solver.trace().to_vec().iter().any(|event| event.is_memory_read_or_write()));
            paths += 1;
            continue;
        }
        if excluded && matches!(run, Ok(Run::Dead)) {
            let mut verify = Solver::from_checkpoint(&verification, checkpoint(&mut solver));
            assert!(verify.check_sat(info()).is_sat().unwrap());
            assert!(verify.check_sat_with(&Not(Box::new(equal(input, 8, 8))), info()).is_unsat().unwrap());
            assert!(!solver.trace().to_vec().iter().any(|event| event.is_memory_read_or_write()));
            rejected += 1;
            continue;
        }
        let Run::Finished(result) = run.unwrap() else { panic!("有限长度必须正常完成") };
        paths += 1;
        let point = checkpoint(&mut solver);
        for (index, size) in [1, 2, 4, 8].into_iter().enumerate() {
            let mut verify = Solver::from_checkpoint(&verification, point.clone());
            verify.assert(equal(input, size, 8));
            if verify.check_sat(info()).is_unsat().unwrap() {
                continue;
            }
            coverage[index] += 1;
            let mut active_reads = 0;
            let trace = solver.trace();
            for (event, guard) in trace.events_with_guards_rev() {
                let Event::ReadMem { address, bytes, value, .. } = event else { continue };
                if let Some(guard) = guard {
                    if verify.check_sat_with(guard, info()).is_unsat().unwrap() {
                        continue;
                    }
                    assert!(verify.check_sat_with(&Not(Box::new(guard.clone())), info()).is_unsat().unwrap());
                }
                active_reads += 1;
                assert_eq!(*address, Val::Bits(B64::new(ADDRESS, 64)));
                assert_eq!(u64::from(*bytes), size);
                let bits = bytes * 8;
                assert_eq!(crate::primop_util::length_bits(value, &mut verify, info()).unwrap(), bits);
                let actual = smt_value(&result, info()).unwrap();
                let mut expected = smt_value(value, info()).unwrap();
                if bits < 64 {
                    expected = ZeroExtend(64 - bits, Box::new(expected));
                }
                let differs = Formula::Neq(Box::new(actual), Box::new(expected));
                assert!(verify.check_sat_with(&differs, info()).is_unsat().unwrap());
            }
            assert_eq!(active_reads, 1);
        }
    }
    assert_eq!(paths, if constrained && strategy.is_none() { 3 - usize::from(excluded) } else { 1 });
    assert_eq!(rejected, usize::from(excluded && strategy.is_none()));
    assert_eq!(coverage, if constrained { [1, 0, 1, usize::from(!excluded)] } else { [0; 4] });
    if no_smt {
        assert_eq!(queries, 0);
    }
}

#[test]
fn region_finite_domain_read_size_preserves_guards_and_footprint() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::region_finite_domain_read_size_preserves_guards_and_footprint"
    )) {
        return;
    }
    for no_smt in [true, false] {
        for strategy in [None, Some(MergeStrategy::Recursive), Some(MergeStrategy::Flat)] {
            read_with_finite_size(no_smt, strategy, true, false);
        }
    }
}

#[test]
fn region_finite_domain_read_size_unknown_preserves_error() {
    if crate::run_in_test_process(concat!(module_path!(), "::region_finite_domain_read_size_unknown_preserves_error")) {
        read_with_finite_size(true, Some(MergeStrategy::Recursive), false, false);
    }
}

#[test]
fn region_finite_domain_read_size_checks_the_entire_interval() {
    if crate::run_in_test_process(concat!(
        module_path!(),
        "::region_finite_domain_read_size_checks_the_entire_interval"
    )) {
        read_with_finite_size(true, Some(MergeStrategy::Recursive), true, true);
    }
}

#[test]
fn finite_domain_shifted_memory_width_reaches_slice() {
    use super::symbolic_finite_domain_tests::run_length_consumer;
    use Formula::{Bvmul, Bvsub, Extract, Not, Var};

    let (results, queries) = run_length_consumer(true, B64::ones, |solver, address, variable| {
        let low = solver.define_bitvector(Extract(2, 0, Box::new(Var(address))), info());
        solver.assert(Not(Box::new(equal(low, 0, 3))));
        let unary = primop::unary_primops();
        let count = unary["count_trailing_zeros"](Val::Symbolic(low), solver, info()).unwrap();
        let Val::Symbolic(bytes) = unary["pow2"](count, solver, info()).unwrap() else {
            panic!("访问长度必须依赖符号地址");
        };
        let bits = solver.define_const(Bvmul(Box::new(Var(bytes)), Box::new(smtlib::bits64(8, 128))), info());
        let high = solver.define_const(Bvsub(Box::new(Var(bits)), Box::new(smtlib::bits64(1, 128))), info());
        (
            high,
            Instr::PrimopVariadic(
                Loc::Id(RETURN),
                primop::variadic_primops()["vector_subrange"],
                vec![Exp::Bits(B64::ones(32)), Exp::Id(variable), Exp::I128(0)],
                info(),
            ),
        )
    });
    let mut widths: Vec<_> = results.into_iter().map(|result| result.unwrap()).collect();
    widths.sort_unstable();
    assert_eq!(widths, [(8, vec![1, 3, 5, 7, 9]), (16, vec![2, 6]), (32, vec![4])]);
    assert_eq!(queries, 0);
}
