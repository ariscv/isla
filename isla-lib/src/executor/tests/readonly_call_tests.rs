use super::*;

fn call(
    callee: Name,
    shared: &SharedState<'static, B64>,
    regs: &RegisterBindings<'static, B64>,
    solver: &mut Solver<B64>,
) -> Val<B64> {
    let mut frame = make_frame_with_bindings(
        vec![Instr::Call(Loc::Id(RETURN), false, callee, vec![], info()), Instr::End],
        regs,
        &Bindings::default(),
    );
    let mut fraction = Fraction::one();
    let state = TaskState::new();
    let result = run_loop(
        0,
        TaskId::fresh(),
        &mut fraction,
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &Worker::new_lifo() },
        &mut frame,
        &state,
        shared,
        solver,
    );
    let Ok(Run::Finished(value)) = result else { panic!("调用必须正常返回") };
    value
}

fn read_body(register: Name) -> Vec<Instr<Name, B64>> {
    vec![
        Instr::PrimopBinary(Loc::Id(RETURN), primop::eq_bits, Exp::Id(register), Exp::Bits(B64::new(1, 2)), info()),
        Instr::End,
    ]
}

fn program(
    register: Name,
    body: Vec<Instr<Name, B64>>,
) -> (Name, SharedState<'static, B64>, RegisterBindings<'static, B64>) {
    let function = test_name(520);
    let shared = shared_state_from_defs(vec![
        crate::ir::Def::Register(register, Ty::Bits(2), vec![]),
        crate::ir::Def::Val(function, vec![], Ty::Bool),
        crate::ir::Def::Fn(function, vec![], body),
    ]);
    (function, shared, RegisterBindings::new())
}

#[test]
fn memo_reuses_the_same_symbol_and_read_event_until_register_write() {
    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let input = Val::Symbolic(solver.declare_bitvector(2, info()));
    regs.insert(register, false, UVal::Init(input.clone()));
    let first = call(function, &shared, &regs, &mut solver);
    assert!(matches!(first, Val::Symbolic(_)));
    let checks = crate::smt::thread_smt_check_count();
    assert_eq!(call(function, &shared, &regs, &mut solver), first);
    assert_eq!(crate::smt::thread_smt_check_count(), checks);

    regs.assign(register, Val::Bits(B64::new(2, 2)), &shared);
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(false));
    let reads: Vec<_> = solver
        .trace()
        .to_vec()
        .into_iter()
        .filter_map(|event| match event {
            Event::ReadReg(name, path, value) if *name == register => {
                assert!(path.is_empty());
                Some(value.clone())
            }
            _ => None,
        })
        .collect();
    assert_eq!(reads, [Val::Bits(B64::new(2, 2)), input.clone(), input]);
}

#[test]
fn memo_discards_results_from_rolled_back_scopes_and_restored_checkpoints() {
    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let input = Val::Symbolic(solver.declare_bitvector(2, info()));
    regs.insert(register, false, UVal::Init(input));
    let before = checkpoint(&mut solver);
    let tx = solver.start_transaction();
    let inner = call(function, &shared, &regs, &mut solver);
    assert_eq!(call(function, &shared, &regs, &mut solver), inner);
    solver.rollback_transaction(tx);
    let outer = call(function, &shared, &regs, &mut solver);
    assert_ne!(outer, inner);
    let mut restored = Solver::from_checkpoint(&context, before);
    restored.assert_eq(
        smtlib::Exp::Var(match regs.get_last_if_initialized(register).unwrap() {
            Val::Symbolic(sym) => *sym,
            _ => unreachable!(),
        }),
        smtlib::bits64(2, 2),
    );
    assert_eq!(call(function, &shared, &regs, &mut restored), Val::Bool(false));
}

#[test]
fn memo_does_not_reuse_a_value_proven_under_a_sibling_guard() {
    use smtlib::Exp::{Eq, Not, Var};

    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let input = solver.declare_bitvector(2, info());
    regs.insert(register, false, UVal::Init(Val::Symbolic(input)));
    let guard = Eq(Box::new(Var(input)), Box::new(smtlib::bits64(1, 2)));

    solver.start_transaction_with_guard(Some(guard.clone()));
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(true));
    solver.commit_transaction();

    solver.start_transaction_with_guard(Some(Not(Box::new(guard))));
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(false));
    solver.commit_transaction();
    assert!(matches!(call(function, &shared, &regs, &mut solver), Val::Symbolic(_)));
}

#[test]
fn memo_does_not_capture_a_restricting_assertion_or_an_unmerged_fork() {
    let register = test_name(521);
    let flag = test_name(522);
    let unit = test_name(523);
    for assertion in [false, true] {
        let mut body = read_body(register);
        body.pop();
        body.extend(if assertion {
            vec![
                Instr::Decl(unit, Ty::Unit, info()),
                Instr::PrimopBinary(
                    Loc::Id(unit),
                    primop::optimistic_assert,
                    Exp::Id(RETURN),
                    Exp::String("限制输入".into()),
                    info(),
                ),
                Instr::End,
            ]
        } else {
            vec![Instr::Decl(flag, Ty::Bool, info()), Instr::Jump(Exp::Id(RETURN), 3, info()), Instr::End]
        });
        let (function, shared, mut regs) = program(register, body);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        regs.insert(register, false, UVal::Init(Val::Symbolic(solver.declare_bitvector(2, info()))));
        let first = call(function, &shared, &regs, &mut solver);
        let second = call(function, &shared, &regs, &mut solver);
        assert_ne!(first, second, "第二次调用必须在受限路径上重新计算结果");
    }
}

#[test]
fn memo_does_not_skip_reads_of_non_register_state() {
    let function = test_name(520);
    let shared = shared_state_from_defs(vec![
        crate::ir::Def::Val(function, vec![], Ty::I128),
        crate::ir::Def::Fn(
            function,
            vec![],
            vec![
                Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["get_cycle_count"], Exp::Unit, info()),
                Instr::End,
            ],
        ),
    ]);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let regs = RegisterBindings::new();
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::I128(0));
    solver.cycle_count();
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::I128(1));
}
