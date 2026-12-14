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

fn memo_hit(
    function: Name,
    shared: &SharedState<'static, B64>,
    regs: &RegisterBindings<'static, B64>,
    solver: &mut Solver<B64>,
    expected: Val<B64>,
) {
    let checks = crate::smt::thread_smt_check_count();
    assert_eq!(call(function, shared, regs, solver), expected);
    assert_eq!(crate::smt::thread_smt_check_count() - checks, 0);
}

fn reads(solver: &Solver<B64>) -> Vec<(Name, Vec<Accessor>, Val<B64>, Option<smtlib::Exp<Sym>>)> {
    let mut reads: Vec<_> = solver
        .trace()
        .events_with_guards_rev()
        .filter_map(|(event, guard)| match event {
            Event::ReadReg(name, path, value) => Some((*name, path.clone(), value.clone(), guard.cloned())),
            _ => None,
        })
        .collect();
    reads.reverse();
    reads
}

#[test]
fn readonly_calls_share_one_effect_summary_across_tasks() {
    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    regs.insert(register, false, UVal::Init(Val::Bits(B64::new(1, 2))));
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let build_count = &region_summary::EFFECT_SUMMARY_BUILDS;
    let before = build_count.get();

    // 每次调用都建立独立的任务状态，模拟初始化任务与后续求解任务。
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(true));
    assert_eq!(build_count.get() - before, 1);
    assert_eq!(shared.effect_summaries()[&function].effect, primop::Effect::ReadsState);
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(true));
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(true));
    assert_eq!(build_count.get() - before, 1);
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
    assert_eq!(first, Val::Symbolic(Sym::from_u32(1)));
    memo_hit(function, &shared, &regs, &mut solver, first);

    regs.assign(register, Val::Bits(B64::new(2, 2)), &shared);
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(false));
    assert_eq!(
        reads(&solver),
        [
            (register, vec![], input.clone(), None),
            (register, vec![], input, None),
            (register, vec![], Val::Bits(B64::new(2, 2)), None),
        ]
    );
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
    let inner = Val::Symbolic(Sym::from_u32(1));
    assert_eq!(call(function, &shared, &regs, &mut solver), inner);
    memo_hit(function, &shared, &regs, &mut solver, inner);
    solver.rollback_transaction(tx);
    let outer = call(function, &shared, &regs, &mut solver);
    assert_eq!(outer, Val::Symbolic(Sym::from_u32(2)));
    assert_eq!(reads(&solver), [(register, vec![], Val::Symbolic(Sym::from_u32(0)), None)]);
    let mut restored = Solver::from_checkpoint(&context, before);
    restored.assert_eq(
        smtlib::Exp::Var(match regs.get_last_if_initialized(register).unwrap() {
            Val::Symbolic(sym) => *sym,
            _ => unreachable!(),
        }),
        smtlib::bits64(2, 2),
    );
    assert_eq!(call(function, &shared, &regs, &mut restored), Val::Bool(false));
    assert_eq!(reads(&restored), [(register, vec![], Val::Symbolic(Sym::from_u32(0)), None)]);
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

    solver.start_transaction_with_guard(Some(Not(Box::new(guard.clone()))));
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(false));
    solver.commit_transaction();
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Symbolic(Sym::from_u32(1)));
    assert_eq!(
        reads(&solver),
        [
            (register, vec![], Val::Symbolic(input), Some(guard.clone())),
            (register, vec![], Val::Symbolic(input), Some(Not(Box::new(guard)))),
            (register, vec![], Val::Symbolic(input), None),
        ]
    );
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
        assert_eq!(first, Val::Symbolic(Sym::from_u32(1)));
        assert_eq!(second, Val::Bool(true));
        let read = (register, vec![], Val::Symbolic(Sym::from_u32(0)), None);
        assert_eq!(reads(&solver), [read.clone(), read]);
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
    assert_eq!(reads(&solver), []);
}

#[test]
fn memo_projects_only_the_call_suffix_and_keeps_both_guards() {
    use smtlib::Exp::{And, Bool, Not, Var};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for logical_arms in [true, false] {
        let register = test_name(521);
        let function = test_name(520);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let g = Var(solver.declare_const(smtlib::Ty::Bool, info()));
        let h = Var(solver.declare_const(smtlib::Ty::Bool, info()));
        let value = Val::Bits(B64::new(1, 2));
        let event = Event::ReadReg(register, vec![], value.clone());
        let mut regs = RegisterBindings::new();
        regs.insert(register, false, UVal::Init(value.clone()));
        let lets = Bindings::default();

        let tx = solver.start_transaction();
        let current = logical_arms.then(|| {
            let sibling = solver.new_logical_arm(None);
            solver.with_logical_arm(sibling, |solver| {
                solver.with_transaction_condition(&Not(Box::new(g.clone())), |solver| {
                    solver.add_region_register_read(event.clone(), 7);
                });
            });
            solver.new_logical_arm(None)
        });
        let capture_and_hit = |solver: &mut Solver<B64>| {
            let Err(capture) = solver.begin_readonly_call(function, &[], &regs, &lets) else {
                panic!("首次调用必须记录其后缀");
            };
            solver.with_transaction_condition(&g, |solver| {
                solver.with_transaction_condition(&h, |solver| {
                    solver.record_memo_register(register, regs.memo_revision(register));
                    if logical_arms {
                        solver.add_region_register_read(event.clone(), 7);
                    } else {
                        solver.add_event(event.clone());
                    }
                });
            });
            solver.finish_readonly_call(&capture, &Val::Bool(true), true);
            let checks = crate::smt::thread_smt_check_count();
            let entry = solver.begin_readonly_call(function, &[], &regs, &lets).ok().unwrap();
            assert_eq!(entry.value, Val::Bool(true));
            let guard = And(Box::new(g.clone()), Box::new(h.clone()));
            let observed: Vec<_> = entry
                .reads
                .iter()
                .map(|read| {
                    (read.register, read.accessors.clone(), read.value.clone(), read.guard.clone(), read.occurrence)
                })
                .collect();
            assert_eq!(
                observed,
                [(register, vec![], Some(value.clone()), Some(guard.clone()), logical_arms.then_some(0))],
            );
            let mut frame = make_frame_with_bindings(vec![Instr::End], &regs, &lets);
            let local = Arc::make_mut(&mut frame.local_state);
            let occurrences = region_merge::ReadOccurrences::default();
            if logical_arms {
                local.speculative_access = Some(region_merge::AccessLog {
                    writes: Default::default(),
                    reads: Default::default(),
                    read_guards: Default::default(),
                    read_occurrences: occurrences.clone(),
                    guard: Some(Bool(true)),
                    initial_registers: Default::default(),
                    initial_variables: Default::default(),
                    initial_lets: Default::default(),
                    call_scope: 0,
                    function,
                    location: info(),
                });
            }
            for read in &entry.reads {
                region_merge::replay_call_read(local, read, Some(&occurrences), solver);
            }
            if let Some(access) = &local.speculative_access {
                assert_eq!(access.reads.as_slice(), [(register, vec![], value.clone())]);
                assert_eq!(access.read_guards.as_slice(), [And(Box::new(Bool(true)), Box::new(guard))]);
            }
            assert_eq!(crate::smt::thread_smt_check_count() - checks, 0);
        };
        if let Some(current) = current {
            solver.with_logical_arm(current, capture_and_hit);
        } else {
            capture_and_hit(&mut solver);
        }
        solver.rollback_transaction(tx);
    }
}

#[test]
fn memo_update_values_invalidates_the_previous_result() {
    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let input = Val::Symbolic(solver.declare_bitvector(2, info()));
    regs.insert(register, false, UVal::Init(input.clone()));
    let first = Val::Symbolic(Sym::from_u32(1));
    assert_eq!(call(function, &shared, &regs, &mut solver), first);
    regs.update_values(|_, _| false);
    memo_hit(function, &shared, &regs, &mut solver, first);

    let replacement = Val::Bits(B64::new(1, 2));
    regs.update_values(|name, value| {
        assert_eq!(name, register);
        std::mem::replace(value, replacement.clone()) != replacement
    });
    assert_eq!(call(function, &shared, &regs, &mut solver), Val::Bool(true));
    memo_hit(function, &shared, &regs, &mut solver, Val::Bool(true));
    assert_eq!(
        reads(&solver),
        [
            (register, vec![], input.clone(), None),
            (register, vec![], input, None),
            (register, vec![], replacement.clone(), None),
            (register, vec![], replacement, None),
        ]
    );
}

#[test]
fn readonly_call_replays_complete_guarded_read_events() {
    use smtlib::Exp::{And, Bool, Not, Or, Var};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let [function, register, field] = [520, 521, 522].map(test_name);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let g = Var(solver.declare_const(smtlib::Ty::Bool, info()));
    let h = Var(solver.declare_const(smtlib::Ty::Bool, info()));
    let gh = And(Box::new(g.clone()), Box::new(h.clone()));
    let not_g = Not(Box::new(g.clone()));
    let path = vec![Accessor::Field(field)];
    let value = Val::Bits(B64::new(1, 2));
    let event = Event::ReadReg(register, path.clone(), value.clone());
    let mut regs = RegisterBindings::new();
    regs.insert(register, false, UVal::Init(value.clone()));
    let lets = Bindings::default();

    let tx = solver.start_transaction();
    let arm = solver.new_logical_arm(None);
    solver.with_logical_arm(arm, |solver| {
        let capture = solver.begin_readonly_call(function, &[], &regs, &lets).err().unwrap();
        let checks = crate::smt::thread_smt_check_count();
        solver.record_memo_register(register, regs.memo_revision(register));
        solver.with_transaction_condition(&g, |solver| {
            solver.with_transaction_condition(&h, |solver| solver.add_region_register_read(event.clone(), 0));
        });
        solver.with_transaction_condition(&not_g, |solver| solver.add_region_register_read(event, 1));
        let result = Val::Symbolic(Sym::from_u32(1));
        solver.finish_readonly_call(&capture, &result, true);
        let entry = solver.begin_readonly_call(function, &[], &regs, &lets).ok().unwrap();
        assert_eq!(entry.value, result);
        assert!(entry.has_relative_occurrences);

        let mut frame = make_frame_with_bindings(vec![Instr::End], &regs, &lets);
        let local = Arc::make_mut(&mut frame.local_state);
        let occurrences = region_merge::ReadOccurrences::default();
        local.speculative_access = Some(region_merge::AccessLog {
            writes: Default::default(),
            reads: Default::default(),
            read_guards: Default::default(),
            read_occurrences: occurrences.clone(),
            guard: Some(Bool(true)),
            initial_registers: Default::default(),
            initial_variables: Default::default(),
            initial_lets: Default::default(),
            call_scope: 0,
            function,
            location: info(),
        });
        for read in &entry.reads {
            region_merge::replay_call_read(local, read, Some(&occurrences), solver);
        }
        let access = local.speculative_access.as_ref().unwrap();
        assert_eq!(access.reads.as_slice(), [(register, path.clone(), value.clone())]);
        assert_eq!(
            access.read_guards.as_slice(),
            [Or(
                Box::new(And(Box::new(Bool(true)), Box::new(gh.clone()))),
                Box::new(And(Box::new(Bool(true)), Box::new(not_g.clone()))),
            )],
        );
        let observed: Vec<_> = solver
            .export_arm_suffix(arm)
            .unwrap()
            .into_iter()
            .map(|item| {
                let Event::ReadReg(name, accessors, value) = item.event.as_ref() else {
                    panic!("只应记录寄存器读取")
                };
                (
                    *name,
                    accessors.clone(),
                    value.clone(),
                    item.guard.map(|g| g.expression().clone()),
                    item.register_read_occurrence,
                )
            })
            .collect();
        assert_eq!(
            observed,
            [
                (register, path.clone(), value.clone(), Some(gh.clone()), Some(0)),
                (register, path.clone(), value.clone(), Some(not_g.clone()), Some(1)),
                (register, path.clone(), value.clone(), Some(gh), Some(0)),
                (register, path, value, Some(not_g), Some(1)),
            ],
        );
        assert_eq!(crate::smt::thread_smt_check_count() - checks, 0);
    });
    solver.rollback_transaction(tx);
}

#[test]
fn memo_no_smt_and_path_cache_roundtrip_preserve_the_read_sequence() {
    use crate::executor::path_cache::{LinkedSegment, TracePlan, TraceReader};

    let register = test_name(521);
    let (function, shared, mut regs) = program(register, read_body(register));
    let mut config = Config::new();
    config.solver_options.no_smt = true;
    let context = Context::new(config);
    let mut solver = Solver::new(&context);
    let input = Val::Symbolic(solver.declare_bitvector(2, info()));
    regs.insert(register, false, UVal::Init(input.clone()));
    let expected = Val::Symbolic(Sym::from_u32(1));
    let checks = crate::smt::thread_smt_check_count();
    assert_eq!(call(function, &shared, &regs, &mut solver), expected);
    assert_eq!(crate::smt::thread_smt_check_count() - checks, 0);
    memo_hit(function, &shared, &regs, &mut solver, expected);
    let read = (register, vec![], input, None);
    assert_eq!(reads(&solver), [read.clone(), read.clone()]);

    let mut plan = TracePlan::default();
    let leaf = plan.capture(&checkpoint(&mut solver));
    let segments: Vec<_> = plan.segments().collect();
    let json: Vec<LinkedSegment<B64>> = serde_json::from_slice(&serde_json::to_vec(&segments).unwrap()).unwrap();
    let bin: Vec<LinkedSegment<B64>> = bincode::deserialize(&bincode::serialize(&segments).unwrap()).unwrap();
    for segments in [json, bin] {
        let mut restored = Solver::from_checkpoint(&context, TraceReader::from_linked(&segments).restore(&leaf));
        assert_eq!(reads(&restored), [read.clone(), read.clone()]);
        let expected = Val::Symbolic(Sym::from_u32(2));
        assert_eq!(call(function, &shared, &regs, &mut restored), expected);
        memo_hit(function, &shared, &regs, &mut restored, expected);
        assert_eq!(reads(&restored), [read.clone(), read.clone(), read.clone(), read.clone()]);
    }
}

#[test]
fn memo_reexecutes_a_remote_arm_that_reads_an_untraced_register() {
    struct ParallelSink<'ir>(region_arm::ArmQueue<'ir, B64>);
    impl<'ir> region_arm::ArmThreads<'ir, B64> for ParallelSink<'ir> {
        fn reserve(&self) -> Option<region_arm::ThreadSlot<'_>> {
            Some(region_arm::ThreadSlot { tid: 1, release: Some(Box::new(|| ())) })
        }
    }
    impl<'ir, 'task> ForkSink<'ir, 'task, B64> for ParallelSink<'ir> {
        fn submit(&self, _: Task<'ir, 'task, B64>) {
            panic!("区域应在函数内完成汇合");
        }

        fn arm_scheduler(&self) -> Option<region_arm::Scheduler<'_, 'ir, B64>> {
            Some(region_arm::Scheduler { threads: self, queue: &self.0 })
        }
    }

    let [function, register, flag] = [520, 521, 522].map(test_name);
    let body = vec![
        Instr::Jump(Exp::Id(flag), 3, info()),
        Instr::PrimopBinary(Loc::Id(RETURN), primop::eq_bits, Exp::Id(register), Exp::Bits(B64::new(1, 2)), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    let mut shared = shared_state_from_defs(vec![
        crate::ir::Def::Register(register, Ty::Bits(2), vec![]),
        crate::ir::Def::Val(function, vec![Ty::Bool], Ty::Bool),
        crate::ir::Def::Fn(function, vec![flag], body),
    ]);
    shared.untraced_registers.insert(register);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let mut regs = RegisterBindings::new();
    let mut state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let (claimed, ready) = std::sync::mpsc::channel();
    let ready = Mutex::new(ready);
    let imported = Arc::new(AtomicUsize::new(0));
    let count = imported.clone();
    state.arm_test_hook = Some(Arc::new(move |point| {
        match point {
            "worker_claimed" => claimed.send(()).unwrap(),
            "a_join" => ready.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap(),
            "imported" => {
                count.fetch_add(1, Ordering::Relaxed);
            }
            _ => (),
        }
        Ok(())
    }));
    let run = |regs: &RegisterBindings<'static, B64>, solver: &mut Solver<B64>| {
        let mut frame = make_frame_with_bindings(
            vec![Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Id(flag)], info()), Instr::End],
            regs,
            &Bindings::default(),
        );
        frame.vars_mut().insert(flag, UVal::Init(Val::Symbolic(condition)));
        frame.path_timing.start_active();
        let Ok(Run::Finished(value)) = run_loop(
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &ParallelSink(region_arm::ArmQueue::new()),
            &mut frame,
            &state,
            &shared,
            solver,
        ) else {
            panic!("只读调用应正常返回");
        };
        value
    };
    regs.insert(register, false, UVal::Init(Val::Bits(B64::new(2, 2))));
    assert_eq!(run(&regs, &mut solver), Val::Bool(false));
    assert_eq!(imported.load(Ordering::Relaxed), 1);
    regs.assign(register, Val::Bits(B64::new(1, 2)), &shared);
    let result = run(&regs, &mut solver);
    assert_eq!(imported.load(Ordering::Relaxed), 2);
    assert_eq!(reads(&solver), []);
    for (flag, expected) in [(false, true), (true, false)] {
        let tx = solver.start_transaction_with_guard(Some(smtlib::Exp::Eq(
            Box::new(smtlib::Exp::Var(condition)),
            Box::new(smtlib::Exp::Bool(flag)),
        )));
        assert_eq!(solver.check_sat(info()), SmtResult::Sat);
        assert_eq!(Model::new(&solver).get_val(&result).unwrap(), Val::Bool(expected));
        solver.rollback_transaction(tx);
    }
}
