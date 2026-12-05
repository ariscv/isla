use super::*;

#[test]
fn region_fork_exhaustion_is_checked_before_merge_attempt() {
    let config = Config::new();
    let context = Context::new(config);
    let shared = empty_shared_state();
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    for behavior in [LimitBehavior::Truncate, LimitBehavior::Concretize] {
        let execute = |merge| {
            let mut solver = Solver::<B64>::new(&context);
            let mut frame = make_frame(program.clone());
            let condition = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
            let limits = ExecutionLimits::default()
                .with_path_merging(merge)
                .with_max_forks_per_path(0)
                .with_limit_behavior(behavior.clone());
            let task_state = TaskState::new().with_execution_limits(limits);
            let result = Mutex::new(Vec::new());
            start_single(
                frame.task_with_checkpoint(TaskId::fresh(), &task_state, checkpoint(&mut solver)),
                &shared,
                &result,
                &|_, _, outcome, _, mut solver, result| {
                    let row = match outcome {
                        Ok((Run::Finished(value), frame)) => {
                            assert!(matches!(solver.check_sat(info()), SmtResult::Sat));
                            assert!(frame.has_sampled_branch());
                            assert_eq!(frame.forks(), 0);
                            format!(
                                "sample:{:?}:{}",
                                Model::new(&solver).get_val(&value).unwrap(),
                                frame.path_signature()
                            )
                        }
                        Err((ExecError::BranchLimitReached(_, pc), frame)) => {
                            assert_eq!(frame.forks(), 0);
                            format!("truncated:{pc}")
                        }
                        _ => panic!("应交付普通采样或限额错误"),
                    };
                    result.lock().unwrap().push(row);
                },
            );
            result.into_inner().unwrap()
        };
        let ordinary = execute(false);
        assert_eq!(ordinary.len(), 1);
        assert_eq!(execute(true), ordinary);
    }
}

#[test]
fn region_nested_limit_uses_each_members_prefix_and_sampling_signature() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::region_nested_limit_uses_each_members_prefix_and_sampling_signature",
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    let mut shared = empty_shared_state();
    let callee = shared.symtab.intern("zpolicy_repeated_limited_child");
    let param = test_name(2992);
    let body = vec![
        Instr::Jump(Exp::Id(param), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    shared.functions.insert(callee, (vec![(param, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    let call = |arg| Instr::Call(Loc::Id(RETURN), false, callee, vec![arg], info());
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(5),
        call(input(1)),
        call(input(2)),
        Instr::End,
    ];
    for use_percentage in [false, true] {
        for behavior in [LimitBehavior::Truncate, LimitBehavior::Concretize] {
            let execute = |merge| {
                let context = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&context);
                let mut frame = make_frame(program.clone());
                frame.function_name = TOP_LEVEL_LET;
                let inputs: [_; 3] = std::array::from_fn(|index| {
                    let symbol = solver.declare_const(smtlib::Ty::Bool, info());
                    frame.vars_mut().insert(test_name(900 + index as u32), UVal::Init(Val::Symbolic(symbol)));
                    symbol
                });
                let mut limits = ExecutionLimits::default()
                    .with_path_merging(merge)
                    .with_max_path_depth(32)
                    .with_limit_behavior(behavior.clone());
                limits = if use_percentage {
                    limits.with_max_fork_pct_per_branch(0.4)
                } else {
                    limits.with_max_forks_per_path(2)
                };
                let state = TaskState::new().with_execution_limits(limits);
                let output = Mutex::new(Vec::new());
                start_single(
                    frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
                    &shared,
                    &output,
                    &move |_, _, result, _, mut solver, output| {
                        let (frame, value) = match result {
                            Ok((Run::Finished(value), frame)) => (frame, Some(value)),
                            Ok((Run::Dead, _)) => return,
                            Err((ExecError::BranchLimitReached(function, pc), frame)) => {
                                assert_eq!((function, pc), (callee, 0));
                                (frame, None)
                            }
                            _ => panic!("必须保留普通分支的采样或截断"),
                        };
                        for mask in 0..8 {
                            let literals = inputs.iter().enumerate().map(|(index, symbol)| {
                                let condition = smtlib::Exp::Var(*symbol);
                                if mask & (1 << index) != 0 {
                                    condition
                                } else {
                                    smtlib::Exp::Not(Box::new(condition))
                                }
                            });
                            let guard = literals.reduce(|a, b| smtlib::Exp::And(Box::new(a), Box::new(b))).unwrap();
                            if solver.check_sat_with(&guard, info()) == SmtResult::Sat {
                                let value = value.as_ref().map(|value| {
                                    let Val::Bool(bit) = Model::new(&solver).get_val(value).unwrap() else {
                                        panic!("夹具只能返回布尔值");
                                    };
                                    bit
                                });
                                output.lock().unwrap().push((
                                    mask,
                                    value,
                                    frame.forks(),
                                    frame.path_signature(),
                                    frame.has_sampled_branch(),
                                ));
                            }
                        }
                    },
                );
                let mut rows = output.into_inner().unwrap();
                rows.sort_unstable();
                rows
            };
            let ordinary = execute(false);
            let expected_rows = if matches!(behavior, LimitBehavior::Truncate) { 8 } else { 6 };
            assert_eq!(ordinary.len(), expected_rows);
            assert_eq!(execute(true), ordinary, "{use_percentage:?} {behavior:?}");
        }
    }
}

#[test]
fn continuation_contract_sequential_delivers_register_write() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zsequential_output");
    shared.registers.insert(reg, Ty::Bool);
    let [value, compared] = [910, 911].map(test_name);
    let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
    let program = vec![
        Instr::Jump(input(0), 4, info()),
        copy(value, Exp::String("left".into())),
        copy(reg, Exp::Bool(true)),
        Instr::Goto(6),
        copy(value, Exp::String("right".into())),
        copy(reg, Exp::Bool(true)),
        Instr::Jump(input(1), 9, info()),
        Instr::PrimopBinary(Loc::Id(compared), primop::eq_string, Exp::Id(value), Exp::String("left".into()), info()),
        Instr::Goto(10),
        copy(compared, Exp::Bool(false)),
        copy(RETURN, Exp::Call(crate::ir::Op::And, vec![Exp::Id(compared), Exp::Id(reg)])),
        Instr::End,
    ];
    let run = |merge| {
        let mut limits = ExecutionLimits::default().with_path_merging(merge);
        limits.merge_concrete_values = false;
        paths_with_state(program.clone(), &shared, 2, limits, crate::memory::Memory::new(), |frame| {
            frame
                .vars_mut()
                .extend([(value, UVal::Init(Val::String("".into()))), (compared, UVal::Init(Val::Bool(false)))]);
        })
    };
    let plain = run(false);
    let merged = run(true);
    assert_eq!(equivalent_paths(&plain, &merged, 2, true), (4, 1));
    assert!(merged[0]
        .records
        .iter()
        .any(|r| r.branch_pc == 0 && r.join == crate::ir::regions::RegionPoint::Instruction(10)));
    let access: Vec<_> =
        merged[0].events.iter().filter(|e| matches!(e, Event::WriteReg(..) | Event::ReadReg(..))).collect();
    assert!(
        matches!(access.as_slice(), [Event::WriteReg(w, _, Val::Bool(true)), Event::ReadReg(r, _, Val::Bool(true))] if *w == reg && *r == reg)
    );
}

#[test]
fn continuation_contract_sequential_keeps_visible_writes_in_order() {
    check_sequential_events(false);
}

#[test]
fn continuation_contract_sequential_keeps_call_and_return_together() {
    check_sequential_events(true);
}

fn check_sequential_events(trace_call: bool) {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zsequential_register");
    let callee = shared.symtab.intern("zsequential_callee");
    let [label, result, unused] = [910, 911, 912].map(test_name);
    let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
    let suffix = if trace_call {
        shared.trace_functions.insert(callee);
        let body = Box::leak(Box::new([copy(RETURN, Exp::Unit), Instr::End]));
        shared.functions.insert(callee, (vec![], &Ty::Unit, body));
        [Instr::Call(Loc::Id(unused), false, callee, vec![], info()), copy(unused, Exp::Unit)]
    } else {
        shared.registers.insert(reg, Ty::Bool);
        [copy(reg, Exp::Bool(false)), copy(reg, Exp::Bool(true))]
    };
    let [first, second] = suffix;
    let program = vec![
        Instr::Decl(label, Ty::String, info()),
        Instr::Jump(input(0), 4, info()),
        copy(label, Exp::String("left".into())),
        Instr::Goto(5),
        copy(label, Exp::String("right".into())),
        first,
        second,
        Instr::Jump(input(1), 10, info()),
        Instr::PrimopBinary(Loc::Id(result), primop::eq_string, Exp::Id(label), Exp::String("left".into()), info()),
        Instr::Goto(11),
        copy(result, Exp::Bool(false)),
        copy(RETURN, Exp::Id(result)),
        Instr::End,
    ];
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.merge_concrete_values = false;
    let paths = paths_with_state(program, &shared, 2, limits, crate::memory::Memory::new(), |frame| {
        frame.vars_mut().extend([(result, UVal::Init(Val::Bool(false))), (unused, UVal::Init(Val::Unit))]);
        if !trace_call {
            frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(true)));
        }
    });
    assert!(!paths.is_empty());
    for path in paths {
        let events: Vec<_> = path.events.iter().filter(|event| event.is_function() || event.is_write_reg()).collect();
        if trace_call {
            assert!(
                matches!(events.as_slice(), [Event::Function { name: enter, call: true }, Event::Function { name: exit, call: false }] if *enter == callee && *exit == callee),
                "{events:?}"
            );
        } else {
            assert!(
                matches!(events.as_slice(), [Event::WriteReg(first, a, Val::Bool(false)), Event::WriteReg(second, b, Val::Bool(true))] if *first == reg && *second == reg && a.is_empty() && b.is_empty()),
                "{events:?}"
            );
        }
    }
}

#[test]
fn unreachable_limits_preserve_sequential_branch_groups() {
    let shared = empty_shared_state();
    let location = SourceLoc::new(0, 1, 1, 1, 3);
    let region = crate::source_loc::SourceRegion::from_source_loc(location);
    let program = vec![
        Instr::Jump(input(0), 3, location),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Jump(input(1), 7, location),
        Instr::Copy(Loc::Id(RETURN), input(0), info()),
        Instr::Goto(8),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let ordinary = paths(program.clone(), &shared, 2, false);
    let high = 1_000_000;
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        for mut limits in [
            ExecutionLimits::default(),
            ExecutionLimits::default().with_max_forks_per_path(high),
            ExecutionLimits::default().with_max_forks_per_branch(high),
            ExecutionLimits::default().with_branch_region_limit(region, high),
            ExecutionLimits::default().with_region_fork_limit(region, high),
            ExecutionLimits::default().with_max_fork_pct_per_branch(0.25),
            ExecutionLimits::default().with_max_fork_pct_per_branch(0.0).with_max_fork_pct_check_delay(high),
            ExecutionLimits::default().with_max_forks_per_path(2),
            ExecutionLimits::default().with_max_path_depth(u64::from(high)),
            ExecutionLimits::default().with_max_backjumps_per_loop(high).with_limit_behavior(LimitBehavior::Concretize),
        ] {
            limits.merge_strategy = strategy;
            let groups = paths_with_state(
                program.clone(),
                &shared,
                2,
                limits.with_path_merging(true),
                crate::memory::Memory::new(),
                |_| (),
            );
            assert_eq!(equivalent_paths(&ordinary, &groups, 2, true), (4, 1), "{strategy:?}");
        }
    }
}
