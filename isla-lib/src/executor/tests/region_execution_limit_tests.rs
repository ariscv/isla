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
            let limits = ExecutionOptions::default()
                .with_limits(
                    ExecutionLimits::default().with_max_forks_per_path(0).with_limit_behavior(behavior.clone()),
                )
                .with_path_merging(merge);
            let task_state = TaskState::new().with_execution_options(limits);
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
                let mut limits = ExecutionOptions::default()
                    .with_limits(
                        ExecutionLimits::default().with_max_path_depth(32).with_limit_behavior(behavior.clone()),
                    )
                    .with_path_merging(merge);
                limits.limits = if use_percentage {
                    limits.limits.with_max_fork_pct_per_branch(0.4)
                } else {
                    limits.limits.with_max_forks_per_path(2)
                };
                let state = TaskState::new().with_execution_options(limits);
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
    use super::super::nested_merge_failure_tests::{vector_arm, vector_head};
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zsequential_output");
    shared.registers.insert(reg, Ty::Bool);
    let [value, compared] = [910, 911].map(test_name);
    let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
    let program = vec![
        Instr::Jump(input(0), 4, info()),
        vector_arm(value, 1, true),
        copy(reg, Exp::Bool(true)),
        Instr::Goto(6),
        vector_arm(value, 2, false),
        copy(reg, Exp::Bool(true)),
        Instr::Jump(input(1), 9, info()),
        vector_head(compared, value),
        Instr::Goto(10),
        copy(compared, Exp::Bool(false)),
        copy(RETURN, Exp::Call(crate::ir::Op::And, vec![Exp::Id(compared), Exp::Id(reg)])),
        Instr::End,
    ];
    let run = |merge| {
        let limits = ExecutionOptions::default().with_path_merging(merge);
        paths_with_state(program.clone(), &shared, 2, limits, crate::memory::Memory::new(), |frame| {
            frame.vars_mut().extend([
                (value, UVal::Init(Val::Vector(vec![Val::Bool(true)]))),
                (compared, UVal::Init(Val::Bool(false))),
            ]);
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
        matches!(access.as_slice(), [Event::WriteReg(a, _, Val::Bool(true)), Event::WriteReg(b, _, Val::Bool(true)), Event::ReadReg(r, _, Val::Bool(true))] if *a == reg && *b == reg && *r == reg)
    );
}

#[test]
fn continuation_contract_sequential_keeps_visible_writes_in_order() {
    use super::super::nested_merge_failure_tests::{vector_arm, vector_head};
    use smtlib::Exp::{Bool, Not, Var};
    let mut shared = empty_shared_state();
    let a = shared.symtab.intern("zsequential_a");
    let b = shared.symtab.intern("zsequential_b");
    shared.registers.extend([(a, Ty::Bool), (b, Ty::Bool)]);
    let [label, result] = [910, 911].map(test_name);
    let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
    let program = vec![
        Instr::Decl(label, Ty::Vector(Box::new(Ty::Bool)), info()),
        Instr::Jump(input(0), 6, info()),
        vector_arm(label, 1, true),
        copy(a, Exp::Bool(true)),
        copy(b, Exp::Bool(true)),
        Instr::Goto(9),
        vector_arm(label, 2, false),
        copy(b, Exp::Bool(false)),
        copy(a, Exp::Bool(false)),
        copy(a, Exp::Bool(false)),
        Instr::Jump(input(1), 13, info()),
        vector_head(result, label),
        Instr::Goto(14),
        copy(result, Exp::Bool(false)),
        copy(RETURN, Exp::Id(result)),
        Instr::End,
    ];
    let run = |merge, strategy| {
        let mut limits = ExecutionOptions::default().with_path_merging(merge);
        limits.path_merge.merge_strategy = strategy;
        paths_with_state(program.clone(), &shared, 2, limits, crate::memory::Memory::new(), |frame| {
            frame.vars_mut().insert(result, UVal::Init(Val::Bool(false)));
            for reg in [a, b] {
                frame.regs_mut().assign(reg, Val::Bool(false), &shared);
            }
        })
    };
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let plain = run(false, strategy);
        let merged = run(true, strategy);
        assert_eq!(equivalent_paths(&plain, &merged, 2, true), (4, 1), "{strategy:?}");
        assert!(merged[0].records.iter().any(|record| {
            record.branch_pc == 1 && record.join == crate::ir::regions::RegionPoint::Instruction(14)
        }));
        equivalent_register_paths(&plain, &merged, 2);
        for (branch, expected) in
            [(false, [(a, true), (b, true), (a, false)]), (true, [(b, false), (a, false), (a, false)])]
        {
            let context = Context::new(Config::new());
            let mut solver = Solver::from_checkpoint(&context, merged[0].checkpoint.clone());
            solver.assert_eq(Var(Sym::from_u32(0)), Bool(branch));
            assert_eq!(solver.check_sat(info()), SmtResult::Sat);
            let trace = solver.trace().clone();
            let mut writes = Vec::new();
            for (event, guard) in trace.events_with_guards_rev() {
                if let Event::WriteReg(reg, accessors, Val::Bool(value)) = event {
                    let guard = guard.expect("两组顺序续行须保留原臂守卫");
                    assert!(accessors.is_empty());
                    if solver.check_sat_with(guard, info()) == SmtResult::Sat {
                        assert_eq!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()), SmtResult::Unsat);
                        writes.push((*reg, *value));
                    }
                }
            }
            writes.reverse();
            assert_eq!(writes, expected);
        }
    }
}

#[test]
fn continuation_contract_sequential_keeps_call_and_return_together() {
    use super::super::nested_merge_failure_tests::{vector_arm, vector_head};
    use crate::smt::{test_queries::with_solver_options, SolverOptions};
    use smtlib::Exp::{Bool, Not, Var};
    let mut shared = empty_shared_state();
    let callee = shared.symtab.intern("zsequential_callee");
    let [label, result, unused] = [910, 911, 912].map(test_name);
    let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
    shared.trace_functions.insert(callee);
    let body = Box::leak(Box::new([copy(RETURN, Exp::Unit), Instr::End]));
    shared.functions.insert(callee, (vec![], &Ty::Unit, body));
    let program = vec![
        Instr::Decl(label, Ty::Vector(Box::new(Ty::Bool)), info()),
        Instr::Jump(input(0), 4, info()),
        vector_arm(label, 1, true),
        Instr::Goto(5),
        vector_arm(label, 2, false),
        Instr::Call(Loc::Id(unused), false, callee, vec![], info()),
        copy(unused, Exp::Unit),
        Instr::Jump(input(1), 10, info()),
        vector_head(result, label),
        Instr::Goto(11),
        copy(result, Exp::Bool(false)),
        copy(RETURN, Exp::Id(result)),
        Instr::End,
    ];
    let limits = ExecutionOptions::default().with_path_merging(true);
    for no_smt in [false, true] {
        let paths = with_solver_options(SolverOptions { no_smt, ..Default::default() }, || {
            paths_with_state(program.clone(), &shared, 2, limits.clone(), crate::memory::Memory::new(), |frame| {
                frame.vars_mut().extend([(result, UVal::Init(Val::Bool(false))), (unused, UVal::Init(Val::Unit))]);
            })
        });
        assert_eq!(paths.len(), 1);
        let trace = paths[0].checkpoint.trace().as_ref().unwrap();
        let calls = trace
            .events_with_guards_rev()
            .filter_map(|(event, guard)| match event {
                Event::Function { name, call } if *name == callee => {
                    Some((*call, guard.expect("续行中的调用须带组守卫")))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 4);
        for input in [false, true] {
            let context = Context::new(Config::new());
            let mut solver = Solver::from_checkpoint(&context, paths[0].checkpoint.clone());
            solver.assert_eq(Var(Sym::from_u32(0)), Bool(input));
            assert_eq!(solver.check_sat(info()), SmtResult::Sat);
            let mut active = Vec::new();
            for &(call, guard) in calls.iter().rev() {
                if solver.check_sat_with(guard, info()).is_sat().unwrap() {
                    assert_eq!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()), SmtResult::Unsat);
                    active.push((callee, call));
                }
            }
            assert_eq!(active, [(callee, true), (callee, false)], "输入={input}，no_smt={no_smt}");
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
            ExecutionOptions::default(),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_forks_per_path(high)),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_forks_per_branch(high)),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_branch_region_limit(region, high)),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_region_fork_limit(region, high)),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_fork_pct_per_branch(0.25)),
            ExecutionOptions::default().with_limits(
                ExecutionLimits::default().with_max_fork_pct_per_branch(0.0).with_max_fork_pct_check_delay(high),
            ),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_forks_per_path(2)),
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_path_depth(u64::from(high))),
            ExecutionOptions::default().with_limits(
                ExecutionLimits::default()
                    .with_max_backjumps_per_loop(high)
                    .with_limit_behavior(LimitBehavior::Concretize),
            ),
        ] {
            limits.path_merge.merge_strategy = strategy;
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
