use super::*;

#[test]
fn model_interrupt_resumes_only_the_triggered_member() {
    let interrupt = true;
    let case = concat!(module_path!(), "::model_interrupt_resumes_only_the_triggered_member");
    if !run_in_diagnostics_process(case) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    run_deep_region_test(move || {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let trigger = shared.symtab.intern("zlocal_interrupt_trigger");
        let destination = shared.symtab.intern("zlocal_interrupt_destination");
        shared.registers.insert(trigger, Ty::Bits(1));
        shared.registers.insert(destination, Ty::Bool);
        let reset_calls = Arc::new(AtomicUsize::new(0));
        let opcode = test_name(2710);
        let announce_result = test_name(2711);
        let operands = if interrupt { vec![] } else { vec![Exp::Id(opcode)] };
        let f = if interrupt { INTERRUPT_PENDING } else { INSTR_ANNOUNCE };
        let location = SourceLoc::new(0, 12, 2, 12, 6);
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(9),
            Instr::Jump(input(1), 6, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::Goto(9),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Call(Loc::Id(if interrupt { RETURN } else { announce_result }), false, f, operands, location),
            Instr::Goto(9),
            Instr::End,
        ];
        for merge in [false, true] {
            for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
                let context = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&context);
                let mut frame = make_frame(program.clone());
                frame.function_name = TOP_LEVEL_LET;
                let [a, b] = [0, 1].map(|index| {
                    let symbol = solver.declare_const(smtlib::Ty::Bool, info());
                    frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(symbol)));
                    symbol
                });
                let code = solver.declare_bitvector(1, info());
                frame.vars_mut().insert(opcode, UVal::Init(Val::Symbolic(code)));
                frame.vars_mut().insert(announce_result, UVal::Init(Val::Unit));
                frame.regs_mut().insert(trigger, false, UVal::Init(Val::Symbolic(code)));
                frame.regs_mut().insert(destination, false, UVal::Init(Val::Bool(false)));
                let mut limits = ExecutionOptions::default().with_path_merging(merge);
                limits.path_merge.merge_strategy = strategy;
                let mut task = TaskState::new().with_execution_options(limits).with_zero_announce_exit(!interrupt);
                reset_calls.store(0, Ordering::Relaxed);
                if interrupt {
                    let calls = reset_calls.clone();
                    let reset: crate::ir::Reset<B64> = Arc::new(move |_, _, solver| {
                        assert_eq!(solver.transaction_depth(), 0, "复位只能由普通执行调用");
                        calls.fetch_add(1, Ordering::Relaxed);
                        Ok(Val::Bool(true))
                    });
                    task.add_interrupt(TaskInterrupt::new(
                        1,
                        trigger,
                        B64::new(0, 1),
                        HashMap::from([(Loc::Id(destination), reset)]),
                    ));
                }
                let collected = Mutex::new((0, 0, 0, [0; 8]));
                start_single(
                    frame.task_with_checkpoint(TaskId::fresh(), &task, checkpoint(&mut solver)),
                    &shared,
                    &collected,
                    &move |_, _, result, _, mut solver, collected| {
                        use smtlib::Exp::{And, Not, Var};
                        let (value, frame, exited) = match result {
                            Ok((Run::Finished(value), frame)) => (Some(value), frame, false),
                            Ok((Run::Exit, frame)) => (None, frame, true),
                            Ok((Run::Dead, _)) => return,
                            Err((error, _)) => panic!("特殊调用出现意外错误：{error:?}"),
                            _ => panic!("特殊调用出现意外终态"),
                        };
                        assert_eq!(solver.transaction_depth(), 0);
                        let mut out = collected.lock().unwrap();
                        if exited {
                            assert_eq!(frame.pc, 7);
                            out.1 += 1;
                        } else {
                            out.0 += 1;
                        }
                        if frame.region_merge_records().iter().any(|record| record.branch_pc == 0) {
                            out.2 += 1;
                        }
                        for mask in 0..8 {
                            let first = mask & 1 != 0;
                            let second = mask & 2 != 0;
                            let zero = mask & 4 == 0;
                            let matched = first && second;
                            let bit = |sym, set| if set { Var(sym) } else { Not(Box::new(Var(sym))) };
                            let guard = And(
                                Box::new(And(Box::new(bit(a, first)), Box::new(bit(b, second)))),
                                Box::new(Formula::Eq(
                                    Box::new(Var(code)),
                                    Box::new(crate::primop_util::smt_sbits(B64::new(u64::from(!zero), 1))),
                                )),
                            );
                            if solver.check_sat_with(&guard, info()) != SmtResult::Sat {
                                continue;
                            }
                            out.3[mask] += 1;
                            assert_eq!(exited, !interrupt && matched && zero);
                            let mut model = Model::new(&solver);
                            if let Some(value) = &value {
                                let expected = first && (!second || interrupt && zero);
                                assert_eq!(model.get_val(value).unwrap(), Val::Bool(expected));
                            }
                            if interrupt {
                                let value = frame.regs().get_last_if_initialized(destination).unwrap();
                                assert_eq!(model.get_val(value).unwrap(), Val::Bool(matched && zero));
                                assert_eq!(
                                    solver.trace().to_vec().iter().filter(|event| matches!(event, Event::AssumeReg(name, _, _) if *name == destination)).count(),
                                    usize::from(matched && zero)
                                );
                            } else {
                                let events = solver
                                    .trace()
                                    .events_with_guards_rev()
                                    .filter_map(|(event, guard)| match event {
                                        Event::Instr(_) => Some(guard.is_none_or(|guard| {
                                            matches!(model.get_exp(guard).unwrap(), ModelVal::Exp(Formula::Bool(true)))
                                        })),
                                        _ => None,
                                    })
                                    .filter(|selected| *selected)
                                    .count();
                                assert_eq!(events, usize::from(matched && !zero));
                            }
                        }
                    },
                );
                let normal = if merge { 2 } else { 3 + usize::from(interrupt) };
                assert_eq!(collected.into_inner().unwrap(), (normal, 0, usize::from(merge), [1; 8]));
                assert_eq!(reset_calls.load(Ordering::Relaxed), usize::from(interrupt));
            }
        }
    });
}
