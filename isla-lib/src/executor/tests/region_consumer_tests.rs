//! 指令级候选汇合、操作数快照及独立出口。
use super::*;
use crate::config::MergeStrategy;
use crate::ir::Op;

fn strategies() -> [MergeStrategy; 2] {
    [MergeStrategy::Recursive, MergeStrategy::Flat]
}

fn limits(strategy: MergeStrategy) -> ExecutionLimits {
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.merge_strategy = strategy;
    limits
}

fn width_candidates(frame: &mut LocalFrame<'static, B64>) {
    set_width_candidates(frame, Val::I64);
}

fn set_width_candidates(frame: &mut LocalFrame<'static, B64>, mut value: impl FnMut(i64) -> Val<B64>) {
    let guard = |frame: &LocalFrame<B64>, i: u32| match &frame.vars()[&test_name(900 + i)] {
        UVal::Init(Val::Symbolic(symbol)) => *symbol,
        _ => unreachable!(),
    };
    let mut low = |a, b| Val::Guarded(guard(frame, 1), Box::new((value(a), value(b))));
    let width = Val::Guarded(guard(frame, 0), Box::new((low(32, 39), low(48, 57))));
    frame.vars_mut().insert(test_name(1800), UVal::Init(width));
}

fn compare(op: Op, rhs: Exp<Name>) -> Exp<Name> {
    Exp::Call(op, vec![Exp::Id(test_name(1800)), rhs])
}

#[test]
fn region_consumer_four_widths_check_and_continue_once() {
    let shared = empty_shared_state();
    for strategy in strategies() {
        let code = vec![
            Instr::Decl(test_name(1802), Ty::Unit, info()),
            Instr::PrimopUnary(Loc::Id(test_name(1802)), primop::assume, compare(Op::Lteq, Exp::I64(57)), info()),
            Instr::Copy(Loc::Id(RETURN), compare(Op::Eq, Exp::I64(32)), info()),
            Instr::End,
        ];
        let (result, _, _) = paths_with_solver_state(
            code,
            &shared,
            2,
            limits(strategy),
            crate::memory::Memory::new(),
            |frame, _| width_candidates(frame),
            false,
        );
        let expected = paths(
            vec![Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::And, vec![input(0), input(1)]), info()), Instr::End],
            &shared,
            2,
            false,
        );
        assert_eq!(result.len(), 1, "{strategy:?}");
        assert!(result[0].records.iter().any(|record| record.branch_pc == 1));
        equivalent_paths(&expected, &result, 2, true);
    }
}

#[test]
fn region_consumer_mixed_integer_and_strict_operand_read() {
    let mut shared = empty_shared_state();
    shared.registers.insert(test_name(1801), Ty::I64);
    for strategy in strategies() {
        let settings = limits(strategy);
        let code = vec![Instr::Copy(Loc::Id(RETURN), compare(Op::Lteq, Exp::Id(test_name(1801))), info()), Instr::End];
        let (result, _, _) = paths_with_solver_state(
            code,
            &shared,
            2,
            settings,
            crate::memory::Memory::new(),
            |frame, solver| {
                width_candidates(frame);
                let threshold = solver.declare_bitvector(64, info());
                frame.regs_mut().assign(test_name(1801), Val::Symbolic(threshold), &shared);
                solver.assert(smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(threshold)), Box::new(smtlib::bits64(40, 64))));
            },
            false,
        );
        assert_eq!(result.len(), 1, "{strategy:?}");
        assert_eq!(
            result[0]
                .events
                .iter()
                .filter(|event| matches!(event, Event::ReadReg(reg, ..) if *reg == test_name(1801)))
                .count(),
            1
        );
        let expected = paths(vec![Instr::Copy(Loc::Id(RETURN), input(0), info()), Instr::End], &shared, 2, false);
        equivalent_paths(&expected, &result, 2, true);
    }
}

#[test]
fn region_consumer_known_domain_joins_native_widths() {
    use crate::primop_util::{length_bits, smt_i128, smt_value};
    use smtlib::Exp::*;

    #[derive(Debug)]
    enum Consumer {
        Power,
        Length,
        Export,
    }

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for strategy in strategies() {
        for no_smt in [false, true] {
            for consumer in [Consumer::Power, Consumer::Length, Consumer::Export] {
                let width = Exp::Id(test_name(1800));
                let zero_bits = test_name(1801);
                let (mut code, expected_paths) = match consumer {
                    Consumer::Power => (
                        vec![Instr::PrimopBinary(
                            Loc::Id(RETURN),
                            primop::binary_primops()["pow_int"],
                            Exp::I128(-1),
                            width,
                            info(),
                        )],
                        1,
                    ),
                    Consumer::Length => (
                        vec![
                            Instr::Decl(zero_bits, Ty::AnyBits, info()),
                            Instr::PrimopUnary(Loc::Id(zero_bits), primop::unary_primops()["zeros"], width, info()),
                            Instr::PrimopUnary(
                                Loc::Id(RETURN),
                                primop::unary_primops()["length"],
                                Exp::Id(zero_bits),
                                info(),
                            ),
                        ],
                        1,
                    ),
                    Consumer::Export => {
                        (vec![Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["zeros"], width, info())], 4)
                    }
                };
                code.push(Instr::End);
                let mut config = Config::new();
                config.solver_options.no_smt = no_smt;
                let context = Context::new(config);
                let mut solver = Solver::<B64>::new(&context);
                let sym = solver.declare_bitvector(64, info());
                let widths = [32, 39, 48, 57];
                let has_width = |width| Eq(Box::new(Var(sym)), Box::new(smtlib::bits64(width, 64)));
                solver.assert(widths.into_iter().map(has_width).reduce(|a, b| Or(Box::new(a), Box::new(b))).unwrap());
                assert!(
                    matches!(solver.finite_domain(sym), crate::smt::FiniteDomain::Known(values) if values.len() == 4)
                );
                let mut frame = make_frame(code);
                frame.vars_mut().insert(test_name(1800), UVal::Init(Val::Symbolic(sym)));
                let state = TaskState::new().with_execution_limits(limits(strategy));
                let shared = empty_shared_state();
                let queue = Worker::new_lifo();
                let sink = SingleForkSink { queue: &queue };
                sink.queue.push(frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)));
                let mut outputs = Vec::new();
                let query_start = crate::smt::test_query_count();
                while let Some(mut task) = sink.queue.pop() {
                    let mut solver = Solver::from_checkpoint(&context, task.checkpoint);
                    if let Some((def, event)) = task.fork_cond {
                        solver.add_event(event);
                        solver.add(def);
                    }
                    let mut frame = unfreeze_frame(&task.frame);
                    let result = run_loop(
                        0,
                        task.id,
                        &mut task.fraction,
                        PathTimeout::unlimited(),
                        None,
                        &sink,
                        &mut frame,
                        &state,
                        &shared,
                        &mut solver,
                    )
                    .unwrap();
                    let Run::Finished(value) = result else { panic!("应正常完成") };
                    if matches!(consumer, Consumer::Power | Consumer::Export) {
                        assert!(frame.region_merge_records().iter().any(|record| record.branch_pc == 0));
                    }
                    assert!(!value.contains_sym_bits(), "顶层返回不能携带变长值");
                    outputs.push((value, checkpoint(&mut solver)));
                }
                assert_eq!(outputs.len(), expected_paths, "{strategy:?}, no_smt={no_smt}, {consumer:?}");
                if no_smt {
                    assert_eq!(crate::smt::test_query_count() - query_start, 0);
                }

                // 独立求解器复核每条返回路径的守卫与结果，执行阶段仍保持零查询。
                let checking_context = Context::new(Config::new());
                let mut covered = Vec::new();
                for (value, point) in outputs {
                    let mut solver = Solver::from_checkpoint(&checking_context, point);
                    let mut feasible = false;
                    for width in widths {
                        let guard = has_width(width);
                        if solver.check_sat_with(&guard, info()).is_unsat().unwrap() {
                            continue;
                        }
                        feasible = true;
                        covered.push(width);
                        let expected = match consumer {
                            Consumer::Power => smt_i128(if width % 2 == 0 { 1 } else { -1 }),
                            Consumer::Length => smt_i128(i128::from(width)),
                            Consumer::Export => {
                                assert_eq!(length_bits(&value, &mut solver, info()).unwrap(), width as u32);
                                smtlib::bits64(0, width as u32)
                            }
                        };
                        let mismatch = And(
                            Box::new(guard),
                            Box::new(Neq(Box::new(smt_value(&value, info()).unwrap()), Box::new(expected))),
                        );
                        assert!(solver.check_sat_with(&mismatch, info()).is_unsat().unwrap());
                    }
                    assert!(feasible, "每条返回路径都须覆盖至少一个可行输入");
                }
                covered.sort_unstable();
                assert_eq!(covered, widths, "每种输入宽度都须且只须出现一次");
            }
        }
    }
}

#[test]
fn region_consumer_preserves_candidate_assertion_failure() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for strategy in strategies() {
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let mut frame = make_frame(vec![
            Instr::Decl(test_name(1802), Ty::Unit, info()),
            Instr::PrimopBinary(
                Loc::Id(test_name(1802)),
                primop::optimistic_assert,
                compare(Op::Neq, Exp::I64(32)),
                Exp::String("32".into()),
                info(),
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]);
        for i in 0..2 {
            let sym = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(900 + i), UVal::Init(Val::Symbolic(sym)));
        }
        width_candidates(&mut frame);
        let state = TaskState::new().with_execution_limits(limits(strategy));
        let outcomes = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &empty_shared_state(),
            &outcomes,
            &|_, _, result, _, mut solver, outcomes| {
                assert!(solver.check_sat(info()).is_sat().unwrap());
                outcomes.lock().unwrap().push(match result {
                    Ok((Run::Finished(Val::Bool(true)), _)) => true,
                    Err((ExecError::AssertionFailure(Some(message), _), _)) if message == "32" => false,
                    _ => panic!("意外的候选出口"),
                });
            },
        );
        let mut outcomes = outcomes.into_inner().unwrap();
        outcomes.sort_unstable();
        assert_eq!(outcomes, [false, true], "{strategy:?}");
    }
}

#[test]
fn region_consumer_uses_callee_local_last_use() {
    let mut shared = empty_shared_state();
    let callee = shared.symtab.intern("zcallee_width_consumer");
    let [width, bits, length] = [1800, 1801, 1802].map(test_name);
    // 被调函数的最后使用和汇合点在 PC 5、6，超出调用者的指令范围。
    let body = vec![
        Instr::Decl(bits, Ty::AnyBits, info()),
        Instr::Decl(length, Ty::I128, info()),
        Instr::Decl(test_name(1803), Ty::Unit, info()),
        Instr::Decl(test_name(1804), Ty::Unit, info()),
        Instr::PrimopBinary(
            Loc::Id(bits),
            primop::binary_primops()["vector_access"],
            Exp::Id(width),
            Exp::I128(0),
            info(),
        ),
        Instr::PrimopUnary(Loc::Id(length), primop::length, Exp::Id(bits), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(length), Exp::I128(32)]), info()),
        Instr::End,
    ];
    let parameter_ty = Box::leak(Box::new(Ty::Vector(Box::new(Ty::AnyBits))));
    shared.functions.insert(callee, (vec![(width, parameter_ty)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    let code = vec![
        Instr::Jump(input(2), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(RETURN), false, callee, vec![Exp::Id(width)], info()),
        Instr::End,
    ];
    let expected = paths(
        vec![
            Instr::Copy(
                Loc::Id(RETURN),
                Exp::Call(Op::And, vec![Exp::Call(Op::And, vec![input(0), input(1)]), input(2)]),
                info(),
            ),
            Instr::End,
        ],
        &shared,
        3,
        false,
    );
    for strategy in strategies() {
        let (merged, _, _) = paths_with_solver_state(
            code.clone(),
            &shared,
            3,
            limits(strategy),
            crate::memory::Memory::new(),
            |frame, solver| {
                // 这些 SMT 值没有 Sail 位向量标记，生产点因此得保留四个不同位宽的到达项。
                set_width_candidates(frame, |width| {
                    Val::Vector(vec![Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(width as u32), info()))])
                });
            },
            false,
        );
        assert_eq!(equivalent_paths(&expected, &merged, 3, true), (1, 1), "{strategy:?}");
        assert!(
            merged[0].records.iter().any(|record| {
                record.function == callee
                    && record.branch_pc == 4
                    && record.join == crate::ir::regions::RegionPoint::Instruction(6)
                    && record.parent_record.is_some()
            }),
            "不同位宽应在被调函数最后一次使用之后汇合，{strategy:?}"
        );
    }
}

#[test]
fn region_consumer_closes_widths_through_wrappers() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::region_consumer_closes_widths_through_wrappers")) {
        return;
    }
    crate::executor::stats::merge_diagnostics::configure("detail").unwrap();
    for writes_register in [false, true] {
        let mut shared = empty_shared_state();
        let outer = shared.symtab.intern("zwidth_outer_wrapper");
        let inner = shared.symtab.intern("zwidth_inner_wrapper");
        let before = shared.symtab.intern("zwidth_before");
        let after = shared.symtab.intern("zwidth_after");
        let effect = shared.symtab.intern("zwidth_effect");
        for reg in [before, after, effect] {
            shared.registers.insert(reg, Ty::Bool);
        }
        let [source, bits, forwarded, length, param] = [1800, 1801, 1802, 1803, 1804].map(test_name);
        let mut inner_body = Vec::new();
        if writes_register {
            inner_body.push(Instr::Copy(Loc::Id(effect), Exp::Bool(true), info()));
        }
        inner_body.extend([Instr::Copy(Loc::Id(RETURN), Exp::Id(param), info()), Instr::End]);
        shared
            .functions
            .insert(inner, (vec![(param, &Ty::AnyBits)], &Ty::AnyBits, Box::leak(inner_body.into_boxed_slice())));
        shared.functions.insert(
            outer,
            (
                vec![(param, &Ty::AnyBits)],
                &Ty::AnyBits,
                Box::leak(Box::new([
                    Instr::Call(Loc::Id(RETURN), false, inner, vec![Exp::Id(param)], info()),
                    Instr::End,
                ])),
            ),
        );
        let code = vec![
            Instr::Copy(Loc::Id(before), Exp::Bool(true), info()),
            Instr::Decl(bits, Ty::AnyBits, info()),
            Instr::Decl(forwarded, Ty::AnyBits, info()),
            Instr::Decl(length, Ty::I128, info()),
            Instr::PrimopBinary(
                Loc::Id(bits),
                primop::binary_primops()["vector_access"],
                Exp::Id(source),
                Exp::I128(0),
                info(),
            ),
            Instr::Call(Loc::Id(forwarded), false, outer, vec![Exp::Id(bits)], info()),
            Instr::PrimopUnary(Loc::Id(length), primop::length, Exp::Id(forwarded), info()),
            Instr::Copy(Loc::Id(after), Exp::Bool(false), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(length), Exp::I128(4)]), info()),
            Instr::End,
        ];
        let run = |strategy, merge| {
            let settings = limits(strategy).with_path_merging(merge);
            let [narrow, wide] = [1805, 1806].map(test_name);
            let mut code = code.clone();
            if !merge {
                code.splice(
                    0..0,
                    [
                        Instr::Jump(input(0), 3, info()),
                        Instr::Copy(Loc::Id(source), Exp::Id(wide), info()),
                        Instr::Goto(4),
                        Instr::Copy(Loc::Id(source), Exp::Id(narrow), info()),
                    ],
                );
            }
            paths_with_solver_state(
                code,
                &shared,
                1,
                settings,
                crate::memory::Memory::new(),
                |frame, solver| {
                    let UVal::Init(Val::Symbolic(guard)) = frame.vars()[&test_name(900)] else { unreachable!() };
                    let make = |width, solver: &mut Solver<B64>| {
                        Val::Vector(vec![Val::Symbolic(solver.declare_bitvector(width, info()))])
                    };
                    let (a, b) = (make(4, solver), make(8, solver));
                    if merge {
                        frame.vars_mut().insert(source, UVal::Init(Val::Guarded(guard, Box::new((a, b)))));
                    } else {
                        frame.vars_mut().extend([
                            (source, UVal::Init(Val::Unit)),
                            (narrow, UVal::Init(a)),
                            (wide, UVal::Init(b)),
                        ]);
                    }
                },
                false,
            )
            .0
        };
        let plain = run(MergeStrategy::Recursive, false);
        for strategy in strategies() {
            let merged = run(strategy, true);
            let expected = if writes_register {
                vec![(before, true), (effect, true), (after, false)]
            } else {
                vec![(before, true), (after, false)]
            };
            let context = Context::new(Config::new());
            for path in plain.iter().chain(&merged) {
                for input in [false, true] {
                    use smtlib::Exp::{Bool, Var};
                    let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                    solver.assert_eq(Var(Sym::from_u32(0)), Bool(input));
                    if solver.check_sat(info()).is_unsat().unwrap() {
                        continue;
                    }
                    let mut events: Vec<_> = path
                        .checkpoint
                        .trace()
                        .as_ref()
                        .unwrap()
                        .events_with_guards_rev()
                        .filter(|(_, guard)| {
                            guard.is_none_or(|guard| solver.check_sat_with(guard, info()).is_sat().unwrap())
                        })
                        .filter_map(|(event, _)| match event {
                            Event::Smt(..) | Event::Fork(..) | Event::Merge(..) => None,
                            Event::WriteReg(reg, accessors, Val::Bool(value)) if accessors.is_empty() => {
                                Some((*reg, *value))
                            }
                            other => panic!("出现额外的模型事件：{other:?}"),
                        })
                        .collect();
                    events.reverse();
                    assert_eq!(events, expected, "输入 {input}");
                }
            }
            assert!(
                merged.iter().any(|path| path.records.iter().any(|record| {
                    record.branch_pc == 4 && record.join == crate::ir::regions::RegionPoint::Instruction(7)
                })),
                "{strategy:?}"
            );
            assert_eq!(equivalent_paths(&plain, &merged, 1, true), (2, 1));
        }
    }
}

#[test]
fn continuation_contract_closes_widths_at_control_flow_join() {
    let shared = empty_shared_state();
    let [source, bits, length] = [1800, 1801, 1802].map(test_name);
    let program = vec![
        Instr::Decl(bits, Ty::AnyBits, info()),
        Instr::Decl(length, Ty::I128, info()),
        Instr::PrimopBinary(
            Loc::Id(bits),
            primop::binary_primops()["vector_access"],
            Exp::Id(source),
            Exp::I128(0),
            info(),
        ),
        Instr::Jump(input(1), 6, info()),
        Instr::PrimopUnary(Loc::Id(length), primop::length, Exp::Id(bits), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(length), Exp::I128(4), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(length), Exp::I128(4)]), info()),
        Instr::End,
    ];
    for strategy in strategies() {
        let merged = paths_with_solver_state(
            program.clone(),
            &shared,
            2,
            limits(strategy),
            crate::memory::Memory::new(),
            |frame, _| {
                let UVal::Init(Val::Symbolic(guard)) = frame.vars()[&test_name(900)] else { unreachable!() };
                let vector = |width| Val::Vector(vec![Val::Bits(B64::new(0, width))]);
                frame.vars_mut().insert(source, UVal::Init(Val::Guarded(guard, Box::new((vector(4), vector(8))))));
            },
            false,
        )
        .0;
        assert_eq!(merged.len(), 1);
        assert!(merged[0]
            .records
            .iter()
            .any(|r| r.branch_pc == 2 && r.join == crate::ir::regions::RegionPoint::Instruction(7)));
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let inputs = [0, 1].map(|_| solver.declare_const(smtlib::Ty::Bool, info()));
        let (coverage, actual) = import(&merged[0], &inputs, &mut solver);
        let [narrow, skip] = inputs.map(smtlib::Exp::Var);
        let expected = smtlib::Exp::Or(Box::new(narrow), Box::new(skip));
        assert!(solver.check_sat_with(&smtlib::Exp::Not(Box::new(coverage)), info()).is_unsat().unwrap());
        assert!(solver
            .check_sat_with(&smtlib::Exp::Neq(Box::new(actual), Box::new(expected)), info())
            .is_unsat()
            .unwrap());
    }
}

#[test]
fn continuation_contract_remembers_width_in_scalar_branch_inputs() {
    let shared = empty_shared_state();
    let [source, bits, length, narrow, selected] = [1800, 1801, 1802, 1803, 1804].map(test_name);
    let at_four = || Exp::Call(Op::Eq, vec![Exp::Id(length), Exp::I128(4)]);
    let measure = |slot| Instr::PrimopUnary(Loc::Id(length), primop::length, Exp::Id(slot), info());
    let program = vec![
        Instr::Decl(bits, Ty::AnyBits, info()),
        Instr::Decl(length, Ty::I128, info()),
        Instr::Decl(narrow, Ty::Bool, info()),
        Instr::Decl(selected, Ty::AnyBits, info()),
        Instr::PrimopBinary(
            Loc::Id(bits),
            primop::binary_primops()["vector_access"],
            Exp::Id(source),
            Exp::I128(0),
            info(),
        ),
        measure(bits),
        Instr::Copy(Loc::Id(narrow), at_four(), info()),
        Instr::Jump(Exp::Id(narrow), 11, info()),
        measure(bits),
        Instr::Copy(Loc::Id(selected), Exp::Bits(B64::new(0, 8)), info()),
        Instr::Goto(12),
        Instr::Copy(Loc::Id(selected), Exp::Bits(B64::new(0, 4)), info()),
        measure(selected),
        Instr::Copy(Loc::Id(RETURN), at_four(), info()),
        Instr::End,
    ];
    for strategy in strategies() {
        let merged =
            paths_with_state(program.clone(), &shared, 1, limits(strategy), crate::memory::Memory::new(), |frame| {
                let UVal::Init(Val::Symbolic(guard)) = frame.vars()[&test_name(900)] else { unreachable!() };
                let vector = |width| Val::Vector(vec![Val::Bits(B64::new(0, width))]);
                frame.vars_mut().insert(source, UVal::Init(Val::Guarded(guard, Box::new((vector(4), vector(8))))));
            });
        let [path] = merged.as_slice() else { panic!("两种位宽应在定宽消费后汇合") };
        assert!(path
            .records
            .iter()
            .any(|r| r.branch_pc == 4 && r.join == crate::ir::regions::RegionPoint::Instruction(13)));
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        use smtlib::Exp::{Neq, Not, Var};
        let input = solver.declare_const(smtlib::Ty::Bool, info());
        let (coverage, actual) = import(path, &[input], &mut solver);
        assert!(solver.check_sat_with(&Not(Box::new(coverage)), info()).is_unsat().unwrap());
        assert!(solver.check_sat_with(&Neq(Box::new(actual), Box::new(Var(input))), info()).is_unsat().unwrap());
    }
}

#[test]
fn region_consumer_carries_four_widths_across_return() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::region_consumer_carries_four_widths_across_return")) {
        return;
    }

    let mut shared = empty_shared_state();
    let producer = shared.symtab.intern("zwidth_producer");
    let wrapper = shared.symtab.intern("zwidth_return_wrapper");
    let caller = shared.symtab.intern("zwidth_return_caller");
    let [source, bits, length] = [1800, 1801, 1802].map(test_name);
    let source_ty = Box::leak(Box::new(Ty::Vector(Box::new(Ty::AnyBits))));
    shared.functions.insert(
        producer,
        (
            vec![(source, source_ty)],
            &Ty::AnyBits,
            Box::leak(Box::new([
                Instr::PrimopBinary(
                    Loc::Id(RETURN),
                    primop::binary_primops()["vector_access"],
                    Exp::Id(source),
                    Exp::I128(0),
                    info(),
                ),
                Instr::End,
            ])),
        ),
    );
    shared.functions.insert(
        wrapper,
        (
            vec![(source, source_ty)],
            &Ty::AnyBits,
            Box::leak(Box::new([
                Instr::Call(Loc::Id(RETURN), false, producer, vec![Exp::Id(source)], info()),
                Instr::End,
            ])),
        ),
    );
    shared.functions.insert(
        caller,
        (
            vec![(source, source_ty)],
            &Ty::Bool,
            Box::leak(Box::new([
                Instr::Decl(bits, Ty::AnyBits, info()),
                Instr::Decl(length, Ty::I128, info()),
                Instr::Call(Loc::Id(bits), false, wrapper, vec![Exp::Id(source)], info()),
                Instr::PrimopUnary(Loc::Id(length), primop::length, Exp::Id(bits), info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(length), Exp::I128(32)]), info()),
                Instr::End,
            ])),
        ),
    );
    let expected = paths(
        vec![Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::And, vec![input(0), input(1)]), info()), Instr::End],
        &shared,
        2,
        false,
    );
    for strategy in strategies() {
        let (merged, _, _) = paths_with_solver_state(
            vec![Instr::Call(Loc::Id(RETURN), false, caller, vec![Exp::Id(source)], info()), Instr::End],
            &shared,
            2,
            limits(strategy),
            crate::memory::Memory::new(),
            |frame, _| set_width_candidates(frame, |width| Val::Vector(vec![Val::Bits(B64::new(0, width as u32))])),
            false,
        );
        assert_eq!(equivalent_paths(&expected, &merged, 2, true), (1, 1), "{strategy:?}");
        assert!(
            merged[0].records.iter().any(|record| {
                record.function == caller
                    && record.branch_pc == 2
                    && record.join == crate::ir::regions::RegionPoint::Instruction(4)
            }),
            "四种位宽应穿过两个返回边界，{strategy:?}"
        );
    }
}

#[test]
fn region_sym_bits_concretizes_at_boundaries() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::region_sym_bits_concretizes_at_boundaries")) {
        return;
    }
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zsym_bits_reg");
    shared.registers.insert(reg, Ty::Bits(8));
    let [source, result] = [1800, 1801].map(test_name);
    let observe = shared.symtab.intern("zaudit_observe");
    shared.externs.insert(observe, (&[Ty::AnyBits], &Ty::Unit, "audit_observe"));
    let function = shared.symtab.intern("zaudit_function");
    shared.functions.insert(function, (Vec::new(), &Ty::Unit, &[]));
    let make = |symbol, solver: &mut Solver<B64>, wide| {
        let len = solver.define_const(
            smtlib::Exp::Ite(
                Box::new(smtlib::Exp::Var(symbol)),
                Box::new(crate::primop_util::smt_i128(8)),
                Box::new(crate::primop_util::smt_i128(wide)),
            ),
            info(),
        );
        let data = solver.define_bitvector(smtlib::bits64(0x55, 16), info());
        UVal::Init(Val::SymBits { data, len, cap: 16 })
    };
    let run = |instrs, wide| {
        paths_with_solver_state(
            instrs,
            &shared,
            1,
            limits(MergeStrategy::Recursive).with_path_merging(false),
            crate::memory::Memory::new(),
            |frame, solver| {
                let UVal::Init(Val::Symbolic(symbol)) = frame.vars()[&test_name(900)] else { unreachable!() };
                frame.vars_mut().insert(source, make(symbol, solver, wide));
                frame.vars_mut().insert(result, UVal::Init(Val::Unit));
            },
            false,
        )
        .0
    };

    let paths = run(
        vec![
            Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["string_of_bits"], Exp::Id(source), info()),
            Instr::End,
        ],
        16,
    );
    assert_eq!(paths.len(), 1);
    assert!(matches!(paths[0].value, Val::FormattedString(crate::ir::TextFormat::Bits, _, _, Some(_))));

    let paths = run(
        vec![
            Instr::Copy(Loc::Id(reg), Exp::Id(source), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::End,
        ],
        8,
    );
    assert_eq!(paths.len(), 1);
    assert!(paths[0]
        .events
        .iter()
        .any(|event| matches!(event, Event::WriteReg(name, _, Val::Symbolic(_)) if *name == reg)));
    assert!(matches!(paths[0].value, Val::Symbolic(_)));

    let paths = run(
        vec![
            Instr::Monomorphize(source, Ty::AnyBits, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(source), info()),
            Instr::End,
        ],
        16,
    );
    assert_eq!(paths.len(), 2);
    assert!(paths.iter().all(|path| matches!(path.value, Val::Bits(_))));

    let paths = run(vec![Instr::Copy(Loc::Id(RETURN), Exp::Id(source), info()), Instr::End], 16);
    assert_eq!(paths.len(), 2);
    assert!(paths.iter().all(|path| matches!(path.value, Val::Symbolic(_))));

    for (special, observed, primitive) in [(ABSTRACT_PRIMOP, observe, true), (ABSTRACT_CALL, function, false)] {
        let paths = run(
            vec![
                Instr::Call(Loc::Id(RETURN), false, special, vec![Exp::Id(source), Exp::Ref(observed)], info()),
                Instr::End,
            ],
            16,
        );
        assert_eq!(paths.len(), 2);
        let mut widths = Vec::new();
        for path in paths {
            let context = Context::new(Config::new());
            let solver = Solver::from_checkpoint(&context, path.checkpoint);
            let args = path
                .events
                .iter()
                .filter_map(|event| match event {
                    Event::Abstract { name, primitive: actual, args, return_value: Val::Unit } => {
                        assert_eq!((*name, *actual), (observed, primitive));
                        Some(args.as_slice())
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(args.len(), 1, "重试后只发布一次抽象事件");
            let [Val::Symbolic(data)] = args[0] else {
                panic!("抽象实参必须保留定长符号数据");
            };
            widths.push(solver.length(*data).unwrap());
        }
        widths.sort_unstable();
        assert_eq!(widths, [8, 16]);
    }

    let width = test_name(1802);
    let paths = run(
        vec![
            Instr::Decl(width, Ty::I128, info()),
            Instr::PrimopUnary(Loc::Id(width), primop::length, Exp::Id(source), info()),
            Instr::PrimopUnary(Loc::Id(reg), primop::unary_primops()["ones"], Exp::Id(width), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::End,
        ],
        16,
    );
    assert_eq!(paths.len(), 2);
    for path in paths {
        let writes = path
            .events
            .iter()
            .filter_map(|event| match event {
                Event::WriteReg(name, _, value) if *name == reg => Some(value),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(writes, [&path.value], "直接赋给寄存器的原语结果只应写入一次");
        assert!(!path.value.contains_sym_bits());
    }

    let resets = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let count = Arc::clone(&resets);
    let reset: Reset<B64> = Arc::new(move |_, _, solver| {
        count.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let symbol = solver.declare_const(smtlib::Ty::Bool, info());
        let UVal::Init(value) = make(symbol, solver, 16) else { unreachable!() };
        Ok(value)
    });
    let paths = run(
        vec![
            Instr::PrimopReset(Loc::Id(reg), reset, primop::Effect::Pure, None, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::End,
        ],
        16,
    );
    assert_eq!(paths.len(), 2);
    assert_eq!(resets.load(std::sync::atomic::Ordering::Relaxed), 1, "重试写入时不能再次执行回调");

    let [selected_ctor, other_ctor] = [1803, 1804].map(test_name);
    let (paths, _, _) = paths_with_solver_state(
        vec![
            Instr::Call(Loc::Id(RETURN), false, ABSTRACT_PRIMOP, vec![Exp::Id(source), Exp::Ref(observe)], info()),
            Instr::End,
        ],
        &shared,
        1,
        limits(MergeStrategy::Recursive).with_path_merging(false),
        crate::memory::Memory::new(),
        |frame, solver| {
            let UVal::Init(Val::Symbolic(symbol)) = frame.vars()[&test_name(900)] else { unreachable!() };
            let tag = solver.define_const(
                smtlib::Exp::Ite(
                    Box::new(smtlib::Exp::Var(symbol)),
                    Box::new(selected_ctor.to_smt()),
                    Box::new(other_ctor.to_smt()),
                ),
                info(),
            );
            // 未选中载荷时长度为负，不能对该输入应用载荷里的长度约束。
            let UVal::Init(payload) = make(symbol, solver, -1) else { unreachable!() };
            frame.vars_mut().insert(
                source,
                UVal::Init(Val::SymbolicCtor(
                    tag,
                    [(selected_ctor, payload), (other_ctor, Val::Unit)].into_iter().collect(),
                )),
            );
        },
        false,
    );
    assert_eq!(paths.len(), 2, "不活动的载荷不能裁剪另一构造子所在路径");
    for path in paths {
        assert!(path.events.iter().any(|event| matches!(event,
            Event::Abstract { name, args, .. } if *name == observe && !args.iter().any(Val::contains_sym_bits)
        )));
    }

    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut frame =
        make_frame(vec![Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Id(source)], info()), Instr::End]);
    let symbol = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(source, make(symbol, &mut solver, 16));
    let mut stop = StopConditions::new();
    stop.add(function, None, StopAction::Abstract);
    let state = TaskState::new();
    let mut task = frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver));
    task.set_stop_conditions(&stop);
    let widths = Mutex::new(Vec::new());
    start_single(task, &shared, &widths, &|_, _, result, _, solver, widths| {
        assert!(matches!(result, Ok((Run::Finished(Val::Poison), _))));
        let events = solver.trace().to_vec();
        let widths_in_trace = events
            .iter()
            .filter_map(|event| match event {
                Event::Abstract { name, args, primitive: false, return_value: Val::Poison } if *name == function => {
                    let [Val::Symbolic(data)] = args.as_slice() else {
                        panic!("停止点必须发布定长实参");
                    };
                    solver.length(*data)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(widths_in_trace.len(), 1);
        widths.lock().unwrap().extend(widths_in_trace);
    });
    let mut widths = widths.into_inner().unwrap();
    widths.sort_unstable();
    assert_eq!(widths, [8, 16]);

    let write = primop::memory::variadic_primops::<B64>()["write_mem"];
    let paths = run(
        vec![
            Instr::PrimopVariadic(
                Loc::Id(result),
                write,
                vec![Exp::Unit, Exp::Unit, Exp::Bits(B64::new(0x2000, 64)), Exp::Unit, Exp::Id(source)],
                info(),
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(result), info()),
            Instr::End,
        ],
        16,
    );
    let mut sizes: Vec<_> = paths
        .iter()
        .flat_map(|path| &path.events)
        .filter_map(|event| if let Event::WriteMem { bytes, .. } = event { Some(*bytes) } else { None })
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes, [1, 2]);

    let bytes = width;
    let length = Instr::PrimopUnary(Loc::Id(bytes), primop::length, Exp::Id(source), info());
    let read = primop::memory::variadic_primops::<B64>()["read_mem"];
    let paths = run(
        vec![
            Instr::Decl(bytes, Ty::I128, info()),
            length.clone(),
            Instr::PrimopVariadic(
                Loc::Id(RETURN),
                read,
                vec![Exp::Unit, Exp::Unit, Exp::Bits(B64::new(0x2000, 64)), Exp::Id(bytes)],
                info(),
            ),
            Instr::End,
        ],
        16,
    );
    let mut sizes: Vec<_> = paths
        .iter()
        .flat_map(|path| &path.events)
        .filter_map(|event| if let Event::ReadMem { bytes, .. } = event { Some(*bytes) } else { None })
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes, [8, 16]);

    let paths = run(
        vec![
            Instr::Decl(bytes, Ty::I128, info()),
            length,
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::binary_primops()["vector_init"],
                Exp::Id(bytes),
                Exp::Unit,
                info(),
            ),
            Instr::End,
        ],
        16,
    );
    let mut sizes: Vec<_> = paths
        .iter()
        .map(|path| {
            let Val::Vector(values) = &path.value else { panic!("宿主分配必须返回向量") };
            values.len()
        })
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes, [8, 16]);
}

#[test]
fn overlay_vector_materializes_in_events_cache_and_return() {
    let mut shared = empty_shared_state();
    let ty = Ty::FixedVector(4, Box::new(Ty::I64));
    let reg = shared.symtab.intern("zslots");
    shared.registers.insert(reg, ty.clone());
    let observe = shared.symtab.intern("zobserve_slots");
    shared.externs.insert(observe, (Box::leak(Box::new([ty])), &Ty::Unit, "observe_slots"));
    let [source, index, result] = [1810, 1811, 1812].map(test_name);
    let (paths, _, _) = paths_with_solver_state(
        vec![
            Instr::PrimopVariadic(
                Loc::Id(source),
                primop::vector_update,
                vec![Exp::Id(source), Exp::Id(index), Exp::I64(7)],
                info(),
            ),
            Instr::Call(Loc::Id(result), false, ABSTRACT_PRIMOP, vec![Exp::Id(source), Exp::Ref(observe)], info()),
            Instr::Copy(Loc::Id(reg), Exp::Id(source), info()),
            Instr::Copy(Loc::Id(source), Exp::Id(reg), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::End,
        ],
        &shared,
        0,
        ExecutionLimits::default().with_path_merging(false),
        crate::memory::Memory::new(),
        |frame, solver| {
            let narrow = solver.declare_const(smtlib::Ty::BitVec(2), info());
            let wide = solver.define_const(smtlib::Exp::ZeroExtend(62, Box::new(smtlib::Exp::Var(narrow))), info());
            frame.vars_mut().insert(source, UVal::Init(Val::Vector(vec![Val::I64(0); 4])));
            frame.vars_mut().insert(index, UVal::Init(Val::Symbolic(wide)));
            frame.vars_mut().insert(result, UVal::Init(Val::Unit));
        },
        false,
    );
    assert_eq!(paths.len(), 1);
    let path = &paths[0];
    assert!(matches!(&path.value, Val::Vector(v) if v.len() == 4));
    let mut exits = [false; 3];
    for event in &path.events {
        let (slot, value) = match event {
            Event::Abstract { name, args, .. } if *name == observe => (0, &args[0]),
            Event::WriteReg(name, _, value) if *name == reg => (1, value),
            Event::ReadReg(name, _, value) if *name == reg => (2, value),
            _ => continue,
        };
        assert!(matches!(value, Val::Vector(v) if v.len() == 4));
        if slot > 0 {
            assert_eq!(value, &path.value, "同次寄存器写入和随后的读取必须共享展开结果");
        }
        let cached = path_cache::event::Event::from(event.clone());
        let bytes = bincode::serialize(&cached).unwrap();
        let restored: path_cache::event::Event<B64> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(format!("{:?}", Event::from(restored)), format!("{event:?}"));
        exits[slot] = true;
    }
    assert_eq!(exits, [true; 3]);
}

#[test]
fn region_consumer_loop_jump_retries_under_parent_guard() {
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        let callee = shared.symtab.intern("zconsumer_loop");
        let selector_slot = test_name(1891);
        let body = vec![
            Instr::Decl(selector_slot, Ty::Bool, info()),
            Instr::PrimopReset(
                Loc::Id(selector_slot),
                Arc::new(|_, _, _| Ok(Val::Guarded(Sym::from_u32(1), Box::new((Val::Bool(true), Val::Bool(false)))))),
                primop::Effect::Pure,
                None,
                info(),
            ),
            Instr::Jump(Exp::Call(Op::Not, vec![Exp::Id(selector_slot)]), 5, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
            Instr::Copy(Loc::Id(selector_slot), Exp::Bool(true), info()),
            Instr::Goto(2),
        ];
        shared.functions.insert(callee, (Vec::new(), &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let code = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Call(Loc::Id(RETURN), false, callee, Vec::new(), info()),
            Instr::End,
        ];
        let expected = paths(vec![Instr::Copy(Loc::Id(RETURN), input(0), info()), Instr::End], &shared, 2, false);
        for strategy in strategies() {
            let result =
                paths_with_state(code.clone(), &shared, 2, limits(strategy), crate::memory::Memory::new(), |_| ());
            assert_eq!(equivalent_paths(&expected, &result, 2, true), (1, 1), "{strategy:?}");
            assert!(result[0].records.iter().any(|record| record.branch_pc == 0 && record.function == TOP_LEVEL_LET));
        }
    });
}
