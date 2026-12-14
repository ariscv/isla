use super::loop_segment_tests::{equivalent_scalar_paths, scan_paths_with_limits};
use super::*;

#[test]
fn loop_early_return_shares_the_tail_of_each_iteration() {
    let shared = empty_shared_state();
    let [index, choices, active, value, marker] = [1800, 1801, 1802, 1803, 1804].map(test_name);
    let visits = Arc::new(AtomicUsize::new(0));
    let count = visits.clone();
    let program = vec![
        Instr::Init(index, Ty::I128, Exp::I128(0), info()),
        Instr::Init(value, Ty::Bool, Exp::Bool(false), info()),
        Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(index), Exp::I128(4)]), 13, info()),
        Instr::PrimopBinary(
            Loc::Id(active),
            primop::binary_primops()["vector_access"],
            Exp::Id(choices),
            Exp::Id(index),
            info(),
        ),
        Instr::Jump(Exp::Id(active), 6, info()),
        Instr::Goto(8),
        Instr::Jump(input(4), 11, info()),
        Instr::Copy(Loc::Id(value), Exp::Bool(true), info()),
        Instr::PrimopReset(
            Loc::Id(marker),
            Arc::new(move |_, _, _| {
                count.fetch_add(1, Ordering::Relaxed);
                Ok(Val::Unit)
            }),
            primop::Effect::Pure,
            None,
            info(),
        ),
        Instr::PrimopBinary(Loc::Id(index), primop::binary_primops()["add_int"], Exp::Id(index), Exp::I128(1), info()),
        Instr::Goto(2),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(14),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(value), info()),
        Instr::End,
    ];
    let run = |merge| {
        super::loop_segment_tests::segment_paths(
            program.clone(),
            &shared,
            5,
            ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |frame| {
                let values = (900..904)
                    .map(|slot| match &frame.vars()[&test_name(slot)] {
                        UVal::Init(value) => value.clone(),
                        _ => panic!("循环条件必须已初始化"),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(active, UVal::Uninit(&Ty::Bool));
                frame.vars_mut().insert(marker, UVal::Uninit(&Ty::Unit));
            },
        )
    };
    let ordinary = run(false);
    visits.store(0, Ordering::Relaxed);
    let merged = run(true);
    assert_eq!(equivalent_paths(&ordinary, &merged, 5, true), (20, 1));
    assert_eq!(visits.load(Ordering::Relaxed), 4);
}

#[test]
fn scan_certifies_the_whole_exit_instead_of_each_iteration() {
    let shared = empty_shared_state();
    let [index, end, offset, choices, hit] = [1800, 1801, 1802, 1803, 1804].map(test_name);
    let program = vec![
        Instr::Init(index, Ty::I64, Exp::I64(0), info()),
        Instr::Init(end, Ty::I64, Exp::I64(7), info()),
        Instr::Jump(Exp::Call(Op::Gt, vec![Exp::Id(index), Exp::Id(end)]), 10, info()),
        Instr::PrimopUnary(Loc::Id(offset), primop::unary_primops()["%i64->%i"], Exp::Id(index), info()),
        Instr::PrimopBinary(
            Loc::Id(hit),
            primop::binary_primops()["vector_access"],
            Exp::Id(choices),
            Exp::Id(offset),
            info(),
        ),
        Instr::Jump(Exp::Id(hit), 8, info()),
        Instr::Copy(Loc::Id(index), Exp::Call(Op::Add, vec![Exp::Id(index), Exp::I64(1)]), info()),
        Instr::Goto(2),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(offset), info()),
        Instr::Goto(11),
        Instr::Copy(Loc::Id(RETURN), Exp::I128(8), info()),
        Instr::End,
    ];
    let run = |merge| {
        super::loop_segment_tests::segment_paths(
            program.clone(),
            &shared,
            8,
            ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |frame| {
                let values = (900..908)
                    .map(|i| match &frame.vars()[&test_name(i)] {
                        UVal::Init(v) => v.clone(),
                        _ => panic!("扫描输入必须已初始化"),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(offset, UVal::Uninit(&Ty::I128));
                frame.vars_mut().insert(hit, UVal::Uninit(&Ty::Bool));
            },
        )
    };
    let off = run(false);
    assert_eq!(off.len(), 9);
    let before = crate::smt::test_query_count();
    let on = run(true);
    let checks = crate::smt::test_query_count() - before;
    assert_eq!(on.len(), 1);
    equivalent_scalar_paths(&off, &on, 8);
    assert_eq!(checks, 1, "八轮扫描的完整执行和结果采集只需一次原生查询");
}

#[test]
fn pure_early_return_keeps_the_loop_read_outside_its_guard() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zscan_state");
    shared.registers.insert(reg, Ty::Bool);
    let [index, end, value] = [1800, 1801, 1802].map(test_name);
    let hit = SourceLoc::unknown_unique(71);
    let outcome = SourceLoc::unknown_unique(72);
    let program = vec![
        Instr::Init(index, Ty::I64, Exp::I64(0), info()),
        Instr::Init(end, Ty::I64, Exp::I64(1), info()),
        Instr::Jump(Exp::Call(Op::Gt, vec![Exp::Id(index), Exp::Id(end)]), 12, info()),
        Instr::Copy(Loc::Id(value), Exp::Id(reg), info()),
        Instr::Jump(input(0), 7, hit),
        Instr::Copy(Loc::Id(index), Exp::Call(Op::Add, vec![Exp::Id(index), Exp::I64(1)]), info()),
        Instr::Goto(2),
        Instr::Jump(input(1), 10, outcome),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(13),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(value), info()),
        Instr::Goto(13),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let run = |merge| {
        super::loop_segment_tests::segment_paths(
            program.clone(),
            &shared,
            2,
            ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |frame| {
                frame.regs_mut().assign(reg, Val::Bool(true), &shared);
                frame.vars_mut().insert(value, UVal::Uninit(&Ty::Bool));
            },
        )
    };
    let off = run(false);
    let (on, observed) = crate::smt::test_queries::with_observed_branches(None, || run(true));
    equivalent_paths(&off, &on, 2, true);
    assert_eq!(on.len(), 1);
    assert_eq!(on[0].events.iter().filter(|e| matches!(e, Event::ReadReg(name, _, _) if *name == reg)).count(), 2);
    assert_eq!(observed.queried.iter().filter(|&&loc| loc == outcome).count(), 0);
}

#[test]
fn counted_scan_discards_a_read_before_a_contradictory_exit() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zdead_scan_read");
    shared.registers.insert(reg, Ty::Bool);
    let [index, end, unit] = [1800, 1801, 1802].map(test_name);
    let program = vec![
        Instr::Init(index, Ty::I64, Exp::I64(0), info()),
        Instr::Init(end, Ty::I64, Exp::I64(2), info()),
        Instr::Jump(Exp::Call(Op::Gt, vec![Exp::Id(index), Exp::Id(end)]), 9, info()),
        Instr::Jump(input(0), 6, info()),
        Instr::Copy(Loc::Id(index), Exp::Call(Op::Add, vec![Exp::Id(index), Exp::I64(1)]), info()),
        Instr::Goto(2),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
        Instr::PrimopBinary(
            Loc::Id(unit),
            primop::binary_primops()["optimistic_assert"],
            input(0).bool_not(),
            Exp::String("命中臂不可达".into()),
            info(),
        ),
        Instr::Goto(10),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    let run = |merge| {
        super::loop_segment_tests::segment_paths(
            program.clone(),
            &shared,
            1,
            ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |frame| {
                frame.vars_mut().insert(unit, UVal::Init(Val::Unit));
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_paths(&off, &on, 1, false);
    assert_eq!(on.len(), 1);
    assert_eq!(on[0].events.iter().filter(|e| matches!(e, Event::ReadReg(name, _, _) if *name == reg)).count(), 0);
    assert!(on[0].registers.get_last_if_initialized(reg).is_none());
}

#[test]
fn region_loop_exit_keeps_register_writes_across_rounds() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zloop_exit_state");
    shared.registers.insert(register, Ty::I128);
    let limits = ExecutionOptions::default();
    let off = scan_paths_with_limits(&shared, 8, Some(register), limits.clone());
    assert_eq!(off.len(), 9);
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let mut on_limits = limits.clone().with_path_merging(true);
        on_limits.path_merge.merge_strategy = strategy;
        let on = scan_paths_with_limits(&shared, 8, Some(register), on_limits);
        assert_eq!(on.len(), 1, "同一循环的各轮返回必须到达同一出口");
        equivalent_scalar_paths(&off, &on, 8);
        equivalent_register_paths(&off, &on, 8);
    }
}

#[test]
fn region_loop_exit_merges_early_returns_and_memory_reads() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::region_loop_exit_merges_early_returns_and_memory_reads"))
    {
        return;
    }
    use super::loop_segment_tests::segment_paths;

    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let [a, b, pick_a, pick_b] = [1881, 1882, 1883, 1884].map(test_name);
    let program = early_return_program(a, b, pick_a, pick_b);
    let memory = early_return_memory();
    let run = |merge, strategy| {
        let mut limits = ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true);
        limits.path_merge.merge_strategy = strategy;
        segment_paths(program.clone(), &shared, 4, limits, memory.clone(), |frame| {
            let input_value = |index: u32| match frame.vars()[&test_name(900 + index)] {
                UVal::Init(ref value) => value.clone(),
                _ => panic!("输入须初始化"),
            };
            let left = vec![input_value(0), input_value(2)];
            let right = vec![input_value(1), input_value(3)];
            frame.vars_mut().insert(a, UVal::Init(Val::Vector(left)));
            frame.vars_mut().insert(b, UVal::Init(Val::Vector(right)));
            for slot in [pick_a, pick_b] {
                frame.vars_mut().insert(slot, UVal::Uninit(&Ty::Bool));
            }
        })
    };
    let off = run(false, crate::config::MergeStrategy::Recursive);
    assert_eq!(off.len(), 5);
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        shared.execution_stats.reset();
        let on = run(true, strategy);
        assert_eq!(on.len(), 1);
        equivalent_scalar_paths(&off, &on, 4);
        assert!(on.iter().any(|path| path.records.iter().any(|record| {
            record.join == crate::ir::regions::RegionPoint::Instruction(28) && !record.memory_reads.is_empty()
        })));
    }
}

// 同轮两个仍能提前退出的分支，使循环不得在第一次回边直接折叠。
fn early_return_program(a: Name, b: Name, pick_a: Name, pick_b: Name) -> Vec<Instr<Name, B64>> {
    let counter = test_name(1880);
    let var = |name| Exp::Id(name);
    let copy = |id, value| Instr::Copy(Loc::Id(id), value, info());
    let at = |dest, choices| {
        Instr::PrimopBinary(
            Loc::Id(dest),
            primop::binary_primops()["vector_access"],
            var(choices),
            var(counter),
            info(),
        )
    };
    let mut program = vec![
        Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
        Instr::Jump(Exp::Call(Op::Eq, vec![var(counter), Exp::I128(2)]), 22, info()),
    ];
    program.extend([Instr::Decl(pick_a, Ty::Bool, info()), Instr::Decl(pick_b, Ty::Bool, info())]);
    let read = test_name(1886);
    program.push(copy(pick_a, Exp::Bool(false)));
    program.push(Instr::Decl(read, Ty::Bits(8), info()));
    program.push(Instr::PrimopVariadic(
        Loc::Id(read),
        primop::variadic_primops()["platform_read_mem"],
        vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1000, 64)), Exp::I128(1)],
        info(),
    ));
    program.extend((0..7).map(|_| copy(pick_a, Exp::Bool(false))));
    program.extend([
        at(pick_a, a), // 14
        Instr::Jump(var(pick_a), 24, info()),
        at(pick_b, b),
        Instr::Jump(var(pick_b), 26, info()),
        Instr::PrimopBinary(Loc::Id(counter), primop::binary_primops()["add_int"], var(counter), Exp::I128(1), info()),
        Instr::Goto(1),
        Instr::Arbitrary,
        Instr::Arbitrary,
        copy(RETURN, Exp::I128(2)), // 22
        Instr::Goto(28),
        copy(RETURN, Exp::I128(0)),
        Instr::Goto(28),
        copy(RETURN, Exp::I128(1)),
        Instr::Goto(28),
        Instr::End,
    ]);
    program
}

fn early_return_memory() -> crate::memory::Memory<B64> {
    let mut memory = crate::memory::Memory::new();
    memory.add_concrete_region(0x1000..0x1002, HashMap::from([(0x1000, 7), (0x1001, 0)]));
    memory
}

#[test]
fn region_loop_exit_nested_merges_returns_and_preserves_memory_events() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::region_loop_exit_nested_merges_returns_and_preserves_memory_events"
    )) {
        return;
    }
    use super::loop_segment_tests::{equivalent_scalar_paths_for_inputs, segment_paths_with_solver};
    let [a, b, pick_a, pick_b, ignored, wrote] = [1881, 1882, 1883, 1884, 1885, 1887].map(test_name);
    for depth in [3, 4] {
        let mut shared = empty_shared_state();
        let loop_code = early_return_program(a, b, pick_a, pick_b);
        let memory = crate::memory::Memory::new();
        let loop_fn = shared.symtab.intern("znested_early_return_loop");
        let vector_ty: &'static Ty<Name> = Box::leak(Box::new(Ty::FixedVector(2, Box::new(Ty::Bool))));
        let inputs = (0..depth - 1).map(|index| test_name(1890 + index as u32)).collect::<Vec<_>>();
        let args = [a, b].into_iter().map(Exp::Id).chain(inputs.iter().copied().map(Exp::Id)).collect::<Vec<_>>();
        let params = [(a, &*vector_ty), (b, &*vector_ty)]
            .into_iter()
            .chain(inputs.iter().map(|&name| (name, &Ty::Bool)))
            .collect::<Vec<_>>();
        shared.functions.insert(loop_fn, (params.clone(), &Ty::I128, Box::leak(loop_code.into_boxed_slice())));
        let wrapper = |callee, condition, index, fail| {
            let mut code = vec![
                Instr::Jump(condition, 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::I128(-1 - index as i128), info()),
                Instr::Goto(0),
            ];
            if index == 0 {
                // 父层写入 RAM，内层逐轮读取。
                code.extend([
                    Instr::Decl(wrote, Ty::Bool, info()),
                    Instr::PrimopVariadic(
                        Loc::Id(wrote),
                        primop::variadic_primops()["platform_write_mem"],
                        vec![
                            Exp::Unit,
                            Exp::I128(64),
                            Exp::Bits(B64::new(0x1001, 64)),
                            Exp::I128(1),
                            Exp::Bits(B64::new(9, 8)),
                        ],
                        info(),
                    ),
                ]);
            }
            code.push(Instr::Call(Loc::Id(RETURN), false, callee, args.clone(), info()));
            if fail {
                code.extend([
                    Instr::Decl(ignored, Ty::Unit, info()),
                    Instr::PrimopReset(
                        Loc::Id(ignored),
                        Arc::new(|_, _, solver| {
                            if solver.transaction_depth() > 0 {
                                Err(ExecError::Unimplemented)
                            } else {
                                Ok(Val::Unit)
                            }
                        }),
                        primop::Effect::Pure,
                        None,
                        info(),
                    ),
                ]);
            }
            code[2] = Instr::Goto(code.len());
            code.push(Instr::End);
            code
        };
        let mut inner = loop_fn;
        for (index, &input) in inputs.iter().enumerate().skip(1).rev() {
            let name = shared.symtab.intern(
                ["znested_early_return_root", "znested_early_return_first", "znested_early_return_second"][index],
            );
            let code = wrapper(inner, Exp::Id(input), index, false);
            shared.functions.insert(name, (params.clone(), &Ty::I128, Box::leak(code.into_boxed_slice())));
            inner = name;
        }
        let run = |merge, strategy, fail| {
            let mut limits = ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true);
            limits.path_merge.merge_strategy = strategy;
            let program = wrapper(inner, Exp::Id(inputs[0]), 0, fail);
            segment_paths_with_solver(
                program,
                &shared,
                4 + inputs.len(),
                limits,
                memory.clone(),
                |frame, solver| {
                    crate::memory::install_seq_memory(frame.memory_mut(), 64, solver, false);
                    let input = |i| {
                        let UVal::Init(value) = &frame.vars()[&test_name(900 + i)] else { unreachable!() };
                        value.clone()
                    };
                    let left = Val::Vector(vec![input(0), input(2)]);
                    let right = Val::Vector(vec![input(1), input(3)]);
                    let guards = inputs
                        .iter()
                        .enumerate()
                        .map(|(index, &name)| (name, input(4 + index as u32)))
                        .collect::<Vec<_>>();
                    for (name, value) in [(a, left), (b, right)].into_iter().chain(guards) {
                        frame.vars_mut().insert(name, UVal::Init(value));
                    }
                },
                |_, _| {},
            )
        };
        use crate::config::MergeStrategy::{Flat, Recursive};
        let plain = run(false, Recursive, false);
        assert_eq!(plain.len(), 5 + inputs.len());
        let check_returns = |paths: &[Path]| {
            // 初始 RAM 数组和布尔选择位同属所有路径共享的输入。
            use smtlib::Ty::{Array, BitVec, Bool};
            let ram = Array(Box::new(BitVec(61)), Box::new(BitVec(64)));
            equivalent_scalar_paths_for_inputs(&plain, paths, std::iter::repeat_n(Bool, 4 + inputs.len()).chain([ram]));
        };
        for strategy in [Recursive, Flat] {
            stats::merge_diagnostics::configure("summary").unwrap();
            let merged = run(true, strategy, false);
            check_returns(&merged);
            assert_eq!(
                merged.len(),
                1,
                "{depth} 层 {strategy:?}：父层必须汇合各轮真实出口，实际 {}",
                stats::merge_timing::summary_for_test()["outcomes"],
            );
            assert!(merged[0]
                .records
                .iter()
                .any(|record| record.function == TOP_LEVEL_LET && record.outcome == RegionRecordOutcome::Merged));
            stats::merge_diagnostics::configure("summary").unwrap();
            let replayed = run(true, strategy, true);
            check_returns(&replayed);
            assert!(replayed.iter().flat_map(|path| &path.records).all(|record| record.function != TOP_LEVEL_LET));

            let ancestor_guards = ((1u32 << inputs.len()) - 1) << 4;
            for (mask, expected) in
                [(ancestor_guards | 1, [1, 1]), (ancestor_guards | 4, [2, 1]), (ancestor_guards, [2, 1]), (0, [0, 0])]
            {
                for paths in [&plain, &merged, &replayed] {
                    assert_eq!(
                        guarded_memory_accesses(paths, 4 + inputs.len(), mask),
                        expected,
                        "每轮的读取事件和父层写入只能生成一次",
                    );
                }
            }
        }
    }
}

fn guarded_memory_accesses(paths: &[Path], inputs: usize, mask: u32) -> [usize; 2] {
    use smtlib::Exp::{Bool, Not, Var};
    let context = Context::new(Config::new());
    let mut reached = Vec::new();
    for path in paths {
        let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
        for index in 0..u32::try_from(inputs).unwrap() {
            solver.assert_eq(Var(Sym::from_u32(index)), Bool(mask & (1 << index) != 0));
        }
        if solver.check_sat(info()).is_unsat().unwrap() {
            continue;
        }
        let mut counts = [0; 2];
        for (event, guard) in path.checkpoint.trace().as_ref().unwrap().events_with_guards_rev() {
            let kind = match event {
                Event::ReadMem { .. } => 0,
                Event::WriteMem { .. } => 1,
                _ => continue,
            };
            if let Some(guard) = guard {
                if solver.check_sat_with(guard, info()).is_unsat().unwrap() {
                    continue;
                }
                assert!(solver.check_sat_with(&Not(Box::new(guard.clone())), info()).is_unsat().unwrap());
            }
            counts[kind] += 1;
        }
        reached.push(counts);
    }
    assert_eq!(reached.len(), 1, "同一输入只能落入一个完成路径");
    reached[0]
}

#[test]
fn region_loop_exit_skips_shared_binding_tables() {
    use super::loop_segment_tests::{scan_program, segment_paths};

    run_deep_region_test(|| {
        let shared = empty_shared_state();
        let [round, choices, hit] = [1900, 1901, 1902].map(test_name);
        let run = |merge| {
            segment_paths(
                scan_program(round, choices, hit, 16, None),
                &shared,
                16,
                ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true),
                crate::memory::Memory::new(),
                |frame| {
                    let values = (0..16)
                        .map(|i| match &frame.vars()[&test_name(900 + i)] {
                            UVal::Init(value) => value.clone(),
                            _ => panic!("输入必须初始化"),
                        })
                        .collect();
                    frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                    frame.vars_mut().insert(hit, UVal::Uninit(&Ty::Bool));
                    for index in 0..512 {
                        frame.lets_mut().insert(test_name(2000 + index), UVal::Init(Val::I128(i128::from(index))));
                    }
                },
            )
        };
        let ordinary = run(false);
        region_engine::MERGE_SLOT_VISITS.set(0);
        let merged = run(true);
        let visits = region_engine::MERGE_SLOT_VISITS.get();
        eprintln!("循环汇合访问槽位 {visits} 次");
        assert_eq!(merged.len(), 1);
        equivalent_scalar_paths(&ordinary, &merged, 16);
        assert!(matches!(merged[0].lets[&test_name(2511)], UVal::Init(Val::I128(511))));
        assert_eq!(visits, 320, "闭合循环退出时访问的绑定槽位数");
    });
}

#[test]
fn region_loop_exit_keeps_original_members_until_exact_partition() {
    use super::loop_segment_tests::segment_paths;

    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        let p = shared.symtab.intern("zp");
        let q = shared.symtab.intern("zq");
        let sum = shared.symtab.intern("zchoice");
        let [round, choices, hit, labels, label] = [1900, 1901, 1902, 1903, 1904].map(test_name);
        let at = |destination, vector| {
            Instr::PrimopBinary(
                Loc::Id(destination),
                primop::binary_primops()["vector_access"],
                Exp::Id(vector),
                Exp::Id(round),
                info(),
            )
        };
        let program = vec![
            Instr::Init(round, Ty::I128, Exp::I128(0), info()),
            Instr::Decl(label, Ty::FixedVector(3, Box::new(Ty::Union(sum))), info()),
            Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(round), Exp::I128(3)]), 10, info()),
            at(hit, choices),
            Instr::Jump(Exp::Id(hit), 7, info()),
            Instr::PrimopBinary(
                Loc::Id(round),
                primop::binary_primops()["add_int"],
                Exp::Id(round),
                Exp::I128(1),
                info(),
            ),
            Instr::Goto(2),
            at(label, labels),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(round), info()),
            Instr::Goto(13),
            at(label, labels),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(round), info()),
            Instr::Goto(13),
            Instr::End,
        ];
        let run = |merge, strategy| {
            let mut limits = ExecutionOptions::default().with_path_merging(merge).with_region_loop_analysis(true);
            limits.path_merge.merge_strategy = strategy;
            segment_paths(program.clone(), &shared, 3, limits, crate::memory::Memory::new(), |frame| {
                let inputs = (0..3)
                    .map(|i| match &frame.vars()[&test_name(900 + i)] {
                        UVal::Init(value) => value.clone(),
                        _ => panic!("输入必须初始化"),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(inputs)));
                frame.vars_mut().insert(hit, UVal::Uninit(&Ty::Bool));
                // 每个槽用同一标签下的不同向量长度表示一条冲突边。
                let values = (0..4)
                    .map(|i| {
                        Val::Vector(
                            [(0, 2), (2, 3), (3, 1)]
                                .into_iter()
                                .map(|(a, b)| {
                                    if i == a || i == b {
                                        Val::Ctor(
                                            p,
                                            Box::new(Val::Vector(vec![Val::Bool(i == a); if i == a { 1 } else { 2 }])),
                                        )
                                    } else {
                                        Val::Ctor(q, Box::new(Val::Unit))
                                    }
                                })
                                .collect(),
                        )
                    })
                    .collect();
                frame.vars_mut().insert(labels, UVal::Init(Val::Vector(values)));
            })
        };
        let ordinary = run(false, crate::config::MergeStrategy::Recursive);
        assert_eq!(ordinary.len(), 4);
        for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
            region_merge::CLOSED_ARMS_REMOVED.set(0);
            region_merge::FOLD_SAMPLES.replace(Some(Vec::new()));
            let merged = run(true, strategy);
            assert_eq!(region_merge::CLOSED_ARMS_REMOVED.get(), 4, "{strategy:?} 闭合时移除的逻辑臂数");
            let samples = region_merge::FOLD_SAMPLES.take().unwrap();
            assert_eq!(
                samples.iter().map(|sample| (sample[0], sample[7])).collect::<Vec<_>>(),
                [(2, 0), (3, 1)],
                "{strategy:?} 两轮压缩的逻辑臂规模与缩减量"
            );
            equivalent_scalar_paths(&ordinary, &merged, 3);
            // 冲突边给出两组下界，{0,3}、{1,2} 是达到下界的划分。
            assert_eq!(merged.len(), 2, "第 0、1 轮预先折叠会挡住最佳划分");
            let ctx = Context::new(Config::new());
            let labels_for = |paths: &[Path], mask: u32| {
                paths
                    .iter()
                    .filter_map(|path| {
                        let mut solver = Solver::from_checkpoint(&ctx, path.checkpoint.clone());
                        for index in 0..3 {
                            solver.assert(smtlib::Exp::Eq(
                                Box::new(smtlib::Exp::Var(Sym::from_u32(index))),
                                Box::new(smtlib::Exp::Bool(mask & (1 << index) != 0)),
                            ));
                        }
                        if solver.check_sat(info()).is_unsat().unwrap() {
                            return None;
                        }
                        let UVal::Init(value) = &path.variables[&label] else {
                            panic!("出口必须给标签槽赋值")
                        };
                        let concrete = crate::smt::Model::new(&solver).get_val(value).unwrap();
                        Some(concrete)
                    })
                    .collect::<Vec<_>>()
            };
            for mask in 0..8 {
                let expected = labels_for(&ordinary, mask);
                assert_eq!(expected.len(), 1);
                assert_eq!(labels_for(&merged, mask), expected, "每个输入的联合标签与向量载荷必须保留");
            }
        }
    });
}
