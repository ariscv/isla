use super::*;
use crate::config::MergeStrategy;
use crate::smt::{smtlib::bits64, Model};

const BASE: u64 = 0x1000;
type Formula = smtlib::Exp<Sym>;

fn first_byte(version: Formula) -> Formula {
    let word = Formula::Select(Box::new(version), Box::new(bits64(BASE >> 3, 61)));
    Formula::Extract(7, 0, Box::new(word))
}

fn store(dst: Name, address: Exp<Name>, bytes: u32, value: u64) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()["platform_write_mem"],
        vec![Exp::Unit, Exp::I128(64), address, Exp::I128(i128::from(bytes)), Exp::Bits(B64::new(value, 8 * bytes))],
        info(),
    )
}

fn exclusive_store(primitive: &str, dst: Name, address: u64, data: Exp<Name>) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()[primitive],
        vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(address, 64)), Exp::I128(1), data],
        info(),
    )
}

fn read_byte(dst: Name, address: u64) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()["read_mem"],
        vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(address, 64)), Exp::I128(1)],
        info(),
    )
}

fn read_byte_and_tag(dst: Name) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()["platform_read_memt"],
        vec![Exp::Unit, Exp::Bits(B64::new(BASE, 64)), Exp::I128(1)],
        info(),
    )
}

fn tagged_store(dst: Name, value: u64) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()["platform_write_memt"],
        vec![
            Exp::Unit,
            Exp::Bits(B64::new(BASE, 64)),
            Exp::I128(1),
            Exp::Bits(B64::new(value, 8)),
            Exp::Bits(B64::new(1, 1)),
        ],
        info(),
    )
}

fn assert_equivalent(solver: &mut Solver<B64>, actual: Formula, expected: Formula) {
    let differs = Formula::Neq(Box::new(actual), Box::new(expected));
    assert_eq!(solver.check_sat_with(&differs, info()), SmtResult::Unsat, "找到等价关系的反例：{differs:?}");
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Access {
    Read,
    Write,
    Tagged,
    TaggedZero,
    TagOnly,
    Exclusive,
}

fn assert_memory_events(
    solver: &mut Solver<B64>,
    trace: &Trace<B64>,
    expected: &[(Access, u64, u32, u64)],
    returned: Option<&Formula>,
) {
    assert_eq!(solver.check_sat(info()), SmtResult::Sat, "逐输入事件断言必须覆盖可达域");
    let mut expected = expected.iter();
    let events: Vec<_> = trace.events_with_guards_rev().filter(|(event, _)| event.is_memory_read_or_write()).collect();
    for (event, guard) in events.into_iter().rev() {
        if let Some(guard) = guard {
            match solver.check_sat_with(guard, info()) {
                SmtResult::Unsat => continue,
                SmtResult::Sat => assert_equivalent(solver, guard.clone(), Formula::Bool(true)),
                result => panic!("访存事件守卫未判定：{result:?}"),
            }
        }
        let (expected_kind, expected_address, expected_bytes, expected_data) =
            expected.next().unwrap_or_else(|| panic!("多余的访存事件：{event:?}"));
        let (kind, address, bytes, data, commit) = match event {
            Event::ReadMem { address, bytes, value, .. } => (Access::Read, address, bytes, value, None),
            Event::WriteMem { address, bytes, data, value, opts, .. } if opts.is_exclusive() => {
                (Access::Exclusive, address, bytes, data, Some(*value))
            }
            Event::WriteMem { address, bytes, data, tag_value: Some(tag), .. } => {
                let clears_tag = *expected_kind == Access::TaggedZero;
                assert_equivalent(solver, smt_value(tag, info()).unwrap(), bits64(u64::from(!clears_tag), 1));
                let kind = if *bytes == 0 {
                    Access::TagOnly
                } else if clears_tag {
                    Access::TaggedZero
                } else {
                    Access::Tagged
                };
                (kind, address, bytes, data, None)
            }
            Event::WriteMem { address, bytes, data, .. } => (Access::Write, address, bytes, data, None),
            _ => unreachable!(),
        };
        assert_eq!((&kind, bytes), (expected_kind, expected_bytes));
        assert_equivalent(solver, smt_value(address, info()).unwrap(), bits64(*expected_address, 64));
        if kind == Access::TagOnly {
            assert_eq!(data, &Val::Bits(B64::zero_width()));
        } else {
            assert_equivalent(solver, smt_value(data, info()).unwrap(), bits64(*expected_data, bytes * 8));
        }
        if let Some(commit) = commit {
            assert_equivalent(solver, Formula::Var(commit), returned.expect("独占写须保留原语返回值").clone());
        }
    }
    assert_eq!(expected.next(), None, "缺少预期的访存事件");
}

#[test]
fn idle_join_dispatch_preserves_guards_values_and_ordered_memory() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::idle_join_dispatch_preserves_guards_values_and_ordered_memory"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: false, ..Default::default() }.configure();
    use crate::config::MergeMode;
    use smtlib::Exp::{Not, Var};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for (threads, mode, heavy, different, expected_paths) in [
        (1, MergeMode::Adaptive, true, true, 1),
        (2, MergeMode::Force, true, true, 1),
        (2, MergeMode::Adaptive, false, true, 1),
        (2, MergeMode::Adaptive, true, false, 1),
        (2, MergeMode::Adaptive, true, true, 2),
    ] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let branch = solver.declare_const(smtlib::Ty::Bool, info());
        let a = solver.declare_const(smtlib::Ty::Bool, info());
        let b = solver.declare_const(smtlib::Ty::Bool, info());
        if heavy {
            for _ in 0..256 {
                let fact = solver.declare_const(smtlib::Ty::Bool, info());
                solver.assert(Var(fact));
            }
        }
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let function = shared.symtab.intern("zidle_join_memory");
        let dst = test_name(2900);
        let write = |offset, value| {
            if different {
                store(dst, Exp::Bits(B64::new(BASE + offset, 64)), 1, value)
            } else {
                Instr::Copy(Loc::Id(dst), Exp::Bool(true), info())
            }
        };
        let program = vec![
            Instr::Jump(Exp::Id(test_name(0)), 5, info()),
            write(0, 0xA1),
            write(1, 0xB2),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(test_name(1)), info()),
            Instr::Goto(8),
            write(1, 0xA1),
            write(0, 0xB2),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(test_name(if different { 2 } else { 1 })), info()),
            if different { read_byte(dst, BASE) } else { Instr::Copy(Loc::Id(dst), Exp::Bool(true), info()) },
            Instr::End,
        ];
        let mut frame = make_frame(program);
        frame.function_name = function;
        for (i, symbol) in [branch, a, b].into_iter().enumerate() {
            frame.vars_mut().insert(test_name(i as u32), UVal::Init(Val::Symbolic(symbol)));
        }
        frame.vars_mut().insert(dst, UVal::Init(Val::Bool(false)));
        frame.memory_mut().add_concrete_region(BASE..BASE + 2, HashMap::new());
        if different {
            crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
        }
        let limits = super::region_merge_tests::policy_limits(&shared, vec![(function, mode)]);
        let mut state = TaskState::new().with_execution_options(limits);
        let wait_for_idle = super::region_arm_runtime_tests::wait_for_idle_arm_worker();
        state.arm_test_hook = Some(Arc::new(move |point| {
            wait_for_idle(point);
            Ok(())
        }));
        let collected = Arc::new(Mutex::new((0, [0; 2])));
        start_multi(
            threads,
            None,
            vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
            &shared,
            Arc::clone(&collected),
            &|_, _, result, _, mut solver, collected| {
                let (Run::Finished(value), frame) = result.unwrap_or_else(|(error, _)| panic!("{error:?}")) else {
                    panic!("应当交付正常终态")
                };
                assert!(frame.get_exception().is_none());
                let mut collected = collected.lock().unwrap();
                collected.0 += 1;
                let context = Context::new(Config::new());
                let saved = checkpoint(&mut solver);
                for (i, guard) in [Not(Box::new(Var(branch))), Var(branch)].into_iter().enumerate() {
                    let mut projected = Solver::from_checkpoint(&context, saved.clone());
                    projected.assert(guard);
                    if projected.check_sat(info()) == SmtResult::Unsat {
                        continue;
                    }
                    collected.1[i] += 1;
                    assert_equivalent(
                        &mut projected,
                        smt_value(&value, info()).unwrap(),
                        Var(if different && i == 1 { b } else { a }),
                    );
                    let offsets = if different && i == 1 { [1, 0] } else { [0, 1] };
                    let events = [
                        (Access::Write, BASE + offsets[0], 1, 0xA1),
                        (Access::Write, BASE + offsets[1], 1, 0xB2),
                        (Access::Read, BASE, 1, if i == 0 { 0xA1 } else { 0xB2 }),
                    ];
                    assert_memory_events(&mut projected, solver.trace(), if different { &events } else { &[] }, None);
                }
            },
        );
        assert_eq!(*collected.lock().unwrap(), (expected_paths, [1, 1]), "{threads} {mode:?} {heavy} {different}");
        let statistics = shared.execution_stats.merge_json();
        let runtime = &statistics["runtime"];
        assert_eq!(runtime["idle_join_deferrals"], expected_paths - 1);
        assert_eq!(runtime["idle_join_dispatched_tasks"], expected_paths - 1);
        assert_eq!(runtime["queued_tasks_peak"], 0);
    }
}

#[test]
fn region_memory_write_projections_match_forks() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for case in 0..5 {
        for strategy in [None, Some(MergeStrategy::Recursive), Some(MergeStrategy::Flat)] {
            use smtlib::Exp::{Bool, Bvadd, Eq, Var, ZeroExtend};
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let branch = solver.declare_const(smtlib::Ty::Bool, info());
            let offset = solver.declare_bitvector(1, info());
            let address = solver.define_bitvector(
                Bvadd(Box::new(bits64(BASE, 64)), Box::new(ZeroExtend(63, Box::new(Var(offset))))),
                info(),
            );
            let dst = test_name(2900);
            let address_id = test_name(2901);
            let constant = |n| Exp::Bits(B64::new(n, 64));
            let (mut left, mut right) = match case {
                0 => (vec![store(dst, constant(BASE), 1, 0xA1)], vec![store(dst, constant(BASE), 1, 0xB2)]),
                1 => (vec![store(dst, constant(BASE + 1), 1, 0xA1)], vec![store(dst, constant(BASE), 1, 0xA1)]),
                2 => (
                    vec![store(dst, constant(BASE + 1), 1, 0xB2), store(dst, constant(BASE), 1, 0xA1)],
                    vec![store(dst, constant(BASE), 1, 0xA1), store(dst, constant(BASE + 1), 1, 0xB2)],
                ),
                3 => (vec![store(dst, constant(BASE), 2, 0xB2A1)], vec![store(dst, constant(BASE), 1, 0xA1)]),
                _ => (vec![store(dst, constant(BASE), 2, 0xB2A1), store(dst, Exp::Id(address_id), 2, 0xD4C3)], vec![]),
            };
            let target = left.len() + 2;
            let join = target + right.len();
            let mut program = vec![Instr::Jump(Exp::Id(test_name(0)), target, info())];
            program.append(&mut left);
            program.push(Instr::Goto(join));
            program.append(&mut right);
            program.push(Instr::PrimopVariadic(
                Loc::Id(RETURN),
                primop::variadic_primops()["platform_read_mem"],
                vec![Exp::Unit, Exp::I128(64), constant(BASE), Exp::I128(3)],
                info(),
            ));
            program.push(Instr::End);
            let mut frame = make_frame(program);
            frame.vars_mut().insert(test_name(0), UVal::Init(Val::Symbolic(branch)));
            frame.vars_mut().insert(address_id, UVal::Init(Val::Symbolic(address)));
            frame.vars_mut().insert(dst, UVal::Init(Val::Bool(false)));
            frame.memory_mut().add_concrete_region(BASE..BASE + 3, HashMap::new());
            crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
            let mut limits = ExecutionOptions::default().with_path_merging(strategy.is_some());
            if let Some(strategy) = strategy {
                limits.path_merge.merge_strategy = strategy;
            }
            let state = TaskState::new().with_execution_options(limits);
            let shared = empty_shared_state();
            let queue = Worker::new_lifo();
            queue.push(frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)));
            let mut paths = 0;
            let mut coverage = 0;
            while let Some(mut task) = queue.pop() {
                let mut solver = Solver::from_checkpoint(&ctx, task.checkpoint);
                if let Some((def, event)) = task.fork_cond {
                    solver.add_event(event);
                    solver.add(def);
                }
                let Run::Finished(value) = run_loop(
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
                )
                .unwrap() else {
                    panic!("访存夹具必须正常结束")
                };
                paths += 1;
                let point = checkpoint(&mut solver);
                for direction in [false, true] {
                    for delta in [0, 1] {
                        let mut verify = Solver::from_checkpoint(&ctx, point.clone());
                        verify.assert(Eq(Box::new(Var(branch)), Box::new(Bool(direction))));
                        verify.assert(Eq(Box::new(Var(offset)), Box::new(bits64(delta, 1))));
                        if verify.check_sat(info()).is_unsat().unwrap() {
                            continue;
                        }
                        coverage += 1;
                        let mut model = Model::new(&mut verify);
                        model.set_complete_model(true);
                        let bits = |value: &Val<B64>, model: &mut Model<'_, B64>| match model.get_val(value).unwrap() {
                            Val::Bits(bits) => bits.lower_u64(),
                            value => panic!("需要具体位向量，得到 {value:?}"),
                        };
                        let mut writes = Vec::new();
                        for (event, guard) in solver.trace().events_with_guards_rev() {
                            let Event::WriteMem { address, data, bytes, write_kind, opts, .. } = event else {
                                continue;
                            };
                            if let Some(guard) = guard {
                                if model.get_exp(guard).unwrap().unwrap_exp() == Bool(false) {
                                    continue;
                                }
                            }
                            assert_eq!(*write_kind, Val::Unit);
                            assert!(!opts.is_exclusive());
                            writes.push((bits(address, &mut model), *bytes, bits(data, &mut model)));
                        }
                        writes.reverse();
                        let expected = match (case, direction) {
                            (0, false) => vec![(BASE, 1, 0xA1)],
                            (0, true) => vec![(BASE, 1, 0xB2)],
                            (1, false) => vec![(BASE + 1, 1, 0xA1)],
                            (1, true) => vec![(BASE, 1, 0xA1)],
                            (2, false) => vec![(BASE + 1, 1, 0xB2), (BASE, 1, 0xA1)],
                            (2, true) => vec![(BASE, 1, 0xA1), (BASE + 1, 1, 0xB2)],
                            (3, false) => vec![(BASE, 2, 0xB2A1)],
                            (3, true) => vec![(BASE, 1, 0xA1)],
                            (_, false) => vec![(BASE, 2, 0xB2A1), (BASE + delta, 2, 0xD4C3)],
                            (_, true) => vec![],
                        };
                        assert_eq!(writes, expected);
                        let mut initial = [0; 3];
                        for (address, width, data) in expected {
                            for i in 0..width {
                                initial[(address - BASE) as usize + i as usize] = (data >> (8 * i)) as u8;
                            }
                        }
                        assert_eq!(
                            bits(&value, &mut model),
                            u64::from(u32::from_le_bytes([initial[0], initial[1], initial[2], 0]))
                        );
                    }
                }
            }
            assert_eq!(coverage, 4);
            assert_eq!(paths, if strategy.is_some() { 1 } else { 2 }, "场景 {case}，策略 {strategy:?}");
        }
    }
}

#[test]
fn 独占数据写保留前缀和逐输入访存顺序() {
    use smtlib::Exp::{Bool, Eq, Var};
    use Access::{Exclusive, Read, Write};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for primitive in ["write_mem_exclusive", "platform_write_mem_exclusive"] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut shared = empty_shared_state();
        let status = shared.symtab.intern("zwrite_status");
        let callee = shared.symtab.intern("ztry_write");
        shared.registers.insert(status, Ty::Bits(8));
        let fault = solver.declare_const(smtlib::Ty::Bool, info());
        let hit = solver.declare_const(smtlib::Ty::Bool, info());
        let fault_id = test_name(2940);
        let hit_id = test_name(2941);
        let prefix = test_name(2942);
        let success = test_name(2943);
        let ignored = test_name(2944);
        let data = test_name(2945);
        let ordinary_success = test_name(2946);
        let executions = Arc::new(AtomicUsize::new(0));
        let count = executions.clone();
        let address = |value| Exp::Bits(B64::new(value, 64));
        let status_write = |value| Instr::Copy(Loc::Id(status), Exp::Bits(B64::new(value, 8)), info());
        let body = vec![exclusive_store(primitive, RETURN, BASE, Exp::Id(data)), Instr::End];
        shared.functions.insert(callee, (vec![(data, &Ty::Bits(8))], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(fault_id), 10, info()),
            read_byte(prefix, BASE + 1),
            Instr::PrimopReset(
                Loc::Id(ignored),
                Arc::new(move |_, _, _| {
                    count.fetch_add(1, Ordering::Relaxed);
                    Ok(Val::Unit)
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            status_write(3),
            Instr::Jump(Exp::Id(hit_id), 6, info()),
            Instr::Goto(11),
            store(ordinary_success, address(BASE), 1, 0xA0),
            Instr::Call(Loc::Id(success), false, callee, vec![Exp::Id(prefix)], info()),
            status_write(1),
            Instr::Goto(11),
            status_write(7),
            read_byte(RETURN, BASE),
            Instr::End,
        ]);
        frame.vars_mut().extend([
            (fault_id, UVal::Init(Val::Symbolic(fault))),
            (hit_id, UVal::Init(Val::Symbolic(hit))),
            (prefix, UVal::Init(Val::Bits(B64::zeros(8)))),
            (success, UVal::Init(Val::Bool(false))),
            (ignored, UVal::Init(Val::Unit)),
            (ordinary_success, UVal::Init(Val::Bool(false))),
        ]);
        frame.regs_mut().insert(status, false, UVal::Init(Val::Bits(B64::zeros(8))));
        frame.memory_mut().add_concrete_region(BASE..BASE + 2, HashMap::from([(BASE, 0x11), (BASE + 1, 0xB2)]));
        crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
        let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
        let output = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &output,
            &|_, _, result, _, mut solver, output| {
                let Ok((Run::Finished(value), frame)) = result else {
                    panic!("写入夹具的所有分支均须返回")
                };
                if solver.check_sat(info()).is_sat().unwrap() {
                    output.lock().unwrap().push((value, frame, checkpoint(&mut solver)));
                }
            },
        );
        assert_eq!(executions.load(Ordering::Relaxed), 1, "{primitive} 的公共前缀只推进一次");
        let paths = output.into_inner().unwrap();
        assert_eq!(paths.len(), 1, "{primitive} 的命中、失配和访存异常应汇合");
        let (value, frame, point) = &paths[0];
        let mut joins: Vec<_> = frame.region_merge_records().iter().map(|record| record.branch_pc).collect();
        joins.sort_unstable();
        assert_eq!(joins, [0, 4]);
        let UVal::Init(wrote) = &frame.vars()[&success] else { panic!("写入结果须已初始化") };
        let wrote = smt_value(wrote, info()).unwrap();
        let status_value = smt_value(frame.regs().get_last_if_initialized(status).unwrap(), info()).unwrap();
        let final_value = smt_value(value, info()).unwrap();
        let prefix_read = (Read, 0x1001, 1, 0xB2);
        let initial_read = (Read, 0x1000, 1, 0x11);
        let write = (Write, 0x1000, 1, 0xA0);
        let exclusive = (Exclusive, 0x1000, 1, 0xB2);
        for (faulted, matched, committed, status, ram, expected) in [
            (true, false, false, 7, 0x11, vec![initial_read]),
            (true, true, false, 7, 0x11, vec![initial_read]),
            (false, false, false, 3, 0x11, vec![prefix_read, initial_read]),
            (false, true, false, 1, 0xA0, vec![prefix_read, write, exclusive, (Read, 0x1000, 1, 0xA0)]),
            (false, true, true, 1, 0xB2, vec![prefix_read, write, exclusive, (Read, 0x1000, 1, 0xB2)]),
        ] {
            let mut verify = Solver::from_checkpoint(&context, point.clone());
            verify.assert(Eq(Box::new(Var(fault)), Box::new(Bool(faulted))));
            verify.assert(Eq(Box::new(Var(hit)), Box::new(Bool(matched))));
            if faulted || !matched {
                assert_equivalent(&mut verify, wrote.clone(), Bool(false));
            }
            // 命中时分别证明提交与失效两个可达域，域内的其余符号始终由 Z3 自由取值。
            verify.assert(Eq(Box::new(wrote.clone()), Box::new(Bool(committed))));
            assert_memory_events(&mut verify, point.trace().as_ref().unwrap(), &expected, Some(&wrote));
            assert_equivalent(&mut verify, status_value.clone(), bits64(status, 8));
            assert_equivalent(&mut verify, final_value.clone(), bits64(ram, 8));
        }
    }
}

#[test]
fn 独占数据写报告可达的访存错误() {
    use Access::{Exclusive, Read, Tagged};

    if !crate::run_in_test_process(concat!(module_path!(), "::独占数据写报告可达的访存错误")) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let fault = solver.declare_const(smtlib::Ty::Bool, info());
    let fault_id = test_name(2950);
    let returned = test_name(2951);
    let ordinary = test_name(2952);
    let data = Exp::Bits(B64::new(0xB2, 8));
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Id(fault_id), 3, info()),
        exclusive_store("write_mem_exclusive", returned, BASE, data.clone()),
        Instr::Goto(5),
        tagged_store(ordinary, 0xA0),
        exclusive_store("write_mem_exclusive", returned, BASE + 8, data),
        read_byte(RETURN, BASE),
        Instr::End,
    ]);
    frame.vars_mut().extend([
        (fault_id, UVal::Init(Val::Symbolic(fault))),
        (returned, UVal::Init(Val::Bool(false))),
        (ordinary, UVal::Init(Val::Bool(false))),
    ]);
    frame.memory_mut().add_concrete_region(BASE..BASE + 1, HashMap::from([(BASE, 0x11)]));
    frame.memory_mut().add_region(crate::memory::Region::Custom(BASE + 8..BASE + 9, Box::new(FailingWriteDevice)));
    crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, true);
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let outcomes = Mutex::new(Vec::new());
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &empty_shared_state(),
        &outcomes,
        &|_, _, result, _, mut solver, outcomes| {
            let point = checkpoint(&mut solver);
            let trace = point.trace().as_ref().unwrap();
            match result {
                Ok((Run::Finished(value), frame)) => {
                    let UVal::Init(wrote) = &frame.vars()[&returned] else { panic!("须保留独占返回值") };
                    let wrote = smt_value(wrote, info()).unwrap();
                    assert_memory_events(
                        &mut solver,
                        trace,
                        &[(Exclusive, 0x1000, 1, 0xB2), (Read, 0x1000, 1, 0xB2)],
                        Some(&wrote),
                    );
                    assert_equivalent(&mut solver, Formula::Var(fault), Formula::Bool(false));
                    assert_equivalent(&mut solver, wrote, Formula::Bool(true));
                    assert_equivalent(&mut solver, smt_value(&value, info()).unwrap(), bits64(0xB2, 8));
                    outcomes.lock().unwrap().push(false);
                }
                Err((ExecError::BadWrite("custom write fault"), frame)) => {
                    assert!(frame.arm_error().is_none());
                    assert_eq!(frame.pc, 4);
                    assert_memory_events(&mut solver, trace, &[(Tagged, 0x1000, 1, 0xA0)], None);
                    assert_equivalent(&mut solver, Formula::Var(fault), Formula::Bool(true));
                    let UVal::Init(wrote) = &frame.vars()[&returned] else {
                        panic!("错误叶须保留写前结果槽")
                    };
                    assert_equivalent(&mut solver, smt_value(wrote, info()).unwrap(), Formula::Bool(false));
                    let version = Formula::Var(frame.memory().ram_version().unwrap());
                    let byte = first_byte(version);
                    assert_equivalent(&mut solver, byte, bits64(0xA0, 8));
                    outcomes.lock().unwrap().push(true);
                }
                _ => panic!("须分别交付正常访存和排除区域写入错误"),
            }
        },
    );
    let mut outcomes = outcomes.into_inner().unwrap();
    outcomes.sort_unstable();
    assert_eq!(outcomes, [false, true]);
}

#[test]
fn loop_exits_deliver_tagged_and_conditional_writes_before_read() {
    use Access::{Exclusive, Read, Tagged};
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::loop_exits_deliver_tagged_and_conditional_writes_before_read"
    )) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let exit = solver.declare_const(smtlib::Ty::Bool, info());
    let fault = solver.declare_const(smtlib::Ty::Bool, info());
    let [counter, choice, choices, ordinary, wrote, fault_slot] = [2981, 2982, 2983, 2984, 2985, 2986].map(test_name);
    let mut frame = make_frame(vec![
        Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
        Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I128(2)]), 10, info()),
        Instr::PrimopBinary(
            Loc::Id(choice),
            primop::binary_primops()["vector_access"],
            Exp::Id(choices),
            Exp::Id(counter),
            info(),
        ),
        Instr::Jump(Exp::Id(choice), 10, info()),
        tagged_store(ordinary, 0xA0),
        exclusive_store("platform_write_mem_exclusive", wrote, BASE, Exp::Bits(B64::new(0xB2, 8))),
        Instr::Jump(Exp::Id(fault_slot), 9, info()),
        Instr::PrimopBinary(
            Loc::Id(counter),
            primop::binary_primops()["add_int"],
            Exp::Id(counter),
            Exp::I128(1),
            info(),
        ),
        Instr::Goto(1),
        exclusive_store("platform_write_mem_exclusive", ordinary, BASE + 8, Exp::Bits(B64::new(0xFF, 8))),
        read_byte(RETURN, BASE),
        Instr::End,
    ]);
    frame.vars_mut().extend([
        (choices, UVal::Init(Val::Vector(vec![Val::Symbolic(exit), Val::Bool(true)]))),
        (choice, UVal::Init(Val::Bool(false))),
        (ordinary, UVal::Init(Val::Bool(false))),
        (wrote, UVal::Init(Val::Bool(false))),
        (fault_slot, UVal::Init(Val::Symbolic(fault))),
    ]);
    frame.memory_mut().add_concrete_region(BASE..BASE + 1, HashMap::from([(BASE, 0x11)]));
    frame.memory_mut().add_region(crate::memory::Region::Custom(BASE + 8..BASE + 9, Box::new(FailingWriteDevice)));
    crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
    let state = TaskState::new()
        .with_execution_options(ExecutionOptions::default().with_path_merging(true).with_region_loop_analysis(true));
    let output = Mutex::new(Vec::new());
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &empty_shared_state(),
        &output,
        &|_, _, result, _, mut solver, output| {
            let (value, frame) = match result {
                Ok((Run::Finished(value), frame)) => (Some(value), frame),
                Err((ExecError::BadWrite("custom write fault"), frame)) => {
                    assert_eq!(frame.pc, 9);
                    assert!(frame.arm_error().is_none());
                    (None, frame)
                }
                _ => panic!("须交付循环正常出口或判死区域的错误叶"),
            };
            let UVal::Init(wrote) = &frame.vars()[&wrote] else { panic!("须保留写入结果") };
            let version = frame.memory().ram_version().unwrap();
            output.lock().unwrap().push((value, wrote.clone(), version, checkpoint(&mut solver)));
        },
    );
    let mut output = output.into_inner().unwrap();
    output.sort_by_key(|(value, ..)| value.is_some());
    let [(None, error_write, error_version, error_point), normal @ ..] = output.as_slice() else {
        panic!("循环须报告一次执行错误");
    };
    for (success, byte) in [(false, 0xA0), (true, 0xB2)] {
        let mut verify = Solver::from_checkpoint(&context, error_point.clone());
        assert_equivalent(&mut verify, Formula::Var(exit), Formula::Bool(false));
        assert_equivalent(&mut verify, Formula::Var(fault), Formula::Bool(true));
        let committed = smt_value(error_write, info()).unwrap();
        verify.assert(Formula::Eq(Box::new(committed.clone()), Box::new(Formula::Bool(success))));
        assert_memory_events(
            &mut verify,
            error_point.trace().as_ref().unwrap(),
            &[(Tagged, BASE, 1, 0xA0), (Exclusive, BASE, 1, 0xB2)],
            Some(&committed),
        );
        let data = first_byte(Formula::Var(*error_version));
        assert_equivalent(&mut verify, data, bits64(byte, 8));
    }
    for (early, success, byte) in [(true, false, 0x11), (false, false, 0xA0), (false, true, 0xB2)] {
        let mut reachable = 0;
        for (value, wrote, _, point) in normal {
            let wrote = smt_value(wrote, info()).unwrap();
            let mut verify = Solver::from_checkpoint(&context, point.clone());
            verify.assert(Formula::Eq(Box::new(Formula::Var(exit)), Box::new(Formula::Bool(early))));
            verify.assert(Formula::Eq(Box::new(wrote.clone()), Box::new(Formula::Bool(success))));
            if verify.check_sat(info()) == SmtResult::Unsat {
                continue;
            }
            reachable += 1;
            if early {
                assert_equivalent(&mut verify, wrote.clone(), Formula::Bool(false));
                assert_eq!(verify.check_sat_with(&Formula::Var(fault), info()), SmtResult::Sat);
                assert_eq!(verify.check_sat_with(&Formula::Not(Box::new(Formula::Var(fault))), info()), SmtResult::Sat);
            } else {
                assert_equivalent(&mut verify, Formula::Var(fault), Formula::Bool(false));
            }
            let mut expected = Vec::new();
            if !early {
                expected.extend([(Tagged, BASE, 1, 0xA0), (Exclusive, BASE, 1, 0xB2)]);
            }
            expected.push((Read, BASE, 1, byte));
            assert_memory_events(&mut verify, point.trace().as_ref().unwrap(), &expected, Some(&wrote));
            assert_equivalent(&mut verify, smt_value(value.as_ref().unwrap(), info()).unwrap(), bits64(byte, 8));
        }
        assert_eq!(reachable, 1);
    }
}

#[test]
fn 独占数据写由另一工作线程导入事件及数组版本() {
    use Access::{Exclusive, Read, TagOnly, Write};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let skip = solver.declare_const(smtlib::Ty::Bool, info());
    let skip_id = test_name(2960);
    let ordinary = test_name(2961);
    let returned = test_name(2962);
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Id(skip_id), 5, info()),
        Instr::PrimopVariadic(
            Loc::Id(ordinary),
            primop::variadic_primops()["platform_write_tag"],
            vec![Exp::Unit, Exp::Bits(B64::new(BASE, 64)), Exp::Bits(B64::new(1, 1))],
            info(),
        ),
        store(ordinary, Exp::Bits(B64::new(BASE, 64)), 1, 0xA0),
        exclusive_store("platform_write_mem_exclusive", returned, BASE, Exp::Bits(B64::new(0xB2, 8))),
        Instr::Goto(6),
        Instr::Copy(Loc::Id(returned), Exp::Bool(false), info()),
        read_byte_and_tag(RETURN),
        Instr::End,
    ]);
    frame.vars_mut().extend([
        (skip_id, UVal::Init(Val::Symbolic(skip))),
        (ordinary, UVal::Init(Val::Bool(false))),
        (returned, UVal::Init(Val::Bool(false))),
    ]);
    crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
    frame
        .memory_mut()
        .write(
            Val::Unit,
            Val::Bits(B64::new(BASE, 64)),
            Val::Bits(B64::new(0x11, 8)),
            &mut solver,
            Some(Val::Bits(B64::new(0, 1))),
            WriteOpts::default(),
        )
        .unwrap();
    let limits = ExecutionOptions::default().with_path_merging(true);
    let mut state = TaskState::new().with_execution_options(limits);
    let imports = require_remote_write_import(&mut state);
    let shared = empty_shared_state();
    let output = Arc::new(Mutex::new(Vec::new()));
    start_multi(
        2,
        None,
        vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
        &shared,
        Arc::clone(&output),
        &|_, _, result, _, mut solver, output| {
            let Ok((Run::Finished(value), frame)) = result else { panic!("两臂须交付同一个正常终态") };
            output.lock().unwrap().push((value, frame, checkpoint(&mut solver)));
        },
    );
    assert_eq!(imports.load(Ordering::Relaxed), 1, "主线程须实际导入一个包含独占写的臂");
    let output = output.lock().unwrap();
    let [(value, frame, point)] = output.as_slice() else { panic!("只应交付一个合并终态") };
    assert_eq!(frame.region_merge_records().iter().map(|record| record.branch_pc).collect::<Vec<_>>(), [0]);
    let UVal::Init(wrote) = &frame.vars()[&returned] else { panic!("远端独占写须交付返回值") };
    let wrote = smt_value(wrote, info()).unwrap();
    let Val::Struct(pair) = value else { panic!("带标签读必须返回数据与标签") };
    let value = smt_value(&pair[&BV_BIT_LEFT], info()).unwrap();
    let tag = smt_value(&pair[&BV_BIT_RIGHT], info()).unwrap();
    let version = Formula::Var(frame.memory().ram_version().unwrap());
    let byte = first_byte(version);
    for (skipped, committed, ram, expected) in [
        (true, false, 0x11, &[(Access::TaggedZero, BASE, 1, 0x11), (Read, BASE, 1, 0x11)][..]),
        (
            false,
            false,
            0xA0,
            &[
                (Access::TaggedZero, BASE, 1, 0x11),
                (TagOnly, BASE, 0, 0),
                (Write, BASE, 1, 0xA0),
                (Exclusive, BASE, 1, 0xB2),
                (Read, BASE, 1, 0xA0),
            ][..],
        ),
        (
            false,
            true,
            0xB2,
            &[
                (Access::TaggedZero, BASE, 1, 0x11),
                (TagOnly, BASE, 0, 0),
                (Write, BASE, 1, 0xA0),
                (Exclusive, BASE, 1, 0xB2),
                (Read, BASE, 1, 0xB2),
            ][..],
        ),
    ] {
        let mut verify = Solver::from_checkpoint(&context, point.clone());
        verify.assert(if skipped { Formula::Var(skip) } else { Formula::Not(Box::new(Formula::Var(skip))) });
        if skipped {
            assert_equivalent(&mut verify, wrote.clone(), Formula::Bool(false));
        }
        verify.assert(Formula::Eq(Box::new(wrote.clone()), Box::new(Formula::Bool(committed))));
        assert_memory_events(&mut verify, point.trace().as_ref().unwrap(), expected, Some(&wrote));
        assert_equivalent(&mut verify, byte.clone(), bits64(ram, 8));
        assert_equivalent(&mut verify, value.clone(), bits64(ram, 8));
        assert_equivalent(&mut verify, tag.clone(), bits64(u64::from(!skipped), 1));
    }
}

fn require_remote_write_import(state: &mut TaskState<B64>) -> Arc<AtomicUsize> {
    let (claim, claimed) = std::sync::mpsc::channel();
    let claimed = Mutex::new(claimed);
    let imports = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&imports);
    state.arm_test_hook = Some(Arc::new(move |point| {
        match point {
            "worker_claimed" => claim.send(std::thread::current().id()).unwrap(),
            "a_join" => {
                let worker = claimed.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap();
                assert_ne!(worker, std::thread::current().id(), "写入臂须由另一工作线程认领");
            }
            "imported" => {
                count.fetch_add(1, Ordering::Relaxed);
            }
            _ => (),
        }
        Ok(())
    }));
    imports
}

#[test]
fn local_and_remote_arms_deliver_fresh_symbols_and_ordered_events() {
    let mut shared = empty_shared_state();
    let abstracted = shared.symtab.intern("zabstract_fixture");
    shared.functions.insert(abstracted, (vec![], &Ty::Bool, &[Instr::End]));
    let enumeration = shared.symtab.intern("zevent_fixture_enum");
    shared.type_info.enums.insert(
        enumeration,
        vec![shared.symtab.intern("zevent_fixture_first"), shared.symtab.intern("zevent_fixture_second")],
    );
    let mut output = Vec::new();
    for parallel in [false, true] {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let skip = solver.declare_const(smtlib::Ty::Bool, info());
        let [branch, fresh, result, unit] = [2970, 2971, 2972, 2973].map(test_name);
        let announce = |address| {
            Instr::PrimopBinary(
                Loc::Id(unit),
                primop::binary_primops()["address_announce"],
                Exp::Unit,
                Exp::Bits(B64::new(address, 64)),
                info(),
            )
        };
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(branch), 6, info()),
            Instr::PrimopUnary(Loc::Id(fresh), primop::unary_primops()["undefined_bool"], Exp::Unit, info()),
            announce(BASE),
            Instr::Call(
                Loc::Id(result),
                false,
                ABSTRACT_CALL,
                vec![Exp::Id(fresh), Exp::Undefined(Ty::Enum(enumeration)), Exp::Ref(abstracted)],
                info(),
            ),
            announce(BASE + 1),
            Instr::Goto(7),
            Instr::Copy(Loc::Id(result), Exp::Bool(false), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(result), info()),
            Instr::End,
        ]);
        frame.vars_mut().extend([
            (branch, UVal::Init(Val::Symbolic(skip))),
            (fresh, UVal::Init(Val::Bool(false))),
            (result, UVal::Init(Val::Bool(false))),
            (unit, UVal::Init(Val::Unit)),
        ]);
        let limits = ExecutionOptions::default().with_path_merging(true);
        let mut state = TaskState::new().with_execution_options(limits);
        let (claim, claimed) = std::sync::mpsc::channel();
        let claimed = Mutex::new(claimed);
        let imports = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&imports);
        if parallel {
            state.arm_test_hook = Some(Arc::new(move |point| {
                match point {
                    "worker_claimed" => claim.send(std::thread::current().id()).unwrap(),
                    "a_join" => assert_ne!(
                        claimed.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap(),
                        std::thread::current().id(),
                    ),
                    "imported" => {
                        count.fetch_add(1, Ordering::Relaxed);
                    }
                    _ => (),
                }
                Ok(())
            }));
        }
        let results = Arc::new(Mutex::new(Vec::new()));
        start_multi(
            if parallel { 2 } else { 1 },
            None,
            vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
            &shared,
            Arc::clone(&results),
            &|_, _, result, _, mut solver, results| {
                let Ok((Run::Finished(value), _)) = result else { panic!("须交付正常出口") };
                results.lock().unwrap().push((value, checkpoint(&mut solver)));
            },
        );
        let results = results.lock().unwrap();
        let [(value, point)] = results.as_slice() else { panic!("两臂须交付为一个终态") };
        assert_eq!(imports.load(Ordering::Relaxed), usize::from(parallel));
        for skipped in [false, true] {
            let mut verify = Solver::from_checkpoint(&context, point.clone());
            verify.assert(Formula::Eq(Box::new(Formula::Var(skip)), Box::new(Formula::Bool(skipped))));
            assert_eq!(verify.check_sat(info()), SmtResult::Sat);
            let mut order = Vec::new();
            let events: Vec<_> = point.trace().as_ref().unwrap().events_with_guards_rev().collect();
            for (event, guard) in events.into_iter().rev() {
                if let Some(guard) = guard {
                    if verify.check_sat_with(guard, info()) == SmtResult::Unsat {
                        continue;
                    }
                    assert_equivalent(&mut verify, guard.clone(), Formula::Bool(true));
                }
                match event {
                    Event::AddressAnnounce { address: Val::Bits(address) } => order.push(address.lower_u64()),
                    Event::Abstract { name, args, return_value, .. } => {
                        assert_eq!(*name, abstracted);
                        let [Val::Symbolic(arg), Val::Symbolic(enum_arg)] = args.as_slice() else {
                            panic!("须交付新鲜实参")
                        };
                        let enumeration = verify.get_enum(enumeration, 2);
                        assert_eq!(verify.scalar_sort(*enum_arg), Some(smtlib::Ty::Enum(enumeration)));
                        let result = smt_value(return_value, info()).unwrap();
                        assert_equivalent(&mut verify, smt_value(value, info()).unwrap(), result.clone());
                        for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
                            let combination = Formula::And(
                                Box::new(Formula::Eq(Box::new(Formula::Var(*arg)), Box::new(Formula::Bool(a)))),
                                Box::new(Formula::Eq(Box::new(result.clone()), Box::new(Formula::Bool(b)))),
                            );
                            assert_eq!(verify.check_sat_with(&combination, info()), SmtResult::Sat);
                        }
                        order.push(0);
                    }
                    _ => (),
                }
            }
            if skipped {
                assert_equivalent(&mut verify, smt_value(value, info()).unwrap(), Formula::Bool(false));
                assert!(order.is_empty());
            } else {
                assert_eq!(order, [BASE, 0, BASE + 1]);
            }
            output.push(order);
        }
    }
    assert_eq!(output[..2], output[2..]);
}

#[derive(Clone)]
pub(super) struct CountingDevice(pub(super) Arc<AtomicUsize>);

#[derive(Clone)]
struct SymbolicWriteDevice(Vec<crate::memory::SymbolicMemorySlot>, Option<LayoutChange>);

#[derive(Clone, Copy)]
enum LayoutChange {
    SwapSlots,
    RemoveSlot,
    ChangeSort,
}

impl crate::memory::CustomRegion<B64> for SymbolicWriteDevice {
    fn symbolic_state(&self) -> &[crate::memory::SymbolicMemorySlot] {
        &self.0
    }

    fn symbolic_state_mut(&mut self) -> &mut [crate::memory::SymbolicMemorySlot] {
        &mut self.0
    }

    fn read(&self, _: Val<B64>, _: u64, bytes: u32, _: &mut Solver<B64>, _: bool) -> Result<Val<B64>, ExecError> {
        Ok(Val::Symbolic(self.0[usize::try_from(bytes - 1).unwrap()].symbol))
    }

    fn write_effect(&self, _: &crate::memory::WriteRequest<B64>) -> crate::memory::WriteEffect {
        crate::memory::WriteEffect::Symbolic
    }

    fn write(
        &mut self,
        mut request: crate::memory::WriteRequest<B64>,
        address: u64,
        solver: &mut Solver<B64>,
    ) -> Result<Val<B64>, ExecError> {
        let value = solver.declare_const(smtlib::Ty::Bool, info());
        let index = usize::from(request.opts.is_exclusive());
        self.0[index].symbol = solver.define_bitvector(smt_value(request.data.as_ref().unwrap(), info())?, info());
        match self.1 {
            Some(LayoutChange::SwapSlots) => self.0.swap(0, 1),
            Some(LayoutChange::RemoveSlot) => {
                self.0.pop().unwrap();
            }
            Some(LayoutChange::ChangeSort) => self.0[1].symbol = value,
            None => (),
        }
        request.address = Val::Bits(B64::new(address, 64));
        Ok(request.record_event(solver, value, "symbolic device"))
    }

    fn initial_value(&self, _: u64, _: u32) -> Option<B64> {
        None
    }
    fn region_name(&self) -> &'static str {
        "symbolic device"
    }
    fn clone_dyn(&self) -> Box<dyn Send + Sync + crate::memory::CustomRegion<B64>> {
        Box::new(self.clone())
    }
}

#[test]
fn region_symbolic_device_joins_and_rolls_back() {
    memory_join_and_rollback(false);
}

#[test]
fn 自定义设备的两个槽位随远端写入臂导入() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let skip = solver.declare_const(smtlib::Ty::Bool, info());
    let [branch, ordinary, exclusive] = [2980, 2981, 2982].map(test_name);
    let mut frame = make_frame(vec![
        Instr::Jump(Exp::Id(branch), 4, info()),
        store(ordinary, Exp::Bits(B64::new(BASE, 64)), 1, 0x41),
        exclusive_store("platform_write_mem_exclusive", exclusive, BASE, Exp::Bits(B64::new(0x42, 8))),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(exclusive), Exp::Bool(false), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(exclusive), info()),
        Instr::End,
    ]);
    frame.vars_mut().extend([
        (branch, UVal::Init(Val::Symbolic(skip))),
        (ordinary, UVal::Init(Val::Bool(false))),
        (exclusive, UVal::Init(Val::Bool(false))),
    ]);
    add_symbolic_device(&mut frame, &mut solver);
    let limits = ExecutionOptions::default().with_path_merging(true);
    let mut state = TaskState::new().with_execution_options(limits);
    let imports = require_remote_write_import(&mut state);
    let output = Arc::new(Mutex::new(Vec::new()));
    start_multi(
        2,
        None,
        vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
        &empty_shared_state(),
        Arc::clone(&output),
        &|_, _, result, _, mut solver, output| {
            let Ok((Run::Finished(value), frame)) = result else { panic!("两臂须交付同一个正常终态") };
            output.lock().unwrap().push((value, frame, checkpoint(&mut solver)));
        },
    );
    assert_eq!(imports.load(Ordering::Relaxed), 1);
    let output = output.lock().unwrap();
    let [(returned, frame, point)] = output.as_slice() else { panic!("只应交付一个合并终态") };
    for skipped in [false, true] {
        let mut verify = Solver::from_checkpoint(&context, point.clone());
        assert_direction(&mut verify, skip, skipped);
        let (values, events): (_, &[_]) = if skipped {
            ([0x11, 0x22], &[])
        } else {
            ([0x41, 0x42], &[(Access::Write, BASE, 1, 0x41), (Access::Exclusive, BASE, 1, 0x42)])
        };
        assert_device_slots(frame, &mut verify, values);
        assert_memory_events(
            &mut verify,
            point.trace().as_ref().unwrap(),
            events,
            Some(&smt_value(returned, info()).unwrap()),
        );
    }
}

#[test]
fn 内存汇合在生成条件表达式前拒绝布局变化() {
    use crate::memory::{Memory, Region};
    use std::panic::{catch_unwind, AssertUnwindSafe};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let cond = solver.declare_const(smtlib::Ty::Bool, info());
    for (change, message) in [
        (Some(LayoutChange::SwapSlots), "槽位身份、顺序"),
        (Some(LayoutChange::RemoveSlot), "槽位数量"),
        (Some(LayoutChange::ChangeSort), "SMT 类型"),
        (None, "后端身份"),
    ] {
        let mut base = Memory::new();
        base.add_region(Region::Custom(BASE..BASE + 1, Box::new(symbolic_device(&mut solver, change))));
        let mut arm = base.clone();
        if change.is_some() {
            arm.write(
                Val::Unit,
                Val::Bits(B64::new(BASE, 64)),
                Val::Bits(B64::new(0x41, 8)),
                &mut solver,
                None,
                WriteOpts::default(),
            )
            .unwrap();
        } else {
            arm = Memory::new();
            arm.add_region(Region::Custom(BASE..BASE + 1, Box::new(symbolic_device(&mut solver, None))));
        }
        let base = Arc::new(base);
        let arm = Arc::new(arm);
        let next_symbol = solver.next_join_symbol();
        let failure = catch_unwind(AssertUnwindSafe(|| {
            Memory::join_symbolic_state(&mut base.clone(), &base, &arm, &mut solver, cond, info());
        }))
        .expect_err("须立即拒绝违反固定布局的区域臂");
        let text = failure
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| failure.downcast_ref::<&str>().copied())
            .unwrap();
        assert!(text.contains(message), "{text}");
        assert_eq!(solver.next_join_symbol(), next_symbol);
    }
}

#[test]
fn region_symbolic_tags_join_and_roll_back() {
    memory_join_and_rollback(true);
}

#[test]
fn 顺序内存的独占写同时提交数据与标签() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let mut memory = crate::memory::Memory::new();
        crate::memory::install_seq_memory(&mut memory, 64, &mut solver, false);
        let address = Val::Bits(B64::new(BASE, 64));
        memory
            .write(
                Val::Unit,
                address.clone(),
                Val::Bits(B64::new(0x37, 8)),
                &mut solver,
                Some(Val::Bits(B64::new(1, 1))),
                WriteOpts::default(),
            )
            .unwrap();
        let Val::Symbolic(commit) = memory
            .write(
                Val::Unit,
                address.clone(),
                Val::Bits(B64::new(0x42, 8)),
                &mut solver,
                Some(Val::Bits(B64::new(0, 1))),
                WriteOpts::exclusive(),
            )
            .unwrap()
        else {
            panic!("独占写须返回符号提交条件")
        };
        let Val::Struct(pair) =
            memory.read(Val::Unit, address, Val::I128(1), &mut solver, true, ReadOpts::default()).unwrap()
        else {
            panic!("带标签读须交付数据与标签")
        };
        let ctx = Context::new(Config::new());
        let point = checkpoint(&mut solver);
        for (committed, data, tag) in [(false, 0x37, 1), (true, 0x42, 0)] {
            let mut verify = Solver::from_checkpoint(&ctx, point.clone());
            assert_direction(&mut verify, commit, committed);
            assert_equivalent(&mut verify, smt_value(&pair[&BV_BIT_LEFT], info()).unwrap(), bits64(data, 8));
            assert_equivalent(&mut verify, smt_value(&pair[&BV_BIT_RIGHT], info()).unwrap(), bits64(tag, 1));
        }
    }
}

fn memory_join_and_rollback(tags: bool) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        for rollback in [false, true] {
            let mut config = Config::new();
            config.solver_options.no_smt = no_smt;
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let cond = solver.declare_const(smtlib::Ty::Bool, info());
            let [input, dst, address_id] = [2940, 2941, 2943].map(test_name);
            let address = Exp::Bits(B64::new(BASE, 64));
            let (left, right) = if tags {
                (
                    Instr::PrimopVariadic(
                        Loc::Id(dst),
                        primop::variadic_primops()["platform_write_tag"],
                        vec![Exp::Unit, address, Exp::Bits(B64::new(0, 1))],
                        info(),
                    ),
                    tagged_store(dst, 0x42),
                )
            } else {
                (
                    store(dst, Exp::Id(address_id), 1, 0x41),
                    exclusive_store("platform_write_mem_exclusive", dst, BASE, Exp::Bits(B64::new(0x42, 8))),
                )
            };
            let mut frame = make_frame(vec![
                Instr::Jump(Exp::Id(input), 4, info()),
                left,
                if tags { read_byte_and_tag(RETURN) } else { Instr::Copy(Loc::Id(RETURN), Exp::Id(dst), info()) },
                Instr::Goto(7),
                right,
                if tags { read_byte_and_tag(RETURN) } else { Instr::Copy(Loc::Id(RETURN), Exp::Id(dst), info()) },
                if rollback { store(dst, Exp::Bits(B64::new(BASE + 8, 64)), 1, 0x43) } else { Instr::Goto(7) },
                Instr::End,
            ]);
            let device_address = solver.define_bitvector(bits64(BASE, 64), info());
            frame.vars_mut().extend([
                (input, UVal::Init(Val::Symbolic(cond))),
                (dst, UVal::Init(Val::Bool(false))),
                (address_id, UVal::Init(Val::Symbolic(device_address))),
                (RETURN, UVal::Init(Val::Unit)),
            ]);
            if tags {
                crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
                frame
                    .memory_mut()
                    .write(
                        Val::Unit,
                        Val::Bits(B64::new(BASE, 64)),
                        Val::Bits(B64::new(0x37, 8)),
                        &mut solver,
                        Some(Val::Bits(B64::new(1, 1))),
                        WriteOpts::default(),
                    )
                    .unwrap();
            } else {
                add_symbolic_device(&mut frame, &mut solver);
                assert_eq!(frame.memory().ram_version(), None);
            }
            let attempts = Arc::new(AtomicUsize::new(0));
            if rollback {
                frame.memory_mut().add_region(crate::memory::Region::Custom(
                    BASE + 8..BASE + 9,
                    Box::new(CountingDevice(attempts.clone())),
                ));
            }
            let mut state =
                TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
            state.speculation_stats = speculation::SpeculationStats::new(true);
            try_write_fixture(cond, 4, rollback, &mut frame, &state, &empty_shared_state(), &mut solver);
            assert_eq!(attempts.load(Ordering::Relaxed), 0);
            let pair = tags.then(|| {
                let Val::Struct(pair) = frame
                    .memory()
                    .read(
                        Val::Unit,
                        Val::Bits(B64::new(BASE, 64)),
                        Val::I128(1),
                        &mut solver,
                        true,
                        ReadOpts::default(),
                    )
                    .unwrap()
                else {
                    panic!("带标签读必须返回数据与标签")
                };
                pair
            });
            let ctx = Context::new(Config::new());
            let point = checkpoint(&mut solver);
            for direction in [false, true] {
                let mut verify = Solver::from_checkpoint(&ctx, point.clone());
                assert_direction(&mut verify, cond, direction);
                if let Some(pair) = &pair {
                    let byte = bits64(if direction && !rollback { 0x42 } else { 0x37 }, 8);
                    let tag = bits64(u64::from(direction || rollback), 1);
                    assert_equivalent(&mut verify, smt_value(&pair[&BV_BIT_LEFT], info()).unwrap(), byte.clone());
                    assert_equivalent(&mut verify, smt_value(&pair[&BV_BIT_RIGHT], info()).unwrap(), tag.clone());
                    if !rollback {
                        let UVal::Init(Val::Struct(arm_read)) = &frame.vars()[&RETURN] else {
                            panic!("区域须交付本臂的标签读");
                        };
                        assert_equivalent(&mut verify, smt_value(&arm_read[&BV_BIT_LEFT], info()).unwrap(), byte);
                        assert_equivalent(&mut verify, smt_value(&arm_read[&BV_BIT_RIGHT], info()).unwrap(), tag);
                    }
                } else {
                    let slots = if rollback {
                        [0x11, 0x22]
                    } else if direction {
                        [0x11, 0x42]
                    } else {
                        [0x41, 0x22]
                    };
                    assert_device_slots(&frame, &mut verify, slots);
                    if !rollback {
                        let mut selected = frame.clone();
                        region_merge::specialize::branch(&mut selected, &mut verify, &Formula::Var(cond), direction);
                        let device = selected.memory().in_custom_region(BASE).unwrap();
                        for (index, value) in slots.into_iter().enumerate() {
                            assert_eq!(
                                verify.structural_bits(device.symbolic_state()[index].symbol).unwrap(),
                                B64::new(value, 8).to_vec()
                            );
                        }
                    }
                    let (expected, committed): (&[_], _) = match (rollback, direction) {
                        (true, _) => (&[], None),
                        (false, false) => (&[(Access::Write, BASE, 1, 0x41)], None),
                        (false, true) => {
                            let UVal::Init(result) = &frame.vars()[&RETURN] else {
                                panic!("区域须交付写返回值")
                            };
                            (&[(Access::Exclusive, BASE, 1, 0x42)], Some(smt_value(result, info()).unwrap()))
                        }
                    };
                    assert_memory_events(&mut verify, point.trace().as_ref().unwrap(), expected, committed.as_ref());
                }
            }
        }
    }
}

fn try_write_fixture<'ir>(
    cond: Sym,
    target: usize,
    rollback: bool,
    frame: &mut LocalFrame<'ir, B64>,
    state: &TaskState<B64>,
    shared: &SharedState<'ir, B64>,
    solver: &mut Solver<B64>,
) {
    let queue = Worker::new_lifo();
    let result = region_merge::try_region(
        cond,
        target,
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        frame,
        state,
        shared,
        solver,
        info(),
    )
    .unwrap();
    if rollback {
        assert!(matches!(result, region_merge::RegionResult::Rejected));
        assert_eq!(state.speculation_stats().reject_json()["reason_counts"]["SpeculativeRejectReason::HostIo"], 1);
    } else {
        assert!(matches!(result, region_merge::RegionResult::Merged));
    }
    assert!(queue.is_empty());
    assert_eq!(solver.transaction_depth(), 0);
}

fn assert_direction(solver: &mut Solver<B64>, cond: Sym, direction: bool) {
    solver.assert(if direction { Formula::Var(cond) } else { Formula::Not(Box::new(Formula::Var(cond))) });
    assert_eq!(solver.check_sat(info()), SmtResult::Sat);
}

#[test]
fn region_toml_reset_joins_and_rolls_back() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let (mut shared, regs, _) = shared_state_and_bindings_from_ir("register zfixed : %bool\nregister zfresh : %bool");
    let fixed = shared.symtab.lookup("zfixed");
    let fresh = shared.symtab.lookup("zfresh");
    shared.reset_registers = crate::config::toml_reset_registers(
        &toml::from_str("fixed = true\nfresh = 'undefined : %bool'").unwrap(),
        &shared.symtab,
        &shared.type_info,
    )
    .unwrap();
    for no_smt in [false, true] {
        for rollback in [false, true] {
            let mut config = Config::new();
            config.solver_options.no_smt = no_smt;
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let cond = solver.declare_const(smtlib::Ty::Bool, info());
            let input = test_name(2942);
            let mut frame = make_frame(vec![
                Instr::Jump(Exp::Id(input), 2, info()),
                Instr::Goto(3),
                Instr::Call(Loc::Id(RETURN), false, RESET_REGISTERS, vec![], info()),
                Instr::End,
            ]);
            frame.vars_mut().extend([(input, UVal::Init(Val::Symbolic(cond))), (RETURN, UVal::Init(Val::Unit))]);
            frame.add_regs(&regs);
            for reg in [fixed, fresh] {
                frame.regs_mut().assign(reg, Val::Bool(false), &shared);
            }
            let attempts = Arc::new(AtomicUsize::new(0));
            let mut state =
                TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
            if rollback {
                let attempts = attempts.clone();
                let reset: crate::ir::Reset<B64> = Arc::new(move |_, _, _| {
                    attempts.fetch_add(1, Ordering::Relaxed);
                    Ok(Val::Bool(true))
                });
                state = state.with_reset_registers(HashMap::from([(Loc::Id(fresh), reset)]));
            }
            state.speculation_stats = speculation::SpeculationStats::new(true);
            try_write_fixture(cond, 2, rollback, &mut frame, &state, &shared, &mut solver);
            assert_eq!(attempts.load(Ordering::Relaxed), 0);
            let ctx = Context::new(Config::new());
            let point = checkpoint(&mut solver);
            for direction in [false, true] {
                let mut verify = Solver::from_checkpoint(&ctx, point.clone());
                assert_direction(&mut verify, cond, direction);
                let trace = point.trace().as_ref().unwrap();
                let events: Vec<_> = trace
                    .events_with_guards_rev()
                    .filter_map(|(event, guard)| {
                        let Event::AssumeReg(reg, _, value) = event else { return None };
                        if guard.is_some_and(|guard| verify.check_sat_with(guard, info()) == SmtResult::Unsat) {
                            return None;
                        }
                        Some((*reg, value.clone()))
                    })
                    .collect();
                let mut read = |reg| {
                    get_loc_and_initialize(
                        &Loc::Id(reg),
                        cost::make_mut(&mut frame.local_state),
                        &shared,
                        &mut verify,
                        &mut Vec::new(),
                        info(),
                        false,
                    )
                    .unwrap()
                };
                let fixed_value = read(fixed);
                let fresh_value = read(fresh);
                assert_equivalent(
                    &mut verify,
                    smt_value(&fixed_value, info()).unwrap(),
                    Formula::Bool(direction && !rollback),
                );
                if direction && !rollback {
                    let [(reg, Val::Symbolic(symbol)), (constant, Val::Bool(true))] = events.as_slice() else {
                        panic!("缺少精确的重置事件：{events:?}")
                    };
                    assert_eq!((*reg, *constant), (fresh, fixed));
                    assert_equivalent(&mut verify, smt_value(&fresh_value, info()).unwrap(), Formula::Var(*symbol));
                    assert_eq!(verify.check_sat_with(&Formula::Var(*symbol), info()), SmtResult::Sat);
                    assert_eq!(
                        verify.check_sat_with(&Formula::Not(Box::new(Formula::Var(*symbol))), info()),
                        SmtResult::Sat
                    );
                } else {
                    assert!(events.is_empty());
                    assert_equivalent(&mut verify, smt_value(&fresh_value, info()).unwrap(), Formula::Bool(false));
                }
            }
        }
    }
}

#[test]
fn effects155_empty_tagged_data_dispatches_to_device() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let writes = Arc::new(AtomicUsize::new(0));
    let mut frame = make_frame(vec![Instr::End]);
    frame
        .memory_mut()
        .add_region(crate::memory::Region::Custom(BASE..BASE + 1, Box::new(CountingDevice(writes.clone()))));
    let address = Val::Bits(B64::new(BASE, 64));
    let tag = Val::Bits(B64::new(1, 1));
    let primitives = primop::variadic_primops();
    let data_args = vec![Val::Unit, address.clone(), Val::I128(0), Val::Bits(B64::zero_width()), tag.clone()];
    let region = Arc::new(crate::ir::regions::Region {
        branch_pc: 0,
        has_back_edge: false,
        join: crate::ir::regions::RegionPoint::FunctionExit,
        nodes: Default::default(),
        kind: crate::ir::regions::RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let mut speculative =
        region_merge::prepare_region_base(&frame, &region, 1, crate::config::MergeMode::Adaptive, info());
    assert!(matches!(
        primitives["platform_write_memt"](data_args.clone(), &mut solver, &mut speculative, info()),
        Err(ExecError::SpeculativeReject { reason: SpeculativeRejectReason::HostIo, .. })
    ));
    let tag_args = vec![Val::Unit, address, tag];
    assert!(matches!(
        primitives["platform_write_tag"](tag_args.clone(), &mut solver, &mut speculative, info()),
        Err(ExecError::SpeculativeReject { reason: SpeculativeRejectReason::HostIo, .. })
    ));
    assert_eq!(writes.load(Ordering::Relaxed), 0);
    assert_eq!(
        primitives["platform_write_memt"](data_args, &mut solver, &mut frame, info()).unwrap(),
        Val::Bool(false)
    );
    assert_eq!(primitives["platform_write_tag"](tag_args, &mut solver, &mut frame, info()).unwrap(), Val::Bool(false));
    assert_eq!(writes.load(Ordering::Relaxed), 2);
    assert!(solver.trace().events_with_guards_rev().all(|(event, _)| !event.is_memory_write()));
}

#[test]
fn effects155_no_smt_excluded_writes_report_ordered_events() {
    if !crate::run_in_test_process(concat!(module_path!(), "::effects155_no_smt_excluded_writes_report_ordered_events"))
    {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for sequential in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = true;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let fault = solver.declare_const(smtlib::Ty::Bool, info());
        let good_address = solver.define_bitvector(bits64(BASE, 64), info());
        let bad_address = solver.define_bitvector(bits64(BASE + 8, 64), info());
        let [input, good, bad, dst] = [9044, 9045, 9046, 9047].map(test_name);
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(input), 4, info()),
            store(dst, Exp::Id(good), 1, 0xA0),
            store(dst, Exp::Id(good), 1, 0xB0),
            Instr::Goto(7),
            store(dst, Exp::Id(good), 1, 0xC0),
            store(dst, Exp::Id(bad), 1, 0xD0),
            Instr::Goto(7),
            Instr::End,
        ]);
        frame.vars_mut().extend([
            (input, UVal::Init(Val::Symbolic(fault))),
            (good, UVal::Init(Val::Symbolic(good_address))),
            (bad, UVal::Init(Val::Symbolic(bad_address))),
            (dst, UVal::Init(Val::Bool(false))),
            (RETURN, UVal::Init(Val::Bool(true))),
        ]);
        frame.memory_mut().add_excluded_region(BASE + 8..BASE + 9);
        if sequential {
            crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
        }
        let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
        let outcomes = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &empty_shared_state(),
            &outcomes,
            &|_, _, result, _, mut solver, outcomes| {
                let (failed, expected): (_, &[_]) = match result {
                    Ok((Run::Finished(Val::Bool(true)), _)) => {
                        (false, &[(Access::Write, BASE, 1, 0xA0), (Access::Write, BASE, 1, 0xB0)])
                    }
                    Ok((Run::Dead, _)) => return,
                    other => panic!("需交付正常写入或判死：{:?}", other.err().map(|(e, _)| e)),
                };
                let point = checkpoint(&mut solver);
                let verify_context = Context::new(Config::new());
                let mut verify = Solver::from_checkpoint(&verify_context, point.clone());
                assert_memory_events(&mut verify, point.trace().as_ref().unwrap(), expected, None);
                assert_equivalent(&mut verify, Formula::Var(fault), Formula::Bool(failed));
                outcomes.lock().unwrap().push(failed);
            },
        );
        let mut outcomes = outcomes.into_inner().unwrap();
        outcomes.sort_unstable();
        assert_eq!(outcomes, [false]);
    }
}

#[derive(Clone, Debug)]
struct FailingWriteDevice;

impl crate::memory::CustomRegion<B64> for FailingWriteDevice {
    fn read(&self, _: Val<B64>, _: u64, _: u32, _: &mut Solver<B64>, _: bool) -> Result<Val<B64>, ExecError> {
        panic!("此夹具只检查设备写入错误")
    }

    fn write_effect(&self, _: &crate::memory::WriteRequest<B64>) -> crate::memory::WriteEffect {
        crate::memory::WriteEffect::Symbolic
    }

    fn write(
        &mut self,
        _: crate::memory::WriteRequest<B64>,
        _: u64,
        _: &mut Solver<B64>,
    ) -> Result<Val<B64>, ExecError> {
        Err(ExecError::BadWrite("custom write fault"))
    }

    fn initial_value(&self, _: u64, _: u32) -> Option<B64> {
        None
    }

    fn region_name(&self) -> &'static str {
        "failing write device"
    }

    fn clone_dyn(&self) -> Box<dyn Send + Sync + crate::memory::CustomRegion<B64>> {
        Box::new(self.clone())
    }
}

impl crate::memory::CustomRegion<B64> for CountingDevice {
    fn read(&self, _: Val<B64>, _: u64, _: u32, _: &mut Solver<B64>, _: bool) -> Result<Val<B64>, ExecError> {
        panic!("此夹具只检查设备写入")
    }

    fn write(
        &mut self,
        _: crate::memory::WriteRequest<B64>,
        _: u64,
        _: &mut Solver<B64>,
    ) -> Result<Val<B64>, ExecError> {
        self.0.fetch_add(1, Ordering::Relaxed);
        Ok(Val::Bool(false))
    }

    fn initial_value(&self, _: u64, _: u32) -> Option<B64> {
        None
    }

    fn region_name(&self) -> &'static str {
        "fixture device"
    }

    fn clone_dyn(&self) -> Box<dyn Send + Sync + crate::memory::CustomRegion<B64>> {
        Box::new(self.clone())
    }
}

fn add_symbolic_device(frame: &mut LocalFrame<'_, B64>, solver: &mut Solver<B64>) {
    frame
        .memory_mut()
        .add_region(crate::memory::Region::Custom(BASE..BASE + 1, Box::new(symbolic_device(solver, None))));
}

pub(super) fn add_symbolic_device_with_invalid_sort(frame: &mut LocalFrame<'_, B64>, symbol: Sym) {
    let slot = crate::memory::SymbolicMemorySlot::new("ordinary", smtlib::Ty::BitVec(8), symbol);
    let device = SymbolicWriteDevice(vec![slot], None);
    frame.memory_mut().add_region(crate::memory::Region::Custom(BASE..BASE + 1, Box::new(device)));
}

fn symbolic_device(solver: &mut Solver<B64>, change: Option<LayoutChange>) -> SymbolicWriteDevice {
    let slots = [("ordinary", 0x11), ("exclusive", 0x22)]
        .into_iter()
        .map(|(name, value)| {
            let symbol = solver.define_bitvector(bits64(value, 8), info());
            crate::memory::SymbolicMemorySlot::new(name, smtlib::Ty::BitVec(8), symbol)
        })
        .collect();
    SymbolicWriteDevice(slots, change)
}

fn assert_device_slots(frame: &LocalFrame<'_, B64>, solver: &mut Solver<B64>, expected: [u64; 2]) {
    let device = frame.memory().in_custom_region(BASE).unwrap();
    assert_eq!(device.symbolic_state().len(), expected.len());
    for (slot, value) in device.symbolic_state().iter().zip(expected) {
        assert_equivalent(solver, Formula::Var(slot.symbol), bits64(value, 8));
    }
}

#[test]
fn 窄符号地址的纯标签写跳过不可达设备() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let narrow = solver.declare_bitvector(8, info());
        let widened = solver.define_bitvector(Formula::ZeroExtend(56, Box::new(Formula::Var(narrow))), info());
        let mut memory = crate::memory::Memory::new();
        let calls = Arc::new(AtomicUsize::new(0));
        memory.add_region(crate::memory::Region::Custom(BASE..BASE + 1, Box::new(CountingDevice(calls.clone()))));
        let tag = Val::Bits(B64::new(1, 1));
        let results = [narrow, widened].map(|address| {
            let Val::Symbolic(result) =
                memory.write_tag(Val::Unit, Val::Symbolic(address), tag.clone(), &mut solver).unwrap()
            else {
                panic!("纯标签写应返回符号布尔值")
            };
            assert!(solver.is_bool(result));
            (result, address, &tag)
        });
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        let trace = solver.trace();
        let writes: Vec<_> = trace.events_with_guards_rev().filter(|(event, _)| event.is_memory_write()).collect();
        assert_eq!(writes.len(), results.len());
        for ((event, guard), expected) in writes.into_iter().rev().zip(results) {
            let Event::WriteMem {
                value, address: Val::Symbolic(actual), bytes: 0, tag_value: Some(actual_tag), ..
            } = event
            else {
                panic!("应记录零字节标签写事件")
            };
            assert!(guard.is_none());
            assert_eq!((*value, *actual, actual_tag), expected);
        }
    }
}

#[test]
fn region_memory_write_barriers_roll_back_before_device_write() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let shared = empty_shared_state();
    let plain = TaskState::new();
    let dst = test_name(2910);
    let guard_id = test_name(2911);
    let concrete = |n| Exp::Bits(B64::new(n, 64));
    for exclusive in [false, true] {
        let mut state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
        state.speculation_stats = speculation::SpeculationStats::new(true);
        let attempts = Arc::new(AtomicUsize::new(0));
        let mut solver = Solver::<B64>::new(&context);
        let cond = solver.declare_const(smtlib::Ty::Bool, info());
        let blocked = if exclusive {
            Instr::PrimopVariadic(
                Loc::Id(dst),
                primop::variadic_primops()["platform_write_mem_exclusive"],
                vec![Exp::Unit, Exp::I128(64), concrete(BASE + 8), Exp::I128(1), Exp::Bits(B64::new(7, 8))],
                info(),
            )
        } else {
            store(dst, concrete(BASE + 8), 1, 0xFF)
        };
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(guard_id), 2, info()),
            Instr::Goto(4),
            store(dst, concrete(BASE), 1, 0xAA),
            blocked,
            Instr::Copy(Loc::Id(RETURN), Exp::Id(dst), info()),
            Instr::End,
        ]);
        frame.vars_mut().insert(guard_id, UVal::Init(Val::Symbolic(cond)));
        frame.vars_mut().insert(dst, UVal::Init(Val::Bool(false)));
        frame
            .memory_mut()
            .add_region(crate::memory::Region::Custom(BASE + 8..BASE + 16, Box::new(CountingDevice(attempts.clone()))));
        frame.memory_mut().add_concrete_region(BASE..BASE + 8, HashMap::from([(BASE + 4, 0x5A)]));
        crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
        let version = frame.memory().ram_version().unwrap();
        let queue = Worker::new_lifo();
        let sink = SingleForkSink { queue: &queue };
        let result = region_merge::try_region(
            cond,
            2,
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &sink,
            &mut frame,
            &state,
            &shared,
            &mut solver,
            info(),
        );
        assert!(matches!(result, Ok(region_merge::RegionResult::Rejected)));
        assert_eq!(
            state.speculation_stats().reject_json()["reason_counts"]["SpeculativeRejectReason::HostIo"].as_u64(),
            Some(1)
        );
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(attempts.load(Ordering::Relaxed), 0);
        assert_eq!(frame.memory().ram_version(), Some(version));
        assert!(solver.trace().to_vec().iter().all(|event| !event.is_memory_write()));
        assert!(queue.is_empty());

        let mut frame = frame;
        solver.assert(smtlib::Exp::Var(cond));
        let mut fraction = Fraction::one();
        let result = run_loop(
            0,
            TaskId::fresh(),
            &mut fraction,
            PathTimeout::unlimited(),
            None,
            &sink,
            &mut frame,
            &plain,
            &shared,
            &mut solver,
        )
        .unwrap();
        assert!(matches!(result, Run::Finished(Val::Bool(false))));
        assert_eq!(attempts.load(Ordering::Relaxed), 1);
        assert_eq!(solver.trace().to_vec().iter().filter(|event| event.is_memory_write()).count(), 1);
    }
}
