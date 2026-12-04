use super::*;
use crate::config::MergeStrategy;
use crate::smt::{smtlib::bits64, Model};

const BASE: u64 = 0x1000;

fn store(dst: Name, address: Exp<Name>, bytes: u32, value: u64) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(dst),
        primop::variadic_primops()["platform_write_mem"],
        vec![Exp::Unit, Exp::I128(64), address, Exp::I128(i128::from(bytes)), Exp::Bits(B64::new(value, 8 * bytes))],
        info(),
    )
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
            let mut limits =
                ExecutionLimits::default().with_path_merging(strategy.is_some()).with_region_global_state(true);
            if let Some(strategy) = strategy {
                limits.merge_strategy = strategy;
            }
            let state = TaskState::new().with_execution_limits(limits);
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
    use smtlib::Exp::{Bool, Eq, Neq, Var};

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
        let read = |destination, addr| {
            Instr::PrimopVariadic(
                Loc::Id(destination),
                primop::variadic_primops()["read_mem"],
                vec![Exp::Unit, Exp::I128(64), address(addr), Exp::I128(1)],
                info(),
            )
        };
        let body = vec![
            Instr::PrimopVariadic(
                Loc::Id(RETURN),
                primop::variadic_primops()[primitive],
                vec![Exp::Unit, Exp::I128(64), address(BASE), Exp::I128(1), Exp::Id(data)],
                info(),
            ),
            Instr::End,
        ];
        shared.functions.insert(callee, (vec![(data, &Ty::Bits(8))], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(fault_id), 10, info()),
            read(prefix, BASE + 1),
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
            read(RETURN, BASE),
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
        let state = TaskState::new()
            .with_execution_limits(ExecutionLimits::default().with_path_merging(true).with_region_global_state(true));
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
        let prefix_read = ('r', 0x1001, 1, 0xB2);
        let initial_read = ('r', 0x1000, 1, 0x11);
        let write = ('w', 0x1000, 1, 0xA0);
        let exclusive = ('x', 0x1000, 1, 0xB2);
        for (faulted, matched, committed, status, ram, expected) in [
            (true, false, false, 7, 0x11, vec![initial_read]),
            (true, true, false, 7, 0x11, vec![initial_read]),
            (false, false, false, 3, 0x11, vec![prefix_read, initial_read]),
            (false, true, false, 1, 0xA0, vec![prefix_read, write, exclusive, ('r', 0x1000, 1, 0xA0)]),
            (false, true, true, 1, 0xB2, vec![prefix_read, write, exclusive, ('r', 0x1000, 1, 0xB2)]),
        ] {
            let mut verify = Solver::from_checkpoint(&context, point.clone());
            verify.assert(Eq(Box::new(Var(fault)), Box::new(Bool(faulted))));
            verify.assert(Eq(Box::new(Var(hit)), Box::new(Bool(matched))));
            let success_differs = Neq(Box::new(wrote.clone()), Box::new(Bool(committed)));
            if faulted || !matched {
                assert_eq!(verify.check_sat_with(&success_differs, info()), SmtResult::Unsat);
            }
            verify.assert(Eq(Box::new(wrote.clone()), Box::new(Bool(committed))));
            assert_eq!(verify.check_sat(info()), SmtResult::Sat);
            for (actual, expected) in [(status_value.clone(), status), (final_value.clone(), ram)] {
                let differs = Neq(Box::new(actual), Box::new(bits64(expected, 8)));
                assert_eq!(verify.check_sat_with(&differs, info()), SmtResult::Unsat);
            }
            let mut model = Model::new(&mut verify);
            model.set_complete_model(true);
            let mut events = Vec::new();
            for (event, guard) in point.trace().as_ref().unwrap().events_with_guards_rev() {
                let (kind, address, bytes, data) = match event {
                    Event::ReadMem { address, bytes, value, .. } => ('r', address, bytes, value),
                    Event::WriteMem { address, bytes, data, opts, .. } => {
                        (if opts.is_exclusive() { 'x' } else { 'w' }, address, bytes, data)
                    }
                    _ => continue,
                };
                if let Some(guard) = guard {
                    if model.get_exp(guard).unwrap().unwrap_exp() == Bool(false) {
                        continue;
                    }
                }
                let concrete = |value, model: &mut Model<'_, B64>| {
                    let Val::Bits(bits) = model.get_val(value).unwrap() else {
                        panic!("访存事件必须可具体化")
                    };
                    bits.lower_u64()
                };
                events.push((kind, concrete(address, &mut model), *bytes, concrete(data, &mut model)));
            }
            events.reverse();
            assert_eq!(events, expected, "{primitive} fault={faulted} hit={matched} success={committed}");
        }
    }
}

#[derive(Clone)]
struct CountingDevice(Arc<AtomicUsize>);

impl crate::memory::CustomRegion<B64> for CountingDevice {
    fn read(&self, _: Val<B64>, _: u64, _: u32, _: &mut Solver<B64>, _: bool) -> Result<Val<B64>, ExecError> {
        panic!("此夹具只检查设备写入")
    }

    fn write(
        &mut self,
        _: Val<B64>,
        _: u64,
        _: Val<B64>,
        _: &mut Solver<B64>,
        _: Option<Val<B64>>,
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
        let mut state = TaskState::new()
            .with_execution_limits(ExecutionLimits::default().with_path_merging(true).with_region_global_state(true));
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
            state.speculation_stats().reject_json()["reason_counts"]["SpeculativeRejectReason::StateEffect"].as_u64(),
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
