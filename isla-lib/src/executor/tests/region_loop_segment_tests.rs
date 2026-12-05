//! 有限逐项搜索带提前返回：切段必须保存全部输入/结果关系及完整状态。
use super::*;

pub(super) fn segment_paths(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    budget: usize,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>),
) -> Vec<Path> {
    segment_paths_with_solver(
        instrs,
        shared,
        inputs,
        limits,
        Some(budget),
        memory,
        |frame, _| configure(frame),
        |_, _| {},
    )
}

pub(super) fn segment_paths_with_solver(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    budget: Option<usize>,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>, &mut Solver<B64>),
    observe: impl Fn(&LocalFrame<'static, B64>, &mut Path) + Sync + 'static,
) -> Vec<Path> {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut frame = make_frame(instrs);
    frame.set_memory(memory);
    frame.function_name = TOP_LEVEL_LET;
    for (name, ty) in &shared.registers {
        frame.regs_mut().insert(*name, false, UVal::Uninit(Box::leak(Box::new(ty.clone()))));
    }
    for index in 0..inputs {
        let symbol = solver.declare_const(smtlib::Ty::Bool, info());
        frame.vars_mut().insert(test_name(900 + index as u32), UVal::Init(Val::Symbolic(symbol)));
    }
    configure(&mut frame, &mut solver);
    let state = TaskState::new().with_execution_limits(limits);
    let state = match budget {
        Some(budget) => state.with_region_step_budget(budget),
        None => state,
    };
    let output = Mutex::new(Vec::new());
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        shared,
        &output,
        &move |_, _, result, _, mut solver, output| match result {
            Ok((Run::Finished(value), frame)) => match solver.check_sat(info()) {
                SmtResult::Sat => {
                    let mut path = Path {
                        exception: frame.get_exception().map(|(value, _)| value.clone()),
                        records: frame.region_merge_records().clone(),
                        value,
                        events: solver.trace().to_vec().into_iter().rev().cloned().collect(),
                        variables: frame.vars().clone(),
                        registers: frame.regs().clone(),
                        lets: frame.lets().clone(),
                        checkpoint: checkpoint(&mut solver),
                    };
                    observe(&frame, &mut path);
                    output.lock().unwrap().push(path);
                }
                SmtResult::Unsat => (),
                result => panic!("完成路径的可满足性查询失败：{result:?}"),
            },
            Ok((Run::Dead, _)) | Err((ExecError::AssertionFailure(..), _)) => (),
            Err((ExecError::Type(..), _)) if solver.check_sat(info()).is_unsat().unwrap() => (),
            Err((error, _)) => panic!("差分执行失败：{error:?}"),
            _ => panic!("差分执行未正常返回"),
        },
    );
    output.into_inner().unwrap()
}

#[path = "region_loop_shapes_tests.rs"]
mod shapes;

#[path = "loop_record_retention_tests.rs"]
mod record_retention;

pub(super) fn scan_program(
    counter: Name,
    choices: Name,
    choice: Name,
    n: usize,
    reg: Option<Name>,
) -> Vec<Instr<Name, B64>> {
    let mut code = vec![
        Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
        Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I128(n as i128)]), 9, info()),
        Instr::PrimopBinary(
            Loc::Id(choice),
            primop::binary_primops()["vector_access"],
            Exp::Id(choices),
            Exp::Id(counter),
            info(),
        ),
        Instr::Jump(Exp::Id(choice), 7, info()),
        Instr::PrimopBinary(
            Loc::Id(counter),
            primop::binary_primops()["add_int"],
            Exp::Id(counter),
            Exp::I128(1),
            info(),
        ),
        Instr::Goto(1),
        Instr::Arbitrary,
        Instr::Copy(Loc::Id(RETURN), Exp::Id(counter), info()),
        Instr::Goto(11),
        Instr::Copy(Loc::Id(RETURN), Exp::I128(n as i128), info()),
        Instr::Goto(11),
        Instr::End,
    ];
    if let Some(reg) = reg {
        // 在读取本轮判断前写状态；修正受插入影响的全部目标。
        code.insert(2, Instr::Copy(Loc::Id(reg), Exp::Id(counter), info()));
        for instr in &mut code {
            match instr {
                Instr::Jump(_, target, _) | Instr::Goto(target) if *target >= 2 => *target += 1,
                _ => (),
            }
        }
    }
    code
}
fn scan_paths(
    shared: &SharedState<'static, B64>,
    n: usize,
    budget: usize,
    merge: bool,
    reg: Option<Name>,
) -> Vec<Path> {
    scan_paths_with_limits(shared, n, budget, reg, ExecutionLimits::default().with_path_merging(merge))
}

pub(super) fn scan_paths_with_limits(
    shared: &SharedState<'static, B64>,
    n: usize,
    budget: usize,
    reg: Option<Name>,
    limits: ExecutionLimits,
) -> Vec<Path> {
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    segment_paths(
        scan_program(counter, choices, choice, n, reg),
        shared,
        n,
        limits.with_region_loop_analysis(true),
        budget,
        crate::memory::Memory::new(),
        |frame| {
            let values = (0..n)
                .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                    UVal::Init(v) => v,
                    _ => panic!("输入必须初始化"),
                })
                .collect();
            frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
            frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
            if let Some(reg) = reg {
                frame.regs_mut().assign(reg, Val::I128(-1), shared);
            }
        },
    )
}
pub(super) fn equivalent_scalar_paths(off: &[Path], on: &[Path], n: usize) {
    equivalent_scalar_paths_for_inputs(off, on, std::iter::repeat_n(smtlib::Ty::Bool, n));
}

pub(super) fn equivalent_scalar_paths_for_inputs(
    off: &[Path],
    on: &[Path],
    input_types: impl IntoIterator<Item = smtlib::Ty>,
) {
    use smtlib::Exp::*;
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let inputs = input_types.into_iter().map(|ty| solver.declare_const(ty, info())).collect::<Vec<_>>();
    let result = solver.declare_const(smtlib::Ty::BitVec(128), info());
    let relation = |paths: &[Path], solver: &mut Solver<B64>| {
        let mut covered = Bool(false);
        let mut outputs = Bool(false);
        for path in paths {
            let (condition, value) = import(path, &inputs, solver);
            outputs = Or(
                Box::new(outputs),
                Box::new(And(Box::new(condition.clone()), Box::new(Eq(Box::new(value), Box::new(Var(result)))))),
            );
            covered = Or(Box::new(covered), Box::new(condition));
        }
        (covered, outputs)
    };
    let (a, av) = relation(off, &mut solver);
    let (b, bv) = relation(on, &mut solver);
    assert!(
        solver.check_sat_with(&Neq(Box::new(av), Box::new(bv)), info()).is_unsat().unwrap(),
        "每个输入的首次命中返回值必须相同"
    );
    assert!(
        solver.check_sat_with(&Neq(Box::new(a.clone()), Box::new(b)), info()).is_unsat().unwrap(),
        "不能漏掉继续/返回任一补集"
    );
    assert!(solver.check_sat_with(&Not(Box::new(a)), info()).is_unsat().unwrap());
}

fn run_with_loop_diagnostics(test_path: &str, check: impl FnOnce(&[serde_json::Value])) -> bool {
    let (_, test) = test_path.split_once("::").unwrap();
    let args = ["--exact", test, "--nocapture", "--include-ignored"];
    if std::env::args_os().skip(1).eq(args.map(std::ffi::OsStr::new)) {
        stats::merge_diagnostics::configure("summary").unwrap();
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success() && stdout.contains("test result: ok. 1 passed;"), "{stdout}\n{stderr}");
    let rows = stderr.lines().filter_map(|line| serde_json::from_str(line).ok()).collect::<Vec<_>>();
    check(&rows);
    false
}

/// 按全部固定输入重放事件守卫，并证明每次读取的数据在对应输入下唯一。
fn check_register_reads(paths: &[Path], inputs: &[bool], expected: &[(Name, i128)]) {
    use crate::primop_util::smt_i128;
    use smtlib::Exp::*;
    let context = Context::new(Config::new());
    let mut covered = false;
    for path in paths {
        let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
        for (index, value) in inputs.iter().enumerate() {
            solver.assert(Eq(Box::new(Var(Sym::from_u32(index as u32))), Box::new(Bool(*value))));
        }
        if solver.check_sat(info()).is_unsat().unwrap() {
            continue;
        }
        covered = true;
        let mut reads = Vec::new();
        for (event, guard) in path.checkpoint.trace().as_ref().unwrap().events_with_guards_rev() {
            let mut record = |register, value: &Val<B64>, condition: Formula| {
                if solver.check_sat_with(&condition, info()).is_sat().unwrap() {
                    assert!(solver.check_sat_with(&Not(Box::new(condition)), info()).is_unsat().unwrap());
                    reads.push((register, crate::primop_util::smt_value(value, info()).unwrap()));
                }
            };
            let guard = guard.cloned().unwrap_or(Bool(true));
            match event {
                Event::ReadReg(register, accessors, value) => {
                    assert!(accessors.is_empty());
                    record(*register, value, guard);
                }
                Event::Abstract { name: READ_REGISTER_FROM_VECTOR, primitive: true, args, return_value } => {
                    let [index, Val::Vector(refs), _] = args.as_slice() else { unreachable!() };
                    let index = crate::primop_util::smt_value(index, info()).unwrap();
                    for (slot, reference) in refs.iter().enumerate() {
                        let Val::Ref(register) = reference else { unreachable!() };
                        let selected = Eq(Box::new(index.clone()), Box::new(smtlib::bits64(slot as u64, 1)));
                        record(*register, return_value, And(Box::new(guard.clone()), Box::new(selected)));
                    }
                }
                _ => (),
            }
        }
        assert_eq!(reads.len(), expected.len(), "输入 {inputs:?} 的寄存器读次数");
        for ((register, value), &(expected_register, expected_value)) in reads.into_iter().rev().zip(expected) {
            assert_eq!(register, expected_register, "输入 {inputs:?} 的寄存器读顺序");
            let different = Neq(Box::new(value), Box::new(smt_i128(expected_value)));
            assert!(solver.check_sat_with(&different, info()).is_unsat().unwrap(), "输入 {inputs:?} 的寄存器读值");
        }
    }
    assert!(covered, "必须覆盖输入 {inputs:?}");
}

#[test]
fn loop_can_skip_the_update_and_still_exit_normally() {
    let shared = empty_shared_state();
    let [counter, bound, first, visits, initial, limit, dead] = std::array::from_fn(|i| test_name(2650 + i as u32));
    let copy = |slot, value| Instr::Copy(Loc::Id(slot), value, info());
    let program = vec![
        Instr::Init(counter, Ty::I64, Exp::Id(initial), info()),
        Instr::Init(bound, Ty::I64, Exp::Id(limit), info()),
        Instr::Init(first, Ty::Bool, Exp::Bool(true), info()),
        Instr::Init(visits, Ty::I128, Exp::I128(0), info()),
        Instr::Jump(Exp::Call(Op::Gt, vec![Exp::Id(counter), Exp::Id(bound)]), 12, info()),
        Instr::PrimopBinary(
            Loc::Id(visits),
            primop::binary_primops()["add_int"],
            Exp::Id(visits),
            Exp::I128(1),
            info(),
        ),
        Instr::Jump(Exp::Id(first), 9, info()),
        copy(counter, Exp::Call(Op::Add, vec![Exp::Id(counter), Exp::I64(1)])),
        Instr::Goto(11),
        copy(first, Exp::Bool(false)),
        Instr::Jump(Exp::Id(dead), 14, info()),
        Instr::Goto(4),
        copy(RETURN, Exp::Id(visits)),
        Instr::End,
    ];
    let execute = |merge| {
        let mut limits = ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(merge);
        limits.merge_concrete_values = merge;
        segment_paths_with_solver(
            program.clone(),
            &shared,
            2,
            limits,
            Some(100),
            crate::memory::Memory::new(),
            |frame, solver| {
                for (index, slot) in [initial, limit].into_iter().enumerate() {
                    use smtlib::Exp::*;
                    let value = Ite(
                        Box::new(Var(Sym::from_u32(index as u32))),
                        Box::new(crate::primop_util::smt_i64(1)),
                        Box::new(crate::primop_util::smt_i64(0)),
                    );
                    let value = solver.define_const(value, info());
                    frame.vars_mut().insert(slot, UVal::Init(Val::Symbolic(value)));
                }
                frame.vars_mut().insert(dead, UVal::Init(Val::Bool(false)));
            },
            |_, _| {},
        )
    };
    equivalent_scalar_paths(&execute(false), &execute(true), 2);
}

#[test]
fn finite_controls_match_unfolding_through_aliases_and_register_selection() {
    if !run_with_loop_diagnostics(
        concat!(module_path!(), "::finite_controls_match_unfolding_through_aliases_and_register_selection"),
        |rows| {
            assert!(
                rows.iter().any(|row| row["kind"] == "loop_control_partition"
                    && row["pc"] == 8
                    && row["values"]
                        .as_array()
                        .is_some_and(|values| values.len() == 2
                            && values.iter().all(|v| v.as_str().unwrap().starts_with("Bits(")))),
                "必须按有限寄存器组下标实际拆片"
            );
            assert!(
                rows.iter().any(|row| row["kind"] == "loop_control_partition"
                    && row["pc"] == 8
                    && row["values"].as_array().is_some_and(|values| values
                        .iter()
                        .map(|value| value.as_str().unwrap())
                        .eq(["I128(2)", "I128(3)", "I128(4)"]))),
                "必须将入口组合实际归为二、三、四轮"
            );
        },
    ) {
        return;
    }
    use crate::primop_util::smt_i64;
    let mut shared = empty_shared_state();
    let [counter, bound, base, staged, condition, next, sum, value, bank, start, end, selector] =
        std::array::from_fn(|i| test_name(2600 + i as u32));
    let registers = [shared.symtab.intern("zbank_first"), shared.symtab.intern("zbank_second")];
    for register in registers {
        shared.registers.insert(register, Ty::I128);
    }
    let op = |op, a, b| Exp::Call(op, vec![a, b]);
    let copy = |name, exp| Instr::Copy(Loc::Id(name), exp, info());
    let program = vec![
        Instr::Decl(staged, Ty::Bits(1), info()),
        Instr::Decl(condition, Ty::Bool, info()),
        Instr::Decl(next, Ty::I64, info()),
        Instr::Decl(value, Ty::I128, info()),
        Instr::Init(counter, Ty::I64, Exp::Id(start), info()),
        Instr::Init(bound, Ty::I64, Exp::Id(end), info()),
        Instr::Init(base, Ty::Bits(1), Exp::Id(selector), info()),
        Instr::Init(sum, Ty::I128, Exp::I128(0), info()),
        copy(condition, op(Op::Lteq, Exp::Id(bound), Exp::Id(counter))),
        Instr::Jump(Exp::Id(condition), 11, info()),
        Instr::Goto(20),
        Instr::Jump(input(1), 14, info()),
        copy(staged, Exp::Id(base)),
        Instr::Goto(15),
        copy(staged, op(Op::Bvxor, Exp::Id(base), Exp::Bits(B64::new(1, 1)))),
        Instr::Call(Loc::Id(value), false, READ_REGISTER_FROM_VECTOR, vec![Exp::Id(staged), Exp::Id(bank)], info()),
        Instr::PrimopBinary(Loc::Id(sum), primop::binary_primops()["add_int"], Exp::Id(sum), Exp::Id(value), info()),
        copy(next, op(Op::Sub, Exp::Id(counter), Exp::I64(2))),
        copy(counter, Exp::Id(next)),
        Instr::Goto(8),
        copy(RETURN, Exp::Id(sum)),
        Instr::End,
    ];
    // 寄存器组由初始化器通过已有全局引用向量提供。
    shared.register_banks.insert(bank, 2);
    let execute = |merge| {
        let mut limits = ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(merge);
        limits.merge_concrete_values = merge;
        segment_paths_with_solver(
            program.clone(),
            &shared,
            2,
            limits,
            Some(100),
            crate::memory::Memory::new(),
            |frame, solver| {
                use smtlib::Exp::*;
                for (slot, input, a, b) in [
                    (start, 0, smt_i64(5), smt_i64(7)),
                    (end, 1, smt_i64(0), smt_i64(2)),
                    (selector, 0, Bits64(B64::new(0, 1)), Bits64(B64::new(1, 1))),
                ] {
                    let UVal::Init(Val::Symbolic(flag)) = frame.vars()[&test_name(900 + input)] else { unreachable!() };
                    let value = solver.define_const(Ite(Box::new(Var(flag)), Box::new(a), Box::new(b)), info());
                    frame.vars_mut().insert(slot, UVal::Init(Val::Symbolic(value)));
                }
                frame.lets_mut().insert(bank, UVal::Init(Val::Vector(registers.into_iter().map(Val::Ref).collect())));
                for (register, value) in registers.into_iter().zip([7, 11]) {
                    frame.regs_mut().assign(register, Val::I128(value), &shared);
                }
            },
            |_, _| {},
        )
    };
    let (off, on) = (execute(false), execute(true));
    equivalent_scalar_paths(&off, &on, 2);
    for (inputs, register, value, count) in [
        ([true, true], registers[1], 11, 3),
        ([true, false], registers[0], 7, 2),
        ([false, true], registers[0], 7, 4),
        ([false, false], registers[1], 11, 3),
    ] {
        for paths in [&off, &on] {
            check_register_reads(paths, &inputs, &vec![(register, value); count]);
        }
    }
}

#[test]
fn scalar_produced_loop_and_strided_recursion_match_unfolding() {
    if !run_with_loop_diagnostics(
        concat!(module_path!(), "::scalar_produced_loop_and_strided_recursion_match_unfolding"),
        |rows| {
            assert!(
                rows.iter().any(|row| row["kind"] == "loop_control_shared_prefix"
                    && row["entry"] == 6
                    && row["boundary"] == 7),
                "必须执行并提交标量循环的共用前缀"
            );
            assert!(
                rows.iter().any(|row| row["kind"] == "loop_control_partition"
                    && row["function"] == "recur_stride"
                    && row["pc"] == 9),
                "必须在非单位递减的自调用点实际拆片"
            );
        },
    ) {
        return;
    }
    use crate::primop_util::smt_i64;
    let mut shared = empty_shared_state();
    let [argument, seed, count, accum, value, alias, next, gate, result, wide_result] =
        std::array::from_fn(|i| test_name(2700 + i as u32));
    let [producer, observe, recursive] =
        ["zproduce_scalar", "zobserve_common", "zrecur_stride"].map(|name| shared.symtab.intern(name));
    let register = shared.symtab.intern("zcommon_value");
    shared.registers.insert(register, Ty::I128);
    let copy = |name, exp| Instr::Copy(Loc::Id(name), exp, info());
    let call = |name, function, args| Instr::Call(Loc::Id(name), false, function, args, info());
    let op = |op, a, b| Exp::Call(op, vec![a, b]);
    shared.functions.insert(
        producer,
        (vec![(argument, &Ty::I64)], &Ty::I64, Box::leak(Box::new([copy(RETURN, Exp::Id(argument)), Instr::End]))),
    );
    shared
        .functions
        .insert(observe, (vec![], &Ty::I128, Box::leak(Box::new([copy(RETURN, Exp::Id(register)), Instr::End]))));
    shared.functions.insert(
        recursive,
        (
            vec![(argument, &Ty::I64)],
            &Ty::I64,
            Box::leak(Box::new([
                Instr::Decl(alias, Ty::I64, info()),
                Instr::Decl(gate, Ty::Bool, info()),
                Instr::Decl(next, Ty::I64, info()),
                copy(alias, Exp::Id(argument)),
                copy(gate, op(Op::Gt, Exp::Id(alias), Exp::I64(2))),
                Instr::Jump(Exp::Id(gate), 8, info()),
                copy(RETURN, Exp::Id(alias)),
                Instr::End,
                copy(next, op(Op::Add, Exp::Id(alias), Exp::I64(-3))),
                call(RETURN, recursive, vec![Exp::Id(next)]),
                Instr::End,
            ])),
        ),
    );
    let program = vec![
        Instr::Decl(count, Ty::I64, info()),
        Instr::Decl(value, Ty::I128, info()),
        Instr::Decl(result, Ty::I64, info()),
        Instr::Decl(wide_result, Ty::I128, info()),
        Instr::Init(accum, Ty::I128, Exp::I128(0), info()),
        call(count, producer, vec![Exp::Id(seed)]),
        call(value, observe, vec![]),
        Instr::Jump(op(Op::Eq, Exp::Id(count), Exp::I64(0)), 11, info()),
        Instr::PrimopBinary(
            Loc::Id(accum),
            primop::binary_primops()["add_int"],
            Exp::Id(accum),
            Exp::Id(value),
            info(),
        ),
        copy(count, op(Op::Sub, Exp::Id(count), Exp::I64(1))),
        Instr::Goto(6),
        call(result, recursive, vec![Exp::Id(seed)]),
        Instr::PrimopUnary(Loc::Id(wide_result), primop::unary_primops()["%i64->%i"], Exp::Id(result), info()),
        Instr::PrimopBinary(
            Loc::Id(RETURN),
            primop::binary_primops()["add_int"],
            Exp::Id(accum),
            Exp::Id(wide_result),
            info(),
        ),
        Instr::End,
    ];
    let execute = |merge| {
        let mut limits = ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(merge);
        limits.merge_concrete_values = merge;
        segment_paths_with_solver(
            program.clone(),
            &shared,
            1,
            limits,
            None,
            crate::memory::Memory::new(),
            |frame, solver| {
                use smtlib::Exp::*;
                let UVal::Init(Val::Symbolic(flag)) = frame.vars()[&test_name(900)] else { unreachable!() };
                let value =
                    solver.define_const(Ite(Box::new(Var(flag)), Box::new(smt_i64(5)), Box::new(smt_i64(7))), info());
                frame.vars_mut().insert(seed, UVal::Init(Val::Symbolic(value)));
                frame.regs_mut().assign(register, Val::I128(3), &shared);
            },
            |_, _| {},
        )
    };
    let (off, on) = (execute(false), execute(true));
    equivalent_scalar_paths(&off, &on, 1);
    for (input, count) in [(true, 6), (false, 8)] {
        for paths in [&off, &on] {
            check_register_reads(paths, &[input], &vec![(register, 3); count]);
        }
    }
}
#[test]
fn loop_segment_sixty_four_rounds_keep_first_match_and_reduce_paths() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::loop_segment_sixty_four_rounds_keep_first_match_and_reduce_paths"
    )) {
        return;
    }
    run_deep_region_test(loop_segment_sixty_four_rounds_keep_first_match_and_reduce_paths_body);
}

fn loop_segment_sixty_four_rounds_keep_first_match_and_reduce_paths_body() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let off = scan_paths(&shared, 64, 128, false, None);
    assert_eq!(off.len(), 65);
    shared.execution_stats.reset();
    stats::merge_diagnostics::configure("summary").unwrap();
    let on = scan_paths(&shared, 64, 128, true, None);
    equivalent_scalar_paths(&off, &on, 64);
    assert_eq!(on.len(), 1, "64 轮首个命中扫描分段后的路径数");
    let stats = shared.execution_stats.merge_json();
    stats::merge_diagnostics::configure("off").unwrap();
    assert_eq!(
        stats["failure_reasons"]["SpeculativeRejectReason::StepBudget"].as_u64().unwrap_or(0),
        0,
        "已完成的段不能整体作废"
    );
}
#[test]
fn loop_segment_multiple_real_ends_use_virtual_exit() {
    run_deep_region_test(loop_segment_multiple_real_ends_use_virtual_exit_body);
}

fn loop_segment_multiple_real_ends_use_virtual_exit_body() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let n = 64;
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let mut program = scan_program(counter, choices, choice, n, None);
    program[8] = Instr::End;
    program[10] = Instr::End;
    let run = |merge| {
        segment_paths(
            program.clone(),
            &shared,
            n,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            128,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => unreachable!(),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_scalar_paths(&off, &on, n);
    assert_eq!(on.len(), 1, "多实出口经虚出口分段后的路径数");
    assert!(on.iter().any(|p| p.records.iter().any(|r| r.join == crate::ir::regions::RegionPoint::FunctionExit)));
}

#[test]
fn loop_segment_register_state_and_continue_guard_are_exact() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("ziteration_state");
    shared.registers.insert(reg, Ty::I128);
    let off = scan_paths(&shared, 8, 40, false, Some(reg));
    let counts = [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat].map(|strategy| {
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.merge_strategy = strategy;
        let on = scan_paths_with_limits(&shared, 8, 40, Some(reg), limits);
        equivalent_scalar_paths(&off, &on, 8);
        equivalent_register_paths(&off, &on, 8);
        let mut counts: Vec<_> = on.iter().map(|path| path.records.len()).collect();
        counts.sort_unstable();
        counts
    });
    assert_eq!(counts[0], counts[1], "有限预算下，两组织者必须留下相同数量的前沿和记录");
}
#[test]
fn loop_segment_zero_budget_keeps_ordinary_fallback() {
    let shared = empty_shared_state();
    let off = scan_paths(&shared, 4, 0, false, None);
    let on = scan_paths(&shared, 4, 0, true, None);
    equivalent_scalar_paths(&off, &on, 4);
    assert!(on.iter().all(|p| p.records.is_empty()));
}

#[test]
fn loop_segment_read_only_register_guard_survives_continue() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zguarded_input");
    shared.registers.insert(reg, Ty::Bool);
    let n = 8;
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let mut program = scan_program(counter, choices, choice, n, None);
    program[7] = Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info());
    program[9] = Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info());
    let run = |merge| {
        segment_paths(
            program.clone(),
            &shared,
            n + 1,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            40,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => unreachable!(),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
                let UVal::Init(value) = frame.vars()[&test_name(900 + n as u32)].clone() else { unreachable!() };
                frame.regs_mut().assign(reg, value, &shared);
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_paths(&off, &on, n + 1, true);
    equivalent_register_paths(&off, &on, n + 1);
    assert!(
        on.iter().any(|p| p.records.iter().any(|r| r.join == crate::ir::regions::RegionPoint::Instruction(3))),
        "必须真实经过继续前沿"
    );
}

#[test]
fn loop_segment_failed_exit_merge_does_not_submit_a_continuation() {
    let shared = empty_shared_state();
    let n = 16;
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let labels = test_name(1803);
    let mut program = scan_program(counter, choices, choice, n, None);
    program[7] = Instr::PrimopBinary(
        Loc::Id(RETURN),
        primop::binary_primops()["vector_access"],
        Exp::Id(labels),
        Exp::Id(counter),
        info(),
    );
    program[9] = Instr::Copy(Loc::Id(RETURN), Exp::String("none".into()), info());
    let run = |merge| {
        segment_paths(
            program.clone(),
            &shared,
            n,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            32,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => unreachable!(),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
                frame.vars_mut().insert(
                    labels,
                    UVal::Init(Val::Vector(
                        (0..n).map(|i| Val::String(if i == 0 { "first" } else { "later" }.into())).collect(),
                    )),
                );
            },
        )
    };
    let off = run(false);
    let on = run(true);
    use smtlib::Exp::*;
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let inputs = (0..n).map(|_| solver.declare_const(smtlib::Ty::Bool, info())).collect::<Vec<_>>();
    let relation = |paths: &[Path], solver: &mut Solver<B64>| {
        let mut result = HashMap::<String, Formula>::new();
        let mut guards = Vec::new();
        for path in paths {
            let (guard, _) = import_values(path, &inputs, solver, &[]);
            let Val::String(label) = &path.value else { panic!("必须返回字符串") };
            let old = result.remove(label).unwrap_or(Bool(false));
            result.insert(label.clone(), Or(Box::new(old), Box::new(guard.clone())));
            guards.push(guard);
        }
        (result, guards)
    };
    let (a, _) = relation(&off, &mut solver);
    let (b, guards) = relation(&on, &mut solver);
    assert_eq!(a.len(), b.len());
    for (label, value) in a {
        assert!(solver.check_sat_with(&Neq(Box::new(value), Box::new(b[&label].clone())), info()).is_unsat().unwrap());
    }
    for (i, x) in guards.iter().enumerate() {
        for y in guards.iter().skip(i + 1) {
            assert!(
                solver.check_sat_with(&And(Box::new(x.clone()), Box::new(y.clone())), info()).is_unsat().unwrap(),
                "失败段不得泄漏重复继续任务"
            );
        }
    }
}

#[test]
fn loop_segment_discards_dead_preexisting_locals_at_function_exit() {
    run_deep_region_test(loop_segment_discards_dead_preexisting_locals_at_function_exit_body);
}

fn loop_segment_discards_dead_preexisting_locals_at_function_exit_body() {
    let shared = empty_shared_state();
    let n = 64;
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let scratch = test_name(1803);
    let labels = test_name(1804);
    let mut program = scan_program(counter, choices, choice, n, None);
    // 返回前留下各轮不同的具体临时值；它在函数退出后不再可读。
    program.insert(
        7,
        Instr::PrimopBinary(
            Loc::Id(scratch),
            primop::binary_primops()["vector_access"],
            Exp::Id(labels),
            Exp::Id(counter),
            info(),
        ),
    );
    for instr in &mut program {
        match instr {
            Instr::Jump(_, target, _) | Instr::Goto(target) if *target >= 7 => *target += 1,
            _ => (),
        }
    }
    program[3] = Instr::Jump(Exp::Id(choice), 7, info());
    let run = |merge| {
        segment_paths(
            program.clone(),
            &shared,
            n,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            128,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => unreachable!(),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
                frame.vars_mut().insert(scratch, UVal::Init(Val::I64(-1)));
                frame.vars_mut().insert(labels, UVal::Init(Val::Vector((0..n).map(|i| Val::I64(i as i64)).collect())));
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_scalar_paths(&off, &on, n);
    assert_eq!(on.len(), 1, "丢弃死局部槽位后的路径数");
}

#[test]
fn loop_iteration_frontiers_finish_sixty_four_rounds_in_one_region() {
    run_deep_region_test(loop_iteration_frontiers_finish_sixty_four_rounds_in_one_region_body);
}

fn loop_iteration_frontiers_finish_sixty_four_rounds_in_one_region_body() {
    let shared = empty_shared_state();
    let off = scan_paths(&shared, 64, 128, false, None);
    crate::executor::region_merge::FOLD_HISTORY_ID_VISITS.set(0);
    let on = scan_paths(&shared, 64, 128, true, None);
    equivalent_scalar_paths(&off, &on, 64);
    assert_eq!(on.len(), 1, "累计返回与继续前沿应逐轮收敛，完整函数只有一个合并状态");
    let records = &on[0].records;
    let visits = crate::executor::region_merge::FOLD_HISTORY_ID_VISITS.get();
    assert_eq!((visits, records.len()), (0, 2081), "历史 ID 访问次数与保留记录数");
    let ids: std::collections::HashSet<_> = records.iter().map(|r| r.record_id).collect();
    assert_eq!(ids.len(), records.len(), "共享前缀在不同条件下出现时必须保持记录ID唯一");
    assert!(records.iter().all(|r| r.parent_record.is_none_or(|id| ids.contains(&id))), "任何父记录都必须存在");
    // 每轮的返回选择器仍链接先前的到达条件，但本轮的原始表达式不能复制整条链。
    let guard_nodes: Vec<_> = on[0]
        .events
        .iter()
        .filter_map(|event| match event {
            Event::Smt(smtlib::Def::DefineConst(_, exp @ smtlib::Exp::Not(inner)), ..)
                if matches!(inner.as_ref(), smtlib::Exp::And(..)) =>
            {
                Some(stats::memory_stats::exp_stats(exp).0)
            }
            _ => None,
        })
        .collect();
    let mut expected_guard_nodes = [5; 62];
    expected_guard_nodes[0] = 6;
    assert_eq!(guard_nodes, expected_guard_nodes, "逐轮到达条件的节点数");
}

#[test]
fn loop_iteration_frontiers_keep_guards_after_each_round() {
    if run_in_diagnostics_process(concat!(module_path!(), "::loop_iteration_frontiers_keep_guards_after_each_round")) {
        run_deep_region_test(loop_iteration_frontiers_keep_guards_after_each_round_body);
    }
}

fn loop_iteration_frontiers_keep_guards_after_each_round_body() {
    crate::config::RegionOptions { prefix_compact: true, ..Default::default() }.configure();
    let shared = empty_shared_state();
    let run = |n| scan_paths(&shared, n, 128, true, None);
    let off = scan_paths(&shared, 16, 128, false, None);
    let four = run(4);
    let sixteen = run(16);
    assert_eq!(four.len(), 1);
    assert_eq!(sixteen.len(), 1);
    equivalent_scalar_paths(&off, &sixteen, 16);
    // DefineConst 在原生翻译时内联。计算单轮未命中判定实际引用的不同叶子，
    // 新声明的守卫算作一个叶子，检查轮数增加时输入数仍有固定上界。
    let mut inputs = HashMap::<Sym, HashSet<Sym>>::new();
    let mut sizes = Vec::new();
    for event in &sixteen[0].events {
        let Event::Smt(smtlib::Def::DefineConst(sym, exp), ..) = event else { continue };
        let mut leaves = HashSet::new();
        for operand in exp.variables() {
            if let Some(previous) = inputs.get(&operand) {
                leaves.extend(previous);
            } else {
                leaves.insert(operand);
            }
        }
        if matches!(exp, smtlib::Exp::Not(inner) if matches!(inner.as_ref(), smtlib::Exp::And(..))) {
            sizes.push(leaves.len());
        }
        inputs.insert(*sym, leaves);
    }
    assert_eq!(sizes, [2; 14], "14 个原生继续条件各自引用的自由输入数");
    // 第 r 轮向返回合集增加 r 个记录位置，最终交付再增加一个根记录。
    assert_eq!([four[0].records.len(), sixteen[0].records.len()], [11, 137]);
}

#[test]
fn loop_prefix_compact_releases_history_behind_shared_prefix() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::loop_prefix_compact_releases_history_behind_shared_prefix"
    )) {
        return;
    }
    assert!(crate::config::RegionOptions::current().prefix_compact);
    run_deep_region_test(|| check_loop_history_behind_shared_prefix());
}

#[test]
fn loop_prefix_compact_disabled_keeps_history_behind_shared_prefix() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::loop_prefix_compact_disabled_keeps_history_behind_shared_prefix"
    )) {
        return;
    }
    crate::config::RegionOptions { prefix_compact: false, ..Default::default() }.configure();
    run_deep_region_test(|| check_loop_history_behind_shared_prefix());
}

fn check_loop_history_behind_shared_prefix() {
    let shared = empty_shared_state();
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let root = super::super::merge_history_tests::record(region_merge::next_region_record());
    let mut child = super::super::merge_history_tests::record(region_merge::next_region_record());
    child.parent_record = Some(root.record_id);
    child.arm = "then";
    let mut sibling = super::super::merge_history_tests::record(region_merge::next_region_record());
    sibling.parent_record = Some(root.record_id);
    sibling.arm = "else";
    let prefix: MergeHistory<_> = vec![child, sibling, root].into();
    let run = |n, merge| {
        segment_paths(
            scan_program(counter, choices, choice, n, None),
            &shared,
            n,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            128,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => panic!("输入必须初始化"),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
                frame.region_merge_records = prefix.clone();
            },
        )
    };

    // 两种配置各自在独立进程中与同一个普通分叉执行比较完整输入／返回关系。
    for (n, records) in [(4, 14), (16, 140)] {
        let off = run(n, false);
        let on = run(n, true);
        equivalent_scalar_paths(&off, &on, n);
        assert_eq!(on.len(), 1, "N={n} 应得到一个合并终态");
        let history = &on[0].records;
        assert_eq!(history.len(), records);
        for (actual, expected) in history.iter().zip(prefix.iter()) {
            assert!(std::ptr::eq(actual, expected), "循环必须共享入口记录及父臂元数据");
        }
        let ids: HashSet<_> = history.iter().map(|record| record.record_id).collect();
        assert_eq!(ids.len(), history.len(), "可见记录的 ID 必须唯一");
        assert!(history.iter().all(|record| record.parent_record.is_none_or(|id| ids.contains(&id))));
    }
}

#[test]
fn loop_iteration_frontiers_nested_call_preserves_complete_relation() {
    run_deep_region_test(loop_iteration_frontiers_nested_call_preserves_complete_relation_body);
}

fn loop_iteration_frontiers_nested_call_preserves_complete_relation_body() {
    let mut shared = empty_shared_state();
    let function = shared.symtab.intern("zfinite_scan");
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let n = 64;
    let mut body = scan_program(counter, choices, choice, n, None);
    // 参数只传输入向量，局部判断槽仍属于被调用帧。
    body.insert(0, Instr::Decl(choice, Ty::Bool, info()));
    for instr in &mut body {
        match instr {
            Instr::Jump(_, target, _) | Instr::Goto(target) => *target += 1,
            _ => (),
        }
    }
    let ty = Box::leak(Box::new(Ty::Vector(Box::new(Ty::Bool))));
    shared.functions.insert(function, (vec![(choices, &*ty)], &Ty::I128, Box::leak(body.into_boxed_slice())));
    let program = vec![
        Instr::Jump(input(n as u32), 3, info()),
        Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Id(choices)], info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::I128(-1), info()),
        Instr::End,
    ];
    let run = |merge| {
        segment_paths(
            program.clone(),
            &shared,
            n + 1,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            128,
            crate::memory::Memory::new(),
            |frame| {
                let values = (0..n)
                    .map(|i| match frame.vars()[&test_name(900 + i as u32)].clone() {
                        UVal::Init(v) => v,
                        _ => unreachable!(),
                    })
                    .collect();
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_scalar_paths(&off, &on, n + 1);
    assert_eq!(on.len(), 1, "子循环必须收敛后交还调用者，不能耗尽父区域总预算");
}

#[test]
fn loop_iteration_frontiers_concrete_tail_keeps_iteration_budget() {
    let shared = empty_shared_state();
    let n = 64;
    let counter = test_name(1800);
    let choices = test_name(1801);
    let choice = test_name(1802);
    let run = |merge| {
        segment_paths(
            scan_program(counter, choices, choice, n, None),
            &shared,
            1,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            128,
            crate::memory::Memory::new(),
            |frame| {
                let UVal::Init(value) = frame.vars()[&test_name(900)].clone() else { unreachable!() };
                // 首轮未命中后，其余轮的同一条件全部已知为false，不再产生pending_branch。
                frame.vars_mut().insert(choices, UVal::Init(Val::Vector(vec![value; n])));
                frame.vars_mut().insert(choice, UVal::Uninit(&Ty::Bool));
            },
        )
    };
    let off = run(false);
    let on = run(true);
    equivalent_scalar_paths(&off, &on, 1);
    assert_eq!(on.len(), 1, "没有新符号分叉的后续轮次仍应按迭代预算收敛");
}
