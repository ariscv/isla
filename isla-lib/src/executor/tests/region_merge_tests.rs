//! 区域合并集成的差分判据。旧菱形实现必须不能通过带调用和真实嵌套的用例。
use super::*;
use std::collections::BTreeMap;

#[path = "region_execution_limit_tests.rs"]
mod execution_limit_tests;

#[path = "region_interrupt_tests.rs"]
mod interrupt_tests;

#[path = "merge_cond_specialize_tests.rs"]
mod merge_cond_specialize_tests;

#[path = "ptwalk_bound_tests.rs"]
mod ptwalk_bound_tests;

#[path = "region_loop_merge_tests.rs"]
mod loop_merge_tests;

#[path = "region_loop_exit_tests.rs"]
mod loop_exit_tests;

#[path = "region_loop_segment_tests.rs"]
mod loop_segment_tests;

#[path = "region_loop_round_review_tests.rs"]
mod loop_round_review_tests;

#[path = "region_global_state_tests.rs"]
mod global_state_tests;

#[path = "region_callee_write_tests.rs"]
mod callee_write_tests;

#[path = "region_poison_slots_tests.rs"]
mod poison_slots_tests;

#[path = "region_filtered_match_tests.rs"]
mod filtered_match_tests;

#[path = "region_filtered_exception_tests.rs"]
mod filtered_exception_tests;

#[path = "region_exception_catch_tests.rs"]
mod exception_catch_tests;

#[path = "region_admission_tests.rs"]
mod admission_tests;

// 调试构建的真实执行循环需要大于 libtest 默认线程栈。只扩大已复现的深夹具，
// 不改变整个测试进程或产品的栈设置。
fn run_deep_region_test(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(test).unwrap().join().unwrap();
}

type Formula = smtlib::Exp<Sym>;

pub(super) use crate::run_in_test_process as run_in_diagnostics_process;

pub(super) struct Path {
    pub(super) records: MergeHistory<B64>,
    pub(super) value: Val<B64>,
    exception: Option<Val<B64>>,
    pub(super) events: Vec<Event<B64>>,
    variables: Bindings<'static, B64>,
    registers: RegisterBindings<'static, B64>,
    lets: Bindings<'static, B64>,
    pub(super) checkpoint: Checkpoint<B64>,
}

fn paths(instrs: Vec<Instr<Name, B64>>, shared: &SharedState<'static, B64>, inputs: usize, merge: bool) -> Vec<Path> {
    paths_with_memory(instrs, shared, inputs, merge, crate::memory::Memory::new())
}

fn paths_with_memory(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    merge: bool,
    memory: crate::memory::Memory<B64>,
) -> Vec<Path> {
    paths_with_state(instrs, shared, inputs, ExecutionLimits::default().with_path_merging(merge), memory, |_| ())
}

pub(super) fn paths_with_state(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>),
) -> Vec<Path> {
    paths_with_state_in_order(instrs, shared, inputs, limits, memory, configure, false)
}

pub(super) fn paths_with_state_in_order(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>),
    reverse: bool,
) -> Vec<Path> {
    paths_with_solver_state_in_order(
        instrs,
        shared,
        inputs,
        limits,
        memory,
        |frame, _| configure(frame),
        false,
        reverse,
    )
    .0
}

fn paths_with_solver_state(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>, &mut Solver<B64>),
    collect_type_errors: bool,
) -> (Vec<Path>, usize, serde_json::Value) {
    paths_with_solver_state_in_order(instrs, shared, inputs, limits, memory, configure, collect_type_errors, false)
}

#[allow(clippy::too_many_arguments)]
fn paths_with_solver_state_in_order(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    memory: crate::memory::Memory<B64>,
    configure: impl FnOnce(&mut LocalFrame<'static, B64>, &mut Solver<B64>),
    collect_type_errors: bool,
    reverse: bool,
) -> (Vec<Path>, usize, serde_json::Value) {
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
    let mut state = TaskState::new().with_execution_limits(limits).with_region_observations(reverse, false);
    state.speculation_stats = speculation::SpeculationStats::new(true);
    let output = Mutex::new((Vec::new(), 0));
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        shared,
        &output,
        &move |_, _, result, _, mut solver, output| match result {
            Ok((Run::Finished(value), frame)) => match solver.check_candidate_sat(info()) {
                Some(SmtResult::Sat) | None => output.lock().unwrap().0.push(Path {
                    records: frame.region_merge_records().clone(),
                    value,
                    exception: frame.get_exception().map(|(value, _)| value.clone()),
                    events: solver.trace().to_vec().into_iter().rev().cloned().collect(),
                    variables: frame.vars().clone(),
                    registers: frame.regs().clone(),
                    lets: frame.lets().clone(),
                    checkpoint: checkpoint(&mut solver),
                }),
                Some(SmtResult::Unsat) => (),
                result => panic!("完成路径的可满足性查询失败：{result:?}"),
            },
            Ok((Run::Dead, _)) | Err((ExecError::AssertionFailure(..), _)) => (),
            Err((ExecError::Type(..), _)) if matches!(solver.check_candidate_sat(info()), Some(SmtResult::Unsat)) => (),
            Err((ExecError::Type(..), _)) if collect_type_errors => {
                output.lock().unwrap().1 += 1;
            }

            Err((error, _)) => panic!("差分执行失败：{error:?}"),
            _ => panic!("差分执行未正常返回"),
        },
    );
    let (paths, type_errors) = output.into_inner().unwrap();
    (paths, type_errors, state.speculation_stats().reject_json()["reason_counts"].clone())
}

fn import(path: &Path, inputs: &[Sym], solver: &mut Solver<B64>) -> (Formula, Formula) {
    let (condition, mut values) = import_values(path, inputs, solver, &[smt_value(&path.value, info()).unwrap()]);
    (condition, values.pop().unwrap())
}

fn import_values(path: &Path, inputs: &[Sym], solver: &mut Solver<B64>, values: &[Formula]) -> (Formula, Vec<Formula>) {
    use smtlib::Exp::*;
    // 确定性的辅助等式可无条件定义：辅助变量只在对应 guard 内使用。
    // 先消去这些变量再检查覆盖，避免把路径局部的新鲜量误当成外部输入。
    let mut definitions = HashMap::new();
    fn auxiliary(exp: &Formula, input_count: usize) -> Option<(Sym, Formula)> {
        match exp {
            Eq(a, b) => match a.as_ref() {
                Var(symbol) if symbol.id as usize >= input_count && !b.variables().contains(symbol) => {
                    Some((*symbol, b.as_ref().clone()))
                }
                _ => match b.as_ref() {
                    Var(symbol) if symbol.id as usize >= input_count && !a.variables().contains(symbol) => {
                        Some((*symbol, a.as_ref().clone()))
                    }
                    _ => None,
                },
            },
            Or(a, b) if matches!(a.as_ref(), Not(_)) => auxiliary(b, input_count),
            _ => None,
        }
    }
    for event in &path.events {
        match event {
            Event::Smt(Def::DefineConst(symbol, exp), _, _) => {
                definitions.insert(*symbol, exp.clone());
            }
            Event::Smt(Def::Assert(exp), _, _) => {
                if let Some((symbol, value)) = auxiliary(exp, inputs.len()) {
                    // 候选守卫可约束已经定义的中间值；它不能改写该值的定义。
                    definitions.entry(symbol).or_insert(value);
                }
            }
            _ => (),
        }
    }
    fn expand(
        exp: &Formula,
        definitions: &HashMap<Sym, Formula>,
        names: &HashMap<Sym, Sym>,
        active: &mut HashSet<Sym>,
    ) -> Formula {
        exp.map_var(&mut |symbol| {
            Ok::<_, ()>(if let Some(value) = definitions.get(symbol) {
                assert!(active.insert(*symbol), "定义依赖不得成环");
                let value = expand(value, definitions, names, active);
                active.remove(symbol);
                value
            } else {
                Var(*names.get(symbol).expect("未定义的外部符号"))
            })
        })
        .unwrap()
    }
    let mut names = HashMap::new();
    for event in &path.events {
        if let Event::Smt(Def::DeclareConst(original, ty), _, location) = event {
            if definitions.contains_key(original) {
                continue;
            }
            let index = original.id as usize;
            let target = if index < inputs.len() { inputs[index] } else { solver.declare_const(ty.clone(), *location) };
            assert!(names.insert(*original, target).is_none());
        }
    }
    let translate = |exp: &Formula| expand(exp, &definitions, &names, &mut HashSet::new());
    let mut conditions = Bool(true);
    for event in &path.events {
        if let Event::Smt(Def::Assert(exp), _, _) = event {
            conditions = And(Box::new(conditions), Box::new(translate(exp)));
        }
    }
    (conditions, values.iter().map(translate).collect())
}

/// 同一组输入符号分别导入全部分叉迹和合并迹；Z3 同时检查返回关系与路径覆盖。
fn differential(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    complete: bool,
) -> (usize, usize) {
    differential_organizers(instrs, shared, inputs, complete, ExecutionLimits::default())
}

fn differential_organizers(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    complete: bool,
    limits: ExecutionLimits,
) -> (usize, usize) {
    let memory = crate::memory::Memory::new();
    let forked = paths_with_state(
        instrs.clone(),
        shared,
        inputs,
        limits.clone().with_path_merging(false),
        memory.clone(),
        |_| (),
    );
    let [recursive, _] = check_organizers(
        instrs,
        shared,
        inputs,
        limits,
        |_| (),
        |merged| {
            equivalent_paths(&forked, merged, inputs, complete);
            if merged.len() == 1 {
                assert!(!merged[0].records.is_empty(), "单路径用例必须实际完成区域合并");
            }
        },
    );
    (forked.len(), recursive.len())
}

fn check_organizers(
    instrs: Vec<Instr<Name, B64>>,
    shared: &SharedState<'static, B64>,
    inputs: usize,
    limits: ExecutionLimits,
    configure: impl Fn(&mut LocalFrame<'static, B64>),
    check: impl Fn(&[Path]),
) -> [Vec<Path>; 2] {
    use crate::config::MergeStrategy::{Flat, Recursive};
    let [(stack, stack_rejections), (queue, queue_rejections)] = [Recursive, Flat].map(|strategy| {
        let mut limits = limits.clone().with_path_merging(true);
        limits.merge_strategy = strategy;
        let (paths, _, rejections) = paths_with_solver_state(
            instrs.clone(),
            shared,
            inputs,
            limits,
            crate::memory::Memory::new(),
            |frame, _| configure(frame),
            false,
        );
        check(&paths);
        (paths, rejections)
    });
    let counts = |paths: &[Path]| {
        let mut records: Vec<_> = paths.iter().map(|path| path.records.len()).collect();
        records.sort_unstable();
        records
    };
    assert_eq!(counts(&stack), counts(&queue), "两个组织者的完成路径数和每条路径的记录数必须一致");
    assert_eq!(stack_rejections, queue_rejections, "两个组织者的拒绝类别与次数必须一致");
    [stack, queue]
}

#[test]
fn unordered_register_reads_observe_same_arm_writes() {
    let mut shared = empty_shared_state();
    let reg = shared.symtab.intern("zunordered_local_value");
    shared.registers.insert(reg, Ty::Bool);
    // 两条臂先读入口值，再各写两次。最后一次写入必须是后续读取的值。
    let local = test_name(1389);
    let program = vec![
        Instr::Decl(local, Ty::Bool, info()),
        Instr::Copy(Loc::Id(local), Exp::Id(reg), info()),
        Instr::Jump(input(0), 7, info()),
        Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(reg), Exp::Bool(false), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
        Instr::Goto(10),
        Instr::Copy(Loc::Id(reg), Exp::Bool(false), info()),
        Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
        Instr::End,
    ];
    let mut limits = ExecutionLimits::default();
    assert!(!limits.ordered_events);
    assert_eq!(differential_organizers(program.clone(), &shared, 1, true, limits.clone()), (2, 1));
    limits.ordered_events = true;
    assert_eq!(differential_organizers(program, &shared, 1, true, limits), (2, 2));
}

/// 也供预期拒绝合并的用例复用等价判据，拒绝行为由用例另外检查。
pub(super) fn equivalent_paths(forked: &[Path], merged: &[Path], inputs: usize, complete: bool) -> (usize, usize) {
    use smtlib::Exp::*;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    // 差分判据离线验证守卫，执行候选时可以关闭求解。
    config.solver_options.no_smt = false;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let input_symbols: Vec<_> = (0..inputs).map(|_| solver.declare_const(smtlib::Ty::Bool, info())).collect();
    let relation = |paths: &[Path], solver: &mut Solver<B64>| {
        let mut coverage = Bool(false);
        let mut returned = Bool(false);
        for path in paths {
            let (condition, value) = import(path, &input_symbols, solver);
            coverage = Or(Box::new(coverage), Box::new(condition.clone()));
            returned = Or(Box::new(returned), Box::new(And(Box::new(condition), Box::new(value))));
        }
        (coverage, returned)
    };
    let (fork_coverage, fork_result) = relation(&forked, &mut solver);
    let (merge_coverage, merge_result) = relation(&merged, &mut solver);
    assert!(
        solver.check_sat_with(&Neq(Box::new(fork_result), Box::new(merge_result)), info()).is_unsat().unwrap(),
        "合并返回值必须等价于各路径条件与返回值的合取之析取"
    );
    assert!(
        solver
            .check_sat_with(&Neq(Box::new(fork_coverage.clone()), Box::new(merge_coverage)), info())
            .is_unsat()
            .unwrap(),
        "合并不得改变覆盖"
    );
    if complete {
        assert!(
            solver.check_sat_with(&Not(Box::new(fork_coverage)), info()).is_unsat().unwrap(),
            "无 assume 的用例必须覆盖全部输入"
        );
    }
    (forked.len(), merged.len())
}

pub(super) fn input(index: u32) -> Exp<Name> {
    Exp::Id(test_name(900 + index))
}

#[test]
fn region_merge_grouped_arrivals_keep_guards_and_register_traces() {
    let mut shared = empty_shared_state();
    let slot = shared.symtab.intern("zgrouped_string");
    let register_a = shared.symtab.intern("zgrouped_reg_a");
    let register_b = shared.symtab.intern("zgrouped_reg_b");
    shared.registers.insert(register_a, Ty::Bool);
    shared.registers.insert(register_b, Ty::Bool);
    let store = |value: Exp<Name>| Instr::Copy(Loc::Id(slot), value, info());
    let write = |reg, value| Instr::Copy(Loc::Id(reg), Exp::Bool(value), info());
    let strings = |names: [&str; 4]| names.map(|name| Exp::String(name.into()));
    for (values, ty, expected) in [
        (strings(["a", "b", "a", "b"]), Ty::String, 2),
        (strings(["a", "a", "a", "a"]), Ty::String, 1),
        (strings(["a", "b", "c", "d"]), Ty::String, 4),
        // 具体机器整数不在字符串分桶键中，需实际试合并并回滚不兼容组。
        ([Exp::I64(1), Exp::I64(2), Exp::I64(1), Exp::I64(2)], Ty::I64, 2),
    ] {
        let compare = if ty == Ty::String {
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::binary_primops()["eq_string"],
                Exp::Id(slot),
                Exp::String("a".into()),
                info(),
            )
        } else {
            Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(slot), Exp::I64(1)]), info())
        };
        let [a, b, c, d] = values;
        let program = vec![
            Instr::Decl(slot, ty, info()),
            Instr::Jump(input(0), 9, info()),
            Instr::Jump(input(1), 6, info()),
            store(a),
            write(register_a, false),
            Instr::Goto(8),
            store(b),
            write(register_b, false),
            Instr::Goto(16),
            Instr::Jump(input(1), 13, info()),
            store(c),
            write(register_a, true),
            Instr::Goto(15),
            store(d),
            write(register_b, true),
            Instr::Goto(16),
            compare,
            Instr::End,
        ];
        let run = |limits| {
            paths_with_state(program.clone(), &shared, 2, limits, crate::memory::Memory::new(), |frame| {
                for register in [register_a, register_b] {
                    frame.regs_mut().insert(register, false, UVal::Init(Val::Bool(false)));
                }
            })
        };
        let ordinary = run(ExecutionLimits::default().with_path_merging(false));
        for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
            let mut limits = ExecutionLimits::default().with_path_merging(true);
            // 显式关闭具体值合并，验证活跃字符串参与分组时的守卫和写入归属。
            limits.merge_concrete_values = false;
            limits.merge_strategy = strategy;
            let grouped = run(limits);
            assert_eq!(equivalent_paths(&ordinary, &grouped, 2, true), (4, expected), "{strategy:?}");
            equivalent_register_paths(&ordinary, &grouped, 2);
            if expected == 2 {
                let mut footprints: Vec<_> = grouped
                    .iter()
                    .map(|path| {
                        let writes: Vec<_> = path
                            .events
                            .iter()
                            .filter_map(|event| match event {
                                Event::WriteReg(reg, _, _) => Some(*reg),
                                _ => None,
                            })
                            .collect();
                        assert!(!path.records.is_empty());
                        assert_eq!(writes.len(), 1, "每组只发布自身的寄存器写入");
                        writes[0]
                    })
                    .collect();
                footprints.sort_unstable();
                assert_eq!(footprints, [register_a, register_b]);
            }
        }
    }
}

#[test]
fn region_merge_each_string_group_keeps_its_register_read() {
    let no_smt =
        run_in_diagnostics_process(concat!(module_path!(), "::region_merge_each_string_group_keeps_its_register_read"));
    if no_smt {
        crate::smt::configure_solver_options(crate::smt::SolverOptions { no_smt: true, ..Default::default() });
    }
    check_group_register_reads(false, false);
    check_group_register_reads(false, true);
    check_group_register_reads(true, false);
}

fn check_group_register_reads(repeated: bool, omit_one: bool) {
    let mut shared = empty_shared_state();
    let slot = shared.symtab.intern("zgroup_read_string");
    let register = shared.symtab.intern("zgroup_read_reg");
    let bit = shared.symtab.intern("zgroup_read_bit");
    shared.registers.insert(register, Ty::Bool);
    let read =
        || Instr::PrimopUnary(Loc::Id(bit), primop::unary_primops()["isla_bool_to_bit"], Exp::Id(register), info());
    let second_read = |next| if repeated { read() } else { Instr::Goto(next) };
    let store = |value: &str| Instr::Copy(Loc::Id(slot), Exp::String(value.into()), info());
    let program = vec![
        Instr::Decl(slot, Ty::String, info()),
        Instr::Decl(bit, Ty::Bits(1), info()),
        Instr::Jump(input(0), 12, info()),
        Instr::Jump(input(1), 8, info()),
        read(),
        store("a"),
        second_read(7),
        Instr::Goto(11),
        if omit_one { Instr::Goto(9) } else { read() },
        store("b"),
        second_read(11),
        Instr::Goto(21),
        Instr::Jump(input(1), 17, info()),
        read(),
        store("c"),
        second_read(16),
        Instr::Goto(20),
        read(),
        store("d"),
        second_read(20),
        Instr::Goto(21),
        Instr::PrimopBinary(
            Loc::Id(RETURN),
            primop::binary_primops()["eq_string"],
            Exp::Id(slot),
            Exp::String("b".into()),
            info(),
        ),
        Instr::End,
    ];
    let run = |limits| paths_with_state(program.clone(), &shared, 2, limits, crate::memory::Memory::new(), |_| ());
    let read_counts = |paths: &[Path]| {
        let mut counts = paths
            .iter()
            .map(|path| {
                let reads: Vec<_> = path
                    .events
                    .iter()
                    .enumerate()
                    .filter_map(|(index, event)| match event {
                        Event::ReadReg(reg, accessor, Val::Symbolic(value))
                            if *reg == register && accessor.is_empty() =>
                        {
                            Some((index, *value))
                        }
                        _ => None,
                    })
                    .collect();
                if let Some((read, value)) = reads.first() {
                    let (use_index, _) = path.events.iter().enumerate().find(|(_, event)| {
                        matches!(event, Event::Smt(Def::DefineConst(_, exp), ..) if exp.variables().contains(value))
                    }).expect("夹具必须通过 SMT 定义使用读取的寄存器值");
                    assert!(*read < use_index, "首个读取必须位于依赖其值的定义之前");
                }
                if let Some(root) = path.records.last() {
                    assert_eq!(
                        reads.len(),
                        root.single_arm_reads.iter().filter(|read| read.register == register).count()
                    );
                }
                let Val::Bool(is_b) = path.value else { panic!("字符串比较必须返回具体布尔值") };
                (is_b, reads.len())
            })
            .collect::<Vec<_>>();
        counts.sort_unstable();
        counts
    };
    let ordinary = run(ExecutionLimits::default().with_path_merging(false));
    let expected = read_counts(&ordinary);
    let count = if repeated { 2 } else { 1 };
    assert_eq!(expected, [(false, count), (false, count), (false, count), (true, if omit_one { 0 } else { count })]);
    let mut observed = Vec::new();
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.merge_strategy = strategy;
        limits.ordered_events = repeated;
        // 本夹具要把四个不同字符串保持成四组，逐组检查读事件；缺省的具体值合并会把它们并成一条。
        limits.merge_concrete_values = false;
        let grouped = run(limits);
        assert_eq!(equivalent_paths(&ordinary, &grouped, 2, true), (4, 4), "{strategy:?}");
        assert!(grouped.iter().all(|path| !path.records.is_empty()), "{strategy:?}");
        observed.push((strategy, read_counts(&grouped)));
    }
    assert!(observed.iter().all(|(_, counts)| *counts == expected), "分叉 {expected:?}，分组 {observed:?}");
}

#[test]
fn ordered_register_reads_keep_their_positions_relative_to_ram() {
    use smtlib::Exp::{Bool, Eq, Var};

    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zordered_ram_reg");
    shared.registers.insert(register, Ty::Bool);
    let byte = test_name(950);
    let read_reg = || Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info());
    let read_ram = || {
        Instr::PrimopVariadic(
            Loc::Id(byte),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1000, 64)), Exp::I128(1)],
            info(),
        )
    };
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        for same_position in [true, false] {
            let mut limits = ExecutionLimits::default().with_path_merging(true).with_region_global_state(true);
            limits.merge_strategy = strategy;
            limits.ordered_events = true;
            let right = if same_position { [read_reg(), read_ram()] } else { [read_ram(), read_reg()] };
            let mut program = vec![
                Instr::Decl(byte, Ty::Bits(8), info()),
                Instr::Jump(input(0), 5, info()),
                read_reg(),
                read_ram(),
                Instr::Goto(7),
            ];
            program.extend(right);
            program.push(Instr::End);
            let (paths, _, _) = paths_with_solver_state(
                program,
                &shared,
                1,
                limits,
                crate::memory::Memory::new(),
                |frame, solver| {
                    frame.regs_mut().assign(register, Val::Bool(true), &shared);
                    frame.memory_mut().add_concrete_region(0x1000..0x1001, HashMap::new());
                    crate::memory::install_seq_memory(frame.memory_mut(), 64, solver, false);
                },
                false,
            );
            assert!(paths.iter().any(|path| !path.records.is_empty()), "{strategy:?}");
            let mut register_events = 0;
            let mut covered_inputs = HashSet::new();
            for path in &paths {
                let trace = path.checkpoint.trace().as_ref().unwrap();
                let accesses: Vec<_> = trace
                    .events_with_guards_rev()
                    .filter_map(|(event, guard)| match event {
                        Event::ReadReg(name, ..) if *name == register => Some((true, guard)),
                        Event::ReadMem { .. } => Some((false, guard)),
                        _ => None,
                    })
                    .collect();
                register_events += accesses.iter().filter(|(register, _)| *register).count();
                let context = Context::new(Config::new());
                let UVal::Init(Val::Symbolic(branch)) = path.variables[&test_name(900)] else {
                    panic!("预期符号分叉条件");
                };
                for input in [false, true] {
                    let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                    solver.assert(Eq(Box::new(Var(branch)), Box::new(Bool(input))));
                    if solver.check_sat(info()).is_unsat().unwrap() {
                        continue;
                    }
                    covered_inputs.insert(input);
                    let active: Vec<_> = accesses
                        .iter()
                        .rev()
                        .filter(|(_, guard)| {
                            guard.is_none_or(|guard| {
                                let negated = smtlib::Exp::Not(Box::new(guard.clone()));
                                if solver.check_sat_with(&negated, info()).is_unsat().unwrap() {
                                    true
                                } else {
                                    assert!(solver.check_sat_with(guard, info()).is_unsat().unwrap());
                                    false
                                }
                            })
                        })
                        .map(|(register, _)| *register)
                        .collect();
                    let expected = if same_position || !input { [true, false] } else { [false, true] };
                    assert_eq!(active, expected, "{strategy:?}, {input}");
                }
            }
            assert_eq!(covered_inputs, HashSet::from([false, true]), "{strategy:?}");
            if same_position {
                assert_eq!(register_events, 1, "{strategy:?}");
            }
        }
    }
}

#[test]
fn incompatible_register_orders_keep_each_paths_original_events() {
    for write in [false, true] {
        let mut shared = empty_shared_state();
        let a = shared.symtab.intern("zordered_a");
        let b = shared.symtab.intern("zordered_b");
        let access = |reg| {
            if write {
                Instr::Copy(Loc::Id(reg), Exp::Bool(true), info())
            } else {
                Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info())
            }
        };
        let program = vec![
            Instr::Jump(input(0), 5, info()),
            access(a),
            access(b),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(8),
            access(b),
            access(a),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ];
        let run = |enabled| {
            let mut limits = ExecutionLimits::default().with_path_merging(enabled);
            limits.ordered_events = true;
            paths_with_state(program.clone(), &shared, 1, limits, crate::memory::Memory::new(), |frame| {
                for reg in [a, b] {
                    frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(false)));
                }
            })
        };
        let plain = run(false);
        let groups = run(true);
        assert_eq!(equivalent_paths(&plain, &groups, 1, true), (2, 2));
        equivalent_register_paths(&plain, &groups, 1);
        for path in &groups {
            assert!(path.records.iter().any(|r| r.branch_pc == 0 && r.outcome == RegionRecordOutcome::Projected));
        }
        for path in plain.iter().chain(&groups) {
            let expected = match path.value {
                Val::Bool(false) => [a, b],
                Val::Bool(true) => [b, a],
                _ => panic!("每个组必须保留独立返回值"),
            };
            let events: Vec<_> = path
                .events
                .iter()
                .filter_map(|e| match e {
                    Event::ReadReg(reg, _, _) if !write => Some(*reg),
                    Event::WriteReg(reg, _, _) if write => Some(*reg),
                    _ => None,
                })
                .collect();
            assert_eq!(events, expected);
        }
    }
}

/// 每条分叉路径都与覆盖它的合并路径比较完整最终寄存器映射，结构字段递归展开。
pub(super) fn equivalent_register_paths(forked: &[Path], merged: &[Path], inputs: usize) {
    use smtlib::Exp::*;
    fn fields(value: &Val<B64>, result: &mut Vec<Formula>) {
        match value {
            Val::Struct(values) => {
                let mut values: Vec<_> = values.iter().collect();
                values.sort_by_key(|(name, _)| **name);
                for (_, value) in values {
                    fields(value, result);
                }
            }
            _ => result.push(smt_value(value, info()).unwrap()),
        }
    }
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let symbols: Vec<_> = (0..inputs).map(|_| solver.declare_const(smtlib::Ty::Bool, info())).collect();
    let state = |path: &Path, solver: &mut Solver<B64>| {
        let mut values = Vec::new();
        let mut shape = Vec::new();
        let mut registers: Vec<_> = path.registers.iter().collect();
        registers.sort_by_key(|(name, _)| **name);
        for (name, register) in registers {
            let start = values.len();
            if let Some(value) = register.read_last_if_initialized() {
                fields(value, &mut values);
            }
            shape.push((*name, values.len() - start));
        }
        let (condition, values) = import_values(path, &symbols, solver, &values);
        (condition, values, shape)
    };
    let merged: Vec<_> = merged.iter().map(|path| state(path, &mut solver)).collect();
    for path in forked {
        let (guard, values, shape) = state(path, &mut solver);
        let mut covered = Bool(false);
        for (condition, other, other_shape) in &merged {
            assert_eq!(&shape, other_shape, "最终寄存器映射的名字、初始化状态和字段数必须一致");
            let overlap = And(Box::new(guard.clone()), Box::new(condition.clone()));
            covered = Or(Box::new(covered), Box::new(condition.clone()));
            let different = values.iter().zip(other).fold(Bool(false), |acc, (a, b)| {
                Or(Box::new(acc), Box::new(Neq(Box::new(a.clone()), Box::new(b.clone()))))
            });
            assert!(
                solver.check_sat_with(&And(Box::new(overlap), Box::new(different)), info()).is_unsat().unwrap(),
                "每条路径最终寄存器映射必须等价"
            );
        }
        assert!(solver
            .check_sat_with(&And(Box::new(guard), Box::new(Not(Box::new(covered)))), info())
            .is_unsat()
            .unwrap());
    }
}

fn helper(shared: &mut SharedState<'static, B64>) -> Name {
    let function = shared.symtab.intern("zregion_pure_helper");
    let argument = shared.symtab.intern("zregion_helper_argument");
    let ty = Box::leak(Box::new(Ty::Bool));
    let params = vec![(argument, &*ty)];
    let body = Box::leak(
        vec![Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Not, vec![Exp::Id(argument)]), info()), Instr::End]
            .into_boxed_slice(),
    );
    shared.functions.insert(function, (params, ty, body));
    function
}

#[test]
fn region_merge_pure_call_and_short_circuit() {
    let mut shared = empty_shared_state();
    let function = helper(&mut shared);
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(RETURN), false, function, vec![input(1)], info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, true), (2, 1));
}

#[test]
fn region_merge_declared_union_constructors_are_pure() {
    let mut shared = empty_shared_state();
    let definitions = crate::ir_parser::IrParser::new()
        .parse(&mut shared.symtab, crate::ir_lexer::new_ir_lexer("union zResult { zPayload: %bool, zEmpty: %unit }"))
        .unwrap();
    shared.type_info = IRTypeInfo::new::<B64>(&definitions);
    let result = shared.symtab.lookup("zResult");
    let temporary = shared.symtab.intern("zconstructor_value");
    for (name, argument) in [("zPayload", input(1)), ("zEmpty", Exp::Unit)] {
        let constructor = shared.symtab.lookup(name);
        for through_helper in [false, true] {
            let arm = vec![
                Instr::Decl(temporary, Ty::Union(result), info()),
                Instr::Call(Loc::Id(temporary), false, constructor, vec![argument.clone()], info()),
                Instr::Copy(
                    Loc::Id(RETURN),
                    if name == "zPayload" {
                        Exp::Unwrap(constructor, Box::new(Exp::Id(temporary)))
                    } else {
                        Exp::Kind(constructor, Box::new(Exp::Id(temporary)))
                    },
                    info(),
                ),
            ];
            let mut program = vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::Goto(if through_helper { 4 } else { 6 }),
            ];
            if through_helper {
                let function = helper(&mut shared);
                let parameter = shared.functions[&function].0[0].0;
                let mut body = arm.clone();
                if name == "zPayload" {
                    body[1] = Instr::Call(Loc::Id(temporary), false, constructor, vec![Exp::Id(parameter)], info());
                }
                body.push(Instr::End);
                shared.functions.get_mut(&function).unwrap().2 = Box::leak(body.into_boxed_slice());
                let summaries = region_summary::function_effect_summaries(&shared, false, true);
                assert_eq!(summaries[&function].effect, primop::Effect::Pure);
                assert!(summaries[&function].rejection.is_none());
                program.push(Instr::Call(Loc::Id(RETURN), false, function, vec![input(1)], info()));
            } else {
                program.extend(arm);
            }
            program.push(Instr::End);
            // 每轮替换同名函数体，不能沿用上一轮的 CFG。
            shared.function_regions.lock().unwrap().clear();
            assert_eq!(differential(program, &shared, 2, true), (2, 1), "{name}, helper={through_helper}");
        }
    }
}

#[test]
fn region_merge_undeclared_call_rejected_only_when_reached() {
    let mut shared = empty_shared_state();
    let unknown = shared.symtab.intern("zUndeclaredConstructor");
    let function = helper(&mut shared);
    let call = Instr::Call(Loc::Id(RETURN), false, unknown, vec![Exp::Unit], info());
    shared.functions.get_mut(&function).unwrap().2 = Box::leak(vec![call.clone(), Instr::End].into_boxed_slice());
    let summaries = region_summary::function_effect_summaries(&shared, false, true);
    assert_eq!(summaries[&function].effect, primop::Effect::Unknown);
    for instr in [call, Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Bool(true)], info())] {
        assert!(
            region_summary::instruction_effect(TOP_LEVEL_LET, 0, &instr, &shared, &summaries, false, true).is_none()
        );
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            instr,
            Instr::End,
        ]);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        assert!(merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), None, None)
            .unwrap()
            .is_none());
    }
}

#[test]
fn region_merge_list_construction_and_pattern_matching() {
    let mut shared = empty_shared_state();
    let definitions = crate::ir_parser::IrParser::new()
        .parse(&mut shared.symtab, crate::ir_lexer::new_ir_lexer("union zOption { zSome: %bool, zNone: %unit }"))
        .unwrap();
    shared.type_info = IRTypeInfo::new::<B64>(&definitions);
    let function = helper(&mut shared);
    let parameter = shared.functions[&function].0[0].0;
    let list = shared.symtab.intern("zlist_value");
    let value = shared.symtab.intern("zoption_value");
    let some = shared.symtab.lookup("zSome");
    let none = shared.symtab.lookup("zNone");
    let cons = primop::binary_primops()["cons"];
    assert_eq!(primop::binary_effect(cons), Some(primop::Effect::Pure));
    // 同时执行 cons、取头、取尾与空列表臂；None 的 unit 载荷来自真实 IR 写法。
    for remaining_element in [false, true] {
        let mut body = vec![
            Instr::Decl(list, Ty::List(Box::new(Ty::Bool)), info()),
            Instr::Decl(value, Ty::Union(shared.symtab.lookup("zOption")), info()),
        ];
        if remaining_element {
            body.push(Instr::PrimopBinary(Loc::Id(list), cons, Exp::Id(parameter), Exp::Id(list), info()));
        }
        let empty_pc = body.len() + 6;
        body.extend(vec![
            Instr::PrimopBinary(Loc::Id(list), cons, Exp::Id(parameter), Exp::Id(list), info()),
            Instr::Call(Loc::Id(value), false, some, vec![Exp::Call(Op::Head, vec![Exp::Id(list)])], info()),
            Instr::Copy(Loc::Id(list), Exp::Call(Op::Tail, vec![Exp::Id(list)]), info()),
            Instr::Jump(Exp::Call(Op::IsEmpty, vec![Exp::Id(list)]), empty_pc, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(some, Box::new(Exp::Id(value))), info()),
            Instr::End,
            Instr::Call(Loc::Id(value), false, none, vec![Exp::Unit], info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Kind(some, Box::new(Exp::Id(value))), info()),
            Instr::End,
        ]);
        shared.functions.get_mut(&function).unwrap().2 = Box::leak(body.into_boxed_slice());
        let summaries = region_summary::function_effect_summaries(&shared, false, true);
        assert_eq!(summaries[&function].effect, primop::Effect::Pure);
        assert!(summaries[&function].rejection.is_none());
        shared.function_regions.lock().unwrap().clear();
        assert_eq!(
            differential(
                vec![
                    Instr::Jump(input(0), 3, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                    Instr::Goto(4),
                    Instr::Call(Loc::Id(RETURN), false, function, vec![input(1)], info()),
                    Instr::End,
                ],
                &shared,
                2,
                true
            ),
            (2, 1)
        );
    }
}

/// 多个 End 共享虚拟出口，覆盖函数返回边界。
#[test]
fn region_merge_multiple_returns_common_virtual_exit() {
    let shared = empty_shared_state();
    let mut program = Vec::new();
    for index in 0..4 {
        let pc = program.len();
        program.push(Instr::Jump(input(index), pc + 3, info()));
        program.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()));
        program.push(Instr::End);
    }
    program.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()));
    program.push(Instr::End);
    assert_eq!(differential(program, &shared, 4, true), (5, 1));
}

#[test]
fn region_merge_nested_same_join_and_single_feasible_jump() {
    let shared = empty_shared_state();
    let program = vec![
        Instr::Jump(input(0), 4, info()),
        Instr::Jump(input(0), 4, info()),
        Instr::Copy(Loc::Id(RETURN), input(1), info()),
        Instr::Goto(8),
        Instr::Jump(input(1), 7, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(8),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, true), (3, 1));
}

#[test]
pub(super) fn region_merge_dead_arm_and_guarded_assume() {
    let shared = empty_shared_state();
    let assume = primop::unary_primops()["assume"];
    let program = vec![
        Instr::Jump(input(0), 4, info()),
        Instr::PrimopUnary(Loc::Id(RETURN), assume, Exp::Bool(false), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(RETURN), input(1), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, false), (1, 1));
}

#[test]
fn region_merge_four_item_or_chain_differential() {
    fn emit(index: u32, program: &mut Vec<Instr<Name, B64>>) {
        let branch = program.len();
        program.push(Instr::Jump(input(index), 0, info()));
        if index < 3 {
            emit(index + 1, program);
        } else {
            program.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()));
        }
        let goto = program.len();
        program.push(Instr::Goto(0));
        let taken = program.len();
        program.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()));
        let join = program.len();
        program[branch] = Instr::Jump(input(index), taken, info());
        program[goto] = Instr::Goto(join);
    }
    let mut program = Vec::new();
    emit(0, &mut program);
    program.push(Instr::End);
    let mut analysis = crate::ir::regions::FunctionRegions::new(&program, HAVE_EXCEPTION);
    let branches: Vec<_> =
        program.iter().enumerate().filter_map(|(pc, instr)| matches!(instr, Instr::Jump(..)).then_some(pc)).collect();
    let joins: HashSet<_> = branches.iter().map(|pc| analysis.region(*pc).unwrap().join).collect();
    assert_eq!(joins.len(), 4, "四层 OR 必须有四个不同汇合点");
    let shared = empty_shared_state();
    assert_eq!(differential(program, &shared, 4, true), (5, 1));
}

#[test]
fn region_merge_seeded_random_pure_ir() {
    fn emit(depth: u32, seed: &mut u64, function: Name, program: &mut Vec<Instr<Name, B64>>) {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let index = (*seed >> 32) as u32 % 4;
        if depth == 0 {
            program.push(Instr::Call(Loc::Id(RETURN), false, function, vec![input(index)], info()));
            if *seed & 1 != 0 {
                program.push(Instr::PrimopUnary(
                    Loc::Id(RETURN),
                    primop::unary_primops()["not"],
                    Exp::Id(RETURN),
                    info(),
                ));
            }
            if *seed & 7 == 0 {
                let temporary = test_name(1000 + program.len() as u32);
                program.push(Instr::Decl(temporary, Ty::Unit, info()));
                program.push(Instr::PrimopUnary(
                    Loc::Id(temporary),
                    primop::unary_primops()["assume"],
                    input((*seed >> 16) as u32 % 4),
                    info(),
                ));
            }
            return;
        }
        let branch = program.len();
        program.push(Instr::Jump(input(index), 0, info()));
        emit(depth - 1, seed, function, program);
        let goto = program.len();
        program.push(Instr::Goto(0));
        let taken = program.len();
        emit(depth - 1, seed, function, program);
        let join = program.len();
        program[branch] = Instr::Jump(input(index), taken, info());
        program[goto] = Instr::Goto(join);
    }
    for initial in [1, 7, 42, 123, 0x5eed, 0xcafe, 0xdeadbeef, u64::MAX] {
        let mut shared = empty_shared_state();
        let function = helper(&mut shared);
        let mut seed = initial;
        let mut program = Vec::new();
        emit(3, &mut seed, function, &mut program);
        program.push(Instr::End);
        let counts = differential(program, &shared, 4, false);
        assert_eq!(counts.1, 1, "种子 {initial} 必须合并成单路径");
    }
}

#[test]
fn region_merge_single_arm_register_read_union_and_guard() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern(Box::leak(zencode::encode("region_lazy_register").into_boxed_str()));
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info()),
        Instr::End,
    ]);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
    frame.regs_mut().insert(register, false, UVal::Uninit(Box::leak(Box::new(Ty::Bool))));
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    let output = Mutex::new(0);
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &output,
        &move |_, _, result, _, solver, output| {
            let Ok((Run::Finished(_), frame)) = result else {
                panic!("单臂读取必须成功");
            };
            *output.lock().unwrap() += 1;
            assert!(frame.regs().get_last_if_initialized(register).is_some());
            let records = frame.region_merge_records();
            assert_eq!(records.len(), 1);
            assert_eq!(records[0].single_arm_reads.len(), 1);
            assert_eq!(records[0].single_arm_reads[0].guard, smtlib::Exp::Var(condition));
            assert_eq!(
                solver
                    .trace()
                    .to_vec()
                    .iter()
                    .filter(|event| matches!(event, Event::ReadReg(reg, _, _) if *reg == register))
                    .count(),
                1
            );
        },
    );
    assert_eq!(*output.lock().unwrap(), 1);
}

#[test]
fn region_merge_pow_int_fresh_equations_and_local_variable() {
    let shared = empty_shared_state();
    let base = test_name(960);
    let temporary = test_name(961);
    let program = vec![
        Instr::Decl(base, Ty::I128, info()),
        Instr::PrimopUnary(Loc::Id(base), primop::unary_primops()["isla_bool_to_bit"], input(1), info()),
        Instr::PrimopBinary(
            Loc::Id(base),
            primop::binary_primops()["zero_extend"],
            Exp::Id(base),
            Exp::I128(128),
            info(),
        ),
        Instr::Jump(input(0), 7, info()),
        Instr::Init(temporary, Ty::I128, Exp::I128(2), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(10),
        Instr::PrimopBinary(Loc::Id(base), primop::binary_primops()["pow_int"], Exp::Id(base), Exp::I128(3), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(base), Exp::I128(1)]), info()),
        Instr::Goto(10),
        Instr::End,
    ];
    let merged_paths = paths(program.clone(), &shared, 2, true);
    assert_eq!(merged_paths.len(), 1);
    assert!(
        merged_paths[0].records.iter().all(|record| record.input_symbols.iter().all(|symbol| symbol.id < 2)),
        "纯原语的新鲜中间定义不是自由输入"
    );
    assert_eq!(differential(program, &shared, 2, true), (2, 1));
}

pub(super) fn check_direct_memory_effect_rejection() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::PrimopVariadic(
            Loc::Id(RETURN),
            primop::variadic_primops()["platform_write_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::zeros(64)), Exp::I128(1), Exp::Bits(B64::zeros(8))],
            SourceLoc::new(0, 17, 1, 17, 8),
        ),
        Instr::End,
    ]);
    shared.symtab.set_files(vec!["region.sail"]);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.ordered_events = true;
    let state = TaskState::new().with_execution_limits(limits);
    let queue = Worker::new_lifo();
    let sink = SingleForkSink { queue: &queue };
    let before = solver.trace().to_vec().len();
    for _ in 0..2 {
        let outcome = region_merge::try_region(
            condition,
            3,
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
        )
        .unwrap();
        assert!(matches!(outcome, region_merge::RegionResult::Rejected));
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.trace().to_vec().len(), before);
    }
    assert!(queue.is_empty());
    let report = shared.execution_stats.merge_json();
    assert_eq!(report["negative_cache_hits"], 0, "直接效应必须在每次执行到该指令时检查");
    assert!(state.region_negative_cache.lock().unwrap().is_empty());
    let detail = shared.execution_stats.arm_unsupported_json(&shared.symtab);
    assert_eq!(detail["top"][0]["reason"], "SpeculativeRejectReason::StateEffect");
    assert_eq!(detail["top"][0]["target_pc"], 3);
    assert_eq!(detail["top"][0]["location"], "region.sail 17:1 - 17:8");
}

pub(super) fn check_region_rejection_locations_and_budget() {
    let shared = empty_shared_state();
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let state = TaskState::new()
        .with_execution_limits(ExecutionLimits::default().with_path_merging(true))
        .with_region_step_budget(0);
    let queue = Worker::new_lifo();
    assert!(matches!(
        region_merge::try_region(
            condition,
            3,
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &SingleForkSink { queue: &queue },
            &mut frame,
            &state,
            &shared,
            &mut solver,
            info()
        )
        .unwrap(),
        region_merge::RegionResult::Rejected
    ));
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(frame.pc, 0);
    assert!(state.region_negative_cache.lock().unwrap().is_empty(), "动态预算拒绝不能缓存");
    let loop_body: Vec<Instr<Name, B64>> =
        vec![Instr::Jump(input(0), 3, info()), Instr::Goto(0), Instr::End, Instr::End];
    let mut regions = crate::ir::regions::FunctionRegions::new(&loop_body, HAVE_EXCEPTION);
    assert_eq!(regions.region(0), Err(crate::ir::regions::RegionRejection::HasBackEdge));
}

pub(super) fn check_region_read_after_write_location() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    shared.symtab.set_files(vec!["region.sail"]);
    let reg = shared.symtab.intern("zregister");
    let source = SourceLoc::new(0, 23, 1, 23, 10);
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), source),
        Instr::End,
    ]);
    frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(false)));
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    assert!(merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), None, None)
        .unwrap()
        .is_none());
    let report = shared.execution_stats.arm_unsupported_json(&shared.symtab);
    assert_eq!(report["top"][0]["reason"], "SpeculativeRejectReason::RegisterReadAfterWrite");
    assert_eq!(report["top"][0]["source_loc"], serde_json::json!(source));
}

#[test]
fn region_merge_inner_commit_then_outer_rollback_with_assertion() {
    for jumps in [false, true] {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let asserted = shared.symtab.intern("zasserted");
        let parameter = test_name(971);
        let body = Box::leak(
            vec![
                Instr::PrimopBinary(
                    Loc::Id(RETURN),
                    primop::binary_primops()["optimistic_assert"],
                    Exp::Id(parameter),
                    Exp::String("条件".into()),
                    info(),
                ),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::End,
            ]
            .into_boxed_slice(),
        );
        shared.functions.insert(asserted, (vec![(parameter, &Ty::Bool)], &Ty::Bool, body));
        let reg = shared.symtab.intern("zregister");
        shared.registers.insert(reg, Ty::Bool);
        let unit = test_name(970);
        let mut program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(11),
            Instr::Jump(input(1), 7, info()),
            Instr::Decl(unit, Ty::Unit, info()),
            Instr::Call(Loc::Id(RETURN), false, asserted, vec![input(2)], info()),
            Instr::Goto(8),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::Goto(11),
            Instr::End,
        ];
        if jumps {
            program[5] =
                Instr::Call(Loc::Id(unit), false, SAIL_ASSERT, vec![input(2), Exp::String("内层断言".into())], info());
            program.insert(6, Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()));
            for instr in &mut program {
                match instr {
                    Instr::Jump(_, target, _) | Instr::Goto(target) if *target >= 6 => *target += 1,
                    _ => (),
                }
            }
            let mut definitions = vec![crate::ir::Def::Fn(TOP_LEVEL_LET, vec![], program)];
            crate::ir::assertions_to_jumps(&mut definitions);
            let crate::ir::Def::Fn(_, _, body) = definitions.pop().unwrap() else { unreachable!() };
            program = body;
        }
        // 寄存器由入口初始化；外层的写后读只能在内层已提交之后触发拒绝。
        // 此处先用真实执行直接检查拒绝不会泄漏到调度边界。
        let mut limits = ExecutionLimits::default().with_path_merging(true).with_region_loop_analysis(true);
        limits.ordered_events = true;
        let forked = paths(program.clone(), &shared, 3, false);
        let merged =
            paths_with_state(program.clone(), &shared, 3, limits.clone(), crate::memory::Memory::new(), |_| ());
        let counts = equivalent_paths(&forked, &merged, 3, false);
        assert_eq!(counts, (3, 2));
        let mut frame = make_frame(program);
        frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(false)));
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        for index in 0..3 {
            let symbol = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(symbol)));
        }
        let before = solver.trace().to_vec().len();
        shared.execution_stats.reset();
        let handler = ExecutionLimitHandler::new(&limits);
        assert!(merge_region_for_test(
            Sym { id: 0 },
            3,
            &mut frame,
            &shared,
            &mut solver,
            info(),
            Some(&handler),
            None
        )
        .unwrap()
        .is_none());
        assert!(frame.region_merge_records().is_empty(), "内层提交后外层回滚必须丢弃全部新记录");
        assert!(shared.execution_stats.merge_json()["successes"].as_u64().unwrap() > 0, "外层回滚前内层必须实际提交");
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.trace().to_vec().len(), before, "回滚不得泄漏断言、定义或寄存器事件");
        assert_eq!(frame.regs().get_last_if_initialized(reg), Some(&Val::Bool(false)));
        assert!(!frame.vars().contains_key(&unit), "内层局部槽位不得泄漏");
        assert!(
            solver
                .check_sat_with(&smtlib::Exp::Not(Box::new(smtlib::Exp::Var(Sym { id: 2 }))), info())
                .is_sat()
                .unwrap(),
            "内层断言不得限制回滚后的输入域"
        );
        let state = TaskState::new().with_execution_limits(limits);
        let output = Mutex::new(0);
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &output,
            &|_, _, result, _, solver, output| {
                assert_eq!(solver.transaction_depth(), 0);
                match result {
                    Ok((Run::Finished(_), _)) => *output.lock().unwrap() += 1,
                    Err((ExecError::AssertionFailure(..), _)) => (),
                    _ => panic!("拒绝必须在区域边界回滚"),
                }
            },
        );
        assert_eq!(*output.lock().unwrap(), 2);
        assert!(
            shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::RegisterReadAfterWrite"]
                .as_u64()
                .unwrap()
                > 0
        );
    }
}

fn policy_limits(shared: &SharedState<B64>, rules: Vec<(Name, crate::config::MergeMode)>) -> ExecutionLimits {
    use crate::config::{ExecutionLimitsConfig, MergePolicyConfig, MergePolicySelectorConfig};
    let config = ExecutionLimitsConfig {
        path_merge: crate::config::PathMergeConfig {
            regions: Some(
                rules
                    .into_iter()
                    .map(|(name, mode)| {
                        crate::config::PathMergeRegionConfig::MergePolicy(MergePolicyConfig {
                            mode,
                            selector: MergePolicySelectorConfig::Function(shared.symtab.to_str(name).to_owned()),
                        })
                    })
                    .collect(),
            ),
            ..Default::default()
        },
        ..ExecutionLimitsConfig::default()
    };
    ExecutionLimits::default().with_config(&config, &shared.symtab)
}

#[test]
fn region_merge_force_process_failure_and_off_conflict() {
    use crate::config::MergeMode;
    if let Ok(case) = std::env::var("ISLA_REGION_FORCE_CASE") {
        let mut shared = empty_shared_state();
        let root = shared.symtab.intern("zroot");
        let callee = helper(&mut shared);
        let argument = test_name(980);
        shared.functions.insert(
            callee,
            (
                vec![(argument, &Ty::Bool)],
                &Ty::Bool,
                Box::leak(
                    vec![
                        Instr::Jump(Exp::Id(argument), 3, info()),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                        Instr::Goto(4),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                        Instr::End,
                    ]
                    .into_boxed_slice(),
                ),
            ),
        );
        let program = if case == "off" {
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::Call(Loc::Id(RETURN), false, callee, vec![input(1)], info()),
                Instr::End,
            ]
        } else if case == "static" {
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::PrimopVariadic(
                    Loc::Id(RETURN),
                    primop::variadic_primops()["platform_write_mem"],
                    Vec::new(),
                    info(),
                ),
                Instr::End,
            ]
        } else {
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::Exit(ExitCause::Explicit, info()),
                Instr::End,
            ]
        };
        let rules = if case == "off" {
            vec![(root, MergeMode::Force), (callee, MergeMode::Off)]
        } else {
            vec![(root, MergeMode::Force)]
        };
        let state = TaskState::new().with_execution_limits(policy_limits(&shared, rules));
        let mut frame = make_frame(program);
        frame.function_name = root;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        for index in 0..2 {
            let symbol = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(symbol)));
        }
        let queue = Worker::new_lifo();
        let result = run_loop(
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &SingleForkSink { queue: &queue },
            &mut frame,
            &state,
            &shared,
            &mut solver,
        );
        panic!("强制失败必须退出进程：{}", result.is_ok());
    }
    for case in ["static", "dynamic", "off"] {
        let started = Instant::now();
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--exact")
            .arg("executor::tests::region_merge_tests::region_merge_force_process_failure_and_off_conflict")
            .arg("--nocapture")
            .env("ISLA_REGION_FORCE_CASE", case)
            .env("ISLA_STATS", "1")
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(speculation::FORCE_MERGE_EXIT_CODE),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(started.elapsed() < Duration::from_secs(10));
        let stderr = String::from_utf8(output.stderr).unwrap();
        let diagnostic: serde_json::Value =
            stderr.lines().find_map(|line| serde_json::from_str(line).ok()).expect("必须输出结构化诊断");
        let stats: serde_json::Value = stderr
            .lines()
            .find_map(|line| line.strip_prefix("[MERGE_STATS] "))
            .map(|line| serde_json::from_str(line).unwrap())
            .expect("强退前必须报告规则统计");
        if case == "off" {
            assert_eq!(stats["rules"]["0"]["failure_reasons"]["SpeculativeRejectReason::PolicyOff"], 1);
        }
        assert_eq!(diagnostic["kind"], "force_region_merge_failure");
        assert!(diagnostic["rule"].is_u64());
        if case == "off" {
            assert_eq!(diagnostic["reason"], "SpeculativeRejectReason::PolicyOff");
            assert!(!diagnostic["force_origin"].is_null());
        }
    }
}

#[test]
fn region_merge_policy_inheritance_and_global_off() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::region_merge_policy_inheritance_and_global_off")) {
        return;
    }
    use crate::config::{MergeMode, RegionOptions};
    RegionOptions { partial_commit_control: false, ..Default::default() }.configure();
    for (outer, inner, expected) in
        [(MergeMode::Adaptive, Some(MergeMode::Off), 3), (MergeMode::Adaptive, None, 1), (MergeMode::Force, None, 1)]
    {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let root = shared.symtab.intern("zroot");
        let callee = helper(&mut shared);
        let argument = test_name(981);
        shared.functions.insert(
            callee,
            (
                vec![(argument, &Ty::Bool)],
                &Ty::Bool,
                Box::leak(
                    vec![
                        Instr::Jump(Exp::Id(argument), 3, info()),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                        Instr::Goto(4),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                        Instr::End,
                    ]
                    .into_boxed_slice(),
                ),
            ),
        );
        let mut rules = vec![(root, outer)];
        if let Some(inner) = inner {
            rules.push((callee, inner));
        }
        let state = TaskState::new().with_execution_limits(policy_limits(&shared, rules));
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Call(Loc::Id(RETURN), false, callee, vec![input(1)], info()),
            Instr::End,
        ]);
        frame.function_name = root;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        for index in 0..2 {
            let symbol = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(symbol)));
        }
        let output = Mutex::new(0);
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &output,
            &|_, _, result, _, _, output| {
                assert!(matches!(result, Ok((Run::Finished(_), _))));
                *output.lock().unwrap() += 1;
            },
        );
        assert_eq!(*output.lock().unwrap(), expected);
        assert!(shared.execution_stats.merge_json()["rules"]["0"]["attempts"].as_u64().unwrap() > 0);
    }
}

#[test]
fn region_merge_callee_have_exception_write_rejects() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let function = helper(&mut shared);
    shared.functions.get_mut(&function).unwrap().2 = Box::leak(
        vec![
            Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(false), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(RETURN), false, function, vec![input(1)], info()),
        Instr::End,
    ]);
    frame.lets_mut().insert(HAVE_EXCEPTION, UVal::Init(Val::Bool(false)));
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(test_name(901), UVal::Init(Val::Bool(true)));
    assert!(merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), None, None)
        .unwrap()
        .is_none());
    assert_eq!(shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::CalleeStateWrite"], 1);
}

#[test]
fn region_merge_non_returning_helper_exempts_effects_but_rejects_executed_exit() {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let throwing = shared.symtab.intern("zthrowing");
    let wrapper = helper(&mut shared);
    let argument = shared.functions[&wrapper].0[0].0;
    shared.functions.insert(
        throwing,
        (
            Vec::new(),
            &Ty::Bool,
            Box::leak(
                vec![
                    Instr::Copy(Loc::Id(CURRENT_EXCEPTION), Exp::Unit, info()),
                    Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()),
                    Instr::Arbitrary,
                ]
                .into_boxed_slice(),
            ),
        ),
    );
    shared.functions.get_mut(&wrapper).unwrap().2 = Box::leak(
        vec![
            Instr::Jump(Exp::Id(argument), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
            Instr::Call(Loc::Id(RETURN), false, throwing, Vec::new(), info()),
            Instr::Copy(Loc::Id(CURRENT_EXCEPTION), Exp::Unit, info()),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    let summaries = region_summary::function_effect_summaries(&shared, false, true);
    assert!(summaries[&throwing].non_returning);
    assert!(!summaries[&wrapper].non_returning);
    assert_eq!(summaries[&wrapper].effect, primop::Effect::Pure);
    assert_eq!(
        differential(
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::Call(Loc::Id(RETURN), false, wrapper, vec![Exp::Bool(false)], info()),
                Instr::End,
            ],
            &shared,
            1,
            true
        ),
        (2, 1)
    );
    for execute_exception in [false, true] {
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Call(Loc::Id(RETURN), false, wrapper, vec![Exp::Bool(execute_exception)], info()),
            Instr::End,
        ]);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let result = merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), None, None).unwrap();
        assert_eq!(result.is_some(), !execute_exception);
        if execute_exception {
            let stats = shared.execution_stats.arm_unsupported_json(&shared.symtab);
            assert_eq!(stats["top"][0]["reason"], "SpeculativeRejectReason::RegionEscaped");
            assert_eq!(stats["top"][0]["rejected_function"], "region_pure_helper");
            assert_eq!(stats["top"][0]["target_pc"], 3);
            assert!(frame.region_merge_records().is_empty(), "拒绝后必须回滚合并记录");
            assert!(
                matches!(frame.lets().get(&HAVE_EXCEPTION), Some(UVal::Init(Val::Bool(false)))),
                "异常出口拒绝不得执行异常状态写入"
            );
        }
    }
}

#[test]
fn region_merge_non_returning_requires_all_paths_and_preserves_normal_writes() {
    let mut shared = empty_shared_state();
    let function = helper(&mut shared);
    let argument = shared.functions[&function].0[0].0;
    let register = shared.symtab.intern("znormal_write");
    shared.registers.insert(register, Ty::Bool);
    shared.functions.get_mut(&function).unwrap().2 = Box::leak(
        vec![
            Instr::Jump(Exp::Id(argument), 4, info()),
            Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()),
            Instr::Arbitrary,
            Instr::End,
            Instr::Copy(Loc::Id(register), Exp::Bool(true), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    let summaries = region_summary::function_effect_summaries(&shared, false, true);
    assert!(!summaries[&function].non_returning);
    assert_eq!(summaries[&function].effect, primop::Effect::WritesState);
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Bool(true)], info()),
        Instr::End,
    ]);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    assert!(merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), None, None)
        .unwrap()
        .is_none());
}

#[test]
fn region_merge_non_returning_fixed_point_is_conservative_for_recursion_and_exception_state() {
    let mut shared = empty_shared_state();
    let a = shared.symtab.intern("za");
    let b = shared.symtab.intern("zb");
    let call = |function| Instr::Call(Loc::Id(RETURN), false, function, Vec::new(), info());
    let throwing = || vec![Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()), Instr::Arbitrary];
    for (body_a, body_b, expected_a, expected_b) in [
        (vec![call(b), Instr::End], throwing(), true, true),
        (vec![call(a), Instr::End], throwing(), false, true),
        (vec![call(b), Instr::End], vec![call(a), Instr::End], false, false),
        (
            vec![Instr::Jump(input(0), 2, info()), call(a), Instr::Exit(ExitCause::Explicit, info())],
            throwing(),
            false,
            true,
        ),
        (vec![Instr::Exit(ExitCause::MatchFailure, info())], throwing(), true, true),
        (vec![Instr::Arbitrary], throwing(), false, true),
        (
            vec![Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()), Instr::Goto(2), Instr::End],
            throwing(),
            true,
            true,
        ),
        (
            vec![
                Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()),
                Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(false), info()),
                Instr::End,
            ],
            throwing(),
            false,
            true,
        ),
        (vec![Instr::Goto(0)], throwing(), false, true),
        (vec![call(b), Instr::Exit(ExitCause::Explicit, info())], vec![Instr::Goto(0)], false, false),
        (
            vec![call(b), Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), info()), Instr::End],
            vec![Instr::End],
            true,
            false,
        ),
        (
            vec![
                Instr::Copy(Loc::Id(HAVE_EXCEPTION), input(0), info()),
                Instr::Jump(Exp::Id(HAVE_EXCEPTION), 3, info()),
                Instr::Exit(ExitCause::Explicit, info()),
                Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(false), info()),
                Instr::End,
            ],
            throwing(),
            false,
            true,
        ),
        (vec![Instr::Jump(Exp::Id(HAVE_EXCEPTION), 2, info()), Instr::End, Instr::Arbitrary], throwing(), false, true),
    ] {
        shared.functions.insert(a, (Vec::new(), &Ty::Bool, Box::leak(body_a.into_boxed_slice())));
        shared.functions.insert(b, (Vec::new(), &Ty::Bool, Box::leak(body_b.into_boxed_slice())));
        let summaries = region_summary::function_effect_summaries(&shared, false, true);
        assert_eq!(summaries[&a].non_returning, expected_a);
        assert_eq!(summaries[&b].non_returning, expected_b);
    }
}

#[test]
fn region_merge_unique_monomorphize_and_retry_in_real_arms() {
    let shared = empty_shared_state();
    let result = test_name(990);
    let temporary = test_name(991);
    let program = vec![
        Instr::Decl(result, Ty::Bits(128), info()),
        Instr::PrimopUnary(Loc::Id(result), primop::unary_primops()["isla_bool_to_bit"], input(0), info()),
        Instr::PrimopBinary(
            Loc::Id(result),
            primop::binary_primops()["zero_extend"],
            Exp::Id(result),
            Exp::I128(128),
            info(),
        ),
        Instr::Jump(input(0), 9, info()),
        Instr::Monomorphize(test_name(900), Ty::Bool, info()),
        Instr::Decl(temporary, Ty::I128, info()),
        Instr::PrimopBinary(
            Loc::Id(temporary),
            primop::binary_primops()["pow_int"],
            Exp::I128(3),
            Exp::Id(result),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(temporary), Exp::I128(3)]), info()),
        Instr::Goto(13),
        Instr::Monomorphize(test_name(900), Ty::Bool, info()),
        Instr::Decl(temporary, Ty::I128, info()),
        Instr::PrimopBinary(
            Loc::Id(temporary),
            primop::binary_primops()["pow_int"],
            Exp::I128(3),
            Exp::Id(result),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(temporary), Exp::I128(3)]), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 1, true), (2, 1));
}

#[test]
fn default_symbolic_dag_merges_a_diamond_and_honors_explicit_disable() {
    let shared = empty_shared_state();
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let disabled = crate::config::ExecutionLimitsConfig {
        path_merge: crate::config::PathMergeConfig { enabled: Some(false), ..Default::default() },
        ..Default::default()
    };
    for (config, expected_paths) in [(None, 1), (Some(&disabled), 2)] {
        let results = paths_with_state(
            program.clone(),
            &shared,
            1,
            ExecutionLimits::for_symbolic_dag(config, &shared.symtab),
            crate::memory::Memory::new(),
            |_| {},
        );
        assert_eq!(results.len(), expected_paths);
        assert_eq!(results.iter().map(|path| path.records.len()).sum::<usize>(), usize::from(config.is_none()));
    }
}

#[test]
fn region_merge_retry_joins_all_candidates() {
    let shared = empty_shared_state();
    let length = test_name(990);
    let result = test_name(991);
    let program = vec![
        Instr::Decl(length, Ty::I128, info()),
        Instr::Decl(result, Ty::I128, info()),
        Instr::Jump(input(0), 7, info()),
        Instr::PrimopUnary(Loc::Id(length), primop::unary_primops()["isla_bool_to_bit"], input(1), info()),
        Instr::PrimopUnary(Loc::Id(length), primop::unary_primops()["sail_unsigned"], Exp::Id(length), info()),
        Instr::PrimopBinary(
            Loc::Id(result),
            primop::binary_primops()["pow_int"],
            Exp::I128(3),
            Exp::Id(length),
            info(),
        ),
        Instr::Goto(8),
        Instr::Copy(Loc::Id(result), Exp::I128(3), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(result), Exp::I128(3)]), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, true), (3, 1));
}

#[test]
fn region_merge_unique_retry_gate_preserves_guard_checkpoint_and_fraction() {
    let shared = empty_shared_state();
    let mut frame = make_frame(vec![Instr::Jump(input(0), 1, info()), Instr::End]);
    frame.speculation_mode = SpeculationMode::On;
    frame.region_execution = Some(region_merge::RegionExecution {
        remote_cancel: None,
        region: Arc::new(crate::ir::regions::Region {
            branch_pc: 0,
            has_back_edge: false,
            join: crate::ir::regions::RegionPoint::Instruction(1),
            nodes: Default::default(),
            kind: crate::ir::regions::RegionKind::Reconvergent,
            local_variables: Default::default(),
        }),
        entry_depth: 0,
        catch_return: None,
        write_depth: 0,
        depth: 1,
        remaining: Some(Arc::new(AtomicUsize::new(10))),
        iteration_budget: None,
        additional_fragments: None,
        mode: crate::config::MergeMode::Adaptive,
        origin: (frame.function_name, 0, info()),
        handles_loop_branches: false,
        local_control_slice: None,
        pending_branch: None,
        verified_prefix: None,
        wave_stop: None,
        continuation_pc: None,
        ordinary_effect_exits: false,
        terminal_exits: false,
        ordinary_effect: None,
    });
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let symbol = solver.declare_const(smtlib::Ty::Bool, info());
    let tx = solver.start_transaction_with_guard(Some(smtlib::Exp::Var(symbol)));
    let state = TaskState::new();
    let queue = Worker::new_lifo();
    let mut fraction = Fraction::one();
    symbolic_length::fork_retry_operand(
        RetryOperandKind::Condition,
        symbol,
        smtlib::Exp::Var(symbol),
        smtlib::Exp::Not(Box::new(smtlib::Exp::Var(symbol))),
        &[Val::Symbolic(symbol)],
        info(),
        TaskId::fresh(),
        &mut fraction,
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &mut solver,
        &empty_shared_state(),
    )
    .unwrap();
    assert!(queue.is_empty());
    assert!(fraction.is_one());
    assert_eq!(solver.transaction_depth(), 1);
    solver.rollback_transaction(tx);
    assert!(solver.check_sat_with(&smtlib::Exp::Not(Box::new(smtlib::Exp::Var(symbol))), info()).is_sat().unwrap());
    assert!(shared.function_regions.lock().unwrap().is_empty());
}

#[test]
fn region_merge_nested_single_read_keeps_complete_guard() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zregister");
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        Instr::Jump(input(1), 6, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info()),
        Instr::End,
    ]);
    frame.regs_mut().insert(register, false, UVal::Uninit(&Ty::Bool));
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let g = solver.declare_const(smtlib::Ty::Bool, info());
    let h = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(g)));
    frame.vars_mut().insert(test_name(901), UVal::Init(Val::Symbolic(h)));
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &(),
        &move |_, _, result, _, mut solver, _| {
            let Ok((Run::Finished(_), frame)) = result else {
                panic!("嵌套读取必须成功合并");
            };
            let exact = smtlib::Exp::And(Box::new(smtlib::Exp::Var(g)), Box::new(smtlib::Exp::Var(h)));
            for record in frame.region_merge_records() {
                for read in record.single_arm_reads.iter() {
                    assert!(
                        solver
                            .check_sat_with(
                                &smtlib::Exp::Neq(Box::new(read.guard.clone()), Box::new(exact.clone())),
                                info()
                            )
                            .is_unsat()
                            .unwrap(),
                        "外层不得把嵌套读取的 guard 弱化"
                    );
                }
            }
        },
    );
}

#[test]
fn region_merge_partial_register_write_reuses_original_unwritten_fields() {
    let mut shared = empty_shared_state();
    let register = shared.symtab.intern("zregister");
    let structure = shared.symtab.intern("zstructure");
    let x = shared.symtab.intern("zx");
    let y = shared.symtab.intern("zy");
    shared.type_info.structs.insert(structure, std::collections::BTreeMap::from([(x, Ty::Bool), (y, Ty::Bool)]));
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Field(Box::new(Exp::Id(register)), y), info()),
        Instr::Goto(5),
        Instr::Copy(Loc::Field(Box::new(Loc::Id(register)), x), Exp::Bool(true), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ]);
    frame.regs_mut().insert(register, false, UVal::Uninit(Box::leak(Box::new(Ty::Struct(structure)))));
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    let count = Mutex::new(0);
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &count,
        &move |_, _, result, _, mut solver, count| {
            let Ok((Run::Finished(_), frame)) = result else {
                panic!("部分字段写与另一臂读取必须合并成功");
            };
            *count.lock().unwrap() += 1;
            let Val::Struct(merged) = frame.regs().get_last_if_initialized(register).unwrap() else {
                panic!("必须保留结构寄存器");
            };
            let events = solver.trace().to_vec();
            let original = events
                .iter()
                .find_map(|event| match event {
                    Event::ReadReg(reg, _, Val::Struct(fields)) if *reg == register => Some(&fields[&y]),
                    _ => None,
                })
                .expect("另一臂读取必须保存前置值");
            let unequal = smtlib::Exp::Neq(
                Box::new(smt_value(&merged[&y], info()).unwrap()),
                Box::new(smt_value(original, info()).unwrap()),
            );
            assert!(
                solver.check_sat_with(&unequal, info()).is_unsat().unwrap(),
                "未写字段在全部分支中必须等于同一前置值"
            );
        },
    );
    assert_eq!(*count.lock().unwrap(), 1);
}

#[test]
fn region_merge_repeated_pure_calls_keep_distinct_local_initial_values() {
    let mut shared = empty_shared_state();
    let function = helper(&mut shared);
    let argument = test_name(1010);
    let local = test_name(1011);
    let first = test_name(1012);
    let second = test_name(1013);
    shared.functions.insert(
        function,
        (
            vec![(argument, &Ty::Bool)],
            &Ty::Bool,
            Box::leak(
                vec![
                    Instr::Decl(local, Ty::Bool, info()),
                    Instr::Jump(Exp::Id(argument), 4, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(local), info()),
                    Instr::Goto(5),
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(local), info()),
                    Instr::End,
                ]
                .into_boxed_slice(),
            ),
        ),
    );
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(8),
        Instr::Decl(first, Ty::Bool, info()),
        Instr::Decl(second, Ty::Bool, info()),
        Instr::Call(Loc::Id(first), false, function, vec![input(1)], info()),
        Instr::Call(Loc::Id(second), false, function, vec![input(1)], info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Neq, vec![Exp::Id(first), Exp::Id(second)]), info()),
        Instr::End,
    ]);
    frame.function_name = TOP_LEVEL_LET;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let outer = solver.declare_const(smtlib::Ty::Bool, info());
    let inner = solver.declare_const(smtlib::Ty::Bool, info());
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(outer)));
    frame.vars_mut().insert(test_name(901), UVal::Init(Val::Symbolic(inner)));
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &(),
        &move |_, _, result, _, mut solver, _| {
            let Ok((Run::Finished(value), frame)) = result else {
                panic!("两次纯调用必须完成");
            };
            assert!(!frame.region_merge_records().is_empty());
            for selected in [true, false] {
                let guard = smtlib::Exp::And(
                    Box::new(smtlib::Exp::Var(outer)),
                    Box::new(if selected {
                        smtlib::Exp::Var(inner)
                    } else {
                        smtlib::Exp::Not(Box::new(smtlib::Exp::Var(inner)))
                    }),
                );
                assert!(
                    solver
                        .check_sat_with(
                            &smtlib::Exp::And(Box::new(guard), Box::new(smt_value(&value, info()).unwrap())),
                            info()
                        )
                        .is_sat()
                        .unwrap(),
                    "每次调用的未初始化局部值必须保持相互独立"
                );
            }
        },
    );
}

#[test]
fn region_merge_prior_fresh_definitions_remain_dependencies_after_next_merge() {
    let shared = empty_shared_state();
    let base = test_name(1020);
    let program = vec![
        Instr::Decl(base, Ty::I128, info()),
        Instr::PrimopUnary(Loc::Id(base), primop::unary_primops()["isla_bool_to_bit"], input(1), info()),
        Instr::PrimopBinary(
            Loc::Id(base),
            primop::binary_primops()["zero_extend"],
            Exp::Id(base),
            Exp::I128(128),
            info(),
        ),
        Instr::Jump(input(0), 6, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(8),
        Instr::PrimopBinary(Loc::Id(base), primop::binary_primops()["pow_int"], Exp::Id(base), Exp::I128(3), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(base), Exp::I128(1)]), info()),
        Instr::Jump(input(1), 11, info()),
        Instr::Copy(Loc::Id(RETURN), input(0), info()),
        Instr::Goto(12),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Not, vec![input(0)]), info()),
        Instr::End,
    ];
    let merged = paths(program, &shared, 2, true);
    assert_eq!(merged.len(), 1);
    assert!(merged[0].records.len() >= 2);
    for record in merged[0].records.iter() {
        assert!(
            record.input_symbols.iter().all(|symbol| symbol.id < 2),
            "历史纯原语的新鲜定义不能在后续区域提交后重新变成自由输入"
        );
    }
}

#[test]
fn region_merge_force_static_validation_before_execution() {
    let mut shared = empty_shared_state();
    let function = shared.symtab.intern("zloop");
    shared.functions.insert(
        function,
        (
            Vec::new(),
            &Ty::Bool,
            Box::leak(
                vec![Instr::Jump(input(0), 3, info()), Instr::Goto(0), Instr::End, Instr::End].into_boxed_slice(),
            ),
        ),
    );
    let limits = policy_limits(&shared, vec![(function, crate::config::MergeMode::Force)]);
    let diagnostic = validate_force_regions(&shared, &limits).unwrap_err();
    let diagnostic: serde_json::Value =
        serde_json::from_str(&diagnostic).expect("加载期 Force 拒绝也必须给出结构化诊断");
    assert_eq!(diagnostic["rule"], 0);
    assert_eq!(diagnostic["function"], "loop");
    assert_eq!(diagnostic["branch_pc"], 0);
    assert_eq!(diagnostic["reason"], "SpeculativeRejectReason::HasBackEdge");
}

#[test]
fn region_merge_force_preflight_shares_constant_return_pruning() {
    use crate::config::MergeMode;
    use crate::ir::regions::RegionPoint;

    const BRANCH_PC: usize = 0;
    const CONSTANT_PC: usize = 5;
    let fixture = |condition| {
        let mut shared = empty_shared_state();
        let function = shared.symtab.intern("zforce_constant_region");
        let helper = shared.symtab.intern("zforce_constant_helper");
        let flag = test_name(1030);
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(10),
            Instr::Decl(flag, Ty::Bool, info()),
            Instr::Call(Loc::Id(flag), false, helper, vec![], info()),
            Instr::Jump(Exp::Id(flag), 9, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::Goto(10),
            Instr::End,
            Instr::Goto(5),
            Instr::End,
        ];
        shared.functions.insert(
            helper,
            (
                vec![],
                &Ty::Bool,
                Box::leak(
                    vec![Instr::Copy(Loc::Id(RETURN), Exp::Bool(condition), info()), Instr::End].into_boxed_slice(),
                ),
            ),
        );
        shared.functions.insert(function, (vec![], &Ty::Bool, Box::leak(program.clone().into_boxed_slice())));
        (shared, function, program)
    };

    let mut expected = None;
    for (preflight_first, preflight_last) in [(false, false), (true, false), (false, true)] {
        let (shared, function, program) = fixture(false);
        let mut force = policy_limits(&shared, vec![(function, MergeMode::Force)]);
        force.region_loop_analysis = false;
        let mut adaptive = ExecutionLimits::default().with_path_merging(true);
        adaptive.region_loop_analysis = force.region_loop_analysis;
        validate_force_regions(&shared, &adaptive).unwrap();
        assert!(shared.function_regions.lock().unwrap().is_empty());
        if preflight_first {
            validate_force_regions(&shared, &force).unwrap();
        }
        let paths = paths_with_state(program, &shared, 1, adaptive, crate::memory::Memory::new(), |frame| {
            frame.function_name = function;
        });
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].records.len(), 1);
        if preflight_last {
            validate_force_regions(&shared, &force).unwrap();
        }
        let mut cache = shared.function_regions.lock().unwrap();
        let analysis = cache.get_mut(&(function, force.region_loop_analysis)).unwrap();
        let constant_edges: Vec<_> = analysis.cfg().successors(CONSTANT_PC).collect();
        assert_eq!(constant_edges.len(), 1);
        assert_eq!(constant_edges[0].0, RegionPoint::Instruction(6));
        let region = analysis.region(BRANCH_PC).unwrap();
        assert_eq!(region.join, RegionPoint::Instruction(10));
        assert!(!region.nodes.contains(&9));
        let shape = (constant_edges, region.nodes.clone(), region.join);
        assert_eq!(expected.get_or_insert(shape.clone()), &shape);
    }

    let (shared, function, _) = fixture(true);
    let mut force = policy_limits(&shared, vec![(function, MergeMode::Force)]);
    force.region_loop_analysis = false;
    let error: serde_json::Value = serde_json::from_str(&validate_force_regions(&shared, &force).unwrap_err()).unwrap();
    assert_eq!(error["function"], "force_constant_region");
    assert_eq!(error["branch_pc"], BRANCH_PC);
    assert_eq!(error["reason"], "SpeculativeRejectReason::NoJoin");
}

#[test]
fn region_merge_recursive_effect_least_fixed_point() {
    use primop::Effect;
    let mut shared = empty_shared_state();
    let a = shared.symtab.intern("zrecursive_a");
    let b = shared.symtab.intern("zrecursive_b");
    let reg = shared.symtab.intern("zrecursive_register");
    shared.registers.insert(reg, Ty::Bool);
    for (body_a, body_b, expected) in [
        (vec![Instr::Call(Loc::Id(RETURN), false, a, Vec::new(), info()), Instr::End], vec![Instr::End], Effect::Pure),
        (
            vec![Instr::Call(Loc::Id(RETURN), false, b, Vec::new(), info()), Instr::End],
            vec![
                Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
                Instr::Call(Loc::Id(RETURN), false, a, Vec::new(), info()),
                Instr::End,
            ],
            Effect::WritesState,
        ),
        (
            vec![Instr::Call(Loc::Id(RETURN), false, b, Vec::new(), info()), Instr::End],
            vec![
                Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
                Instr::Call(Loc::Id(RETURN), false, a, Vec::new(), info()),
                Instr::End,
            ],
            Effect::ReadsState,
        ),
    ] {
        shared.functions.insert(a, (Vec::new(), &Ty::Bool, Box::leak(body_a.into_boxed_slice())));
        shared.functions.insert(b, (Vec::new(), &Ty::Bool, Box::leak(body_b.into_boxed_slice())));
        let summaries = region_summary::function_effect_summaries(&shared, false, true);
        assert_eq!(summaries[&a].effect, expected);
        if expected != Effect::Pure {
            assert_eq!(summaries[&b].effect, expected);
        }
    }
}

/// ISLA_REGIONS_IR=/绝对路径/rv64d.ir cargo test -p isla-lib region_merge_real_ir_effects --offline --features smt-thread-interrupt -- --ignored --nocapture
#[test]
#[ignore = "需要外部 rv64d.ir；用 ISLA_REGIONS_IR 指定路径"]
fn region_merge_real_ir_effects() {
    let text = Box::leak(std::fs::read_to_string(std::env::var("ISLA_REGIONS_IR").unwrap()).unwrap().into_boxed_str());
    for configured in [false, true] {
        let mut symtab = Symtab::new();
        let mut definitions =
            crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(text)).unwrap();
        let types = IRTypeInfo::new(&definitions);
        let config_text = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../agents/path_merge_call_support/",
            "baseline_config.toml"
        ))
        .unwrap();
        let constants = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../agents/path_merge_call_support/baseline_config_const.toml"
        ))
        .unwrap();
        let config =
            ISAConfig::<B64>::parse(if configured { &constants } else { &config_text }, None, &symtab, &types).unwrap();
        if configured {
            assert_eq!(config.const_primops.len(), 45);
            assert_eq!(config.const_primops.values().filter(|(_, effect)| *effect == primop::Effect::Pure).count(), 43);
            assert_eq!(config.const_primops["sys_enable_experimental_extensions"].1, primop::Effect::Pure);
            for name in ["plat_get_16_random_bits", "speculate_conditional"] {
                assert_eq!(config.const_primops[name].1, primop::Effect::WritesState);
            }
        }
        crate::ir::insert_primops(&mut definitions, &symtab, AssertionMode::Optimistic, &config);
        let definitions = Box::leak(definitions.into_boxed_slice());
        let shared = SharedState::new(
            symtab,
            definitions,
            types,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let summaries = region_summary::function_effect_summaries(&shared, false, true);
        for function in [
            "zinternal_errorzIozK",
            "zget_xLPE",
            "zhartSupports",
            "zcurrentlyEnabled",
            "zpte_is_invalid",
            "zpte_is_non_leaf",
            "zpt_walk",
            "zupdate_PTE_Bits",
            "zcheck_PTE_permission",
            "zmatching_pma_bits_range",
        ] {
            eprintln!("诊断 const_primops={configured} {function}: {:?}", summaries[&shared.symtab.lookup(function)]);
        }
        for name in ["zpt_walk", "zupdate_PTE_Bits", "zcheck_PTE_permission", "zmatching_pma_bits_range"] {
            let function = shared.symtab.lookup(name);
            let mut constructors = 0;
            for (pc, instr) in shared.functions[&function].2.iter().enumerate() {
                if let Instr::Call(_, _, callee, _, _) = instr {
                    if shared.type_info.union_ctors.contains(callee) {
                        constructors += 1;
                        let rejection =
                            region_summary::instruction_effect(function, pc, instr, &shared, &summaries, false, true);
                        eprintln!(
                            "构造子 const_primops={configured} {name} pc={pc} {}: {rejection:?}",
                            shared.symtab.to_str(*callee)
                        );
                        assert!(rejection.is_none(), "声明的联合构造子必须允许推演");
                    }
                }
            }
            assert!(constructors > 0, "真实 IR 必须覆盖构造子调用：{name}");
            if name != "zpt_walk" {
                assert!(summaries[&function].rejection.is_none(), "{name} 不应再有静态拒绝证据");
            } else {
                let rejection = summaries[&function].rejection.as_ref().expect("pt_walk 仍含不可推演的调用");
                eprintln!(
                    "pt_walk 剩余传递拒绝 const_primops={configured}: {} pc={} {:?}",
                    shared.symtab.to_str(rejection.function),
                    rejection.pc,
                    rejection.location
                );
            }
        }
        for (function, expected) in [
            ("zinternal_errorzIozK", primop::Effect::WritesState),
            ("zget_xLPE", primop::Effect::ReadsState),
            // hartSupports 还读取全局 let vector_support_level，因此不是 Pure。
            ("zhartSupports", primop::Effect::ReadsState),
            // 必然抛异常的调用不再污染其调用者，正常路径的读状态仍保留。
            ("zcurrentlyEnabled", primop::Effect::ReadsState),
            ("zpte_is_invalid", primop::Effect::ReadsState),
            ("zpte_is_non_leaf", primop::Effect::Pure),
            ("zpt_walk", primop::Effect::WritesState),
            ("zupdate_PTE_Bits", primop::Effect::Pure),
            // 断言的约束通过带条件协议重放：WritesState 等级不代表必须拒绝。
            ("zcheck_PTE_permission", primop::Effect::WritesState),
            ("zmatching_pma_bits_range", primop::Effect::Pure),
        ] {
            let summary = &summaries[&shared.symtab.lookup(function)];
            eprintln!("const_primops={configured} {function}: {:?}", summary.effect);
            assert_eq!(summary.effect, expected, "const_primops={configured} {function}");
            assert_eq!(summary.non_returning, function == "zinternal_errorzIozK");
        }
        for name in ["zinternal_errorzIozK", "zreserved_behaviorzIozK"] {
            assert!(summaries[&shared.symtab.lookup(name)].non_returning);
        }
    }
}

#[test]
fn region_merge_records_json_lines_and_parallel_writes() {
    const CHILD: &str = "ISLA_REGION_RECORDS_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let mut shared = empty_shared_state();
        let register = shared.symtab.intern("zrecord_register");
        shared.registers.insert(register, Ty::Bool);
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info()),
            Instr::End,
        ];
        std::thread::scope(|scope| {
            for _ in 0..8 {
                let shared = &shared;
                let program = program.clone();
                scope.spawn(move || {
                    for _ in 0..4 {
                        assert_eq!(paths(program.clone(), shared, 1, true).len(), 1);
                    }
                });
            }
        });
        let assume = primop::unary_primops()["assume"];
        assert!(paths(
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::PrimopUnary(Loc::Id(RETURN), assume, Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::PrimopUnary(Loc::Id(RETURN), assume, Exp::Bool(false), info()),
                Instr::End,
            ],
            &shared,
            1,
            true
        )
        .is_empty());
        assert_eq!(
            paths(
                vec![
                    Instr::Jump(input(0), 3, info()),
                    Instr::PrimopUnary(Loc::Id(RETURN), assume, Exp::Bool(false), info()),
                    Instr::Goto(4),
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(register), info()),
                    Instr::End,
                ],
                &shared,
                1,
                true
            )
            .len(),
            1
        );
        return;
    }
    let path = std::env::temp_dir().join(format!("isla-region-records-{}.jsonl", std::process::id()));
    let file = std::fs::File::create(&path).unwrap();
    drop(file);
    let result = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "executor::tests::region_merge_tests::region_merge_records_json_lines_and_parallel_writes",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .env("ISLA_MERGE_RECORDS", &path)
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(text.ends_with('\n'));
    let mut records: Vec<serde_json::Value> = text.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    assert_eq!(records.len(), 34, "每次成功提交只写一行，含死亡臂剪枝");
    let surviving = records.pop().unwrap();
    assert_eq!(surviving["single_arm_reads"].as_array().unwrap().len(), 1);
    assert_eq!(surviving["single_arm_reads"][0]["guard"]["expression"], "v0");
    let dead = records.pop().unwrap();
    assert_eq!(dead["outcome"], "dead");
    assert_eq!(dead["input_symbols"].as_array().unwrap().len(), 1);
    assert_eq!(dead["single_arm_reads"], serde_json::json!([]));
    let mut ids = HashSet::new();
    for record in records {
        assert!(ids.insert(record["record_id"].as_u64().unwrap()));
        assert_eq!(record["schema_version"], 2);
        assert!(record["function"].is_string());
        assert_eq!(record["branch_pc"], 0);
        assert_eq!(record["join"], serde_json::json!({"instruction":4}));
        assert!(record["source_loc"].is_object());
        assert_eq!(record["condition"]["name"], "v0");
        assert_eq!(record["condition"]["smt_id"], 0);
        assert_eq!(record["depth"], 1);
        let inputs = record["input_symbols"].as_array().unwrap();
        assert_eq!(inputs.len(), 2);
        for (index, input) in inputs.iter().enumerate() {
            assert_eq!(input["smt_id"], index);
            assert_eq!(input["type"], serde_json::json!({"kind":"bool"}));
        }
        let reads = record["single_arm_reads"].as_array().unwrap();
        assert_eq!(reads.len(), 1);
        assert_eq!(reads[0]["register"], "record_register");
        assert_eq!(reads[0]["guard"]["expression"], "v0");
        assert_eq!(reads[0]["guard"]["symbols"][0]["smt_id"], 0);
    }
}

#[test]
fn region_merge_force_toml_exits_with_rule_stats() {
    const CHILD: &str = "ISLA_REGION_FORCE_TOML";
    if let Some(path) = std::env::var_os(CHILD) {
        let mut shared = empty_shared_state();
        let root = shared.symtab.intern("zforce_rejected");
        let reg = shared.symtab.intern("zforce_register");
        shared.registers.insert(reg, Ty::Bool);
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(5),
            Instr::Copy(Loc::Id(reg), Exp::Bool(true), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), info()),
            Instr::End,
        ];
        shared.functions.insert(root, (Vec::new(), &Ty::Bool, Box::leak(program.clone().into_boxed_slice())));
        let config = crate::config::ExecutionLimitsConfig::from_file(path).unwrap();
        shared.validate_merge_policy(&config).unwrap();
        let state =
            TaskState::new().with_execution_limits(ExecutionLimits::default().with_config(&config, &shared.symtab));
        let mut frame = make_frame(program);
        frame.function_name = root;
        frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(false)));
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let symbol = solver.declare_const(smtlib::Ty::Bool, info());
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(symbol)));
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &(),
            &|_, _, _, _, _, _| panic!("Force 拒绝必须终止整个进程"),
        );
        panic!("Force 拒绝不能正常返回");
    }
    let path = std::env::temp_dir().join(format!("isla-region-force-{}.toml", std::process::id()));
    std::fs::write(
        &path,
        "[execution_limits.path_merge]\nordered_events = true\n[[execution_limits.path_merge.regions]]\nkind = \"merge_policy\"\nmode = \"force\"\nfunction = \"force_rejected\"\n",
    )
    .unwrap();
    let started = Instant::now();
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "executor::tests::region_merge_tests::region_merge_force_toml_exits_with_rule_stats",
            "--nocapture",
        ])
        .env(CHILD, &path)
        .env("ISLA_STATS", "1")
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(started.elapsed() < Duration::from_secs(10));
    assert_eq!(output.status.code(), Some(FORCE_MERGE_EXIT_CODE));
    let stderr = String::from_utf8(output.stderr).unwrap();
    let diagnostic: serde_json::Value = stderr.lines().find_map(|line| serde_json::from_str(line).ok()).unwrap();
    assert_eq!(diagnostic["rule"], 0);
    assert_eq!(diagnostic["reason"], "SpeculativeRejectReason::RegisterReadAfterWrite");
    let report: serde_json::Value = stderr
        .lines()
        .find_map(|line| line.strip_prefix("[MERGE_STATS] "))
        .map(|line| serde_json::from_str(line).unwrap())
        .expect("Force 强退前必须输出统计");
    assert_eq!(report["rules"]["0"]["attempts"], 1);
    assert_eq!(report["rules"]["0"]["successes"], 0);
    assert_eq!(report["rules"]["0"]["failure_reasons"]["SpeculativeRejectReason::RegisterReadAfterWrite"], 1);
}

#[test]
fn region_merge_effects_use_external_binding_and_reject_callee_vector_writes() {
    let mut shared = empty_shared_state();
    let caller = helper(&mut shared);
    // IR 名称碰巧叫 not，但外部绑定未知时不能借用同名原语的 Pure 分类。
    let alias = shared.symtab.intern("znot");
    shared.externs.insert(alias, (&[], &Ty::Bool, "unregistered_effect"));
    shared.functions.get_mut(&caller).unwrap().2 =
        Box::leak(vec![Instr::Call(Loc::Id(RETURN), false, alias, Vec::new(), info()), Instr::End].into_boxed_slice());
    assert_eq!(
        region_summary::function_effect_summaries(&shared, false, true)[&caller].effect,
        primop::Effect::Unknown
    );
    shared.functions.get_mut(&caller).unwrap().2 = Box::leak(
        vec![Instr::Call(Loc::Id(RETURN), false, WRITE_REGISTER_FROM_VECTOR, Vec::new(), info()), Instr::End]
            .into_boxed_slice(),
    );
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Call(Loc::Id(RETURN), false, caller, vec![Exp::Bool(true)], info()),
        Instr::End,
    ]);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let symbol = solver.declare_const(smtlib::Ty::Bool, info());
    assert!(merge_region_for_test(symbol, 3, &mut frame, &shared, &mut solver, info(), None, None).unwrap().is_none());
    assert_eq!(shared.execution_stats.merge_json()["candidate_attempts"], 0, "被调函数写状态应在推演前拒绝");
}

#[test]
fn region_merge_configured_const_primop_effects() {
    const IR: &str = r#"
register zPC : %bv64
val zconfigured = "configured" : (%unit) -> %bool
val zcaller : (%unit) -> %bool
fn zcaller(zunit) {
  return = zconfigured(());
  end;
}
"#;
    for (entry, expected) in [
        ("configured = false", primop::Effect::Pure),
        ("configured = true", primop::Effect::Pure),
        ("configured = \"undefined : %bool\"", primop::Effect::WritesState),
        ("", primop::Effect::Unknown),
    ] {
        let (symtab, mut definitions) = parse_ir_string(IR);
        let types = IRTypeInfo::new(&definitions);
        let baseline = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../agents/path_merge_call_support/baseline_config.toml"
        ))
        .unwrap();
        let baseline = baseline.replace("in_program_order = [\"sail_barrier\"]", "in_program_order = []");
        let config =
            ISAConfig::<B64>::parse(&format!("{baseline}\n[const_primops]\n{entry}\n"), None, &symtab, &types).unwrap();
        crate::ir::insert_primops(&mut definitions, &symtab, AssertionMode::Optimistic, &config);
        let definitions = Box::leak(definitions.into_boxed_slice());
        let shared = SharedState::new(
            symtab,
            definitions,
            types,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let summaries = region_summary::function_effect_summaries(&shared, false, true);
        assert_eq!(summaries[&shared.symtab.lookup("zcaller")].effect, expected, "配置条目：{entry}");
        if expected != primop::Effect::Unknown {
            let program = vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::Goto(4),
                Instr::Call(Loc::Id(RETURN), false, shared.symtab.lookup("zcaller"), vec![Exp::Unit], info()),
                Instr::End,
            ];
            if expected == primop::Effect::Pure {
                assert_eq!(differential(program, &shared, 1, true), (2, 1));
            } else {
                let merged = paths(program, &shared, 1, true);
                assert_eq!(merged.len(), 2, "每次生成新符号的配置闭包必须拒绝合并");
                assert!(merged.iter().all(|path| path.records.is_empty()));
            }
        }
    }
}

#[test]
fn region_merge_union_initial_value_constraints() {
    for nested in [false, true] {
        for composite in [false, true] {
            for binding in ["register", "variable", "let"] {
                for merge in [false, true] {
                    let mut shared = empty_shared_state();
                    let union = shared.symtab.intern("zf2union");
                    let a = shared.symtab.intern("zf2A");
                    let b = shared.symtab.intern("zf2B");
                    let name = shared.symtab.intern("zf2initial");
                    shared.type_info.unions.insert(union, vec![(a, Ty::Unit), (b, Ty::Unit)]);
                    let pair = shared.symtab.intern("zf2pair");
                    let field = shared.symtab.intern("zf2field");
                    shared
                        .type_info
                        .structs
                        .insert(pair, std::collections::BTreeMap::from([(field, Ty::Union(union))]));
                    let ty = Box::leak(Box::new(if composite { Ty::Struct(pair) } else { Ty::Union(union) }));
                    let read = if composite { Exp::Field(Box::new(Exp::Id(name)), field) } else { Exp::Id(name) };
                    let mut program = vec![
                        Instr::Jump(input(0), 3, info()),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                        Instr::Goto(4),
                        Instr::Copy(Loc::Id(RETURN), Exp::Kind(a, Box::new(read.clone())), info()),
                        Instr::Copy(
                            Loc::Id(RETURN),
                            Exp::Call(
                                Op::And,
                                vec![Exp::Kind(a, Box::new(read.clone())), Exp::Kind(b, Box::new(read.clone()))],
                            ),
                            info(),
                        ),
                        Instr::End,
                    ];
                    if nested {
                        // 在外层真臂内再次分支；仅内层真臂首次读取 union。
                        program = vec![
                            Instr::Jump(input(0), 3, info()),
                            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                            Instr::Goto(8),
                            Instr::Jump(input(1), 6, info()),
                            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                            Instr::Goto(7),
                            Instr::Copy(Loc::Id(RETURN), Exp::Kind(a, Box::new(read.clone())), info()),
                            Instr::Goto(8),
                            program[4].clone(),
                            Instr::End,
                        ];
                    }
                    let mut frame = make_frame(program);
                    match binding {
                        "register" => frame.regs_mut().insert(name, false, UVal::Uninit(ty)),
                        "variable" => {
                            frame.vars_mut().insert(name, UVal::Uninit(ty));
                        }
                        "let" => {
                            frame.lets_mut().insert(name, UVal::Uninit(ty));
                        }
                        _ => unreachable!(),
                    }
                    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
                    let context = Context::new(Config::new());
                    let mut solver = Solver::new(&context);
                    let g = solver.declare_const(smtlib::Ty::Bool, info());
                    let h = solver.declare_const(smtlib::Ty::Bool, info());
                    frame.vars_mut().insert(test_name(901), UVal::Init(Val::Symbolic(h)));
                    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(g)));
                    let state =
                        TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(merge));
                    let count = Mutex::new(0);
                    start_single(
                        frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
                        &shared,
                        &count,
                        &|_, _, result, _, mut solver, count| {
                            let Ok((Run::Finished(value), frame)) = result else {
                                panic!("union 用例必须完成");
                            };
                            assert!(
                                solver.check_sat_with(&smt_value(&value, info()).unwrap(), info()).is_unsat().unwrap(),
                                "{binding}, merge={merge}: union 初值不得既非 A 又非 B"
                            );
                            if merge {
                                assert!(!frame.region_merge_records().is_empty());
                            }
                            *count.lock().unwrap() += 1;
                        },
                    );
                    assert_eq!(
                        *count.lock().unwrap(),
                        if merge {
                            1
                        } else if nested {
                            3
                        } else {
                            2
                        }
                    );
                }
            }
        }
    }
}

#[test]
fn region_merge_nested_pessimistic_assert_success_domain() {
    let mut shared = empty_shared_state();
    let function = helper(&mut shared);
    let arg = test_name(980);
    shared.functions.insert(
        function,
        (
            vec![(arg, &Ty::Bool)],
            &Ty::Bool,
            Box::leak(
                vec![
                    Instr::Jump(Exp::Id(arg), 3, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                    Instr::Goto(4),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                    Instr::End,
                ]
                .into_boxed_slice(),
            ),
        ),
    );
    let x = test_name(981);
    let unit = test_name(982);
    let program = vec![
        Instr::Decl(x, Ty::Bool, info()),
        Instr::Decl(unit, Ty::Unit, info()),
        Instr::Jump(input(0), 5, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(8),
        Instr::Call(Loc::Id(x), false, function, vec![input(1)], info()),
        Instr::PrimopBinary(
            Loc::Id(unit),
            primop::binary_primops()["pessimistic_assert"],
            Exp::Id(x),
            Exp::String("f2".into()),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    assert_eq!(differential(program.clone(), &shared, 2, false), (2, 2));
    shared.function_regions.lock().unwrap().clear();
    let wrapper = shared.symtab.intern("zf2wrapper");
    shared.functions.insert(
        wrapper,
        (
            vec![(test_name(900), &Ty::Bool), (test_name(901), &Ty::Bool)],
            &Ty::Bool,
            Box::leak(program.into_boxed_slice()),
        ),
    );
    let resumed = vec![
        Instr::Call(Loc::Id(RETURN), false, wrapper, vec![input(0), input(1)], info()),
        Instr::Jump(input(2), 4, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    assert_eq!(differential(resumed, &shared, 3, false), (4, 2), "回放离开函数出口区域后恢复合并");
}

#[test]
fn region_merge_concrete_pessimistic_assert() {
    for value in [false, true] {
        let shared = empty_shared_state();
        let unit = test_name(982);
        let program = vec![
            Instr::Decl(unit, Ty::Unit, info()),
            Instr::Jump(input(0), 4, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::Goto(6),
            Instr::PrimopBinary(
                Loc::Id(unit),
                primop::binary_primops()["pessimistic_assert"],
                Exp::Bool(value),
                Exp::String("f2".into()),
                info(),
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ];
        let result = differential(program, &shared, 1, value);
        assert_eq!(result, (if value { 2 } else { 1 }, 1));
    }
}

#[test]
fn region_merge_pow_before_region_inputs() {
    if std::env::var_os("ISLA_REGION_INPUT_CHILD").is_none() {
        let path = std::env::temp_dir().join(format!("isla-region-inputs-{}.jsonl", std::process::id()));
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "executor::tests::region_merge_tests::region_merge_pow_before_region_inputs",
                "--nocapture",
            ])
            .env("ISLA_REGION_INPUT_CHILD", "1")
            .env("ISLA_MERGE_RECORDS", &path)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        std::fs::remove_file(path).unwrap();
        return;
    }
    let shared = empty_shared_state();
    let n = test_name(990);
    let x = test_name(991);
    let program = vec![
        Instr::Decl(n, Ty::I128, info()),
        Instr::Decl(x, Ty::I128, info()),
        Instr::PrimopUnary(Loc::Id(n), primop::unary_primops()["isla_bool_to_bit"], input(1), info()),
        Instr::PrimopBinary(Loc::Id(n), primop::binary_primops()["zero_extend"], Exp::Id(n), Exp::I128(128), info()),
        Instr::PrimopBinary(Loc::Id(x), primop::binary_primops()["pow_int"], Exp::Id(n), Exp::I128(2), info()),
        Instr::Jump(input(0), 8, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(x), Exp::I128(0)]), info()),
        Instr::Goto(9),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(x), Exp::I128(1)]), info()),
        Instr::End,
    ];
    let merged = paths(program.clone(), &shared, 2, true);
    assert_eq!(merged.len(), 1);
    assert_eq!(
        merged[0].records[0].input_symbols,
        HashSet::from([Sym { id: 0 }, Sym { id: 1 }]).into(),
        "区域前纯计算也必须展开到原始输入"
    );
    assert_eq!(differential(program, &shared, 2, true), (2, 1));
    let shared = empty_shared_state();
    let program = vec![
        Instr::Decl(n, Ty::I128, info()),
        Instr::Decl(x, Ty::I128, info()),
        Instr::PrimopBinary(Loc::Id(x), primop::binary_primops()["pow_int"], Exp::Id(n), Exp::I128(2), info()),
        Instr::Jump(input(0), 6, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(x), Exp::I128(0)]), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(x), Exp::I128(1)]), info()),
        Instr::End,
    ];
    let merged = paths(program, &shared, 1, true);
    assert_eq!(merged.len(), 1);
    assert_eq!(merged[0].records[0].input_symbols, HashSet::from([Sym { id: 0 }, Sym { id: 1 }]).into());
}

fn region_error_for_case(case: &str) -> ExecError {
    if case == "timeout" {
        return ExecError::Timeout;
    }
    if case == "assertion" {
        return ExecError::AssertionFailure(None, info());
    }
    ExecError::Smt(crate::error::SmtError::NoSmt { reason: "test", source_loc: info() })
}

#[test]
fn region_merge_force_and_adaptive_errors() {
    if let Ok(case) = std::env::var("ISLA_REGION_ERROR_CASE") {
        crate::config::RegionOptions { arm_error_leaf: false, ..Default::default() }.configure();
        let mut shared = empty_shared_state();
        let root = shared.symtab.intern("zf2errors");
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let error_case = case.clone();
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::PrimopReset(
                Loc::Id(RETURN),
                Arc::new(move |_, _, solver| {
                    if solver.transaction_depth() != 0 {
                        Err(region_error_for_case(&error_case))
                    } else {
                        Ok(Val::Bool(true))
                    }
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            Instr::End,
        ];
        let force = std::env::var_os("ISLA_REGION_FORCE_ERROR_CASE").is_some();
        let mut state = TaskState::new().with_execution_limits(policy_limits(
            &shared,
            vec![(root, if force { crate::config::MergeMode::Force } else { crate::config::MergeMode::Adaptive })],
        ));
        if case == "budget" {
            state = state.with_region_step_budget(0);
        }
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let mut frame = make_frame(program);
        frame.function_name = root;
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
        let count = Mutex::new(0);
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            &shared,
            &count,
            &|_, _, result, _, solver, count| {
                assert!(!force, "Force 错误必须进程退出");
                let Ok((Run::Finished(_), frame)) = result else {
                    panic!("adaptive 错误必须普通分叉重跑");
                };
                assert_eq!(solver.transaction_depth(), 0);
                assert!(frame.region_merge_records().is_empty());
                *count.lock().unwrap() += 1;
            },
        );
        assert_eq!(*count.lock().unwrap(), 2);
        return;
    }
    for force in [true, false] {
        for case in ["timeout", "smt", "budget", "assertion"] {
            let mut command = std::process::Command::new(std::env::current_exe().unwrap());
            command
                .args([
                    "--exact",
                    "executor::tests::region_merge_tests::region_merge_force_and_adaptive_errors",
                    "--nocapture",
                ])
                .env("ISLA_REGION_ERROR_CASE", case)
                .env("ISLA_STATS", "1")
                .env_remove("ISLA_REGION_FORCE_ERROR_CASE");
            if force {
                command.env("ISLA_REGION_FORCE_ERROR_CASE", "1");
            }
            let started = Instant::now();
            let output = command.output().unwrap();
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert_eq!(output.status.code(), Some(if force { 86 } else { 0 }), "force={force}, case={case}: {stderr}");
            assert!(started.elapsed() < Duration::from_secs(10));
            if force {
                let diagnostic: serde_json::Value =
                    stderr.lines().find_map(|line| serde_json::from_str(line).ok()).unwrap();
                let reason = match case {
                    "timeout" => "SpeculativeRejectReason::PathTimeout",
                    "smt" => "SpeculativeRejectReason::UnknownDeferredMode",
                    "assertion" => "SpeculativeRejectReason::SymbolicAssertion",
                    _ => "SpeculativeRejectReason::StepBudget",
                };
                assert_eq!(diagnostic["reason"], reason);
                assert!(stderr.contains("[MERGE_STATS]"));
                assert!(stderr.contains("[FORK_STATS]"));
                assert!(stderr.contains("[SPECULATION_REJECT_STATS]"));
            }
        }
    }
}

#[test]
fn region_merge_records_disabled_skips_scan() {
    if std::env::var_os("ISLA_REGION_NO_RECORDS_CHILD").is_some() {
        assert!(std::env::var_os("ISLA_MERGE_RECORDS").is_none());
        let shared = empty_shared_state();
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ];
        let state = TaskState::<B64>::new();
        assert!(state.execution_limits.is_none());
        let ignored = std::env::temp_dir().join(format!("isla-region-ignored-{}.jsonl", std::process::id()));
        std::env::set_var("ISLA_MERGE_RECORDS", &ignored);
        let before = merge_record::DEPENDENCY_SCANS.load(Ordering::Relaxed);
        assert_eq!(paths(program, &shared, 1, true).len(), 1);
        assert_eq!(merge_record::DEPENDENCY_SCANS.load(Ordering::Relaxed), before, "关闭记录不得扫描迹");
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "executor::tests::region_merge_tests::region_merge_records_disabled_skips_scan",
            "--nocapture",
        ])
        .env("ISLA_REGION_NO_RECORDS_CHILD", "1")
        .env_remove("ISLA_MERGE_RECORDS")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

/// 人工注入内部不变量违反：不是某个现有原语的可达反例。
#[test]
#[should_panic(expected = "臂提交前保存点必须有效")]
fn region_merge_invalid_savepoint_panics_before_arm_commit() {
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let g = solver.declare_const(smtlib::Ty::Bool, info());
    let old = solver.declare_const(smtlib::Ty::BitVec(64), info());
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::PrimopReset(
            Loc::Id(RETURN),
            Arc::new(move |_, _, solver| {
                solver.mark_bitvector(old);
                Ok(Val::Bool(true))
            }),
            primop::Effect::Pure,
            None,
            info(),
        ),
        Instr::End,
    ]);
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(g)));
    let result = merge_region_for_test(g, 3, &mut frame, &shared, &mut solver, info(), None, None);
    assert!(result.is_ok(), "不变量违反必须直接 panic");
}

// 完整旧集合为上限语义的独立参照；有上限时允许 DFS 改变发现顺序与代表值。
fn assert_merge_enumeration_reference(
    frame: &LocalFrame<B64>,
    solver: &mut Solver<B64>,
    state: &TaskState<B64>,
    shared: &SharedState<B64>,
    result: &Val<B64>,
    output: &serde_json::Value,
) {
    assert_eq!(output["schema_version"], 2);
    assert!(output["tested_slices"].is_array(), "片段全表只保存在路径级");
    for class in output["guard_classes"].as_array().unwrap() {
        assert!(class.get("tested_slices").is_none(), "类不得重复保存路径片段表");
        for solution in class["solutions"].as_array().unwrap() {
            assert!(solution["representative"].get("inputs").is_none(), "完整输入由样本协议承载");
            assert_eq!(
                solution["slice_values"].as_array().unwrap().len(),
                output["tested_slices"].as_array().unwrap().len()
            );
        }
    }
    let mut limits = state.execution_limits.as_ref().unwrap().clone();
    limits.merge_enumeration.class_cap = None;
    limits.merge_enumeration.path_cap = None;
    let reference_state = TaskState::new().with_execution_limits(limits);
    let reference = frame.enumerate_merges_blocking(solver, &reference_state, shared, result).unwrap().unwrap();
    let mut count_limits = reference_state.execution_limits.as_ref().unwrap().clone();
    count_limits.merge_enumeration.mode = crate::config::MergeEnumerationMode::Count;
    let count_state = TaskState::new().with_execution_limits(count_limits);
    let before = solver.trace().to_vec().len();
    let counted = frame
        .enumerate_merges_with(solver, &count_state, shared, &Val::Symbolic(Sym { id: u32::MAX }), &mut |_, _, _| {
            panic!("计数不得消费模型")
        })
        .unwrap()
        .unwrap();
    assert_eq!(counted["counted_classes"], reference["guard_classes"].as_array().unwrap().len());
    assert_eq!(counted["counted_paths"], reference["enumerated_total"]);
    assert_eq!(counted["truncated_classes"], 0);
    assert_eq!(counted["path_truncated"], false);
    assert!(counted.get("guard_classes").is_none());
    assert!(counted.get("enumerated_total").is_none());
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(solver.trace().to_vec().len(), before);
    let classes = |value: &serde_json::Value| -> BTreeMap<String, HashSet<String>> {
        value["guard_classes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|class| {
                (
                    class["guard_assignment"].to_string(),
                    class["solutions"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|solution| solution["slice_values"].to_string())
                        .collect(),
                )
            })
            .collect()
    };
    let expected = classes(&reference);
    let actual = classes(output);
    let mut total = 0;
    for class in output["guard_classes"].as_array().unwrap() {
        let key = class["guard_assignment"].to_string();
        let solutions = &actual[&key];
        assert_eq!(solutions.len(), class["solution_count"].as_u64().unwrap() as usize);
        assert!(solutions.is_subset(&expected[&key]));
        assert_eq!(class["truncated"], solutions.len() < expected[&key].len());
        total += solutions.len();
        // 每个叶子回投完整类条件及位片段，验证原路径而非只有计数。
        for solution in class["solutions"].as_array().unwrap() {
            use smtlib::Exp::*;
            let mut condition = Bool(true);
            let by_id: HashMap<_, _> = frame.region_merge_records.iter().map(|r| (r.record_id, r)).collect();
            for record in &frame.region_merge_records {
                let mut context = Bool(true);
                let mut current = record;
                while let Some(parent) = current.parent_record {
                    let parent = by_id[&parent];
                    let guard = Var(parent.condition);
                    context = And(
                        Box::new(context),
                        Box::new(if current.arm == "then" { guard } else { Not(Box::new(guard)) }),
                    );
                    current = parent;
                }
                let projection = And(Box::new(context), Box::new(Var(record.condition)));
                let value = class["guard_assignment"][record.record_id.to_string()].as_bool().unwrap();
                condition =
                    And(Box::new(condition), Box::new(if value { projection } else { Not(Box::new(projection)) }));
            }
            for (slice, value) in
                output["tested_slices"].as_array().unwrap().iter().zip(solution["slice_values"].as_array().unwrap())
            {
                let expression = Extract(
                    slice["hi"].as_u64().unwrap() as u32,
                    slice["lo"].as_u64().unwrap() as u32,
                    Box::new(Var(Sym::from_u32(slice["smt_id"].as_u64().unwrap() as u32))),
                );
                condition = And(
                    Box::new(condition),
                    Box::new(Eq(
                        Box::new(expression),
                        Box::new(smtlib::smt_bits_from_str(value.as_str().unwrap()).unwrap()),
                    )),
                );
            }
            assert!(solver.check_sat_with(&condition, info()).is_sat().unwrap());
        }
    }
    assert_eq!(output["enumerated_total"], total);
    let config = &state.execution_limits.as_ref().unwrap().merge_enumeration;
    let remaining = actual.len() < expected.len()
        || output["guard_classes"].as_array().unwrap().iter().any(|c| c["truncated"] == true);
    assert_eq!(output["path_truncated"], Some(total) == config.path_cap && remaining);
    if !remaining {
        assert_eq!(actual, expected);
    }
}

// 上下文投影必须折叠外层不成立时的无关内层条件。
#[test]
fn merge_enumeration_nested_context_and_fork_inheritance() {
    let shared = empty_shared_state();
    let body = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        Instr::Jump(input(1), 6, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let baseline = paths(body.clone(), &shared, 2, false);
    assert_eq!(baseline.len(), 3);
    let merged = paths(body, &shared, 2, true);
    assert_eq!(merged.len(), 1);
    let path = &merged[0];
    assert_eq!(path.records.len(), 2);
    let child = path.records.iter().find(|r| r.parent_record.is_some()).unwrap();
    let parent = path.records.iter().find(|r| r.parent_record.is_none()).unwrap();
    assert_eq!(child.parent_record, Some(parent.record_id));
    assert_eq!(child.arm, "then");
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    for event in &path.events {
        solver.add_event(event.clone());
    }
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_merge_records = path.records.clone();
    let mut restored = make_frame(vec![Instr::End]);
    restored.restore_merge_history(frame.merge_history());
    assert_eq!(restored.region_merge_records().len(), 2);
    let frozen = freeze_frame(&frame);
    let first = unfreeze_frame(&frozen);
    let mut second = unfreeze_frame(&frozen);
    second.region_merge_records.clear();
    assert_eq!(first.region_merge_records().len(), 2);
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration.enabled = true;
    let state = TaskState::new().with_execution_limits(limits);
    let before = solver.trace().to_vec().len();
    let output = first.enumerate_merges(&mut solver, &state, &shared, &path.value).unwrap().unwrap();
    assert_merge_enumeration_reference(&first, &mut solver, &state, &shared, &path.value, &output);
    assert_eq!(output["guard_classes"].as_array().unwrap().len(), baseline.len());
    assert_eq!(output["enumerated_total"], 3);
    assert_eq!(output["path_truncated"], false);
    assert_eq!(before, solver.trace().to_vec().len(), "枚举不得污染路径求解器");
    for path_cap in [None, Some(1), Some(2), Some(3), Some(4)] {
        let mut count_limits = state.execution_limits.as_ref().unwrap().clone();
        count_limits.merge_enumeration.mode = crate::config::MergeEnumerationMode::Count;
        count_limits.merge_enumeration.class_cap = Some(1);
        count_limits.merge_enumeration.path_cap = path_cap;
        let counted = first
            .enumerate_merges(&mut solver, &TaskState::new().with_execution_limits(count_limits), &shared, &path.value)
            .unwrap()
            .unwrap();
        assert_eq!(counted["counted_classes"], path_cap.map_or(3, |cap| cap.min(3)));
        assert_eq!(counted["counted_paths"], path_cap.map_or(3, |cap| cap.min(3)));
        assert_eq!(counted["truncated_classes"], 0);
        assert_eq!(counted["path_truncated"], path_cap.is_some_and(|cap| cap < 3));
    }
    // 在已完成的合并历史之后真正 fork：两条任务都继承历史，但各自使用自己的约束。
    let mut fork = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    fork.restore_merge_history(first.merge_history());
    fork.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(Sym { id: 0 })));
    let output = Mutex::new(Vec::new());
    start_single(
        fork.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
        &shared,
        &output,
        &|_, _, result, shared, mut solver, output| {
            let Ok((Run::Finished(value), frame)) = result else {
                panic!("普通分叉必须完成");
            };
            assert_eq!(frame.region_merge_records().len(), 2);
            let enumeration = frame.enumerate_merges(&mut solver, &state, shared, &value).unwrap().unwrap();
            output.lock().unwrap().push(enumeration["enumerated_total"].as_u64().unwrap());
        },
    );
    let mut counts = output.into_inner().unwrap();
    counts.sort();
    assert_eq!(counts, [1, 2]);
}

#[test]
fn merge_enumeration_coupled_slices_caps_and_failure_result() {
    use smtlib::Exp::*;
    let mut shared = empty_shared_state();
    let fault = shared.symtab.intern("zPageFault");
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let bits = solver.declare_bitvector(4, info());
    let r = solver.define_const(Extract(0, 0, Box::new(Var(bits))), info());
    let w = solver.define_const(Extract(1, 1, Box::new(Var(bits))), info());
    let condition = solver.define_const(
        And(
            Box::new(Eq(Box::new(Var(w)), Box::new(smtlib::bits64(1, 1)))),
            Box::new(Eq(Box::new(Var(r)), Box::new(smtlib::bits64(0, 1)))),
        ),
        info(),
    );
    // W && !R 不成立，字段独立乘积会错误包含 (R=0,W=1)。
    solver.add(Def::Assert(Not(Box::new(Var(condition)))));
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_merge_records.push(RegionMergeRecord {
        record_id: 0,
        parent_record: None,
        arm: "root",
        function: TOP_LEVEL_LET,
        branch_pc: 0,
        join: crate::ir::regions::RegionPoint::FunctionExit,
        condition,
        source_loc: info(),
        depth: 1,
        outcome: crate::executor::RegionRecordOutcome::Merged,
        value_symbols: HashSet::new().into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: vec![].into(),
        memory_reads: Vec::new().into(),
    });
    let mut rollback_limits = ExecutionLimits::default();
    rollback_limits.merge_enumeration.enabled = true;
    let rollback_state = TaskState::new().with_execution_limits(rollback_limits);
    let before = solver.trace().to_vec().len();
    let error = frame.enumerate_merges_with(&mut solver, &rollback_state, &shared, &Val::Unit, &mut |_, _, _| {
        Err(ExecError::Unproven(crate::error::SmtError::DeferredQuery { source_loc: info(), purpose: "enumeration" }))
    });
    assert!(matches!(error, Err(ExecError::Unproven(crate::error::SmtError::DeferredQuery { .. }))));
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(solver.trace().to_vec().len(), before);
    for (class_cap, path_cap, count, truncated) in
        [(None, None, 3, false), (Some(2), None, 2, true), (None, Some(1), 1, true), (Some(3), Some(3), 3, false)]
    {
        let mut limits = ExecutionLimits::default();
        limits.merge_enumeration =
            crate::config::MergeEnumerationConfig { enabled: true, class_cap, path_cap, ..Default::default() };
        let state = TaskState::new().with_execution_limits(limits);
        // 正常处理器失败结果仍必须枚举，不按返回构造子筛掉。
        let failure = Val::Ctor(fault, Box::new(Val::Symbolic(bits)));
        let output = frame.enumerate_merges(&mut solver, &state, &shared, &failure).unwrap().unwrap();
        assert_merge_enumeration_reference(&frame, &mut solver, &state, &shared, &failure, &output);
        assert_eq!(output["enumerated_total"], count);
        assert_eq!(output["guard_classes"][0]["truncated"], truncated);
        assert_eq!(output["path_truncated"], path_cap == Some(1));
        let mut count_limits = state.execution_limits.as_ref().unwrap().clone();
        count_limits.merge_enumeration.mode = crate::config::MergeEnumerationMode::Count;
        let counted = frame
            .enumerate_merges(&mut solver, &TaskState::new().with_execution_limits(count_limits), &shared, &failure)
            .unwrap()
            .unwrap();
        assert_eq!(counted["counted_classes"], 1);
        assert_eq!(counted["counted_paths"], count);
        assert_eq!(counted["truncated_classes"], usize::from(truncated));
        assert_eq!(counted["path_truncated"], path_cap == Some(1));
        let class = &output["guard_classes"][0];
        assert_eq!(output["tested_slices"].as_array().unwrap().len(), 2, "未被测试的高两位不参与展开");
        let mut found = HashSet::new();
        for solution in class["solutions"].as_array().unwrap() {
            let values = solution["slice_values"].as_array().unwrap();
            let mut conjunction = Bool(true);
            let mut pair = 0;
            for (slice, value) in output["tested_slices"].as_array().unwrap().iter().zip(values) {
                let lo = slice["lo"].as_u64().unwrap() as u32;
                let bit = match value.as_str().unwrap() {
                    "#b0" => 0,
                    "#b1" => 1,
                    value => panic!("非法位值 {value}"),
                };
                pair |= bit << lo;
                conjunction = And(
                    Box::new(conjunction),
                    Box::new(Eq(Box::new(Extract(lo, lo, Box::new(Var(bits)))), Box::new(smtlib::bits64(bit, 1)))),
                );
            }
            assert!(solver.check_sat_with(&conjunction, info()).is_sat().unwrap(), "每个解必须满足真实路径条件");
            assert!(found.insert(pair), "不得重复枚举同一组合");
        }
        if !truncated {
            let brute_force: HashSet<u64> = (0..4).filter(|value| !(value & 2 != 0 && value & 1 == 0)).collect();
            let r_values: HashSet<_> = brute_force.iter().map(|value| value & 1).collect();
            let w_values: HashSet<_> = brute_force.iter().map(|value| (value >> 1) & 1).collect();
            let independent: HashSet<_> =
                r_values.iter().flat_map(|r| w_values.iter().map(move |w| r | (w << 1))).collect();
            assert_eq!(independent.len(), 4);
            assert_ne!(brute_force, independent, "字段独立乘积会引入非法组合");
            assert_eq!(found, brute_force);
        }
    }
    let child =
        solver.define_const(Eq(Box::new(Extract(2, 2, Box::new(Var(bits)))), Box::new(smtlib::bits64(0, 1))), info());
    let mut record = frame.region_merge_records[0].clone();
    record.record_id = 1;
    record.parent_record = Some(0);
    record.arm = "then";
    record.condition = child;
    frame.region_merge_records.push(record);
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration.enabled = true;
    let state = TaskState::new().with_execution_limits(limits);
    let output = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Unit).unwrap().unwrap();
    assert_eq!(output["guard_classes"].as_array().unwrap().len(), 1, "内层上下文不成立不得多算叶子");
    assert_eq!(output["enumerated_total"], 6, "二级仍应展开所有守卫测试过的三位可行组合");
    assert!(frame.enumerate_merges(&mut solver, &TaskState::new(), &shared, &Val::Unit).unwrap().is_none());
}

#[test]
fn merge_enumeration_extract_of_derived_symbol() {
    use smtlib::Exp::*;
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let input = solver.declare_bitvector(8, info());
    let derived = solver.define_const(Bvxor(Box::new(Var(input)), Box::new(smtlib::bits64(64, 8))), info());
    let slice = solver.define_const(Extract(1, 0, Box::new(Var(derived))), info());
    let guard = solver.define_const(Eq(Box::new(Var(slice)), Box::new(smtlib::bits64(0, 2))), info());
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_merge_records.push(RegionMergeRecord {
        record_id: 0,
        parent_record: None,
        arm: "root",
        function: TOP_LEVEL_LET,
        branch_pc: 0,
        join: crate::ir::regions::RegionPoint::FunctionExit,
        condition: guard,
        source_loc: info(),
        depth: 1,
        outcome: crate::executor::RegionRecordOutcome::Merged,
        value_symbols: HashSet::new().into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: vec![].into(),
        memory_reads: Vec::new().into(),
    });
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration.enabled = true;
    let state = TaskState::new().with_execution_limits(limits);
    let output = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Symbolic(derived)).unwrap().unwrap();
    assert_merge_enumeration_reference(&frame, &mut solver, &state, &shared, &Val::Symbolic(derived), &output);
    assert_eq!(output["guard_classes"][0]["guard_assignment"]["0"], false, "DFS 固定先访问假分支");
    assert_eq!(output["enumerated_total"], 4, "必须阻断派生表达式的真实两位取值");
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration.enabled = true;
    limits.merge_enumeration.class_cap = Some(2);
    let limited = TaskState::new().with_execution_limits(limits);
    let output = frame.enumerate_merges(&mut solver, &limited, &shared, &Val::Unit).unwrap().unwrap();
    assert_eq!(output["enumerated_total"], 3);
    assert_eq!(output["guard_classes"].as_array().unwrap().len(), 2, "类上限不应阻止其他类枚举");
    assert!(output["guard_classes"].as_array().unwrap().iter().any(|class| class["truncated"] == true));
    assert_eq!(output["path_truncated"], false);
    let nested = solver.define_const(Extract(0, 0, Box::new(Extract(5, 2, Box::new(Var(input))))), info());
    let guard = solver.define_const(Eq(Box::new(Var(nested)), Box::new(smtlib::bits64(0, 1))), info());
    frame.region_merge_records[0].condition = guard;
    let output = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Unit).unwrap().unwrap();
    assert_eq!(output["enumerated_total"], 2, "连续 Extract 只能枚举真正被测试的一位");
}

#[test]
fn merge_enumeration_深守卫与记录倒序不依赖保存点栈深度() {
    use smtlib::Exp::*;
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let guard = solver.declare_const(smtlib::Ty::Bool, info());
    let mut frame = make_frame(vec![Instr::End]);
    for id in (0..70).rev() {
        frame.region_merge_records.push(RegionMergeRecord {
            record_id: id,
            parent_record: if id == 0 { None } else { Some(id - 1) },
            arm: if id == 0 { "root" } else { "then" },
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: crate::ir::regions::RegionPoint::FunctionExit,
            condition: guard,
            source_loc: info(),
            depth: id + 1,
            outcome: crate::executor::RegionRecordOutcome::Merged,
            value_symbols: HashSet::new().into(),
            input_symbols: HashSet::new().into(),
            single_arm_reads: vec![].into(),
            memory_reads: vec![].into(),
        });
    }
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration = crate::config::MergeEnumerationConfig {
        enabled: true,
        class_cap: Some(1),
        path_cap: Some(2),
        ..Default::default()
    };
    let state = TaskState::new().with_execution_limits(limits);
    let before = solver.trace().to_vec().len();
    let output = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Unit).unwrap().unwrap();
    assert_merge_enumeration_reference(&frame, &mut solver, &state, &shared, &Val::Unit, &output);
    assert_eq!(output["enumerated_total"], 2);
    assert_eq!(output["path_truncated"], false);
    assert_eq!(solver.trace().to_vec().len(), before);
    frame.region_merge_records.clear();
    let empty = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Unit).unwrap().unwrap();
    assert_eq!(empty["enumerated_total"], 1);
    assert_merge_enumeration_reference(&frame, &mut solver, &state, &shared, &Val::Unit, &empty);
    solver.assert(Bool(false));
    let unsat = frame.enumerate_merges(&mut solver, &state, &shared, &Val::Unit).unwrap().unwrap();
    assert_eq!(unsat["enumerated_total"], 0);
    assert_merge_enumeration_reference(&frame, &mut solver, &state, &shared, &Val::Unit, &unsat);
}

#[test]
#[ignore = "守卫类枚举压力验证，显式运行"]
fn merge_enumeration_单路径16384类且每类只消费一次模型() {
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut frame = make_frame(vec![Instr::End]);
    for id in 0..14 {
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        frame.region_merge_records.push(RegionMergeRecord {
            record_id: id,
            parent_record: None,
            arm: "root",
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: crate::ir::regions::RegionPoint::FunctionExit,
            condition,
            source_loc: info(),
            depth: 1,
            outcome: crate::executor::RegionRecordOutcome::Merged,
            value_symbols: HashSet::new().into(),
            input_symbols: HashSet::new().into(),
            single_arm_reads: vec![].into(),
            memory_reads: vec![].into(),
        });
    }
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration = crate::config::MergeEnumerationConfig {
        enabled: true,
        class_cap: Some(1),
        path_cap: Some(16384),
        ..Default::default()
    };
    let state = TaskState::new().with_execution_limits(limits);
    let before = solver.trace().to_vec().len();
    let mut calls = 0;
    let output = frame
        .enumerate_merges_with(&mut solver, &state, &shared, &Val::Unit, &mut |_, index, _| {
            assert_eq!(index, 0);
            calls += 1;
            Ok(())
        })
        .unwrap()
        .unwrap();
    assert_eq!(calls, 16384);
    assert_eq!(output["enumerated_total"], 16384);
    assert_eq!(output["path_truncated"], false);
    let classes = output["guard_classes"].as_array().unwrap();
    let assignments: HashSet<_> = classes.iter().map(|class| class["guard_assignment"].to_string()).collect();
    assert_eq!(assignments.len(), 16384);
    assert!(classes.iter().all(|class| class["truncated"] == false));
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(solver.trace().to_vec().len(), before);
}

#[test]
fn merge_enumeration_多分区耦合守卫规范编号与计数() {
    fn event_can_cross_threads<T: Send + Sync>() {}
    event_can_cross_threads::<Event<B64>>();
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut frame = make_frame(vec![Instr::End]);
    for id in 0..5 {
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        frame.region_merge_records.push(RegionMergeRecord {
            record_id: id,
            parent_record: None,
            arm: "root",
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: crate::ir::regions::RegionPoint::FunctionExit,
            condition,
            source_loc: info(),
            depth: 1,
            outcome: crate::executor::RegionRecordOutcome::Merged,
            value_symbols: HashSet::new().into(),
            input_symbols: HashSet::new().into(),
            single_arm_reads: vec![].into(),
            memory_reads: vec![].into(),
        });
    }
    use smtlib::Exp::*;
    solver.assert(Not(Box::new(And(
        Box::new(Var(frame.region_merge_records[0].condition)),
        Box::new(Var(frame.region_merge_records[1].condition)),
    ))));
    for cap in [5, 24, 30] {
        let mut reference = None;
        for threads in [1, 3, 4] {
            let mut limits = ExecutionLimits::default();
            limits.merge_enumeration = crate::config::MergeEnumerationConfig {
                enabled: true,
                class_cap: Some(1),
                path_cap: Some(cap),
                enumeration_threads: threads,
                ..Default::default()
            };
            let state = TaskState::new().with_execution_limits(limits.clone());
            let calls = Mutex::new(Vec::new());
            let output = frame
                .enumerate_merges_parallel_with(&mut solver, &state, &shared, &Val::Unit, &|class, solution, _| {
                    assert_eq!(solution, 0);
                    calls.lock().unwrap().push((class, std::thread::current().id()));
                    Ok(())
                })
                .unwrap()
                .unwrap();
            let classes = output["guard_classes"].as_array().unwrap();
            let assignments: Vec<_> = classes.iter().map(|class| class["guard_assignment"].to_string()).collect();
            assert_eq!(assignments.len(), cap.min(24));
            assert_eq!(assignments.iter().collect::<HashSet<_>>().len(), assignments.len());
            if let Some(reference) = &reference {
                assert_eq!(&assignments, reference);
            } else {
                reference = Some(assignments);
            }
            assert!(classes.iter().enumerate().all(|(index, class)| class["class_id"] == index));
            assert_eq!(output["path_truncated"], cap < 24);
            if cap == 30 && threads > 1 {
                let partitions = output["partitions"].as_array().unwrap();
                assert!(
                    partitions.iter().all(|part| part["counted_classes"].as_u64().unwrap() > 0),
                    "完整计数不得把不可满足前缀当成工作任务"
                );
                assert!(partitions.len() > threads, "应生成多于工作线程的可行任务以均衡后续类负载");
            }
            let calls = calls.into_inner().unwrap();
            assert_eq!(calls.len(), classes.len());
            assert_eq!(calls.iter().map(|(class, _)| *class).collect::<HashSet<_>>().len(), classes.len());
            if threads == 4 && cap == 30 {
                assert!(
                    calls.iter().map(|(_, thread)| thread).collect::<HashSet<_>>().len() > 1,
                    "必须在多个线程上物化"
                );
            }
            limits.merge_enumeration.mode = crate::config::MergeEnumerationMode::Count;
            let counted = frame
                .enumerate_merges(&mut solver, &TaskState::new().with_execution_limits(limits), &shared, &Val::Unit)
                .unwrap()
                .unwrap();
            assert_eq!(counted["counted_classes"], classes.len());
            for field in ["counted_classes", "counted_paths"] {
                let parts = output["partitions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|part| part[field].as_u64().unwrap())
                    .sum::<u64>();
                assert_eq!(parts, counted[field].as_u64().unwrap());
            }
            assert_eq!(solver.transaction_depth(), 0);
        }
    }
    // 约十亿个守卫组合只允许访问每分区预算内的规范前缀，不能为分配类号先遍历全集。
    for id in 5..30 {
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let mut record = frame.region_merge_records[0].clone();
        record.record_id = id;
        record.condition = condition;
        frame.region_merge_records.push(record);
    }
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration = crate::config::MergeEnumerationConfig {
        enabled: true,
        path_cap: Some(1),
        enumeration_threads: 4,
        ..Default::default()
    };
    let output = frame
        .enumerate_merges(&mut solver, &TaskState::new().with_execution_limits(limits.clone()), &shared, &Val::Unit)
        .unwrap()
        .unwrap();
    assert_eq!(output["counted_classes"], 1);
    assert_eq!(output["counted_paths"], 1);
    assert_eq!(output["path_truncated"], true);
    assert!(output["guard_classes"][0]["guard_assignment"].as_object().unwrap().values().all(|value| value == false));
    assert!(output["partitions"].as_array().unwrap().len() <= 4, "全路径预算不超过单类上限时，不应四倍放大预计数任务");
    // 原路径不可满足是合法的空域；不能误当成已证明前缀的内部错误。
    solver.assert(smtlib::Exp::Bool(false));
    let empty = frame
        .enumerate_merges(&mut solver, &TaskState::new().with_execution_limits(limits), &shared, &Val::Unit)
        .unwrap()
        .unwrap();
    assert_eq!(empty["counted_classes"], 0);
    assert_eq!(empty["counted_paths"], 0);
    assert_eq!(solver.transaction_depth(), 0);
}

/// 与其他真实指令回归共用 IR、架构初始化及固定原语配置；显式运行以避免依赖外部文件。
#[test]
#[ignore = "需要 ISLA_REGIONS_IR 指向真实 rv64d.ir"]
fn merge_enumeration_real_ir_pte_is_invalid() {
    let text = std::fs::read_to_string(std::env::var("ISLA_REGIONS_IR").unwrap()).unwrap();
    let mut symtab = Symtab::new();
    let mut definitions =
        crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(&text)).unwrap();
    let types = IRTypeInfo::new(&definitions);
    let config_text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../agents/path_merge_call_support/baseline_config_const.toml"
    ))
    .unwrap();
    let config = ISAConfig::<B64>::parse(&config_text, None, &symtab, &types).unwrap();
    let initialized = crate::init::initialize_architecture(
        &mut definitions,
        symtab,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &initialized.shared_state;
    let function = shared.symtab.lookup("zpte_is_invalid");
    let (args, ret_ty, body) = &shared.functions[&function];
    let mut counts = Vec::new();
    for (merge, class_cap, path_cap) in
        [(false, 1024, 65536), (true, 1024, 65536), (true, usize::MAX, usize::MAX), (true, 2, 5)]
    {
        let mut limits = ExecutionLimits::default().with_path_merging(merge);
        limits.merge_enumeration = crate::config::MergeEnumerationConfig {
            enabled: merge,
            class_cap: Some(class_cap),
            path_cap: Some(path_cap),
            ..Default::default()
        };
        let state = TaskState::new().with_execution_limits(limits);
        let mut frame = LocalFrame::new(function, args, ret_ty, None, body);
        frame.add_regs(&initialized.regs).add_lets(&initialized.lets);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        reset_registers(0, &mut frame, &state, shared, &mut solver, info()).unwrap();
        let collected = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            shared,
            &collected,
            &|_, _, result, shared, mut solver, collected| {
                let Ok((Run::Finished(value), frame)) = result else {
                    panic!("真实函数必须正常完成");
                };
                let enumeration = frame.enumerate_merges(&mut solver, &state, shared, &value).unwrap();
                if let Some(output) = &enumeration {
                    assert_merge_enumeration_reference(&frame, &mut solver, &state, shared, &value, output);
                    // 在原路径求解器上逐个回投该解的所有片段，不能只验证计数。
                    for class in output["guard_classes"].as_array().unwrap() {
                        for solution in class["solutions"].as_array().unwrap() {
                            use smtlib::Exp::*;
                            let mut condition = Bool(true);
                            for (slice, value) in output["tested_slices"]
                                .as_array()
                                .unwrap()
                                .iter()
                                .zip(solution["slice_values"].as_array().unwrap())
                            {
                                let exp = Extract(
                                    slice["hi"].as_u64().unwrap() as u32,
                                    slice["lo"].as_u64().unwrap() as u32,
                                    Box::new(Var(Sym { id: slice["smt_id"].as_u64().unwrap() as u32 })),
                                );
                                condition = And(
                                    Box::new(condition),
                                    Box::new(Eq(
                                        Box::new(exp),
                                        Box::new(smtlib::smt_bits_from_str(value.as_str().unwrap()).unwrap()),
                                    )),
                                );
                            }
                            assert!(solver.check_sat_with(&condition, info()).is_sat().unwrap());
                        }
                    }
                    eprintln!(
                        "pte_is_invalid class_cap={class_cap} path_cap={path_cap} 叶子={} 解={} 截断={}",
                        output["guard_classes"].as_array().unwrap().len(),
                        output["enumerated_total"],
                        output["path_truncated"]
                    );
                    if let Some(directory) = std::env::var_os("ISLA_ENUMERATION_TEST_OUTPUT") {
                        let directory = std::path::PathBuf::from(directory);
                        std::fs::create_dir_all(&directory).unwrap();
                        std::fs::write(
                            directory.join(format!("pte-{class_cap}-{path_cap}.json")),
                            serde_json::to_vec_pretty(output).unwrap(),
                        )
                        .unwrap();
                    }
                    if merge && class_cap == 1024 {
                        for domain_cap in [256, 1] {
                            let mut prediction_limits = ExecutionLimits::default();
                            prediction_limits.merge_enumeration = crate::config::MergeEnumerationConfig {
                                enabled: true,
                                mode: crate::config::MergeEnumerationMode::Predict,
                                predict_probes: Some(256),
                                predict_domain_cap: Some(domain_cap),
                                enumeration_threads: 4,
                                ..Default::default()
                            };
                            let prediction = frame
                                .enumerate_merges(
                                    &mut solver,
                                    &TaskState::new().with_execution_limits(prediction_limits),
                                    shared,
                                    &value,
                                )
                                .unwrap()
                                .unwrap();
                            if domain_cap == 256 {
                                assert_eq!(prediction["total"]["exact"], "256");
                            }
                            assert!(prediction["total"]["confidence_95"][0].as_f64().unwrap() <= 256.0);
                            assert!(prediction["total"]["confidence_95"][1].as_f64().unwrap() >= 256.0);
                            assert_eq!(prediction["guard_classes"].as_array().unwrap().len(), 10);
                            if let Some(directory) = std::env::var_os("ISLA_ENUMERATION_TEST_OUTPUT") {
                                std::fs::write(
                                    std::path::PathBuf::from(directory).join(format!("pte-predict-{domain_cap}.json")),
                                    serde_json::to_vec_pretty(&prediction).unwrap(),
                                )
                                .unwrap();
                            }
                        }
                    }
                    if class_cap > 2 {
                        assert_eq!(output["guard_classes"].as_array().unwrap().len(), 10);
                        assert_eq!(output["enumerated_total"], 256);
                        assert_eq!(output["path_truncated"], false);
                        assert!(output["guard_classes"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .all(|class| class["truncated"] == false));
                    } else {
                        assert_eq!(output["path_truncated"], true);
                        assert_eq!(output["enumerated_total"], 5);
                    }
                }
                collected.lock().unwrap().push(enumeration);
            },
        );
        counts.push(collected.into_inner().unwrap().len());
    }
    assert_eq!(counts, [10, 1, 1, 1]);
}

/// 直接在真实执行器的收尾求解器上导出与检查，合成 IR 和真实 PTE 共用。
fn sample_run<'ir>(
    frame: LocalFrame<'ir, B64>,
    shared: &SharedState<'ir, B64>,
    pre: BTreeMap<String, Val<B64>>,
    mut solver: Solver<B64>,
    merge: bool,
    samples: &[crate::executor::samples::Sample],
) -> (Vec<crate::executor::samples::Sample>, serde_json::Value) {
    use crate::executor::samples::{SampleChecker, SamplePath};
    let mut limits = ExecutionLimits::default().with_path_merging(merge);
    limits.merge_enumeration.enabled = merge;
    limits.merge_enumeration.path_cap = Some(10);
    let state = std::sync::Arc::new(TaskState::new().with_execution_limits(limits));
    let collector_state = state.clone();
    let checker = std::sync::Arc::new(SampleChecker::new(samples.to_vec()));
    let collector_checker = checker.clone();
    let output = Mutex::new(Vec::new());
    let cp = checkpoint(&mut solver);
    start_single(
        frame.task_with_checkpoint(TaskId::fresh(), &state, cp),
        shared,
        &output,
        &move |_, _, result, shared, mut solver, output| {
            let Ok((Run::Finished(value), frame)) = result else {
                panic!("样本测试必须完成");
            };
            let path = SamplePath {
                terminal: Default::default(),
                pre: pre.clone(),
                post: BTreeMap::new(),
                result: value.clone(),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
            };
            collector_checker.check_path(&path, &mut solver, shared, frame.path_signature()).unwrap();
            let mut generated = Vec::new();
            let enumeration = frame
                .enumerate_merges_with(&mut solver, &collector_state, shared, &value, &mut |class, _, model| {
                    generated.push(path.materialize(model, shared, "merge", frame.path_signature(), Some(class))?);
                    Ok(())
                })
                .unwrap();
            if enumeration.is_none() {
                assert_eq!(solver.check_sat(info()), SmtResult::Sat);
                generated.push(
                    path.materialize(&mut Model::new(&mut solver), shared, "fork", frame.path_signature(), None)
                        .unwrap(),
                );
            }
            let mut output = output.lock().unwrap();
            for mut sample in generated {
                sample.sample_id = output.len() as u64;
                output.push(sample);
            }
        },
    );
    (output.into_inner().unwrap(), checker.report())
}

#[test]
fn samples_two_arm_nested_cross_mode_and_roundtrip() {
    for nested in [false, true] {
        let shared = empty_shared_state();
        let program = if nested {
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(7),
                Instr::Jump(input(1), 6, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(7),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::End,
            ]
        } else {
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::End,
            ]
        };
        let run = |merge, samples: &[_]| {
            crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
            let context = Context::new(Config::new());
            let mut solver = Solver::new(&context);
            let mut frame = make_frame(program.clone());
            frame.function_name = TOP_LEVEL_LET;
            let mut pre = BTreeMap::new();
            for index in 0..3 {
                let value = Val::Symbolic(solver.declare_const(smtlib::Ty::Bool, info()));
                frame.vars_mut().insert(test_name(900 + index), UVal::Init(value.clone()));
                if index == 2 {
                    solver.assert(smt_value(&value, info()).unwrap());
                }
                pre.insert(format!("x{index}"), value);
            }
            sample_run(frame, &shared, pre, solver, merge, samples)
        };
        for source in [false, true] {
            let (samples, _) = run(source, &[]);
            assert_eq!(samples.len(), if nested { 3 } else { 2 });
            // 真实 JSON 往返也必须保留复合类型及样本身份。
            let samples = serde_json::from_str::<Vec<crate::executor::samples::Sample>>(
                &serde_json::to_string(&samples).unwrap(),
            )
            .unwrap();
            let mut outside = samples[0].clone();
            outside.sample_id = 100;
            outside.pre_registers.insert("x2".into(), serde_json::json!({"bool":false}));
            let mut wrong = samples[0].clone();
            wrong.sample_id = 101;
            wrong.result = serde_json::json!({"bool":!wrong.result["bool"].as_bool().unwrap()});
            for target in [false, true] {
                let (_, negative) = run(target, &[outside.clone(), wrong.clone()]);
                assert_eq!(negative["unaccepted_sample_ids"], serde_json::json!([100]));
                assert_eq!(negative["samples"][1]["consistent_paths"], 0);
                assert!(negative["samples"][1]["inconsistent_paths"].as_u64().unwrap() > 0);
                let (_, report) = run(target, &samples);
                assert!(report["unaccepted_sample_ids"].as_array().unwrap().is_empty());
                assert!(report["inconsistent"].as_array().unwrap().is_empty());
                assert!(report["samples"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|s| s["consistent_paths"].as_u64().unwrap() > 0));
            }
        }
    }
}

#[test]
#[ignore = "需要 ISLA_REGIONS_IR 指向真实 Sail IR"]
fn samples_real_ir_pte_cross_mode() {
    let text = std::fs::read_to_string(std::env::var("ISLA_REGIONS_IR").unwrap()).unwrap();
    let mut symtab = Symtab::new();
    let mut definitions =
        crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(&text)).unwrap();
    let types = IRTypeInfo::new(&definitions);
    let config = ISAConfig::<B64>::parse(
        &std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../agents/path_merge_call_support/baseline_config_const.toml"
        ))
        .unwrap(),
        None,
        &symtab,
        &types,
    )
    .unwrap();
    let initialized = crate::init::initialize_architecture(
        &mut definitions,
        symtab,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    let shared = &initialized.shared_state;
    let function = shared.symtab.lookup("zpte_is_invalid");
    let (args, ret_ty, body) = &shared.functions[&function];
    let run = |merge, samples: &[_]| {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let mut frame = LocalFrame::new(function, args, ret_ty, None, body);
        frame.add_regs(&initialized.regs).add_lets(&initialized.lets);
        reset_registers(0, &mut frame, &TaskState::new(), shared, &mut solver, info()).unwrap();
        let mut pre = BTreeMap::new();
        for (name, ty) in args {
            let value = symbolic(ty, shared, &mut solver, info()).unwrap();
            frame.vars_mut().insert(*name, UVal::Init(value.clone()));
            pre.insert(zencode::decode(shared.symtab.to_str(*name)), value);
        }
        sample_run(frame, shared, pre, solver, merge, samples)
    };
    for source in [false, true] {
        let (samples, _) = run(source, &[]);
        assert_eq!(samples.len(), 10);
        let (_, report) = run(!source, &samples);
        assert!(report["unaccepted_sample_ids"].as_array().unwrap().is_empty(), "{report}");
        assert!(report["inconsistent"].as_array().unwrap().is_empty(), "{report}");
        eprintln!("pte 样本方向 merge={source} → merge={}：{report}", !source);
        if let Ok(directory) = std::env::var("ISLA_SAMPLES_TEST_OUTPUT") {
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(
                format!("{directory}/pte-source-{source}.json"),
                serde_json::to_string_pretty(&samples).unwrap(),
            )
            .unwrap();
            std::fs::write(
                format!("{directory}/pte-report-{source}.json"),
                serde_json::to_string_pretty(&report).unwrap(),
            )
            .unwrap();
        }
    }
}

#[test]
fn region_merge_union_match_and_nested_tags() {
    let mut shared = empty_shared_state();
    let definitions = crate::ir_parser::IrParser::new()
        .parse(
            &mut shared.symtab,
            crate::ir_lexer::new_ir_lexer("union zF4Result { zNone: %unit, zSome: %bool, zFailure: %bv8 }"),
        )
        .unwrap();
    shared.type_info = IRTypeInfo::new::<B64>(&definitions);
    let union = shared.symtab.lookup("zF4Result");
    let none = shared.symtab.lookup("zNone");
    let some = shared.symtab.lookup("zSome");
    let failure = shared.symtab.lookup("zFailure");
    let value = shared.symtab.intern("zf4value");
    // 内层 None/Some 先合并，外层再与不同载荷类型的 Failure 合并。
    let program = vec![
        Instr::Decl(value, Ty::Union(union), info()),
        Instr::Jump(input(0), 8, info()),
        Instr::Jump(input(1), 5, info()),
        Instr::Call(Loc::Id(value), false, none, vec![Exp::Unit], info()),
        Instr::Goto(6),
        Instr::Call(Loc::Id(value), false, some, vec![input(2)], info()),
        Instr::Goto(9),
        Instr::Goto(9),
        Instr::Call(Loc::Id(value), false, failure, vec![Exp::Bits(B64::new(7, 8))], info()),
        Instr::Jump(Exp::Kind(some, Box::new(Exp::Id(value))), 12, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(some, Box::new(Exp::Id(value))), info()),
        Instr::Goto(16),
        Instr::Jump(Exp::Kind(failure, Box::new(Exp::Id(value))), 15, info()),
        Instr::Copy(
            Loc::Id(RETURN),
            Exp::Call(Op::Eq, vec![Exp::Unwrap(failure, Box::new(Exp::Id(value))), Exp::Bits(B64::new(7, 8))]),
            info(),
        ),
        Instr::Goto(16),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 3, true), (3, 1));
}

#[test]
fn region_merge_union_success_domain_unwrap() {
    let mut shared = empty_shared_state();
    let definitions = crate::ir_parser::IrParser::new()
        .parse(&mut shared.symtab, crate::ir_lexer::new_ir_lexer("union zF4Check { zSuccess: %bool, zFailure: %unit }"))
        .unwrap();
    shared.type_info = IRTypeInfo::new::<B64>(&definitions);
    let value = shared.symtab.intern("zf4check");
    let success = shared.symtab.lookup("zSuccess");
    let failure = shared.symtab.lookup("zFailure");
    // assume 将失败域剪去，再直接解包；差分判据检查成功域以及返回关系。
    let program = vec![
        Instr::Decl(value, Ty::Union(shared.symtab.lookup("zF4Check")), info()),
        Instr::Jump(input(0), 4, info()),
        Instr::Call(Loc::Id(value), false, failure, vec![Exp::Unit], info()),
        Instr::Goto(5),
        Instr::Call(Loc::Id(value), false, success, vec![input(1)], info()),
        Instr::PrimopUnary(
            Loc::Id(RETURN),
            primop::unary_primops()["assume"],
            Exp::Call(Op::Not, vec![Exp::Kind(success, Box::new(Exp::Id(value)))]),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(success, Box::new(Exp::Id(value))), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, false), (1, 1));
}

#[test]
fn matched_constructor_reuses_guard_and_preserves_path_validation() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = empty_shared_state();
    let some = shared.symtab.intern("zSome");
    let none = shared.symtab.intern("zNone");
    let value = shared.symtab.intern("zresult");
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let tag = solver.declare_const(Name::smt_ty(), info());
    let mut frame = make_frame(vec![Instr::End]);
    frame.vars_mut().insert(
        value,
        UVal::Init(Val::SymbolicCtor(tag, [(some, Val::Bool(true)), (none, Val::Unit)].into_iter().collect())),
    );
    let mismatch = Exp::Kind(some, Box::new(Exp::Id(value)));
    let Val::Symbolic(mismatch) =
        eval_exp(&mismatch, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info()).unwrap().into_owned()
    else {
        panic!("标签测试必须为符号值");
    };
    let point = crate::smt::checkpoint(&mut solver);
    let unwrap = Exp::Unwrap(some, Box::new(Exp::Id(value)));
    let guard = Formula::Not(Box::new(Formula::Var(mismatch)));
    let tx = solver.start_transaction_with_guard(Some(guard.clone()));
    assert_eq!(solver.check_sat(info()), SmtResult::Sat);
    let checks = crate::smt::thread_smt_check_count();
    let result = eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info()).unwrap();
    assert_eq!(result.into_owned(), Val::Bool(true));
    assert_eq!(crate::smt::thread_smt_check_count() - checks, 0, "活动臂标签已知，解包无需查询");
    solver.rollback_transaction(tx);
    assert!(!solver.path_implies_tag(tag, some), "回滚后不能继续复用标签");
    // 模拟下一条 IR 指令，清掉前一条指令的操作数缓存。
    Arc::make_mut(&mut frame.local_state).expression_values.clear();
    assert!(matches!(
        eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info()),
        Err(ExecError::RetryCondition(..))
    ));
    let mut resumed = Solver::from_checkpoint(&context, point.clone());
    let other = resumed.declare_const(smtlib::Ty::Bool, info());
    let joined =
        resumed.start_transaction_with_guard(Some(Formula::Or(Box::new(guard.clone()), Box::new(Formula::Var(other)))));
    assert!(!resumed.path_implies_tag(tag, some), "汇合守卫只在一个来路成立时不能用于解包");
    resumed.rollback_transaction(joined);
    resumed.assert(guard.clone());
    assert_eq!(resumed.check_sat(info()), SmtResult::Sat);
    let checks = crate::smt::thread_smt_check_count();
    let result = eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut resumed, info()).unwrap();
    assert_eq!(result.into_owned(), Val::Bool(true));
    assert_eq!(crate::smt::thread_smt_check_count() - checks, 0, "任务恢复后应从断言复用标签");
    resumed.assert(Formula::Bool(false));
    Arc::make_mut(&mut frame.local_state).expression_values.clear();
    assert!(matches!(
        eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut resumed, info()),
        Err(ExecError::Type(..))
    ));

    let mut config = Config::new();
    config.solver_options.no_smt = true;
    let context = Context::new(config);
    let mut deferred = Solver::from_checkpoint(&context, point);
    deferred.with_deferred_region_queries(|deferred| {
        let tx = deferred.start_transaction_with_guard(Some(guard));
        let checks = crate::smt::thread_smt_check_count();
        let result = eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, deferred, info()).unwrap();
        assert_eq!(result.into_owned(), Val::Bool(true));
        assert_eq!(crate::smt::thread_smt_check_count() - checks, 0);
        assert_eq!(deferred.region_definition_footprint()["assertion_expression_nodes"], 0);
        assert!(deferred.check_sat_for_arm(info()).is_none(), "无 SMT 的守卫蕴含不认证路径");
        deferred.rollback_transaction(tx);
    });
}

#[test]
fn unwrap_reuses_simplified_tag_only_when_guard_selects_one_payload() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = empty_shared_state();
    let left = shared.symtab.intern("zLeft");
    let right = shared.symtab.intern("zRight");
    let third = shared.symtab.intern("zThird");
    let value = shared.symtab.intern("zvalue");
    let context = Context::new(Config::new());
    for three_tags in [true, false] {
        let mut solver = Solver::<B64>::new(&context);
        let other = if three_tags {
            Formula::Var(solver.choice(right.to_smt(), third.to_smt(), info()))
        } else {
            right.to_smt()
        };
        let tag = solver.choice(left.to_smt(), other, info());
        let mut payloads: HashMap<_, _, ahash::RandomState> =
            [(left, Val::Bool(true)), (right, Val::Unit)].into_iter().collect();
        if three_tags {
            payloads.insert(third, Val::Unit);
        }
        let mut frame = make_frame(vec![Instr::End]);
        frame.vars_mut().insert(value, UVal::Init(Val::SymbolicCtor(tag, payloads)));
        solver.assert(Formula::Neq(Box::new(Formula::Var(tag)), Box::new(right.to_smt())));
        assert_eq!(solver.check_sat(info()), SmtResult::Sat);
        let checks = crate::smt::thread_smt_check_count();
        let unwrap = Exp::Unwrap(left, Box::new(Exp::Id(value)));
        let result = eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info());
        if three_tags {
            assert!(matches!(result, Err(ExecError::RetryCondition(..))), "排除 Right 后仍可能为 Third");
            assert!(crate::smt::thread_smt_check_count() > checks, "未命中时仍需原生求解并分叉");
        } else {
            assert_eq!(result.unwrap().into_owned(), Val::Bool(true));
            assert_eq!(crate::smt::thread_smt_check_count() - checks, 0, "复用化简后的守卫和已有可满足性证明");
            Arc::make_mut(&mut frame.local_state).expression_values.clear();
            solver.assert(Formula::Bool(false));
            solver.assert(Formula::Neq(Box::new(Formula::Var(tag)), Box::new(right.to_smt())));
            assert!(
                matches!(
                    eval_exp(&unwrap, Arc::make_mut(&mut frame.local_state), &shared, &mut solver, info()),
                    Err(ExecError::Type(..))
                ),
                "标签相同也必须排除不可满足的前缀"
            );
        }
    }
}

#[test]
fn region_merge_unreachable_unknown_extern() {
    let mut shared = empty_shared_state();
    let unknown = shared.symtab.intern("zf4unknown");
    let helper = helper(&mut shared);
    let argument = shared.functions[&helper].0[0].0;
    shared.functions.get_mut(&helper).unwrap().2 = Box::leak(
        vec![
            Instr::Jump(Exp::Id(argument), 3, info()),
            Instr::Call(Loc::Id(RETURN), false, unknown, vec![], info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    assert_eq!(
        differential(
            vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::Call(Loc::Id(RETURN), false, helper, vec![input(0)], info()),
                Instr::End,
            ],
            &shared,
            1,
            true
        ),
        (2, 1)
    );
    // 普通执行的未知入口确实报 NoFunction；推演执行改为可回滚拒绝。
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut frame = make_frame(vec![Instr::End]);
    let state = TaskState::new();
    assert!(matches!(
        run_special_primop(
            &Loc::Id(RETURN),
            unknown,
            &[],
            info(),
            0,
            TaskId::fresh(),
            &mut frame,
            &state,
            &shared,
            &mut solver
        ),
        Err(ExecError::NoFunction(..))
    ));
    frame.speculation_mode = SpeculationMode::On;
    assert!(matches!(
        run_special_primop(
            &Loc::Id(RETURN),
            unknown,
            &[],
            info(),
            0,
            TaskId::fresh(),
            &mut frame,
            &state,
            &shared,
            &mut solver
        ),
        Err(ExecError::SpeculativeReject { reason: SpeculativeRejectReason::UnknownExtern, .. })
    ));
}

#[test]
fn stateful_memory_callback_preserves_read_count_after_diamond() {
    use crate::executor::frame::tests::CountingReader;
    use crate::memory::Memory;
    use smtlib::Exp::{Bool, Eq, Neq, Var};

    let shared = empty_shared_state();
    let mut memory = Memory::new();
    memory.add_symbolic_region(0..8);
    memory.set_client_info(Box::new(CountingReader::default()));
    let read = |target| {
        Instr::PrimopVariadic(
            Loc::Id(target),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0, 64)), Exp::I128(8)],
            info(),
        )
    };
    let program = vec![
        Instr::Decl(test_name(950), Ty::Bits(64), info()),
        Instr::Jump(input(0), 3, info()),
        Instr::Goto(4),
        read(test_name(950)),
        read(RETURN),
        Instr::End,
    ];
    let check = |paths: &[Path]| {
        for (input, expected) in [(false, 0), (true, 1)] {
            let mut feasible = 0;
            for path in paths {
                let context = Context::new(Config::new());
                let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                let UVal::Init(Val::Symbolic(branch)) = path.variables.get(&test_name(900)).unwrap() else {
                    panic!("预期符号分叉条件");
                };
                solver.assert(Eq(Box::new(Var(*branch)), Box::new(Bool(input))));
                if solver.check_sat(info()).is_unsat().unwrap() {
                    continue;
                }
                feasible += 1;
                let result = smt_value(&path.value, info()).unwrap();
                assert!(
                    solver
                        .check_sat_with(&Neq(Box::new(result), Box::new(smtlib::bits64(expected, 64))), info(),)
                        .is_unsat()
                        .unwrap(),
                    "输入 {input} 时，汇合点读取必须返回 {expected}",
                );
            }
            assert_eq!(feasible, 1, "每个输入必须有一条可达的完成路径");
        }
    };

    check(&paths_with_memory(program.clone(), &shared, 1, false, memory.clone()));
    for merge_strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.merge_strategy = merge_strategy;
        let (paths, _, rejects) =
            paths_with_solver_state(program.clone(), &shared, 1, limits, memory.clone(), |_, _| (), false);
        check(&paths);
        assert_eq!(rejects[SpeculativeRejectReason::ImpureMemoryRead.reason_name()], 1);
        assert_eq!(paths.len(), 2);
        for path in &paths {
            let reads = path.events.iter().filter(|event| event.is_memory_read_or_write()).count();
            assert_eq!(
                path.records.iter().any(|record| record.branch_pc == 1),
                reads == 1,
                "未在臂内访问内存的成员可正常提交区域出口",
            );
        }
    }

    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    let mut frame = make_frame(program);
    frame.set_memory(memory);
    frame.pc = 1;
    let summaries = region_summary::function_effect_summaries(&shared, false, true);
    let region = region_merge::region(&frame, &shared, &summaries, false).unwrap();
    let mut arm =
        region_merge::prepare_region_base(&frame, &region, 1, crate::config::MergeMode::Adaptive, &state, info());
    arm.pc = 3;
    for remote in [false, true] {
        arm.region_execution.as_mut().unwrap().remote_cancel =
            remote.then(|| region_arm::Cancellation::new(Arc::new(AtomicBool::new(false)), None));
        assert!(matches!(
            region_merge::preflight(&mut arm, &state, &shared),
            Err(ExecError::SpeculativeReject { reason: SpeculativeRejectReason::ImpureMemoryRead, pc: 3, .. })
        ));
    }
}

#[test]
fn region_merge_memory_read_union() {
    use crate::memory::Memory;
    for concrete in [false, true] {
        for same_address in [false, true] {
            let shared = empty_shared_state();
            let mut memory = Memory::new();
            if concrete {
                memory.add_concrete_region(0x1000..0x1010, HashMap::from([(0x1000, 7), (0x1008, 9)]));
            } else {
                memory.add_symbolic_region(0x1000..0x1010);
            }
            let temp = test_name(950);
            let read = |address| {
                Instr::PrimopVariadic(
                    Loc::Id(temp),
                    primop::variadic_primops()["platform_read_mem"],
                    vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(address, 64)), Exp::I128(1)],
                    info(),
                )
            };
            let program = vec![
                Instr::Decl(temp, Ty::Bits(8), info()),
                Instr::Jump(input(0), 5, info()),
                read(0x1000),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(7),
                read(if same_address { 0x1000 } else { 0x1008 }),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
                Instr::End,
            ];
            let forked = paths_with_memory(program.clone(), &shared, 1, false, memory.clone());
            let merged = paths_with_memory(program, &shared, 1, true, memory);
            assert_eq!((forked.len(), merged.len()), (2, 1), "concrete={concrete}, same={same_address}");
            assert_eq!(merged[0].events.iter().filter(|e| e.is_memory_read()).count(), 2);
            crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let g = solver.declare_const(smtlib::Ty::Bool, info());
            let mut expected = smtlib::Exp::Bool(false);
            let mut domain = smtlib::Exp::Bool(false);
            for path in &forked {
                let (condition, value) = import(path, &[g], &mut solver);
                expected = smtlib::Exp::Or(
                    Box::new(expected),
                    Box::new(smtlib::Exp::And(Box::new(condition.clone()), Box::new(value))),
                );
                domain = smtlib::Exp::Or(Box::new(domain), Box::new(condition));
            }
            let (condition, value) = import(&merged[0], &[g], &mut solver);
            for (lhs, rhs) in
                [(domain, condition.clone()), (expected, smtlib::Exp::And(Box::new(condition), Box::new(value)))]
            {
                assert!(solver
                    .check_sat_with(&smtlib::Exp::Neq(Box::new(lhs), Box::new(rhs)), info())
                    .is_unsat()
                    .unwrap());
            }
        }
    }
}

// 模拟 SeqMemory 的只读回调：每次新鲜读值都以 solver.assert 绑定内存内容。
// 内容依赖既有输入，能检测错误的无条件重放是否缩小另一臂的成功域。
#[derive(Clone, Debug)]
struct F4ReadConstraint {
    input: Sym,
}
impl crate::memory::MemoryCallbacks<B64> for F4ReadConstraint {
    fn is_pure_reader(&self) -> bool {
        true
    }

    fn symbolic_read(
        &self,
        regions: &[crate::memory::Region<B64>],
        solver: &mut Solver<B64>,
        kind: &Val<B64>,
        address: &Val<B64>,
        bytes: u32,
        tag: &Option<Val<B64>>,
        opts: &crate::smt::ReadOpts,
    ) -> (Val<B64>, bool) {
        let _ = (regions, kind, address, tag, opts);
        assert_eq!(bytes, 1);
        let value = solver.declare_bitvector(8 * bytes, info());
        solver.assert(smtlib::Exp::Eq(
            Box::new(smtlib::Exp::Var(value)),
            Box::new(smtlib::Exp::Ite(
                Box::new(smtlib::Exp::Var(self.input)),
                Box::new(smtlib::bits64(7, 8)),
                Box::new(smtlib::bits64(9, 8)),
            )),
        ));
        (Val::Symbolic(value), false)
    }
    fn symbolic_write(
        &mut self,
        regions: &[crate::memory::Region<B64>],
        solver: &mut Solver<B64>,
        value: Sym,
        kind: &Val<B64>,
        address: &Val<B64>,
        data: &Val<B64>,
        bytes: u32,
        tag: &Option<Val<B64>>,
        opts: &crate::smt::WriteOpts,
    ) -> bool {
        let _ = (regions, solver, value, kind, address, data, bytes, tag, opts);
        panic!("测试只允许读取")
    }
    fn symbolic_write_tag(
        &mut self,
        regions: &[crate::memory::Region<B64>],
        solver: &mut Solver<B64>,
        value: Sym,
        kind: &Val<B64>,
        address: &Val<B64>,
        tag: &Val<B64>,
    ) {
        let _ = (regions, solver, value, kind, address, tag);
        panic!("测试只允许读取")
    }
}

#[test]
fn region_merge_memory_constraints_are_guarded_and_reads_survive_checkpoint() {
    use smtlib::Exp::{And, Eq, Not, Var};
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let g = solver.declare_const(smtlib::Ty::Bool, info());
    let value = test_name(960);
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(6),
        Instr::PrimopVariadic(
            Loc::Id(value),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1000, 64)), Exp::I128(1)],
            info(),
        ),
        Instr::PrimopUnary(
            Loc::Id(RETURN),
            primop::unary_primops()["assume"],
            Exp::Call(Op::Eq, vec![Exp::Id(value), Exp::Bits(B64::new(7, 8))]),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    // 静态 CFG 与下方手工传给推演器的条件必须相同，不能被常量剪边提前删除另一臂。
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(g)));
    frame.vars_mut().insert(value, UVal::Uninit(&Ty::Bits(8)));
    frame.memory_mut().add_symbolic_region(0x1000..0x1010);
    frame.memory_mut().set_client_info(Box::new(F4ReadConstraint { input: g }));
    assert_eq!(merge_region_for_test(g, 3, &mut frame, &shared, &mut solver, info(), None, None).unwrap(), Some(6));
    assert_eq!(frame.region_merge_records().last().unwrap().memory_reads.len(), 1);
    let read = frame.region_merge_records().last().unwrap().memory_reads[0].clone();
    let Event::ReadMem { value: Val::Symbolic(data), .. } = read.2 else { panic!("读取必须产生新鲜值") };
    assert!(solver.check_sat_with(&Not(Box::new(Var(g))), info()).is_sat().unwrap(), "另一臂不应被读值约束删去");
    let wrong = Eq(Box::new(Var(data)), Box::new(smtlib::bits64(255, 8)));
    assert!(solver.check_sat_with(&And(Box::new(Var(g)), Box::new(wrong.clone())), info()).is_unsat().unwrap());
    assert!(
        solver.check_sat_with(&And(Box::new(Not(Box::new(Var(g)))), Box::new(wrong)), info()).is_sat().unwrap(),
        "未读臂的新鲜读值不得被无条件约束"
    );
    // 从真实合并记录构造样本，检查点清空最近提交快照后仍能使用完整 guard。
    let memory =
        solver.trace().to_vec().into_iter().rev().filter(|event| event.is_memory_read_or_write()).cloned().collect();
    let sample_path = crate::executor::samples::SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("g".into(), Val::Symbolic(g))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(g),
        memory,
        memory_guards: frame
            .region_merge_records()
            .iter()
            .flat_map(|record| record.memory_reads.iter().map(|(index, guard, _)| (*index, guard.clone())))
            .collect(),
    };
    let cp = checkpoint(&mut solver);
    let mut replay = Solver::<B64>::from_checkpoint(&context, cp);
    assert_eq!(replay.trace().to_vec().iter().filter(|event| event.is_memory_read()).count(), 1);
    assert_eq!(unfreeze_frame(&freeze_frame(&frame)).region_merge_records().last().unwrap().memory_reads.len(), 1);
    for direction in [false, true] {
        let tx = replay.start_transaction_with_guard(Some(smtlib::Exp::Bool(true)));
        replay.assert(Eq(Box::new(Var(g)), Box::new(smtlib::Exp::Bool(direction))));
        assert!(replay.check_sat(info()).is_sat().unwrap());
        let mut model = Model::new(&mut replay);
        model.set_complete_model(true);
        let sample = sample_path.materialize(&mut model, &shared, "merge", 1, None).unwrap();
        drop(model);
        assert_eq!(sample.pre_memory.len(), usize::from(direction));
        replay.rollback_transaction(tx);
        assert_eq!(sample_path.check(&mut replay, &shared, &sample).unwrap(), Some(true));
    }
}

/// match 链诊断回归：真实 match 链可分析，固定权限不分叉；辅助入口默认关闭合并。
#[test]
#[ignore = "需要 ISLA_REGIONS_IR 指向真实 Sail IR"]
fn region_merge_real_get_xlpe_diagnosis() {
    let text = std::fs::read_to_string(std::env::var("ISLA_REGIONS_IR").unwrap()).unwrap();
    let mut symtab = Symtab::new();
    let mut definitions =
        crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(&text)).unwrap();
    let types = IRTypeInfo::new(&definitions);
    let config_text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../agents/path_merge_call_support/baseline_config_const.toml"
    ))
    .unwrap();
    let config = ISAConfig::<B64>::parse(&config_text, None, &symtab, &types).unwrap();
    let mut initialized = crate::init::initialize_architecture(
        &mut definitions,
        symtab,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );
    initialized.shared_state.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let shared = &initialized.shared_state;
    let function = shared.symtab.lookup("zget_xLPE");
    let (params, ret, body) = &shared.functions[&function];
    let summaries = region_summary::function_effect_summaries(shared, false, true);
    let terminals =
        summaries.iter().filter_map(|(name, summary)| summary.non_returning.then_some(*name)).collect::<Vec<_>>();
    let mut regions = crate::ir::regions::FunctionRegions::with_options(
        body,
        crate::ir::regions::RegionOptions {
            bounded_loops: false,
            filter_assertion_failures: false,
            recreated_slot_liveness: false,
            have_exception: Some(HAVE_EXCEPTION),
            terminal_calls: &terminals,
        },
    );
    for pc in [1, 6, 11, 26] {
        assert!(regions.region(pc).is_ok(), "match 跳转链必须能识别 pc={pc}");
    }
    for (fixed, merge) in [(true, false), (true, true), (false, false), (false, true)] {
        shared.execution_stats.reset();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(merge));
        let mut frame = LocalFrame::new(function, params, ret, None, body);
        frame.add_regs(&initialized.regs).add_lets(&initialized.lets);
        reset_registers(0, &mut frame, &state, shared, &mut solver, info()).unwrap();
        let member = |name| {
            let (index, _, id) = shared.type_info.enum_members[&shared.symtab.lookup(name)];
            Val::Enum(crate::smt::EnumMember { enum_id: crate::smt::EnumId::from_name(id), member: index })
        };
        if fixed {
            frame.vars_mut().insert(params[0].0, UVal::Init(member("zSupervisor")));
        } else {
            let value = symbolic(params[0].1, shared, &mut solver, info()).unwrap();
            let exp = smt_value(&value, info()).unwrap();
            for invalid in ["zVirtualSupervisor", "zVirtualUser"] {
                solver.assert(smtlib::Exp::Neq(
                    Box::new(exp.clone()),
                    Box::new(smt_value(&member(invalid), info()).unwrap()),
                ));
            }
            frame.vars_mut().insert(params[0].0, UVal::Init(value));
        }
        let bits = shared.symtab.lookup("zbits");
        for name in ["zmenvcfg", "zsenvcfg", "zmseccfg"] {
            frame.regs_mut().assign(
                shared.symtab.lookup(name),
                Val::Struct(HashMap::from_iter([(bits, Val::Bits(B64::new(0, 64)))])),
                shared,
            );
        }
        let results = Mutex::new(Vec::new());
        start_single(
            frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
            shared,
            &results,
            &|_, _, result, _, mut solver, output| match result {
                Ok((Run::Finished(value), _)) if solver.check_sat(info()).is_sat().unwrap() => {
                    let mut model = Model::new(&mut solver);
                    model.set_complete_model(true);
                    assert_eq!(model.get_val(&value).unwrap(), Val::Bool(false));
                    output.lock().unwrap().push(());
                }
                _ => panic!("get_xLPE 诊断路径不应失败"),
            },
        );
        let count = results.into_inner().unwrap().len();
        eprintln!(
            "get_xLPE fixed={fixed} merge={merge} paths={count} forks={:?} merges={:?}",
            shared.execution_stats.fork_json(&shared.symtab),
            shared.execution_stats.merge_json()
        );
        assert_eq!(count, if fixed || merge { 1 } else { 3 });
    }
}

#[test]
fn region_merge_special_calls_still_rejected_statically() {
    let shared = empty_shared_state();
    for name in [RESET_REGISTERS, INTERRUPT_PENDING, INSTR_ANNOUNCE, ABSTRACT_CALL, ABSTRACT_PRIMOP] {
        let instr = Instr::Call(Loc::Id(RETURN), false, name, Vec::new(), info());
        let reject =
            region_summary::instruction_effect(TOP_LEVEL_LET, 0, &instr, &shared, &HashMap::new(), false, true);
        assert!(reject.is_some(), "可执行特殊调用不能当成无实现 Unknown：{name:?}");
    }
}

#[test]
fn merge_enumeration_结构字段分配与显示不依赖哈希迭代() {
    let shared = empty_shared_state();
    let mut reference = None;
    for round in 0..16 {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let guard = solver.declare_const(smtlib::Ty::Bool, info());
        let mut left = ahash::HashMap::default();
        let mut right = ahash::HashMap::default();
        for index in 0..8 {
            let field = test_name(1 + (index + round) % 8);
            left.insert(field, Val::Bits(B64::new(0, 8)));
            right.insert(field, Val::Bits(B64::new(1, 8)));
        }
        let value =
            crate::primop_util::merge_val(guard, &Val::Struct(left), &Val::Struct(right), &mut solver, info()).unwrap();
        let text = value.to_string(&shared);
        if let Some(reference) = &reference {
            assert_eq!(&text, reference, "字段对应的 fresh 符号及展示次序必须固定");
        } else {
            reference = Some(text);
        }
    }
}

#[test]
fn merge_enumeration_class_cap_1_完整代表跨线程逐字节一致且取规范最小值() {
    use crate::executor::samples::SamplePath;
    use smtlib::Exp::*;
    let mut shared = empty_shared_state();
    let enum_name = shared.symtab.intern("zStableEnum");
    let members = ["zFirst", "zSecond", "zThird"].map(|name| shared.symtab.intern(name));
    shared.type_info.enums.insert(enum_name, members.to_vec());
    for (index, member) in members.iter().enumerate() {
        shared.type_info.enum_members.insert(*member, (index, members.len(), enum_name));
    }
    let run = |threads| {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let input = solver.declare_bitvector(8, info());
        let extra = solver.declare_bitvector(32, info());
        let free = solver.declare_bitvector(64, info());
        let wide = solver.declare_bitvector(129, info());
        let enum_id = solver.get_enum(enum_name, 3);
        let member = solver.declare_const(smtlib::Ty::Enum(enum_id), info());
        solver.assert(Neq(Box::new(Var(member)), Box::new(Enum(enum_id.first_member()))));
        let array = solver.declare_const(
            smtlib::Ty::Array(
                Box::new(smtlib::Ty::BitVec(64)),
                Box::new(smtlib::Ty::Array(Box::new(smtlib::Ty::BitVec(64)), Box::new(smtlib::Ty::BitVec(8)))),
            ),
            info(),
        );
        let address = solver.declare_bitvector(64, info());
        solver.assert(Bvugt(Box::new(Var(address)), Box::new(smtlib::bits64(4095, 64))));
        let data = solver.define_const(
            Select(Box::new(Select(Box::new(Var(array)), Box::new(smtlib::bits64(0, 64)))), Box::new(Var(address))),
            info(),
        );
        solver.assert(Bvuge(Box::new(Var(data)), Box::new(smtlib::bits64(5, 8))));
        solver.assert(Bvugt(Box::new(Var(extra)), Box::new(smtlib::bits64(9, 32))));
        solver.assert(Neq(Box::new(Var(wide)), Box::new(Bits(vec![false; 129]))));
        let mut frame = make_frame(vec![Instr::End]);
        for id in 0..2 {
            let condition = if id == 0 {
                solver.define_const(
                    Eq(Box::new(Extract(3, 0, Box::new(Var(input)))), Box::new(smtlib::bits64(0, 4))),
                    info(),
                )
            } else {
                solver.declare_const(smtlib::Ty::Bool, info())
            };
            frame.region_merge_records.push(RegionMergeRecord {
                record_id: id,
                parent_record: None,
                arm: "root",
                function: TOP_LEVEL_LET,
                branch_pc: id,
                join: crate::ir::regions::RegionPoint::FunctionExit,
                condition,
                source_loc: info(),
                depth: 1,
                outcome: crate::executor::RegionRecordOutcome::Merged,
                value_symbols: HashSet::new().into(),
                input_symbols: HashSet::new().into(),
                single_arm_reads: vec![].into(),
                memory_reads: vec![].into(),
            });
        }
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([
                ("input".into(), Val::Symbolic(input)),
                ("extra".into(), Val::Symbolic(extra)),
                ("free".into(), Val::Symbolic(free)),
                ("wide".into(), Val::Symbolic(wide)),
                ("enum".into(), Val::Symbolic(member)),
            ]),
            post: BTreeMap::from([("extra".into(), Val::Symbolic(extra))]),
            result: Val::Symbolic(input),
            memory: vec![Event::ReadMem {
                value: Val::Symbolic(data),
                read_kind: Val::Unit,
                address: Val::Symbolic(address),
                bytes: 1,
                tag_value: None,
                opts: Default::default(),
                region: "mem",
            }],
            memory_guards: BTreeMap::new(),
        };
        let mut limits = ExecutionLimits::default();
        limits.merge_enumeration = crate::config::MergeEnumerationConfig {
            enabled: true,
            class_cap: Some(1),
            path_cap: Some(100),
            enumeration_threads: threads,
            ..Default::default()
        };
        let samples = Mutex::new(BTreeMap::new());
        let before = solver.trace().to_vec().len();
        let output = frame
            .enumerate_merges_parallel_with(
                &mut solver,
                &TaskState::new().with_execution_limits(limits),
                &shared,
                &path.result,
                &|class, solution, model| {
                    assert_eq!(solution, 0);
                    let sample = path.materialize(model, &shared, "merge", 42, Some(class))?;
                    samples.lock().unwrap().insert(class, serde_json::to_vec(&sample).unwrap());
                    Ok(())
                },
            )
            .unwrap()
            .unwrap();
        assert_eq!(output["counted_classes"], 4);
        let samples = samples.into_inner().unwrap();
        for bytes in samples.values() {
            let sample = serde_json::from_slice(bytes).unwrap();
            assert_eq!(
                path.check(&mut solver, &shared, &sample).unwrap(),
                Some(true),
                "规范代表必须被原路径接纳且结果一致"
            );
        }
        assert_eq!(solver.trace().to_vec().len(), before);
        assert_eq!(solver.transaction_depth(), 0);
        (output, samples)
    };
    let (reference, serial) = run(1);
    let (parallel, concurrent) = run(4);
    assert_eq!(serial, concurrent, "同一守卫类的完整 v1 样本必须逐字节相同");
    for (class, bytes) in serial {
        let sample: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let input = if class < 2 { 1 } else { 0 };
        assert_eq!(sample["pre_registers"]["input"]["bits"], format!("{input:08b}"));
        assert_eq!(sample["pre_registers"]["extra"]["bits"], format!("{:032b}", 10));
        assert_eq!(sample["pre_registers"]["free"]["bits"], "0".repeat(64));
        assert_eq!(sample["pre_registers"]["wide"]["bits"], format!("{}1", "0".repeat(128)));
        assert_eq!(sample["pre_registers"]["enum"]["enum"], "Second");
        assert_eq!(sample["pre_memory"], serde_json::json!([{"address":4096,"value":5,"bytes":1}]));
        assert_eq!(sample["post_memory"], sample["pre_memory"]);
    }
    assert_eq!(reference["counted_classes"], parallel["counted_classes"]);
}

#[test]
fn merge_enumeration_stride_只消费dfs序号倍数且预算不变() {
    use smtlib::Exp::*;
    let run = |stride, class_cap, path_cap, enumeration_threads| {
        let shared = empty_shared_state();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let input = solver.declare_bitvector(4, info());
        let extra = solver.declare_bitvector(32, info());
        solver.assert(Not(Box::new(Eq(Box::new(Var(extra)), Box::new(smtlib::bits64(0, 32))))));
        let condition = solver
            .define_const(Eq(Box::new(Extract(0, 0, Box::new(Var(input)))), Box::new(smtlib::bits64(0, 1))), info());
        let mut frame = make_frame(vec![Instr::End]);
        frame.region_merge_records.push(RegionMergeRecord {
            record_id: 0,
            parent_record: None,
            arm: "root",
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: crate::ir::regions::RegionPoint::FunctionExit,
            condition,
            source_loc: info(),
            depth: 1,
            outcome: crate::executor::RegionRecordOutcome::Merged,
            value_symbols: HashSet::new().into(),
            input_symbols: HashSet::new().into(),
            single_arm_reads: vec![].into(),
            memory_reads: vec![].into(),
        });
        // 守卫的派生依赖实际测试四位，类内也有多个解。
        let masked = solver.define_const(Extract(3, 0, Box::new(Var(input))), info());
        let guard = solver.define_const(Eq(Box::new(Var(masked)), Box::new(smtlib::bits64(0, 4))), info());
        frame.region_merge_records[0].condition = guard;
        let mut limits = ExecutionLimits::default();
        limits.merge_enumeration = crate::config::MergeEnumerationConfig {
            enabled: true,
            sample_stride: stride,
            class_cap: Some(class_cap),
            path_cap: Some(path_cap),
            enumeration_threads,
            ..Default::default()
        };
        let state = TaskState::new().with_execution_limits(limits);
        let path = crate::executor::samples::SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("input".into(), Val::Symbolic(input)), ("extra".into(), Val::Symbolic(extra))]),
            post: BTreeMap::from([("input".into(), Val::Symbolic(input))]),
            result: Val::Symbolic(input),
            memory: vec![],
            memory_guards: BTreeMap::new(),
        };
        let directory = std::env::temp_dir().join(format!(
            "fixed-trace-corpus-{}-{}-{stride}-{class_cap}-{path_cap}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        std::fs::create_dir(&directory).unwrap();
        let stream_file = directory.join("stream.jsonl");
        let buffered_file = directory.join("buffered.jsonl");
        let writer = crate::executor::samples::SampleWriter::open(&stream_file);
        let mut positions = Vec::new();
        let mut calls = Vec::new();
        let output = frame
            .enumerate_merges_with(
                &mut solver,
                &state,
                &shared,
                &Val::Symbolic(input),
                &mut |class, solution, model| {
                    let sample = path.materialize(model, &shared, "merge", 0, Some(class))?;
                    calls.push((class, solution, serde_json::to_value(&sample).unwrap()));
                    positions.push((class, writer.append(sample)));
                    assert_eq!(
                        crate::executor::samples::SampleChecker::load(&stream_file, None).unwrap().samples.len(),
                        calls.len(),
                        "同一固定事件迹的每个回调返回前均已落盘"
                    );
                    Ok(())
                },
            )
            .unwrap()
            .unwrap();
        let buffered = crate::executor::samples::SampleWriter::open(&buffered_file);
        for (class, _, value) in &calls {
            let mut sample: crate::executor::samples::Sample = serde_json::from_value(value.clone()).unwrap();
            sample.truncated = output["path_truncated"].as_bool().unwrap()
                || output["guard_classes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|value| value["class_id"] == *class)
                    .unwrap()["truncated"]
                    .as_bool()
                    .unwrap();
            buffered.append(sample);
        }
        for (class, position) in positions {
            let truncated = output["path_truncated"].as_bool().unwrap()
                || output["guard_classes"].as_array().unwrap().iter().find(|value| value["class_id"] == class).unwrap()
                    ["truncated"]
                    .as_bool()
                    .unwrap();
            writer.set_truncated(position, truncated);
        }
        let stream = crate::executor::samples::SampleChecker::load(&stream_file, None).unwrap();
        let buffered_samples = crate::executor::samples::SampleChecker::load(&buffered_file, None).unwrap();
        assert_eq!(
            serde_json::to_value(&stream.samples).unwrap(),
            serde_json::to_value(&buffered_samples.samples).unwrap(),
            "缓冲写出与流式写出的所有 v1 字段必须完全相同"
        );
        drop((writer, buffered));
        std::fs::remove_dir_all(directory).unwrap();
        assert_eq!(solver.transaction_depth(), 0);
        calls.sort_by_key(|(class, solution, _)| (*class, *solution));
        (output, calls)
    };
    for (class_cap, path_cap) in [(32, 32), (3, 32), (32, 5), (1, 32)] {
        let (reference, _) = run(1, class_cap, path_cap, 1);
        for threads in [1, 2, 3, 4] {
            let (full, calls) = run(1, class_cap, path_cap, threads);
            for field in ["counted_classes", "counted_paths", "truncated_classes", "path_truncated"] {
                assert_eq!(full[field], reference[field], "线程数不得改变预算与计数");
            }
            let assignments = |output: &serde_json::Value| {
                output["guard_classes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|class| (class["class_id"].clone(), class["guard_assignment"].clone()))
                    .collect::<Vec<_>>()
            };
            assert_eq!(assignments(&full), assignments(&reference), "规范类号与守卫赋值必须与线程数无关");
            assert_eq!(
                full["partitions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|part| part["counted_classes"].as_u64().unwrap())
                    .sum::<u64>(),
                full["counted_classes"].as_u64().unwrap()
            );
            for stride in [2, 7, 100] {
                let (sampled, selected) = run(stride, class_cap, path_cap, threads);
                assert_eq!(sampled["sample_stride"], stride);
                assert_eq!(sampled["counted_classes"], full["counted_classes"]);
                assert_eq!(sampled["counted_paths"], full["enumerated_total"]);
                assert_eq!(sampled["path_truncated"], full["path_truncated"]);
                assert_eq!(selected, calls.iter().step_by(stride).cloned().collect::<Vec<_>>());
                assert_eq!(sampled["exported_samples"], selected.len());
                assert_eq!(sampled["enumerated_total"], selected.len());
            }
        }
    }
}

#[test]
fn merge_enumeration_budget_边枚举边回调并正常截断回滚() {
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let frame = make_frame(vec![Instr::End]);
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration = crate::config::MergeEnumerationConfig {
        enabled: true,
        outputs: vec![crate::config::SampleOutputConfig {
            format: crate::config::SampleOutputFormat::Binary,
            path: "samples.bin".into(),
        }],
        max_output_bytes: Some(25_000_000_000),
        ..Default::default()
    };
    let state = TaskState::new().with_execution_limits(limits);
    let output = frame
        .enumerate_merges_output_with(
            &mut solver,
            &state,
            &shared,
            &Val::Unit,
            &|_, _, _, _, _| Err(ExecError::SampleOutputStopped("output_budget")),
            None,
            false,
            None,
        )
        .unwrap()
        .unwrap();
    assert_eq!(output["path_truncated"], true);
    assert_eq!(output["counted_paths"], 0);
    assert_eq!(output["stop_reason"], "output_budget");
    assert!(output["truncated_classes"].as_u64().unwrap() <= output["counted_classes"].as_u64().unwrap());
    assert_eq!(solver.transaction_depth(), 0);
}

#[test]
fn merge_enumeration_budget_256组合及多线程守卫规范编号() {
    use smtlib::Exp::*;
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_bitvector(8, info());
    let condition =
        solver.define_const(Eq(Box::new(Extract(7, 0, Box::new(Var(input)))), Box::new(smtlib::bits64(0, 8))), info());
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_merge_records.push(RegionMergeRecord {
        record_id: 0,
        parent_record: None,
        arm: "root",
        function: TOP_LEVEL_LET,
        branch_pc: 0,
        join: crate::ir::regions::RegionPoint::FunctionExit,
        condition,
        source_loc: info(),
        depth: 1,
        outcome: crate::executor::RegionRecordOutcome::Merged,
        value_symbols: HashSet::new().into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: vec![].into(),
        memory_reads: vec![].into(),
    });
    let mut reference = None;
    for (threads, stream) in [(1, false), (4, false), (1, true), (4, true)] {
        let outputs = stream
            .then(|| crate::config::SampleOutputConfig {
                format: crate::config::SampleOutputFormat::Binary,
                path: "samples.bin".into(),
            })
            .into_iter()
            .collect();
        let mut limits = ExecutionLimits::default();
        limits.merge_enumeration = crate::config::MergeEnumerationConfig {
            enabled: true,
            enumeration_threads: threads,
            outputs,
            ..Default::default()
        };
        let values = Mutex::new(BTreeMap::new());
        let output = frame
            .enumerate_merges_output_with(
                &mut solver,
                &TaskState::new().with_execution_limits(limits),
                &shared,
                &Val::Unit,
                &|class, _, slices, _, _| {
                    assert!(values.lock().unwrap().insert(slices[0].clone(), class).is_none());
                    Ok(())
                },
                None,
                false,
                None,
            )
            .unwrap()
            .unwrap();
        assert!(output["class_cap"].is_null());
        assert!(output["path_cap"].is_null());
        assert_eq!(output["counted_paths"], 256);
        assert_eq!(output["path_truncated"], false);
        assert_eq!(
            output["partitions"].as_array().unwrap().iter().map(|p| p["counted_paths"].as_u64().unwrap()).sum::<u64>(),
            256
        );
        let values = values.into_inner().unwrap();
        assert_eq!(values.len(), 256);
        if let Some(reference) = &reference {
            assert_eq!(reference, &values);
        } else {
            reference = Some(values);
        }
    }
}

#[test]
fn merge_enumeration_budget_路径上限恰好落在类末仍标记后续类截断() {
    use smtlib::Exp::*;
    let shared = empty_shared_state();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_bitvector(9, info());
    let condition = solver.define_const(
        Eq(
            Box::new(Bvand(Box::new(Extract(8, 0, Box::new(Var(input)))), Box::new(smtlib::bits64(256, 9)))),
            Box::new(smtlib::bits64(0, 9)),
        ),
        info(),
    );
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_merge_records.push(RegionMergeRecord {
        record_id: 0,
        parent_record: None,
        arm: "root",
        function: TOP_LEVEL_LET,
        branch_pc: 0,
        join: crate::ir::regions::RegionPoint::FunctionExit,
        condition,
        source_loc: info(),
        depth: 1,
        outcome: crate::executor::RegionRecordOutcome::Merged,
        value_symbols: HashSet::new().into(),
        input_symbols: HashSet::new().into(),
        single_arm_reads: vec![].into(),
        memory_reads: vec![].into(),
    });
    let mut limits = ExecutionLimits::default();
    limits.merge_enumeration = crate::config::MergeEnumerationConfig {
        enabled: true,
        path_cap: Some(256),
        enumeration_threads: 1,
        outputs: vec![crate::config::SampleOutputConfig {
            format: crate::config::SampleOutputFormat::Binary,
            path: "samples.bin".into(),
        }],
        max_output_bytes: Some(25_000_000_000),
        ..Default::default()
    };
    let output = frame
        .enumerate_merges_output_with(
            &mut solver,
            &TaskState::new().with_execution_limits(limits),
            &shared,
            &Val::Unit,
            &|_, _, _, _, _| Ok(()),
            None,
            false,
            None,
        )
        .unwrap()
        .unwrap();
    assert_eq!(output["counted_paths"], 256);
    assert_eq!(output["path_truncated"], true);
}

#[test]
fn default_complex_feasibility_keeps_three_results_and_rollback() {
    const CHILD: &str = "ISLA_FEASIBILITY_TEST_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "executor::tests::region_merge_tests::default_complex_feasibility_keeps_three_results_and_rollback",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Default);
    let frame = make_frame(vec![]);
    let shared = SharedState::<B64>::empty(Symtab::new());
    for limited in [false, true] {
        let mut config = Config::new();
        if limited {
            config.solver_options.on_unknown = crate::config::PathFailureAction::Dead;
            config.set_param_value("rlimit", "1");
        }
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let mut value = crate::primop_util::smt_i128(0);
        for i in 1..=128 {
            let bit = solver.declare_const(smtlib::Ty::Bool, info());
            value =
                Formula::Ite(Box::new(Formula::Var(bit)), Box::new(crate::primop_util::smt_i128(i)), Box::new(value));
        }
        let value = solver.define_const(value, info());
        let condition = Formula::Eq(Box::new(Formula::Var(value)), Box::new(crate::primop_util::smt_i128(17)));
        let tx = solver.start_transaction_with_guard(Some(condition.clone()));
        if limited {
            let result = solver.check_sat_with_for_branch(&condition, info(), true).unwrap();
            assert!(matches!(result, SmtResult::Error(crate::error::SmtError::Z3ResourceExhausted(_))));
            assert!(!region_merge::path_is_feasible(result, &frame, &solver, &shared).unwrap());
            assert_eq!(shared.execution_stats.solver_path_drop_count(), 1);
        } else {
            assert!(region_merge::feasible(&frame, &mut solver, &condition, info(), &shared).unwrap());
            assert!(!region_merge::feasible(
                &frame,
                &mut solver,
                &Formula::Not(Box::new(condition.clone())),
                info(),
                &shared
            )
            .unwrap());
        }
        solver.rollback_transaction(tx);
        if !limited {
            assert!(region_merge::feasible(&frame, &mut solver, &Formula::Not(Box::new(condition)), info(), &shared)
                .unwrap());
        }
    }
}

/// 同一合成程序比较诊断开关、结果域、原拒绝理由及完整 SMT／事件轨迹。
#[test]
fn merge_diagnostics_execution_is_observational() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::merge_diagnostics_execution_is_observational")) {
        return;
    }
    use crate::executor::stats::merge_diagnostics as diag;
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let slot = shared.symtab.intern("zdiagnostic_slot");
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.merge_concrete_values = false;
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(slot), Exp::I64(0), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(slot), Exp::I64(1), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    let run = || {
        paths_with_state(program.clone(), &shared, 1, limits.clone(), crate::memory::Memory::new(), |frame| {
            frame.vars_mut().insert(slot, UVal::Uninit(&Ty::I64));
            frame.vars_mut().insert(RETURN, UVal::Init(Val::Bool(false)));
        })
    };
    diag::configure("off").unwrap();
    let query_start = crate::smt::test_query_count();
    let off = run();
    let off_queries = crate::smt::test_query_count() - query_start;
    let mut before_stats = shared.execution_stats.merge_json();
    let before_scans = before_stats.as_object_mut().unwrap().remove("full_scans").unwrap();
    shared.execution_stats.reset();
    diag::configure("detail").unwrap();
    let query_start = crate::smt::test_query_count();
    let on = run();
    let on_queries = crate::smt::test_query_count() - query_start;
    assert_eq!(off_queries, on_queries, "诊断不得额外调用求解器");
    let mut on_stats = shared.execution_stats.merge_json();
    let on_scans = on_stats.as_object_mut().unwrap().remove("full_scans").unwrap();
    // 第二次执行命中同一静态区域缓存。只比较节点实际访问数。
    assert_eq!(before_scans["cold_candidate_nodes"]["calls"], 1);
    assert_eq!(on_scans["warm_candidate_nodes"]["calls"], 1);
    assert_eq!(before_scans["cold_candidate_nodes"]["items"], on_scans["warm_candidate_nodes"]["items"]);
    let measured = diag::summary_for_test();
    let timing = stats::merge_timing::summary_for_test();
    assert_eq!(timing["started"], timing["finished"]);
    assert_eq!(timing["in_flight"], 0);
    assert_eq!(timing["all_smt"]["queries"]["sum"], on_queries);
    let outcomes = timing["outcomes"].as_array().unwrap();
    assert!(!outcomes.iter().any(|row| row["outcome"] == "unfinished"));
    let root_queries: u64 = outcomes.iter().map(|row| row["root"]["queries"]["sum"].as_u64().unwrap()).sum();
    let exclusive_queries: u64 = outcomes.iter().map(|row| row["exclusive"]["queries"]["sum"].as_u64().unwrap()).sum();
    assert_eq!(root_queries, exclusive_queries);
    assert_eq!(root_queries + timing["outside_smt"]["queries"]["sum"].as_u64().unwrap(), on_queries as u64);
    let incompatible = SpeculativeRejectReason::IncompatibleState.to_string();
    assert!(outcomes.iter().any(|row| row["outcome"] == incompatible));
    assert_eq!(measured["differences"]["concrete_required"], 1);
    let cause = measured["keys"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["key"]["difference"] == "concrete_required")
        .expect("必须保留实际拒绝的槽位诊断");
    assert_eq!(cause["key"]["slot"]["name"], "diagnostic_slot");
    diag::configure("off").unwrap();
    assert_eq!(off.len(), 2);
    assert_eq!(on.len(), off.len());
    assert_eq!(before_stats, on_stats, "诊断不能改变拒绝理由或次数");
    for (left, right) in off.iter().zip(&on) {
        assert_eq!(left.value, right.value);
        assert_eq!(left.variables.len(), right.variables.len());
        for (name, value) in &left.variables {
            assert_eq!(format!("{value:?}"), format!("{:?}", right.variables.get(name).unwrap()));
        }
        assert_eq!(
            format!("{:?}", left.events),
            format!("{:?}", right.events),
            "全部 SMT 定义、断言和可观察事件必须逐项一致"
        );
    }
    shared.function_regions.lock().unwrap().clear();
    // 汇合后要读取这个槽。一臂仍为原始 Uninit，正常初始化成为 Poison 后不能和字符串合流。
    diag::configure("detail").unwrap();
    let uninit = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(slot), Exp::String("value".into()), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(slot), info()),
        Instr::End,
    ];
    let result = paths_with_state(uninit, &shared, 1, limits.clone(), crate::memory::Memory::new(), |frame| {
        frame.vars_mut().insert(slot, UVal::Uninit(&Ty::String));
        frame.vars_mut().insert(RETURN, UVal::Init(Val::Bool(false)));
    });
    assert_eq!(result.len(), 2);
    assert_eq!(diag::summary_for_test()["differences"]["init_mismatch"], 1);
    diag::configure("detail").unwrap();
    shared.function_regions.lock().unwrap().clear();
    let nested = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(9),
        Instr::Jump(input(1), 6, info()),
        Instr::Copy(Loc::Id(slot), Exp::I64(0), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(slot), Exp::I64(1), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(9),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
    ];
    let run_nested = |initial, limits| {
        paths_with_state(nested.clone(), &shared, 2, limits, crate::memory::Memory::new(), |frame| {
            frame.vars_mut().insert(slot, initial);
            frame.vars_mut().insert(RETURN, UVal::Init(Val::Bool(false)));
        })
    };
    // 内层的 0 和 1 不能直接汇合。外层的未初始化 I64 可提供符号值，具体的 0 只能与 0 汇合。
    for (initial, expected) in [(UVal::Uninit(&Ty::I64), 1), (UVal::Init(Val::I64(0)), 2)] {
        diag::configure("off").unwrap();
        let ordinary = run_nested(initial.clone(), limits.clone().with_path_merging(false));
        let without_diagnostics = run_nested(initial.clone(), limits.clone());
        diag::configure("detail").unwrap();
        let result = run_nested(initial, limits.clone());
        let diagnostics = diag::summary_for_test();
        assert!(diagnostics["differences"]["local_join_rejected"].as_u64().unwrap_or(0) > 0);
        assert_eq!(diagnostics["propagated"], 0, "局部拒绝不应记作祖先的传播原因");
        assert_eq!(equivalent_paths(&ordinary, &result, 2, true), (3, expected));
        assert_eq!(equivalent_paths(&without_diagnostics, &result, 2, true), (expected, expected));
    }
    diag::configure("detail").unwrap();
    shared.function_regions.lock().unwrap().clear();
    shared.registers.insert(slot, Ty::I64);
    let result = paths_with_state(
        program,
        &shared,
        1,
        limits.clone().with_region_global_state(true),
        crate::memory::Memory::new(),
        |_| (),
    );
    assert_eq!(result.len(), 2);
    let measured = diag::summary_for_test();
    assert!(measured["keys"].as_array().unwrap().iter().any(|entry| entry["key"]["slot"]["space"] == "registers"));
    diag::configure("off").unwrap();
}

#[test]
fn region_merge_constant_liveness_dead_read_allows_missing_slot_merge() {
    let shared = empty_shared_state();
    let local = test_name(1100);
    let program = vec![
        Instr::Jump(input(0), 5, info()),
        Instr::Decl(local, Ty::Bool, info()),
        Instr::Jump(Exp::Bool(false), 7, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(6),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::End,
        Instr::Copy(Loc::Id(RETURN), Exp::Id(local), info()),
        Instr::End,
    ];
    let execute = |merge| {
        paths_with_state(
            program.clone(),
            &shared,
            1,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |_| (),
        )
    };
    let forked = execute(false);
    let merged = execute(true);
    assert_eq!(equivalent_paths(&forked, &merged, 1, true), (2, 1));
    assert!(!merged[0].records.is_empty(), "必须实际提交区域合并");
    assert!(!merged[0].variables.contains_key(&local));
}

#[test]
fn dedup_executor_guard_change_prunes_poison_before_execution() {
    let shared = empty_shared_state();
    let poison = Instr::PrimopReset(
        Loc::Id(RETURN),
        Arc::new(|_, _, _| panic!("死臂触发了原语不变量")),
        primop::Effect::Pure,
        None,
        info(),
    );
    let program = vec![
        Instr::Jump(input(0), 5, info()),
        Instr::Jump(input(0), 4, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(6),
        poison,
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 1, true), (2, 1));
}

#[test]
fn deferred_exit_merge_preserves_relation_and_dead_guard() {
    const CHILD: &str = "ISLA_EXIT_CHECK_TEST_CHILD";
    if std::env::var_os(CHILD).is_none() {
        for enabled in ["0", "1"] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "executor::tests::region_merge_tests::deferred_exit_merge_preserves_relation_and_dead_guard",
                    "--nocapture",
                ])
                .env(CHILD, enabled)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        return;
    }
    crate::config::RegionOptions { defer_exit_check: std::env::var(CHILD).unwrap() == "1", ..Default::default() }
        .configure();
    let shared = empty_shared_state();
    // 内层否定条件与入口条件矛盾，其返回值必须永远不能被观察到。
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(8),
        Instr::Jump(Exp::Call(Op::Not, vec![input(0)]), 6, info()),
        Instr::Copy(Loc::Id(RETURN), input(1), info()),
        Instr::Goto(8),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(8),
        Instr::End,
    ];
    assert_eq!(differential(program, &shared, 2, true), (2, 1));
}

#[test]
fn deferred_pessimistic_assertion_certifies_symbolic_condition_at_exit() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::deferred_pessimistic_assertion_certifies_symbolic_condition_at_exit"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, lazy_z3_scope: true, ..Default::default() }.configure();
    let shared = empty_shared_state();
    let required = test_name(1900);
    let dst = test_name(1901);
    let program = vec![
        Instr::Decl(dst, Ty::Unit, info()),
        Instr::Jump(input(0), 4, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(6),
        Instr::PrimopBinary(
            Loc::Id(dst),
            primop::pessimistic_assert::<B64>,
            Exp::Id(required),
            Exp::String("验证符号条件".into()),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.merge_strategy = strategy;
        let (paths, _, rejects) = paths_with_solver_state(
            program.clone(),
            &shared,
            1,
            limits,
            crate::memory::Memory::new(),
            |frame, solver| {
                let UVal::Init(Val::Symbolic(guard)) = &frame.vars()[&test_name(900)] else {
                    panic!("分支输入必须是符号布尔值");
                };
                let assertion = solver.declare_const(smtlib::Ty::Bool, info());
                solver.assert(Formula::Or(
                    Box::new(Formula::Not(Box::new(Formula::Var(*guard)))),
                    Box::new(Formula::Var(assertion)),
                ));
                frame.vars_mut().insert(required, UVal::Init(Val::Symbolic(assertion)));
            },
            false,
        );
        assert_eq!(paths.len(), 1, "{strategy:?} 拒绝记录：{rejects}");
        assert!(!paths[0].records.is_empty());
    }
}

#[test]
fn deferred_assert_obligation_keeps_safe_and_rejects_failing_arms() {
    const CHILD: &str = "ISLA_ASSERT_OBLIGATION_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "executor::tests::region_merge_tests::deferred_assert_obligation_keeps_safe_and_rejects_failing_arms",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..crate::config::RegionOptions::current().clone() }
        .configure();
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let tmp = test_name(1900);
    let safe = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(9),
        Instr::Jump(Exp::Call(Op::Not, vec![input(0)]), 6, info()),
        Instr::Copy(Loc::Id(RETURN), input(1), info()),
        Instr::Goto(9),
        Instr::PrimopBinary(
            Loc::Id(tmp),
            primop::pessimistic_assert::<B64>,
            Exp::Bool(false),
            Exp::String("死臂断言".into()),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(9),
        Instr::End,
    ];
    assert_eq!(differential(safe, &shared, 2, true), (2, 1));
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let failing = vec![
        Instr::Decl(tmp, Ty::Unit, info()),
        Instr::Jump(input(0), 4, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(6),
        Instr::PrimopBinary(
            Loc::Id(tmp),
            primop::pessimistic_assert::<B64>,
            input(1),
            Exp::String("可失败断言".into()),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let forked = paths(failing.clone(), &shared, 2, false);
    let merged = paths(failing, &shared, 2, true);
    equivalent_paths(&forked, &merged, 2, false);
    assert!(
        shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::SymbolicAssertion"]
            .as_u64()
            .unwrap()
            > 0
    );
}

#[test]
fn deferred_narrowing_merges_safe_arms_and_reexecutes_overflow() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::deferred_narrowing_merges_safe_arms_and_reexecutes_overflow"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let context = Context::new(config);
        for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
            for (structural, overflow) in [(true, false), (false, false), (false, true)] {
                if no_smt && overflow {
                    continue;
                }
                let slot = test_name(1840);
                let program = vec![
                    Instr::Jump(input(0), 3, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::I64(0), info()),
                    Instr::Goto(4),
                    Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["%i->%i64"], Exp::Id(slot), info()),
                    Instr::End,
                ];
                let mut frame = make_frame(program);
                let mut solver = Solver::new(&context);
                let guard = solver.declare_const(smtlib::Ty::Bool, info());
                let wide = if structural {
                    let bits = solver.declare_bitvector(5, info());
                    let zext = solver.define_const(Formula::ZeroExtend(123, Box::new(Formula::Var(bits))), info());
                    solver.define_const(
                        Formula::Bvsub(Box::new(Formula::Var(zext)), Box::new(smtlib::bits64(1, 128))),
                        info(),
                    )
                } else {
                    let raw = solver.declare_bitvector(128, info());
                    let value = if overflow { 1 << 63 } else { 5 };
                    solver.assert(Formula::Eq(Box::new(Formula::Var(raw)), Box::new(smtlib::bits64(value, 128))));
                    raw
                };
                frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(guard)));
                frame.vars_mut().insert(slot, UVal::Init(Val::Symbolic(wide)));
                let mut limits = ExecutionLimits::default().with_path_merging(true);
                limits.merge_strategy = strategy;
                let state = TaskState::new().with_execution_limits(limits);
                let shared = empty_shared_state();
                let queue = Worker::new_lifo();
                let sink = SingleForkSink { queue: &queue };
                queue.push(frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)));
                let before = crate::smt::test_query_count();
                let mut merged = 0;
                let mut normal = 0;
                let mut errors = 0;
                while let Some(mut task) = queue.pop() {
                    let mut solver = Solver::from_checkpoint(&context, task.checkpoint);
                    if let Some((def, event)) = task.fork_cond {
                        solver.add_event(event);
                        solver.add(def);
                    }
                    let mut frame = unfreeze_frame(&task.frame);
                    match run_loop(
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
                    ) {
                        Ok(Run::Finished(_)) => {
                            normal += 1;
                            merged += usize::from(!frame.region_merge_records().is_empty());
                        }
                        Err(ExecError::Overflow) => errors += 1,
                        Ok(_) => panic!("区域窄化应运行到终态"),
                        Err(error) => panic!("区域窄化产生意外错误：{error:?}"),
                    }
                }
                assert_eq!((normal, merged, errors), (1, usize::from(!overflow), usize::from(overflow)));
                if no_smt {
                    assert_eq!(crate::smt::test_query_count(), before);
                }
            }
        }
    }
}

// 区域配置按进程冻结；每项回归独立子进程，不污染并行区域套件。
fn dead_arm_candidate_child(test: &str) -> bool {
    const CHILD: &str = "ISLA_DEAD_ARM_TEST_CHILD";
    if std::env::var_os(CHILD).is_some() {
        crate::config::RegionOptions { defer_exit_check: true, ..crate::config::RegionOptions::current().clone() }
            .configure();
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", &format!("executor::tests::region_merge_tests::{test}"), "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    false
}

// 每轮先检查死臂，再检查匹配/提前返回。后续轮的死臂只能限制继续前沿。
fn dead_arm_three_round_program() -> Vec<Instr<Name, B64>> {
    let counter = test_name(1910);
    let unit = test_name(1911);
    let at = |n| Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I128(n)]);
    let select = |offset| {
        let term = |n| Exp::Call(Op::And, vec![at(n), input(offset + n as u32)]);
        Exp::Call(Op::Or, vec![term(0), Exp::Call(Op::Or, vec![term(1), term(2)])])
    };
    vec![
        Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
        Instr::Decl(unit, Ty::Unit, info()),
        Instr::Jump(at(3), 14, info()),
        Instr::Jump(select(0), 11, info()),
        Instr::Jump(select(3), 16, info()),
        Instr::PrimopBinary(
            Loc::Id(counter),
            primop::binary_primops()["add_int"],
            Exp::Id(counter),
            Exp::I128(1),
            info(),
        ),
        Instr::Goto(2),
        Instr::Arbitrary,
        Instr::Arbitrary,
        Instr::Arbitrary,
        Instr::Arbitrary,
        Instr::PrimopBinary(
            Loc::Id(unit),
            primop::optimistic_assert::<B64>,
            Exp::Bool(false),
            Exp::String("常量假死臂".into()),
            info(),
        ),
        Instr::Goto(18),
        Instr::Arbitrary,
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(18),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(18),
        Instr::End,
    ]
}

#[test]
fn deferred_dead_arm_three_rounds_equivalent() {
    if !dead_arm_candidate_child("deferred_dead_arm_three_rounds_equivalent") {
        return;
    }
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let program = dead_arm_three_round_program();
    let run = |merge| {
        paths_with_state(
            program.clone(),
            &shared,
            6,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |_| (),
        )
    };
    let forked = run(false);
    let merged = run(true);
    assert!(forked.iter().all(|p| matches!(p.value, Val::Bool(_) | Val::Symbolic(_))), "枚举返回必须为布尔");
    assert!(merged.iter().all(|p| matches!(p.value, Val::Bool(_) | Val::Symbolic(_))), "候选回退不得留下Unit返回");
    equivalent_paths(&forked, &merged, 6, false);
    assert_eq!(merged.len(), 1, "三轮必须实际合并，不能靠普通枚举掩盖回退");
    assert!(!merged[0].records.is_empty(), "三轮的返回前沿必须包含已提交合并记录");
    assert_eq!(
        shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::SymbolicAssertion"]
            .as_u64()
            .unwrap_or(0),
        0
    );
}

#[test]
fn deferred_dead_arm_write_after_assertion_still_rejected() {
    if !dead_arm_candidate_child("deferred_dead_arm_write_after_assertion_still_rejected") {
        return;
    }
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let unit = test_name(1920);
    for condition in [input(1)] {
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(6),
            Instr::PrimopBinary(
                Loc::Id(unit),
                primop::optimistic_assert::<B64>,
                condition,
                Exp::String("写出前断言".into()),
                info(),
            ),
            Instr::PrimopVariadic(
                Loc::Id(unit),
                primop::variadic_primops()["platform_write_mem"],
                vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::zeros(64)), Exp::I128(1), Exp::Bits(B64::zeros(8))],
                info(),
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let guard = solver.declare_const(smtlib::Ty::Bool, info());
        let asserted = solver.declare_const(smtlib::Ty::Bool, info());
        frame.vars_mut().insert(test_name(901), UVal::Init(Val::Symbolic(asserted)));
        frame.vars_mut().insert(unit, UVal::Init(Val::Unit));
        let before = solver.trace().to_vec().len();
        let mut limits = ExecutionLimits::default().with_path_merging(true).with_region_loop_analysis(true);
        limits.ordered_events = true;
        let state = TaskState::new().with_execution_limits(limits);
        let queue = Worker::new_lifo();
        let sink = SingleForkSink { queue: &queue };
        let outcome = region_merge::try_region(
            guard,
            3,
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
        )
        .unwrap();
        assert!(matches!(outcome, region_merge::RegionResult::Rejected));
        assert!(frame.region_merge_records().is_empty());
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.trace().to_vec().len(), before, "拒绝必须回滚，不能发布写出");
    }
    assert!(
        shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::StateEffect"]
            .as_u64()
            .unwrap_or(0)
            > 0
    );
}

#[test]
fn deferred_dead_arm_early_return_keeps_later_false_arm_input() {
    if !dead_arm_candidate_child("deferred_dead_arm_early_return_keeps_later_false_arm_input") {
        return;
    }
    let shared = empty_shared_state();
    let program = dead_arm_three_round_program();
    let run = |merge| {
        paths_with_state(
            program.clone(),
            &shared,
            6,
            ExecutionLimits::default().with_path_merging(merge).with_region_loop_analysis(true),
            crate::memory::Memory::new(),
            |_| (),
        )
    };
    let forked = run(false);
    let merged = run(true);
    assert!(forked.iter().all(|p| matches!(p.value, Val::Bool(_) | Val::Symbolic(_))), "枚举返回必须为布尔");
    assert!(merged.iter().all(|p| matches!(p.value, Val::Bool(_) | Val::Symbolic(_))), "候选回退不得留下Unit返回");
    equivalent_paths(&forked, &merged, 6, false);
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let inputs: Vec<_> = (0..6).map(|_| solver.declare_const(smtlib::Ty::Bool, info())).collect();
    // 第0轮匹配并返回；第1轮的死臂不可误删这个输入。
    for (sym, value) in inputs.iter().zip([false, true, false, true, false, false]) {
        solver.assert(smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(*sym)), Box::new(smtlib::Exp::Bool(value))));
    }
    for paths in [&forked, &merged] {
        let conditions = paths.iter().map(|path| import(path, &inputs, &mut solver).0).collect::<Vec<_>>();
        let domain =
            conditions.into_iter().fold(smtlib::Exp::Bool(false), |a, b| smtlib::Exp::Or(Box::new(a), Box::new(b)));
        assert!(solver.check_sat_with(&domain, info()).is_sat().unwrap(), "前轮提前返回必须保留");
    }
    assert_eq!(merged.len(), 1, "必须实际合并后验证完整到达守卫");
}

#[test]
fn deferred_dead_arm_symbolic_obligation_unchanged() {
    if !dead_arm_candidate_child("deferred_dead_arm_symbolic_obligation_unchanged") {
        return;
    }
    std::env::set_var("ISLA_ASSERT_OBLIGATION_CHILD", "1");
    deferred_assert_obligation_keeps_safe_and_rejects_failing_arms();
}

/// 每臂一万步；默认预算无法完成，关闭后必须保留全部输入和返回关系。
#[test]
fn region_merge_configurable_budget_long_region_equivalence() {
    let length = 10_000;
    let mut code = vec![Instr::Jump(input(0), length + 2, info())];
    code.extend((0..length).map(|_| Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info())));
    code.push(Instr::Goto(2 * length + 2));
    code.extend((0..length).map(|_| Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info())));
    code.push(Instr::End);
    let forked = paths(code.clone(), &empty_shared_state(), 1, false);
    for budget in [None, Some(8192), Some(32768), Some(-1)] {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let config = crate::config::ExecutionLimitsConfig {
            path_merge: crate::config::PathMergeConfig {
                enabled: Some(true),
                step_budget: budget,
                ..Default::default()
            },
            ..Default::default()
        };
        let limits = ExecutionLimits::default().with_config(&config, &shared.symtab);
        let merged = paths_with_state(code.clone(), &shared, 1, limits, crate::memory::Memory::new(), |_| ());
        let enough = matches!(budget, None | Some(-1 | 32768));
        assert_eq!(merged.len(), if enough { 1 } else { 2 }, "budget={budget:?}");
        let report = shared.execution_stats.merge_json();
        assert_eq!(
            report["failure_reasons"]["SpeculativeRejectReason::StepBudget"].as_u64().unwrap_or(0),
            if enough { 0 } else { 1 }
        );
        assert_eq!(report["successes"].as_u64().unwrap(), if enough { 1 } else { 0 });
        if enough {
            assert!(!merged[0].records.is_empty());
        }
        equivalent_paths(&forked, &merged, 1, true);
    }
}

// T1–T5 在独立进程中比较未配置、显式关闭和开启，配置直接通过 RegionOptions 安装。
fn lazy_scope_child(test: &str) -> Option<bool> {
    const CHILD: &str = "ISLA_LAZY_SCOPE_TEST_CHILD";
    if let Ok(mode) = std::env::var(CHILD) {
        let mut options = crate::config::RegionOptions { defer_exit_check: true, ..Default::default() };
        match mode.as_str() {
            "default" => (),
            "false" => options.lazy_z3_scope = false,
            "true" => options.lazy_z3_scope = true,
            _ => panic!("未知测试配置"),
        }
        options.configure();
        return Some(options.lazy_z3_scope);
    }
    for mode in ["default", "false", "true"] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("executor::tests::region_merge_tests::{test}"), "--nocapture"])
            .env(CHILD, mode)
            .env("ISLA_DEAD_ARM_TEST_CHILD", "1")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "模式{mode}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    None
}

#[test]
fn lazy_scope_t1_loop_match_equivalence() {
    if lazy_scope_child("lazy_scope_t1_loop_match_equivalence").is_none() {
        return;
    }
    deferred_dead_arm_three_rounds_equivalent();
}

#[test]
fn lazy_scope_t2_early_return_full_guard() {
    if lazy_scope_child("lazy_scope_t2_early_return_full_guard").is_none() {
        return;
    }
    deferred_dead_arm_early_return_keeps_later_false_arm_input();
}

#[test]
fn lazy_scope_t3_query_exit_materialization() {
    let Some(lazy) = lazy_scope_child("lazy_scope_t3_query_exit_materialization") else {
        return;
    };
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let a = solver.declare_const(smtlib::Ty::Bool, info());
    let b = solver.declare_const(smtlib::Ty::Bool, info());
    let root = solver.start_transaction();
    solver.with_deferred_region_queries(|solver| {
        solver.start_transaction_with_guard(Some(Formula::Var(a)));
        assert_eq!(
            solver.probe_transaction_snapshot()["native_condition_scopes"],
            usize::from(!lazy),
            "延迟路径不应创建 native scope"
        );
        solver.assert(Formula::Var(b));
        assert_eq!(
            solver.check_sat(info()),
            crate::smt::SmtResult::Unproven(crate::error::SmtError::DeferredQuery {
                source_loc: info(),
                purpose: "model_or_general"
            }),
            "defer 必需查询仍拒绝"
        );
    });
    // 离开 defer，臂仍活跃：差异检查必须同时看到创建时的 a 与缓冲的 b。
    let expected = Formula::And(Box::new(Formula::Var(a)), Box::new(Formula::Var(b)));
    assert_eq!(solver.check_sat_with(&Formula::Not(Box::new(expected)), info()), crate::smt::SmtResult::Unsat);
    solver.commit_transaction();
    // 臂提交后只约束 a→b，不得遗留无条件 a。
    let outside = Formula::And(
        Box::new(Formula::Not(Box::new(Formula::Var(a)))),
        Box::new(Formula::Not(Box::new(Formula::Var(b)))),
    );
    assert_eq!(solver.check_sat_with(&outside, info()), crate::smt::SmtResult::Sat);
    solver.rollback_transaction(root);
    assert_eq!(solver.transaction_depth(), 0);
}

#[test]
fn lazy_scope_t4_effect_and_obligation_unchanged() {
    if lazy_scope_child("lazy_scope_t4_effect_and_obligation_unchanged").is_none() {
        return;
    }
    deferred_dead_arm_write_after_assertion_still_rejected();
    deferred_dead_arm_symbolic_obligation_unchanged();
}

#[test]
fn lazy_scope_t5_native_pairing_and_guard_binding() {
    let Some(lazy) = lazy_scope_child("lazy_scope_t5_native_pairing_and_guard_binding") else {
        return;
    };
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let a = solver.declare_const(smtlib::Ty::Bool, info());
    let root = solver.start_transaction();
    let native = solver.start_transaction_with_guard(Some(Formula::Var(a)));
    assert_eq!(
        solver.probe_transaction_snapshot()["native_condition_scopes"],
        1,
        "即使 lazy 开启，defer 外仍创建 native scope"
    );
    solver.with_deferred_region_queries(|solver| {
        // 创建时是 native，关闭时在 defer 内，仍须 pop。
        solver.rollback_transaction(native);
        solver.with_transaction_condition(&Formula::Var(a), |solver| {
            let arm = solver.start_transaction_with_guard(Some(Formula::Var(a)));
            solver.add(smtlib::Def::DefineConst(a, Formula::Bool(false)));
            solver.rollback_transaction(arm);
            assert_eq!(solver.probe_transaction_snapshot()["native_condition_scopes"], usize::from(!lazy));
        });
    });
    // 内层改绑回滚后，原始 a 两值都可达。
    assert_eq!(solver.check_sat_with(&Formula::Var(a), info()), crate::smt::SmtResult::Sat);
    assert_eq!(solver.check_sat_with(&Formula::Not(Box::new(Formula::Var(a))), info()), crate::smt::SmtResult::Sat);
    let arm = solver.with_deferred_region_queries(|solver| {
        let arm = solver.start_transaction_with_guard(Some(Formula::Var(a)));
        solver.add(smtlib::Def::DefineConst(a, Formula::Bool(false)));
        arm
    });
    assert_eq!(solver.check_sat(info()), crate::smt::SmtResult::Sat, "延迟 guard 须保持创建时绑定");
    solver.rollback_transaction(arm);
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        solver.with_deferred_region_queries(|solver| {
            solver.with_transaction_condition(&Formula::Var(a), |solver| {
                solver.start_transaction_with_guard(Some(Formula::Var(a)));
                panic!("验证嵌套 scope 的异常清理");
            });
        })
    }));
    assert!(caught.is_err());
    assert_eq!(solver.transaction_depth(), 1);
    solver.rollback_transaction(root);
    assert_eq!(solver.check_sat_with(&Formula::Not(Box::new(Formula::Var(a))), info()), crate::smt::SmtResult::Sat);
}

#[path = "flat_region_merge_tests.rs"]
mod flat_region_merge_tests;
#[test]
fn region_util_default_step_budget_is_unlimited() {
    assert_eq!(TaskState::<B64>::new().region_step_budget(), None);
    assert_eq!(ExecutionLimits::default().region_step_budget, None);
    let mut config = crate::config::ExecutionLimitsConfig::default();
    config.path_merge.step_budget = Some(8192);
    assert_eq!(ExecutionLimits::default().with_config(&config, &Symtab::new()).region_step_budget, Some(8192));
}

#[test]
fn region_util_depth_above_sixteen_keeps_all_input_behavior() {
    const CHILD: &str = "REGION_UTIL_DEPTH_TEST_CHILD";
    let Ok(mode) = std::env::var(CHILD) else {
        for mode in ["default", "16", "32", "64", "-1"] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "executor::tests::region_merge_tests::region_util_depth_above_sixteen_keeps_all_input_behavior",
                    "--nocapture",
                ])
                .env(CHILD, mode)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{mode}: {}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        return;
    };
    run_deep_region_test(move || check_region_util_depth(mode));
}

fn check_region_util_depth(mode: String) {
    let mut options = crate::config::RegionOptions::default();
    if mode != "default" {
        options.max_merge_depth = Some(mode.parse().unwrap());
    }
    options.configure();
    fn emit(level: u32, code: &mut Vec<Instr<Name, B64>>) {
        let branch = code.len();
        code.push(Instr::Jump(input(level), 0, info()));
        if level < 39 {
            emit(level + 1, code);
        } else {
            code.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()));
        }
        let end = code.len();
        code.push(Instr::Goto(0));
        let taken = code.len();
        code.push(Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()));
        code[branch] = Instr::Jump(input(level), taken, info());
        code[end] = Instr::Goto(code.len());
    }
    let mut code = Vec::new();
    emit(0, &mut code);
    code.push(Instr::End);
    let shared = empty_shared_state();
    let forked = paths(code.clone(), &shared, 40, false);
    let merged = paths(code, &shared, 40, true);
    equivalent_paths(&forked, &merged, 40, true);
    assert_eq!(forked.len(), 41);
    let depth = merged.iter().flat_map(|p| p.records.iter()).map(|r| r.depth).max().unwrap();
    eprintln!("模式={mode} 普通路径={} 合并路径={} 最大深度={depth}", forked.len(), merged.len());
    // 达到深度上限时，父区域仍可保留前缀并汇合所有输入。
    assert_eq!(merged.len(), 1);
    assert_eq!(depth, options.merge_depth_limit().unwrap_or(40).min(40));
}

#[test]
fn no_smt_stage1_synthetic_jump_keeps_full_guards() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for skip in [false, true] {
        let mut cfg = Config::new();
        cfg.solver_options.skip_branch_checks = skip;
        let context = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        solver.assert(smtlib::Exp::Var(condition));
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]);
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
        let state = TaskState::new();
        let shared = empty_shared_state();
        let queue = Worker::new_lifo();
        assert!(matches!(
            run_loop(
                0,
                TaskId::fresh(),
                &mut Fraction::one(),
                PathTimeout::unlimited(),
                None,
                &SingleForkSink { queue: &queue },
                &mut frame,
                &state,
                &shared,
                &mut solver
            ),
            Ok(Run::Finished(_))
        ));
        assert_eq!(queue.is_empty(), !skip);
        if skip {
            let child = queue.pop().unwrap();
            let Some((Def::Assert(guard), _)) = child.fork_cond else { panic!("候选必须保留分叉守卫") };
            let verification = Context::new(Config::new());
            let mut replay = Solver::from_checkpoint(&verification, child.checkpoint);
            replay.assert(guard);
            assert_eq!(replay.check_sat(info()), SmtResult::Unsat);
            // 子任务是未剪枝的不可行臂；完整前态和负守卫必须留下矛盾。
            assert_eq!(solver.check_sat(info()), SmtResult::Sat);
        }
    }
}

#[test]
fn no_smt_candidate_merge_does_not_check_assertion_or_exit() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut cfg = Config::new();
    cfg.solver_options.no_smt = true;
    let context = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    assert!(matches!(
        run_loop(
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &SingleForkSink { queue: &queue },
            &mut frame,
            &state,
            &shared,
            &mut solver
        ),
        Ok(Run::Finished(_))
    ));
    assert_eq!(crate::smt::path_smt_stats().calls, 0);
    assert!(queue.is_empty());
    assert!(!frame.region_merge_records().is_empty());
    assert!(!solver.has_stashed_model());
}

/// 部分提交开关的缺省回归基线：根出口认证失败仍须整根回滚。
/// 后续仅在显式开启开关的独立夹具中改为检查 Separate 发布的前沿。
#[test]
fn partial_commit_default_keeps_root_exit_rollback() {
    if !dead_arm_candidate_child("partial_commit_default_keeps_root_exit_rollback") {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.skip_branch_checks = true;
    config.solver_options.skip_bool_proofs = true;
    let context = Context::new(config);
    let mut solver = Solver::<B64>::new(&context);
    let condition = solver.declare_const(smtlib::Ty::Bool, info());
    solver.assert(smtlib::Exp::Bool(false));
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ]);
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
    let original_vars = frame.vars().clone();
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let queue = Worker::new_lifo();
    let result = region_merge::try_region(
        condition,
        3,
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &shared,
        &mut solver,
        info(),
    );
    assert!(matches!(result, Ok(region_merge::RegionResult::Rejected)), "必须拒绝推演");
    assert_eq!(
        shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::ExitUnsat"].as_u64(),
        Some(1),
        "必须在不可满足出口处拒绝：{}",
        shared.execution_stats.merge_json()
    );
    assert_eq!(frame.pc, 0, "拒绝后必须恢复入口执行位置");
    assert_eq!(frame.vars().len(), original_vars.len(), "拒绝后不能留下推演绑定");
    for (name, value) in &original_vars {
        if let UVal::Init(value) = value {
            assert!(
                matches!(frame.vars().get(name), Some(UVal::Init(actual)) if actual == value),
                "拒绝后不能留下已回滚定义的新符号"
            );
        }
    }
    assert!(frame.region_merge_records().is_empty());
    assert_eq!(solver.transaction_depth(), 0);
    // 普通执行接续仍须保留原始输入声明，不能因推演污染而缺声明。
    let resumed = run_loop(
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &shared,
        &mut solver,
    );
    assert!(
        matches!(resumed, Ok(Run::Finished(_)) | Err(ExecError::AssertionFailure(..))),
        "普通执行只能正常结束或命中原断言"
    );
}

#[path = "region_engine_tests.rs"]
mod region_engine_tests;

// 固定整改前的出口处理：相同IR在两种模式都合并，只有普通模式查询并取得认证。
#[test]
fn unify_characterization_region_exit_in_both_modes() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut cfg = Config::new();
        cfg.solver_options.no_smt = no_smt;
        let context = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]);
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
        let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
        let shared = empty_shared_state();
        let queue = Worker::new_lifo();
        crate::smt::reset_path_smt_stats();
        assert!(matches!(
            run_loop(
                0,
                TaskId::fresh(),
                &mut Fraction::one(),
                PathTimeout::unlimited(),
                None,
                &SingleForkSink { queue: &queue },
                &mut frame,
                &state,
                &shared,
                &mut solver
            ),
            Ok(Run::Finished(_))
        ));
        assert!(queue.is_empty());
        assert!(!frame.region_merge_records().is_empty());
        assert_eq!(crate::smt::path_smt_stats().calls == 0, no_smt);
        assert_eq!(solver.has_stashed_model(), !no_smt);
    }
}

#[path = "prune_constant_branch_tests.rs"]
mod prune_constant_branch_tests;
// 子进程只通过测试名称选择模式，不引入运行时环境变量。
#[test]
fn arm_error_leaf_modes() {
    for mode in [
        "normal",
        "immediate_live",
        "pmp_live",
        "deferred_dead",
        "deferred_live",
        "nosmt",
        "flat",
        "disabled",
        "structural_dead",
        "rollback",
    ] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                &format!("executor::tests::region_merge_tests::arm_error_leaf_{mode}_child"),
                "--ignored",
                "--nocapture",
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{mode}: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
#[test]
fn arm_error_leaf_batches_check_each_full_guard_and_release_native_state() {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "executor::tests::region_merge_tests::arm_error_leaf_batch_child",
            "--ignored",
            "--nocapture",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
}

#[test]
#[ignore]
fn arm_error_leaf_batch_child() {
    crate::smt::configure_tastic(crate::smt::Tactic::Default);
    crate::config::RegionOptions { arm_error_batch_size: 2.try_into().unwrap(), ..Default::default() }.configure();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let loc = info();
    let input = solver.declare_const(smtlib::Ty::Bool, loc);
    // 兄弟叶共享已冻结的类型和定义，再用自己的断言与同编号守卫覆盖后缀。
    for _ in 0..128 {
        solver.define_const(smtlib::Exp::Var(input), loc);
    }
    let mut work = (0, 0);
    let entry = checkpoint(&mut solver);
    let solvers_before = crate::smt::REPLAY_SOLVERS.get();
    let mut queries = solver.arm_error_queries(4).unwrap();
    work.0 += crate::smt::REPLAY_SOLVERS.get() - solvers_before;
    for (index, (prefix, condition, expected)) in [
        (true, true, SmtResult::Sat),
        (false, false, SmtResult::Sat),
        (false, true, SmtResult::Unsat),
        (true, true, SmtResult::Sat),
    ]
    .into_iter()
    .enumerate()
    {
        let polarity = |positive| {
            if positive {
                smtlib::Exp::Var(input)
            } else {
                smtlib::Exp::Not(Box::new(smtlib::Exp::Var(input)))
            }
        };
        let mut failed = Solver::from_checkpoint(&ctx, entry.clone());
        failed.assert(polarity(prefix));
        let guard = failed.define_const(polarity(condition), loc);
        let failed_at = checkpoint(&mut failed);
        let before = (crate::smt::REPLAY_SOLVERS.get(), crate::smt::REPLAY_SMT_EVENTS.get());
        let checked = solver.check_arm_error(guard, &failed_at, loc, Some(&mut queries));
        work.0 += crate::smt::REPLAY_SOLVERS.get() - before.0;
        work.1 += crate::smt::REPLAY_SMT_EVENTS.get() - before.1;
        assert_eq!(checked, Some(expected));
        if index % 2 == 0 {
            assert!(queries.used_for_last_check(), "错误叶应在批次求解器中检查");
        }
        assert_eq!(checked, solver.check_arm_error(guard, &failed_at, loc, None));
        assert_eq!(queries.batch_released(), index % 2 == 1, "批满后应立即释放原生求解器");
    }
    assert_eq!(work, (1, 129 + 4 * 2), "认证求解器和 SMT 回放事件计数");
    for batch in [None, Some(&mut queries)] {
        crate::smt::test_queries::with_results([Some(z3_sys::Z3_L_UNDEF)], || {
            assert!(solver.check_arm_error(input, &entry, loc, batch).unwrap().is_unknown());
        });
    }
}

fn arm_error_leaf_fixture(mode: &str) {
    crate::config::RegionOptions {
        arm_error_leaf: mode != "disabled",
        defer_exit_check: mode.starts_with("deferred"),
        no_smt: mode == "nosmt",
        ..Default::default()
    }
    .configure();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.no_smt = ["nosmt", "flat", "structural_dead", "rollback"].contains(&mode);
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let pmpcfg = (mode == "pmp_live").then(|| solver.declare_bitvector(8, info()));
    let condition = if let Some(pmpcfg) = pmpcfg {
        use smtlib::Exp::{Eq, Extract, Not, Var};
        let matches_mode =
            |value| Eq(Box::new(Extract(4, 3, Box::new(Var(pmpcfg)))), Box::new(smtlib::bits64(value, 2)));
        // 排除 TOR，保留在 G >= 1 时触发模型断言的 NA4 具体值。
        solver.assert(Not(Box::new(matches_mode(1))));
        solver.define_const(matches_mode(2), info())
    } else if mode == "structural_dead" {
        solver.define_const(smtlib::Exp::Bool(false), info())
    } else {
        solver.declare_const(smtlib::Ty::Bool, info())
    };
    if !["immediate_live", "pmp_live", "deferred_live", "nosmt", "flat"].contains(&mode) {
        solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Var(condition))));
    }
    let read = |address| {
        Instr::PrimopVariadic(
            Loc::Id(test_name(999)),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(address, 64)), Exp::I128(1)],
            info(),
        )
    };
    let mut frame = make_frame(vec![
        Instr::Jump(input(0), 4, info()),
        read(0x1000),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        read(0x1008),
        if pmpcfg.is_some() {
            Instr::Exit(ExitCause::AssertionFailure, info())
        } else {
            Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), info())
        },
        Instr::Goto(7),
        Instr::End,
    ]);
    frame.memory_mut().add_symbolic_region(0x1000..0x1010);
    frame.vars_mut().insert(test_name(999), UVal::Uninit(&Ty::Bits(8)));
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
    if mode == "rollback" {
        // 先缓冲 then 的失败叶子，再由 else 的未实现调用触发整体拒绝。
        // 使用已分类的真实原语构成错误，拒绝用运行时控制信号直接传给白名单。
        let mut instrs = frame.instrs.to_vec();
        instrs[1] = Instr::Copy(Loc::Id(RETURN), Exp::Id(test_name(7777)), info());
        frame.instrs = Box::leak(instrs.into_boxed_slice());
    }
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    if mode == "flat" {
        limits.merge_strategy = crate::config::MergeStrategy::Flat;
    }
    let state = TaskState::new().with_execution_limits(limits);
    let queue = Worker::new_lifo();
    let sink = SingleForkSink { queue: &queue };
    let stats_sink = stats::StatsForkSink { inner: &sink, stats: &shared.execution_stats };
    let result = region_merge::try_region(
        condition,
        4,
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &stats_sink,
        &mut frame,
        &state,
        &shared,
        &mut solver,
        info(),
    )
    .unwrap();
    if ["immediate_live", "pmp_live", "deferred_live", "nosmt", "flat"].contains(&mode) {
        assert!(matches!(result, region_merge::RegionResult::Merged));
        let leaf = queue.pop().expect("可达失败必须保留为独立错误叶");

        assert!(matches!(leaf.fork_cond, Some((_, Event::Fork(_, _, 0, _)))), "失败前沿须走真实分叉提交接口");
        let error_frame = unfreeze_frame(&leaf.frame);
        if pmpcfg.is_some() {
            assert!(matches!(error_frame.arm_error(), Some(ExecError::AssertionFailure(..))));
        } else {
            assert!(matches!(error_frame.arm_error(), Some(ExecError::Type(..))));
        }
        assert_eq!(error_frame.arm_error_certified(), matches!(mode, "immediate_live" | "pmp_live" | "deferred_live"));
        assert_ne!(error_frame.path_signature(), frame.path_signature(), "失败与正常前沿签名不可相同");
        let checked_context = Context::new(Config::new());
        let mut replay = Solver::from_checkpoint(&checked_context, leaf.checkpoint);
        let addresses = |solver: &Solver<B64>| {
            solver
                .trace()
                .to_vec()
                .iter()
                .filter_map(|event| match event {
                    Event::ReadMem { address: Val::Bits(address), .. } => Some(address.lower_u64()),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(addresses(&solver), [0x1000]);
        assert_eq!(addresses(&replay), [0x1008]);
        // 独立快照不应被正常域的 !condition 排除。
        assert!(replay.check_sat(info()).is_sat().unwrap());
        if let Some(pmpcfg) = pmpcfg {
            let na4_config = smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(pmpcfg)), Box::new(smtlib::bits64(0x10, 8)));
            assert!(replay.check_sat_with(&na4_config, info()).is_sat().unwrap());
        }
        assert!(replay
            .check_sat_with(&smtlib::Exp::Not(Box::new(smtlib::Exp::Var(condition))), info())
            .is_unsat()
            .unwrap());
        assert!(queue.is_empty());
    } else if ["normal", "deferred_dead", "structural_dead"].contains(&mode) {
        assert!(matches!(result, region_merge::RegionResult::Merged), "不可行错误臂应在出口丢弃");
        assert!(queue.is_empty());
    } else {
        assert!(matches!(result, region_merge::RegionResult::Rejected), "关闭错误叶或整次事务拒绝时不交付缓冲错误");
        assert!(queue.is_empty());
        assert_eq!(frame.pc, 0);
    }
}
#[test]
#[ignore]
fn arm_error_leaf_normal_child() {
    arm_error_leaf_fixture("normal")
}
#[test]
#[ignore]
fn arm_error_leaf_immediate_live_child() {
    arm_error_leaf_fixture("immediate_live")
}

#[test]
#[ignore]
fn arm_error_leaf_pmp_live_child() {
    arm_error_leaf_fixture("pmp_live")
}

#[test]
#[ignore]
fn arm_error_leaf_deferred_dead_child() {
    arm_error_leaf_fixture("deferred_dead")
}
#[test]
#[ignore]
fn arm_error_leaf_deferred_live_child() {
    arm_error_leaf_fixture("deferred_live")
}
#[test]
#[ignore]
fn arm_error_leaf_nosmt_child() {
    arm_error_leaf_fixture("nosmt")
}
#[test]
#[ignore]
fn arm_error_leaf_disabled_child() {
    arm_error_leaf_fixture("disabled")
}

#[test]
#[ignore]
fn arm_error_leaf_structural_dead_child() {
    arm_error_leaf_fixture("structural_dead")
}

#[test]
#[ignore]
fn arm_error_leaf_rollback_child() {
    arm_error_leaf_fixture("rollback")
}

#[test]
#[ignore]
fn arm_error_leaf_flat_child() {
    arm_error_leaf_fixture("flat")
}

#[path = "region_concrete_values_tests.rs"]
mod region_concrete_values_tests;
#[path = "region_consumer_tests.rs"]
mod region_consumer_tests;

#[test]
fn region_merge_checks_callee_state_effect_when_reached() {
    use crate::config::ExecutionLimitsConfig;

    let mut shared = empty_shared_state();
    let library = ExecutionLimits::default();
    assert!(!library.path_merging);
    assert!(library.defer_call_effect_checks);
    let defaults = ExecutionLimitsConfig::default();
    for config in [None, Some(&defaults)] {
        let limits = ExecutionLimits::for_symbolic_dag(config, &shared.symtab);
        assert!(limits.path_merging && limits.defer_call_effect_checks);
    }
    let callee = helper(&mut shared);
    let (params, ty, body) = shared.functions.get_mut(&callee).unwrap();
    let argument = params[0].0;
    let print = primop::unary_primops()["print"];
    let action = Instr::PrimopUnary(Loc::Id(RETURN), print, Exp::String("不应输出".into()), info());
    *body = Box::leak(
        vec![
            Instr::Jump(Exp::Id(argument), 2, info()),
            Instr::Goto(3),
            action.clone(),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    let (params, ty) = (params.clone(), *ty);
    let wrapper = shared.symtab.intern("zregion_effect_wrapper");
    let wrapper_body = Box::leak(
        vec![Instr::Call(Loc::Id(RETURN), false, callee, vec![Exp::Id(argument)], info()), Instr::End]
            .into_boxed_slice(),
    );
    shared.functions.insert(wrapper, (params, ty, wrapper_body));

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for strategy in ["recursive", "flat"] {
        for no_smt in [false, true] {
            for (option, effect, merge) in [
                ("defer_call_effect_checks = false", Some(false), false),
                ("", Some(false), true),
                ("defer_call_effect_checks = true", Some(true), false),
                ("defer_call_effect_checks = true", None, false),
            ] {
                let toml = format!("[path_merge]\nstrategy = \"{strategy}\"\n{option}");
                let config: ExecutionLimitsConfig = toml::from_str(&toml).unwrap();
                let limits = ExecutionLimits::default().with_config(&config, &shared.symtab);
                let handler = ExecutionLimitHandler::new(&limits);
                let mut solver_config = Config::new();
                solver_config.solver_options.no_smt = no_smt;
                let context = Context::new(solver_config);
                let mut solver = Solver::new(&context);
                let condition = solver.declare_const(smtlib::Ty::Bool, info());
                let mut frame = make_frame(vec![
                    Instr::Jump(input(0), 3, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                    Instr::Goto(4),
                    effect.map_or_else(
                        || action.clone(),
                        |reaches| Instr::Call(Loc::Id(RETURN), false, wrapper, vec![Exp::Bool(reaches)], info()),
                    ),
                    Instr::End,
                ]);
                let result =
                    merge_region_for_test(condition, 3, &mut frame, &shared, &mut solver, info(), Some(&handler), None)
                        .unwrap();
                assert_eq!(result, merge.then_some(4), "{strategy} no_smt={no_smt} {option} effect={effect:?}");
                if !merge {
                    assert!(frame.region_merge_records().is_empty());
                    assert_eq!(frame.pc, 0, "原推演回滚到分支入口");
                }
            }
        }
    }
}

#[path = "region_union_width_tests.rs"]
mod region_union_width_tests;

#[path = "region_prefix_commit_tests.rs"]
mod region_prefix_commit_tests;

// 错误臂保留完整后态和写入顺序，先认证其可达性才能展开写日志。
#[test]
fn overlay_error_snapshot_only_publishes_reachable_writes() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::overlay_error_snapshot_only_publishes_reachable_writes"))
    {
        return;
    }
    crate::config::RegionOptions { arm_error_leaf: true, defer_exit_check: true, ..Default::default() }.configure();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    for live in [false, true] {
        let mut solver = Solver::<B64>::new(&ctx);
        solver.cycle_count();
        let branch = solver.declare_const(smtlib::Ty::Bool, info());
        let index = solver.declare_const(smtlib::Ty::BitVec(64), info());
        solver.assert(smtlib::Exp::Bvult(Box::new(smtlib::Exp::Var(index)), Box::new(smtlib::bits64(4, 64))));
        if !live {
            solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Var(branch))));
        }
        let mut shared = empty_shared_state();
        let reg = shared.symtab.intern("zoverlayErrorReg");
        shared.registers.insert(reg, Ty::Vector(Box::new(Ty::Bool)));
        let values = test_name(1501);
        let mut frame = make_frame(vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(6),
            Instr::Copy(Loc::Id(reg), Exp::Id(values), info()),
            Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), info()),
            Instr::Goto(6),
            Instr::End,
        ]);
        let base = Val::Vector(vec![Val::Bool(false); 4]);
        let updated = primop::vector_update(
            vec![base.clone(), Val::Symbolic(index), Val::Bool(true)],
            &mut solver,
            &mut frame,
            info(),
        )
        .unwrap();
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(branch)));
        frame.vars_mut().insert(values, UVal::Init(updated));
        frame.regs_mut().insert(reg, false, UVal::Init(base));
        let limits = ExecutionLimits::default().with_path_merging(true).with_region_global_state(true);
        let state = TaskState::new().with_execution_limits(limits);
        let queue = Worker::new_lifo();
        crate::register::EXPANDED_REGISTER_WRITES.set(0);
        let result = region_merge::try_region(
            branch,
            3,
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &SingleForkSink { queue: &queue },
            &mut frame,
            &state,
            &shared,
            &mut solver,
            info(),
        )
        .unwrap();
        assert!(matches!(result, region_merge::RegionResult::Merged));
        assert_eq!(crate::register::EXPANDED_REGISTER_WRITES.get(), usize::from(live));
        if live {
            let task = queue.pop().expect("可达错误叶必须提交");
            let val = unfreeze_frame(&task.frame).regs().get_last_if_initialized(reg).unwrap().clone();
            let Val::Vector(ref slots) = val else { panic!("已发布寄存器必须使用普通向量") };
            let trace = task.checkpoint.trace().as_ref().unwrap().to_vec();
            let writes: Vec<_> = trace
                .iter()
                .filter_map(|ev| match ev {
                    Event::WriteReg(id, _, v) if *id == reg => Some(v),
                    _ => None,
                })
                .collect();
            assert_eq!(writes, vec![&val]);
            let mut restored = Solver::from_checkpoint(&ctx, task.checkpoint);
            assert_eq!(restored.get_cycle_count(), 1, "重新发布错误叶须保留入口周期");
            for (i, slot) in slots.iter().enumerate() {
                let expected =
                    smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(index)), Box::new(smtlib::bits64(i as u64, 64)));
                let diff = smtlib::Exp::Neq(Box::new(smt_value(slot, info()).unwrap()), Box::new(expected));
                assert!(restored.check_sat_with(&diff, info()).is_unsat().unwrap());
            }
        }
        assert!(queue.is_empty());
    }
}

#[test]
fn zero_announcement_after_join_preserves_members() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::zero_announcement_after_join_preserves_members")) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, partial_commit_prefix: true, ..Default::default() }
        .configure();
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    run_deep_region_test(|| {
        let shared = empty_shared_state();
        let first = test_name(2723);
        let opcode = test_name(2724);
        let result = test_name(2725);
        // 从 0 进入区域侧出口，从 3 开始则首个菱形在公告之前已到顶层出口。
        for (start, assert_after) in [(0, false), (0, true), (3, false), (3, true)] {
            for mode in [0, 1, 2] {
                let program = vec![
                    Instr::Jump(input(0), 3, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                    Instr::Goto(13),
                    Instr::Jump(input(1), 6, info()),
                    Instr::Copy(Loc::Id(first), Exp::Bool(false), info()),
                    Instr::Goto(7),
                    Instr::Copy(Loc::Id(first), Exp::Bool(true), info()),
                    Instr::Jump(input(2), 10, info()),
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(first), info()),
                    Instr::Goto(13),
                    Instr::Call(Loc::Id(result), false, INSTR_ANNOUNCE, vec![Exp::Id(opcode)], info()),
                    if assert_after {
                        Instr::PrimopBinary(
                            Loc::Id(result),
                            primop::pessimistic_assert::<B64>,
                            Exp::Id(first),
                            Exp::String("first".into()),
                            info(),
                        )
                    } else {
                        Instr::Copy(Loc::Id(result), Exp::Unit, info())
                    },
                    Instr::Copy(Loc::Id(RETURN), Exp::Id(first), info()),
                    Instr::End,
                ];
                let context = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&context);
                let mut frame = make_frame(program);
                frame.function_name = TOP_LEVEL_LET;
                frame.pc = start;
                let inputs = [0, 1, 2].map(|index| {
                    let sym = solver.declare_const(smtlib::Ty::Bool, info());
                    frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(sym)));
                    sym
                });
                frame.vars_mut().insert(first, UVal::Init(Val::Bool(false)));
                let code = solver.declare_bitvector(1, info());
                frame.vars_mut().insert(opcode, UVal::Init(Val::Symbolic(code)));
                frame.vars_mut().insert(result, UVal::Init(Val::Unit));
                let mut limits = ExecutionLimits::default().with_path_merging(mode != 0);
                limits.merge_strategy = if mode == 2 {
                    crate::config::MergeStrategy::Flat
                } else {
                    crate::config::MergeStrategy::Recursive
                };
                let task = TaskState::new().with_execution_limits(limits).with_zero_announce_exit(true);
                let collected = Mutex::new((Vec::new(), vec![Vec::new(); 16]));
                start_single(
                    frame.task_with_checkpoint(TaskId::fresh(), &task, checkpoint(&mut solver)),
                    &shared,
                    &collected,
                    &move |_, _, r, _, mut solver, collected| {
                        let (kind, value) = match r {
                            Ok((Run::Finished(v), _)) => ("normal", Some(v)),
                            Ok((Run::Exit, _)) => ("zero", None),
                            Ok((Run::Dead, _)) => ("dead", None),
                            Err((ExecError::AssertionFailure(..), _)) => ("assert", None),
                            _ => panic!("意外结果"),
                        };
                        let mut rows = collected.lock().unwrap();
                        rows.0.push(kind);
                        for (mask, out) in rows.1.iter_mut().enumerate() {
                            let mut guard = Formula::Eq(
                                Box::new(Formula::Var(code)),
                                Box::new(crate::primop_util::smt_sbits(B64::new(((mask >> 3) & 1) as u64, 1))),
                            );
                            for (i, symbol) in inputs.into_iter().enumerate() {
                                let val = Formula::Var(symbol);
                                let bit = if mask & (1 << i) != 0 { val } else { Formula::Not(Box::new(val)) };
                                guard = Formula::And(Box::new(guard), Box::new(bit));
                            }
                            if solver.check_sat_with(&guard, info()) == SmtResult::Sat {
                                if let Some(v) = &value {
                                    assert_eq!(
                                        Model::new(&solver).get_val(v).unwrap(),
                                        Val::Bool((start == 3 || mask & 1 != 0) && mask & 2 != 0)
                                    );
                                }
                                out.push(kind);
                            }
                        }
                    },
                );
                let (calls, outcomes) = collected.into_inner().unwrap();
                for (mask, kinds) in outcomes.iter().enumerate() {
                    let announced = (start == 3 || mask & 1 != 0) && mask & 4 != 0;
                    let expected = if announced && mask & 8 == 0 {
                        "zero"
                    } else if assert_after && announced && mask & 2 == 0 {
                        "assert"
                    } else {
                        "normal"
                    };
                    assert_eq!(kinds, &[expected], "mode={mode}, mask={mask}, assert_after={assert_after}");
                }
                assert_eq!(
                    calls.iter().filter(|kind| **kind == "zero").count(),
                    2,
                    "每个原成员的零编码各有一次退出回调，mode={mode}"
                );
            }
        }
    });
}

#[test]
fn early_return_does_not_duplicate_shared_continuation() {
    run_deep_region_test(|| {
        let shared = empty_shared_state();
        let visits = Arc::new(AtomicUsize::new(0));
        let count = visits.clone();
        let program = vec![
            Instr::Jump(input(0), 2, info()),
            Instr::Goto(4),
            Instr::Jump(input(1), 6, info()),
            Instr::Goto(4),
            Instr::PrimopReset(
                Loc::Id(RETURN),
                Arc::new(move |_, _, _| {
                    count.fetch_add(1, Ordering::Relaxed);
                    Ok(Val::Bool(true))
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            Instr::Goto(7),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::End,
        ];
        let ordinary = paths(program.clone(), &shared, 2, false);
        assert_eq!(visits.swap(0, Ordering::Relaxed), 2);
        let merged = paths(program, &shared, 2, true);
        assert_eq!(equivalent_paths(&ordinary, &merged, 2, true), (3, 1));
        assert_eq!(visits.load(Ordering::Relaxed), 1, "普通延续只需要执行一次");
        let trace = merged[0].checkpoint.trace().as_ref().unwrap();
        assert!(trace.events_with_guards_rev().any(|(event, _)| matches!(
            event, Event::Smt(smtlib::Def::Assert(smtlib::Exp::Eq(a, _)), _, _) if matches!(a.as_ref(), smtlib::Exp::Var(_))
        )), "继续帧和提前返回的成员应通过等式共享完整的到达条件");
        assert!(merged[0].records.iter().any(|record| record.join == crate::ir::regions::RegionPoint::Instruction(4)));
    });
}

#[test]
fn pessimistic_assertion_after_standard_root_join_uses_original_paths() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::pessimistic_assertion_after_standard_root_join_uses_original_paths"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    let shared = empty_shared_state();
    let selected = test_name(2721);
    let checked = test_name(2722);
    let program = vec![
        Instr::Decl(selected, Ty::Bool, info()),
        Instr::Decl(checked, Ty::Unit, info()),
        Instr::Jump(input(0), 5, info()),
        Instr::Copy(Loc::Id(selected), Exp::Bool(false), info()),
        Instr::Goto(6),
        Instr::Copy(Loc::Id(selected), Exp::Bool(true), info()),
        Instr::PrimopBinary(
            Loc::Id(checked),
            primop::pessimistic_assert::<B64>,
            Exp::Id(selected),
            Exp::String("必须保留原路径的成功结果".into()),
            info(),
        ),
        Instr::Copy(Loc::Id(RETURN), Exp::Id(selected), info()),
        Instr::End,
    ];
    let ordinary = paths(program.clone(), &shared, 1, false);
    let merged = paths(program, &shared, 1, true);
    assert_eq!(equivalent_paths(&ordinary, &merged, 1, false), (1, 1));
}

#[test]
fn shared_continuation_returns_a_single_native_scalar_binding() {
    run_deep_region_test(|| {
        let shared = empty_shared_state();
        let byte = |x| Exp::Bits(B64::new(x, 8));
        let program = vec![
            Instr::Jump(input(0), 2, info()),
            Instr::Goto(4),
            Instr::Jump(input(1), 6, info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), byte(11), info()),
            Instr::Goto(7),
            Instr::Copy(Loc::Id(RETURN), byte(19), info()),
            Instr::End,
        ];
        let merged = paths(program, &shared, 2, true);
        assert_eq!(merged.len(), 1);
        let Val::Symbolic(value) = merged[0].value else { panic!("两种返回值必须共用一个符号") };
        for a in [false, true] {
            for b in [false, true] {
                let ctx = Context::new(Config::new());
                let mut solver = Solver::from_checkpoint(&ctx, merged[0].checkpoint.clone());
                for (i, flag) in [a, b].into_iter().enumerate() {
                    solver.assert(smtlib::Exp::Eq(
                        Box::new(smtlib::Exp::Var(Sym::from_u32(i as u32))),
                        Box::new(smtlib::Exp::Bool(flag)),
                    ));
                }
                assert!(solver.check_sat(info()).is_sat().unwrap());
                let expected = smtlib::bits64(if a && b { 19 } else { 11 }, 8);
                assert!(solver
                    .check_sat_with(&smtlib::Exp::Neq(Box::new(smtlib::Exp::Var(value)), Box::new(expected)), info())
                    .is_unsat()
                    .unwrap());
            }
        }
        let trace = merged[0].checkpoint.trace().as_ref().unwrap();
        assert!(
            trace.events_with_guards_rev().any(|(event, _)| matches!(
                event, Event::Smt(smtlib::Def::Assert(smtlib::Exp::Eq(a, b)), _, _)
                    if a.as_ref() == &smtlib::Exp::Var(value) && matches!(b.as_ref(), smtlib::Exp::Var(_))
            )),
            "返回值应由独立的原生绑定承载，避免调用者反复展开整个选择表达式"
        );
    });
}
