//! 从普通任务入口核对两臂执行、事件、合并记录及可达返回值。
use super::*;
use crate::smt::SymRemap;
use std::collections::BTreeSet;

type Hook = Arc<dyn Fn(&str) -> Result<(), ExecError> + Send + Sync>;

#[derive(Debug, PartialEq, Eq)]
struct Observation {
    records: Vec<String>,
    events: Vec<String>,
    results: BTreeSet<(bool, bool, bool)>,
}

fn observable_trace<'a>(
    solver: &'a Solver<'_, B64>,
) -> (SymRemap, Vec<(&'a Event<B64>, Option<&'a smtlib::Exp<Sym>>)>) {
    let mut events: Vec<_> = solver.trace().events_with_guards_rev().collect();
    let len = events.len();
    events.retain(|(event, _)| !matches!(event, Event::Smt(_, attrs, _) if attrs.is_deferred_obligation()));
    let remap = if len == events.len() {
        SymRemap::default()
    } else {
        // 认证用定义由定向测试核对。其余事件按发布顺序为符号统一编号。
        SymRemap::from_pairs(
            events
                .iter()
                .rev()
                .filter_map(|(event, _)| event.defines())
                .enumerate()
                .map(|(index, sym)| (sym, Sym::from_u32(u32::try_from(index).unwrap()))),
        )
    };
    (remap, events)
}

fn diamond(workers: usize, hook: Option<Hook>) -> (Vec<Observation>, serde_json::Value) {
    diamond_case(workers, hook, Body::Inline, None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    Inline,
    SiblingReuse,
    Call,
    Nested,
    NestedAssert,
    ThreeLevels,
    OverwrittenDiamond,
    ThreeLevelsAssert,
    OrderedReads,
    Loop,
    ErrorLeaf,
    ErrorInB,
    ErrorInBWithInitials { overlap: bool },
    WriteThenError,
}

fn diamond_case(
    workers: usize,
    hook: Option<Hook>,
    body: Body,
    timeout: Option<u64>,
) -> (Vec<Observation>, serde_json::Value) {
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let mut limits = ExecutionOptions::default().with_path_merging(true);
    limits.path_merge.region_loop_analysis = body == Body::Loop;
    let mut state = TaskState::new().with_execution_options(limits);
    state.arm_test_hook = hook;
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let c = solver.declare_const(smtlib::Ty::Bool, info());
    let x = solver.declare_const(smtlib::Ty::Bool, info());
    let flag = test_name(9010);
    let input = shared.symtab.intern("zarm_input");
    shared.registers.insert(input, Ty::Bool);
    let third = test_name(9015);
    let a_initial = shared.symtab.intern("zouter_initial");
    let b_initial = shared.symtab.intern("zinner_initial");
    let error_value = test_name(9021);
    let initial_read = |dest, reg| Instr::Copy(Loc::Id(dest), Exp::Id(reg), info());
    let b_result = Exp::Call(Op::Or, vec![Exp::Id(input), Exp::Id(flag)]);
    let b = if !matches!(body, Body::Inline | Body::SiblingReuse) {
        let counter = shared.symtab.intern("zscan_index");
        let set = |value| Instr::Copy(Loc::Id(RETURN), value, info());
        let scratch = test_name(9016);
        let not_flag = || Exp::Call(Op::Not, vec![Exp::Id(flag)]);
        let assume = || Instr::PrimopUnary(Loc::Id(scratch), primop::assume::<B64>, not_flag(), info());
        let assertion = || {
            Instr::PrimopBinary(
                Loc::Id(scratch),
                primop::optimistic_assert::<B64>,
                not_flag(),
                Exp::String("nested assertion".into()),
                info(),
            )
        };
        let code = match body {
            Body::OverwrittenDiamond => {
                let label = test_name(9017);
                let write = |s: &str| Instr::Copy(Loc::Id(label), Exp::String(s.into()), info());
                vec![
                    Instr::Init(label, Ty::String, Exp::String("".into()), info()),
                    Instr::Jump(Exp::Id(input), 11, info()),
                    Instr::Jump(Exp::Id(third), 5, info()),
                    write("a"),
                    Instr::Goto(6),
                    write("b"),
                    Instr::Copy(Loc::Id(scratch), Exp::Unit, info()),
                    write("c"),
                    set(Exp::Undefined(Ty::Bool)),
                    set(Exp::Call(Op::Or, vec![Exp::Id(input), Exp::Id(third)])),
                    Instr::Goto(13),
                    write("c"),
                    set(Exp::Bool(true)),
                    Instr::End,
                ]
            }
            Body::Call => vec![set(b_result), Instr::End],
            Body::Nested | Body::ErrorLeaf | Body::ErrorInB => vec![
                Instr::Jump(Exp::Id(input), 3, info()),
                if body == Body::ErrorInB {
                    Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), info())
                } else {
                    set(Exp::Id(flag))
                },
                Instr::Goto(4),
                if body == Body::ErrorLeaf {
                    Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), info())
                } else {
                    set(b_result)
                },
                Instr::End,
            ],
            Body::ErrorInBWithInitials { overlap } => vec![
                Instr::Jump(Exp::Id(input), 3, info()),
                initial_read(scratch, if overlap { a_initial } else { b_initial }),
                Instr::Goto(4),
                Instr::Copy(Loc::Id(scratch), Exp::Unit, info()),
                Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::Id(error_value), info()),
                Instr::End,
            ],
            Body::WriteThenError => vec![
                Instr::Jump(Exp::Id(input), 4, info()),
                Instr::PrimopVariadic(
                    Loc::Id(scratch),
                    primop::variadic_primops()["platform_write_mem"],
                    vec![
                        Exp::Unit,
                        Exp::I128(64),
                        Exp::Bits(B64::new(0x1000, 64)),
                        Exp::I128(1),
                        Exp::Bits(B64::new(42, 8)),
                    ],
                    info(),
                ),
                Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), info()),
                Instr::Goto(5),
                set(b_result),
                Instr::End,
            ],
            Body::NestedAssert => vec![
                Instr::Jump(Exp::Id(input), 5, info()),
                assume(),
                assertion(),
                set(Exp::Id(flag)),
                Instr::Goto(8),
                assume(),
                assertion(),
                set(b_result),
                Instr::End,
            ],
            Body::ThreeLevelsAssert => vec![
                Instr::Jump(Exp::Id(input), 12, info()),
                assume(),
                Instr::Jump(Exp::Id(third), 7, info()),
                assume(),
                assertion(),
                set(Exp::Id(flag)),
                Instr::Goto(10),
                assume(),
                assertion(),
                set(Exp::Id(third)),
                assertion(),
                Instr::Goto(15),
                assume(),
                assertion(),
                set(b_result),
                Instr::End,
            ],
            Body::ThreeLevels => vec![
                Instr::Jump(Exp::Id(input), 6, info()),
                Instr::Jump(Exp::Id(third), 4, info()),
                set(Exp::Id(flag)),
                Instr::Goto(5),
                set(Exp::Id(third)),
                Instr::Goto(7),
                set(b_result),
                Instr::End,
            ],
            Body::OrderedReads => vec![
                Instr::Jump(Exp::Id(input), 4, info()),
                set(Exp::Id(input)),
                set(Exp::Id(flag)),
                Instr::Goto(6),
                set(Exp::Id(input)),
                set(b_result),
                Instr::End,
            ],
            Body::Loop => vec![
                Instr::Init(counter, Ty::I64, Exp::I64(0), info()),
                Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I64(2)]), 7, info()),
                Instr::Jump(Exp::Id(input), 5, info()),
                Instr::Copy(Loc::Id(counter), Exp::Call(Op::Add, vec![Exp::Id(counter), Exp::I64(1)]), info()),
                Instr::Goto(1),
                set(b_result),
                Instr::Goto(8),
                set(Exp::Id(flag)),
                Instr::End,
            ],
            Body::Inline | Body::SiblingReuse => unreachable!(),
        };
        let helper = shared.symtab.intern("zlinear_arm");
        shared.functions.insert(
            helper,
            (vec![(flag, &Ty::Bool), (scratch, &Ty::Unit)], &Ty::Bool, Box::leak(code.into_boxed_slice())),
        );
        Instr::Call(Loc::Id(RETURN), false, helper, vec![Exp::Id(flag), Exp::Unit], info())
    } else {
        Instr::Copy(Loc::Id(RETURN), b_result, info())
    };
    let mut code = vec![
        Instr::Jump(Exp::Id(flag), 3, info()),
        b,
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::Not, vec![Exp::Id(input)]), info()),
    ];
    if body == Body::SiblingReuse {
        code.extend([
            Instr::Jump(Exp::Id(input), 7, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(flag), info()),
            Instr::Goto(8),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        ]);
    }
    if matches!(body, Body::ErrorInBWithInitials { .. }) {
        code[2] = Instr::Goto(5);
        code.insert(3, initial_read(test_name(9020), a_initial));
    }
    code.push(Instr::End);
    let mut frame = make_frame(code);
    let third_sym = matches!(body, Body::ThreeLevels | Body::ThreeLevelsAssert | Body::OverwrittenDiamond)
        .then(|| solver.declare_const(smtlib::Ty::Bool, info()));
    if let Some(choice) = third_sym {
        frame.lets_mut().insert(third, UVal::Init(Val::Symbolic(choice)));
    }
    frame.vars_mut().insert(flag, UVal::Init(Val::Symbolic(c)));
    frame.regs_mut().insert(input, false, UVal::Init(Val::Symbolic(x)));
    if matches!(body, Body::ErrorInBWithInitials { .. }) {
        shared.registers.insert(a_initial, Ty::Bool);
        shared.registers.insert(b_initial, Ty::Bool);
        frame.regs_mut().insert(a_initial, false, UVal::Uninit(&Ty::Bool));
        frame.regs_mut().insert(b_initial, false, UVal::Uninit(&Ty::Bool));
        frame.vars_mut().insert(test_name(9020), UVal::Init(Val::Unit));
        frame.lets_mut().insert(error_value, UVal::Init(Val::Guarded(x, Box::new((Val::Bool(false), Val::I128(1))))));
    }
    if body == Body::WriteThenError {
        frame.memory_mut().add_concrete_region(0x1000..0x1001, HashMap::new());
        crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
    }
    let output = Arc::new(Mutex::new(Vec::new()));
    let entry = checkpoint(&mut solver);
    let task = frame.task_with_checkpoint(TaskId::fresh(), &state, entry);
    start_multi(workers, timeout, vec![task], &shared, output.clone(), &|_, _, result, _, mut solver, output| {
        let (value, frame) = match result {
            Ok((Run::Finished(value), frame)) => (value, frame),
            Err((ExecError::Type(..), frame))
                if matches!(
                    body,
                    Body::ErrorLeaf | Body::ErrorInB | Body::ErrorInBWithInitials { .. } | Body::WriteThenError
                ) =>
            {
                if matches!(body, Body::ErrorInBWithInitials { .. }) {
                    assert!(matches!(frame.arm_error(), Some(ExecError::Type(..))));
                } else {
                    assert!(frame.arm_error().is_none());
                }
                if body == Body::WriteThenError {
                    assert_eq!(solver.trace().events_with_guards_rev().filter(|(e, _)| e.is_memory_write()).count(), 1);
                }
                if let Body::ErrorInBWithInitials { overlap } = body {
                    let a = frame.regs().get_last_if_initialized(a_initial).expect("错误叶必须复用 A 提升的初值");
                    let read = if overlap { a_initial } else { b_initial };
                    let value = frame.regs().get_last_if_initialized(read).unwrap();
                    let reads = solver
                        .trace()
                        .events_with_guards_rev()
                        .filter_map(|(event, _)| match event {
                            Event::ReadReg(reg, _, value) if [a_initial, b_initial].contains(reg) => {
                                Some((*reg, value))
                            }
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(reads, [(read, value)], "错误叶只交付本臂的寄存器读取");
                    for initial in [a, value] {
                        let formula = smt_value(initial, info()).unwrap();
                        assert!(solver.check_sat_with(&formula, info()).is_sat().unwrap());
                        assert!(solver.check_sat_with(&smtlib::Exp::Not(Box::new(formula)), info()).is_sat().unwrap());
                    }
                    let same = smtlib::Exp::Eq(
                        Box::new(smt_value(a, info()).unwrap()),
                        Box::new(smt_value(value, info()).unwrap()),
                    );
                    assert_eq!(
                        solver.check_sat_with(&smtlib::Exp::Not(Box::new(same)), info()).is_unsat().unwrap(),
                        overlap,
                        "只有同一寄存器的初值必须相等"
                    );
                }
                // 单独收集错误叶的输入域，约定其观察值为 true。
                (Val::Bool(true), frame)
            }
            _ => panic!("菱形程序应正常完成或交付已认证的错误叶"),
        };
        let (remap, events) = observable_trace(&solver);
        let records = frame
            .region_merge_records
            .iter()
            .map(|r| {
                let parent = r
                    .parent_record
                    .map(|id| frame.region_merge_records.iter().position(|p| p.record_id == id).unwrap());
                let r = r.remap_symbols(&remap);
                let values: BTreeSet<_> = r.value_symbols.iter().map(|s| s.as_u32()).collect();
                let inputs: BTreeSet<_> = r.input_symbols.iter().map(|s| s.as_u32()).collect();
                format!(
                    "{parent:?}/{:?}",
                    (
                        r.arm,
                        r.function,
                        r.branch_pc,
                        r.join,
                        r.condition,
                        r.source_loc,
                        r.depth,
                        r.outcome,
                        values,
                        inputs,
                        &r.single_arm_reads,
                        &r.memory_reads
                    )
                )
            })
            .collect();
        let events =
            events.into_iter().map(|(e, g)| format!("{:?}/{:?}", remap.event(e), g.map(|g| remap.exp(g)))).collect();
        let mut results = BTreeSet::new();
        use smtlib::Exp::{And, Bool, Eq, Var};
        for flag in [true, false] {
            for input in [true, false] {
                for ret in [true, false] {
                    let equals = |x, y| Eq(Box::new(x), Box::new(Bool(y)));
                    let args = And(Box::new(equals(Var(c), flag)), Box::new(equals(Var(x), input)));
                    let query = And(Box::new(args), Box::new(equals(smt_value(&value, info()).unwrap(), ret)));
                    if let Some(choice) = third_sym {
                        for third in [false, true] {
                            let with_choice = And(Box::new(query.clone()), Box::new(equals(Var(choice), third)));
                            let expected = if flag { !input } else { input || third };
                            assert_eq!(solver.check_sat_with(&with_choice, info()).is_sat().unwrap(), ret == expected);
                        }
                    }
                    if solver.check_sat_with(&query, info()).is_sat().unwrap() {
                        results.insert((flag, input, ret));
                    }
                }
            }
        }
        output.lock().unwrap().push(Observation { records, events, results });
    });
    let observations = std::mem::take(&mut *output.lock().unwrap());
    (observations, shared.execution_stats.merge_json())
}

fn wait_for_arm_claim() -> impl Fn(&str) {
    let cells = (Mutex::new(HashSet::new()), std::sync::Condvar::new());
    move |point| {
        if let Some(id) = point.strip_prefix("claim/") {
            cells.0.lock().unwrap().insert(id.to_owned());
            cells.1.notify_all();
        } else if let Some(id) = point.strip_prefix("join/") {
            let (mut claims, _) = cells
                .1
                .wait_timeout_while(cells.0.lock().unwrap(), Duration::from_secs(5), |claims| !claims.contains(id))
                .unwrap();
            assert!(claims.remove(id), "B 未认领 {id}");
        }
    }
}

#[test]
fn deferred_sail_assertions_drop_the_root_exit() {
    if !crate::run_in_test_process(concat!(module_path!(), "::deferred_sail_assertions_drop_the_root_exit")) {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    crate::config::RegionOptions { defer_exit_check: true, lazy_z3_scope: true, ..Default::default() }.configure();
    use smtlib::Exp::{Not, Or, Var};
    let config = toml::from_str(
        r#"
        [[path_merge.regions]]
        kind = "merge_policy"
        function = "assertion_root"
        mode = "force"
        "#,
    )
    .unwrap();

    for (workers, force) in [(1, false), (2, false), (1, true)] {
        let mut shared = empty_shared_state();
        let function = shared.symtab.intern("zassertion_root");
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let branch = solver.declare_const(smtlib::Ty::Bool, info());
        let required_a = solver.declare_const(smtlib::Ty::Bool, info());
        let required_b = solver.declare_const(smtlib::Ty::Bool, info());
        solver.assert(Or(Box::new(Not(Box::new(Var(branch)))), Box::new(Not(Box::new(Var(required_a))))));
        solver.assert(Or(Box::new(Var(branch)), Box::new(Not(Box::new(Var(required_b))))));
        assert_eq!(solver.check_sat(info()), SmtResult::Sat);
        let required = [test_name(9001), test_name(9002)];
        let checked = test_name(9003);
        let assertion = |name| {
            Instr::PrimopBinary(
                Loc::Id(checked),
                primop::optimistic_assert::<B64>,
                Exp::Id(name),
                Exp::String("判死当前臂".into()),
                info(),
            )
        };
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(test_name(9000)), 3, info()),
            assertion(required[1]),
            Instr::Goto(4),
            assertion(required[0]),
            Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
            Instr::End,
        ]);
        frame.function_name = function;
        frame.vars_mut().extend([
            (test_name(9000), UVal::Init(Val::Symbolic(branch))),
            (required[0], UVal::Init(Val::Symbolic(required_a))),
            (required[1], UVal::Init(Val::Symbolic(required_b))),
            (checked, UVal::Init(Val::Unit)),
        ]);
        let mut limits = ExecutionOptions::default().with_path_merging(true);
        if force {
            limits = ExecutionOptions::from_config(&config, &shared.symtab).with_path_merging(true);
            assert_eq!(limits.path_merge.merge_mode(function, info(), None), crate::config::MergeMode::Force);
        }
        let mut state = TaskState::new().with_execution_options(limits);
        let imports = Arc::new(AtomicUsize::new(0));
        if workers > 1 {
            let observe = wait_for_arm_claim();
            let imports = Arc::clone(&imports);
            state.arm_test_hook = Some(Arc::new(move |point| {
                observe(point);
                if point == "imported" {
                    imports.fetch_add(1, Ordering::Relaxed);
                }
                Ok(())
            }));
        }
        let dead = Arc::new(AtomicUsize::new(0));
        start_multi(
            workers,
            None,
            vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
            &shared,
            Arc::clone(&dead),
            &|_, _, result, _, _, dead| {
                assert!(matches!(result, Ok((Run::Dead, _))), "根区域必须交付判死终态");
                dead.fetch_add(1, Ordering::Relaxed);
            },
        );
        assert_eq!(imports.load(Ordering::Relaxed), usize::from(workers > 1), "并行运行必须导入远端臂");
        assert_eq!(dead.load(Ordering::Relaxed), 1, "整片汇合域只交付一个判死终态");
        assert_eq!(
            shared.execution_stats.merge_json()["failure_reasons"]["SpeculativeRejectReason::ExitUnsat"].as_u64(),
            None
        );
        assert_eq!(shared.execution_stats.fork_json(&shared.symtab)["total"], 0);
    }
}

const EFFECT_REG: u32 = 9300;
const EFFECT_TMP: u32 = 9301;
const RETRY_LEN: u32 = 9302;
const UNINITIALIZED_REG: u32 = 9303;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum VisibleWrite {
    Register(bool),
    Memory(u64, u64),
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ArmReturn {
    Bool(bool),
    Text(String),
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ArmEffects {
    input: (bool, bool),
    returned: Option<ArmReturn>,
    register: bool,
    writes: Vec<VisibleWrite>,
}

fn write_test_register(value: bool) -> Instr<Name, B64> {
    Instr::Copy(Loc::Id(test_name(EFFECT_REG)), Exp::Bool(value), info())
}

fn write_test_memory(value: u64) -> Instr<Name, B64> {
    Instr::PrimopVariadic(
        Loc::Id(test_name(EFFECT_TMP)),
        primop::variadic_primops()["platform_write_mem"],
        vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(0x1000, 64)), Exp::I128(1), Exp::Bits(B64::new(value, 8))],
        info(),
    )
}

fn run_arm_effects(
    code: Vec<Instr<Name, B64>>,
    workers: usize,
    merge_concrete_values: bool,
    hook: Option<Hook>,
) -> (Vec<ArmEffects>, serde_json::Value) {
    use smtlib::Exp::{And, Bool, Eq, Ite, Not, Var};
    configure_tastic(Tactic::Qfaufbv);
    let mut shared = empty_shared_state();
    shared.registers.insert(test_name(EFFECT_REG), Ty::Bool);
    shared.registers.insert(test_name(UNINITIALIZED_REG), Ty::Bool);
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let limits = ExecutionOptions::default().with_path_merging(true);
    let _ = merge_concrete_values;
    let mut state = TaskState::new().with_execution_options(limits);
    state.arm_test_hook = hook;
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let branch = solver.declare_const(smtlib::Ty::Bool, info());
    let choice = solver.declare_const(smtlib::Ty::Bool, info());
    let len = solver.define_const(
        Ite(Box::new(Var(choice)), Box::new(primop::smt_u64_width(2, 128)), Box::new(primop::smt_u64_width(1, 128))),
        info(),
    );
    let mut frame = make_frame(code);
    frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(branch)));
    frame.vars_mut().insert(test_name(901), UVal::Init(Val::Symbolic(choice)));
    frame.vars_mut().insert(test_name(EFFECT_TMP), UVal::Init(Val::Unit));
    frame.vars_mut().insert(test_name(RETRY_LEN), UVal::Init(Val::Symbolic(len)));
    frame.regs_mut().insert(test_name(EFFECT_REG), false, UVal::Init(Val::Bool(false)));
    frame.regs_mut().insert(test_name(UNINITIALIZED_REG), false, UVal::Uninit(&Ty::Bool));
    frame.memory_mut().add_concrete_region(0x1000..0x1001, HashMap::new());
    crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
    let task = frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver));
    let output = Arc::new(Mutex::new(Vec::new()));
    start_multi(workers, None, vec![task], &shared, output.clone(), &|_, _, result, _, mut solver, output| {
        let (returned, frame) = match result {
            Ok((Run::Finished(value), frame)) => (value, frame),
            Ok((Run::Dead, _)) => return,
            Err((error, _)) => panic!("意外的执行错误：{error:?}"),
            Ok(_) => panic!("意外的终态"),
        };
        let register = smt_value(frame.regs().get_last_if_initialized(test_name(EFFECT_REG)).unwrap(), info()).unwrap();
        let mut events: Vec<_> = solver
            .trace()
            .events_with_guards_rev()
            .filter_map(|(event, guard)| {
                let write = match event {
                    Event::WriteReg(name, _, Val::Bool(value)) if *name == test_name(EFFECT_REG) => {
                        VisibleWrite::Register(*value)
                    }
                    Event::WriteMem { address: Val::Bits(address), data: Val::Bits(data), bytes: 1, .. } => {
                        VisibleWrite::Memory(address.lower_u64(), data.lower_u64())
                    }
                    Event::WriteReg(..) | Event::WriteMem { .. } | Event::ReadMem { .. } => {
                        panic!("意外的可见事件：{event:?}")
                    }
                    _ => return None,
                };
                Some((write, guard.cloned()))
            })
            .collect();
        events.reverse();
        let equals = |term, value| Eq(Box::new(term), Box::new(Bool(value)));
        let and = |a, b| And(Box::new(a), Box::new(b));
        for a in [false, true] {
            for b in [false, true] {
                let input = and(equals(Var(branch), a), equals(Var(choice), b));
                let sat = |solver: &mut Solver<B64>, test| {
                    solver.check_sat_with(&and(input.clone(), test), info()).is_sat().unwrap()
                };
                if !sat(&mut solver, Bool(true)) {
                    continue;
                }
                let mut concrete_bool = |term: smtlib::Exp<Sym>| {
                    let value = sat(&mut solver, term.clone());
                    assert_ne!(value, sat(&mut solver, Not(Box::new(term))));
                    value
                };
                let returned = Some(match &returned {
                    Val::String(text) => ArmReturn::Text(text.clone()),
                    value => ArmReturn::Bool(concrete_bool(smt_value(value, info()).unwrap())),
                });
                let register = concrete_bool(register.clone());
                let writes = events
                    .iter()
                    .filter(|(_, guard)| guard.clone().is_none_or(&mut concrete_bool))
                    .map(|(write, _)| *write)
                    .collect();
                output.lock().unwrap().push(ArmEffects { input: (a, b), returned, register, writes });
            }
        }
    });
    let mut output = std::mem::take(&mut *output.lock().unwrap());
    output.sort();
    (output, shared.execution_stats.merge_json())
}

#[test]
fn claimed_arm_cancelled_when_a_rejects_before_receive() {
    if !crate::run_in_test_process(concat!(module_path!(), "::claimed_arm_cancelled_when_a_rejects_before_receive")) {
        return;
    }
    crate::config::RegionOptions::default().configure();
    let (first_ready, ready) = std::sync::mpsc::channel();
    let (next_join, joined) = std::sync::mpsc::channel();
    let (ready, joined) = (Mutex::new(ready), Mutex::new(joined));
    let observe_claim = wait_for_arm_claim();
    let log = Arc::new(Mutex::new(Vec::new()));
    let entries = log.clone();
    let first_delivery = AtomicBool::new(true);
    let hook = Arc::new(move |point: &str| {
        observe_claim(point);
        entries.lock().unwrap().push(point.to_owned());
        if point == "before_delivery" && first_delivery.swap(false, Ordering::Relaxed) {
            first_ready.send(()).unwrap();
        }
        if point == "a_join" {
            next_join.send(()).unwrap();
        }
        Ok(())
    });
    let first_a = AtomicBool::new(true);
    let code = vec![
        Instr::Jump(region_merge_tests::input(0), 4, info()),
        write_test_register(false),
        write_test_memory(0xb1),
        Instr::Goto(9),
        write_test_register(true),
        write_test_memory(0xa1),
        Instr::PrimopReset(
            Loc::Id(test_name(EFFECT_TMP)),
            Arc::new(move |_, _, _| {
                if first_a.swap(false, Ordering::Relaxed) {
                    ready.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap();
                }
                Ok(Val::Unit)
            }),
            primop::Effect::Pure,
            None,
            info(),
        ),
        Instr::PrimopReset(
            Loc::Id(test_name(EFFECT_TMP)),
            Arc::new(move |_, _, _| {
                // 普通 A 占用自己的名额，直到普通 B 的后续区域使用第三个名额。
                joined.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap();
                Ok(Val::Unit)
            }),
            primop::Effect::HostIo,
            None,
            info(),
        ),
        Instr::Goto(9),
        Instr::Jump(region_merge_tests::input(0), 13, info()),
        Instr::Jump(region_merge_tests::input(1), 13, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(14),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    let (observed, stats) = run_arm_effects(code, 3, true, Some(hook));
    assert_eq!(stats["failure_reasons"]["SpeculativeRejectReason::HostIo"], 1);
    assert_eq!(stats["runtime"]["submitted_tasks"], 2, "根任务拒绝后须提交一个普通分叉任务");
    let log = log.lock().unwrap();
    assert_eq!(log.iter().filter(|point| point.starts_with("claim/")).count(), 2, "{log:?}");
    assert_eq!(log.iter().filter(|point| point.starts_with("join/")).count(), 1, "{log:?}");
    assert_eq!(log.iter().filter(|point| *point == "imported").count(), 1, "{log:?}");
    assert_eq!(
        observed,
        [(false, false), (false, true), (true, false), (true, true)].map(|(a, b)| ArmEffects {
            input: (a, b),
            returned: Some(ArmReturn::Bool(a || b)),
            register: a,
            writes: vec![VisibleWrite::Register(a), VisibleWrite::Memory(0x1000, if a { 0xa1 } else { 0xb1 })],
        })
    );
}

#[test]
fn serial_retry_paths_zero_duplicate_effects() {
    if !crate::run_in_test_process(concat!(module_path!(), "::serial_retry_paths_zero_duplicate_effects")) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    use region_merge_tests::input;
    let set_ret = |value| Instr::Copy(Loc::Id(RETURN), Exp::Bool(value), info());
    let initial = || Instr::Copy(Loc::Id(test_name(EFFECT_TMP)), Exp::Id(test_name(UNINITIALIZED_REG)), info());
    for (case, a, remote_retry, overlap, merge_concrete_values, imported) in [
        ("A 提升 B 未访问的寄存器", vec![initial(), set_ret(true)], false, false, true, true),
        ("两臂读取同一未初始化寄存器", vec![initial(), set_ret(true)], false, true, true, false),
        (
            "A 交付多片",
            vec![
                // 两个不兼容返回值类型无法合并，抵达外层汇合时仍须保留两个片段。
                Instr::Jump(input(1), 10, info()),
                set_ret(false),
                Instr::Goto(11),
                Instr::Copy(Loc::Id(RETURN), Exp::String("true".into()), info()),
            ],
            false,
            false,
            false,
            true,
        ),
        ("B 主动要求重试", vec![set_ret(true)], true, false, true, false),
    ] {
        let b_op = if remote_retry {
            Instr::PrimopBinary(
                Loc::Id(test_name(EFFECT_TMP)),
                primop::binary_primops()["string_take"],
                Exp::String("ab".into()),
                Exp::Id(test_name(RETRY_LEN)),
                info(),
            )
        } else if overlap {
            initial()
        } else {
            Instr::Copy(Loc::Id(test_name(EFFECT_TMP)), Exp::Unit, info())
        };
        let b_result = set_ret(false);
        let mut code = vec![
            Instr::Jump(input(0), 6, info()),
            write_test_memory(0xb2),
            b_op,
            Instr::PrimopBinary(
                Loc::Id(test_name(EFFECT_TMP)),
                primop::optimistic_assert::<B64>,
                Exp::Call(Op::Not, vec![input(1)]),
                Exp::String("B 的失败输入".into()),
                info(),
            ),
            b_result,
            Instr::Goto(7 + a.len()),
            write_test_memory(0xa2),
        ];
        code.extend(a);
        code.extend([Instr::Copy(Loc::Id(test_name(EFFECT_TMP)), Exp::Unit, info()), Instr::End]);
        let observe_claim = wait_for_arm_claim();
        let (ready, wait_ready) = std::sync::mpsc::channel();
        let (proceed, wait_proceed) = std::sync::mpsc::channel();
        let (wait_ready, wait_proceed) = (Mutex::new(wait_ready), Mutex::new(wait_proceed));
        let points = Arc::new(Mutex::new(Vec::new()));
        let log = points.clone();
        let hook = Arc::new(move |point: &str| {
            observe_claim(point);
            log.lock().unwrap().push(point.to_owned());
            if overlap {
                match point {
                    "before_delivery" => {
                        ready.send(()).unwrap();
                        wait_proceed.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap();
                    }
                    "a_join" => wait_ready.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap(),
                    "waiting" | "serial_retry" => {
                        let _ = proceed.send(());
                    }
                    _ => (),
                }
            }
            Ok(())
        });
        let (observed, stats) = run_arm_effects(code, 2, merge_concrete_values, Some(hook));
        let points = points.lock().unwrap();
        for (point, count) in [
            ("worker_claimed", 1),
            ("serial_retry", usize::from(!imported)),
            ("waiting", usize::from(imported || remote_retry)),
            ("imported", usize::from(imported)),
        ] {
            assert_eq!(points.iter().filter(|p| *p == point).count(), count, "{case}：{points:?}；{stats}");
        }
        assert_eq!(
            observed,
            [(false, false), (true, false), (true, true)].map(|(a, b)| ArmEffects {
                input: (a, b),
                returned: Some(if merge_concrete_values {
                    ArmReturn::Bool(a)
                } else if a && b {
                    ArmReturn::Text("true".to_owned())
                } else {
                    ArmReturn::Bool(false)
                }),
                register: false,
                writes: vec![VisibleWrite::Memory(0x1000, if a { 0xa2 } else { 0xb2 })],
            }),
            "{case}"
        );
    }
}

#[test]
fn remote_error_survives_independent_entry_promotion() {
    use crate::error::SmtError;
    let code = vec![
        Instr::Jump(region_merge_tests::input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(test_name(EFFECT_TMP)), Exp::Id(test_name(UNINITIALIZED_REG)), info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::End,
    ];
    for error in [ExecError::Timeout, ExecError::Smt(SmtError::NoSmt { reason: "测试查询", source_loc: info() })] {
        let observe_claim = wait_for_arm_claim();
        let points = Arc::new(Mutex::new(Vec::new()));
        let log = points.clone();
        let hook = Arc::new(move |point: &str| {
            observe_claim(point);
            log.lock().unwrap().push(point.to_owned());
            if point == "context" {
                return Err(error.clone());
            }
            Ok(())
        });
        let (observed, stats) = run_arm_effects(code.clone(), 2, true, Some(hook));
        let points = points.lock().unwrap();
        assert_eq!(points.iter().filter(|p| *p == "failed").count(), 1, "{points:?}");
        assert!(!points.iter().any(|p| p == "serial_retry" || p == "imported"), "{points:?}；{stats}");
        assert_eq!(observed.len(), 4);
    }
}

#[test]
fn remote_dead_arm_discards_effects_without_leak() {
    for overlap in [false, true] {
        let read = |name| Instr::Copy(Loc::Id(test_name(EFFECT_TMP)), Exp::Id(test_name(name)), info());
        let b_read = if overlap { read(UNINITIALIZED_REG) } else { Instr::Goto(4) };
        let code = vec![
            Instr::Jump(region_merge_tests::input(0), 7, info()),
            write_test_register(true),
            write_test_memory(0xd3),
            b_read,
            Instr::PrimopUnary(Loc::Id(test_name(EFFECT_TMP)), primop::assume::<B64>, Exp::Bool(false), info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(10),
            write_test_memory(0xa3),
            read(UNINITIALIZED_REG),
            Instr::Copy(Loc::Id(RETURN), region_merge_tests::input(1), info()),
            Instr::End,
        ];
        let baseline = run_arm_effects(code.clone(), 1, true, None).0;
        let observe_claim = wait_for_arm_claim();
        let points = Arc::new(Mutex::new(Vec::new()));
        let log = points.clone();
        let hook = Arc::new(move |point: &str| {
            observe_claim(point);
            log.lock().unwrap().push(point.to_owned());
            Ok(())
        });
        let (observed, _) = run_arm_effects(code, 2, true, Some(hook));
        let points = points.lock().unwrap();
        for (point, count) in
            [("worker_claimed", 1), ("imported", usize::from(!overlap)), ("serial_retry", usize::from(overlap))]
        {
            assert_eq!(points.iter().filter(|p| *p == point).count(), count, "{points:?}");
        }
        assert_eq!(observed, baseline);
        assert_eq!(
            observed,
            [false, true].map(|b| ArmEffects {
                input: (true, b),
                returned: Some(ArmReturn::Bool(b)),
                register: false,
                writes: vec![VisibleWrite::Memory(0x1000, 0xa3)],
            })
        );
    }
}

#[test]
fn region_arm_first_small_diamond_respects_thread_limit() {
    let serial = diamond(1, None).0;
    for (threads, expected) in [(1, (0, 0)), (2, (1, 1))] {
        let points = Arc::new(Mutex::new((0, 0)));
        let counts = Arc::clone(&points);
        let observe_claim = wait_for_arm_claim();
        let hook = Arc::new(move |point: &str| {
            observe_claim(point);
            match point {
                "worker_claimed" => counts.lock().unwrap().0 += 1,
                "imported" => counts.lock().unwrap().1 += 1,
                _ => (),
            }
            Ok(())
        });
        let observed = diamond(threads, Some(hook)).0;
        assert_eq!(*points.lock().unwrap(), expected);
        assert_eq!(observed, serial);
    }
}

#[test]
fn arm_queue_helper_runs_most_recent_arm_first() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let state = TaskState::new();
    let mut solver = Solver::new(&ctx);
    let frame = make_frame(vec![Instr::End]);
    let entry = checkpoint(&mut solver);
    let queue = region_arm::ArmQueue::new();
    for pc in [1, 2, 3] {
        queue.enqueue(queued_test_arm(&frame, &entry, pc));
    }
    let waiting = region_arm::ArmCell::new();
    assert!(waiting.try_claim());
    let mut order = Vec::new();
    queue.help_until(
        &waiting,
        |work| {
            order.push(work.job.pc);
            if order.len() == 3 {
                waiting.deliver(Ok(None));
            }
        },
        &state,
    );
    assert_eq!(order, [3, 2, 1]);
}

#[test]
fn worker_queue_prioritizes_pending_arms_when_all_workers_are_busy() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let state = TaskState::new();
    let mut solver = Solver::new(&ctx);
    let frame = make_frame(vec![Instr::End]);
    let entry = checkpoint(&mut solver);
    let queue = WorkerQueue::new(1);
    let arms = Arc::new(region_arm::ArmQueue::new());
    for id in [0, 1, 2] {
        queue.push(WorkerJob::Task(frame.task_with_checkpoint(TaskId::from_usize(id), &state, entry.clone())));
    }
    for pc in [3, 4] {
        queue.push(WorkerJob::Arm(WorkerArm {
            work: queued_test_arm(&frame, &entry, pc),
            state: &state,
            stop: None,
            queue: Arc::clone(&arms),
        }));
    }
    let order: Vec<_> = (0..5)
        .map(|_| match queue.take(0, false).unwrap() {
            WorkerJob::Task(task) => task.id.as_usize(),
            WorkerJob::Arm(arm) => arm.work.job.pc,
        })
        .collect();
    assert_eq!(order, [0, 3, 4, 1, 2]);
    queue.close();
}

fn queued_test_arm<'ir>(
    frame: &LocalFrame<'ir, B64>,
    entry: &Checkpoint<B64>,
    pc: usize,
) -> region_arm::QueuedArm<'ir, B64> {
    region_arm::QueuedArm {
        job: region_arm::ArmJob {
            slice: None,
            entry: entry.clone().into(),
            options: (Default::default(), false),
            base: frame.clone(),
            pc,
            guard: smtlib::Exp::Bool(true),
            task: TaskId::fresh(),
            fraction: Fraction::one(),
            timeout: PathTimeout::unlimited(),
            info: info(),
        },
        cell: Arc::new(region_arm::ArmCell::new()),
        failure: ExecError::Type("测试区域臂".into(), info()),
        parent_attempt: None,
    }
}

#[test]
fn effects155_visible_read_order_in_local_and_remote_continuation() {
    use smtlib::Exp::{Bool, Eq, Not, Var};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for (parallel, then_reads_first) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut shared = empty_shared_state();
        let reg = shared.symtab.intern("zcontinuation_order_register");
        shared.registers.insert(reg, Ty::Bool);
        let [input, label, read_slot, unit] = [9040, 9041, 9042, 9043].map(test_name);
        let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
        let announce = Instr::PrimopBinary(
            Loc::Id(unit),
            primop::binary_primops()["address_announce"],
            Exp::Unit,
            Exp::Bits(B64::new(0x1000, 64)),
            info(),
        );
        let read = copy(read_slot, Exp::Id(reg));
        let (first, second) = if then_reads_first { (announce, read) } else { (read, announce) };
        let mut frame = make_frame(vec![
            Instr::Decl(label, Ty::String, info()),
            Instr::Jump(Exp::Id(input), 6, info()),
            first.clone(),
            second.clone(),
            copy(label, Exp::String("p".into())),
            Instr::Goto(9),
            second,
            first,
            copy(label, Exp::String("q".into())),
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::eq_string::<B64>,
                Exp::Id(label),
                Exp::String("q".into()),
                info(),
            ),
            Instr::End,
        ]);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        frame.vars_mut().extend([
            (input, UVal::Init(Val::Symbolic(condition))),
            (read_slot, UVal::Init(Val::Bool(false))),
            (unit, UVal::Init(Val::Unit)),
        ]);
        frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(true)));
        let limits = ExecutionOptions::default().with_path_merging(true);
        let mut state = TaskState::new().with_execution_options(limits);
        let imports = Arc::new(AtomicUsize::new(0));
        if parallel {
            let observe = wait_for_arm_claim();
            let imports = imports.clone();
            state.arm_test_hook = Some(Arc::new(move |point| {
                observe(point);
                if point == "imported" {
                    imports.fetch_add(1, Ordering::Relaxed);
                }
                Ok(())
            }));
        }
        let exits = Arc::new(Mutex::new(0));
        start_multi(
            if parallel { 2 } else { 1 },
            None,
            vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
            &shared,
            exits.clone(),
            &|_, _, result, _, mut solver, exits| {
                let Ok((Run::Finished(value), _)) = result else { panic!("须交付续行终态") };
                let ctx = Context::new(Config::new());
                let point = checkpoint(&mut solver);
                for direction in [false, true] {
                    let mut verify = Solver::from_checkpoint(&ctx, point.clone());
                    verify.assert(Eq(Box::new(Var(condition)), Box::new(Bool(direction))));
                    assert_eq!(verify.check_sat(info()), SmtResult::Sat);
                    assert_eq!(
                        verify.check_sat_with(
                            &Eq(Box::new(smt_value(&value, info()).unwrap()), Box::new(Bool(!direction))),
                            info()
                        ),
                        SmtResult::Unsat
                    );
                    let mut events = Vec::new();
                    for (event, guard) in point.trace().as_ref().unwrap().events_with_guards_rev() {
                        let action = match event {
                            Event::ReadReg(name, _, Val::Bool(true)) if *name == reg => "读",
                            Event::AddressAnnounce { .. } => "公告",
                            _ => continue,
                        };
                        if let Some(guard) = guard {
                            if verify.check_sat_with(guard, info()) == SmtResult::Unsat {
                                continue;
                            }
                            assert_eq!(verify.check_sat_with(&Not(Box::new(guard.clone())), info()), SmtResult::Unsat);
                        }
                        events.push(action);
                    }
                    events.reverse();
                    assert_eq!(events, if direction == then_reads_first { ["读", "公告"] } else { ["公告", "读"] });
                }
                *exits.lock().unwrap() += 1;
            },
        );
        assert_eq!(*exits.lock().unwrap(), 1);
        assert_eq!(imports.load(Ordering::Relaxed), usize::from(parallel));
    }
}

// 用通道指定先后关系，超时即测试失败。
fn ordered(
    workers: usize,
    first: &'static str,
    second: &'static str,
    fail: &'static str,
) -> (Vec<Observation>, Vec<(String, std::thread::ThreadId)>, serde_json::Value) {
    let log = Arc::new(Mutex::new(Vec::new()));
    let (tx, rx) = std::sync::mpsc::sync_channel(1);
    let (claimed, ready) = std::sync::mpsc::channel();
    let ready = Mutex::new(ready);
    let rx = Mutex::new(rx);
    let observe_claim = wait_for_arm_claim();
    let entries = log.clone();
    let hook = Arc::new(move |point: &str| {
        if first == "worker_claimed" && second == "a_join" {
            observe_claim(point);
        }
        entries.lock().unwrap().push((point.to_owned(), std::thread::current().id()));
        if point == "worker_claimed" {
            claimed.send(()).unwrap();
        }
        if point == "a_join" && first == "waiting" {
            ready.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap();
        }
        if point == first && first != "worker_claimed" {
            tx.send(()).unwrap();
        }
        if point == second && first != "worker_claimed" {
            rx.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap();
        }
        if point == "context" {
            match fail {
                "error" => return Err(ExecError::Type("B 臂执行失败".into(), info())),
                "timeout" => return Err(ExecError::Timeout),
                "cancel" => return Err(ExecError::Stopped("取消远端臂".into())),
                _ => (),
            }
        }
        Ok(())
    });
    let (data, stats) = diamond_case(
        workers,
        Some(hook),
        match fail {
            "call" => Body::Call,
            "nested" => Body::Nested,
            "nested_assert" => Body::NestedAssert,
            "loop" => Body::Loop,
            "three" => Body::ThreeLevels,
            "three_assert" => Body::ThreeLevelsAssert,
            "ordered_reads" => Body::OrderedReads,
            _ => Body::Inline,
        },
        None,
    );
    let entries = std::mem::take(&mut *log.lock().unwrap());
    (data, entries, stats)
}

#[test]
fn region_arm_normal_arrivals() {
    let (base, _) = diamond(1, None);
    let (out, _, _) = ordered(2, "worker_claimed", "a_join", "");
    assert_eq!(base, out);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].records.len(), 1);
    assert_eq!(out[0].events.iter().filter(|e| e.contains("ReadReg")).count(), 1);
    assert_eq!(
        out[0].results,
        [(true, true, false), (true, false, true), (false, true, true), (false, false, false)].into_iter().collect()
    );
}

#[test]
fn remote_diamond_shares_the_suffix_after_overwrite() {
    let baseline = diamond_case(1, None, Body::OverwrittenDiamond, None).0;
    let claimed = wait_for_arm_claim();
    let hook = Arc::new(move |point: &str| {
        claimed(point);
        Ok(())
    });
    let parallel = diamond_case(2, Some(hook), Body::OverwrittenDiamond, None).0;
    assert_eq!(baseline.len(), 1);
    assert_eq!(parallel.len(), 1);
    assert_eq!(parallel[0].results, baseline[0].results);
    let declarations = |o: &Observation| o.events.iter().filter(|e| e.contains("DeclareConst")).count();
    assert_eq!(declarations(&baseline[0]), 4);
    assert_eq!(declarations(&parallel[0]), 4, "三个输入之外，公共后缀只能产生一份临时声明");
}

#[test]
fn region_arm_queued_reclaimed() {
    let (out, log, _) = ordered(2, "reclaimed", "before_claim", "");
    assert_eq!(out, diamond(1, None).0);
    assert!(log.iter().any(|(s, _)| s == "reclaimed"));
    assert!(log.iter().all(|(s, _)| !matches!(s.as_str(), "worker_claimed" | "context" | "imported")));
}

#[test]
fn region_arm_worker_claims_a_imports() {
    let (_, log, stats) = ordered(2, "worker_claimed", "a_join", "");
    let thread = |name| log.iter().find(|(s, _)| s == name).unwrap().1;
    assert_ne!(thread("context"), thread("a_join"));
    assert_eq!(thread("a_join"), thread("imported"));
    assert_eq!(log.iter().filter(|(s, _)| s == "imported").count(), 1);
    assert_eq!(stats["runtime"]["submitted_tasks"], 1);
    assert_eq!(stats["runtime"]["completed_tasks"], 1);
}

#[test]
fn region_arm_sequential_groups_preserve_parallel_delivery() {
    if !crate::run_in_test_process(concat!(module_path!(), "::region_arm_sequential_groups_preserve_parallel_delivery"))
    {
        return;
    }
    fn execute(workers: usize) -> Vec<Vec<(bool, bool, bool, usize)>> {
        let mut shared = empty_shared_state();
        let reg = shared.symtab.intern("zsequential_read");
        shared.registers.insert(reg, Ty::Bool);
        let [a, b, first, second, scratch] = [9010, 9011, 9012, 9013, 9014].map(test_name);
        let copy = |slot, exp| Instr::Copy(Loc::Id(slot), exp, info());
        use super::nested_merge_failure_tests::{vector_arm, vector_head};
        let is_p = |slot| vector_head(scratch, slot);
        let mut frame = make_frame(vec![
            Instr::Jump(Exp::Id(a), 4, info()),
            vector_arm(first, 1, true),
            copy(scratch, Exp::Id(reg)),
            Instr::Goto(5),
            vector_arm(first, 2, false),
            Instr::Jump(Exp::Call(Op::Not, vec![Exp::Id(b)]), 12, info()),
            is_p(first),
            Instr::Jump(Exp::Id(scratch), 10, info()),
            vector_arm(second, 1, true),
            Instr::Goto(13),
            vector_arm(second, 2, false),
            Instr::Goto(13),
            copy(second, Exp::Id(first)),
            is_p(second),
            copy(RETURN, Exp::Call(Op::Or, vec![Exp::Id(scratch), Exp::Id(a)])),
            Instr::End,
        ]);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let a_sym = solver.declare_const(smtlib::Ty::Bool, info());
        let b_sym = solver.declare_const(smtlib::Ty::Bool, info());
        for (slot, val) in [
            (a, Val::Symbolic(a_sym)),
            (b, Val::Symbolic(b_sym)),
            (first, Val::Vector(vec![Val::Bool(true)])),
            (second, Val::Vector(vec![Val::Bool(true)])),
            (scratch, Val::Bool(false)),
        ] {
            frame.vars_mut().insert(slot, UVal::Init(val));
        }
        frame.regs_mut().insert(reg, false, UVal::Init(Val::Bool(true)));
        let limits = ExecutionOptions::default().with_path_merging(true);
        let mut state = TaskState::new().with_execution_options(limits);
        let imports = Arc::new(AtomicUsize::new(0));
        if workers > 1 {
            let observe_claim = wait_for_arm_claim();
            let imports = imports.clone();
            state.arm_test_hook = Some(Arc::new(move |point| {
                observe_claim(point);
                if point == "imported" {
                    imports.fetch_add(1, Ordering::Relaxed);
                }
                Ok(())
            }));
        }
        let output = Arc::new(Mutex::new(Vec::new()));
        let task = frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver));
        start_multi(workers, None, vec![task], &shared, output.clone(), &|_, _, result, _, mut solver, output| {
            let Ok((Run::Finished(value), _)) = result else { panic!("顺序区域必须正常返回") };
            let guards: Vec<_> = solver
                .trace()
                .events_with_guards_rev()
                .filter_map(|(event, guard)| {
                    matches!(event, Event::ReadReg(name, ..) if *name == reg).then(|| guard.cloned())
                })
                .collect();
            let mut inputs = Vec::new();
            use smtlib::Exp::{And, Bool, Eq, Var};
            let equals = |exp, val| Eq(Box::new(exp), Box::new(Bool(val)));
            for a in [false, true] {
                for b in [false, true] {
                    let input = And(Box::new(equals(Var(a_sym), a)), Box::new(equals(Var(b_sym), b)));
                    if !solver.check_sat_with(&input, info()).is_sat().unwrap() {
                        continue;
                    }
                    let ret = a || a == b;
                    let wrong =
                        And(Box::new(input.clone()), Box::new(equals(smt_value(&value, info()).unwrap(), !ret)));
                    assert!(!solver.check_sat_with(&wrong, info()).is_sat().unwrap(), "返回值不符");
                    let reads = guards
                        .iter()
                        .filter(|guard| match guard {
                            None => true,
                            Some(guard) => {
                                let query = And(Box::new(input.clone()), Box::new(guard.clone()));
                                let active = solver.check_sat_with(&query, info()).is_sat().unwrap();
                                if active {
                                    let skipped = And(
                                        Box::new(input.clone()),
                                        Box::new(smtlib::Exp::Not(Box::new(guard.clone()))),
                                    );
                                    assert!(
                                        !solver.check_sat_with(&skipped, info()).is_sat().unwrap(),
                                        "读取守卫须由输入确定"
                                    );
                                }
                                active
                            }
                        })
                        .count();
                    inputs.push((a, b, ret, reads));
                }
            }
            output.lock().unwrap().push(inputs);
        });
        assert_eq!(imports.load(Ordering::Relaxed), if workers > 1 { 1 } else { 0 }, "只有顶层区域导入 B 臂");
        let mut output = std::mem::take(&mut *output.lock().unwrap());
        output.sort();
        output
    }
    let expected = vec![
        vec![(false, false, true, 1), (true, true, true, 0)],
        vec![(false, true, false, 1), (true, false, true, 0)],
    ];
    assert_eq!(execute(1), expected);
    assert_eq!(execute(4), expected);
}

#[test]
fn region_arm_arrival_orders() {
    let (a, first, _) = ordered(2, "delivered", "a_join", "");
    let (b, second, _) = ordered(2, "waiting", "before_delivery", "");
    assert!(first.iter().any(|(s, _)| s == "imported") && second.iter().any(|(s, _)| s == "waiting"));
    assert_eq!(a, b);
}

#[test]
fn region_arm_fresh_symbols() {
    let (base, _) = diamond(1, None);
    let (out, log, _) = ordered(2, "worker_claimed", "a_join", "");
    assert!(log.iter().any(|(s, _)| s == "imported"));
    assert_eq!(out, base);
    assert!(out[0].events.iter().filter(|e| e.contains("DefineConst")).count() >= 3);
}

#[test]
fn region_arm_worker_counts() {
    let (base, _) = diamond(1, None);
    for workers in [1, 2, 4] {
        for _ in 0..3 {
            assert_eq!(diamond(workers, None).0, base);
        }
    }
}

#[test]
fn region_arm_worker_failures() {
    for failure in ["timeout", "error", "cancel"] {
        let (out, log, stats) = ordered(2, "worker_claimed", "a_join", failure);
        assert!(log.iter().any(|(s, _)| s == "failed"));
        assert!(log.iter().all(|(s, _)| s != "imported"));
        assert_eq!(stats["runtime"]["submitted_tasks"], stats["runtime"]["completed_tasks"]);
        if failure == "timeout" {
            assert_eq!(stats["failure_reasons"]["SpeculativeRejectReason::PathTimeout"], 1);
        }
        assert_eq!(out.len(), 2);
        assert_eq!(out.into_iter().flat_map(|o| o.results).collect::<BTreeSet<_>>(), diamond(1, None).0[0].results);
    }
}

#[test]
fn region_arm_rejects_suspended_frame_before_clone() {
    configure_tastic(Tactic::Qfaufbv);
    let mut frame = make_frame(vec![Instr::End]);
    frame.region_arrivals.push(make_frame(vec![Instr::End]));
    assert!(!region_arm::transferable_entry(&frame));
    let ctx = Context::new(Config::new());
    let mut solver = Solver::new(&ctx);
    let flag = solver.declare_const(smtlib::Ty::Bool, info());
    let limits = ExecutionOptions::default().with_path_merging(true);
    let state = TaskState::new().with_execution_options(limits);
    let queue = Worker::new_lifo();
    let result = region_merge::try_region(
        flag,
        0,
        0,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::unlimited(),
        None,
        &SingleForkSink { queue: &queue },
        &mut frame,
        &state,
        &empty_shared_state(),
        &mut solver,
        info(),
    );
    assert!(matches!(result, Ok(region_merge::RegionResult::Suspended)));
    assert_eq!(frame.region_arrivals.len(), 1);
    assert_eq!(solver.transaction_depth(), 0);
}

#[test]
fn region_arm_cancel_wakes_waiter_and_discards_late_arrival() {
    let cell = region_arm::JoinCell::<()>::new();
    assert!(cell.try_claim());
    std::thread::scope(|scope| {
        let waiter = scope.spawn(|| cell.take());
        cell.cancel(ExecError::Stopped("A 已退出".into()));
        assert!(matches!(waiter.join().unwrap(), Err(ExecError::Stopped(_))));
        cell.deliver(Ok(()));
    });
    assert_eq!(cell.state(), region_arm::ArmJobState::Cancelled);
}

#[test]
fn region_arm_function_application_remaps_function_and_argument() {
    let f = Sym::from_u32(3);
    let x = Sym::from_u32(4);
    let remap = crate::smt::SymRemap::from_pairs([(f, x), (x, Sym::from_u32(5))]);
    let actual = remap.exp(&smtlib::Exp::App(f, vec![smtlib::Exp::Var(x)]));
    assert_eq!(actual, smtlib::Exp::App(x, vec![smtlib::Exp::Var(Sym::from_u32(5))]));
}

#[test]
fn region_arm_imports_straight_line_call_and_register_read() {
    let base = diamond_case(1, None, Body::Call, None).0;
    let (out, log, _) = ordered(2, "worker_claimed", "a_join", "call");
    assert!(log.iter().any(|(s, _)| s == "imported"));
    assert_eq!(out, base);
}

#[test]
fn region_arm_wait_excludes_queue_time_and_retains_longer_arm() {
    use super::path_timing::{PathTimeTotals, PathTiming};
    let timing = PathTiming::default();
    let at = Instant::now();
    let ms = Duration::from_millis;
    timing.start_active_at(at, ms(0));
    timing.pause_active_at(at + ms(5), ms(2));
    timing.include_parallel(PathTimeTotals { active_wall: ms(8), executor_cpu: ms(7) });
    timing.start_active_at(at + ms(1000), ms(2));
    let end = timing.snapshot_at(at + ms(1001), ms(3));
    assert_eq!((end.active_wall, end.executor_cpu), (ms(9), ms(8)));
}

/// 真正的寄存器向量读取在 A 产生一项义务，在 B 连续产生两项。
/// 只放宽 B 的下标时，出口必须仍看见第一项可能越界的读取。
#[test]
fn region_arm_imports_deferred_register_indices() {
    check_deferred_indices(false, "region_arm_imports_deferred_register_indices");
}

#[test]
fn region_arm_nested_deferred_indices() {
    check_deferred_indices(true, "region_arm_nested_deferred_indices");
}

fn check_deferred_indices(nested: bool, name: &str) {
    const CHILD: &str = "ISLA_ARM_INDEX_OBLIGATION_TEST";
    if std::env::var_os(CHILD).is_none() {
        let test = format!("executor::tests::region_arm_runtime_tests::{name}");
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test, "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        let checks: Vec<_> = log
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|row| row["kind"] == "region_assert_obligation_check")
            .map(|row| (row["obligations"].as_u64().unwrap(), row["result"].as_str().unwrap().to_owned()))
            .collect();
        assert_eq!(checks, ["Unsat", "Unsat", "Sat", "Sat"].map(|result| (3, result.to_owned())));
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    struct TestSink<'ir> {
        queue: region_arm::ArmQueue<'ir, B64>,
        parallel: bool,
    }
    impl<'ir> region_arm::ArmThreads<'ir, B64> for TestSink<'ir> {
        fn reserve(&self) -> Option<region_arm::ThreadSlot<'_>> {
            Some(region_arm::ThreadSlot { tid: 1, release: Some(Box::new(|| ())) })
        }
    }
    impl<'ir, 'task> ForkSink<'ir, 'task, B64> for TestSink<'ir> {
        fn submit(&self, _: Task<'ir, 'task, B64>) {
            panic!("本区域只有一个汇合点");
        }
        fn arm_scheduler(&self) -> Option<region_arm::Scheduler<'_, 'ir, B64>> {
            self.parallel.then(|| region_arm::Scheduler { threads: self, queue: &self.queue })
        }
    }
    let execute = |parallel, safe| {
        let mut shared = empty_shared_state();
        let flag = test_name(9010);
        let index_a = test_name(9011);
        let index_b = test_name(9012);
        let refs = test_name(9013);
        let regs = [shared.symtab.intern("zarm_r0"), shared.symtab.intern("zarm_r1")];
        let read = |index| {
            Instr::Call(Loc::Id(RETURN), false, READ_REGISTER_FROM_VECTOR, vec![Exp::Id(index), Exp::Id(refs)], info())
        };
        let inner = test_name(9014);
        let mut code = if nested {
            vec![Instr::Jump(Exp::Id(inner), 4, info()), read(index_b), Instr::Goto(5), read(index_b)]
        } else {
            vec![read(index_b), read(index_b)]
        };
        let target = code.len() + 2;
        code.insert(0, Instr::Jump(Exp::Id(flag), target, info()));
        code.extend([Instr::Goto(target + 1), read(index_a), Instr::End]);
        let mut frame = make_frame(code);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let guard = solver.declare_const(smtlib::Ty::Bool, info());
        frame.vars_mut().insert(flag, UVal::Init(Val::Symbolic(guard)));
        if nested {
            let choice = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(inner, UVal::Init(Val::Symbolic(choice)));
        }
        for (name, bounded) in [(index_a, true), (index_b, safe)] {
            let index = solver.declare_bitvector(2, info());
            if bounded {
                solver.assert(smtlib::Exp::Bvult(Box::new(smtlib::Exp::Var(index)), Box::new(smtlib::bits64(2, 2))));
            }
            frame.vars_mut().insert(name, UVal::Init(Val::Symbolic(index)));
        }
        for (n, reg) in regs.into_iter().enumerate() {
            shared.registers.insert(reg, Ty::Bits(8));
            frame.regs_mut().insert(reg, false, UVal::Init(Val::Bits(B64::new(n as u64, 8))));
        }
        frame.lets_mut().insert(refs, UVal::Init(Val::Vector(regs.into_iter().map(Val::Ref).collect())));
        let limits = ExecutionOptions::default().with_path_merging(true);
        let mut state = TaskState::new().with_execution_options(limits);
        let (tx, rx) = std::sync::mpsc::channel();
        let rx = Mutex::new(rx);
        let imported = Arc::new(AtomicUsize::new(0));
        let count = imported.clone();
        state.arm_test_hook = Some(Arc::new(move |point| {
            match point {
                "worker_claimed" => tx.send(()).unwrap(),
                "a_join" => rx.lock().unwrap().recv_timeout(Duration::from_secs(10)).unwrap(),
                "imported" => {
                    count.fetch_add(1, Ordering::Relaxed);
                }
                _ => (),
            }
            Ok(())
        }));
        frame.path_timing.start_active();
        let result = region_merge::try_region(
            guard,
            target,
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &TestSink { queue: region_arm::ArmQueue::new(), parallel },
            &mut frame,
            &state,
            &shared,
            &mut solver,
            info(),
        )
        .unwrap();
        assert_eq!(matches!(result, region_merge::RegionResult::Merged), safe);
        assert_eq!(frame.region_replay.is_some(), !safe, "越界时应按符号断言拒绝");
        assert_eq!(imported.load(Ordering::Relaxed), if parallel { 1 } else { 0 }, "只有顶层 B 臂参与远端导入");
        let (remap, events) = observable_trace(&solver);
        events
            .into_iter()
            .filter(|(e, _)| matches!(e, Event::Smt(..)))
            .map(|(e, g)| format!("{:?}/{:?}", remap.event(e), g.map(|g| remap.exp(g))))
            .collect::<Vec<_>>()
    };
    for safe in [true, false] {
        assert_eq!(execute(false, safe), execute(true, safe), "逐项比较发布的 SMT 事件及其守卫");
    }
}

fn check_nested_b(body: Body, label: &'static str) {
    let expected_records = match body {
        Body::Loop | Body::Nested | Body::NestedAssert => 2,
        Body::ThreeLevels | Body::ThreeLevelsAssert => 3,
        _ => unreachable!("该夹具只覆盖循环和嵌套区域"),
    };
    let (baseline, stats) = diamond_case(1, None, body, None);
    assert_eq!(baseline.len(), 1, "{stats}");
    assert_eq!(baseline[0].records.len(), expected_records, "串行基准的合并记录数：{label}");
    let mut expected =
        BTreeSet::from([(true, true, false), (true, false, true), (false, true, true), (false, false, false)]);
    if matches!(body, Body::ThreeLevels | Body::ThreeLevelsAssert) {
        expected.insert((false, false, true));
    }
    assert_eq!(baseline[0].results, expected);
    let exhausted = Arc::new(AtomicUsize::new(0));
    let denied = exhausted.clone();
    let single = Arc::new(move |point: &str| {
        if point == "no_slot" {
            denied.fetch_add(1, Ordering::Relaxed);
        }
        assert_ne!(point, "context", "没有线程名额时必须留在当前 Solver");
        Ok(())
    });
    assert_eq!(diamond_case(1, Some(single), body, None).0, baseline);
    assert_eq!(exhausted.load(Ordering::Relaxed), 1, "只有顶层区域申请线程名额：{label}");
    assert_eq!(diamond_case(2, None, body, None).0, baseline);
    let (observed, log, _) = ordered(4, "worker_claimed", "a_join", label);
    let imports = log.iter().filter(|(point, _)| point == "imported").count();
    assert_eq!(imports, 1, "并行执行只导入顶层 B 臂：{label}");
    assert_eq!(observed, baseline);
}

#[test]
fn region_arm_nested_two_arms() {
    check_nested_b(Body::Nested, "nested");
}

#[test]
fn region_arm_nested_imports_guarded_assertions() {
    const CHILD: &str = "ISLA_STAGE4_NESTED_ASSERT";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "executor::tests::region_arm_runtime_tests::region_arm_nested_imports_guarded_assertions",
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
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    check_nested_b(Body::NestedAssert, "nested_assert");
    check_nested_b(Body::ThreeLevelsAssert, "three_assert");
}

#[test]
fn region_arm_nested_preserves_repeated_register_reads() {
    let mut baseline = diamond_case(1, None, Body::OrderedReads, None).0;
    let (mut out, log, _) = ordered(4, "worker_claimed", "a_join", "ordered_reads");
    // 多个 worker 可按任意顺序交付终态。按可达输入输出对齐路径，保留每条路径内的事件顺序。
    baseline.sort_by(|a, b| a.results.cmp(&b.results));
    out.sort_by(|a, b| a.results.cmp(&b.results));
    assert_eq!(out, baseline);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].events.iter().filter(|e| e.contains("ReadReg")).count(), 3);
    assert_eq!(log.iter().filter(|(p, _)| p == "imported").count(), 1, "内层读取随顶层 B 臂交付");
}

#[test]
fn region_arm_nested_three_levels() {
    check_nested_b(Body::ThreeLevels, "three");
}

#[test]
fn region_arm_nested_foreach_early_exit() {
    check_nested_b(Body::Loop, "loop");
}

#[test]
fn region_arm_nested_execution_errors_reach_the_caller() {
    if !crate::run_in_test_process(concat!(module_path!(), "::region_arm_nested_execution_errors_reach_the_caller")) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    for (body, error_input) in [
        (Body::ErrorLeaf, (false, true, true)),
        (Body::WriteThenError, (false, false, true)),
        (Body::ErrorInB, (false, false, true)),
    ] {
        let (output, _) = diamond_case(2, None, body, None);
        let error = output.iter().filter(|row| row.results == BTreeSet::from([error_input])).count();
        assert_eq!(error, 1, "{output:?}");
        assert_eq!(output.iter().map(|row| row.results.len()).sum::<usize>(), 4, "{output:?}");
    }
}

#[test]
fn region_arm_nested_error_leaf_reuses_or_retries_register_initials() {
    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::region_arm_nested_error_leaf_reuses_or_retries_register_initials"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: false, ..Default::default() }.configure();
    for overlap in [false, true] {
        let observe_claim = wait_for_arm_claim();
        let points = Arc::new(Mutex::new(Vec::new()));
        let log = points.clone();
        let hook = Arc::new(move |point: &str| {
            observe_claim(point);
            log.lock().unwrap().push(point.to_owned());
            Ok(())
        });
        let (out, _) = diamond_case(4, Some(hook), Body::ErrorInBWithInitials { overlap }, None);
        let points = points.lock().unwrap();
        assert_eq!(points.iter().filter(|p| *p == "serial_retry").count(), usize::from(overlap), "{points:?}");
        assert_eq!(points.iter().filter(|p| *p == "imported_error").count(), usize::from(!overlap), "{points:?}");
        assert_eq!(out.iter().filter(|row| row.results == BTreeSet::from([(false, false, true)])).count(), 1);
        assert_eq!(out.iter().map(|row| row.results.len()).sum::<usize>(), 4);
        assert_eq!(
            out.into_iter().flat_map(|row| row.results).collect::<BTreeSet<_>>(),
            BTreeSet::from([(true, true, false), (true, false, true), (false, true, true), (false, false, true),])
        );
    }
}

#[test]
fn region_arm_nested_loop_observes_cancellation_and_path_deadline() {
    use crate::ir::regions::{Region, RegionKind, RegionPoint};
    let frame = make_frame(vec![Instr::Goto(1), Instr::End]);
    let region = Arc::new(Region {
        branch_pc: 0,
        has_back_edge: false,
        join: RegionPoint::Instruction(1),
        nodes: [0].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let mode = crate::config::MergeMode::Adaptive;
    let mut outer = region_merge::prepare_region_base(&frame, &region, 1, mode, info());
    let cancel = Arc::new(AtomicBool::new(false));
    outer.region_execution.as_mut().unwrap().remote_cancel = Some(region_arm::Cancellation::new(cancel.clone(), None));
    outer.path_timing = path_timing::PathTiming::from_totals(path_timing::PathTimeTotals {
        active_wall: Duration::from_secs(1),
        ..Default::default()
    });
    let loop_region = Arc::new(Region { has_back_edge: true, ..(*region).clone() });
    let mut nested = region_merge::prepare_region_base(&outer, &loop_region, 2, mode, info());
    let execution = nested.region_execution.as_mut().unwrap();
    execution.remote_cancel =
        Some(region_arm::Cancellation::new(Arc::new(AtomicBool::new(false)), execution.remote_cancel.take()));
    cancel.store(true, Ordering::Release);
    assert!(matches!(
        region_merge::step(&mut nested),
        Err(ExecError::SpeculativeReject { reason: SpeculativeRejectReason::IncompatibleState, .. })
    ));
    cancel.store(false, Ordering::Release);
    let context = Context::new(Config::new());
    let result = run_loop(
        1,
        TaskId::fresh(),
        &mut Fraction::one(),
        PathTimeout::from_seconds(Some(1)),
        None,
        &SingleForkSink { queue: &Worker::new_lifo() },
        &mut nested,
        &state,
        &empty_shared_state(),
        &mut Solver::new(&context),
    );
    assert!(matches!(result, Err(ExecError::Timeout)));
}

#[test]
fn region_arm_nested_b_stays_local_with_an_idle_helper() {
    let (idle, wait_idle) = std::sync::mpsc::channel();
    let (claimed, wait_claim) = std::sync::mpsc::channel();
    let wait_idle = Mutex::new(wait_idle);
    let wait_claim = Mutex::new(wait_claim);
    let threads = Arc::new(Mutex::new(Vec::new()));
    let trace = threads.clone();
    let first = AtomicBool::new(true);
    let hook = Arc::new(move |point: &str| {
        let thread = std::thread::current().id();
        trace.lock().unwrap().push((point.to_owned(), thread));
        match point {
            "worker_claimed" => claimed.send(()).unwrap(),
            "context" if first.swap(false, Ordering::Relaxed) => {
                wait_idle.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap();
            }
            "a_join" => wait_claim.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap(),
            "idle_helper" => idle.send(()).unwrap(),
            _ => (),
        }
        Ok(())
    });
    let (observed, _) = diamond_case(2, Some(hook), Body::Nested, None);
    assert_eq!(observed, diamond_case(1, None, Body::Nested, None).0);
    assert_eq!(observed.len(), 1);
    assert_eq!(observed[0].records.len(), 2);
    assert_eq!(
        observed[0].results,
        BTreeSet::from([(true, true, false), (true, false, true), (false, true, true), (false, false, false)])
    );
    let log = threads.lock().unwrap();
    let at = |point| log.iter().filter(move |(p, _)| p == point).map(|(_, id)| *id).collect::<Vec<_>>();
    let claims = at("worker_claimed");
    let joins = at("a_join");
    // 唯一一次派发跨线程执行，唯一一次重放只恢复顶层入口的两个布尔声明。
    assert_eq!((claims.len(), joins.len()), (1, 1));
    assert_ne!(claims[0], joins[0]);
    assert_eq!(at("imported"), [joins[0]]);
    assert_eq!(at("helping").len(), 0);
    let replays: Vec<_> = log.iter().filter_map(|(p, _)| p.strip_prefix("replayed/")).collect();
    assert_eq!(replays, ["2"]);
}

#[test]
fn region_arm_sequential_siblings_use_the_same_worker_at_t2() {
    check_sequential_siblings_reuse();
}

pub(super) fn wait_for_idle_arm_worker() -> impl Fn(&str) {
    let (released, wait) = std::sync::mpsc::channel();
    let wait = Mutex::new(wait);
    move |point| match point {
        "worker_slot_released" => released.send(()).unwrap(),
        "a_join" => wait.lock().unwrap().recv_timeout(Duration::from_secs(5)).expect("远端臂未归还线程名额"),
        _ => (),
    }
}

fn check_sequential_siblings_reuse() {
    configure_tastic(Tactic::Qfaufbv);
    let wait_for_idle = wait_for_idle_arm_worker();
    let workers = Arc::new(Mutex::new(Vec::new()));
    let trace = Arc::clone(&workers);
    let imports = Arc::new(AtomicUsize::new(0));
    let imported = Arc::clone(&imports);
    let hook = Arc::new(move |point: &str| {
        wait_for_idle(point);
        match point {
            "worker_claimed" => {
                trace.lock().unwrap().push(std::thread::current().id());
            }
            "imported" => {
                imported.fetch_add(1, Ordering::Relaxed);
            }
            _ => (),
        }
        Ok(())
    });
    let result = diamond_case(2, Some(hook), Body::SiblingReuse, None).0;
    assert_eq!(result, diamond_case(1, None, Body::SiblingReuse, None).0);
    let workers = workers.lock().unwrap();
    assert_eq!(imports.load(Ordering::Relaxed), 2, "两个 B 后缀都应导入");
    assert_eq!(workers.len(), 2);
    assert_eq!(workers[0], workers[1], "同一任务的两个远端臂应复用执行线程");
}

#[test]
fn region_arm_worker_panic_wakes_parent() {
    let (idle, wait_idle) = std::sync::mpsc::channel();
    let wait_idle = Mutex::new(wait_idle);
    let observe_claim = wait_for_arm_claim();
    let hook = Arc::new(move |point: &str| {
        observe_claim(point);
        match point {
            "idle_helper" => idle.send(()).unwrap(),
            "before_delivery" => {
                wait_idle.lock().unwrap().recv_timeout(Duration::from_secs(5)).unwrap();
                panic!("顶层 B 臂注入 panic");
            }
            _ => (),
        }
        Ok(())
    });
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| diamond(2, Some(hook)))).unwrap_err();
    assert_eq!(panic.downcast_ref::<&str>().copied(), Some("顶层 B 臂注入 panic"));
}

#[test]
#[ignore = "比较同线程数的真实菱形程序墙钟"]
fn region_arm_nested_wall_time() {
    for (name, body) in [("two", Body::Nested), ("three", Body::ThreeLevels)] {
        let baseline = diamond_case(1, None, body, None).0;
        assert_eq!(baseline.len(), 1);
        eprintln!(
            "fixture {name} records={} events={} reads={}",
            baseline[0].records.len(),
            baseline[0].events.len(),
            baseline[0].events.iter().filter(|event| event.contains("ReadReg")).count()
        );
        for round in 0..9 {
            let order = if round % 2 == 0 { [false, true] } else { [true, false] };
            for parallel in order {
                let imported = Arc::new(AtomicUsize::new(0));
                let count = imported.clone();
                let hook = Arc::new(move |point: &str| {
                    if point == "imported" {
                        count.fetch_add(1, Ordering::Relaxed);
                    }
                    Ok(())
                });
                let now = Instant::now();
                let observed = diamond_case(if parallel { 4 } else { 1 }, Some(hook), body, None).0;
                let elapsed = now.elapsed().as_micros();
                assert_eq!(observed, baseline);
                eprintln!("diamond {name} {round} {parallel} {elapsed} {}", imported.load(Ordering::Relaxed));
            }
        }
    }
}

/// 认证线程要求默认 tactic。用子进程隔离测试库的全局求解器配置。
fn certification_fixture_child(test: &str) -> bool {
    const CHILD: &str = "ISLA_STAGE4_CERTIFICATION";
    if std::env::var_os(CHILD).is_some() {
        crate::smt::configure_tastic(crate::smt::Tactic::Default);
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg(format!("executor::tests::region_arm_runtime_tests::{test}"))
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

struct CertificationOutcome {
    leaves: Vec<(u64, u32, bool, u64)>,
    workers: usize,
    chunks: Vec<Vec<u32>>,
    drops: stats::solver_failures::SolverPathDrops,
    panic: Option<String>,
}

fn run_error_certification_fixture(
    leaves: u32,
    slots: usize,
    policy: crate::config::PathFailureAction,
    inject: bool,
    worker_panic: bool,
    execution_limits: &str,
) -> CertificationOutcome {
    struct Sink<'ir, 'task> {
        queue: region_arm::ArmQueue<'ir, B64>,
        slots: AtomicUsize,
        leaves: Mutex<Vec<Task<'ir, 'task, B64>>>,
    }
    impl<'ir, 'task> region_arm::ArmThreads<'ir, B64> for Sink<'ir, 'task> {
        fn reserve(&self) -> Option<region_arm::ThreadSlot<'_>> {
            self.slots.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |free| free.checked_sub(1)).ok()?;
            Some(region_arm::ThreadSlot {
                tid: 1,
                release: Some(Box::new(|| {
                    self.slots.fetch_add(1, Ordering::Relaxed);
                })),
            })
        }
    }
    impl<'ir, 'task> ForkSink<'ir, 'task, B64> for Sink<'ir, 'task> {
        fn submit(&self, task: Task<'ir, 'task, B64>) {
            self.leaves.lock().unwrap().push(task);
        }

        fn arm_scheduler(&self) -> Option<region_arm::Scheduler<'_, 'ir, B64>> {
            Some(region_arm::Scheduler { threads: self, queue: &self.queue })
        }
    }

    use crate::error::{SmtError, Z3QueryFailure, Z3Timeout};

    let shared = SharedState::new(
        Symtab::new(),
        &[],
        IRTypeInfo::new::<B64>(&[]),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let mut config = Config::new();
    config.solver_options.on_unknown = policy;
    let ctx = Context::new(config);
    let mut solver = Solver::new(&ctx);
    let input = solver.declare_const(smtlib::Ty::Bool, info());
    let mut root = make_frame(vec![Instr::End]);
    let entry = checkpoint(&mut solver);
    let config = toml::from_str(execution_limits).unwrap();
    let limits = ExecutionOptions::from_config(&config, &shared.symtab).with_path_merging(true);
    let mut state = TaskState::new().with_execution_options(limits);
    let workers = Arc::new(Mutex::new(HashSet::new()));
    let used = workers.clone();
    let checked = Arc::new(Mutex::new(HashMap::<_, Vec<u32>>::new()));
    let checks = Arc::clone(&checked);
    state.arm_test_hook = Some(Arc::new(move |point| {
        if point == "certification_worker" {
            used.lock().unwrap().insert(std::thread::current().id());
            assert!(!worker_panic, "认证线程注入 panic");
        }
        if let Some(index) = point.strip_prefix("certification_check/") {
            checks.lock().unwrap().entry(std::thread::current().id()).or_default().push(index.parse().unwrap());
        }
        if inject {
            let reason = match point {
                "certification_check/40" => "timeout",
                "certification_check/51" => "canceled",
                _ => return Ok(()),
            };
            let query = Z3QueryFailure {
                reason: reason.into(),
                source_loc: info(),
                purpose: "arm_error",
                wall: Duration::from_millis(5),
                limit: (reason == "timeout").then_some(Duration::from_millis(5)),
            };
            return Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(query))));
        }
        Ok(())
    }));
    let errors = (0..leaves)
        .map(|index| {
            let mut failed = Solver::from_checkpoint(&ctx, entry.clone());
            let positive = smtlib::Exp::Var(input);
            let constraint =
                if index % 3 == 1 { smtlib::Exp::Not(Box::new(positive.clone())) } else { positive.clone() };
            failed.assert(constraint);
            let mut task = root.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut failed));
            task.fork_cond = Some((smtlib::Def::Assert(positive), Event::Fork(0, input, index, info())));
            task.frame.arm_error = Some((ExecError::Type("失败叶".into(), info()), false));
            task
        })
        .collect();
    let sink =
        Sink { queue: region_arm::ArmQueue::new(), slots: AtomicUsize::new(slots), leaves: Mutex::new(Vec::new()) };
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        region_merge::publish_arm_errors(&mut root, errors, &solver, &mut Fraction::one(), &sink, &shared);
    }));
    assert_eq!(sink.slots.load(Ordering::Relaxed), slots);
    let observed: Vec<_> = sink
        .leaves
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|task| {
            let Some((_, Event::Fork(id, _, index, _))) = task.fork_cond else { unreachable!() };
            (id, index, task.frame.arm_error.unwrap().1, task.frame.execution_limit_state.path_signature())
        })
        .collect();
    assert!(observed.iter().all(|(_, _, certified, _)| *certified));
    let count = workers.lock().unwrap().len();
    let drops = shared.execution_stats.solver_path_drops_since(0);
    let panic = outcome.err().map(|panic| {
        panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|text| (*text).to_owned()))
            .unwrap()
    });
    let mut chunks: Vec<_> = checked.lock().unwrap().values().cloned().collect();
    chunks.sort_unstable();
    CertificationOutcome { leaves: observed, workers: count, chunks, drops, panic }
}

#[test]
fn region_arm_error_certification_balances_contiguous_chunks() {
    if !certification_fixture_child("region_arm_error_certification_balances_contiguous_chunks") {
        return;
    }
    use crate::config::PathFailureAction;
    let run = |leaves, slots, config| {
        run_error_certification_fixture(leaves, slots, PathFailureAction::Dead, false, false, config)
    };
    let parallel = run(5, 3, "");
    let serial = run(5, 0, "");
    let one = run(1, 3, "");
    assert_eq!(parallel.chunks, [vec![0, 1], vec![2], vec![3], vec![4]]);
    assert_eq!(serial.chunks, [vec![0, 1, 2, 3, 4]]);
    assert_eq!((parallel.workers, serial.workers, one.workers), (3, 0, 0));
    assert_eq!(parallel.leaves.iter().map(|(_, index, _, _)| *index).collect::<Vec<_>>(), [0, 2, 3]);
    assert_eq!(parallel.leaves, serial.leaves);
    assert_eq!(one.chunks, [vec![0]]);
    assert_eq!(one.leaves.iter().map(|(_, index, _, _)| *index).collect::<Vec<_>>(), [0]);
}

/// 用同一根的失败点交付，覆盖认证为真及被丢弃的叶，并保留实际发布次序。
#[test]
fn region_arm_error_certification_preserves_leaf_order() {
    if !certification_fixture_child("region_arm_error_certification_preserves_leaf_order") {
        return;
    }
    use crate::config::PathFailureAction;

    let run = |leaves, slots, policy, inject, worker_panic| {
        run_error_certification_fixture(leaves, slots, policy, inject, worker_panic, "")
    };
    let serial = run(72, 0, PathFailureAction::Dead, false, false);
    let parallel = run(72, 3, PathFailureAction::Dead, false, false);
    assert_eq!(
        serial.leaves.iter().map(|(_, index, _, _)| *index).collect::<Vec<_>>(),
        (0..72).filter(|index| index % 3 != 1).collect::<Vec<_>>()
    );
    assert_eq!(parallel.leaves, serial.leaves);
    assert_eq!((serial.workers, serial.drops.count, parallel.drops.count), (0, 0, 0));
    assert_eq!((serial.panic, parallel.panic), (None, None));
    assert_eq!(parallel.workers, 3, "大根启动的远端认证线程数");
    assert_eq!(run(12, 3, PathFailureAction::Dead, false, false).workers, 3);

    let serial = run(72, 0, PathFailureAction::Dead, true, false);
    let parallel = run(72, 3, PathFailureAction::Dead, true, false);
    assert_eq!(parallel.leaves, serial.leaves);
    assert_eq!(parallel.drops.count, 2);
    assert_eq!(parallel.drops.first_locations, serial.drops.first_locations);
    assert_eq!(
        parallel.drops.first_locations.iter().map(|drop| drop.reason_unknown.as_deref()).collect::<Vec<_>>(),
        [Some("timeout"), Some("canceled")]
    );
    assert_eq!((serial.panic, parallel.panic), (None, None));

    let serial = run(72, 0, PathFailureAction::Panic, true, false);
    let parallel = run(72, 3, PathFailureAction::Panic, true, false);
    assert_eq!(parallel.leaves, serial.leaves);
    assert_eq!(parallel.panic, serial.panic);
    assert!(parallel.panic.unwrap().contains("reason_unknown=Some(\"timeout\")"));
    let panicked = run(72, 3, PathFailureAction::Dead, false, true);
    assert!(panicked.panic.unwrap().contains("认证线程注入 panic"));
}
