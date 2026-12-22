use super::super::region_memory_write_tests::CountingDevice;
use super::*;
use crate::config::MergeMode;
use crate::ir::regions::{Region, RegionKind, RegionPoint};
use stats::merge_diagnostics::{self as diagnostics, AttemptGuard, FailurePhase};

const DEFERRED_WRITE_BASE: u64 = 0x1000;

#[test]
fn deferred_terminal_call_only_closes_a_proven_dead_loop_arm() {
    let mut shared = empty_shared_state();
    let terminal = shared.symtab.intern("zterminal");
    let exit = Instr::Exit(ExitCause::Explicit, info());
    shared.functions.insert(terminal, (vec![], &Ty::Unit, Box::leak(vec![exit].into_boxed_slice())));
    assert!(shared.effect_summaries()[&terminal].non_returning);
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let frame = make_frame(vec![
        Instr::Jump(input(0), 2, info()),
        Instr::Goto(0),
        Instr::Call(Loc::Id(RETURN), false, terminal, Vec::new(), info()),
        Instr::End,
    ]);
    let region = Arc::new(Region {
        branch_pc: 0,
        join: RegionPoint::FunctionExit,
        has_back_edge: true,
        nodes: [1, 2].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, info());
    enum Case {
        Excluded,
        Reachable,
        NoSmt,
        FailedAssertion,
        Rebound,
        OrdinaryPrefix,
        NestedOnly,
        TerminalExcluded,
        TerminalReachable,
        TerminalUnknown,
        TerminalAssertion,
    }
    for case in [
        Case::Excluded,
        Case::Reachable,
        Case::NoSmt,
        Case::FailedAssertion,
        Case::Rebound,
        Case::OrdinaryPrefix,
        Case::NestedOnly,
        Case::TerminalExcluded,
        Case::TerminalReachable,
        Case::TerminalUnknown,
        Case::TerminalAssertion,
    ] {
        let mut config = Config::new();
        config.solver_options.no_smt = matches!(case, Case::NoSmt | Case::TerminalUnknown);
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let symbol = solver.declare_const(smtlib::Ty::Bool, info());
        let guard = Formula::Var(symbol);
        if matches!(case, Case::Excluded | Case::OrdinaryPrefix | Case::NestedOnly | Case::TerminalExcluded) {
            solver.assert(Formula::Not(Box::new(guard.clone())));
        }
        let root = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| {
            let owner = solver.new_logical_arm(None);
            let mut arm = region_engine::branch_arm(&base, 2, guard.clone(), owner);
            if matches!(
                case,
                Case::TerminalExcluded | Case::TerminalReachable | Case::TerminalUnknown | Case::TerminalAssertion
            ) {
                arm.region_execution.as_mut().unwrap().terminal_exits = true;
            }
            if matches!(case, Case::OrdinaryPrefix | Case::NestedOnly) {
                // 本层尚未汇合。只有整条祖先链都能交付普通续行时，才把拒绝交还给上层。
                arm.region_execution.as_mut().unwrap().verified_prefix = Some(region_merge::prefix_commit::Cut {
                    record_start: 0,
                    resume_in_parent: true,
                    can_resume_normally: matches!(case, Case::OrdinaryPrefix),
                    saw_live_merge: false,
                    rejection: None,
                });
            }
            let tx = solver.start_transaction_with_guard(Some(guard));
            let queue = Worker::new_lifo();
            let result = solver.with_logical_arm(owner, |solver| {
                if matches!(case, Case::Rebound) {
                    // 正文重绑不得改变进入臂时冻结的条件。
                    solver.add(smtlib::Def::DefineConst(symbol, Formula::Bool(false)));
                }
                if matches!(case, Case::FailedAssertion | Case::TerminalAssertion) {
                    // 断言反例可达，只有断言之后的正常续行不可达。
                    solver.defer_assertion(Formula::Bool(false), info());
                }
                run_loop(
                    0,
                    TaskId::fresh(),
                    &mut Fraction::one(),
                    PathTimeout::unlimited(),
                    None,
                    &SingleForkSink { queue: &queue },
                    &mut arm,
                    &state,
                    &shared,
                    solver,
                )
            });
            let live = region_engine::close_arm(result, tx, &mut arm, &shared, solver, info());
            if matches!(case, Case::TerminalReachable | Case::TerminalUnknown) {
                assert!(live.unwrap());
                assert!(matches!(
                    arm.region_execution.unwrap().ordinary_effect,
                    Some(region_merge::ordinary_effect::Frontier::Terminal)
                ));
            } else if matches!(
                case,
                Case::Excluded
                    | Case::FailedAssertion
                    | Case::NestedOnly
                    | Case::TerminalExcluded
                    | Case::TerminalAssertion
            ) {
                assert!(!live.unwrap());
                let expected = if matches!(case, Case::FailedAssertion | Case::TerminalAssertion) {
                    SmtResult::Sat
                } else {
                    SmtResult::Unsat
                };
                assert_eq!(solver.check_deferred_assertions(info()), Some(expected));
            } else {
                assert_eq!(live.unwrap_err().rejection_reason(), Some(SpeculativeRejectReason::RegionEscaped));
            }
            assert!(queue.is_empty());
        });
        solver.rollback_transaction(root);
    }
}

#[test]
fn branch_only_bits_comparison_defers_through_the_region_entry() {
    if rejection_diagnostic_process().is_some() {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let input = test_name(740);
    let condition = test_name(741);
    let temp = test_name(742);
    let other = test_name(743);
    let program = vec![
        Instr::Decl(condition, Ty::Bool, info()),
        Instr::PrimopBinary(Loc::Id(condition), primop::neq_bits, Exp::Id(input), Exp::Id(other), info()),
        Instr::Decl(temp, Ty::Unit, info()),
        Instr::Jump(Exp::Id(condition), 6, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0, 1)), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(1, 1)), info()),
        Instr::End,
    ];
    let mut frame = make_frame(program);
    let sym = solver.declare_const(smtlib::Ty::BitVec(1), info());
    let other_sym = solver.declare_const(smtlib::Ty::BitVec(1), info());
    frame.vars_mut().insert(input, UVal::Init(Val::Symbolic(sym)));
    frame.vars_mut().insert(other, UVal::Init(Val::Symbolic(other_sym)));
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    let before = crate::smt::test_query_count();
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
    assert!(matches!(result, Ok(Run::Finished(Val::Symbolic(_)))));
    assert!(queue.is_empty());
    assert_eq!(frame.region_merge_records().len(), 1);
    assert_eq!(crate::smt::test_query_count() - before, 1, "只有区域出口认证应查询求解器");
}

fn rejection_diagnostic_process() -> Option<Vec<serde_json::Value>> {
    let test_name = std::thread::current().name().unwrap().to_owned();
    let args = ["--exact", &test_name, "--nocapture", "--test-threads=1"];
    if std::env::args_os().skip(1).eq(args.map(std::ffi::OsStr::new)) {
        return None;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stderr}");
    Some(stderr.lines().filter_map(|line| serde_json::from_str(line).ok()).collect())
}

#[test]
fn merged_constructor_branch_defers_to_region_exit() {
    if rejection_diagnostic_process().is_some() {
        return;
    }
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let value = test_name(740);
    let some = test_name(741);
    let none = test_name(742);
    let program = vec![
        Instr::Jump(Exp::Kind(some, Box::new(Exp::Id(value))), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(some, Box::new(Exp::Id(value))), info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(none, Box::new(Exp::Id(value))), info()),
        Instr::End,
    ];
    let mut frame = make_frame(program);
    let selector = solver.declare_const(smtlib::Ty::Bool, info());
    let tag = solver.fresh();
    solver.add_join_definition(
        smtlib::Def::DefineConst(
            tag,
            Formula::Ite(Box::new(Formula::Var(selector)), Box::new(some.to_smt()), Box::new(none.to_smt())),
        ),
        false,
        info(),
    );
    let payloads = [(some, Val::Bits(B64::new(0, 1))), (none, Val::Bits(B64::new(1, 1)))];
    frame.vars_mut().insert(value, UVal::Init(Val::SymbolicCtor(tag, payloads.into_iter().collect())));
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let shared = empty_shared_state();
    let queue = Worker::new_lifo();
    let before = crate::smt::test_query_count();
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
    assert!(matches!(result, Ok(Run::Finished(Val::Symbolic(_)))));
    assert!(queue.is_empty());
    assert_eq!(frame.region_merge_records().len(), 1);
    assert_eq!(crate::smt::test_query_count() - before, 1, "只有区域出口认证应查询求解器");
}

#[test]
fn diagnostics_region_rejection_keeps_the_origin_across_attempts() {
    let Some(rows) = rejection_diagnostic_process() else {
        diagnostics::configure("detail").unwrap();
        let mut shared = empty_shared_state();
        let function = shared.symtab.intern("zreject_origin");
        let mut frame = make_frame(deferred_write_program());
        frame.function_name = function;
        frame.memory_mut().add_region(crate::memory::Region::Custom(
            DEFERRED_WRITE_BASE..DEFERRED_WRITE_BASE + 1,
            Box::new(CountingDevice(Arc::new(AtomicUsize::new(0)))),
        ));
        let region = Arc::new(Region {
            branch_pc: 0,
            join: RegionPoint::Instruction(3),
            has_back_edge: false,
            nodes: [1, 2].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        });
        let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, info());
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let transaction = solver.start_transaction();
        let owner = solver.new_logical_arm(None);
        let mut arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
        let mut root = AttemptGuard::start(1, function, 0, &shared.symtab, info(), &[]);
        let error = {
            let mut child = AttemptGuard::start(1, function, 1, &shared.symtab, info(), &[]);
            let error = arm
                .write_memory(
                    Val::Unit,
                    Val::Bits(B64::new(DEFERRED_WRITE_BASE, 64)),
                    Some(Val::Bits(B64::zeros(8))),
                    None,
                    &mut solver,
                    crate::smt::WriteOpts::default(),
                )
                .unwrap_err();
            child.finish_rejected(FailurePhase::ArmExecution, &error, &error, &shared.symtab);
            error
        };
        root.finish_rejected(FailurePhase::ArmExecution, &error.clone(), &error, &shared.symtab);
        drop(root);
        solver.rollback_transaction(transaction);
        diagnostics::print(&shared.execution_stats);
        return;
    };
    let failure = &rows.iter().find(|row| row["kind"] == "merge_root_end").unwrap()["failure"];
    assert_eq!(failure["subreason"], "host_memory_write");
    assert_eq!(failure["at"]["function"], "reject_origin");
    assert_eq!(failure["at"]["pc"], 2);
    assert_eq!(failure["origin_stage"], "arm_execution");
    assert_eq!(failure["rejection_stage"], "final_delivery");
    assert_eq!(failure["fragment"], 1);
    assert!(failure["rejection_id"].is_number());
    let summary = rows.iter().find(|row| row["kind"] == "merge_value_summary").unwrap();
    assert_eq!(summary["rejection_counts"]["host_memory_write"], 1);
}

fn assert_rejection_origin(
    error: &ExecError,
    shared: &SharedState<B64>,
    subreason: &str,
    function: &str,
    pc: usize,
    stage: &str,
) -> serde_json::Value {
    let mut record = serde_json::json!({});
    diagnostics::attach_rejection(&mut record, error, &shared.symtab, RejectionStage::FinalDelivery);
    assert_eq!(record["subreason"], subreason);
    assert_eq!(record["at"]["function"], function);
    assert_eq!(record["at"]["pc"], pc);
    assert_eq!(record["at"]["location"], serde_json::json!(error.source_loc()));
    assert_eq!(record["origin_stage"], stage);
    record
}

#[test]
fn diagnostics_configured_primitive_keeps_its_extern_name() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::diagnostics_configured_primitive_keeps_its_extern_name"))
    {
        return;
    }
    diagnostics::configure("summary").unwrap();
    let (symtab, mut definitions) = parse_ir_string(
        r#"
val zreset_alias = "test_config_primop" : (%unit) -> %bool
val zreset_caller : (%unit) -> %bool
fn zreset_caller(zu) {
    return = zreset_alias(zu);
    end;
}
"#,
    );
    let mut config = empty_isa_config();
    config
        .const_primops
        .insert("test_config_primop".into(), (Arc::new(|_, _, _| Ok(Val::Bool(false))), primop::Effect::HostIo));
    crate::ir::insert_primops(&mut definitions, &symtab, crate::ir::AssertionMode::Optimistic, &config);
    let function = symtab.lookup("zreset_caller");
    let definitions = Box::leak(definitions.into_boxed_slice());
    let shared = SharedState::new(
        symtab,
        definitions,
        crate::ir::IRTypeInfo::new(definitions),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        vec![],
        vec![],
        vec![],
    );
    let frame = make_frame(vec![Instr::End]);
    let summaries = shared.effect_summaries();
    let error = summaries[&function].rejection.clone().unwrap().error(&frame, RejectionStage::StaticAdmission);
    let record = assert_rejection_origin(&error, &shared, "static_reset", "reset_caller", 0, "static_admission");
    assert_eq!(record["primitive"], "test_config_primop");
}

#[test]
fn diagnostics_host_io_rejections_name_the_instruction() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::diagnostics_host_io_rejections_name_the_instruction")) {
        return;
    }
    diagnostics::configure("summary").unwrap();
    let (symtab, mut definitions) = parse_ir_string(
        r#"
val zprint_alias = "print" : (%string) -> %unit
val zprerr_alias = "prerr_endline" : (%string) -> %unit
val zhost_io_fixture : (%unit) -> %unit
fn zhost_io_fixture(zu) {
    return = zprint_alias("diag");
    return = zprerr_alias("diag");
    end;
}
"#,
    );
    let function = symtab.lookup("zhost_io_fixture");
    let type_info = crate::ir::IRTypeInfo::new(&definitions);
    let shared = crate::init::initialize_architecture(
        &mut definitions,
        symtab,
        type_info,
        &empty_isa_config(),
        crate::ir::AssertionMode::Optimistic,
        false,
    )
    .shared_state;
    let limits = ExecutionOptions::default().with_path_merging(true);
    let state = TaskState::new().with_execution_options(limits);
    let region = Arc::new(Region {
        branch_pc: 0,
        join: RegionPoint::FunctionExit,
        has_back_edge: true,
        nodes: (1..5).collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut frame = make_frame(deferred_write_program());
    frame.function_name = function;
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, info());
    let tx = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
    let check = |error, subreason, pc| {
        let record = assert_rejection_origin(&error, &shared, subreason, "host_io_fixture", pc, "arm_execution");
        assert_eq!(record["reason"], "SpeculativeRejectReason::HostIo");
        assert_eq!(record["fragment"], 1);
    };

    let reset =
        Instr::PrimopReset(Loc::Id(RETURN), Arc::new(|_, _, _| Ok(Val::Unit)), primop::Effect::HostIo, None, info());
    let mut remote = arm.clone();
    let mut remote_body = deferred_write_program();
    remote_body[remote.pc] = reset.clone();
    remote.instrs = Box::leak(remote_body.into_boxed_slice());
    remote.region_execution.as_mut().unwrap().remote_cancel =
        Some(region_arm::Cancellation::new(Arc::new(AtomicBool::new(false)), None));
    check(region_merge::preflight(&mut remote, &state, &shared, &mut solver).unwrap_err(), "static_reset", 2);

    let mut writing = arm.clone();
    crate::memory::install_seq_memory(writing.memory_mut(), 64, &mut solver, true);
    let address = Val::Bits(B64::new(DEFERRED_WRITE_BASE, 64));
    writing.memory_mut().add_region(crate::memory::Region::Custom(
        DEFERRED_WRITE_BASE..DEFERRED_WRITE_BASE + 1,
        Box::new(CountingDevice(Arc::new(AtomicUsize::new(0)))),
    ));
    check(
        writing
            .write_memory(
                Val::Unit,
                address,
                Some(Val::Bits(B64::zeros(8))),
                None,
                &mut solver,
                crate::smt::WriteOpts::default(),
            )
            .unwrap_err(),
        "host_memory_write",
        2,
    );

    solver.rollback_transaction(tx);

    let body = shared.functions[&function].2;
    for (pc, instruction, subreason, primitive) in [
        (0, &body[0], "static_primitive", Some("print")),
        (1, &body[1], "static_primitive", Some("prerr_endline")),
        (7, &reset, "static_reset", None),
    ] {
        let rejection = region_summary::instruction_effect(function, pc, instruction, &shared, &HashMap::new())
            .expect("直接效应必须在区域准入时拒绝")
            .error(&base, RejectionStage::StaticAdmission);
        let record = assert_rejection_origin(&rejection, &shared, subreason, "host_io_fixture", pc, "static_admission");
        assert_eq!(record["primitive"].as_str(), primitive);
    }
}

#[test]
fn deferred_recursion_requires_a_parent_that_can_split() {
    let mut shared = empty_shared_state();
    let function = shared.symtab.intern("zrecursive_rejection_fixture");
    let mut caller = make_frame(vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Call(Loc::Id(RETURN), false, function, vec![], info()),
        Instr::Goto(4),
        Instr::Copy(Loc::Id(RETURN), Exp::Unit, info()),
        Instr::End,
    ]);
    caller.function_name = function;
    shared.functions.insert(function, (vec![], &Ty::Unit, caller.instrs));
    let summaries = shared.effect_summaries();
    let region = region_merge::region(&caller, &shared, summaries, false).unwrap();
    let context = Context::new(Config::new());

    for max_path_depth in [None, Some(10)] {
        let mut limits = ExecutionOptions::default().with_path_merging(true);
        limits.limits.max_path_depth = max_path_depth;
        let state = TaskState::new().with_execution_options(limits);
        let queue = Worker::new_lifo();
        let sink = SingleForkSink { queue: &queue };
        let mut solver = Solver::<B64>::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let tx = solver.start_transaction();
        let owner = solver.new_logical_arm(None);
        let base = region_merge::prepare_region_base(&caller, &region, 1, MergeMode::Adaptive, info());
        let parent = region_engine::branch_arm(&base, 1, Formula::Bool(true), owner);
        let mut callee = parent.new_call(function, &[], &Ty::Unit, None, caller.instrs);
        Arc::make_mut(&mut callee.backtrace).push((function, 1));
        callee.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
        let result = solver.with_logical_arm(owner, |solver| {
            solver.with_deferred_region_queries(|solver| {
                region_merge::try_region(
                    condition,
                    3,
                    0,
                    TaskId::fresh(),
                    &mut Fraction::one(),
                    PathTimeout::unlimited(),
                    None,
                    &sink,
                    &mut callee,
                    &state,
                    &shared,
                    solver,
                    info(),
                )
            })
        });
        match (max_path_depth, result) {
            (None, Ok(region_merge::RegionResult::Separate { reason, merged_groups: false })) => {
                assert_eq!(reason, SpeculativeRejectReason::RecursiveEffect);
                assert_eq!(callee.region_arrivals.iter().map(|arm| arm.pc).collect::<Vec<_>>(), [3, 1]);
            }
            (Some(_), Err(error)) => {
                assert_eq!(error.rejection_reason(), Some(SpeculativeRejectReason::RecursiveEffect));
                assert!(callee.region_arrivals.is_empty());
            }
            _ => panic!("递归前沿必须服从父区域的路径深度限制"),
        }
        assert_eq!(callee.pc, 0);
        assert!(queue.is_empty());
        solver.rollback_transaction(tx);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeferredWriteWidths {
    Positive,
    ZeroExcluded,
}

fn deferred_write_program() -> Vec<Instr<Name, B64>> {
    let data = test_name(2260);
    let written = test_name(2261);
    let read_back = test_name(2262);
    let address = Exp::Bits(B64::new(DEFERRED_WRITE_BASE, 64));
    vec![
        Instr::Jump(input(0), 2, info()),
        Instr::Goto(3),
        Instr::PrimopVariadic(
            Loc::Id(written),
            primop::variadic_primops()["platform_write_mem"],
            vec![Exp::Unit, Exp::I128(64), address.clone(), Exp::I128(2), Exp::Id(data)],
            info(),
        ),
        Instr::PrimopVariadic(
            Loc::Id(read_back),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), address, Exp::I128(2)],
            info(),
        ),
        Instr::Copy(
            Loc::Id(RETURN),
            Exp::Call(Op::Eq, vec![Exp::Id(read_back), Exp::Bits(B64::new(0x3412, 16))]),
            info(),
        ),
        Instr::End,
    ]
}

fn deferred_write_inputs(frame: &mut LocalFrame<B64>, solver: &mut Solver<B64>, widths: DeferredWriteWidths) {
    use smtlib::{bits64, Exp::*, Ty};
    let input_symbol = |id| match frame.vars()[&test_name(id)] {
        UVal::Init(Val::Symbolic(symbol)) => symbol,
        _ => panic!("夹具输入必须是已声明的符号布尔值"),
    };
    let zero_width = input_symbol(901);
    let wide = input_symbol(902);
    if widths == DeferredWriteWidths::ZeroExcluded {
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(1)), Box::new(Ty::Bool)), info());
        let select = |index| Select(Box::new(Var(array)), Box::new(index));
        solver.assert(select(bits64(0, 1)));
        solver.assert(Not(Box::new(select(Ite(
            Box::new(Var(zero_width)),
            Box::new(bits64(0, 1)),
            Box::new(bits64(1, 1)),
        )))));
    }
    let positive =
        Ite(Box::new(Var(wide)), Box::new(crate::primop_util::smt_i128(16)), Box::new(crate::primop_util::smt_i128(8)));
    let len = if widths == DeferredWriteWidths::Positive {
        positive
    } else {
        Ite(Box::new(Var(zero_width)), Box::new(crate::primop_util::smt_i128(0)), Box::new(positive))
    };
    let len = solver.define_const(len, info());
    let data = solver.define_bitvector(bits64(0x3412, 16), info());
    frame.vars_mut().insert(test_name(2260), UVal::Init(Val::SymBits { data, len, cap: 16 }));
    frame.vars_mut().insert(test_name(2261), UVal::Init(Val::Bool(false)));
    frame.vars_mut().insert(test_name(2262), UVal::Init(Val::Bits(B64::zeros(16))));
    frame.memory_mut().add_zero_region(DEFERRED_WRITE_BASE..DEFERRED_WRITE_BASE + 2);
    crate::memory::install_seq_memory(frame.memory_mut(), 64, solver, true);
}

#[test]
fn deferred_rejected_width_arm_is_reclaimed() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::deferred_rejected_width_arm_is_reclaimed")) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, lazy_z3_scope: true, ..Default::default() }.configure();
    run_deep_region_test(|| {
        let shared = empty_shared_state();
        for widths in [DeferredWriteWidths::Positive, DeferredWriteWidths::ZeroExcluded] {
            let run = |merge| {
                paths_with_solver_state(
                    deferred_write_program(),
                    &shared,
                    3,
                    ExecutionOptions::default().with_path_merging(merge),
                    crate::memory::Memory::new(),
                    |frame, solver| deferred_write_inputs(frame, solver, widths),
                    false,
                )
            };
            let (ordinary, _, _) = run(false);
            let before = Solver::<B64>::test_split_recomputations();
            let (merged, _, rejections) = run(true);
            assert_eq!(Solver::<B64>::test_split_recomputations(), before, "互补片段应沿用已拆分的长度候选");
            assert_eq!((ordinary.len(), merged.len()), (3, 1));
            assert!(rejections.get(SpeculativeRejectReason::HostIo.to_string()).is_none(), "{rejections:?}");
            let mut writes: Vec<_> = merged[0]
                .checkpoint
                .trace()
                .as_ref()
                .unwrap()
                .events_with_guards_rev()
                .filter_map(|(event, guard)| match event {
                    Event::WriteMem { bytes, .. } => Some((*bytes, guard.is_some())),
                    _ => None,
                })
                .collect();
            writes.sort_unstable();
            assert_eq!(writes, [(1, true), (2, true)]);
            let context = Context::new(Config::new());
            for branch in [false, true] {
                for zero_width in [false, true] {
                    for wide in [false, true] {
                        let observe = |paths: &[Path]| {
                            paths
                                .iter()
                                .filter_map(|path| {
                                    let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
                                    for (id, value) in [(900, branch), (901, zero_width), (902, wide)] {
                                        let UVal::Init(Val::Symbolic(symbol)) = path.variables[&test_name(id)] else {
                                            panic!("夹具必须保留输入")
                                        };
                                        solver.assert(Formula::Eq(
                                            Box::new(Formula::Var(symbol)),
                                            Box::new(Formula::Bool(value)),
                                        ));
                                    }
                                    if solver.check_sat(info()).is_unsat().unwrap() {
                                        return None;
                                    }
                                    let mut model = crate::smt::Model::new(&mut solver);
                                    model.set_complete_model(true);
                                    let write_widths = path
                                        .checkpoint
                                        .trace()
                                        .as_ref()
                                        .unwrap()
                                        .events_with_guards_rev()
                                        .filter_map(|(event, guard)| {
                                            let Event::WriteMem { bytes, .. } = event else { return None };
                                            let enabled = guard.is_none_or(|guard| {
                                                model.get_exp(guard).unwrap().unwrap_exp() == Formula::Bool(true)
                                            });
                                            enabled.then_some(*bytes)
                                        })
                                        .collect::<Vec<_>>();
                                    Some((model.get_val(&path.value).unwrap(), write_widths))
                                })
                                .collect::<Vec<_>>()
                        };
                        let expected = if zero_width && widths == DeferredWriteWidths::ZeroExcluded {
                            Vec::new()
                        } else {
                            let writes = if branch { vec![if wide { 2 } else { 1 }] } else { Vec::new() };
                            vec![(Val::Bool(branch && wide), writes)]
                        };
                        assert_eq!(observe(&ordinary), expected);
                        assert_eq!(observe(&merged), expected);
                    }
                }
            }
        }
    });
}

fn admit_structure() {
    crate::config::RegionOptions::default().configure();
}

#[test]
fn nested_region_merges_without_repeating_parent_effects() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::nested_region_merges_without_repeating_parent_effects")) {
        return;
    }
    admit_structure();
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let touched = Arc::new(AtomicUsize::new(0));
        let counter = touched.clone();
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(8),
            Instr::PrimopReset(
                Loc::Id(RETURN),
                Arc::new(move |_, _, solver| {
                    counter.fetch_add(1, Ordering::Relaxed);
                    solver.cycle_count();
                    Ok(Val::Unit)
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
            Instr::Jump(input(1), 7, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::Goto(8),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::End,
        ];
        let ordinary = paths(program.clone(), &shared, 2, false);
        assert_eq!(touched.swap(0, Ordering::Relaxed), 1);
        let resumed = paths(program, &shared, 2, true);
        assert_eq!(equivalent_paths(&ordinary, &resumed, 2, true), (3, 1));
        assert_eq!(touched.load(Ordering::Relaxed), 1, "内层合并只执行一次父臂");
        assert_eq!(resumed[0].events.iter().filter(|event| event.is_cycle()).count(), 1);
        assert_eq!(resumed[0].records.len(), 2);
        assert_eq!(
            resumed[0].records.iter().map(|record| (record.branch_pc, record.depth)).collect::<Vec<_>>(),
            [(4, 2), (0, 1)]
        );
    });
}

#[test]
fn structural_rejection_and_its_negative_cache_hit_keep_both_parent_branches() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::structural_rejection_and_its_negative_cache_hit_keep_both_parent_branches"
    )) {
        return;
    }
    admit_structure();
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let child = shared.symtab.intern("zadmission_exception_branch");
        let body = vec![
            Instr::Jump(Exp::Id(HAVE_EXCEPTION), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::End,
        ];
        shared
            .functions
            .insert(child, (vec![(HAVE_EXCEPTION, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let call = |operand| Instr::Call(Loc::Id(RETURN), false, child, vec![operand], info());
        let program =
            vec![Instr::Jump(input(0), 3, info()), call(input(1)), Instr::Goto(4), call(input(2)), Instr::End];
        let ordinary = paths(program.clone(), &shared, 3, false);
        let resumed = paths(program, &shared, 3, true);
        assert_eq!(equivalent_paths(&ordinary, &resumed, 3, true), (4, 1));
        assert_eq!(resumed[0].records.len(), 4, "结构拒绝复用负缓存后的合并记录数");
        assert!(resumed[0].records.iter().all(|record| record.function == TOP_LEVEL_LET));
        assert_eq!(shared.execution_stats.merge_json()["negative_cache_hits"], 1);
        let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
        let rows = rejected["top"].as_array().unwrap();
        assert_eq!(rows.len(), 1, "{rejected}");
        assert_eq!(rows[0]["function"], "admission_exception_branch");
        assert_eq!(rows[0]["branch_pc"], 0);
        assert_eq!(rows[0]["target_pc"], 0);
        assert_eq!(rows[0]["reason"], serde_json::json!(SpeculativeRejectReason::ExceptionCheck));
        assert_eq!(rows[0]["count"], 2);
    });
}

#[test]
fn explicit_off_splits_without_attempting_to_merge_the_child() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::explicit_off_splits_without_attempting_to_merge_the_child"
    )) {
        return;
    }
    crate::config::RegionOptions::default().configure();
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let callee = shared.symtab.intern("zadmission_explicit_off");
        let guard = test_name(2280);
        let body = vec![
            Instr::Jump(Exp::Id(guard), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ];
        shared.functions.insert(callee, (vec![(guard, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::Goto(4),
            Instr::Call(Loc::Id(RETURN), false, callee, vec![input(1)], info()),
            Instr::End,
        ];
        let ordinary = paths(program.clone(), &shared, 2, false);
        let limits = policy_limits(&shared, vec![(callee, crate::config::MergeMode::Off)]).with_path_merging(true);
        let resumed = paths_with_state(program, &shared, 2, limits, crate::memory::Memory::new(), |_| ());
        assert_eq!(equivalent_paths(&ordinary, &resumed, 2, true), (3, 1));
        assert_eq!(shared.execution_stats.merge_json()["attempts"], 1);
        let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
        assert_eq!(rejected["top"][0]["function"], "admission_explicit_off");
        assert_eq!(rejected["top"][0]["reason"], serde_json::json!(SpeculativeRejectReason::PolicyOff));
    });
}

#[test]
fn direct_reset_preflight_rechecks_shared_branch_on_each_path() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut shared = empty_shared_state();
    shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
    let function = shared.symtab.intern("zdirect_reset_preflight");
    let enabled = test_name(2300);
    let program = vec![
        Instr::Jump(input(0), 3, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Jump(Exp::Id(enabled), 6, info()),
        Instr::Goto(7),
        Instr::PrimopReset(
            Loc::Id(RETURN),
            Arc::new(|_, _, _| panic!("不可回滚的原语在推演中不得执行")),
            primop::Effect::HostIo,
            None,
            info(),
        ),
        Instr::End,
    ];
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let queue = Worker::new_lifo();
    let sink = SingleForkSink { queue: &queue };
    // 同一缓存键按两种顺序访问，覆盖死臂通过和活臂拒绝之间的相互影响。
    for reachable in [true, false, true, false] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let condition = solver.declare_const(smtlib::Ty::Bool, info());
        let mut frame = make_frame(program.clone());
        frame.function_name = function;
        frame.vars_mut().insert(test_name(900), UVal::Init(Val::Symbolic(condition)));
        frame.vars_mut().insert(enabled, UVal::Init(Val::Bool(reachable)));
        let result = region_merge::try_region(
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
        if reachable {
            assert!(matches!(result, region_merge::RegionResult::Rejected));
            assert_eq!(frame.pc, 0);
        } else {
            assert!(matches!(result, region_merge::RegionResult::Merged));
            assert_eq!(frame.pc, 7);
            assert_eq!(frame.region_merge_records().len(), 1);
        }
    }
    assert!(state.region_negative_cache.lock().unwrap().is_empty(), "动态拒绝不能进入静态负缓存");
    assert!(queue.is_empty());
    let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
    assert_eq!(rejected["total"], 2);
    assert_eq!(rejected["top"][0]["rejected_function"], "direct_reset_preflight");
    assert_eq!(rejected["top"][0]["target_pc"], 6);
    assert_eq!(rejected["top"][0]["reason"], serde_json::json!(SpeculativeRejectReason::HostIo));
}

fn assert_guarded_read_values(paths: &[Path], expected: [B64; 2]) {
    use smtlib::Exp::{Bool, Eq, Neq, Var};
    for (direction, expected) in [false, true].into_iter().zip(expected) {
        let mut feasible = 0;
        for path in paths {
            let context = Context::new(Config::new());
            let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
            let UVal::Init(Val::Symbolic(input)) = path.variables[&test_name(900)] else {
                panic!("预期符号分支条件")
            };
            solver.assert(Eq(Box::new(Var(input)), Box::new(Bool(direction))));
            if solver.check_sat(info()).is_unsat().unwrap() {
                continue;
            }
            feasible += 1;
            let value = smt_value(&path.value, info()).unwrap();
            let wrong = Neq(Box::new(value), Box::new(crate::primop_util::smt_sbits(expected)));
            assert!(solver.check_sat_with(&wrong, info()).is_unsat().unwrap(), "输入 {direction} 的读值错误");
        }
        assert_eq!(feasible, 1, "输入 {direction} 必须恰好到达一条完成路径");
    }
}

fn check_custom_read_merge(read_in_arms: bool) {
    use crate::executor::frame::tests::CountingReader;
    use crate::memory::Memory;

    let address = test_name(2281);
    let first = 0x1000;
    let second = if read_in_arms { 0x1008 } else { first };
    let copy_address = |value| Instr::Copy(Loc::Id(address), Exp::Bits(B64::new(value, 64)), info());
    let read = |address| {
        Instr::PrimopVariadic(
            Loc::Id(RETURN),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), address, Exp::I128(8)],
            info(),
        )
    };
    let program = if read_in_arms {
        vec![
            Instr::Jump(input(0), 3, info()),
            read(Exp::Bits(B64::new(first, 64))),
            Instr::Goto(4),
            read(Exp::Bits(B64::new(second, 64))),
            Instr::End,
        ]
    } else {
        vec![
            Instr::Decl(address, Ty::Bits(64), info()),
            Instr::Jump(input(0), 4, info()),
            copy_address(first),
            Instr::Goto(5),
            copy_address(second),
            read(Exp::Id(address)),
            Instr::End,
        ]
    };
    let expected = [first, second].map(|value| B64::new(value, 64));
    let shared = empty_shared_state();
    let reader = CountingReader::for_address_reads();
    let mut memory = Memory::new();
    memory.add_region(crate::memory::Region::Custom(first..second + 8, Box::new(reader.clone())));
    let ordinary = paths_with_memory(program.clone(), &shared, 1, false, memory.clone());
    assert_eq!(ordinary.len(), 2);
    assert_guarded_read_values(&ordinary, expected);
    assert_eq!(reader.take_read_count(), 2);

    for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
        let mut limits = ExecutionOptions::default().with_path_merging(true);
        limits.path_merge.merge_strategy = strategy;
        let merged = paths_with_state(program.clone(), &shared, 1, limits, memory.clone(), |_| ());
        assert_eq!(merged.len(), 1, "{strategy:?}");
        assert!(merged[0].records.iter().any(|record| record.outcome == RegionRecordOutcome::Merged));
        assert_guarded_read_values(&merged, expected);
        let reads = 1 + usize::from(read_in_arms);
        assert_eq!(merged[0].events.iter().filter(|event| event.is_memory_read()).count(), reads);
        assert_eq!(reader.take_read_count(), reads as u64);
    }
}

#[test]
fn custom_read_in_continuation_calls_once() {
    check_custom_read_merge(false);
}

#[test]
fn custom_reads_in_arms_keep_guarded_values() {
    check_custom_read_merge(true);
}

#[test]
fn constrained_read_in_continuation_allows_merge() {
    let mut memory = crate::memory::Memory::new();
    let address = 0x1000;
    let byte = B64::new(0x5a, 8);
    memory.add_region(crate::memory::Region::Constrained(
        address..address + 1,
        Arc::new(move |solver| solver.define_const(crate::primop_util::smt_sbits(byte), info())),
    ));
    let data = test_name(2281);
    let copy_bool = |value| Instr::Copy(Loc::Id(RETURN), Exp::Bool(value), info());
    let program = vec![
        Instr::Decl(data, Ty::Bits(8), info()),
        Instr::Jump(input(0), 4, info()),
        copy_bool(false),
        Instr::Goto(5),
        copy_bool(true),
        Instr::PrimopVariadic(
            Loc::Id(data),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Bits(B64::new(address, 64)), Exp::I128(1)],
            info(),
        ),
        Instr::Copy(
            Loc::Id(RETURN),
            Exp::Call(Op::And, vec![Exp::Id(RETURN), Exp::Call(Op::Eq, vec![Exp::Id(data), Exp::Bits(byte)])]),
            info(),
        ),
        Instr::End,
    ];
    let shared = empty_shared_state();
    let run = |merge| paths_with_memory(program.clone(), &shared, 1, merge, memory.clone());
    let ordinary = run(false);
    let merged = run(true);
    assert_eq!(equivalent_paths(&ordinary, &merged, 1, true), (2, 1));
    assert!(merged[0].records.iter().any(|record| {
        record.outcome == RegionRecordOutcome::Merged
            && record.branch_pc == 1
            && record.join == RegionPoint::Instruction(5)
    }));
    assert_eq!(merged[0].events.iter().filter(|event| event.is_memory_read()).count(), 1);
}

#[test]
fn explicit_exit_and_unfiltered_nonreturning_call_keep_their_terminal_frontier() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::explicit_exit_and_unfiltered_nonreturning_call_keep_their_terminal_frontier"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, ..Default::default() }.configure();
    run_deep_region_test(|| {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        for call_terminal in [false, true] {
            let mut shared = empty_shared_state();
            shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
            let callee = shared.symtab.intern("zadmission_terminal");
            let exit = Instr::Exit(ExitCause::Explicit, info());
            shared.functions.insert(callee, (vec![], &Ty::Unit, Box::leak(vec![exit.clone()].into_boxed_slice())));
            let visits = Arc::new(AtomicUsize::new(0));
            let prefix_counter = visits.clone();
            let copy_bool = |value| Instr::Copy(Loc::Id(RETURN), Exp::Bool(value), info());
            let program = vec![
                Instr::Jump(input(0), 3, info()),
                copy_bool(false),
                Instr::Goto(9),
                Instr::Jump(input(1), 6, info()),
                copy_bool(false),
                Instr::Goto(7),
                copy_bool(true),
                Instr::PrimopReset(
                    Loc::Id(RETURN),
                    Arc::new(move |_, _, solver| {
                        prefix_counter.fetch_add(1, Ordering::Relaxed);
                        solver.cycle_count();
                        Ok(Val::Unit)
                    }),
                    primop::Effect::Pure,
                    None,
                    info(),
                ),
                if call_terminal { Instr::Call(Loc::Id(RETURN), false, callee, vec![], info()) } else { exit },
                Instr::End,
            ];
            let run = |merge| {
                let context = Context::new(Config::new());
                let mut solver = Solver::new(&context);
                let mut frame = make_frame(program.clone());
                frame.function_name = TOP_LEVEL_LET;
                for index in 0..2 {
                    let guard = solver.declare_const(smtlib::Ty::Bool, info());
                    frame.vars_mut().insert(test_name(900 + index), UVal::Init(Val::Symbolic(guard)));
                }
                let limits = ExecutionOptions::default().with_path_merging(merge);
                let state = TaskState::new().with_execution_options(limits);
                let outcomes = Mutex::new((0, 0));
                start_single(
                    frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver)),
                    &shared,
                    &outcomes,
                    &|_, _, result, _, solver, outcomes| match result {
                        Ok((Run::Finished(Val::Bool(false)), _)) => outcomes.lock().unwrap().0 += 1,
                        Ok((Run::Exit, frame)) => {
                            assert_eq!(solver.transaction_depth(), 0);
                            assert_eq!(solver.trace().to_vec().iter().filter(|event| event.is_cycle()).count(), 1);
                            if merge {
                                assert!(frame.region_merge_records.iter().any(|record| record.branch_pc == 3));
                            }
                            outcomes.lock().unwrap().1 += 1;
                        }
                        _ => panic!("夹具必须保留普通返回和显式终止"),
                    },
                );
                outcomes.into_inner().unwrap()
            };
            assert_eq!(run(false), (1, 2));
            assert_eq!(visits.swap(0, Ordering::Relaxed), 2);
            assert_eq!(run(true), (1, 1));
            assert_eq!(visits.load(Ordering::Relaxed), 1, "终止前的已认证汇合不能重跑");
            assert!(shared.execution_stats.arm_unsupported_json(&shared.symtab)["top"].as_array().unwrap().is_empty());
        }
    });
}

#[test]
fn region_admission_rejects_reachable_nonrollback_callback() {
    run_deep_region_test(|| {
        for strategy in [crate::config::MergeStrategy::Recursive, crate::config::MergeStrategy::Flat] {
            let mut shared = empty_shared_state();
            shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
            let calls = Arc::new(AtomicUsize::new(0));
            let observed = calls.clone();
            let program = vec![
                Instr::Jump(input(0), 3, info()),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
                Instr::Goto(4),
                Instr::PrimopReset(
                    Loc::Id(RETURN),
                    Arc::new(move |_, _, solver| {
                        assert_eq!(solver.transaction_depth(), 0, "不可回滚的回调只能由普通入口执行");
                        observed.fetch_add(1, Ordering::Relaxed);
                        Ok(Val::Bool(true))
                    }),
                    primop::Effect::HostIo,
                    None,
                    info(),
                ),
                Instr::End,
            ];
            let off = paths(program.clone(), &shared, 1, false);
            assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
            let mut limits = ExecutionOptions::default().with_path_merging(true);
            limits.path_merge.merge_strategy = strategy;
            let merged = paths_with_state(program, &shared, 1, limits, crate::memory::Memory::new(), |_| ());
            assert_eq!(equivalent_paths(&off, &merged, 1, true), (2, 2));
            assert_eq!(calls.load(Ordering::Relaxed), 1);
            assert!(merged.iter().all(|path| path.records.is_empty()));
            let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
            assert_eq!(rejected["top"][0]["branch_pc"], 0);
            assert_eq!(rejected["top"][0]["target_pc"], 3);
            assert_eq!(rejected["top"][0]["reason"], serde_json::json!(SpeculativeRejectReason::HostIo));
        }
    });
}

// helper 的返回值完全来自 IR 中的字面常量。独立构造每次缓存实验的共享架构。
fn force_admission_model(constant: bool) -> (SharedState<'static, B64>, Name) {
    let mut shared = empty_shared_state();
    let helper = shared.symtab.intern("zforce_admission_constant");
    let candidate = shared.symtab.intern("zforce_admission_candidate");
    let flag = test_name(2300);
    let helper_body = vec![Instr::Copy(Loc::Id(RETURN), Exp::Bool(constant), info()), Instr::End];
    shared.functions.insert(helper, (Vec::new(), &Ty::Bool, Box::leak(helper_body.into_boxed_slice())));
    let candidate_body = vec![
        Instr::Decl(flag, Ty::Bool, info()),
        Instr::Call(Loc::Id(flag), false, helper, Vec::new(), info()),
        Instr::Jump(input(0), 5, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
        Instr::Goto(9),
        Instr::Jump(Exp::Id(flag), 8, info()),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
        Instr::Goto(9),
        Instr::Goto(8),
        Instr::End,
    ];
    shared.functions.insert(
        candidate,
        (vec![(test_name(900), &Ty::Bool)], &Ty::Bool, Box::leak(candidate_body.into_boxed_slice())),
    );
    (shared, candidate)
}

fn admit_forced_region(
    shared: &SharedState<'static, B64>,
    candidate: Name,
) -> Result<(Arc<crate::ir::regions::Region>, Vec<crate::ir::regions::RegionPoint>), ExecError> {
    let (args, result, body) = &shared.functions[&candidate];
    let mut frame = LocalFrame::new(candidate, args, result, None, body);
    frame.pc = 2;
    let summaries = shared.effect_summaries();
    let region = region_merge::region(&frame, shared, summaries, false)?;
    let cache = shared.function_regions.lock().unwrap();
    let successors = cache[&(candidate, false)].cfg().successors(5).map(|(target, _)| target).collect();
    Ok((region, successors))
}

#[test]
fn region_admission_force_and_adaptive_share_constant_information() {
    use crate::config::MergeMode;
    use crate::ir::regions::RegionPoint::Instruction;

    run_deep_region_test(|| {
        let run = |shared: &SharedState<'static, B64>, candidate| {
            paths(
                vec![Instr::Call(Loc::Id(RETURN), false, candidate, vec![input(0)], info()), Instr::End],
                shared,
                1,
                true,
            )
        };
        let preflight = |shared, candidate| {
            validate_force_regions(shared, &policy_limits(shared, vec![(candidate, MergeMode::Force)]).path_merge)
        };
        let (cold, candidate) = force_admission_model(false);
        let expected = admit_forced_region(&cold, candidate).unwrap();
        assert_eq!(expected.0.nodes.iter().copied().collect::<Vec<_>>(), [3, 4, 5, 6, 7]);
        assert_eq!(expected.0.join, Instruction(9));
        assert_eq!(expected.1, [Instruction(6)]);
        let cold_leaf_count = run(&cold, candidate).len();

        let (force_first, candidate) = force_admission_model(false);
        let force_preflight = preflight(&force_first, candidate);
        let force_shape = admit_forced_region(&force_first, candidate);
        let force_leaf_count = run(&force_first, candidate).len();

        let (adaptive_first, candidate) = force_admission_model(false);
        let adaptive_leaf_count = run(&adaptive_first, candidate).len();
        let adaptive_preflight = preflight(&adaptive_first, candidate);
        let adaptive_shape = admit_forced_region(&adaptive_first, candidate).unwrap();

        assert_eq!(cold_leaf_count, 1);
        assert_eq!(adaptive_leaf_count, 1);
        assert_eq!(adaptive_shape, expected);
        assert!(adaptive_preflight.is_ok(), "{adaptive_preflight:?}");
        assert!(
            force_preflight.is_ok() && force_shape.as_ref().is_ok_and(|shape| shape == &expected) && force_leaf_count == 1,
            "Force 预检先填后的裁边、节点、汇合点和叶数须与普通入口一致。预检 {force_preflight:?}，结构 {force_shape:?}，叶数 {force_leaf_count}"
        );
    });
}

#[test]
fn region_admission_force_rejects_reachable_back_edge() {
    use crate::config::MergeMode;
    let (shared, candidate) = force_admission_model(true);
    let limits = policy_limits(&shared, vec![(candidate, MergeMode::Force)]);
    let error = validate_force_regions(&shared, &limits.path_merge).unwrap_err();
    let diagnostic: serde_json::Value = serde_json::from_str(&error).unwrap();
    assert_eq!(diagnostic["function"], "force_admission_candidate");
    assert_eq!(diagnostic["branch_pc"], 2);
    assert_eq!(diagnostic["reason"], "SpeculativeRejectReason::NoJoin");
}

#[test]
fn memory_callback_in_continuation_uses_merged_address() {
    use crate::config::MergeStrategy::{Flat, Recursive};
    use crate::memory::{Memory, MemoryCallbacks, Region};
    use crate::smt::ReadOpts;

    #[derive(Clone, Debug)]
    struct Reads(Arc<Mutex<Vec<Val<B64>>>>);
    impl MemoryCallbacks<B64> for Reads {
        fn symbolic_read(
            &self,
            _: &[Region<B64>],
            solver: &mut Solver<B64>,
            _: &Val<B64>,
            address: &Val<B64>,
            bytes: u32,
            _: &Option<Val<B64>>,
            _: &ReadOpts,
        ) -> (Val<B64>, bool) {
            assert_eq!(bytes, 1);
            self.0.lock().unwrap().push(address.clone());
            let address = smt_value(address, info()).unwrap();
            let value = solver.define_const(Formula::Extract(7, 0, Box::new(address)), info());
            (Val::Symbolic(value), false)
        }

        fn symbolic_write(
            &mut self,
            _: &[crate::memory::Region<B64>],
            _: &mut Solver<B64>,
            _: Sym,
            _: &crate::memory::WriteRequest<B64>,
        ) -> Result<bool, ExecError> {
            panic!("本夹具只读内存")
        }
    }

    let address = test_name(2300);
    let set_address = |value| Instr::Copy(Loc::Id(address), Exp::Bits(B64::new(value, 64)), info());
    let program = vec![
        Instr::Decl(address, Ty::Bits(64), info()),
        Instr::Jump(input(0), 4, info()),
        set_address(0x1011),
        Instr::Goto(5),
        set_address(0x1022),
        Instr::PrimopVariadic(
            Loc::Id(RETURN),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Id(address), Exp::I128(1)],
            info(),
        ),
        Instr::End,
    ];
    let addresses = Arc::new(Mutex::new(Vec::new()));
    let mut memory = Memory::new();
    memory.set_client_info(Box::new(Reads(addresses.clone())));
    let shared = empty_shared_state();
    for (merge, strategy) in [(false, Recursive), (true, Recursive), (true, Flat)] {
        let mut limits = ExecutionOptions::default().with_path_merging(merge);
        limits.path_merge.merge_strategy = strategy;
        let paths = paths_with_state(program.clone(), &shared, 1, limits, memory.clone(), |_| ());
        assert_eq!(paths.len(), if merge { 1 } else { 2 }, "{strategy:?}");
        assert_guarded_read_values(&paths, [B64::new(0x11, 8), B64::new(0x22, 8)]);
        let calls = std::mem::take(&mut *addresses.lock().unwrap());
        if merge {
            assert!(matches!(calls.as_slice(), [Val::Symbolic(_)]), "合并后的符号地址只交给内存回调一次");
            assert!(paths[0].records.iter().any(|record| record.outcome == RegionRecordOutcome::Merged));
            assert_eq!(paths[0].events.iter().filter(|event| event.is_memory_read()).count(), 1);
        } else {
            assert_eq!(calls.len(), 2);
        }
    }
}
