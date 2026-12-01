use super::*;
use crate::config::MergeMode;
use crate::ir::regions::{Region, RegionKind, RegionPoint};
use stats::merge_diagnostics::{self as diagnostics, AttemptGuard, FailurePhase};

const DEFERRED_WRITE_BASE: u64 = 0x1000;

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
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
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
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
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
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.ordered_events = true;
        let state = TaskState::new().with_execution_limits(limits);
        let region = Arc::new(Region {
            branch_pc: 0,
            join: RegionPoint::Instruction(3),
            has_back_edge: false,
            nodes: [1, 2].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        });
        let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, &state, info());
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let transaction = solver.start_transaction();
        let owner = solver.new_logical_arm(None);
        let mut arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
        let mut root = AttemptGuard::start(1, function, 0, &shared.symtab, info(), &[]);
        let error = {
            let mut child = AttemptGuard::start(1, function, 1, &shared.symtab, info(), &[]);
            let error = region_merge::preflight(&mut arm, &state, &shared).unwrap_err();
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
    assert_eq!(failure["subreason"], "missing_ram_version");
    assert_eq!(failure["at"]["function"], "reject_origin");
    assert_eq!(failure["at"]["pc"], 2);
    assert_eq!(failure["origin_stage"], "arm_execution");
    assert_eq!(failure["rejection_stage"], "final_delivery");
    assert_eq!(failure["fragment"], 1);
    assert!(failure["rejection_id"].is_number());
    let summary = rows.iter().find(|row| row["kind"] == "merge_value_summary").unwrap();
    assert_eq!(summary["rejection_counts"]["missing_ram_version"], 1);
}

#[test]
fn diagnostics_loop_exit_prefix_rejection_keeps_the_continuing_fragment() {
    let Some(rows) = rejection_diagnostic_process() else {
        diagnostics::configure("detail").unwrap();
        crate::config::RegionOptions { loop_fold_shapes: false, ..Default::default() }.configure();
        run_deep_region_test(|| {
            let mut shared = empty_shared_state();
            let function = shared.symtab.intern("zloop_prefix_fixture");
            let counter = test_name(2271);
            let choices = test_name(2272);
            let condition = test_name(2273);
            let written = test_name(2274);
            let equal_to = |n| Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I128(n)]);
            let program = vec![
                Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
                Instr::Jump(equal_to(3), 11, info()),
                Instr::PrimopBinary(
                    Loc::Id(condition),
                    primop::binary_primops()["vector_access"],
                    Exp::Id(choices),
                    Exp::Id(counter),
                    info(),
                ),
                Instr::Jump(Exp::Id(condition), 9, info()),
                Instr::Jump(equal_to(0), 6, info()),
                Instr::PrimopVariadic(
                    Loc::Id(written),
                    primop::variadic_primops()["platform_write_mem"],
                    vec![
                        Exp::Unit,
                        Exp::I128(64),
                        Exp::Bits(B64::new(DEFERRED_WRITE_BASE, 64)),
                        Exp::I128(1),
                        Exp::Bits(B64::new(0xab, 8)),
                    ],
                    info(),
                ),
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
                Instr::Goto(13),
                Instr::Copy(Loc::Id(RETURN), Exp::I128(3), info()),
                Instr::Goto(13),
                Instr::End,
            ];
            let mut limits = ExecutionLimits::default()
                .with_path_merging(true)
                .with_region_loop_analysis(true)
                .with_region_global_state(true);
            limits.ordered_events = true;
            let (paths, _, _) = paths_with_solver_state(
                program,
                &shared,
                3,
                limits,
                crate::memory::Memory::new(),
                |frame, solver| {
                    frame.function_name = function;
                    let values = (900..903)
                        .map(|id| {
                            let UVal::Init(value) = &frame.vars()[&test_name(id)] else {
                                panic!("循环条件必须是符号布尔值");
                            };
                            value.clone()
                        })
                        .collect();
                    frame.vars_mut().insert(choices, UVal::Init(Val::Vector(values)));
                    frame.vars_mut().insert(condition, UVal::Uninit(&Ty::Bool));
                    frame.vars_mut().insert(written, UVal::Uninit(&Ty::Bool));
                    frame.memory_mut().add_zero_region(DEFERRED_WRITE_BASE..DEFERRED_WRITE_BASE + 1);
                    crate::memory::install_seq_memory(frame.memory_mut(), 64, solver, true);
                },
                false,
            );
            assert!(!paths.is_empty());
        });
        return;
    };
    let failure = rows
        .iter()
        .filter(|row| row["kind"] == "merge_root_end")
        .map(|row| &row["failure"])
        .find(|failure| failure["subreason"] == "loop_exit_prefix")
        .unwrap_or_else(|| panic!("第二轮写入必须拒绝继续折叠：{rows:?}"));
    assert_eq!(failure["at"]["function"], "loop_prefix_fixture");
    assert_eq!(failure["at"]["pc"], 3);
    assert!(failure["fragment"].is_number());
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
        .insert("test_config_primop".into(), (Arc::new(|_, _, _| Ok(Val::Bool(false))), primop::Effect::WritesState));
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
    let summaries = region_summary::function_effect_summaries(&shared, true, true);
    let error = summaries[&function].rejection.clone().unwrap().error(&frame, RejectionStage::StaticAdmission);
    let record = assert_rejection_origin(&error, &shared, "static_reset", "reset_caller", 0, "static_admission");
    assert_eq!(record["primitive"], "test_config_primop");
}

#[derive(Clone)]
struct PureDevice;

impl crate::memory::CustomRegion<B64> for PureDevice {
    fn is_pure_reader(&self) -> bool {
        true
    }

    fn read(&self, _: Val<B64>, _: u64, _: u32, _: &mut Solver<B64>, _: bool) -> Result<Val<B64>, ExecError> {
        panic!("预检必须在设备访问前拒绝")
    }

    fn write(
        &mut self,
        _: Val<B64>,
        _: u64,
        _: Val<B64>,
        _: &mut Solver<B64>,
        _: Option<Val<B64>>,
    ) -> Result<Val<B64>, ExecError> {
        panic!("预检必须在设备访问前拒绝")
    }

    fn initial_value(&self, _: u64, _: u32) -> Option<B64> {
        None
    }

    fn region_name(&self) -> &'static str {
        "test_device"
    }

    fn clone_dyn(&self) -> Box<dyn Send + Sync + crate::memory::CustomRegion<B64>> {
        Box::new(self.clone())
    }
}

#[test]
fn diagnostics_state_effect_rejections_name_the_instruction() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::diagnostics_state_effect_rejections_name_the_instruction"
    )) {
        return;
    }
    diagnostics::configure("summary").unwrap();
    let (symtab, mut definitions) = parse_ir_string(
        r#"
val zprint_alias = "print" : (%string) -> %unit
val zprerr_alias = "prerr_endline" : (%string) -> %unit
val zstate_effect_fixture : (%unit) -> %unit
fn zstate_effect_fixture(zu) {
    return = zprint_alias("diag");
    return = zprerr_alias("diag");
    end;
}
"#,
    );
    let function = symtab.lookup("zstate_effect_fixture");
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
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.ordered_events = true;
    let state = TaskState::new().with_execution_limits(limits);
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
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, &state, info());
    let tx = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
    let check = |error, subreason, pc| {
        let record = assert_rejection_origin(&error, &shared, subreason, "state_effect_fixture", pc, "arm_execution");
        assert_eq!(record["reason"], "SpeculativeRejectReason::StateEffect");
        assert_eq!(record["fragment"], 1);
    };

    let mut remote = arm.clone();
    remote.region_execution.as_mut().unwrap().remote_cancel =
        Some(region_arm::Cancellation::new(Arc::new(AtomicBool::new(false)), None));
    check(region_merge::preflight(&mut remote, &state, &shared).unwrap_err(), "remote_arm_not_transferable", 2);

    let mut custom = arm.clone();
    custom.pc = 3;
    custom.memory_mut().add_region(crate::memory::Region::Custom(0..8, Box::new(PureDevice)));
    check(region_merge::preflight(&mut custom, &state, &shared).unwrap_err(), "custom_region", 3);

    let mut writing = arm.clone();
    crate::memory::install_seq_memory(writing.memory_mut(), 64, &mut solver, true);
    let address = Val::Bits(B64::new(DEFERRED_WRITE_BASE, 64));
    check(
        writing.write_ram(Val::Unit, address.clone(), Val::Bits(B64::zeros(0)), &mut solver).unwrap_err(),
        "zero_byte_write",
        2,
    );
    writing.memory_mut().add_region(crate::memory::Region::Constrained(
        DEFERRED_WRITE_BASE..DEFERRED_WRITE_BASE + 1,
        Arc::new(|_| panic!("重叠检查不得读取不透明区")),
    ));
    check(
        writing.write_ram(Val::Unit, address, Val::Bits(B64::zeros(8)), &mut solver).unwrap_err(),
        "opaque_range_overlap",
        2,
    );

    let mut indirect = arm.clone();
    indirect.region_execution.as_mut().unwrap().write_depth = 1;
    region_merge::step(&mut indirect).unwrap();
    check(
        assign(
            0,
            &Loc::Addr(Box::new(Loc::Id(RETURN))),
            Val::Unit,
            cost::make_mut(&mut indirect.local_state),
            &shared,
            &mut solver,
            info(),
        )
        .unwrap_err(),
        "indirect_write_depth",
        2,
    );

    for (pc, writes_register, writes_memory, subreason) in [
        (2, false, false, "loop_exit_shape"),
        (5, true, true, "loop_register_order"),
        (5, false, true, "loop_memory_write"),
    ] {
        let mut exit = arm.clone();
        exit.pc = pc;
        if writes_register {
            cost::make_mut(&mut exit.local_state)
                .speculative_access
                .as_mut()
                .unwrap()
                .writes
                .modified_regs
                .insert(RETURN);
        }
        let error = region_merge::fold_loop_exit(
            exit.clone(),
            exit,
            &mut None,
            &base,
            &region,
            writes_memory,
            &state,
            &shared,
            &mut solver,
            info(),
        )
        .err()
        .expect("该前沿必须拒绝折叠");
        check(error, subreason, pc);
    }
    solver.rollback_transaction(tx);

    let body = shared.functions[&function].2;
    let reset = Instr::PrimopReset(
        Loc::Id(RETURN),
        Arc::new(|_, _, _| Ok(Val::Unit)),
        primop::Effect::WritesState,
        None,
        info(),
    );
    for (pc, instruction, subreason, primitive) in [
        (0, &body[0], "static_primitive", Some("print")),
        (1, &body[1], "static_primitive", Some("prerr_endline")),
        (7, &reset, "static_reset", None),
    ] {
        let rejection =
            region_summary::instruction_effect(function, pc, instruction, &shared, &HashMap::new(), false, true)
                .expect("直接效应必须在区域准入时拒绝")
                .error(&base, RejectionStage::StaticAdmission);
        let record =
            assert_rejection_origin(&rejection, &shared, subreason, "state_effect_fixture", pc, "static_admission");
        assert_eq!(record["primitive"].as_str(), primitive);
    }
}

#[test]
fn diagnostics_retry_rejections_name_the_operand_and_instruction() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::diagnostics_retry_rejections_name_the_operand_and_instruction"
    )) {
        return;
    }
    diagnostics::configure("summary").unwrap();
    crate::config::RegionOptions { partial_commit_retry_operand: false, ..Default::default() }.configure();
    let mut shared = empty_shared_state();
    let function = shared.symtab.intern("zretry_fixture");
    let mut limits = ExecutionLimits::default().with_path_merging(true);
    limits.merge_concrete_values = false;
    let state = TaskState::new().with_execution_limits(limits);
    let region = Arc::new(Region {
        branch_pc: 0,
        join: RegionPoint::Instruction(3),
        has_back_edge: false,
        nodes: [1, 2].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let guard = solver.declare_const(smtlib::Ty::Bool, info());
    let address = solver.declare_bitvector(64, info());
    let scalar = solver.declare_bitvector(2, info());
    let mut frame = make_frame(deferred_write_program());
    frame.function_name = function;
    frame.memory_mut().add_symbolic_region(0..2);
    let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, &state, info());
    let tx = solver.start_transaction();
    let owner = solver.new_logical_arm(None);
    let mut arm = region_engine::branch_arm(&base, 2, Formula::Bool(true), owner);
    let queue = Worker::new_lifo();
    let sink = SingleForkSink { queue: &queue };
    for (error, operands, subreason) in [
        (ExecError::RetryCondition(Formula::Var(guard), info()), vec![], "condition"),
        (ExecError::IntegerConversion(Formula::Var(guard), info()), vec![], "integer_conversion"),
        (ExecError::SymbolicLength("zeros", info()), vec![Val::Symbolic(scalar)], "scalar"),
        (
            ExecError::SymbolicLength("vector_access", info()),
            vec![Val::Vector(vec![Val::Bool(false); 2]), Val::Symbolic(scalar)],
            "index",
        ),
        (
            ExecError::SymbolicLength("write_mem_address", info()),
            vec![Val::Unit, Val::I128(64), Val::Symbolic(address), Val::I128(1)],
            "address",
        ),
        (
            ExecError::SymbolicLength("read_mem_address", info()),
            vec![Val::Unit, Val::I128(64), Val::Symbolic(address), Val::Symbolic(scalar)],
            "read_width",
        ),
        (
            ExecError::SymbolicNatural {
                symbol: scalar,
                minimum: 0,
                maximum: 3,
                operation: primop::sym_bits::LENGTH_BOUNDARY,
                location: info(),
            },
            vec![],
            "write_width",
        ),
    ] {
        let result = solver
            .with_logical_arm(owner, |solver| {
                symbolic_length::retry_symbolic_length(
                    error,
                    &operands,
                    None,
                    TaskId::fresh(),
                    &mut Fraction::one(),
                    None,
                    &sink,
                    &mut arm,
                    &state,
                    solver,
                    &shared,
                )
            })
            .unwrap_err();
        let record = assert_rejection_origin(&result, &shared, subreason, "retry_fixture", 2, "candidate_retry");
        assert_eq!(record["reason"], "SpeculativeRejectReason::RetryOperand");
        assert_eq!(record["fragment"], 1);
    }
    let error = solver
        .with_logical_arm(owner, |solver| {
            concrete_values::retry(
                guard,
                info(),
                0,
                TaskId::fresh(),
                &mut Fraction::one(),
                PathTimeout::unlimited(),
                None,
                &sink,
                &mut arm,
                &state,
                &shared,
                solver,
            )
        })
        .unwrap_err();
    assert_rejection_origin(&error, &shared, "guarded_value", "retry_fixture", 2, "candidate_retry");
    assert!(queue.is_empty());
    solver.rollback_transaction(tx);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeferredWriteWidths {
    Positive,
    ZeroExcluded,
    ZeroReachable,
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
                    ExecutionLimits::default().with_path_merging(merge).with_region_global_state(true),
                    crate::memory::Memory::new(),
                    |frame, solver| deferred_write_inputs(frame, solver, widths),
                    false,
                )
            };
            let (ordinary, _, _) = run(false);
            let (merged, _, rejections) = run(true);
            assert_eq!((ordinary.len(), merged.len()), (3, 1));
            assert!(rejections.get(SpeculativeRejectReason::StateEffect.to_string()).is_none(), "{rejections:?}");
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

#[test]
fn deferred_rejected_width_arm_keeps_the_original_rejection_if_reachable() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::deferred_rejected_width_arm_keeps_the_original_rejection_if_reachable"
    )) {
        return;
    }
    crate::config::RegionOptions { defer_exit_check: true, lazy_z3_scope: true, ..Default::default() }.configure();
    run_deep_region_test(|| {
        let shared = empty_shared_state();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut frame = make_frame(deferred_write_program());
        let [branch, zero_width, _] = [900, 901, 902].map(|id| {
            let value = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(id), UVal::Init(Val::Symbolic(value)));
            value
        });
        deferred_write_inputs(&mut frame, &mut solver, DeferredWriteWidths::ZeroReachable);
        let mut limits = ExecutionLimits::default().with_path_merging(true).with_region_global_state(true);
        limits.ordered_events = true;
        let mut state = TaskState::new().with_execution_limits(limits);
        state.speculation_stats = speculation::SpeculationStats::new(true);
        let queue = Worker::new_lifo();
        let result = region_merge::try_region(
            branch,
            2,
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
        assert!(matches!(result, region_merge::RegionResult::Rejected));
        let reasons = state.speculation_stats().reject_json();
        assert_eq!(reasons["reason_counts"][SpeculativeRejectReason::StateEffect.to_string()], 1);
        assert_eq!(
            solver.check_sat_with(
                &Formula::And(Box::new(Formula::Var(branch)), Box::new(Formula::Var(zero_width))),
                info()
            ),
            SmtResult::Sat
        );
    });
}

#[test]
fn deferred_rejected_retry_fragment_preserves_an_earlier_failure_and_a_completed_sibling() {
    use crate::config::MergeMode;
    use crate::ir::regions::{Region, RegionKind, RegionPoint};
    use smtlib::Exp::{Not, Var};
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let shared = empty_shared_state();
    let mut limits = ExecutionLimits::default().with_path_merging(true).with_region_global_state(true);
    limits.ordered_events = true;
    let state = TaskState::new().with_execution_limits(limits);
    let queue = Worker::new_lifo();
    let sink = SingleForkSink { queue: &queue };
    let region = Arc::new(Region {
        branch_pc: 0,
        join: RegionPoint::Instruction(3),
        has_back_edge: false,
        nodes: [0, 1, 2].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    });
    for earlier_failure in [false, true] {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut frame = make_frame(deferred_write_program());
        let [branch, zero_width, _] = [900, 901, 902].map(|id| {
            let value = solver.declare_const(smtlib::Ty::Bool, info());
            frame.vars_mut().insert(test_name(id), UVal::Init(Val::Symbolic(value)));
            value
        });
        deferred_write_inputs(
            &mut frame,
            &mut solver,
            if earlier_failure { DeferredWriteWidths::ZeroReachable } else { DeferredWriteWidths::ZeroExcluded },
        );
        let base = region_merge::prepare_region_base(&frame, &region, 1, MergeMode::Adaptive, &state, info());
        let root = solver.start_transaction();
        solver.with_deferred_region_queries(|solver| {
            let parent = solver.new_logical_arm(None);
            let base = region_engine::branch_arm(&base, 2, Var(branch), parent);
            let parent_tx = solver.start_transaction_with_guard(Some(Var(branch)));
            solver.with_logical_arm(parent, |solver| {
                if earlier_failure {
                    solver.defer_assertion(Not(Box::new(Var(zero_width))), info());
                }
                let sibling = solver.new_logical_arm(Some(parent));
                let mut completed = region_engine::branch_arm(&base, 2, Not(Box::new(Var(zero_width))), sibling);
                let guard = completed.local_state.speculative_access.as_ref().unwrap().guard.clone();
                solver.start_transaction_with_guard(guard);
                solver.with_logical_arm(sibling, |solver| {
                    completed
                        .write_ram(
                            Val::Unit,
                            Val::Bits(B64::new(DEFERRED_WRITE_BASE, 64)),
                            Val::Bits(B64::new(0x12, 8)),
                            solver,
                        )
                        .unwrap();
                    solver.commit_transaction();
                });
                let candidate = solver.new_logical_arm(Some(parent));
                let mut rejected = region_engine::branch_arm(&base, 2, Var(zero_width), candidate);
                rejected.pending_retry_operand = Some((2, Val::Unit));
                let guard = rejected.local_state.speculative_access.as_ref().unwrap().guard.clone();
                let candidate_tx = solver.start_transaction_with_guard(guard);
                let result = solver.with_logical_arm(candidate, |solver| {
                    region_engine::advance_arm(
                        0,
                        TaskId::fresh(),
                        &mut Fraction::one(),
                        PathTimeout::unlimited(),
                        None,
                        &sink,
                        &mut rejected,
                        &state,
                        &shared,
                        solver,
                        false,
                        candidate_tx,
                        info(),
                    )
                });
                if earlier_failure {
                    assert_eq!(result.unwrap_err().rejection_reason(), Some(SpeculativeRejectReason::StateEffect));
                    assert_eq!(solver.check_deferred_assertions(info()), Some(SmtResult::Sat));
                } else {
                    assert_eq!(result.unwrap(), Some(false));
                }
                assert!(solver.transaction_has_memory_writes(), "已完成兄弟的 RAM 写必须保留");
                solver.rollback_transaction(parent_tx);
            });
        });
        solver.rollback_transaction(root);
    }
}

fn admit_structure(max_merge_depth: Option<i64>) {
    crate::config::RegionOptions {
        partial_commit_prefix: true,
        partial_commit_structure: true,
        max_merge_depth,
        ..Default::default()
    }
    .configure();
}

#[test]
fn nesting_limit_splits_the_inner_branch_before_a_child_savepoint() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::nesting_limit_splits_the_inner_branch_before_a_child_savepoint"
    )) {
        return;
    }
    admit_structure(Some(1));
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
        assert_eq!(touched.load(Ordering::Relaxed), 1, "内层准入拒绝不能重跑父臂");
        assert_eq!(resumed[0].events.iter().filter(|event| event.is_cycle()).count(), 1);
        assert!(!resumed[0].records.is_empty());
        assert!(resumed[0].records.iter().all(|record| record.branch_pc == 0));
        let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
        let rows = rejected["top"].as_array().unwrap();
        assert_eq!(rows.len(), 1, "{rejected}");
        assert_eq!(rows[0]["branch_pc"], 4);
        assert_eq!(rows[0]["reason"], serde_json::json!(SpeculativeRejectReason::NestingLimit));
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
    admit_structure(None);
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
        assert!(!resumed[0].records.is_empty());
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
    crate::config::RegionOptions { partial_commit_prefix: true, partial_commit_control: true, ..Default::default() }
        .configure();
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
            primop::Effect::WritesState,
            None,
            info(),
        ),
        Instr::End,
    ];
    let state = TaskState::new().with_execution_limits(ExecutionLimits::default().with_path_merging(true));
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
    assert_eq!(rejected["top"][0]["reason"], serde_json::json!(SpeculativeRejectReason::StateEffect));
}

#[test]
fn dynamic_state_effect_runs_outside_ancestor_transactions_without_replaying_prefix() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::dynamic_state_effect_runs_outside_ancestor_transactions_without_replaying_prefix"
    )) {
        return;
    }
    crate::config::RegionOptions {
        defer_exit_check: true,
        partial_commit_prefix: true,
        partial_commit_state_effect: true,
        ..Default::default()
    }
    .configure();
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        shared.execution_stats = Arc::new(stats::ExecutionStats::new(true));
        let prefix_calls = Arc::new(AtomicUsize::new(0));
        let read_calls = Arc::new(AtomicUsize::new(0));
        let prefix_counter = prefix_calls.clone();
        let read_counter = read_calls.clone();
        let data = test_name(2281);
        let address = 0x1000;
        let byte = B64::new(0x5a, 8);
        let copy_bool = |value| Instr::Copy(Loc::Id(RETURN), Exp::Bool(value), info());
        let program = vec![
            Instr::Jump(input(0), 3, info()),
            copy_bool(false),
            Instr::Goto(13),
            Instr::Jump(input(1), 6, info()),
            copy_bool(false),
            Instr::Goto(13),
            Instr::Jump(input(2), 9, info()),
            copy_bool(false),
            Instr::Goto(10),
            copy_bool(true),
            Instr::PrimopReset(
                Loc::Id(data),
                Arc::new(move |_, _, solver| {
                    prefix_counter.fetch_add(1, Ordering::Relaxed);
                    solver.cycle_count();
                    Ok(Val::Unit)
                }),
                primop::Effect::Pure,
                None,
                info(),
            ),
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
        let mut memory = crate::memory::Memory::new();
        memory.add_region(crate::memory::Region::Constrained(
            address..address + 1,
            Arc::new(move |solver| {
                assert_eq!(solver.transaction_depth(), 0, "读取回调只能在普通路径执行");
                read_counter.fetch_add(1, Ordering::Relaxed);
                solver.define_const(crate::primop_util::smt_sbits(byte), info())
            }),
        ));
        let run = |merge| {
            paths_with_state(
                program.clone(),
                &shared,
                3,
                ExecutionLimits::default().with_path_merging(merge),
                memory.clone(),
                |frame| {
                    frame.vars_mut().insert(data, UVal::Init(Val::Unit));
                },
            )
        };
        let ordinary = run(false);
        assert_eq!(prefix_calls.swap(0, Ordering::Relaxed), 2);
        assert_eq!(read_calls.swap(0, Ordering::Relaxed), 2);
        let resumed = run(true);
        assert_eq!(equivalent_paths(&ordinary, &resumed, 3, true), (4, 3));
        assert_eq!(prefix_calls.load(Ordering::Relaxed), 2, "每个原成员只执行一次已认证前缀");
        assert_eq!(read_calls.load(Ordering::Relaxed), 2, "每个原成员各调用一次读取");
        let read_paths: Vec<_> = resumed.iter().filter(|path| path.events.iter().any(Event::is_memory_read)).collect();
        assert_eq!(read_paths.len(), 2);
        for path in read_paths {
            assert_eq!(path.events.iter().filter(|event| event.is_cycle()).count(), 1);
            assert_eq!(path.events.iter().filter(|event| event.is_memory_read()).count(), 1);
        }
        let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
        assert!(rejected["top"].as_array().unwrap().iter().any(|row| {
            row["reason"] == serde_json::json!(SpeculativeRejectReason::ImpureMemoryRead) && row["target_pc"] == 11
        }));
    });
}

#[test]
fn explicit_exit_and_unfiltered_nonreturning_call_keep_their_terminal_frontier() {
    if !run_in_diagnostics_process(concat!(
        module_path!(),
        "::explicit_exit_and_unfiltered_nonreturning_call_keep_their_terminal_frontier"
    )) {
        return;
    }
    crate::config::RegionOptions {
        defer_exit_check: true,
        partial_commit_prefix: true,
        partial_commit_structure: true,
        partial_commit_control: true,
        ..Default::default()
    }
    .configure();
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
                let limits = ExecutionLimits::default().with_path_merging(merge);
                let state = TaskState::new().with_execution_limits(limits);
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
            let reason =
                if call_terminal { SpeculativeRejectReason::RegionEscaped } else { SpeculativeRejectReason::Exit };
            let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
            assert!(rejected["top"]
                .as_array()
                .unwrap()
                .iter()
                .any(|row| { row["reason"] == serde_json::json!(reason) && row["target_pc"] == 8 }));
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
                    primop::Effect::WritesState,
                    None,
                    info(),
                ),
                Instr::End,
            ];
            let off = paths(program.clone(), &shared, 1, false);
            assert_eq!(calls.swap(0, Ordering::Relaxed), 1);
            let mut limits = ExecutionLimits::default().with_path_merging(true);
            limits.merge_strategy = strategy;
            let merged = paths_with_state(program, &shared, 1, limits, crate::memory::Memory::new(), |_| ());
            assert_eq!(equivalent_paths(&off, &merged, 1, true), (2, 2));
            assert_eq!(calls.load(Ordering::Relaxed), 1);
            assert!(merged.iter().all(|path| path.records.is_empty()));
            let rejected = shared.execution_stats.arm_unsupported_json(&shared.symtab);
            assert_eq!(rejected["top"][0]["branch_pc"], 0);
            assert_eq!(rejected["top"][0]["target_pc"], 3);
            assert_eq!(rejected["top"][0]["reason"], serde_json::json!(SpeculativeRejectReason::StateEffect));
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
    let summaries = region_summary::function_effect_summaries(shared, false, true);
    let region = region_merge::region(&frame, shared, &summaries, false)?;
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
            validate_force_regions(shared, &policy_limits(shared, vec![(candidate, MergeMode::Force)]))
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
    let error = validate_force_regions(&shared, &limits).unwrap_err();
    let diagnostic: serde_json::Value = serde_json::from_str(&error).unwrap();
    assert_eq!(diagnostic["function"], "force_admission_candidate");
    assert_eq!(diagnostic["branch_pc"], 2);
    assert_eq!(diagnostic["reason"], "SpeculativeRejectReason::NoJoin");
}

#[test]
fn opaque_read_in_continuation_keeps_original_operands() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::opaque_read_in_continuation_keeps_original_operands")) {
        return;
    }
    run_deep_region_test(|| {
        use crate::config::MergeStrategy::{Flat, Recursive};
        use crate::memory::{Memory, MemoryCallbacks, Region};
        use crate::smt::{ReadOpts, WriteOpts};
        use smtlib::Exp::{Bool, Not, Var};

        #[derive(Clone, Debug)]
        struct Reads(Arc<Mutex<Vec<u64>>>);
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
                assert_eq!(solver.transaction_depth(), 0, "不透明读只在普通任务调用");
                assert_eq!(bytes, 1);
                let Val::Bits(address) = address else { panic!("应收到原成员的具体地址") };
                let address = address.lower_u64();
                self.0.lock().unwrap().push(address);
                (Val::Bits(B64::new(address & 0xff, 8)), false)
            }

            fn symbolic_write(
                &mut self,
                _: &[Region<B64>],
                _: &mut Solver<B64>,
                _: Sym,
                _: &Val<B64>,
                _: &Val<B64>,
                _: &Val<B64>,
                _: u32,
                _: &Option<Val<B64>>,
                _: &WriteOpts,
            ) -> bool {
                panic!("本夹具只读内存");
            }

            fn symbolic_write_tag(
                &mut self,
                _: &[Region<B64>],
                _: &mut Solver<B64>,
                _: Sym,
                _: &Val<B64>,
                _: &Val<B64>,
                _: &Val<B64>,
            ) {
                panic!("本夹具只读内存");
            }
        }

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let addresses = Arc::new(Mutex::new(Vec::new()));
        let mut memory = Memory::new();
        memory.set_client_info(Box::new(Reads(addresses.clone())));
        let mut shared = empty_shared_state();
        let function = shared.symtab.intern("zopaque_read");
        let address = test_name(2300);
        let result = test_name(2301);
        let input_eq = |value| Exp::Call(Op::Eq, vec![Exp::Id(result), Exp::Bits(B64::new(value, 8))]);
        let ret = |value| Instr::Copy(Loc::Id(RETURN), Exp::Bool(value), info());
        let addr = |value| Instr::Copy(Loc::Id(address), Exp::Bits(B64::new(value, 64)), info());
        let read = Instr::PrimopVariadic(
            Loc::Id(result),
            primop::variadic_primops()["platform_read_mem"],
            vec![Exp::Unit, Exp::I128(64), Exp::Id(address), Exp::I128(1)],
            info(),
        );
        let program = vec![
            Instr::Jump(input(0), 5, info()),
            Instr::Jump(input(1), 4, info()),
            addr(0x1000),
            Instr::Goto(8),
            Instr::Goto(7),
            ret(false),
            Instr::Goto(10),
            addr(0x1001),
            read,
            Instr::Copy(Loc::Id(RETURN), input_eq(1), info()),
            Instr::End,
        ];

        for (merge, strategy, workers) in
            [(false, Recursive, 0), (true, Recursive, 0), (true, Flat, 0), (true, Recursive, 3)]
        {
            let context = Context::new(Config::new());
            let mut solver = Solver::new(&context);
            let mut frame = make_frame(program.clone());
            frame.function_name = function;
            frame.set_memory(memory.clone());
            frame.vars_mut().insert(address, UVal::Init(Val::Bits(B64::zeros(64))));
            frame.vars_mut().insert(result, UVal::Init(Val::Unit));
            let inputs: [Sym; 3] = std::array::from_fn(|index| {
                let symbol = solver.declare_const(smtlib::Ty::Bool, info());
                frame.vars_mut().insert(test_name(900 + index as u32), UVal::Init(Val::Symbolic(symbol)));
                symbol
            });
            let mut limits = ExecutionLimits::default().with_path_merging(merge);
            limits.merge_strategy = strategy;
            limits.arms_as_tasks = workers != 0;
            limits.parallel.min_arm_instructions = 0;
            limits.parallel.arm_cost_ratio_percent = 0;
            let state = TaskState::new().with_execution_limits(limits);
            let outcomes = Arc::new(Mutex::new(Vec::new()));
            start_multi(
                workers,
                None,
                vec![frame.task_with_checkpoint(TaskId::fresh(), &state, checkpoint(&mut solver))],
                &shared,
                outcomes.clone(),
                &|_, _, result, _, mut solver, observed| {
                    let Ok((Run::Finished(value), _)) = result else {
                        panic!("预期只交付正常结果");
                    };
                    let value = smt_value(&value, info()).unwrap();
                    let accesses: Vec<_> = solver
                        .trace()
                        .to_vec()
                        .into_iter()
                        .filter_map(|event| match event {
                            Event::ReadMem { address: Val::Bits(value), .. } => Some(value.lower_u64()),
                            Event::ReadMem { .. } => panic!("普通回调的访存迹必须保留具体地址"),
                            _ => None,
                        })
                        .collect();
                    let mut outcomes = observed.lock().unwrap();
                    for bits in 0usize..8 {
                        let tx = solver.start_transaction();
                        for (index, input) in inputs.iter().enumerate() {
                            solver.assert(if bits & (1 << index) != 0 {
                                Var(*input)
                            } else {
                                Not(Box::new(Var(*input)))
                            });
                        }
                        if solver.check_sat(info()).is_sat().unwrap() {
                            let a = bits & 1 != 0;
                            let b = bits & 2 != 0;
                            let expected = !a && b;
                            use smtlib::Exp::Neq;
                            assert!(solver
                                .check_sat_with(&Neq(Box::new(value.clone()), Box::new(Bool(expected))), info())
                                .is_unsat()
                                .unwrap());
                            assert_eq!(accesses, if a { vec![] } else { vec![0x1000 + u64::from(b)] });
                            outcomes.push(bits);
                        }
                        solver.rollback_transaction(tx);
                    }
                },
            );
            let mut outcomes = outcomes.lock().unwrap();
            outcomes.sort_unstable();
            assert_eq!(*outcomes, (0..8).collect::<Vec<_>>());
            let mut calls = std::mem::take(&mut *addresses.lock().unwrap());
            calls.sort_unstable();
            assert_eq!(calls, vec![0x1000, 0x1001], "每个原成员只调用一次读取回调");
        }
    });
}
