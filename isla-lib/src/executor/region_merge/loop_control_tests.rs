use super::*;
use crate::bitvector::b64::B64;
use crate::smt::{Config, Context};

#[test]
fn counted_scan_rechecks_entry_reads_after_a_back_edge() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let solver = Solver::<B64>::new(&ctx);
    let mut shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
    let reg = shared.symtab.intern("zscan_guard");
    shared.registers.insert(reg, Ty::Bool);
    let code = [Instr::Jump(Exp::Id(reg), 2, SourceLoc::unknown()), Instr::Goto(0), Instr::End];
    let frame = LocalFrame::new(Name::from_u32(100), &[], &Ty::Unit, None, &code);
    let region = Region {
        branch_pc: 0,
        has_back_edge: true,
        join: RegionPoint::Instruction(2),
        nodes: [1].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    };
    assert!(!local_computation(&frame, &region, &shared, &solver, None), "回边会再次求值未列入区域节点的入口守卫");
}

#[test]
fn loop_control_domains_group_equal_values_and_filter_by_parent() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_const(smtlib::Ty::Bool, info);
    let b = solver.declare_const(smtlib::Ty::Bool, info);
    let c = solver.declare_const(smtlib::Ty::Bool, info);
    let guard = |sym, x, y| Val::Guarded(sym, Box::new((x, y)));
    let count = guard(a, guard(b, Val::I64(1), Val::I64(4)), guard(c, Val::I64(4), Val::I64(2)));
    let candidates = domain(&count, &Ty::I64, &mut solver, info, DomainUse::Operand).unwrap().unwrap();
    assert_eq!(candidates.iter().map(|v| v.value.clone()).collect::<Vec<_>>(), [Val::I64(1), Val::I64(2), Val::I64(4)]);
    for (index, x) in candidates.iter().enumerate() {
        for y in &candidates[index + 1..] {
            let intersection = smtlib::Exp::And(Box::new(x.guard.clone()), Box::new(y.guard.clone()));
            assert_eq!(solver.check_sat_with(&intersection, info), SmtResult::Unsat);
        }
    }
    let missing = candidates.into_iter().fold(smtlib::Exp::Bool(true), |remaining, part| {
        smtlib::Exp::And(Box::new(remaining), Box::new(smtlib::Exp::Not(Box::new(part.guard))))
    });
    assert_eq!(solver.check_sat_with(&missing, info), SmtResult::Unsat);
    solver.assert(smtlib::Exp::Var(a));
    let candidates = domain(&count, &Ty::I64, &mut solver, info, DomainUse::Operand).unwrap().unwrap();
    assert_eq!(candidates.iter().map(|v| v.value.clone()).collect::<Vec<_>>(), [Val::I64(1), Val::I64(4)]);
    solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Var(b))));
    let candidates = domain(&count, &Ty::I64, &mut solver, info, DomainUse::Operand).unwrap().unwrap();
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].value, Val::I64(4));
}

#[test]
fn loop_control_domains_keep_signed_integer_and_bitvector_types() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let free = solver.declare_const(smtlib::Ty::BitVec(64), info);
    assert!(domain(&Val::Symbolic(free), &Ty::I64, &mut solver, info, DomainUse::Operand).unwrap().is_none());
    let both = Val::Guarded(flag, Box::new((Val::I128(-1), Val::I128(1))));
    assert!(concrete_recursive_control(&both, &solver));
    let mixed = Val::Guarded(flag, Box::new((Val::I64(1), Val::Symbolic(free))));
    assert!(!concrete_recursive_control(&mixed, &solver));
    let found = domain(&both, &Ty::I128, &mut solver, info, DomainUse::Operand).unwrap().unwrap();
    assert!(found.iter().any(|part| part.value == Val::I128(-1)));
    for width in [2, 32, 64] {
        let symbol = solver.define_const(
            smtlib::Exp::Ite(
                Box::new(smtlib::Exp::Var(flag)),
                Box::new(smtlib::Exp::Bits64(B64::new(1, width))),
                Box::new(smtlib::Exp::Bits64(B64::new(2, width))),
            ),
            info,
        );
        let found =
            domain(&Val::Symbolic(symbol), &Ty::Bits(width), &mut solver, info, DomainUse::Operand).unwrap().unwrap();
        assert_eq!(
            found.iter().map(|part| part.value.clone()).collect::<Vec<_>>(),
            [Val::Bits(B64::new(1, width)), Val::Bits(B64::new(2, width))]
        );
    }
}

#[test]
fn register_index_domain_preserves_out_of_bank_values_and_wide_sources() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let raw = solver.declare_const(smtlib::Ty::BitVec(2), info);
    let widened = solver.define_const(smtlib::Exp::ZeroExtend(62, Box::new(Var(raw))), info);
    let usage = DomainUse::RegisterIndex(4);
    let slots = domain(&Val::Symbolic(widened), &Ty::I64, &mut solver, info, usage).unwrap().unwrap();
    assert_eq!(slots.iter().map(|s| s.value.clone()).collect::<Vec<_>>(), (0..4).map(Val::I64).collect::<Vec<_>>());

    let wide = solver.declare_const(smtlib::Ty::BitVec(64), info);
    assert!(domain(&Val::Symbolic(wide), &Ty::I64, &mut solver, info, usage).unwrap().is_none());
    // 上游控制量可经运算变成槽号，不能仅保留落在组内的输入。
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let source = Val::Guarded(flag, Box::new((Val::I64(-1), Val::I64(4))));
    let found = domain(&source, &Ty::I64, &mut solver, info, usage).unwrap().unwrap();
    assert_eq!(found.iter().map(|s| s.value.clone()).collect::<Vec<_>>(), [Val::I64(4), Val::I64(-1)]);
}

#[test]
fn boolean_and_enum_dispatch_share_structural_domains() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    for no_smt in [false, true] {
        let mut config = Config::new();
        config.solver_options.no_smt = no_smt;
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(smtlib::Ty::Bool, info);
        let name = Name::from_u32(105);
        let enumeration = solver.get_enum(name, 3);
        let symbol = solver.declare_const(smtlib::Ty::Enum(enumeration), info);
        for (symbol, ty, expected) in [
            (flag, Ty::Bool, vec![Val::Bool(false), Val::Bool(true)]),
            (
                symbol,
                Ty::Enum(name),
                [0, 1, 2].map(|member| Val::Enum(crate::smt::EnumMember { enum_id: enumeration, member })).to_vec(),
            ),
        ] {
            for deferred in [false, true] {
                let candidates = |solver: &mut Solver<B64>| {
                    domain(&Val::Symbolic(symbol), &ty, solver, info, DomainUse::Operand).unwrap().unwrap()
                };
                let candidates =
                    if deferred { solver.with_deferred_region_queries(candidates) } else { candidates(&mut solver) };
                assert_eq!(candidates.iter().map(|candidate| candidate.value.clone()).collect::<Vec<_>>(), expected);
                for (candidate, value) in candidates.iter().zip(&expected) {
                    assert_eq!(candidate.guard, Eq(Box::new(Var(symbol)), Box::new(smt_value(value, info).unwrap())));
                }
            }
        }
    }
}

#[test]
fn loop_control_retry_keeps_the_last_value_after_symbol_rename() {
    let a = Sym::from_u32(9);
    let b = Sym::from_u32(10);
    let candidates = vec![
        Candidate { value: Val::<B64>::I64(1), guard: Var(a), choices: HashMap::new() },
        Candidate { value: Val::I64(2), guard: Var(b), choices: HashMap::from([(b, true)]) },
        Candidate { value: Val::I64(4), guard: Not(Box::new(Var(b))), choices: HashMap::from([(b, false)]) },
    ];
    let mut retry = Retry {
        function: Name::from_u32(100),
        pc: 4,
        depth: 2,
        target: Target::Local(Name::from_u32(101)),
        info: SourceLoc::unknown(),
        candidates: candidates.into(),
        shared: None,
        segment_widths: Arc::from([]),
    };
    retry.candidates.restrict(false);
    assert_eq!(retry.candidates.guard(), Var(b));
    let renamed = Sym::from_u32(30);
    retry.remap(&crate::smt::SymRemap::from_pairs([(b, renamed)]));
    assert_eq!(retry.candidates.guard(), Var(renamed));
    let mut selected = retry.clone();
    selected.candidates.restrict(true);
    retry.candidates.restrict(false);
    assert_eq!(retry.candidates.selected().unwrap().value, Val::I64(4));
    assert_eq!(selected.candidates.selected().unwrap().value, Val::I64(2));
}

#[test]
fn loop_control_domain_follows_trailing_zero_count_through_signed_division() {
    use crate::primop::{binary_primops, unary_primops};
    use crate::primop_util::smt_i128;
    use smtlib::Exp::{Bvmul, Bvshl, Extract, SignExtend};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let address = solver.declare_const(smtlib::Ty::BitVec(4), info);
    let Val::Symbolic(trailing) =
        unary_primops()["count_trailing_zeros"](Val::Symbolic(address), &mut solver, info).unwrap()
    else {
        panic!("符号地址必须生成符号尾零数");
    };
    let narrowed = solver.define_const(Extract(63, 0, Box::new(Var(trailing))), info);
    let exponent = solver.define_const(SignExtend(64, Box::new(Var(narrowed))), info);
    let bytes = solver.define_const(Bvshl(Box::new(smt_i128(1)), Box::new(Var(exponent))), info);
    let quotient = binary_primops()["tdiv_int"](Val::I128(8), Val::Symbolic(bytes), &mut solver, info).unwrap();
    let Val::Symbolic(quotient) = quotient else { panic!("商必须从定义推导") };
    let aligned = Eq(Box::new(Extract(2, 0, Box::new(Var(address)))), Box::new(Bits64(B64::new(0, 3))));
    let aligned_or_exact = Or(
        Box::new(aligned.clone()),
        Box::new(Eq(Box::new(smt_i128(8)), Box::new(Bvmul(Box::new(Var(quotient)), Box::new(Var(bytes)))))),
    );
    solver.assert(aligned_or_exact);
    let merged =
        solver.define_const(smtlib::Exp::Ite(Box::new(aligned), Box::new(smt_i128(1)), Box::new(Var(quotient))), info);
    let count = Val::Symbolic(solver.define_const(Extract(63, 0, Box::new(Var(merged))), info));

    let values = |solver: &mut Solver<B64>| {
        domain(&count, &Ty::I64, solver, info, DomainUse::Operand)
            .unwrap()
            .expect("尾零数的有限候选通过移位和整除到达段数")
            .into_iter()
            .map(|candidate| candidate.value)
            .collect::<Vec<_>>()
    };
    assert_eq!(values(&mut solver), [Val::I64(1), Val::I64(2), Val::I64(4), Val::I64(8)]);
    solver.assert(Eq(Box::new(Extract(0, 0, Box::new(Var(address)))), Box::new(Bits64(B64::new(1, 1)))));
    assert_eq!(values(&mut solver), [Val::I64(8)]);
}

#[test]
fn loop_back_edge_abbreviates_historical_register_read_guards() {
    use smtlib::Exp::{Bool, Neq};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let register = Name::from_u32(101);
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let other = solver.declare_const(smtlib::Ty::Bool, info);
    let old = solver.define_const(Or(Box::new(Var(flag)), Box::new(Var(other))), info);
    let history = Var(old);
    let choice = |guard: smtlib::Exp<Sym>| Neq(Box::new(guard), Box::new(history.clone()));

    let mut frame = segment_boundary_frame(flag);
    let access = cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap();
    access.reads = [register, Name::from_u32(102), Name::from_u32(103)]
        .map(|name| (name, Vec::new(), Val::Bool(true)))
        .to_vec()
        .into();
    access.read_guards = vec![history.clone(), history.clone(), Bool(true)].into();

    let saved = access.clone();
    assert!(std::ptr::eq(saved.read_guards.as_ptr(), access.read_guards.as_ptr()), "分叉必须共享既有读取守卫");
    for commit in [false, true] {
        let mut frame = frame.clone();
        let root = solver.start_transaction();
        let first_symbol = solver.next_join_symbol();
        let alias = solver.with_deferred_region_queries(|solver| {
            assert!(abbreviate_back_edge(&mut frame, solver));
            let mut continued = frame.region_arrivals.pop().unwrap();
            let earlier = frame.local_state.speculative_access.as_ref().unwrap();
            let reads = &mut cost::make_mut(&mut continued.local_state).speculative_access.as_mut().unwrap();
            let Var(alias) = reads.read_guards[0] else { panic!("继续帧必须引用缩写") };
            assert!(alias.as_u32() >= first_symbol, "继续帧仍直接展开上一段的读取条件");
            assert_eq!(reads.read_guards.as_slice(), [Var(alias), Var(alias), Bool(true)]);
            assert_eq!(reads.reads, earlier.reads);
            assert!(std::ptr::eq(reads.reads.as_ptr(), earlier.reads.as_ptr()), "改写守卫必须保留原读取载荷");
            assert_eq!(earlier.read_guards.as_slice(), [history.clone(), history.clone(), Bool(true)]);
            solver.defer_assertion(smtlib::Exp::Not(Box::new(choice(Var(alias)))), info);
            assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Unsat));
            // 后续读取按同样的原始寄存器和字段位置扩充条件。
            reads.record_read(register, Vec::new(), &Val::Bool(true), false, None, solver).unwrap();
            assert_eq!(reads.read_guards[0], Or(Box::new(Var(alias)), Box::new(reads.guard.clone().unwrap())));
            alias
        });
        if commit {
            solver.commit_transaction();
            let point = crate::smt::checkpoint(&mut solver);
            let mut replay = Solver::<B64>::from_checkpoint(&ctx, point);
            assert_eq!(replay.check_sat_with(&choice(Var(alias)), info), SmtResult::Unsat);
        } else {
            solver.rollback_transaction(root);
            // 按依赖重放缩写后，本义务只分配前缀锚点和违例定义。
            assert_eq!(solver.next_join_symbol() - alias.as_u32(), 3, "继续帧的缩写与下一可分配符号间的距离");
            assert_eq!(solver.check_sat_with(&smtlib::Exp::Not(Box::new(history.clone())), info), SmtResult::Sat);
        }
    }
}

pub(super) fn segment_boundary_frame(flag: Sym) -> LocalFrame<'static, B64> {
    use crate::ir::regions::RegionPoint;

    let function = Name::from_u32(100);
    let info = SourceLoc::unknown();
    let mut frame = LocalFrame::new(function, &[], &Ty::Unit, None, &[Instr::Goto(0)]);
    frame.region_execution = Some(RegionExecution {
        remote_cancel: None,
        region: Arc::new(Region {
            branch_pc: 0,
            has_back_edge: true,
            join: RegionPoint::FunctionExit,
            nodes: Default::default(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        }),
        entry_depth: 0,
        catch_return: None,
        depth: 1,
        mode: crate::config::MergeMode::Adaptive,
        origin: (function, 0, info),
        handles_loop_branches: false,
        local_control_slice: Some(ControlSlice {
            function,
            depth: 0,
            head: 0,
            info,
            comparison: 0,
            iterations: None,
            exit_when: true,
            optional: 0,
            index: None,
        }),
        pending_branch: None,
        verified_prefix: None,
        wave_stop: None,
        continuation_pc: None,
        entry_boundary_exit: None,
        ordinary_effect_exits: false,
        terminal_exits: false,
        ordinary_effect: None,
    });
    cost::make_mut(&mut frame.local_state).speculative_access = Some(AccessLog {
        writes: WriteSet::default(),
        reads: Default::default(),
        read_occurrences: Default::default(),
        read_guards: Default::default(),
        guard: Some(Var(flag)),
        initial_registers: HashMap::new(),
        initial_variables: Default::default(),
        initial_lets: HashMap::new(),
        call_scope: 0,
        function,
        location: info,
    });

    frame
}

#[test]
fn local_control_slice_keeps_its_terminal_split_boundary() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let mut shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
    let terminal = shared.symtab.intern("zterminal");
    let exit = Instr::Exit(crate::ir::ExitCause::Explicit, info);
    shared.functions.insert(terminal, (vec![], &Ty::Unit, Box::leak(vec![exit].into_boxed_slice())));
    let state = TaskState::new().with_execution_options(ExecutionOptions::default().with_path_merging(true));
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    solver.assert(Not(Box::new(Var(flag))));
    let mut frame = segment_boundary_frame(flag);
    let body = [Instr::Call(Loc::Id(crate::ir::RETURN), false, terminal, vec![], info)];
    frame.instrs = Box::leak(Box::new(body));
    let tx = solver.start_transaction_with_guard(Some(Var(flag)));
    solver.with_deferred_region_queries(|solver| {
        let error = preflight(&mut frame, &state, &shared, solver).unwrap_err();
        assert_eq!(error.rejection_reason(), Some(SpeculativeRejectReason::RegionEscaped));
    });
    solver.rollback_transaction(tx);
}

#[test]
fn branch_shares_local_initials_across_call_scopes() {
    let mut frame = segment_boundary_frame(Sym::from_u32(1));
    let function = frame.function_name;
    let slot = Name::from_u32(123);
    let access = cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap();
    for scope in 0..128 {
        access.initial_variables.record(scope, function, slot, &Val::I128(scope as i128));
    }
    let left_only = Name::from_u32(125);
    access.initial_variables.record(3, function, left_only, &Val::Bool(false));
    let mut sibling = frame.clone();
    let inherited =
        &mut cost::make_mut(&mut sibling.local_state).speculative_access.as_mut().unwrap().initial_variables;
    let original = &frame.local_state.speculative_access.as_ref().unwrap().initial_variables;
    for scope in 0..128 {
        assert!(
            std::ptr::eq(original.scope(scope, function).unwrap(), inherited.scope(scope, function).unwrap()),
            "分叉必须共享已有作用域的局部初值"
        );
    }
    let other = Name::from_u32(124);
    inherited.record(3, function, other, &Val::Bool(true));
    inherited.forget(3, function, left_only);
    inherited.forget(3, function, slot);
    inherited.record(3, function, slot, &Val::I128(-1));
    inherited.forget(4, function, slot);
    let joined = original.merge(inherited);
    assert_eq!(original.scope(3, function).unwrap()[&slot], Val::I128(3));
    assert_eq!(joined.scope(3, function).unwrap()[&slot], Val::I128(-1));
    assert_eq!(joined.scope(3, function).unwrap()[&other], Val::Bool(true));
    assert_eq!(joined.scope(3, function).unwrap()[&left_only], Val::Bool(false));
    assert!(std::ptr::eq(original.scope(4, function).unwrap(), joined.scope(4, function).unwrap()));
    assert!(std::ptr::eq(original.scope(5, function).unwrap(), joined.scope(5, function).unwrap()));
}

#[test]
fn loop_back_edge_abbreviates_written_register_values() {
    use smtlib::Exp::{Bvadd, Neq};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let config = Config::new();
    let ctx = Context::new(config);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let input = solver.declare_bitvector(8, info);
    let bits = |value| Bits64(B64::new(value, 8));
    solver.assert(Eq(Box::new(Var(input)), Box::new(bits(6))));
    let old = solver.define_bitvector(Bvadd(Box::new(Var(input)), Box::new(bits(1))), info);
    let record = Name::from_u32(101);
    let field = Name::from_u32(102);
    let untouched = Name::from_u32(103);
    let packet = |symbol| {
        Val::Vector(vec![Val::Ctor(
            field,
            Box::new(Val::Struct([(field, Val::Symbolic(symbol))].into_iter().collect())),
        )])
    };
    let mut frame = segment_boundary_frame(flag);
    frame.regs_mut().insert(record, false, UVal::Init(packet(old)));
    frame.regs_mut().insert(untouched, false, UVal::Init(Val::Symbolic(old)));
    cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap().writes.modified_regs.insert(record);

    for commit in [false, true] {
        let mut frame = frame.clone();
        let root = solver.start_transaction();
        let first_symbol = solver.next_join_symbol();
        let alias = solver.with_deferred_region_queries(|solver| {
            assert!(abbreviate_back_edge(&mut frame, solver));
            let continued = frame.region_arrivals.pop().unwrap();
            let current = continued.regs().get_last_if_initialized(record).unwrap();
            let alias = *current.symbolic_variables().iter().next().unwrap();
            assert!(alias.as_u32() >= first_symbol, "继续帧仍直接展开上一段的寄存器值");
            assert_eq!(*current, packet(alias));
            assert_eq!(frame.regs().get_last_if_initialized(record), Some(&packet(old)));
            assert_eq!(continued.regs().get_last_if_initialized(untouched), Some(&Val::Symbolic(old)));
            assert!(solver.is_sail_bitvector(alias));
            let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = solver.finite_domain(alias) else {
                panic!("有限域投影必须读取缩写的右侧");
            };
            assert_eq!(values, [bits(7)]);
            let equality = Eq(Box::new(Var(alias)), Box::new(Var(old)));
            solver.defer_assertion(equality, info);
            assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Unsat));
            alias
        });
        if commit {
            solver.commit_transaction();
            let point = crate::smt::checkpoint(&mut solver);
            let mut replay = Solver::<B64>::from_checkpoint(&ctx, point);
            assert_eq!(replay.check_sat_with(&Neq(Box::new(Var(alias)), Box::new(Var(old))), info), SmtResult::Unsat);
        } else {
            solver.rollback_transaction(root);
            assert_eq!(solver.length(alias), None);
            let (FiniteDomain::Known(values) | FiniteDomain::Bounded(values)) = solver.finite_domain(old) else {
                panic!("回滚必须保留原寄存器值的有限域");
            };
            assert_eq!(values, [bits(7)]);
        }
    }
}

#[test]
fn loop_slice_reunites_arrivals_by_original_index() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let select = solver.declare_const(smtlib::Ty::Bool, info);
    let path = solver.declare_const(smtlib::Ty::Bool, info);
    let first = Var(select);
    let second = Not(Box::new(first.clone()));
    let left = and(first.clone(), Var(path));
    let right = and(first.clone(), Not(Box::new(Var(path))));
    let mut slices = [&first, &second].map(|g| solver.loop_exit_slice(g, &HashMap::new()));
    let arrival = |index, guard| {
        let mut frame = segment_boundary_frame(select);
        frame.region_execution.as_mut().unwrap().local_control_slice.as_mut().unwrap().index = Some(index);
        cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap().guard = Some(guard);
        frame
    };
    record_exit_arrival(&mut slices, &arrival(0, left.clone()));
    record_exit_arrival(&mut slices, &arrival(0, right.clone()));
    assert_eq!(slices[0].reach, Some(Or(Box::new(left), Box::new(right))));
    assert!(slices[1].reach.is_none(), "两个到达帧仍属于同一片");
    record_exit_arrival(&mut slices, &arrival(1, second.clone()));
    assert_eq!(slices[1].reach, Some(second));
}

#[test]
fn iteration_groups_keep_only_varying_control_bits() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let selector = solver.declare_const(smtlib::Ty::Bool, info);
    let mut frame = segment_boundary_frame(selector);
    let index = Name::from_u32(101);
    let end = Name::from_u32(102);
    use crate::primop_util::smt_i64;
    let original_index = solver.declare_bitvector(64, info);
    let original_end = solver.declare_bitvector(64, info);
    frame.vars_mut().insert(index, UVal::Init(Val::Symbolic(original_index)));
    frame.vars_mut().insert(end, UVal::Init(Val::Symbolic(original_end)));
    let bound = |zero, one| smtlib::Exp::Ite(Box::new(Var(selector)), Box::new(smt_i64(zero)), Box::new(smt_i64(one)));
    solver.assert(Eq(Box::new(Var(original_index)), Box::new(bound(0, 1))));
    solver.assert(Eq(Box::new(Var(original_end)), Box::new(bound(1, 2))));
    let names: Arc<[Name]> = [index, end].into();
    let combinations = [
        Candidate {
            value: Val::Vector(vec![Val::I64(0), Val::I64(1)]),
            guard: Var(selector),
            choices: HashMap::from([(selector, true)]),
        },
        Candidate {
            value: Val::Vector(vec![Val::I64(1), Val::I64(2)]),
            guard: Not(Box::new(Var(selector))),
            choices: HashMap::from([(selector, false)]),
        },
    ];
    let shape = EntryIterations {
        index,
        end,
        step: None,
        indexed: false,
        increment: 1,
        inclusive: true,
        ascending: true,
        exit_when: true,
    };
    let (target, groups) = group_entry_iterations(&shape, &frame, names, &combinations).unwrap();
    assert_eq!(groups.len(), 1);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let root = solver.start_transaction();
    frame.loop_control_retry = Some(Retry {
        function: frame.function_name,
        pc: frame.pc,
        depth: frame.backtrace.len(),
        target,
        info,
        candidates: groups.into(),
        shared: None,
        segment_widths: Arc::from([]),
    });
    assert_eq!(resume(&mut frame, &mut solver, &shared).unwrap(), Some(false));
    assert_eq!(frame.region_execution.as_ref().unwrap().local_control_slice.unwrap().iterations, Some(2));
    let Some(UVal::Init(Val::Symbolic(narrowed))) = frame.vars().get(&index) else {
        panic!("同轮数的两个不同下标必须保留为符号值");
    };
    assert_ne!(*narrowed, original_index, "片内下标仍引用未经收窄的原始控制量");
    assert_eq!(
        solver.check_sat_with(&smtlib::Exp::Neq(Box::new(Var(*narrowed)), Box::new(Var(original_index))), info),
        SmtResult::Unsat
    );
    let high_bits_clear = Eq(Box::new(Extract(63, 1, Box::new(Var(*narrowed)))), Box::new(Bits64(B64::new(0, 63))));
    assert_eq!(solver.check_sat_with(&Not(Box::new(high_bits_clear)), info), SmtResult::Unsat);
    solver.rollback_transaction(root);
}

#[test]
fn nested_loop_keeps_all_guarded_candidates_for_exit_validation() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let count = Val::Guarded(flag, Box::new((Val::I64(1), Val::I64(4))));
    let root = solver.start_transaction();
    let candidates = solver.with_deferred_region_queries(|solver| {
        domain(&count, &Ty::I64, solver, info, DomainUse::Operand).unwrap().unwrap()
    });
    assert_eq!(candidates.len(), 2);
    assert_eq!((candidates[0].value.clone(), &candidates[0].guard), (Val::I64(1), &Var(flag)));
    assert_eq!((candidates[1].value.clone(), &candidates[1].guard), (Val::I64(4), &Not(Box::new(Var(flag)))));
    solver.rollback_transaction(root);
}

#[test]
fn equal_iteration_group_preserves_every_guard_at_logarithmic_depth() {
    let mut frame = segment_boundary_frame(Sym::from_u32(1));
    let index = Name::from_u32(101);
    let end = Name::from_u32(102);
    frame.vars_mut().insert(index, UVal::Init(Val::I64(0)));
    frame.vars_mut().insert(end, UVal::Init(Val::I64(0)));
    let combinations: Vec<_> = (0..65)
        .map(|i| Candidate {
            value: Val::Vector(vec![Val::I64(i.into()), Val::I64(i.into())]),
            guard: Var(Sym::from_u32(i)),
            choices: HashMap::new(),
        })
        .collect();
    let shape = EntryIterations {
        index,
        end,
        step: None,
        indexed: false,
        increment: 1,
        inclusive: true,
        ascending: true,
        exit_when: true,
    };
    let (_, groups) = group_entry_iterations(&shape, &frame, [index, end].into(), &combinations).unwrap();
    assert_eq!(groups.len(), 1);
    let mut leaves = Vec::new();
    let mut max_depth = 0usize;
    let mut pending = vec![(&groups[0].guard, 0)];
    while let Some((guard, depth)) = pending.pop() {
        max_depth = max_depth.max(depth);
        match guard {
            Var(sym) => leaves.push(sym.as_u32()),
            Or(left, right) => pending.extend([(right.as_ref(), depth + 1), (left.as_ref(), depth + 1)]),
            _ => panic!("组守卫应为源守卫的析取"),
        }
    }
    assert_eq!(max_depth, 7, "65 个守卫的平衡析取深度");
    assert_eq!(leaves, (0..65).collect::<Vec<_>>());
}

#[test]
fn loop_slices_use_available_workers_and_preserve_all_four_results() {
    check_loop_slice_results([
        (1, 4, false, false, None),
        (2, 4, false, false, None),
        (4, 4, false, false, None),
        (2, 2, false, false, None),
        (4, 4, true, false, None),
        (4, 4, true, true, None),
        (4, 4, false, false, Some(ExecError::ProgramStopped)),
        (4, 4, false, false, Some(ExecError::Timeout)),
    ]);
}

#[test]
fn loop_slice_initial_overlap_propagates_timeout() {
    check_loop_slice_results([(4, 4, true, true, Some(ExecError::Timeout))]);
}

#[test]
fn loop_slice_initial_overlap_propagates_program_stop() {
    check_loop_slice_results([(4, 4, true, true, Some(ExecError::ProgramStopped))]);
}

fn check_loop_slice_results(cases: impl IntoIterator<Item = (usize, usize, bool, bool, Option<ExecError>)>) {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    struct Workers<'ir> {
        queue: region_arm::ArmQueue<'ir, B64>,
        free: AtomicUsize,
        paths: Mutex<Vec<(Frame<'ir, B64>, Checkpoint<B64>, Option<(smtlib::Def, Event<B64>)>)>>,
    }
    impl<'ir> region_arm::ArmThreads<'ir, B64> for Workers<'ir> {
        fn reserve(&self) -> Option<region_arm::ThreadSlot<'_>> {
            let tid = self.free.fetch_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1)).ok()?;
            Some(region_arm::ThreadSlot {
                tid,
                release: Some(Box::new(|| {
                    self.free.fetch_add(1, Ordering::Release);
                })),
            })
        }
    }
    impl<'ir, 'task> ForkSink<'ir, 'task, B64> for Workers<'ir> {
        fn arm_scheduler(&self) -> Option<region_arm::Scheduler<'_, 'ir, B64>> {
            Some(region_arm::Scheduler { threads: self, queue: &self.queue })
        }
        fn submit(&self, task: Task<'ir, 'task, B64>) {
            self.paths.lock().unwrap().push((task.frame, task.checkpoint, task.fork_cond));
        }
    }
    for (threads, width, promote, overlap, abort) in cases {
        let loc = SourceLoc::unknown();
        let mut shared = SharedState::empty(crate::ir::Symtab::new());
        let caller = shared.symtab.intern("zslice_caller");
        let callee = shared.symtab.intern("zslice_identity");
        let n = shared.symtab.intern("zslice_count");
        let reg = shared.symtab.intern("zslice_result_register");
        shared.registers.insert(reg, Ty::I64);
        let input_reg = shared.symtab.intern("zslice_input_register");
        let input_slot = shared.symtab.intern("zslice_input_value");
        let input_ty = Ty::Bits(8);
        shared.registers.insert(input_reg, input_ty.clone());
        let reserved_reg = shared.symtab.intern("zslice_reserved_register");
        shared.registers.insert(reserved_reg, input_ty.clone());
        let flag = shared.symtab.intern("zslice_wrote");
        let store = |byte| {
            Instr::PrimopVariadic(
                Loc::Id(flag),
                primop::variadic_primops()["write_mem"],
                vec![
                    Exp::Unit,
                    Exp::I128(64),
                    Exp::Bits(B64::new(0x1000, 64)),
                    Exp::I128(1),
                    Exp::Bits(B64::new(byte, 8)),
                ],
                loc,
            )
        };
        let different_count = |count| Exp::Call(crate::ir::Op::Neq, vec![Exp::Id(n), Exp::I64(count)]);
        let skip_read = if overlap {
            Exp::Call(crate::ir::Op::And, vec![different_count(1), different_count(4)])
        } else {
            different_count(1)
        };
        let body = [
            Instr::Jump(skip_read, 3, loc),
            Instr::Decl(input_slot, input_ty.clone(), loc),
            Instr::Copy(Loc::Id(input_slot), Exp::Id(input_reg), loc),
            Instr::Decl(flag, Ty::Bool, loc),
            Instr::Copy(Loc::Id(reg), Exp::Id(n), loc),
            Instr::Jump(Exp::Call(crate::ir::Op::Eq, vec![Exp::Id(n), Exp::I64(4)]), 8, loc),
            store(0x11),
            Instr::Goto(9),
            store(0x44),
            Instr::Jump(Exp::Call(crate::ir::Op::Eq, vec![Exp::Id(n), Exp::I64(8)]), 12, loc),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(reg), loc),
            Instr::Goto(13),
            Instr::PrimopUnary(Loc::Id(RETURN), primop::not_bool::<B64>, Exp::I128(1), loc),
            Instr::End,
        ];
        let code = [Instr::Call(Loc::Id(RETURN), false, callee, vec![Exp::Id(n)], loc), Instr::End];
        shared.functions.insert(callee, (vec![(n, &Ty::I64)], &Ty::I64, &body));
        shared.functions.insert(caller, (vec![(n, &Ty::I64)], &Ty::I64, &code));
        let ctx = Context::new(Config::new());
        let mut solver = Solver::new(&ctx);
        let bits = if width == 2 { 1 } else { 2 };
        let input = solver.declare_bitvector(bits, loc);
        let limits = ExecutionOptions::default().with_path_merging(true);
        let mut state = TaskState::new().with_execution_options(limits);
        let gate = (Mutex::new(std::collections::HashSet::<String>::new()), std::sync::Condvar::new());
        let imports = Arc::new(Mutex::new(Vec::new()));
        let claims = Arc::new(Mutex::new(Vec::new()));
        let deliveries = Arc::new(Mutex::new(Vec::new()));
        let seen = imports.clone();
        let claimed_slices = claims.clone();
        let delivered_slices = deliveries.clone();
        let injected = abort.clone();
        state.arm_test_hook = Some(Arc::new(move |point| {
            if let Some(index) = point.strip_prefix("slice/claim/") {
                claimed_slices.lock().unwrap().push(index.parse::<usize>().unwrap());
            }
            if threads == 4 {
                if let Some(index) = point.strip_prefix("slice/delivered/") {
                    delivered_slices.lock().unwrap().push(index.parse::<usize>().unwrap());
                    gate.0.lock().unwrap().insert(format!("done/{index}"));
                    gate.1.notify_all();
                }
                if let Some(index) = point.strip_prefix("slice/ready/") {
                    let index: usize = index.parse().unwrap();
                    if index < 3 {
                        let later = format!("done/{}", index + 1);
                        let (done, _) = gate
                            .1
                            .wait_timeout_while(gate.0.lock().unwrap(), Duration::from_secs(10), |set| {
                                !set.contains(&later)
                            })
                            .unwrap();
                        assert!(done.contains(&later), "后片须先交付");
                    }
                    if index == 2 {
                        if let Some(error) = &injected {
                            return Err(error.clone());
                        }
                    }
                }
            }
            if let Some(id) = point.strip_prefix("claim/") {
                gate.0.lock().unwrap().insert(id.to_string());
                gate.1.notify_all();
            } else if let Some(id) = point.strip_prefix("join/") {
                let (claimed, _) = gate
                    .1
                    .wait_timeout_while(gate.0.lock().unwrap(), Duration::from_secs(10), |set| !set.contains(id))
                    .unwrap();
                assert!(claimed.contains(id), "等候领取 {id}: {claimed:?}");
            } else if let Some(i) = point.strip_prefix("slice/import/") {
                seen.lock().unwrap().push(i.parse::<usize>().unwrap());
            }
            Ok(())
        }));
        let workers = Workers {
            queue: region_arm::ArmQueue::new(),
            free: AtomicUsize::new(threads - 1),
            paths: Mutex::default(),
        };
        let counts = &[1, 2, 4, 8][..width];
        let guards = counts
            .iter()
            .enumerate()
            .map(|(i, _)| Eq(Box::new(Var(input)), Box::new(smtlib::bits64(i as u64, bits))))
            .collect::<Vec<_>>();
        let value = counts.iter().zip(&guards).rev().fold(crate::primop_util::smt_i64(8), |tail, (&n, g)| {
            smtlib::Exp::Ite(Box::new(g.clone()), Box::new(crate::primop_util::smt_i64(n)), Box::new(tail))
        });
        let arg = Val::Symbolic(solver.define_const(value, loc));
        let mut frame = LocalFrame::new(caller, &[(n, &Ty::I64)], &Ty::I64, Some(std::slice::from_ref(&arg)), &code);
        frame.regs_mut().insert(reg, false, UVal::Init(Val::I64(0)));
        frame.regs_mut().insert(
            input_reg,
            false,
            if promote { UVal::Uninit(&input_ty) } else { UVal::Init(Val::Bits(B64::new(0, 8))) },
        );
        let reserved_initial = Val::Symbolic(solver.declare_bitvector(8, loc));
        frame.regs_mut().insert(reserved_reg, false, UVal::Uninit(&input_ty));
        frame.regs_mut().reserve_initial(reserved_reg, reserved_initial.clone());
        frame.memory_mut().add_concrete_region(0x1000..0x1001, HashMap::new());
        crate::memory::install_seq_memory(frame.memory_mut(), 64, &mut solver, false);
        let initial_ram = frame.memory().ram_version();
        frame.path_timing.start_active();
        let region = Arc::new(Region {
            branch_pc: 0,
            has_back_edge: false,
            join: RegionPoint::Instruction(1),
            nodes: [0].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        });
        let candidates: Vec<_> = counts
            .iter()
            .zip(&guards)
            .map(|(&n, guard)| Candidate { value: Val::I64(n), guard: guard.clone(), choices: HashMap::new() })
            .collect();
        let result = partition(
            Target::Argument { index: 0, exit: None },
            candidates.into(),
            region,
            Some(&[arg]),
            Arc::from([]),
            loc,
            0,
            TaskId::fresh(),
            &mut Fraction::one(),
            PathTimeout::unlimited(),
            None,
            &workers,
            &mut frame,
            &state,
            &shared,
            &mut solver,
        );
        assert_eq!(workers.free.load(Ordering::Acquire), threads - 1);
        assert_eq!(solver.transaction_depth(), 0);
        if threads == 4 {
            assert_eq!(*deliveries.lock().unwrap(), [3, 2, 1]);
        }
        if let Some(error) = abort {
            match (error, result) {
                (ExecError::Timeout, Err(ExecError::Timeout))
                | (ExecError::ProgramStopped, Err(ExecError::ProgramStopped)) => (),
                (expected, actual) => panic!("远端片应直接传播 {expected:?}，实际结果为 {actual:?}"),
            }
            assert!(workers.paths.lock().unwrap().is_empty(), "中断后不得发布已导入的帧或错误叶");
            assert_eq!(frame.memory().ram_version(), initial_ram);
            for (name, value, initialized) in [
                (reg, Some(Val::I64(0)), true),
                (reserved_reg, Some(reserved_initial), false),
                (input_reg, (!promote).then_some(Val::Bits(B64::new(0, 8))), !promote),
            ] {
                let (_, register) = frame.regs().into_iter().find(|(id, _)| **id == name).unwrap();
                assert_eq!(register.read_last_if_initialized(), value.as_ref());
                assert_eq!(register.initialization(), Val::Bool(initialized));
            }
            assert!(solver.trace().to_vec().iter().all(|e| !e.is_memory_write()));
            assert_eq!(*imports.lock().unwrap(), [1]);
            claims.lock().unwrap().sort_unstable();
            assert_eq!(*claims.lock().unwrap(), [1, 2, 3]);
            continue;
        }
        assert_eq!(result.unwrap(), Some(true), "已认证的片应全部到达");
        let promoted_initial = frame.regs().get_last_if_initialized(input_reg).unwrap().clone();
        if promote {
            assert!(matches!(promoted_initial, Val::Symbolic(_)));
        }
        let mut paths = workers.paths.lock().unwrap();
        paths.push((freeze_frame(&frame), checkpoint(&mut solver), None));
        let mut covered = vec![0; width];
        for (frame, entry, fork) in paths.drain(..) {
            let frame = unfreeze_frame(&frame);
            let mut solver = Solver::from_checkpoint(&ctx, entry);
            if let Some((def, event)) = fork {
                solver.add_event(event);
                solver.add(def);
            }
            let error = frame.arm_error.as_ref().map(|(error, _)| error);
            let ret = frame.vars().get(&RETURN);
            let register = guarded_integer_expr(frame.regs().get_last_if_initialized(reg).unwrap(), loc).unwrap();
            let (_, input_register) = frame.regs().into_iter().find(|(name, _)| **name == input_reg).unwrap();
            let initialization = smt_value(&input_register.initialization(), loc).unwrap();
            let byte = frame
                .memory()
                .read(Val::Unit, Val::Bits(B64::new(0x1000, 64)), Val::I128(1), &mut solver, false, Default::default())
                .unwrap();
            let byte = smt_value(&byte, loc).unwrap();
            let point = checkpoint(&mut solver);
            for (slot, (guard, &count)) in guards.iter().zip(counts).enumerate() {
                let mut verify = Solver::from_checkpoint(&ctx, point.clone());
                verify.assert(guard.clone());
                if verify.check_sat(loc) == SmtResult::Unsat {
                    continue;
                }
                covered[slot] += 1;
                match (count, error, ret) {
                    (1 | 2 | 4, None, Some(UVal::Init(value))) => {
                        assert_eq!((frame.function_name, frame.pc), (caller, 1));
                        assert_eq!(
                            verify.check_sat_with(
                                &smtlib::Exp::Neq(
                                    Box::new(guarded_integer_expr(value, loc).unwrap()),
                                    Box::new(crate::primop_util::smt_i64(count)),
                                ),
                                loc,
                            ),
                            SmtResult::Unsat
                        );
                    }
                    (8, Some(ExecError::Type(operation, location)), Some(UVal::Uninit(Ty::I64))) => {
                        assert_eq!((frame.function_name, frame.pc), (callee, 12));
                        assert_eq!((operation.as_str(), *location), ("not", loc));
                    }
                    _ => panic!("输入 {count} 的端态不符，错误为 {error:?}，返回槽为 {ret:?}"),
                }
                let expected = if count == 4 { 0x44 } else { 0x11 };
                let read_initial = count == 1 || (overlap && count == 4);
                for (actual, value) in [
                    (&register, crate::primop_util::smt_i64(count)),
                    (&byte, smtlib::bits64(expected, 8)),
                    (&initialization, Bool(!promote || read_initial)),
                ] {
                    assert_eq!(
                        verify.check_sat_with(&smtlib::Exp::Neq(Box::new(actual.clone()), Box::new(value)), loc),
                        SmtResult::Unsat
                    );
                }
                assert_eq!(verify.check_sat(loc), SmtResult::Sat);
                let mut model = crate::smt::Model::new(&mut verify);
                model.set_complete_model(true);
                let mut writes = Vec::new();
                let mut reads = Vec::new();
                for (event, guard) in solver.trace().events_with_guards_rev() {
                    if guard.is_some_and(|g| model.get_exp(g).unwrap().unwrap_exp() == Bool(false)) {
                        continue;
                    }
                    if let Event::WriteMem { address, data, bytes, .. } = event {
                        writes.push((model.get_val(address).unwrap(), model.get_val(data).unwrap(), *bytes));
                    }
                    if let Event::ReadReg(name, _, value) = event {
                        if *name == input_reg {
                            reads.push(value);
                        }
                    }
                }
                assert_eq!(writes, [(Val::Bits(B64::new(0x1000, 64)), Val::Bits(B64::new(expected, 8)), 1)]);
                assert_eq!(reads.len(), usize::from(read_initial));
                assert_eq!(input_register.read_last_if_initialized(), Some(&promoted_initial));
                for value in reads {
                    assert_eq!(value, &promoted_initial);
                }
            }
        }
        assert_eq!(covered, vec![1; width]);
        assert_eq!(
            *imports.lock().unwrap(),
            match (threads, overlap) {
                (1, false) => vec![],
                (2, false) => vec![1],
                (4, false) => vec![1, 2, 3],
                (4, true) => vec![1, 3],
                _ => unreachable!(),
            },
            "T{threads} 实际导入，入口初值提升={promote}，重叠读取={overlap}"
        );
        if promote {
            claims.lock().unwrap().sort_unstable();
            assert_eq!(*claims.lock().unwrap(), [1, 2, 3], "每片只派发一次");
        }
    }
}

#[test]
fn indexed_iterations_share_prefix_for_each_concrete_start() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let guard = solver.declare_const(smtlib::Ty::Bool, info);
    let frame = segment_boundary_frame(guard);
    let index = Name::from_u32(101);
    let end = Name::from_u32(102);
    let mut frame = frame;
    let a = solver.declare_bitvector(64, info);
    let b = solver.declare_bitvector(64, info);
    frame.vars_mut().insert(index, UVal::Init(Val::Symbolic(a)));
    frame.vars_mut().insert(end, UVal::Init(Val::Symbolic(b)));
    let mut combinations = Vec::new();
    for i in 0..3 {
        for j in -1..3 {
            combinations.push(Candidate {
                value: Val::Vector(vec![Val::I64(i), Val::I64(j)]),
                guard: and(
                    Eq(Box::new(Var(a)), Box::new(crate::primop_util::smt_i64(i))),
                    Eq(Box::new(Var(b)), Box::new(crate::primop_util::smt_i64(j))),
                ),
                choices: HashMap::new(),
            });
        }
    }
    let shape = EntryIterations {
        index,
        end,
        step: None,
        indexed: true,
        increment: 1,
        inclusive: true,
        ascending: true,
        exit_when: true,
    };
    let (target, groups) = group_entry_iterations(&shape, &frame, [index, end].into(), &combinations).unwrap();
    assert_eq!(groups.len(), 4, "全部零轮和三个起点各执行一次");
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let tx = solver.start_transaction();
    for (part, g) in groups.iter().enumerate() {
        let mut arm = frame.clone();
        for i in 0..3 {
            for j in -1..3 {
                let k = if i > j { 0 } else { i as usize + 1 };
                let chosen = &combinations[(i * 4 + j + 1) as usize].guard;
                let violation = if k == part { Not(Box::new(g.guard.clone())) } else { g.guard.clone() };
                assert_eq!(solver.check_sat_with(&and(chosen.clone(), violation), info), SmtResult::Unsat);
            }
        }
        arm.loop_control_retry = Some(Retry {
            function: arm.function_name,
            pc: arm.pc,
            depth: arm.backtrace.len(),
            target: target.clone(),
            info,
            candidates: Candidates::Finite { values: groups.clone().into(), range: part..part + 1 },
            shared: None,
            segment_widths: Arc::from([]),
        });
        resume(&mut arm, &mut solver, &shared).unwrap();
        if part == 0 {
            assert_eq!(iteration_jump(&mut arm), Some(true));
            continue;
        }
        let start = part as i64 - 1;
        assert!(matches!(arm.vars().get(&index),Some(UVal::Init(Val::I64(actual))) if *actual==start));
        assert_eq!(iteration_jump(&mut arm), Some(false));
        for _ in (start + 1)..3 {
            assert_eq!(iteration_jump(&mut arm), None);
        }
        assert_eq!(iteration_jump(&mut arm), Some(true));
    }
    solver.rollback_transaction(tx);
}

#[test]
fn deferred_exit_checks_the_actual_bindings_and_partial_operations() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let condition = Exp::Id(Name::from_u32(1800));
    let slot = Name::from_u32(1801);
    let arg = Name::from_u32(1802);
    for (source, initialized, expected) in [
        (Exp::Id(slot), true, false),
        (Exp::Id(arg), false, false),
        (Exp::Id(arg), true, true),
        (Exp::Undefined(Ty::I128), true, false),
    ] {
        let mut shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
        shared.registers.insert(slot, Ty::I128);
        let code = [
            Instr::Jump(condition.clone(), 3, info),
            Instr::Decl(slot, Ty::I128, info),
            Instr::Goto(4),
            Instr::Copy(Loc::Id(RETURN), source, info),
            Instr::End,
        ];
        let mut frame = LocalFrame::new(Name::from_u32(100), &[(arg, &Ty::I128)], &Ty::I128, None, &code);
        if initialized {
            frame.vars_mut().insert(arg, UVal::Init(Val::I128(1)));
        }
        let region = Region {
            branch_pc: 0,
            has_back_edge: false,
            join: RegionPoint::Instruction(4),
            nodes: [1, 2, 3].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        };
        assert_eq!(local_computation(&frame, &region, &shared, &solver, None), expected);
    }
    for op in [
        Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["pow2"], Exp::I128(-1), info),
        Instr::PrimopBinary(Loc::Id(RETURN), primop::binary_primops()["tdiv_int"], Exp::I128(1), Exp::I128(0), info),
    ] {
        let shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
        let code = [Instr::Jump(condition.clone(), 2, info), op, Instr::End];
        let frame = LocalFrame::new(Name::from_u32(100), &[], &Ty::I128, None, &code);
        let region = Region {
            branch_pc: 0,
            has_back_edge: false,
            join: RegionPoint::Instruction(2),
            nodes: [1].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        };
        assert!(!local_computation(&frame, &region, &shared, &solver, None));
    }
}

#[test]
fn pure_exit_requires_the_actual_symbolic_bit_width() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
    let arg = Name::from_u32(1900);
    let code = [
        Instr::Jump(Exp::Bool(false), 2, info),
        Instr::PrimopBinary(
            Loc::Id(RETURN),
            primop::binary_primops()["eq_bits"],
            Exp::Id(arg),
            Exp::Bits(B64::zeros(8)),
            info,
        ),
        Instr::End,
    ];
    let mut frame = LocalFrame::new(Name::from_u32(100), &[(arg, &Ty::AnyBits)], &Ty::Bool, None, &code);
    let region = Region {
        branch_pc: 0,
        has_back_edge: false,
        join: RegionPoint::Instruction(2),
        nodes: [1].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    };
    for (width, expected) in [(7, false), (8, true)] {
        frame.vars_mut().insert(arg, UVal::Init(Val::Symbolic(solver.declare_bitvector(width, info))));
        assert_eq!(local_computation(&frame, &region, &shared, &solver, None), expected);
    }
}

#[test]
fn pure_exit_requires_initialized_vector_elements() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
    let vector = Name::from_u32(1901);
    let item = Name::from_u32(1902);
    let code = [
        Instr::Jump(Exp::Id(Name::from_u32(1903)), 4, info),
        Instr::Decl(item, Ty::Bits(8), info),
        Instr::PrimopBinary(Loc::Id(item), primop::vector_access, Exp::Id(vector), Exp::I128(0), info),
        Instr::PrimopUnary(Loc::Id(RETURN), primop::length, Exp::Id(item), info),
        Instr::End,
    ];
    let ty = Ty::FixedVector(1, Box::new(Ty::Bits(8)));
    let mut frame = LocalFrame::new(Name::from_u32(100), &[(vector, &ty)], &Ty::I128, None, &code);
    let region = Region {
        branch_pc: 0,
        has_back_edge: false,
        join: RegionPoint::Instruction(4),
        nodes: [1, 2, 3].into_iter().collect(),
        kind: RegionKind::Reconvergent,
        local_variables: Default::default(),
    };
    let condition = solver.declare_const(smtlib::Ty::Bool, info);
    frame.vars_mut().insert(Name::from_u32(1903), UVal::Init(Val::Symbolic(condition)));
    let bits = Val::Bits(B64::zeros(8));
    let guarded = Val::Guarded(condition, Box::new((bits.clone(), Val::Poison)));
    for (value, expected) in [(bits, true), (Val::Poison, false), (guarded, false)] {
        frame.vars_mut().insert(vector, UVal::Init(Val::Vector(vec![value])));
        assert_eq!(local_computation(&frame, &region, &shared, &solver, None), expected);
    }
}

#[test]
fn pure_exit_specializes_only_proven_constructor_arguments() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    for overwrite in [false, true] {
        let mut shared = SharedState::<B64>::empty(crate::ir::Symtab::new());
        let [leaf, arg, other, ty, a, b, c, flag] =
            ["zleaf", "zarg", "zother", "ztype", "za", "zb", "zc", "zflag"].map(|s| shared.symtab.intern(s));
        shared.type_info.unions.insert(ty, vec![(a, Ty::Unit), (b, Ty::Unit), (c, Ty::Bool)]);
        let union = Ty::Union(ty);
        let body = vec![
            Instr::Jump(Exp::Kind(c, Box::new(Exp::Id(arg))), 4, info),
            if overwrite { Instr::Copy(Loc::Id(arg), Exp::Id(other), info) } else { Instr::Goto(2) },
            Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(c, Box::new(Exp::Id(arg))), info),
            Instr::Goto(5),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info),
            Instr::End,
        ];
        shared
            .functions
            .insert(leaf, (vec![(arg, &union), (other, &union)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        assert!(!shared.effect_summaries()[&leaf].can_defer());
        let code = [
            Instr::Jump(Exp::Id(flag), 2, info),
            Instr::Call(Loc::Id(RETURN), false, leaf, vec![Exp::Id(arg), Exp::Id(other)], info),
            Instr::End,
        ];
        let mut frame = LocalFrame::new(Name::from_u32(100), &[], &Ty::Bool, None, &code);
        let region = Region {
            branch_pc: 0,
            has_back_edge: false,
            join: RegionPoint::Instruction(2),
            nodes: [1].into_iter().collect(),
            kind: RegionKind::Reconvergent,
            local_variables: Default::default(),
        };
        let condition = solver.declare_const(smtlib::Ty::Bool, info);
        let left = Val::Ctor(a, Box::new(Val::Unit));
        let right = Val::Ctor(b, Box::new(Val::Unit));
        let merged = crate::primop_util::build_ite(condition, &left, &right, &mut solver, info).unwrap();
        frame.vars_mut().insert(other, UVal::Init(merged.clone()));
        for (value, expected) in [(left, true), (Val::Ctor(c, Box::new(Val::Bool(true))), !overwrite), (merged, false)]
        {
            frame.vars_mut().insert(arg, UVal::Init(value));
            assert_eq!(local_computation(&frame, &region, &shared, &solver, None), expected, "改写={overwrite}");
        }
    }
}
