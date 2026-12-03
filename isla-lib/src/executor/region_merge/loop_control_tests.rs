use super::*;
use crate::bitvector::b64::B64;
use crate::smt::{Config, Context};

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
    access.reads =
        [register, Name::from_u32(102), Name::from_u32(103)].map(|name| (name, Vec::new(), Val::Bool(true))).into();
    access.read_guards = vec![history.clone(), history.clone(), Bool(true)];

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
            assert_eq!(reads.read_guards, [Var(alias), Var(alias), Bool(true)]);
            assert_eq!(reads.reads, earlier.reads);
            assert_eq!(earlier.read_guards, [history.clone(), history.clone(), Bool(true)]);
            solver.defer_assertion(smtlib::Exp::Not(Box::new(choice(Var(alias)))), info);
            assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Unsat));
            // 后续读取按同样的原始寄存器和字段位置扩充条件。
            reads.record_read(register, Vec::new(), &Val::Bool(true), false, solver).unwrap();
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
            assert!(solver.next_join_symbol() > alias.as_u32());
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
        write_depth: 0,
        depth: 1,
        remaining: None,
        iteration_budget: None,
        additional_fragments: None,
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
            optional: 0,
            index: None,
        }),
        pending_branch: None,
        verified_prefix: None,
        wave_stop: None,
        continuation_pc: None,
        ordinary_effect_exits: false,
        terminal_exits: false,
        ordinary_effect: None,
    });
    cost::make_mut(&mut frame.local_state).speculative_access = Some(AccessLog {
        writes: WriteSet::default(),
        reads: Vec::new(),
        read_occurrences: Default::default(),
        read_guards: Vec::new(),
        guard: Some(Var(flag)),
        initial_registers: HashMap::new(),
        initial_variables: HashMap::new(),
        initial_lets: HashMap::new(),
        call_scope: 0,
        function,
        pc: 0,
        location: info,
        arm: None,
        writes_allowed: true,
        global_state: true,
    });

    frame
}

#[test]
fn loop_back_edge_abbreviates_written_register_values() {
    use smtlib::Exp::{Bvadd, Neq};

    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let mut config = Config::new();
    config.solver_options.finite_domain_enumeration = true;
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
    let shape = EntryIterations { index, end, step: None, indexed: false };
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
    let shape = EntryIterations { index, end, step: None, indexed: false };
    let (_, groups) = group_entry_iterations(&shape, &frame, [index, end].into(), &combinations).unwrap();
    assert_eq!(groups.len(), 1);
    let mut leaves = Vec::new();
    let mut pending = vec![(&groups[0].guard, 0)];
    while let Some((guard, depth)) = pending.pop() {
        assert!(depth <= 7, "65 个组合的析取超过七层");
        match guard {
            Var(sym) => leaves.push(sym.as_u32()),
            Or(left, right) => pending.extend([(right.as_ref(), depth + 1), (left.as_ref(), depth + 1)]),
            _ => panic!("组守卫应为源守卫的析取"),
        }
    }
    assert_eq!(leaves, (0..65).collect::<Vec<_>>());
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
    let shape = EntryIterations { index, end, step: None, indexed: true };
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
