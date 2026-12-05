use super::super::tests::{copy, name};
use super::*;
use crate::bitvector::b64::B64;
use crate::ir::HAVE_EXCEPTION;
use crate::source_loc::SourceLoc;

fn op(op: Op, args: Vec<Exp<Name>>) -> Exp<Name> {
    Exp::Call(op, args)
}

#[test]
fn constant_arithmetic_respects_ir_widths_and_conversions() {
    let [wide, narrow, overflow, sum] = [100, 101, 102, 103].map(name);
    let loc = SourceLoc::unknown();
    let primitives = Primitives::<B64>::new();
    let unary = |out, fun, exp| Instr::PrimopUnary(Loc::Id(out), primitives.unary[fun], exp, loc);
    let body = [
        unary(wide, "%i64->%i", Exp::Bits(B64::new(u64::MAX, 64))),
        unary(narrow, "%i->%i64", Exp::I128(-7)),
        unary(overflow, "%i->%i64", Exp::I128(i128::from(i64::MAX) + 1)),
        Instr::PrimopBinary(Loc::Id(sum), primitives.binary["add_int"], Exp::I128(i128::MAX), Exp::I128(1), loc),
        Instr::End,
    ];
    let cfg = RegionCfg::new(&body, RegionOptions::default());
    let addresses = HashSet::new();
    let mut slice = Slice::new(&body, &cfg, &primitives, &addresses);
    assert_eq!(slice.exp(4, &op(Op::Add, vec![Exp::I64(i64::MAX), Exp::I64(1)]), &[]), Some(Term::I64(i64::MIN)));
    assert_eq!(
        slice.exp(4, &op(Op::Bvadd, vec![Exp::Bits(B64::new(3, 2)), Exp::Bits(B64::new(1, 2))]), &[]),
        Some(Term::Bits(0, 2))
    );
    assert_eq!(slice.exp(4, &op(Op::Signed(64), vec![Exp::Bits(B64::new(7, 3))]), &[]), Some(Term::I64(-1)));
    assert_eq!(slice.exp(4, &op(Op::Unsigned(64), vec![Exp::Bits(B64::new(u64::MAX, 64))]), &[]), Some(Term::I64(-1)));
    assert_eq!(slice.variable(4, wide, &[]), Some(Term::Int(-1)));
    assert_eq!(slice.variable(4, narrow, &[]), Some(Term::I64(-7)));
    assert_eq!(slice.variable(4, overflow, &[]), None);
    assert_eq!(slice.variable(4, sum, &[]), Some(Term::Int(i128::MIN)));
}

#[test]
fn latch_search_keeps_pending_instructions_after_virtual_exit() {
    let body: [Instr<Name, B64>; 2] = [Instr::Goto(1), Instr::End];
    let mut cfg = RegionCfg::new(&body, RegionOptions::default());
    // 虚拟出口先从待查栈弹出，真实后继仍然可达。
    let first = cfg.graph.find_edge(cfg.pcs[0], cfg.pcs[1]).unwrap();
    cfg.graph.remove_edge(first).unwrap();
    cfg.graph.add_edge(cfg.pcs[0], cfg.exit, EdgeKind::AssertionFailure);
    cfg.graph.add_edge(cfg.pcs[0], cfg.pcs[1], EdgeKind::Goto);
    let primitives = Primitives::new();
    let members = BTreeSet::from([0, 1]);
    let addresses = HashSet::new();
    let slice = Slice { members: &members, ..Slice::new(&body, &cfg, &primitives, &addresses) };
    assert!(reaches_latch(&slice, RegionPoint::Instruction(0), &[1], &BTreeSet::new()));
}

#[test]
fn register_index_crosses_offset_helper_without_selecting_written_data_or_counter() {
    use crate::ir::{SharedState, Symtab, WRITE_REGISTER_FROM_VECTOR};
    let [outer, writer, offset, index, data, counter, bank, tmp, bound, selector, staged] =
        [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110].map(name);
    let bank_ty = Ty::FixedVector(4, Box::new(Ty::Ref(Box::new(Ty::Bits(2)))));
    let bits = Ty::Bits(2);
    let loc = SourceLoc::unknown();
    let call = |dst, callee, args| Instr::Call(Loc::Id(dst), false, callee, args, loc);
    let offset_body: Vec<Instr<Name, B64>> =
        vec![copy(RETURN, op(Op::Bvadd, vec![Exp::Id(index), Exp::Id(counter)])), Instr::End];
    let writer_body = vec![
        call(tmp, offset, vec![Exp::Id(index), Exp::Id(counter)]),
        call(RETURN, WRITE_REGISTER_FROM_VECTOR, vec![Exp::Id(tmp), Exp::Id(data), Exp::Id(bank)]),
        Instr::End,
    ];
    let outer_body = vec![
        Instr::Init(counter, bits.clone(), Exp::Bits(B64::new(0, 2)), loc),
        Instr::Jump(op(Op::Eq, vec![Exp::Id(counter), Exp::Id(bound)]), 10, loc),
        Instr::Jump(Exp::Id(selector), 5, loc),
        copy(staged, Exp::Id(index)),
        Instr::Goto(6),
        copy(staged, op(Op::Bvxor, vec![Exp::Id(index), Exp::Bits(B64::new(1, 2))])),
        call(tmp, writer, vec![Exp::Id(staged), Exp::Id(data), Exp::Id(counter), Exp::Id(bank)]),
        copy(staged, Exp::Id(data)),
        copy(counter, op(Op::Bvadd, vec![Exp::Id(counter), Exp::Bits(B64::new(1, 2))])),
        Instr::Goto(1),
        Instr::End,
    ];
    let mut shared = SharedState::empty(Symtab::new());
    let args = vec![(index, &bits), (data, &bits), (counter, &bits), (bank, &bank_ty)];
    shared.functions.insert(offset, (vec![(index, &bits), (counter, &bits)], &bits, &offset_body));
    shared.functions.insert(writer, (args, &Ty::Unit, &writer_body));
    shared
        .functions
        .insert(outer, (vec![(index, &bits), (data, &bits), (bound, &bits), (bank, &bank_ty)], &Ty::Unit, &outer_body));
    let sites = FunctionRegions::new(&outer_body, HAVE_EXCEPTION).loop_controls(Some((outer, &shared)));
    let index_sites: Vec<_> = sites.iter().filter(|s| s.ty.as_ref() == Some(&bits)).collect();
    assert_eq!(index_sites.len(), 1);
    assert_eq!(index_sites[0].source, Source::RegisterIndex { pc: 1, slot: index, registers: 4 });
}

#[test]
fn first_iteration_shares_a_call_with_no_order_record() {
    let [count, derived, consume, result] = [100, 101, 102, 103].map(name);
    let loc = SourceLoc::unknown();
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Init(count, Ty::I64, Exp::I64(3), loc),
        Instr::Init(derived, Ty::I64, op(Op::Add, vec![Exp::Id(count), Exp::I64(2)]), loc),
        Instr::Decl(result, Ty::I64, loc),
        Instr::Call(Loc::Id(result), false, consume, vec![Exp::I64(7)], loc),
        Instr::Jump(op(Op::Eq, vec![Exp::Id(count), Exp::I64(0)]), 7, loc),
        copy(count, op(Op::Sub, vec![Exp::Id(count), Exp::I64(1)])),
        Instr::Goto(3),
        copy(RETURN, Exp::Id(derived)),
        Instr::End,
    ];
    let regions = FunctionRegions::new(&body, HAVE_EXCEPTION);
    let sites = regions.loop_controls(None);
    assert_eq!(sites[0].source, Source::Local { pc: 3, slot: count });
    let prefix = regions
        .find_shared_prefix(&sites[0], &HashMap::new(), |_| Some(primop::Effect::ReadsState))
        .expect("共同调用无需顺序记录");
    assert_eq!(prefix.region.join, RegionPoint::Instruction(4));
    assert_eq!(prefix.recovery.iter().map(|slot| slot.name).collect::<Vec<_>>(), vec![count]);
}

#[test]
fn aliased_general_stride_retains_an_iteration_plan() {
    let [index, end, start, limit, test, next] = [100, 101, 102, 103, 104, 105].map(name);
    let loc = SourceLoc::unknown();
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Init(index, Ty::I64, Exp::Id(start), loc),
        Instr::Init(end, Ty::I64, Exp::Id(limit), loc),
        copy(test, op(Op::Lteq, vec![Exp::Id(end), Exp::Id(index)])),
        Instr::Jump(Exp::Id(test), 5, loc),
        Instr::Goto(9),
        copy(next, op(Op::Sub, vec![Exp::Id(index), Exp::I64(2)])),
        copy(index, Exp::Id(next)),
        Instr::Goto(2),
        Instr::Exit(crate::ir::ExitCause::Explicit, loc),
        Instr::End,
    ];
    let sites = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None);
    let Source::Entry { iterations: Some(plan), .. } = &sites[0].source else {
        panic!("别名与非单位步长应保留轮数计划");
    };
    assert_eq!((plan.increment, plan.inclusive, plan.ascending, plan.exit_when), (-2, true, false, false));
    assert_eq!(plan.count(5, 0, 1), Some(3));
    assert_eq!(plan.count(0, 1, 1), Some(0));
    assert_eq!(plan.count(i64::MIN + 1, i64::MIN, 1), None);
}

#[test]
fn recursive_scalar_rank_follows_aliases_and_nonunit_decrement() {
    let [function, input, alias, test, next] = [100, 101, 102, 103, 104].map(name);
    let loc = SourceLoc::unknown();
    let body: Vec<Instr<Name, B64>> = vec![
        copy(alias, Exp::Id(input)),
        copy(test, op(Op::Gt, vec![Exp::Id(alias), Exp::I64(2)])),
        Instr::Jump(Exp::Id(test), 5, loc),
        copy(RETURN, Exp::Id(alias)),
        Instr::End,
        copy(next, op(Op::Add, vec![Exp::Id(alias), Exp::I64(-3)])),
        Instr::Call(Loc::Id(RETURN), false, function, vec![Exp::Id(next)], loc),
        Instr::End,
    ];
    assert!(matches!(recursive_control(function, &[(input, &Ty::I64)], &body), Some(RecursiveControl::Decreasing(0))));
}

#[test]
fn register_index_reads_declared_slots_in_top_level_initializer() {
    use crate::ir::{SharedState, Symtab, READ_REGISTER_FROM_VECTOR, TOP_LEVEL_LET};
    let [index, bank, result, done] = [100, 101, 102, 103].map(name);
    let loc = SourceLoc::unknown();
    let bits = Ty::Bits(2);
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Init(index, bits.clone(), Exp::Undefined(bits), loc),
        Instr::Decl(bank, Ty::FixedVector(4, Box::new(Ty::Ref(Box::new(Ty::Bits(8))))), loc),
        Instr::Jump(Exp::Id(done), 5, loc),
        Instr::Call(Loc::Id(result), false, READ_REGISTER_FROM_VECTOR, vec![Exp::Id(index), Exp::Id(bank)], loc),
        Instr::Goto(2),
        Instr::End,
    ];
    let shared = SharedState::empty(Symtab::new());
    let sites = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(Some((TOP_LEVEL_LET, &shared)));
    assert!(sites.iter().any(|site| site.source == Source::RegisterIndex { pc: 2, slot: index, registers: 4 }));
}

#[test]
fn loop_control_finished_and_foreach_use_only_the_bound() {
    let i = name(1);
    let n = name(2);
    let finished = name(3);
    let read = name(4);
    let loc = SourceLoc::unknown();
    // 两臂先改下标或 finished，再由 finished 决定是否回边。
    let repeat: Vec<Instr<Name, B64>> = vec![
        Instr::Init(i, Ty::I64, Exp::I64(0), loc),
        Instr::Init(finished, Ty::Bool, Exp::Bool(false), loc),
        Instr::Jump(op(Op::Eq, vec![Exp::Id(i), op(Op::Sub, vec![Exp::Id(n), Exp::I64(1)])]), 5, loc),
        copy(i, op(Op::Add, vec![Exp::Id(i), Exp::I64(1)])),
        Instr::Goto(6),
        copy(finished, Exp::Bool(true)),
        Instr::Jump(Exp::Id(finished), 8, loc),
        Instr::Goto(2),
        Instr::End,
    ];
    let found = FunctionRegions::new(&repeat, HAVE_EXCEPTION).loop_controls(None);
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].head, found[0].comparison, &found[0].source), (2, 2, &Source::Parameter(n)));

    for step in [1, -1] {
        let mut body = vec![
            Instr::Init(i, Ty::I64, Exp::I64(0), loc),
            Instr::Jump(op(if step > 0 { Op::Gt } else { Op::Lt }, vec![Exp::Id(i), Exp::Id(n)]), 6, loc),
            Instr::Call(Loc::Id(read), false, name(9), vec![Exp::Id(i)], loc),
            Instr::Jump(Exp::Id(read), 6, loc),
            copy(i, op(Op::Add, vec![Exp::Id(i), Exp::I64(step)])),
            Instr::Goto(1),
            Instr::End,
        ];
        let found = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None);
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].head, found[0].comparison, &found[0].source), (1, 1, &Source::Parameter(n)));
        body[2] = Instr::Call(Loc::Id(read), false, name(9), vec![Exp::Ref(i)], loc);
        assert!(FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None).is_empty());
    }
}

#[test]
fn loop_control_uses_call_result_tuple_bound() {
    let tuple = name(1);
    let count = name(2);
    let field = name(3);
    let index = name(4);
    let loc = SourceLoc::unknown();
    let mut body: Vec<Instr<Name, B64>> = vec![
        Instr::Decl(tuple, Ty::Struct(name(5)), loc),
        Instr::Call(Loc::Id(tuple), false, name(6), vec![], loc),
        Instr::Init(count, Ty::I64, Exp::Field(Box::new(Exp::Id(tuple)), field), loc),
        Instr::Init(index, Ty::I64, Exp::I64(0), loc),
        Instr::Jump(op(Op::Eq, vec![Exp::Id(index), op(Op::Sub, vec![Exp::Id(count), Exp::I64(1)])]), 7, loc),
        copy(index, op(Op::Add, vec![Exp::Id(index), Exp::I64(1)])),
        Instr::Goto(4),
        Instr::End,
    ];
    let check = |body: &[Instr<Name, B64>]| {
        let sites = FunctionRegions::new(body, HAVE_EXCEPTION).loop_controls(None);
        assert_eq!(sites.len(), 1);
        assert_eq!(
            sites[0].source,
            Source::CallResult { pc: 2, slot: tuple, fields: Arc::from([field]), forwarded_by: vec![] }
        );
        assert_eq!(sites[0].head, 4);
    };
    check(&body);

    // 同一个投影也可作为计数初值，循环内与常量比较。
    body[3] = Instr::Init(index, Ty::I64, op(Op::Add, vec![Exp::Id(count), Exp::I64(2)]), loc);
    body[4] = Instr::Jump(op(Op::Eq, vec![Exp::Id(index), Exp::I64(10)]), 7, loc);
    check(&body);

    // 直接比较结构字段时也在生产者之后切分。
    body[2] = Instr::Decl(count, Ty::I64, loc);
    body[3] = Instr::Init(index, Ty::I64, Exp::I64(0), loc);
    body[4] = Instr::Jump(op(Op::Eq, vec![Exp::Id(index), Exp::Field(Box::new(Exp::Id(tuple)), field)]), 7, loc);
    check(&body);
}

#[test]
fn loop_control_uses_live_entry_values_for_start_end_and_step() {
    let index = name(1);
    let end = name(2);
    let step = name(3);
    let register = name(4);
    let loc = SourceLoc::unknown();
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Init(index, Ty::I64, Exp::Id(register), loc),
        Instr::Init(end, Ty::I64, op(Op::Sub, vec![Exp::Id(register), Exp::I64(1)]), loc),
        Instr::Init(step, Ty::I64, Exp::Id(name(5)), loc),
        Instr::Jump(op(Op::Gt, vec![Exp::Id(index), Exp::Id(end)]), 6, loc),
        copy(index, op(Op::Add, vec![Exp::Id(index), Exp::Id(step)])),
        Instr::Goto(3),
        Instr::End,
    ];
    let sites = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None);
    assert_eq!(sites.len(), 1);
    assert_eq!(
        sites[0].source,
        Source::Entry {
            pc: 3,
            slots: Arc::from([(index, Ty::I64), (end, Ty::I64), (step, Ty::I64)]),
            iterations: Some(EntryIterations {
                index,
                end,
                step: Some(step),
                indexed: false,
                increment: 1,
                inclusive: true,
                ascending: true,
                exit_when: true
            }),
        }
    );
}

#[test]
fn keep_loop_entry_positions_when_the_counter_selects_a_register() {
    use crate::ir::{SharedState, Symtab, WRITE_REGISTER_FROM_VECTOR};
    let [function, index, end, start, bound, bank, result, base] = [100, 101, 102, 103, 104, 105, 106, 107].map(name);
    let loc = SourceLoc::unknown();
    let bank_ty = Ty::FixedVector(32, Box::new(Ty::Ref(Box::new(Ty::I64))));
    for index_selects_slot in [false, true] {
        let (selector, payload) =
            if index_selects_slot { (Exp::Id(index), Exp::I64(0)) } else { (Exp::I64(0), Exp::Id(index)) };
        let body: Vec<Instr<Name, B64>> = vec![
            Instr::Init(index, Ty::I64, Exp::Id(start), loc),
            Instr::Init(end, Ty::I64, Exp::Id(bound), loc),
            Instr::Jump(op(Op::Gt, vec![Exp::Id(index), Exp::Id(end)]), 7, loc),
            Instr::Call(
                Loc::Id(result),
                false,
                WRITE_REGISTER_FROM_VECTOR,
                vec![selector, payload, Exp::Id(bank)],
                loc,
            ),
            Instr::Call(
                Loc::Id(result),
                false,
                WRITE_REGISTER_FROM_VECTOR,
                vec![Exp::Id(base), Exp::I64(0), Exp::Id(bank)],
                loc,
            ),
            copy(index, op(Op::Add, vec![Exp::Id(index), Exp::I64(1)])),
            Instr::Goto(2),
            Instr::End,
        ];
        for base_width in [5, 6] {
            let base_ty = Ty::Bits(base_width);
            let mut shared = SharedState::empty(Symtab::new());
            shared.functions.insert(function, (vec![(bank, &bank_ty), (base, &base_ty)], &Ty::Unit, &body));
            let sites = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(Some((function, &shared)));
            let shape = sites
                .iter()
                .find_map(|site| match &site.source {
                    Source::Entry { pc: 2, iterations, .. } => Some(iterations),
                    _ => None,
                })
                .expect("两个动态端点必须按入口值覆盖");
            assert_eq!(
                shape.as_ref().unwrap().indexed,
                index_selects_slot,
                "位置循环仍须识别零轮，避免为从未执行的寄存器访问展开每一个起点"
            );
            let splits_base =
                sites.iter().any(|site| matches!(site.source, Source::RegisterIndex {slot, ..} if slot==base));
            assert_eq!(splits_base, !index_selects_slot || base_width != 5, "位置拆片中宽度恰好覆盖组的基址可保持符号");
        }
    }
}

#[test]
fn inclusive_loop_count_respects_signed_order_and_wrapping() {
    let plan = EntryIterations {
        index: name(1),
        end: name(2),
        step: None,
        indexed: false,
        increment: 1,
        inclusive: true,
        ascending: true,
        exit_when: true,
    };
    assert_eq!(plan.count(4, 3, 1), Some(0));
    assert_eq!(plan.count(-2, -2, 1), Some(1));
    assert_eq!(plan.count(-2, 2, 1), Some(5));
    assert_eq!(plan.count(i64::MIN, i64::MAX - 1, 1), Some(i128::from(u64::MAX)));
    assert_eq!(plan.count(i64::MAX, i64::MAX, 1), None);
}

#[test]
fn loop_control_uses_current_countdown_after_both_updates() {
    let remaining = name(1);
    let temp = name(2);
    let loc = SourceLoc::unknown();
    let mut body: Vec<Instr<Name, B64>> = vec![
        Instr::Init(remaining, Ty::Bits(2), Exp::Bits(B64::new(3, 2)), loc),
        Instr::Init(temp, Ty::AnyBits, Exp::Id(remaining), loc),
        Instr::Jump(op(Op::Eq, vec![Exp::Id(temp), Exp::Bits(B64::new(0, 2))]), 8, loc),
        Instr::Jump(Exp::Id(name(3)), 6, loc),
        copy(remaining, op(Op::Bvsub, vec![Exp::Id(remaining), Exp::Bits(B64::new(1, 2))])),
        Instr::Goto(7),
        copy(remaining, op(Op::Bvsub, vec![Exp::Id(remaining), Exp::Bits(B64::new(2, 2))])),
        Instr::Goto(1),
        Instr::End,
    ];
    let found = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].source, Source::Local { pc: 1, slot: remaining });
    body[6] = Instr::Goto(7);
    assert!(FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls(None).is_empty());
}

#[test]
fn loop_control_proves_both_orders_for_the_same_parameter() {
    let parameter = name(1);
    let direction = name(2);
    let [first, last, stride, ty, other, nested_ty, nested, label] = [3, 4, 5, 6, 7, 8, 9, 10].map(name);
    let loc = SourceLoc::unknown();
    let end = || op(Op::Sub, vec![Exp::Id(parameter), Exp::I128(1)]);
    let record = |start, end, step| {
        Exp::Struct(
            ty,
            vec![
                (nested, Exp::Struct(nested_ty, vec![(stride, Exp::I64(step)), (last, end)])),
                (label, Exp::Bool(true)),
                (first, start),
            ],
        )
    };
    let mut helper: Vec<Instr<Name, B64>> = vec![
        Instr::Jump(Exp::Id(direction), 3, loc),
        copy(RETURN, record(Exp::I128(0), end(), 1)),
        Instr::Goto(4),
        copy(RETURN, record(end(), Exp::I128(0), -1)),
        Instr::End,
    ];
    let projections = [vec![first], vec![nested, last], vec![nested, stride]];
    assert!(proves_order(&helper, parameter, &projections, &HashMap::new()));
    assert!(!proves_order(&helper, parameter, &projections, &HashMap::from([(direction, Ty::Bool)])));
    helper[3] = copy(RETURN, record(Exp::Id(other), Exp::I128(0), -1));
    assert!(!proves_order(&helper, parameter, &projections, &HashMap::new()));
}
