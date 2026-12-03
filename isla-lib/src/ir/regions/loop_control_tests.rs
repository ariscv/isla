use super::super::tests::{copy, name};
use super::*;
use crate::bitvector::b64::B64;
use crate::ir::HAVE_EXCEPTION;
use crate::source_loc::SourceLoc;

fn op(op: Op, args: Vec<Exp<Name>>) -> Exp<Name> {
    Exp::Call(op, args)
}

#[test]
fn register_index_crosses_offset_helper_without_selecting_written_data_or_counter() {
    use crate::ir::{SharedState, Symtab, WRITE_REGISTER_FROM_VECTOR};
    let [outer, writer, offset, index, data, counter, bank, tmp, bound] =
        [100, 101, 102, 103, 104, 105, 106, 107, 108].map(name);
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
        Instr::Jump(op(Op::Eq, vec![Exp::Id(counter), Exp::Id(bound)]), 5, loc),
        call(tmp, writer, vec![Exp::Id(index), Exp::Id(data), Exp::Id(counter), Exp::Id(bank)]),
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
            iterations: Some(EntryIterations { index, end, step: Some(step), indexed: false }),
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
    assert_eq!(EntryIterations::count(4, 3), Some(0));
    assert_eq!(EntryIterations::count(-2, -2), Some(1));
    assert_eq!(EntryIterations::count(-2, 2), Some(5));
    assert_eq!(EntryIterations::count(i64::MIN, i64::MAX - 1), Some(i128::from(u64::MAX)));
    assert_eq!(EntryIterations::count(i64::MAX, i64::MAX), None);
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
    let fields = [name(3), name(4), name(5)];
    let ty = name(6);
    let other = name(7);
    let loc = SourceLoc::unknown();
    let end = || op(Op::Sub, vec![Exp::Id(parameter), Exp::I128(1)]);
    let tuple =
        |first, last, step| Exp::Struct(ty, Vec::from_iter(fields.into_iter().zip([first, last, Exp::I64(step)])));
    let mut helper: Vec<Instr<Name, B64>> = vec![
        Instr::Jump(Exp::Id(direction), 3, loc),
        copy(RETURN, tuple(Exp::I128(0), end(), 1)),
        Instr::Goto(4),
        copy(RETURN, tuple(end(), Exp::I128(0), -1)),
        Instr::End,
    ];
    assert!(proves_order(&helper, parameter, fields, &HashMap::new()));
    assert!(!proves_order(&helper, parameter, fields, &HashMap::from([(direction, Ty::Bool)])));
    helper[3] = copy(RETURN, tuple(Exp::Id(other), Exp::I128(0), -1));
    assert!(!proves_order(&helper, parameter, fields, &HashMap::new()));
}
