use super::super::tests::{copy, name};
use super::*;
use crate::bitvector::b64::B64;
use crate::ir::HAVE_EXCEPTION;
use crate::source_loc::SourceLoc;

fn op(op: Op, args: Vec<Exp<Name>>) -> Exp<Name> {
    Exp::Call(op, args)
}

#[test]
fn loop_control_finished_and_foreach_use_only_the_bound() {
    let i = name(1);
    let n = name(2);
    let finished = name(3);
    let read = name(4);
    let loc = SourceLoc::unknown();
    // 与 L2 一样，两臂先改下标或 finished，再由 finished 决定是否回边。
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
    let found = FunctionRegions::new(&repeat, HAVE_EXCEPTION).loop_controls();
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].head, found[0].comparison, found[0].source), (2, 2, Source::Parameter(n)));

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
        let found = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls();
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].head, found[0].comparison, found[0].source), (1, 1, Source::Parameter(n)));
        body[2] = Instr::Call(Loc::Id(read), false, name(9), vec![Exp::Ref(i)], loc);
        assert!(FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls().is_empty());
    }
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
    let found = FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].source, Source::Local { pc: 1, slot: remaining });
    body[6] = Instr::Goto(7);
    assert!(FunctionRegions::new(&body, HAVE_EXCEPTION).loop_controls().is_empty());
}
