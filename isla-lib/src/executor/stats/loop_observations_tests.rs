use super::*;
use crate::bitvector::b64::B64;
use crate::ir::{Exp, Loc, RETURN};

#[test]
fn loop_layout_distinguishes_count_check_body_branch_and_call() {
    let source = SourceLoc::unknown();
    let function = Name::from_u32(101);
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Goto(1),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
        Instr::Jump(Exp::Id(function), 9, source),
        Instr::Jump(Exp::Id(function), 6, source),
        Instr::Call(Loc::Id(RETURN), false, function, vec![], source),
        Instr::Goto(7),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
        Instr::Goto(1),
        Instr::End,
        Instr::End,
    ];
    let layout = LoopLayout::new(&body);
    assert!(layout.decisions.contains(&2));
    assert!(!layout.decisions.contains(&3));
    assert!(layout.body.contains(&4));
    assert!(!layout.body.contains(&9));
}

#[test]
fn call_arguments_keep_concreteness_and_bit_width() {
    assert_eq!(argument::<B64>(&Val::I128(-1)), json!({"kind":"integer","value":"-1"}));
    assert_eq!(argument(&Val::Bits(B64::new(3, 5))), json!({"kind":"bits","value":"0b00011","width":5}));
    assert_eq!(argument::<B64>(&Val::Symbolic(Sym::from_u32(42))), json!({"kind":"symbolic","symbol":42}));
}

#[test]
fn call_arguments_distinguish_guarded_choices_from_symbols_and_containers() {
    let nested = Val::Guarded(Sym::from_u32(41), Box::new((Val::I64(1), Val::I64(2))));
    let value = Val::<B64>::Guarded(Sym::from_u32(42), Box::new((nested, Val::I64(3))));
    assert_eq!(argument(&value), json!({"kind":"guarded","selector":42,"choices":2}));
    assert_eq!(argument::<B64>(&Val::Symbolic(Sym::from_u32(42))), json!({"kind":"symbolic","symbol":42}));
    assert_eq!(argument(&Val::Vector(vec![value])), json!({"kind":"other"}));
}

#[test]
fn read_observation_requires_a_sample_and_preserves_coverage() {
    let mut observations = LoopObservations::default();
    assert!(observations.json()["decided_read_ite_refs"].is_null());
    observations.record_read(ReadChoices {
        symbolic: true,
        ites: 2,
        explicit_conditions: true,
        decided: 1,
        ..Default::default()
    });
    observations.record_read(ReadChoices::default());
    let report = observations.json();
    assert_eq!(report["decided_read_ite_refs"], 1);
    assert_eq!(report["read_ite_samples"], 2);
    assert_eq!(report["read_ite_symbolic_samples"], 1);
    assert_eq!(report["read_ite_observed"], 2);
    assert_eq!(report["read_ite_explicit_conditions"], 1);
}

#[test]
fn loop_layout_follows_control_flow_when_latch_pc_precedes_header() {
    let source = SourceLoc::unknown();
    let condition = Exp::Id(Name::from_u32(1));
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Goto(3),
        Instr::Jump(condition.clone(), 3, source),
        Instr::End,
        Instr::Jump(condition, 1, source),
        Instr::End,
    ];
    let layout = LoopLayout::new(&body);
    assert_eq!(layout.decisions, BTreeSet::from([1, 3]));
    assert_eq!(layout.body, BTreeSet::from([1, 3]));
}

#[test]
fn loop_layout_observes_exit_jump_before_unconditional_repeat_latch() {
    let source = SourceLoc::unknown();
    let condition = Exp::Id(Name::from_u32(1));
    let body: Vec<Instr<Name, B64>> = vec![
        Instr::Goto(1),
        Instr::Jump(condition.clone(), 4, source),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
        Instr::Goto(5),
        Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
        Instr::Jump(condition, 7, source),
        Instr::Goto(1),
        Instr::End,
    ];
    let layout = LoopLayout::new(&body);
    assert_eq!(layout.decisions, BTreeSet::from([5]));
}
