use super::*;
use crate::bitvector::b64::B64;

fn logging_program(value: Option<bool>) -> (SharedState<'static, B64>, Name) {
    let mut shared = SharedState::empty(Symtab::new());
    let getter = shared.symtab.intern("zconstant_candidate");
    let caller = shared.symtab.intern("zcaller_candidate");
    let flag = shared.symtab.intern("zflag_candidate");
    let unit = shared.symtab.intern("zunit_candidate");
    let source = SourceLoc::unknown();
    let getter_body = Box::leak(
        vec![Instr::Copy(Loc::Id(RETURN), value.map(Exp::Bool).unwrap_or(Exp::Id(flag)), source), Instr::End]
            .into_boxed_slice(),
    );
    shared.functions.insert(getter, (vec![(flag, &Ty::Bool)], &Ty::Bool, getter_body));
    let body = Box::leak(
        vec![
            Instr::Decl(flag, Ty::Bool, source),
            Instr::Decl(unit, Ty::Unit, source),
            Instr::Call(Loc::Id(flag), false, getter, vec![Exp::Id(flag)], source),
            Instr::Jump(Exp::Id(flag), 6, source),
            Instr::Copy(Loc::Id(RETURN), Exp::Unit, source),
            Instr::End,
            Instr::PrimopUnary(
                Loc::Id(unit),
                primop::unary_primops()["print"],
                Exp::String("真实副作用".into()),
                source,
            ),
            Instr::Copy(Loc::Id(RETURN), Exp::Unit, source),
            Instr::End,
        ]
        .into_boxed_slice(),
    );
    shared.functions.insert(caller, (vec![], &Ty::Unit, body));
    (shared, caller)
}

#[test]
fn constant_false_call_does_not_make_unreachable_io_a_static_rejection() {
    let (shared, caller) = logging_program(Some(false));
    let summaries = shared.effect_summaries();
    let summary = &summaries[&caller];
    assert!(summary.rejection.is_none(), "已证明不可能到达的打印不能阻止区域合并");
    assert_eq!(summary.effect, Effect::Pure);
    let actual_io = instruction_effect(caller, 6, &shared.functions[&caller].2[6], &shared, &HashMap::new()).unwrap();
    assert_eq!(actual_io.reason, SpeculativeRejectReason::HostIo, "实际到达打印时仍须在执行前拒绝");
}

#[test]
fn constant_true_and_unknown_calls_keep_real_io_rejection() {
    for value in [Some(true), None] {
        let (shared, caller) = logging_program(value);
        let summaries = shared.effect_summaries();
        let summary = &summaries[&caller];
        assert_eq!(summary.rejection.as_ref().unwrap().reason, SpeculativeRejectReason::HostIo);
    }
}

#[test]
fn constant_function_assumption_does_not_reuse_the_original_literal_return() {
    let (mut shared, caller) = logging_program(Some(false));
    shared.function_assumptions.push(("zconstant_candidate".into(), vec![None], crate::smt::smtlib::Exp::Bool(true)));
    let summaries = shared.effect_summaries();
    let getter = shared.symtab.lookup("zconstant_candidate");
    assert_eq!(summaries[&getter].constant_return, None, "函数假设可以替代原函数体的返回值");
    assert_eq!(summaries[&caller].rejection.as_ref().unwrap().reason, SpeculativeRejectReason::HostIo);
}

#[test]
fn constant_function_regions_exclude_dead_io_from_static_scan() {
    use crate::ir::regions::{FunctionRegions, RegionPoint};
    let (shared, caller) = logging_program(Some(false));
    let summaries = shared.effect_summaries();
    let constants =
        summaries.iter().filter_map(|(name, summary)| summary.constant_return.map(|value| (*name, value))).collect();
    let mut analysis = FunctionRegions::with_options(shared.functions[&caller].2, RegionOptions::default())
        .with_constant_returns(constants);
    let successors: Vec<_> = analysis.cfg().successors(3).collect();
    assert_eq!(successors, vec![(RegionPoint::Instruction(4), crate::ir::regions::EdgeKind::Jump(false))]);
    let region = analysis.region(3).unwrap();
    assert!(!region.nodes.contains(&6), "不可达打印不能出现在候选区域扫描中");
}

#[test]
fn deferred_reads_require_an_initialized_local_on_every_incoming_path() {
    let mut shared = SharedState::<B64>::empty(Symtab::new());
    let x = shared.symtab.intern("zx");
    let slot = shared.symtab.intern("zslot");
    let info = SourceLoc::unknown();
    for (index, init, expected) in [
        (0, Instr::Decl(slot, Ty::Bool, info), false),
        (1, Instr::Init(slot, Ty::Bool, Exp::Undefined(Ty::Bool), info), false),
        (2, Instr::Init(slot, Ty::Bool, Exp::Bool(false), info), true),
    ] {
        let function = shared.symtab.intern(["zdecl", "zundefined", "zinit"][index]);
        let body = vec![
            Instr::Jump(Exp::Id(x), 3, info),
            init,
            Instr::Goto(4),
            Instr::Init(slot, Ty::Bool, Exp::Bool(true), info),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(slot), info),
            Instr::End,
        ];
        shared.functions.insert(function, (vec![(x, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let summary = &function_effect_summaries(&shared)[&function];
        assert_eq!(summary.normal_body, expected, "分支初始化用例 {index}");
    }
}

#[test]
fn deferred_bitvector_subtraction_requires_a_matching_fixed_width() {
    let info = SourceLoc::unknown();
    for (ty, expected) in [(&Ty::Bits(2), true), (&Ty::Bits(3), false), (&Ty::AnyBits, false)] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let word = shared.symtab.intern("zword");
        let leaf = shared.symtab.intern("zsubtract");
        let sub = Exp::Call(Op::Bvsub, vec![Exp::Id(word), Exp::Bits(B64::new(1, 2))]);
        let body = vec![Instr::Copy(Loc::Id(RETURN), sub, info), Instr::End];
        shared.functions.insert(leaf, (vec![(word, ty)], &Ty::Bits(2), Box::leak(body.into_boxed_slice())));
        assert_eq!(shared.effect_summaries()[&leaf].normal_body, expected, "{ty:?}");
    }
}

#[test]
fn forward_diamonds_combine_incoming_bindings_before_visiting_the_suffix() {
    let mut shared = SharedState::<B64>::empty(Symtab::new());
    let flag = shared.symtab.intern("zflag");
    let function = shared.symtab.intern("zdiamonds");
    let info = SourceLoc::unknown();
    let mut body = Vec::new();
    for i in 0..32 {
        let pc = body.len();
        body.extend([
            Instr::Jump(Exp::Id(flag), pc + 3, info),
            Instr::Decl(Name::from_u32(2000 + 2 * i), Ty::Bool, info),
            Instr::Goto(pc + 4),
            Instr::Decl(Name::from_u32(2001 + 2 * i), Ty::Bool, info),
        ]);
    }
    body.extend([Instr::Copy(Loc::Id(RETURN), Exp::Id(flag), info), Instr::End]);
    shared.functions.insert(function, (vec![(flag, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    LOCAL_VISITS.set(0);
    assert!(shared.effect_summaries()[&function].can_defer());
    assert_eq!(LOCAL_VISITS.get(), 130);
}
