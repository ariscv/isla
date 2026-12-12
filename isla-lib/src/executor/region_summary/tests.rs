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

fn bit_pipeline(loop_step: Option<i64>) -> bool {
    let mut shared = SharedState::<B64>::empty(Symtab::new());
    let f = shared.symtab.intern("zpipeline");
    let x = shared.symtab.intern("zx");
    let wide = shared.symtab.intern("zwide");
    let flag = shared.symtab.intern("zflag");
    let index = shared.symtab.intern("zindex");
    let end = shared.symtab.intern("zend");
    let high = shared.symtab.intern("zhigh");
    let info = SourceLoc::unknown();
    let binary = primop::binary_primops();
    let mut body = vec![
        Instr::Init(index, Ty::I64, Exp::I64(0), info),
        Instr::Init(end, Ty::I64, Exp::I64(4), info),
        Instr::Decl(high, Ty::I128, info),
        Instr::PrimopUnary(Loc::Id(high), primop::unary_primops()["%i64->%i"], Exp::I64(7), info),
        Instr::Decl(wide, Ty::AnyBits, info),
        Instr::Init(flag, Ty::Bool, Exp::Bool(false), info),
    ];
    let head = body.len();
    if loop_step.is_some() {
        body.push(Instr::Jump(Exp::Call(Op::Gteq, vec![Exp::Id(index), Exp::Id(end)]), head + 9, info));
    }
    body.extend([
        Instr::PrimopBinary(Loc::Id(x), binary["and_bits"], Exp::Id(x), Exp::Bits(B64::new(7, 8)), info),
        Instr::PrimopBinary(Loc::Id(x), binary["add_bits"], Exp::Id(x), Exp::Bits(B64::new(1, 8)), info),
        Instr::PrimopBinary(Loc::Id(wide), binary["zero_extend"], Exp::Id(x), Exp::I128(16), info),
        Instr::PrimopVariadic(
            Loc::Id(x),
            primop::variadic_primops()["vector_subrange"],
            vec![Exp::Id(wide), Exp::Id(high), Exp::I128(0)],
            info,
        ),
        Instr::PrimopBinary(Loc::Id(flag), binary["eq_bits"], Exp::Id(x), Exp::Bits(B64::new(0, 8)), info),
        Instr::PrimopBinary(Loc::Id(flag), binary["lt_bits_u"], Exp::Id(x), Exp::Bits(B64::new(4, 8)), info),
    ]);
    if let Some(step) = loop_step {
        body.push(Instr::Copy(Loc::Id(index), Exp::Call(Op::Add, vec![Exp::Id(index), Exp::I64(step)]), info));
        body.push(Instr::Goto(head));
    }
    body.extend([Instr::Copy(Loc::Id(RETURN), Exp::Id(flag), info), Instr::End]);
    shared.functions.insert(f, (vec![(x, &Ty::Bits(8))], &Ty::Bool, Box::leak(body.into_boxed_slice())));
    shared.effect_summaries()[&f].can_defer()
}

#[test]
fn fixed_bit_pipeline_defers_in_a_leaf() {
    assert!(bit_pipeline(None));
}

#[test]
fn fixed_bit_pipeline_defers_only_in_proven_counted_loops() {
    assert!(!bit_pipeline(Some(0)));
    assert!(!bit_pipeline(Some(-1)));
    assert!(bit_pipeline(Some(1)));
}

#[test]
fn partial_primops_never_defer_even_when_pure() {
    let info = SourceLoc::unknown();
    let word = Name::from_u32(400);
    let index = Name::from_u32(401);
    let binary = primop::binary_primops();
    let unary = primop::unary_primops();
    let variadic = primop::variadic_primops();
    let ret = Loc::Id(RETURN);
    for (case, op) in [
        Instr::PrimopUnary(ret.clone(), unary["pow2"], Exp::I128(-1), info),
        Instr::PrimopUnary(ret.clone(), unary["abs_int"], Exp::I128(i128::MIN), info),
        Instr::PrimopBinary(ret.clone(), binary["tdiv_int"], Exp::I128(1), Exp::I128(0), info),
        Instr::PrimopBinary(ret.clone(), binary["shl_int"], Exp::I128(1), Exp::Id(index), info),
        Instr::PrimopBinary(ret.clone(), binary["eq_bits"], Exp::Id(word), Exp::Bits(B64::zeros(7)), info),
        Instr::PrimopBinary(ret.clone(), binary["zero_extend"], Exp::Id(word), Exp::I128(7), info),
        Instr::PrimopBinary(ret.clone(), binary["sign_extend"], Exp::Id(word), Exp::Id(index), info),
        Instr::PrimopBinary(ret.clone(), binary["vector_access"], Exp::Id(word), Exp::I128(8), info),
        Instr::PrimopVariadic(ret.clone(), variadic["slice"], vec![Exp::Id(word), Exp::Id(index), Exp::I128(1)], info),
        Instr::PrimopVariadic(ret.clone(), variadic["slice"], vec![Exp::Id(word), Exp::I128(7), Exp::I128(2)], info),
        Instr::PrimopVariadic(
            ret.clone(),
            variadic["vector_subrange"],
            vec![Exp::Id(word), Exp::I128(8), Exp::I128(0)],
            info,
        ),
        Instr::PrimopVariadic(
            ret.clone(),
            variadic["vector_subrange"],
            vec![Exp::Id(word), Exp::I128(1), Exp::I128(2)],
            info,
        ),
        Instr::PrimopVariadic(
            ret.clone(),
            variadic["vector_update"],
            vec![Exp::Id(word), Exp::I128(-1), Exp::Bits(B64::zeros(1))],
            info,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let leaf = shared.symtab.intern("zpartial");
        let body = Box::leak(vec![op, Instr::End].into_boxed_slice());
        shared.functions.insert(leaf, (vec![(word, &Ty::Bits(8)), (index, &Ty::I128)], &Ty::I128, body));
        assert!(!shared.effect_summaries()[&leaf].can_defer(), "部分原语用例 {case}");
    }
}

#[test]
fn unwrap_requires_a_known_payload_even_with_a_matching_guard() {
    let info = SourceLoc::unknown();
    for (tested, other_edge, expected) in [(1, 3, true), (2, 3, false), (1, 1, false)] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let arg = shared.symtab.intern("zinput");
        let leaf = shared.symtab.intern("zmatch");
        let union = shared.symtab.intern("zchoice");
        let ty = Ty::Union(union);
        let body = vec![
            Instr::Jump(Exp::Kind(Name::from_u32(tested), Box::new(Exp::Id(arg))), other_edge, info),
            Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(Name::from_u32(1), Box::new(Exp::Id(arg))), info),
            Instr::End,
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info),
            Instr::End,
        ];
        shared.functions.insert(leaf, (vec![(arg, &ty)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        assert!(!function_effect_summaries(&shared)[&leaf].can_defer());
        let other = Name::from_u32(2);
        shared.type_info.unions.insert(union, vec![(Name::from_u32(1), Ty::Bool), (other, Ty::Unit)]);
        let summary = &shared.effect_summaries()[&leaf];
        assert!(!summary.can_defer());
        assert_eq!(summary.can_defer_with(&[LocalSlot::Constructor(other)]), expected);
    }
}

#[test]
fn slice_after_a_diamond_uses_only_common_constants() {
    let info = SourceLoc::unknown();
    for (index, expected) in [(7, true), (8, false), (i128::MAX, false)] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let leaf = shared.symtab.intern("zslice");
        let flag = shared.symtab.intern("zflag");
        let start = shared.symtab.intern("zstart");
        let body = vec![
            Instr::Jump(Exp::Id(flag), 3, info),
            Instr::Init(start, Ty::I128, Exp::I128(7), info),
            Instr::Goto(4),
            Instr::Init(start, Ty::I128, Exp::I128(index), info),
            Instr::PrimopVariadic(
                Loc::Id(RETURN),
                primop::variadic_primops()["slice"],
                vec![Exp::Bits(B64::zeros(8)), Exp::Id(start), Exp::I128(1)],
                info,
            ),
            Instr::End,
        ];
        shared.functions.insert(leaf, (vec![(flag, &Ty::Bool)], &Ty::Bits(1), Box::leak(body.into_boxed_slice())));
        assert_eq!(shared.effect_summaries()[&leaf].can_defer(), expected);
    }
}

#[test]
fn signed_comparisons_and_integer_conversions_respect_representation_limits() {
    use crate::bitvector::b129::B129;
    for (width, signed, unsigned) in [(127, true, true), (128, true, false), (129, false, false)] {
        let mut shared = SharedState::<B129>::empty(Symtab::new());
        let x = shared.symtab.intern("zx");
        let info = SourceLoc::unknown();
        let ty = Ty::Bits(width);
        for (name, op, result, expected) in [
            (
                "zcompare",
                Instr::PrimopBinary(Loc::Id(RETURN), primop::lt_bits_s, Exp::Id(x), Exp::Id(x), info),
                &Ty::Bool,
                signed,
            ),
            (
                "zunsigned",
                Instr::PrimopUnary(Loc::Id(RETURN), primop::unary_primops()["sail_unsigned"], Exp::Id(x), info),
                &Ty::I128,
                unsigned,
            ),
        ] {
            let f = shared.symtab.intern(name);
            shared.functions.insert(f, (vec![(x, &ty)], result, Box::leak(vec![op, Instr::End].into_boxed_slice())));
            assert_eq!(function_effect_summaries(&shared)[&f].can_defer(), expected, "{name} {width}");
        }
    }
}

#[test]
fn nested_unwrap_requires_proof_for_each_payload() {
    let info = SourceLoc::unknown();
    for (skip, overwrite) in [(false, false), (true, false), (false, true)] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let leaf = shared.symtab.intern("zclassify");
        let input = shared.symtab.intern("zinput");
        let other = shared.symtab.intern("zother");
        let outer = shared.symtab.intern("zouter");
        let inner = shared.symtab.intern("zinner");
        let a = shared.symtab.intern("za");
        let b = shared.symtab.intern("zb");
        let c = shared.symtab.intern("zc");
        let d = shared.symtab.intern("zd");
        shared.type_info.unions.insert(outer, vec![(a, Ty::Unit), (b, Ty::Union(inner))]);
        shared.type_info.unions.insert(inner, vec![(c, Ty::Unit), (d, Ty::Bool)]);
        let payload = Exp::Unwrap(b, Box::new(Exp::Id(input)));
        let body = vec![
            Instr::Jump(Exp::Kind(a, Box::new(Exp::Id(input))), if skip { 5 } else { 2 }, info),
            Instr::Goto(8),
            Instr::Jump(Exp::Kind(b, Box::new(Exp::Id(input))), 5, info),
            Instr::Jump(Exp::Kind(c, Box::new(payload.clone())), 5, info),
            Instr::Goto(8),
            if overwrite { Instr::Copy(Loc::Id(input), Exp::Id(other), info) } else { Instr::Goto(6) },
            Instr::Copy(Loc::Id(RETURN), Exp::Unwrap(d, Box::new(payload)), info),
            Instr::End,
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info),
            Instr::End,
        ];
        let ty = Ty::Union(outer);
        shared
            .functions
            .insert(leaf, (vec![(input, &ty), (other, &ty)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        let summary = &shared.effect_summaries()[&leaf];
        assert!(!summary.can_defer(), "跳过检查={skip}，改写={overwrite}");
        assert!(summary.can_defer_with(&[LocalSlot::Constructor(a), LocalSlot::Init]));
        assert!(!summary.can_defer_with(&[LocalSlot::Constructor(b), LocalSlot::Init]));
    }
}

#[test]
fn xperm_indices_must_fit_the_element_width() {
    for (op, width, expected) in [
        ("isla_xperm4", 64, true),
        ("isla_xperm4", 68, false),
        ("isla_xperm8", 2048, true),
        ("isla_xperm8", 2056, false),
    ] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let x = shared.symtab.intern("zx");
        let f = shared.symtab.intern("zpermute");
        let ty = Ty::Bits(width);
        let body = vec![
            Instr::PrimopBinary(
                Loc::Id(RETURN),
                primop::binary_primops()[op],
                Exp::Id(x),
                Exp::Id(x),
                SourceLoc::unknown(),
            ),
            Instr::End,
        ];
        shared.functions.insert(f, (vec![(x, &ty)], &ty, Box::leak(body.into_boxed_slice())));
        assert_eq!(shared.effect_summaries()[&f].can_defer(), expected, "{op} {width}");
    }
}

#[test]
fn list_operations_require_recursively_fixed_element_widths() {
    let info = SourceLoc::unknown();
    for (field_ty, expected) in [(Ty::Bits(8), true), (Ty::AnyBits, false), (Ty::Vector(Box::new(Ty::Bool)), false)] {
        for nested in [false, true] {
            let mut shared = SharedState::<B64>::empty(Symtab::new());
            let [x, xs, record, field, union, tag] =
                ["zx", "zxs", "zrecord", "zfield", "zchoice", "ztag"].map(|s| shared.symtab.intern(s));
            shared.type_info.structs.insert(record, [(field, Ty::FixedVector(2, Box::new(field_ty.clone())))].into());
            shared.type_info.unions.insert(union, vec![(tag, Ty::Struct(record))]);
            let element = if nested { Ty::List(Box::new(Ty::Union(union))) } else { field_ty.clone() };
            let list = Ty::List(Box::new(element.clone()));
            for (name, instr, result) in [
                ("zempty", Instr::Copy(Loc::Id(RETURN), Exp::Call(Op::IsEmpty, vec![Exp::Id(xs)]), info), &Ty::Bool),
                (
                    "zcons",
                    Instr::PrimopBinary(
                        Loc::Id(RETURN),
                        primop::binary_primops()["cons"],
                        Exp::Id(x),
                        Exp::Id(xs),
                        info,
                    ),
                    &list,
                ),
            ] {
                let f = shared.symtab.intern(name);
                shared.functions.insert(
                    f,
                    (vec![(x, &element), (xs, &list)], result, Box::leak(vec![instr, Instr::End].into_boxed_slice())),
                );
                assert_eq!(function_effect_summaries(&shared)[&f].can_defer(), expected, "{name} {element:?}");
            }
        }
    }
}

#[test]
fn only_the_single_declared_constructor_is_unconditionally_available() {
    for (requested, expected) in [(1, true), (2, false)] {
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let [f, arg, union] = ["zunwrap", "zarg", "zchoice"].map(|s| shared.symtab.intern(s));
        shared.type_info.unions.insert(union, vec![(Name::from_u32(1), Ty::Bool)]);
        let ty = Ty::Union(union);
        let unwrap = Exp::Unwrap(Name::from_u32(requested), Box::new(Exp::Id(arg)));
        let body = vec![Instr::Copy(Loc::Id(RETURN), unwrap, SourceLoc::unknown()), Instr::End];
        shared.functions.insert(f, (vec![(arg, &ty)], &Ty::Bool, Box::leak(body.into_boxed_slice())));
        assert_eq!(shared.effect_summaries()[&f].can_defer(), expected);
    }
}

#[test]
fn a_proven_index_range_does_not_initialize_vector_elements() {
    let mut shared = SharedState::<B64>::empty(Symtab::new());
    let [vector, index, item] = ["zvector", "zindex", "zitem"].map(|s| shared.symtab.intern(s));
    let info = SourceLoc::unknown();
    let body = [
        Instr::Decl(item, Ty::Bits(8), info),
        Instr::PrimopBinary(Loc::Id(item), primop::vector_access, Exp::Id(vector), Exp::Id(index), info),
        Instr::PrimopUnary(Loc::Id(RETURN), primop::length, Exp::Id(item), info),
        Instr::End,
    ];
    let cfg = RegionCfg::new(&body, RegionOptions::default());
    for (slot, expected) in [(LocalSlot::VectorLen(2), false), (LocalSlot::InitializedVector(2), true)] {
        let entry = HashMap::from([(vector, slot), (index, LocalSlot::Scalar), (RETURN, LocalSlot::Uninit)]);
        assert_eq!(local_effects(&body, &cfg, &shared, None, entry, Some(1)), (Effect::Pure, expected));
    }
}
