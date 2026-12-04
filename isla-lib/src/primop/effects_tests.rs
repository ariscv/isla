//! 副作用分类的契约测试；预期名单独立于分类表。
use super::*;
use crate::bitvector::b129::B129;
use std::collections::BTreeMap;

fn expected_effects() -> BTreeMap<&'static str, Effect> {
    [
        (
            Effect::Pure,
            "%i->%i64 %i64->%i %string->%i abs_int add_bits add_bits_int add_int align_bits and_bits and_bool
         append append_64 arith_shiftr bit_to_bool bitvector_update carryless_mul concat_str cons
         count_leading_zeros count_trailing_zeros dec_str decimal_string_of_bits ediv_int emod_int eq_anything
         eq_bit eq_bits eq_bool eq_int eq_string fp128_convert fp128_from_ieee fp128_from_signed
         fp128_from_unsigned fp128_inf fp128_nan fp128_negative_inf fp128_negative_zero fp128_to_ieee
         fp128_zero fp16_convert fp16_from_ieee fp16_from_signed fp16_from_unsigned fp16_inf fp16_nan
         fp16_negative_inf fp16_negative_zero fp16_to_ieee fp16_zero fp32_convert fp32_from_ieee
         fp32_from_signed fp32_from_unsigned fp32_inf fp32_nan fp32_negative_inf fp32_negative_zero
         fp32_to_bf16 fp32_to_ieee fp32_zero fp64_convert fp64_from_ieee fp64_from_signed fp64_from_unsigned
         fp64_inf fp64_nan fp64_negative_inf fp64_negative_zero fp64_to_ieee fp64_zero fp_abs fp_add fp_div
         fp_eq fp_fma fp_gt fp_gteq fp_is_infinite fp_is_nan fp_is_negative fp_is_normal fp_is_positive
         fp_is_subnormal fp_is_zero fp_lt fp_lteq fp_max fp_min fp_mul fp_neg fp_rem fp_round_to_integral
         fp_sqrt fp_sub fp_to_signed128 fp_to_signed16 fp_to_signed32 fp_to_signed64 fp_to_unsigned128
         fp_to_unsigned16 fp_to_unsigned32 fp_to_unsigned64 get_slice_int gf2_poly_mul_mod gt gt_bits_s
         gt_bits_u gteq gteq_bits_s gteq_bits_u hex_str isla_bool_to_bit isla_brev8 isla_carryless_mul
         isla_carryless_mulr isla_clmul isla_clmulh isla_clmulr isla_count_ones isla_cpop isla_cpopw
         isla_init_mask isla_masktypei_result isla_masktypev_result isla_mux2 isla_pack_vreg isla_read_vreg
         isla_rev8 isla_reverse_bits isla_select_int isla_vector_access_or_default isla_vector_rev8
         isla_vector_select isla_xperm4 isla_xperm8 ite length lookup_bits lt lt_bits_s lt_bits_u lteq
         lteq_bits_s lteq_bits_u max_int min_int monomorphize mult_int neg_int neq_bits not not_bits one_if
         ones or_bits or_bool pow2 pow_int prefix_popcount replicate_bits round_nearest_ties_to_away
         round_nearest_ties_to_even round_toward_negative round_toward_positive round_toward_zero sail_signed
         sail_truncate sail_truncateLSB sail_unsigned set_slice set_slice_int shift_bits_left shift_bits_right
         shiftl shiftr shl_int shl_mach_int shr_int shr_mach_int sign_extend slice stable_pack strict_and_bool
         strict_or_bool string_drop string_length string_of_bits string_of_int string_startswith string_take
         sub_bits sub_bits_int sub_int sub_nat tdiv_int tmod_int undefined_string undefined_unit
         undefined_vector vector_access vector_init vector_subrange vector_update vector_update_subrange
         xor_bits zero_extend zero_if zeros",
        ),
        (
            Effect::ReadsMemory,
            "platform_read_mem platform_read_mem_exclusive platform_read_mem_ifetch platform_read_memt read_mem
         read_mem_exclusive read_mem_ifetch",
        ),
        (Effect::ReadsState, "bad_read elf_entry get_cycle_count read_tag_bool sail_get_verbosity sleeping"),
        (Effect::WritesMemory, "platform_write_mem write_mem"),
        (
            Effect::WritesState,
            "%string->%real abs_real add_real address_announce assume bad_write branch_announce cycle_count
         div_real eq_real fp128_undefined fp16_undefined fp32_undefined fp64_undefined gt_real gteq_real
         internal_pick isla_fixed_rounding_incr isla_mask_from_low_bits lt_real lteq_real mark_register
         mark_register_pair mult_real neg_real optimistic_assert pessimistic_assert platform_barrier
         platform_branch_announce platform_synchronize_registers platform_write_mem_exclusive
         platform_write_memt platform_write_tag prerr prerr_bits prerr_endline prerr_int prerr_real
         prerr_string print print_bits print_endline print_int print_real print_string real_power round_down
         round_up sail_putchar sleep_request sqrt_real sub_real synchronize_registers to_real undefined_bit
         undefined_bitvector undefined_bool undefined_int undefined_nat undefined_range undefined_real
         wakeup_request write_mem_exclusive write_tag_bool",
        ),
    ]
    .into_iter()
    .flat_map(|(effect, names)| names.split_ascii_whitespace().map(move |name| (name, effect)))
    .collect()
}

#[test]
fn effect_classification_covers_all_registries() {
    let primops = Primops::<B129>::default();
    let mut effects = BTreeMap::new();
    for name in primops.unary.keys().chain(primops.binary.keys()).chain(primops.variadic.keys()) {
        effects.insert(name.as_str(), effect(name).unwrap_or_else(|| panic!("原语缺少副作用分类：{name}")));
    }
    assert_eq!(effects, expected_effects(), "完整注册名及副作用分类");
    // Reset 名字由配置任意注入，必须按闭包类型分类，不能靠默认空表通过。
    let mut primops = primops;
    primops.consts.insert(
        "配置注入的复位闭包".into(),
        (
            std::sync::Arc::new(|memory, types, solver| {
                let _ = (memory, types, solver);
                Ok(Val::Unit)
            }),
            Effect::WritesState,
        ),
    );
    for (reset, declared) in primops.consts.values() {
        assert_eq!(reset_effect(reset), Effect::WritesState);
        assert_eq!(*declared, Effect::WritesState);
    }
    assert_eq!(effect("不存在的原语"), None);
}

#[test]
fn effect_representatives_and_conservative_cases() {
    for (name, expected) in [
        ("zeros", Effect::Pure),
        ("ones", Effect::Pure),
        ("vector_subrange", Effect::Pure),
        ("isla_read_vreg", Effect::Pure), // 寄存器值来自实参，不访问 frame。
        ("get_cycle_count", Effect::ReadsState),
        ("elf_entry", Effect::ReadsState),
        ("assume", Effect::WritesState),
        ("mark_register", Effect::WritesState),
        ("platform_write_mem", Effect::WritesMemory),
        ("read_mem", Effect::ReadsMemory),
        ("undefined_nat", Effect::WritesState),
        ("internal_pick", Effect::WritesState),
        ("isla_fixed_rounding_incr", Effect::WritesState),
        ("isla_mask_from_low_bits", Effect::WritesState),
        ("print_real", Effect::WritesState),
    ] {
        assert_eq!(effect(name), Some(expected), "分类错误：{name}");
    }
    let names = unary_primops::<B129>()
        .into_keys()
        .chain(binary_primops::<B129>().into_keys())
        .chain(variadic_primops::<B129>().into_keys());
    assert_eq!(names.filter(|name| effect(name) == Some(Effect::MayFork)).count(), 0);
}

#[test]
fn effect_pointer_queries_and_purity_agree() {
    let expected = expected_effects();
    let unary = unary_primops::<B129>();
    // 这些一元空桩与 undefined_unit 的函数体相同，优化器可以让它们共享地址。
    let unit_aliases = ["sail_putchar", "sleep_request", "wakeup_request"].map(|name| unary[name]);
    for (name, f) in unary {
        let by_pointer = unary_effect(f).expect("已注册地址必须有分类");
        let declared = expected[name.as_str()];
        let pointer_effect =
            if name == "undefined_unit" && unit_aliases.iter().any(|&stub| std::ptr::fn_addr_eq(f, stub)) {
                Effect::WritesState
            } else {
                declared
            };
        assert_eq!(
            (effect(&name), Some(by_pointer)),
            (Some(declared), Some(pointer_effect)),
            "一元原语按名及按地址的副作用分类：{name}"
        );
        assert_eq!(is_pure_unary(f), by_pointer == Effect::Pure, "一元纯度不一致：{name}");
    }
    for (name, f) in binary_primops::<B129>() {
        let by_pointer = binary_effect(f).expect("已注册地址必须有分类");
        assert_eq!(
            (effect(&name), Some(by_pointer)),
            (Some(expected[name.as_str()]), Some(expected[name.as_str()])),
            "二元原语按名及按地址的副作用分类：{name}"
        );
        assert_eq!(is_pure_binary(f), by_pointer == Effect::Pure, "二元纯度不一致：{name}");
    }
    for (name, f) in variadic_primops::<B129>() {
        assert_eq!(
            (effect(&name), variadic_effect(f)),
            (Some(expected[name.as_str()]), Some(expected[name.as_str()])),
            "多元原语按名及按地址的副作用分类：{name}"
        );
    }
}

#[test]
fn effect_newly_pure_primops_have_positive_cases() {
    let primops = unary_primops::<B129>();
    for name in [
        "%string->%i",
        "zeros",
        "ones",
        "sail_unsigned",
        "sail_signed",
        "isla_count_ones",
        "isla_cpop",
        "isla_cpopw",
        "isla_brev8",
        "isla_rev8",
        "isla_vector_rev8",
        "undefined_unit",
        "undefined_string",
        "one_if",
        "zero_if",
        "hex_str",
        "dec_str",
        "string_length",
        "string_of_bits",
        "decimal_string_of_bits",
        "string_of_int",
        "monomorphize",
        "round_nearest_ties_to_even",
        "round_nearest_ties_to_away",
        "round_toward_positive",
        "round_toward_negative",
        "round_toward_zero",
        "fp16_nan",
        "fp32_nan",
        "fp64_nan",
        "fp128_nan",
        "fp16_inf",
        "fp32_inf",
        "fp64_inf",
        "fp128_inf",
        "fp16_negative_inf",
        "fp32_negative_inf",
        "fp64_negative_inf",
        "fp128_negative_inf",
        "fp16_zero",
        "fp32_zero",
        "fp64_zero",
        "fp128_zero",
        "fp16_negative_zero",
        "fp32_negative_zero",
        "fp64_negative_zero",
        "fp128_negative_zero",
        "fp_abs",
        "fp_neg",
        "fp_is_normal",
        "fp_is_subnormal",
        "fp_is_zero",
        "fp_is_infinite",
        "fp_is_nan",
        "fp_is_negative",
        "fp_is_positive",
        "fp16_from_ieee",
        "fp32_from_ieee",
        "fp64_from_ieee",
        "fp128_from_ieee",
    ] {
        assert_eq!(effect(name), Some(Effect::Pure), "新增纯原语：{name}");
        // 优化构建允许相同函数体被合并；按名字仍为纯，地址查询必须保守。
        assert_eq!(is_pure_unary(primops[name]), unary_effect(primops[name]) == Some(Effect::Pure));
    }
    let primops = binary_primops::<B129>();
    for name in [
        "strict_and_bool",
        "strict_or_bool",
        "shl_mach_int",
        "shr_mach_int",
        "max_int",
        "min_int",
        "align_bits",
        "sail_truncateLSB",
        "shift_bits_right",
        "shift_bits_left",
        "append_64",
        "vector_access",
        "eq_string",
        "concat_str",
        "string_startswith",
        "string_drop",
        "string_take",
        "cons",
        "undefined_vector",
        "vector_init",
        "carryless_mul",
        "isla_carryless_mul",
        "isla_carryless_mulr",
        "isla_clmul",
        "isla_clmulh",
        "isla_clmulr",
        "isla_xperm4",
        "isla_xperm8",
        "fp_sqrt",
        "fp_round_to_integral",
        "fp16_convert",
        "fp32_convert",
        "fp64_convert",
        "fp128_convert",
        "fp16_from_signed",
        "fp32_from_signed",
        "fp64_from_signed",
        "fp128_from_signed",
        "fp16_from_unsigned",
        "fp32_from_unsigned",
        "fp64_from_unsigned",
        "fp128_from_unsigned",
        "fp_to_signed16",
        "fp_to_signed32",
        "fp_to_signed64",
        "fp_to_signed128",
        "fp_rem",
        "fp_min",
        "fp_max",
        "fp_lteq",
        "fp_lt",
        "fp_gteq",
        "fp_gt",
        "fp_eq",
        "lt_bits_u",
        "lteq_bits_u",
        "gt_bits_u",
        "gteq_bits_u",
        "lt_bits_s",
        "lteq_bits_s",
        "gt_bits_s",
        "gteq_bits_s",
    ] {
        assert_eq!(effect(name), Some(Effect::Pure), "新增纯原语：{name}");
        assert_eq!(is_pure_binary(primops[name]), binary_effect(primops[name]) == Some(Effect::Pure));
    }
    let primops = variadic_primops::<B129>();
    for name in [
        "slice",
        "vector_subrange",
        "vector_update_subrange",
        "bitvector_update",
        "set_slice",
        "get_slice_int",
        "set_slice_int",
        "ite",
        "isla_read_vreg",
        "isla_init_mask",
        "isla_select_int",
        "isla_vector_access_or_default",
        "isla_vector_select",
        "isla_mux2",
        "isla_masktypei_result",
        "isla_masktypev_result",
        "isla_pack_vreg",
        "fp_add",
        "fp_sub",
        "fp_mul",
        "fp_div",
        "fp_fma",
    ] {
        assert_eq!(effect(name), Some(Effect::Pure), "新增纯原语：{name}");
        assert_eq!(variadic_effect(primops[name]), Some(Effect::Pure), "新增多元纯原语的指针分类：{name}");
    }
}

#[test]
fn effect_writes_state_is_not_pure() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let f = unary_primops::<B129>()["assume"];
    assert_eq!(unary_effect(f), Some(Effect::WritesState));
    assert!(!is_pure_unary(f));
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B129>::new(&ctx);
    f(Val::Bool(false), &mut solver, SourceLoc::unknown()).unwrap();
    assert!(solver.check_sat(SourceLoc::unknown()).is_unsat().unwrap());
    assert!(!is_pure_binary(binary_primops::<B129>()["optimistic_assert"]));
}

#[test]
fn effect_classification_covers_load_time_pointer_rewrites() {
    // 直接遍历加载器消费的声明；新增重写项遗漏分类必须在这里失败。
    let rewrites = crate::ir::load_time_binary_primops::<B129>();
    let mut observed = rewrites.map(|(sail_name, primop_name, implementation)| {
        (sail_name, primop_name, effect(primop_name), binary_effect(implementation))
    });
    observed.sort_unstable();
    assert_eq!(
        observed,
        [
            ("(operator <=_s)", "lteq_bits_s", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator <=_u)", "lteq_bits_u", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator <_s)", "lt_bits_s", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator <_u)", "lt_bits_u", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator >=_s)", "gteq_bits_s", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator >=_u)", "gteq_bits_u", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator >_s)", "gt_bits_s", Some(Effect::Pure), Some(Effect::Pure)),
            ("(operator >_u)", "gt_bits_u", Some(Effect::Pure), Some(Effect::Pure)),
        ],
        "加载期的全部重写及名称与地址分类"
    );
}

#[test]
fn effect_const_primops_follow_initialized_values() {
    use crate::ir::URVal;
    for value in [URVal::Init(Val::<B129>::Bool(false)), URVal::Init(Val::Unit), URVal::Init(Val::I64(0))] {
        assert_eq!(effects::const_primop_effect(&value), Effect::Pure);
    }
    for ty in [crate::ir::Ty::Bool, crate::ir::Ty::Bits(16)] {
        assert_eq!(effects::const_primop_effect(&URVal::<B129>::Uninit(ty)), Effect::WritesState);
    }
    assert_eq!(effect("配置中未声明的调用"), None);
}
