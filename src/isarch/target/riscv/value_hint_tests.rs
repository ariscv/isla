use super::input_plan::pma_hint_regions;
use super::pma::{PmaAtomicSupport, PmaAttributes, PmaMisalignedFault, PmaRegionConfig, PmaReservability, PmaSize};
use super::RV64;
use crate::isarch::value_hints::*;
use isla_lib::bitvector::b129::B129;
use isla_lib::bitvector::b64::B64;
use isla_lib::bitvector::BV;
use isla_lib::config::MemoryRegionType;
use isla_lib::config::{MemoryRegionConfig, ValueHintConfig, ValueHintTarget, ValuePattern};
use isla_lib::ir::*;
use isla_lib::register::RegisterBindings;
use isla_lib::zencode;
use std::collections::HashMap;

fn anchors_fixture() -> RegionAnchors {
    RegionAnchors { regions: vec![(0x8000_0000, 0x9000_0000)] }
}

fn hint(
    target: ValueHintTarget,
    patterns: &[ValuePattern],
    values: &[u64],
    clauses: Option<&[&str]>,
) -> ValueHintConfig {
    ValueHintConfig {
        target,
        patterns: patterns.to_vec(),
        values: values.to_vec(),
        clauses: clauses.map(|names| names.iter().map(|name| name.to_string()).collect()),
    }
}

/// 属性字段内容对锚点展开无关，构造一个合法的基线即可。
fn baseline_pma_attributes() -> PmaAttributes {
    PmaAttributes {
        readable: true,
        writable: true,
        executable: true,
        cacheable: true,
        coherent: true,
        read_idempotent: true,
        write_idempotent: true,
        supports_cbo_zzero: true,
        misaligned_fault: PmaMisalignedFault::NoFault,
        reservability: PmaReservability::Eventual,
        atomic_support: PmaAtomicSupport::CasQ,
        include_in_device_tree: true,
    }
}

#[test]
fn region_anchors_prefers_concrete_pma_and_skips_symbolic() {
    let ram_attrs = baseline_pma_attributes();
    let pma = vec![
        PmaRegionConfig {
            name: "ram".to_string(),
            base: 0x8000_0000,
            size: PmaSize::Concrete(0x1000_0000),
            attributes: ram_attrs.clone(),
            atomic: None,
            backing: None,
        },
        PmaRegionConfig {
            name: "sym".to_string(),
            base: 0x9000_0000,
            size: PmaSize::Symbolic { min: 0x1000, max: 0x2000 },
            attributes: ram_attrs,
            atomic: None,
            backing: None,
        },
    ];
    let anchors = region_anchors(pma_hint_regions(Some(&pma)), None).unwrap();
    // 符号 size 区域不能提供常量锚点
    assert_eq!(anchors.regions, vec![(0x8000_0000, 0x9000_0000)]);

    // 无具体 PMA 时退回 memory_regions 非 excluded 区域
    let memory = vec![
        MemoryRegionConfig {
            name: "code".to_string(),
            base: 0x0,
            size: 0x1000,
            region_type: MemoryRegionType::Concrete,
        },
        MemoryRegionConfig {
            name: "hole".to_string(),
            base: 0x0200_0000,
            size: 0x2000_0000,
            region_type: MemoryRegionType::Excluded,
        },
    ];
    let anchors = region_anchors(Vec::new(), Some(&memory)).unwrap();
    assert_eq!(anchors.regions, vec![(0x0, 0x1000)]);

    assert!(region_anchors(Vec::new(), None).is_err());
}

#[test]
fn pattern_expansion_boundaries_and_offsets() {
    let anchors = anchors_fixture();
    // pma_boundary_pm1：base/top 各 ±1
    let candidates = expand_pattern(ValuePattern::PmaBoundaryPm1, &anchors).unwrap();
    let values: Vec<u128> = candidates.into_iter().map(|(value, _)| value).collect();
    assert_eq!(values, vec![0x7fff_ffff, 0x8000_0001, 0x8fff_ffff, 0x9000_0001]);

    // misaligned：锚定最低区域基址的奇偏移（对 2/4/8/16B 全部错位）
    let candidates = expand_pattern(ValuePattern::Misaligned, &anchors).unwrap();
    let values: Vec<u128> = candidates.into_iter().map(|(value, _)| value).collect();
    assert_eq!(values, vec![0x8000_0001, 0x8000_0003, 0x8000_0007, 0x8000_000f]);

    // aligned：基址及对齐锚点
    let candidates = expand_pattern(ValuePattern::Aligned, &anchors).unwrap();
    let values: Vec<u128> = candidates.into_iter().map(|(value, _)| value).collect();
    assert_eq!(values, vec![0x8000_0000, 0x8000_0008, 0x8000_0010, 0x8000_1000]);

    // low_hole：最低基址之下的低位地址
    let candidates = expand_pattern(ValuePattern::LowHole, &anchors).unwrap();
    let values: Vec<u128> = candidates.into_iter().map(|(value, _)| value).collect();
    assert_eq!(values, vec![0x0, 0x1, 0xf, 0xfff]);

    // 地图覆盖全部低位时 low_hole 报错
    let covering = RegionAnchors { regions: vec![(0x0, 0x1000)] };
    assert!(expand_pattern(ValuePattern::LowHole, &covering).is_err());

    // vector_bounds 只允许 vector_ctx
    let invalid = hint(ValueHintTarget::Base, &[ValuePattern::VectorBounds], &[], None);
    assert!(hint_pin_sets(&RV64::<B129>::default(), &invalid, "zSTORE", &anchors).is_err());
}

#[test]
fn hint_pin_sets_scope_and_dimensions() {
    let anchors = anchors_fixture();
    // 作用域：clauses 内归一匹配，不在作用域返回空
    let scoped = hint(ValueHintTarget::Base, &[ValuePattern::Misaligned], &[], Some(&["STORE", "zLOAD"]));
    assert_eq!(hint_pin_sets(&RV64::<B129>::default(), &scoped, "zSTORE", &anchors).unwrap().len(), 4);
    assert!(hint_pin_sets(&RV64::<B129>::default(), &scoped, "zVSSEGTYPE", &anchors).unwrap().is_empty());

    // base 维度：整组 GPR 同值（x0 不在集合）
    let global = hint(ValueHintTarget::Base, &[ValuePattern::Misaligned], &[], None);
    let sets = hint_pin_sets(&RV64::<B129>::default(), &global, "zSTORE", &anchors).unwrap();
    assert_eq!(sets.len(), 4);
    assert_eq!(sets[0].pins.len(), 31);
    assert!(sets[0].pins.iter().all(|(reg, _, _)| reg != "x0"));
    assert!(sets[0].pins.iter().all(|(_, value, _)| *value == 0x8000_0001));

    // data 维度：XOR 步进，寄存器间可区分且均非零
    let data = hint(ValueHintTarget::Data, &[ValuePattern::NonzeroPattern], &[], None);
    let sets = hint_pin_sets(&RV64::<B129>::default(), &data, "zVSSEGTYPE", &anchors).unwrap();
    assert_eq!(sets.len(), 3, "nonzero_pattern 三选（步进/掩码/极值）");
    assert_eq!(sets[0].pins.len(), 64, "vr0..vr31 + f0..f31");
    let vr0 = sets[0].pins.iter().find(|(reg, _, _)| reg == "vr0").unwrap();
    let vr1 = sets[0].pins.iter().find(|(reg, _, _)| reg == "vr1").unwrap();
    assert_eq!(vr0.1, 0xA5A5_A5A5_A5A5_A5A5);
    assert_eq!(vr1.1, 0xA5A5_A5A5_A5A5_A5A4, "第 i 个寄存器取 value ^ i");
    assert!(sets[0].pins.iter().all(|(_, value, _)| *value != 0));

    // vector_ctx 维度：vl 界值批 + vstart 0/1 批，每批单寄存器
    let ctx = hint(ValueHintTarget::VectorCtx, &[ValuePattern::VectorBounds], &[], None);
    let sets = hint_pin_sets(&RV64::<B129>::default(), &ctx, "zVSSEGTYPE", &anchors).unwrap();
    assert_eq!(
        sets.into_iter().map(|set| set.pins).collect::<Vec<_>>(),
        [("vl", 0), ("vl", 1), ("vl", 8), ("vl", 16), ("vl", 128), ("vstart", 0), ("vstart", 1)]
            .map(|(register, value)| vec![(register.to_string(), value, PinWidth::Exact)])
    );

    // 显式数值：base 整组同值 / vector_ctx 钉 vl
    let explicit = hint(ValueHintTarget::Base, &[], &[0x8000_1000], None);
    let sets = hint_pin_sets(&RV64::<B129>::default(), &explicit, "zSTORE", &anchors).unwrap();
    assert_eq!(sets.len(), 1);
    assert!(sets[0].pins.iter().all(|(_, value, _)| *value == 0x8000_1000));
    let explicit_ctx = hint(ValueHintTarget::VectorCtx, &[], &[7], None);
    let sets = hint_pin_sets(&RV64::<B129>::default(), &explicit_ctx, "zVSSEGTYPE", &anchors).unwrap();
    assert_eq!(sets[0].pins, vec![("vl".to_string(), 7, PinWidth::Exact)]);
}

/// 构造具体值：64 位 GPR 取原样；128 位 vreg 模式双份重复；Exact 超宽硬失败；
/// 构造具体值结果通过 validate_fixed_prestate_value 的严格类型校验。
#[test]
fn materialize_pins_widths_and_validation() {
    let mut symtab = Symtab::new();
    let x5_text = zencode::encode("x5");
    let vr0_text = zencode::encode("vr0");
    let vr1_text = zencode::encode("vr1");
    let x5_name = symtab.intern(&x5_text);
    let vr0_name = symtab.intern(&vr0_text);
    let vr1_name = symtab.intern(&vr1_text);
    let mut shared_state = SharedState::empty(symtab);
    shared_state.registers.insert(x5_name, Ty::Bits(64));
    shared_state.registers.insert(vr0_name, Ty::Bits(128));
    shared_state.registers.insert(vr1_name, Ty::Bits(128));
    let mut reg_bindings = RegisterBindings::new();
    let x5_ty = Ty::Bits(64);
    let vr0_ty = Ty::Bits(128);
    let vr1_ty = Ty::Bits(128);
    reg_bindings.insert(x5_name, false, UVal::Uninit(&x5_ty));
    reg_bindings.insert(vr0_name, false, UVal::Uninit(&vr0_ty));
    reg_bindings.insert(vr1_name, false, UVal::Uninit(&vr1_ty));
    let lets = Bindings::default();

    let pins = vec![
        ("x5".to_string(), 0x8000_0001, PinWidth::Exact),
        ("vr0".to_string(), 0xA5A5_A5A5_A5A5_A5A5, PinWidth::RepeatToFill),
        ("vr1".to_string(), 0xA5A5_A5A5_A5A5_A5A4, PinWidth::RepeatToFill),
    ];
    let fixed = materialize_pins::<B129>(&pins, &shared_state, &lets, &reg_bindings).unwrap();

    assert_eq!(fixed.get(&x5_name), Some(&Val::Bits(B129::new(0x8000_0001, 64))));
    let vr0 = match fixed.get(&vr0_name) {
        Some(Val::Bits(bits)) => *bits,
        other => panic!("vr0 未构造具体值为位向量: {:?}", other),
    };
    assert_eq!(vr0.len(), 128);
    assert_eq!((vr0 >> B129::new(64, 7)).lower_u64(), 0xA5A5_A5A5_A5A5_A5A5, "高 64 位为低 64 位模式重复");
    assert_eq!(vr0.lower_u64(), 0xA5A5_A5A5_A5A5_A5A5);
    // vr1 步进值只落在低 64 位模式上
    let vr1 = match fixed.get(&vr1_name) {
        Some(Val::Bits(bits)) => *bits,
        other => panic!("vr1 未构造具体值为位向量: {:?}", other),
    };
    assert_eq!(vr1.lower_u64(), 0xA5A5_A5A5_A5A5_A5A4);

    // Exact 超宽：128 位候选值钉 64 位寄存器必须报错
    let overflow = vec![("x5".to_string(), 0x1_0000_0000_0000_0000, PinWidth::Exact)];
    assert!(materialize_pins::<B129>(&overflow, &shared_state, &lets, &reg_bindings).is_err());

    // 未知寄存器报错
    let unknown = vec![("x99".to_string(), 1, PinWidth::Exact)];
    assert!(materialize_pins::<B129>(&unknown, &shared_state, &lets, &reg_bindings).is_err());

    // 64 位后端对 128 位寄存器报错（宽度超后端上限）
    let mut symtab64 = Symtab::new();
    let vr0_text64 = zencode::encode("vr0");
    let vr0_name64 = symtab64.intern(&vr0_text64);
    let mut shared_state64 = SharedState::empty(symtab64);
    shared_state64.registers.insert(vr0_name64, Ty::Bits(128));
    let reg_bindings64 = RegisterBindings::new();
    let pins64 = vec![("vr0".to_string(), 0xA5A5_A5A5_A5A5_A5A5, PinWidth::RepeatToFill)];
    assert!(materialize_pins::<B64>(&pins64, &shared_state64, &Bindings::default(), &reg_bindings64).is_err());
}

/// 批计划：首批恒为自由批；hint 批按候选展开并构造具体值钉值；CLI --prestate
/// 与 hint 钉值冲突硬失败；无匹配 hint 时只有自由批。
#[test]
fn plan_solve_batches_free_first_and_materialized() {
    let mut symtab = Symtab::new();
    let reg_names: Vec<String> = (1..32)
        .map(|r| format!("x{}", r))
        .chain((0..32).map(|r| format!("vr{}", r)))
        .chain((0..32).map(|r| format!("f{}", r)))
        .chain(["vl".to_string(), "vstart".to_string()])
        .collect();
    let texts: Vec<String> = reg_names.iter().map(|reg| zencode::encode(reg)).collect();
    let names: Vec<(Name, &String)> = texts.iter().map(|text| (symtab.intern(text), text)).collect();
    let mut shared_state = SharedState::<B129>::empty(symtab);
    for &(name, _) in &names {
        shared_state.registers.insert(name, Ty::Bits(128));
    }
    let reg_bindings = RegisterBindings::new();
    let lets = Bindings::default();
    let mut target = RV64::<B129>::default();
    target.platform.pma_regions = Some(vec![PmaRegionConfig {
        name: "ram".to_string(),
        base: 0x8000_0000,
        size: PmaSize::Concrete(0x1000_0000),
        attributes: baseline_pma_attributes(),
        atomic: None,
        backing: None,
    }]);

    // 无匹配 hint：只有自由批
    let no_hints: Vec<ValueHintConfig> = Vec::new();
    let batches =
        plan_solve_batches(&target, &no_hints, "zSTORE", None, &shared_state, &reg_bindings, &lets, &HashMap::new())
            .unwrap();
    assert_eq!(batches.len(), 1);
    assert_eq!(batches[0].label, None);

    // base:misaligned 4 候选 + 自由批
    let hints = vec![hint(ValueHintTarget::Base, &[ValuePattern::Misaligned], &[], Some(&["zSTORE"]))];
    let batches =
        plan_solve_batches(&target, &hints, "zSTORE", None, &shared_state, &reg_bindings, &lets, &HashMap::new())
            .unwrap();
    assert_eq!(batches.len(), 5, "自由批 + 4 个错位候选批");
    assert_eq!(batches[0].label, None);
    assert_eq!(batches[1].label.as_deref(), Some("Base/Misaligned:0x80000001"));
    // 钉值构造具体值：x5 = 0x80000001（128 位寄存器宽度下 Exact 值高位为零）
    let x5_index = reg_names.iter().position(|reg| reg == "x5").unwrap();
    let x5_name = names[x5_index].0;
    let _ = &texts;
    match batches[1].prestate.get(&x5_name) {
        Some(Val::Bits(bits)) => assert_eq!(bits.lower_u64(), 0x8000_0001),
        other => panic!("x5 未被钉值: {:?}", other),
    }
    // 批间不共享假设：每批 prestate 独立，自由批不含钉值
    assert!(batches[0].prestate.is_empty());

    // CLI --prestate 冲突硬失败
    let mut cli_prestate = HashMap::new();
    cli_prestate.insert(x5_name, Val::Bits(B129::new(0, 128)));
    assert!(plan_solve_batches(&target, &hints, "zSTORE", None, &shared_state, &reg_bindings, &lets, &cli_prestate)
        .is_err());

    // 作用域外 clause：只有自由批（且不要求锚点）
    let batches =
        plan_solve_batches(&target, &hints, "zVSSEGTYPE", None, &shared_state, &reg_bindings, &lets, &HashMap::new())
            .unwrap();
    assert_eq!(batches.len(), 1);

    // 两条 hint 同候选（同 label）去重
    let duplicated = vec![
        hint(ValueHintTarget::Base, &[ValuePattern::Misaligned], &[], None),
        hint(ValueHintTarget::Base, &[ValuePattern::Misaligned], &[], None),
    ];
    let batches =
        plan_solve_batches(&target, &duplicated, "zSTORE", None, &shared_state, &reg_bindings, &lets, &HashMap::new())
            .unwrap();
    assert_eq!(batches.len(), 5, "重复候选按 label 去重");
}

/// 钉值批与 CLI --prestate 的寄存器冲突必须被检出（歧义配置硬失败）。
#[test]
fn detect_prestate_conflicts_reports_overlap() {
    let mut symtab = Symtab::new();
    let x5_text = zencode::encode("x5");
    let x6_text = zencode::encode("x6");
    let x5_name = symtab.intern(&x5_text);
    symtab.intern(&x6_text);
    let prestate = HashMap::from([(x5_name, Val::Bits(B64::new(1, 64)))]);

    let pins = vec![("x5".to_string(), 0x8000_0001, PinWidth::Exact)];
    let error = detect_prestate_conflicts::<B64>(&pins, &prestate, &symtab).unwrap_err();
    assert!(error.contains("x5"), "{}", error);

    let pins = vec![("x6".to_string(), 0x8000_0001, PinWidth::Exact)];
    assert!(detect_prestate_conflicts::<B64>(&pins, &prestate, &symtab).is_ok());
}
