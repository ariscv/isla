use super::{input_plan::clause_layout, RV64};
use crate::isarch::encoding_slices::{
    build_clause_ctor, expand_slice_assignments, plan_slice_batches, validate_layout_against_ir,
};
use crate::isarch::exec::FixedInstruction;
use isla_lib::bitvector::{b64::B64, BV};
use isla_lib::config::EncodingSliceConfig;
use isla_lib::ir::*;
use isla_lib::register::RegisterBindings;
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use std::collections::{BTreeMap, HashMap};

/// 最小 IR：zinstruction union（zVSSEGTYPE/zVSXSEGTYPE 载荷元组）、
/// zvlewidth/zindexed_mop 枚举、vtype 寄存器、常量版 zencdec_forwards
/// （返回固定编码位，只验证装配管线，真实编码由集成运行覆盖）。
fn mini_shared_state() -> SharedState<'static, B64> {
    let mut symtab = Symtab::new();
    let seg_struct: &'static str = "ztuple_seg5";
    let idx_struct: &'static str = "ztuple_idxseg7";
    let seg_struct_name = symtab.intern(seg_struct);
    let idx_struct_name = symtab.intern(idx_struct);
    let zinstruction = symtab.intern("zinstruction");
    let vsseg = symtab.intern("zVSSEGTYPE");
    let vsxseg = symtab.intern("zVSXSEGTYPE");
    let vlewidth = symtab.intern("zvlewidth");
    let indexed_mop = symtab.intern("zindexed_mop");
    let forwards = symtab.intern("zencdec_forwards");
    let arg = symtab.intern("zarg");
    let vtype = symtab.intern(Box::leak(zencode::encode("vtype").into_boxed_str()));
    let x6 = symtab.intern(Box::leak(zencode::encode("x6").into_boxed_str()));
    // 载荷字段名（位置序 intern，BTreeMap 按 Name 序即位置序）
    let seg_fields: Vec<Name> =
        (0..5).map(|i| symtab.intern(Box::leak(format!("{}_{}", seg_struct, i).into_boxed_str()))).collect();
    let idx_fields: Vec<Name> =
        (0..7).map(|i| symtab.intern(Box::leak(format!("{}_{}", idx_struct, i).into_boxed_str()))).collect();

    let defs: &'static [Def<Name, B64>] = Box::leak(
        vec![
            Def::Enum(
                vlewidth,
                vec![symtab.intern("zVLE8"), symtab.intern("zVLE16"), symtab.intern("zVLE32"), symtab.intern("zVLE64")],
            ),
            Def::Enum(indexed_mop, vec![symtab.intern("zINDEXED_UNORDERED"), symtab.intern("zINDEXED_ORDERED")]),
            Def::Struct(
                seg_struct_name,
                vec![
                    (seg_fields[0], Ty::I64),
                    (seg_fields[1], Ty::Bits(1)),
                    (seg_fields[2], Ty::Bits(5)),
                    (seg_fields[3], Ty::Enum(vlewidth)),
                    (seg_fields[4], Ty::Bits(5)),
                ],
            ),
            Def::Struct(
                idx_struct_name,
                vec![
                    (idx_fields[0], Ty::I64),
                    (idx_fields[1], Ty::Bits(1)),
                    (idx_fields[2], Ty::Bits(5)),
                    (idx_fields[3], Ty::Bits(5)),
                    (idx_fields[4], Ty::Enum(vlewidth)),
                    (idx_fields[5], Ty::Bits(5)),
                    (idx_fields[6], Ty::Enum(indexed_mop)),
                ],
            ),
            Def::Register(vtype, Ty::Bits(64), Vec::new()),
            Def::Register(x6, Ty::Bits(64), Vec::new()),
            Def::Val(forwards, vec![Ty::Unit], Ty::Bits(32)),
            Def::Fn(
                forwards,
                vec![arg],
                vec![
                    Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x4203_6327, 32)), SourceLoc::unknown()),
                    Instr::End,
                ],
            ),
        ]
        .into_boxed_slice(),
    );
    let mut type_info = IRTypeInfo::new(defs);
    // 手工装配 union 载荷（ctors 需引用上面的结构体类型）
    type_info
        .unions
        .insert(zinstruction, vec![(vsseg, Ty::Struct(seg_struct_name)), (vsxseg, Ty::Struct(idx_struct_name))]);
    SharedState::new(
        symtab,
        defs,
        type_info,
        Default::default(),
        Default::default(),
        Default::default(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

fn slice_config(clause: &str) -> EncodingSliceConfig {
    EncodingSliceConfig {
        clause: clause.to_string(),
        enumerate: Vec::new(),
        dimensions: BTreeMap::new(),
        operand_defaults: BTreeMap::new(),
        prestate: BTreeMap::new(),
        case_limit: None,
        timebox_s: None,
    }
}

/// 布局表与 IR 类型核对：字段数/逐位类型不符（IR 漂移）硬失败。
#[test]
fn 布局校验_类型漂移报错() {
    let shared_state = mini_shared_state();
    assert!(validate_layout_against_ir("zVSSEGTYPE", clause_layout("zVSSEGTYPE").unwrap(), &shared_state).is_ok());
    assert!(validate_layout_against_ir("zVSXSEGTYPE", clause_layout("zVSXSEGTYPE").unwrap(), &shared_state).is_ok());
    // 交叉布局（段 clause 用索引布局）字段数不符
    assert!(validate_layout_against_ir("zVSSEGTYPE", clause_layout("zVSXSEGTYPE").unwrap(), &shared_state).is_err());
    // 未知 clause 无布局
    assert!(clause_layout("zAMOTYPE").is_none());
}

/// 维度展开：全枚举 nf×eew = 7×4；显式钉值域生效；非法候选与配置笔误
/// 硬失败；标签按字段名排序。
#[test]
fn 维度展开_全枚举与显式钉值() {
    let shared_state = mini_shared_state();
    let layout = clause_layout("zVSSEGTYPE").unwrap();
    let mut slice = slice_config("VSSEGTYPE");
    slice.enumerate = vec!["nf".to_string(), "eew".to_string()];
    let assignments = expand_slice_assignments(layout, &slice, &shared_state).unwrap();
    assert_eq!(assignments.len(), 28, "nf(2..=8) × eew(4)");
    let target =
        assignments.iter().find(|a| a.label == "eew=32,nf=3,rs1=6,vm=1,vs3=8").expect("必须含 vsseg3e32 对应组合");
    assert_eq!(target.values.get("nf"), Some(&3));
    assert_eq!(target.values.get("eew"), Some(&32));

    // 显式钉值缩小域：nf∈{2,3}、eew∈{32}
    slice.enumerate.clear();
    slice.dimensions = BTreeMap::from([("nf".to_string(), vec![2, 3]), ("eew".to_string(), vec![32])]);
    let assignments = expand_slice_assignments(layout, &slice, &shared_state).unwrap();
    assert_eq!(assignments.len(), 2);
    assert!(assignments.iter().all(|a| a.values.get("eew") == Some(&32)));

    // 非法候选：eew=24 / rs1=40
    slice.dimensions = BTreeMap::from([("nf".to_string(), vec![2]), ("eew".to_string(), vec![24])]);
    assert!(expand_slice_assignments(layout, &slice, &shared_state).is_err());
    slice.dimensions =
        BTreeMap::from([("rs1".to_string(), vec![40]), ("nf".to_string(), vec![2]), ("eew".to_string(), vec![8])]);
    assert!(expand_slice_assignments(layout, &slice, &shared_state).is_err());
    // 操作数字段无全枚举域
    slice.dimensions = BTreeMap::new();
    slice.enumerate = vec!["rs1".to_string()];
    assert!(expand_slice_assignments(layout, &slice, &shared_state).is_err());
    // 未定值字段（eew 无内置默认）
    slice.enumerate.clear();
    assert!(expand_slice_assignments(layout, &slice, &shared_state).is_err());
    // 配置笔误：不在布局中的字段名
    slice.dimensions =
        BTreeMap::from([("nf".to_string(), vec![2]), ("eew".to_string(), vec![8]), ("mop".to_string(), vec![0])]);
    assert!(expand_slice_assignments(layout, &slice, &shared_state).is_err());
}

/// Ctor 构造：逐位置类型正确（I64/bv1/bv5/枚举成员序）。
#[test]
fn ctor构造_位置与类型() {
    let shared_state = mini_shared_state();
    let layout = clause_layout("zVSXSEGTYPE").unwrap();
    let values = BTreeMap::from([("nf", 3), ("vm", 0), ("rs1", 6), ("vs2", 7), ("eew", 32), ("vs3", 8), ("mop", 1)]);
    let ctor = build_clause_ctor::<B64>("zVSXSEGTYPE", layout, &values, &shared_state).unwrap();
    let Val::Ctor(ctor_name, payload) = ctor else { panic!("应构造 Ctor") };
    assert_eq!(ctor_name, shared_state.symtab.lookup("zVSXSEGTYPE"));
    let Val::Struct(fields) = *payload else { panic!("载荷应为结构体") };
    let struct_name = shared_state.symtab.lookup("ztuple_idxseg7");
    let ordered: Vec<&Val<B64>> = shared_state
        .type_info
        .structs
        .get(&struct_name)
        .unwrap()
        .keys()
        .map(|field_name| fields.get(field_name).unwrap())
        .collect();
    assert_eq!(ordered[0], &Val::I64(3));
    assert_eq!(ordered[1], &Val::Bits(B64::new(0, 1)));
    assert_eq!(ordered[2], &Val::Bits(B64::new(6, 5)));
    assert_eq!(ordered[3], &Val::Bits(B64::new(7, 5)));
    match ordered[4] {
        Val::Enum(member) => {
            assert_eq!(member.member, 2, "eew=32 → zvlewidth 成员序 2");
            assert_eq!(member.enum_id.to_name(), shared_state.symtab.lookup("zvlewidth"));
        }
        other => panic!("eew 应为枚举成员: {:?}", other),
    }
    assert_eq!(ordered[5], &Val::Bits(B64::new(8, 5)));
    match ordered[6] {
        Val::Enum(member) => assert_eq!(member.member, 1, "mop=1 → zINDEXED_ORDERED"),
        other => panic!("mop 应为枚举成员: {:?}", other),
    }
}

/// 分片批计划：自由批 + 每片一批；编码经 zencdec_forwards（常量桩）产出；
/// --instruction-bits 冲突与 prestate 重复钉值硬失败；无声明 clause 返回
/// None；无内置维度表的 clause 声明分片硬失败。
#[test]
fn 分片批计划_装配与冲突() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let shared_state = mini_shared_state();
    // 寄存器绑定表按真实初始化形态预置（decode_register_bindings 只对已存在
    // 的寄存器 assign，与 setup_pre_state 同一约定）
    let mut regs = RegisterBindings::new();
    let ty = Ty::<Name>::Bits(64);
    regs.insert(shared_state.symtab.get(&zencode::encode("vtype")).unwrap(), false, UVal::Uninit(&ty));
    regs.insert(shared_state.symtab.get(&zencode::encode("x6")).unwrap(), false, UVal::Uninit(&ty));
    let lets = Bindings::default();
    // 无声明 clause
    assert!(plan_slice_batches(
        &RV64::<B64>::default(),
        &[],
        "zVSSEGTYPE",
        &shared_state,
        &regs,
        &lets,
        &HashMap::new(),
        None
    )
    .unwrap()
    .is_none());

    let mut slice = slice_config("VSSEGTYPE");
    slice.enumerate = vec!["nf".to_string()];
    slice.dimensions = BTreeMap::from([("eew".to_string(), vec![32])]);
    slice.prestate = BTreeMap::from([("vtype".to_string(), "0x0000000000000010".to_string())]);
    slice.case_limit = Some(2);
    slice.timebox_s = Some(30);
    let x6_name = shared_state.symtab.get(&zencode::encode("x6")).unwrap();
    let vtype_name = shared_state.symtab.get(&zencode::encode("vtype")).unwrap();
    let cli_prestate = HashMap::from([(x6_name, Val::Bits(B64::new(0x8000_0000, 64)))]);
    let batches = plan_slice_batches(
        &RV64::<B64>::default(),
        &[slice.clone()],
        "zVSSEGTYPE",
        &shared_state,
        &regs,
        &lets,
        &cli_prestate,
        None,
    )
    .unwrap()
    .expect("应有分片批");
    assert_eq!(batches.len(), 8, "自由批 + nf(2..=8)×eew(32) 共 7 片");
    assert_eq!(batches[0].label, None);
    assert!(batches[0].instruction.is_none());
    assert_eq!(batches[0].prestate, cli_prestate);
    let third = &batches[2];
    assert_eq!(third.label.as_deref(), Some("enc-slice:eew=32,nf=3,rs1=6,vm=1,vs3=8"));
    assert_eq!(third.instruction, Some(FixedInstruction { bits: 0x4203_6327, width: 32 }));
    assert_eq!(third.case_limit, Some(2));
    assert_eq!(third.timeout, Some(30));
    assert_eq!(
        third.prestate,
        HashMap::from([(x6_name, Val::Bits(B64::new(0x8000_0000, 64))), (vtype_name, Val::Bits(B64::new(0x10, 64))),])
    );

    // CLI --instruction-bits 与分片声明冲突
    assert!(plan_slice_batches(
        &RV64::<B64>::default(),
        &[slice.clone()],
        "zVSSEGTYPE",
        &shared_state,
        &regs,
        &lets,
        &HashMap::new(),
        Some(FixedInstruction { bits: 0x4203_6327, width: 32 })
    )
    .is_err());

    // CLI --prestate 与分片 prestate 同寄存器重复
    let mut conflicting = slice.clone();
    conflicting.prestate.insert("x6".to_string(), "0x0000000080010000".to_string());
    assert!(plan_slice_batches(
        &RV64::<B64>::default(),
        &[conflicting],
        "zVSSEGTYPE",
        &shared_state,
        &regs,
        &lets,
        &cli_prestate,
        None
    )
    .is_err());

    // 无内置维度表的 clause 声明分片 → 硬失败
    let unknown = EncodingSliceConfig { clause: "AMOTYPE".to_string(), ..slice.clone() };
    assert!(plan_slice_batches(
        &RV64::<B64>::default(),
        &[unknown],
        "zAMOTYPE",
        &shared_state,
        &regs,
        &lets,
        &HashMap::new(),
        None
    )
    .is_err());

    // 两条同 clause 声明产生相同维度组合（如仅 prestate 不同）时，标签
    // 追加 # 序号消歧，JSON 的 encoding-slice 字段保持可区分
    let mut second = slice_config("VSSEGTYPE");
    second.enumerate = vec!["nf".to_string()];
    second.dimensions = BTreeMap::from([("eew".to_string(), vec![32])]);
    second.prestate = BTreeMap::from([("vtype".to_string(), "0x0000000000000011".to_string())]);
    let batches = plan_slice_batches(
        &RV64::<B64>::default(),
        &[slice, second],
        "zVSSEGTYPE",
        &shared_state,
        &regs,
        &lets,
        &HashMap::new(),
        None,
    )
    .unwrap()
    .expect("应有分片批");
    assert_eq!(batches.len(), 15, "自由批 + 7 片 × 2 条声明");
    let labels: Vec<&str> = batches.iter().filter_map(|batch| batch.label.as_deref()).collect();
    let unique: std::collections::HashSet<&str> = labels.iter().copied().collect();
    assert_eq!(labels.len(), unique.len(), "标签必须唯一");
    assert!(labels.contains(&"enc-slice:eew=32,nf=3,rs1=6,vm=1,vs3=8#2"), "重复组合追加 # 序号");
}
