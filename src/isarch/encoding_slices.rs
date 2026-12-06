//! 按目标提供的布局展开编码分片，并通过 Sail 编码函数构造每批的固定指令。

use isla_lib::bitvector::BV;
use isla_lib::config::EncodingSliceConfig;
use isla_lib::ir::*;
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{EnumId, EnumMember};
use isla_lib::zencode;
use std::collections::{BTreeMap, HashMap};

use super::clause::normalize_clause_name;
use super::exec::{concrete_function_result, decode_register_bindings, FixedInstruction};
use super::target::{InstructionCodec, Target};
use super::value_hints::SolveBatch;

/// 载荷字段的 IR 类型。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodingFieldKind {
    I64,
    Bits(u32),
    Enum(&'static str),
}

/// 目标按载荷字段顺序声明布局、可枚举值域及默认值。
#[derive(Clone, Copy, Debug)]
pub struct EncodingField {
    pub name: &'static str,
    pub kind: EncodingFieldKind,
    /// 枚举字段按此表把配置值映射到成员序号。缺省时直接使用成员序号。
    /// 其余字段只在提供本表时支持全枚举。
    pub values: Option<&'static [u64]>,
    pub default: Option<u64>,
}

/// 目标指定指令宽度、联合类型的 IR 符号及字段布局。
#[derive(Clone, Copy)]
pub struct EncodingLayout {
    pub instruction_union: &'static str,
    pub width: u32,
    pub fields: &'static [EncodingField],
}

/// 在目标的指令联合类型中定位 clause 的载荷类型。
fn clause_payload_ty<'a, B: BV>(
    clause: &str,
    layout: EncodingLayout,
    shared_state: &'a SharedState<B>,
) -> Result<&'a Ty<Name>, String> {
    let normalized = normalize_clause_name(clause);
    let ctor_name = shared_state
        .symtab
        .get(&normalized)
        .ok_or_else(|| format!("编码分片：clause {} 不在当前 IR symtab", zencode::decode(&normalized)))?;
    let instruction_union = shared_state
        .symtab
        .get(layout.instruction_union)
        .ok_or_else(|| format!("编码分片：IR 缺少指令联合类型 {}", layout.instruction_union))?;
    let members = shared_state.type_info.unions.get(&instruction_union).expect("指令联合类型必须存在于 IR 类型表");
    members.iter().find(|(name, _)| *name == ctor_name).map(|(_, ty)| ty).ok_or_else(|| {
        format!("编码分片：{} 不在 {} 联合类型载荷中", zencode::decode(&normalized), layout.instruction_union)
    })
}

/// 逐位置核对目标布局与 IR 载荷类型。
pub fn validate_layout_against_ir<B: BV>(
    clause: &str,
    layout: EncodingLayout,
    shared_state: &SharedState<B>,
) -> Result<(), String> {
    let payload_ty = clause_payload_ty(clause, layout, shared_state)?;
    let Ty::Struct(struct_name) = payload_ty else {
        return Err(format!("编码分片：{} 载荷不是结构体元组（{:?}）", clause, payload_ty));
    };
    let fields = shared_state
        .type_info
        .structs
        .get(struct_name)
        .unwrap_or_else(|| panic!("防御性编程：载荷结构体 {:?} 不在 type_info.structs", struct_name));
    if fields.len() != layout.fields.len() {
        return Err(format!(
            "编码分片：{} 载荷字段数 {} 与维度表 {} 不符（IR 漂移，需修订维度表）",
            clause,
            fields.len(),
            layout.fields.len()
        ));
    }
    for (position, (expected, (_, actual))) in layout.fields.iter().zip(fields.iter()).enumerate() {
        let matches = match expected.kind {
            EncodingFieldKind::I64 => matches!(actual, Ty::I64),
            EncodingFieldKind::Bits(width) => matches!(actual, Ty::Bits(actual) if *actual == width),
            EncodingFieldKind::Enum(name) => {
                matches!(actual, Ty::Enum(actual) if Some(*actual) == shared_state.symtab.get(name))
            }
        };
        if !matches {
            return Err(format!(
                "编码分片：{} 载荷第 {} 位应为 {:?}，IR 实际 {:?}（IR 漂移，需修订维度表）",
                clause, position, expected.kind, actual
            ));
        }
    }
    Ok(())
}

fn enum_member_count<B: BV>(name: &str, shared_state: &SharedState<B>) -> Result<usize, String> {
    let id = shared_state.symtab.get(name).ok_or_else(|| format!("编码分片：IR 缺少 {} 枚举", name))?;
    Ok(shared_state.type_info.enums.get(&id).expect("布局中的枚举必须存在于 IR 类型表").len())
}

fn enum_member_index<B: BV>(
    field: &EncodingField,
    enum_name: &str,
    value: u64,
    shared_state: &SharedState<B>,
) -> Result<usize, String> {
    let member = match field.values {
        Some(values) => values.iter().position(|&candidate| candidate == value),
        None => usize::try_from(value).ok(),
    };
    let count = enum_member_count(enum_name, shared_state)?;
    member
        .filter(|&index| index < count)
        .ok_or_else(|| format!("编码分片字段 {} 候选 {:#x} 不在 {} 枚举域", field.name, value, enum_name))
}

fn validate_field_values<B: BV>(
    field: &EncodingField,
    values: &[u64],
    shared_state: &SharedState<B>,
) -> Result<(), String> {
    for &value in values {
        match field.kind {
            EncodingFieldKind::Bits(width) if width < 64 && value >> width != 0 => {
                return Err(format!("编码分片字段 {} 候选 {:#x} 超 {} 位域", field.name, value, width));
            }
            EncodingFieldKind::Enum(name) => {
                enum_member_index(field, name, value, shared_state)?;
            }
            _ => (),
        }
    }
    Ok(())
}

/// 一个分片：各字段的钉值（维度字段 + 操作数默认），label 按字段名排序拼接。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceAssignment {
    pub label: String,
    pub values: BTreeMap<&'static str, u64>,
}

/// 维度展开：声明为维度（enumerate/dimensions）的字段做笛卡尔积，其余字段
/// 取 operand_defaults 或内置默认。任何字段无值即配置错误（不编造）。
pub fn expand_slice_assignments<B: BV>(
    layout: EncodingLayout,
    slice: &EncodingSliceConfig,
    shared_state: &SharedState<B>,
) -> Result<Vec<SliceAssignment>, String> {
    // 非维度字段先定值；维度字段收集候选
    let mut fixed: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut dimensions: Vec<(&EncodingField, Vec<u64>)> = Vec::new();
    for layout_field in layout.fields {
        if let Some(values) = slice.dimensions.get(layout_field.name) {
            validate_field_values(layout_field, values, shared_state)?;
            dimensions.push((layout_field, values.clone()));
        } else if slice.enumerate.iter().any(|name| name == layout_field.name) {
            let values = match (layout_field.values, layout_field.kind) {
                (Some(values), _) => values.to_vec(),
                (None, EncodingFieldKind::Enum(name)) => (0..enum_member_count(name, shared_state)? as u64).collect(),
                (None, _) => {
                    return Err(format!("编码分片字段 {} 无全枚举域，请用 dimensions 显式列举", layout_field.name))
                }
            };
            dimensions.push((layout_field, values));
        } else if let Some(value) = slice.operand_defaults.get(layout_field.name).copied().or(layout_field.default) {
            validate_field_values(layout_field, &[value], shared_state)?;
            fixed.insert(layout_field.name, value);
        } else {
            return Err(format!("编码分片字段 {} 未定值：声明为维度或写入 operand_defaults", layout_field.name));
        }
    }
    // 声明了维度/操作数默认但不在布局中的字段名是配置笔误，硬失败
    for name in slice.dimensions.keys().chain(slice.enumerate.iter()).chain(slice.operand_defaults.keys()) {
        if !layout.fields.iter().any(|layout_field| layout_field.name == name.as_str()) {
            return Err(format!("编码分片字段 {} 不在 clause {} 的维度表中", name, slice.clause));
        }
    }

    // 笛卡尔积（BTreeMap 迭代按字段名排序，标签确定性与 worker 调度无关）
    let mut assignments = vec![fixed.clone()];
    for (layout_field, values) in &dimensions {
        let mut next = Vec::with_capacity(assignments.len() * values.len());
        for assignment in &assignments {
            for value in values {
                let mut extended = assignment.clone();
                extended.insert(layout_field.name, *value);
                next.push(extended);
            }
        }
        assignments = next;
    }
    Ok(assignments
        .into_iter()
        .map(|values| SliceAssignment { label: format_assignment_label(&values), values })
        .collect())
}

fn format_assignment_label(values: &BTreeMap<&'static str, u64>) -> String {
    values.iter().map(|(name, value)| format!("{}={}", name, value)).collect::<Vec<_>>().join(",")
}

/// 按布局逐位置填入具体值，构造 clause 的载荷结构体。
pub fn build_clause_ctor<B: BV>(
    clause: &str,
    layout: EncodingLayout,
    assignment: &BTreeMap<&'static str, u64>,
    shared_state: &SharedState<B>,
) -> Result<Val<B>, String> {
    let payload_ty = clause_payload_ty(clause, layout, shared_state)?;
    let Ty::Struct(struct_name) = payload_ty else {
        return Err(format!("编码分片：{} 载荷不是结构体元组", clause));
    };
    let fields = shared_state
        .type_info
        .structs
        .get(struct_name)
        .unwrap_or_else(|| panic!("防御性编程：载荷结构体 {:?} 不在 type_info.structs", struct_name));

    let mut values: ahash::HashMap<Name, Val<B>> =
        ahash::HashMap::with_capacity_and_hasher(fields.len(), ahash::RandomState::new());
    for (position, (field_name, _)) in fields.iter().enumerate() {
        let layout_field = layout.fields.get(position).expect("防御性编程：布局校验已保证字段数一致");
        let value = assignment
            .get(layout_field.name)
            .copied()
            .ok_or_else(|| format!("编码分片字段 {} 未定值（构造 Ctor 前必须全量定值）", layout_field.name))?;
        let val = match layout_field.kind {
            EncodingFieldKind::I64 => Val::I64(value as i64),
            EncodingFieldKind::Bits(width) => Val::Bits(B::new(value, width)),
            EncodingFieldKind::Enum(name) => Val::Enum(EnumMember {
                enum_id: EnumId::from_name(shared_state.symtab.get(name).expect("布局校验已核对枚举名")),
                member: enum_member_index(layout_field, name, value, shared_state)?,
            }),
        };
        values.insert(*field_name, val);
    }
    Ok(Val::Ctor(
        shared_state.symtab.get(&normalize_clause_name(clause)).expect("防御性编程：clause_payload_ty 已核对 ctor 名"),
        Box::new(Val::Struct(values)),
    ))
}

/// 分片 → 指令编码：构造 Ctor 后调用目标提供的编码函数（concrete_function_result
/// 独立 solver 执行，环境用初始具体表 + 分片钉值——与 decode_fixed_instruction
/// 同一约束：不得携带主 solver 符号）求编码位。调用侧随后仍走
/// decode_fixed_instruction 的译码回环校验（编码合法性与 clause 归属双确认）。
fn slice_instruction_bits<B: BV + Send + Sync>(
    clause: &str,
    layout: EncodingLayout,
    codec: &InstructionCodec,
    assignment: &BTreeMap<&'static str, u64>,
    prestate: &HashMap<Name, Val<B>>,
    shared_state: &SharedState<B>,
    regs: &RegisterBindings<B>,
    lets: &Bindings<B>,
) -> Result<FixedInstruction, String> {
    let ctor = build_clause_ctor(clause, layout, assignment, shared_state)?;
    let decode_regs = decode_register_bindings(regs, prestate, shared_state, &[]);
    let encoded = concrete_function_result(codec.encoder, ctor, shared_state, &decode_regs, lets)?;
    let Val::Bits(bits) = encoded else {
        return Err(format!("编码分片 {} 重新编码未得到位向量", format_assignment_label(assignment)));
    };
    let width = u32::try_from(bits.len()).expect("编码宽度超过 u32");
    if width != codec.width {
        return Err(format!(
            "编码分片 {} 产出 {} 位编码，布局要求 {} 位",
            format_assignment_label(assignment),
            width,
            codec.width
        ));
    }
    Ok(FixedInstruction { bits: bits.lower_u64(), width })
}

/// 计算一个 clause 的编码分片批序列：None = 该 clause 无分片声明（走既有
/// value_hints/自由批计划）。Some 时批序列 = [自由对照批] + 每片一批：
/// instruction 钉死该片编码、prestate 为 CLI 固定初态 + 分片寄存器钉值的
/// 并集（同寄存器重复钉值是歧义配置，硬失败）。
pub fn plan_slice_batches<'ir, B: BV + Send + Sync>(
    target: &dyn Target<B>,
    slices: &[EncodingSliceConfig],
    clause: &str,
    shared_state: &SharedState<'ir, B>,
    regs: &RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
    cli_prestate: &HashMap<Name, Val<B>>,
    cli_instruction: Option<FixedInstruction>,
) -> Result<Option<Vec<SolveBatch<B>>>, String> {
    let matching: Vec<&EncodingSliceConfig> =
        slices.iter().filter(|slice| normalize_clause_name(&slice.clause) == clause).collect();
    if matching.is_empty() {
        return Ok(None);
    }
    if cli_instruction.is_some() {
        return Err("--instruction-bits 与 [[encoding_slices]] 不能同时使用（编码来源歧义）".to_string());
    }

    let layout = target
        .encoding_slice_layout(clause)
        .ok_or_else(|| format!("编码分片：{} 的 clause {} 无内置维度表", target.arch_pretty_name(), clause))?;
    validate_layout_against_ir(clause, layout, shared_state)?;
    let codec = target
        .instruction_codecs()
        .iter()
        .find(|codec| codec.width == layout.width)
        .expect("目标的分片布局必须具有对应宽度的编码与译码入口");

    let mut batches = vec![SolveBatch {
        label: None,
        prestate: cli_prestate.clone(),
        instruction: None,
        case_limit: None,
        timeout: None,
    }];
    // 同一 clause 的不同声明可以产生相同维度组合，用序号保证批标签唯一。
    let mut seen_labels: HashMap<String, u32> = HashMap::new();
    for slice in matching {
        // 分片寄存器钉值按 --prestate 语法解析并严格校验
        let prestate_args: Vec<String> =
            slice.prestate.iter().map(|(register, value)| format!("{} = {}", register, value)).collect();
        let slice_prestate = super::exec::parse_fixed_prestate(target, &prestate_args, shared_state, regs, lets)
            .map_err(|error| format!("编码分片 {} 的 prestate 钉值无效: {}", slice.clause, error))?;
        for (name, _) in &slice_prestate {
            if cli_prestate.contains_key(name) {
                return Err(format!(
                    "编码分片 {} 的 prestate 钉值 {} 与 --prestate 重复（同一寄存器两个来源）",
                    slice.clause,
                    zencode::decode(shared_state.symtab.to_str(*name))
                ));
            }
        }

        for assignment in expand_slice_assignments(layout, slice, shared_state)? {
            let mut prestate = cli_prestate.clone();
            prestate.extend(slice_prestate.clone());
            let instruction =
                slice_instruction_bits(clause, layout, codec, &assignment.values, &prestate, shared_state, regs, lets)?;
            target
                .validate_slice_encoding(instruction)
                .map_err(|error| format!("编码分片 {} {}", assignment.label, error))?;
            let occurrence = seen_labels.entry(assignment.label.clone()).or_insert(0);
            *occurrence += 1;
            let label = if *occurrence == 1 {
                assignment.label.clone()
            } else {
                format!("{}#{}", assignment.label, occurrence)
            };
            batches.push(SolveBatch {
                label: Some(format!("enc-slice:{}", label)),
                prestate,
                instruction: Some(instruction),
                case_limit: slice.case_limit,
                timeout: slice.timebox_s,
            });
        }
    }
    Ok(Some(batches))
}
