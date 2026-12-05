//! 展开值域提示候选，并通过固定前态通道为每个候选安排求解批。

use isla_lib::bitvector::BV;
use isla_lib::config::{MemoryRegionConfig, ValueHintConfig, ValuePattern};
use isla_lib::ir::*;
use isla_lib::register::RegisterBindings;
use isla_lib::zencode;
use std::collections::HashMap;

use super::clause::normalize_clause_name;
use super::target::Target;

/// 候选值的宽度语义：`Exact` 不允许超出寄存器宽度（显式数值，超宽即配置
/// 错误）；`RepeatToFill` 按低 64 位模式重复填充寄存器宽度（nonzero_pattern
/// 一类模式值，64 位寄存器取原样、128 位寄存器取双份重复）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PinWidth {
    Exact,
    RepeatToFill,
}

/// 一个候选值批：目标维度的全部寄存器 + 候选值。批内寄存器取值可各不相同
/// （data 维度按寄存器序号 XOR 步进，保持源寄存器间可区分——错源类 bug 如
/// #6486 的签名依赖可区分源）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinSet {
    pub label: String,
    pub pins: Vec<(String, u128, PinWidth)>,
}

/// 目标提供的寄存器集合与钉值方式。
pub enum ValueHintRegisters {
    Uniform(Vec<String>),
    Distinct(Vec<String>),
    Context { explicit: &'static str, bounds: &'static [(&'static str, &'static [u64])] },
}

/// 候选值展开的具体区域边界，按起点升序。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionAnchors {
    pub regions: Vec<(u64, u64)>,
}

/// 目标区域优先，其次取通用内存配置中的非判死区域。
pub fn region_anchors(
    mut regions: Vec<(u64, u64)>,
    memory_regions: Option<&[MemoryRegionConfig]>,
) -> Result<RegionAnchors, String> {
    if regions.is_empty() {
        if let Some(memory) = memory_regions {
            for region in memory {
                if region.region_type != isla_lib::config::MemoryRegionType::Excluded {
                    regions.push((region.base, region.base + region.size));
                }
            }
        }
    }
    if regions.is_empty() {
        return Err("值域 hint 需要目标平台或 [[memory_regions]] 提供具体区域锚点".to_string());
    }
    regions.sort();
    Ok(RegionAnchors { regions })
}

/// 根据区域边界或固定模式展开候选数值。
pub(super) fn expand_pattern(pattern: ValuePattern, anchors: &RegionAnchors) -> Result<Vec<(u128, PinWidth)>, String> {
    match pattern {
        ValuePattern::PmaBoundaryPm1 => {
            let mut candidates = Vec::new();
            for &(base, top) in &anchors.regions {
                // base=0 时 base-1 回绕、top=u64::MAX 时 top+1 溢出，均跳过
                let mut around = Vec::new();
                if base > 0 {
                    around.push(base - 1);
                }
                around.push(base + 1);
                around.push(top - 1);
                if top < u64::MAX {
                    around.push(top + 1);
                }
                for value in around {
                    if !candidates.contains(&value) {
                        candidates.push(value);
                    }
                }
            }
            Ok(candidates.into_iter().map(|value| (u128::from(value), PinWidth::Exact)).collect())
        }
        ValuePattern::Misaligned => {
            // 锚定最低区域基址，奇偏移对 2/4/8/16B 访问宽度全部错位；
            // 有效地址 = 钉值基址 + 符号立即数，Z3 默认给 imm 取 0/小值，
            // 奇基址在多数模型取值下保持错位（E 线钉值机制的批化）。
            let base = anchors.regions[0].0;
            let candidates = [1_u64, 3, 7, 15].map(|offset| (u128::from(base + offset), PinWidth::Exact));
            Ok(candidates.to_vec())
        }
        ValuePattern::LowHole => {
            // 低位洞：最低区域基址之下的低位地址（配置地图外）。
            let lowest = anchors.regions[0].0;
            let candidates = [0x0_u64, 0x1, 0xf, 0xfff].into_iter().filter(|&v| v < lowest).collect::<Vec<_>>();
            if candidates.is_empty() {
                return Err("low_hole 无可用候选：区域地图已覆盖全部低位地址".to_string());
            }
            Ok(candidates.into_iter().map(|value| (u128::from(value), PinWidth::Exact)).collect())
        }
        ValuePattern::Aligned => {
            let base = anchors.regions[0].0;
            let candidates = [base, base + 8, base + 16, base + 0x1000];
            Ok(candidates.into_iter().map(|value| (u128::from(value), PinWidth::Exact)).collect())
        }
        ValuePattern::NonzeroPattern => {
            // 0xA5 步进 / 0x00FF 掩码 / 全 1 极值三选；RepeatToFill 按宽度重复。
            let candidates = [0xA5A5_A5A5_A5A5_A5A5_u64, 0x00FF_00FF_00FF_00FF, 0xFFFF_FFFF_FFFF_FFFF];
            Ok(candidates.into_iter().map(|value| (u128::from(value), PinWidth::RepeatToFill)).collect())
        }
        ValuePattern::VectorBounds => unreachable!("上下文边界由目标按寄存器提供"),
    }
}

/// 单条 hint 在指定 clause 上的作用域匹配（clauses 缺省全局）。
pub fn hint_matches_clause(hint: &ValueHintConfig, clause: &str) -> bool {
    match &hint.clauses {
        None => true,
        Some(names) => names.iter().any(|name| normalize_clause_name(name) == clause),
    }
}

/// 按目标声明的寄存器集合展开单条提示。
pub fn hint_pin_sets<B: BV>(
    target: &dyn Target<B>,
    hint: &ValueHintConfig,
    clause: &str,
    anchors: &RegionAnchors,
) -> Result<Vec<PinSet>, String> {
    if !hint_matches_clause(hint, clause) {
        return Ok(Vec::new());
    }
    let dimension = target
        .value_hint_registers(hint.target)
        .ok_or_else(|| format!("{} 不支持值域 hint 维度 {:?}", target.arch_pretty_name(), hint.target))?;
    let mut sets = Vec::new();
    for &pattern in &hint.patterns {
        match (&dimension, pattern) {
            (ValueHintRegisters::Context { bounds, .. }, ValuePattern::VectorBounds) => {
                for &(register, values) in *bounds {
                    for &value in values {
                        sets.push(PinSet {
                            label: format!("vector_ctx/vector_bounds:{}={:#x}", register, value),
                            pins: vec![(register.to_string(), u128::from(value), PinWidth::Exact)],
                        });
                    }
                }
            }
            (ValueHintRegisters::Context { .. }, _) => {
                return Err(format!("vector_ctx 维度不支持模式 {:?}（只支持 vector_bounds）", pattern));
            }
            (_, ValuePattern::VectorBounds) => {
                return Err("vector_bounds 模式只支持 vector_ctx 维度".to_string());
            }
            (ValueHintRegisters::Uniform(regs), _) => {
                for (value, width) in expand_pattern(pattern, anchors)? {
                    let pins = regs.iter().map(|reg| (reg.clone(), value, width)).collect();
                    sets.push(PinSet { label: format!("{:?}/{:?}:{:#x}", hint.target, pattern, value), pins });
                }
            }
            (ValueHintRegisters::Distinct(regs), _) => {
                for (value, width) in expand_pattern(pattern, anchors)? {
                    let pins = regs
                        .iter()
                        .enumerate()
                        .map(|(index, reg)| (reg.clone(), value ^ index as u128, width))
                        .collect();
                    sets.push(PinSet { label: format!("data/{:?}:{:#x}", pattern, value), pins });
                }
            }
        }
    }

    for &value in &hint.values {
        let pins = match &dimension {
            ValueHintRegisters::Context { explicit, .. } => {
                vec![(explicit.to_string(), u128::from(value), PinWidth::Exact)]
            }
            ValueHintRegisters::Uniform(regs) | ValueHintRegisters::Distinct(regs) => {
                regs.iter().map(|reg| (reg.clone(), u128::from(value), PinWidth::Exact)).collect()
            }
        };
        sets.push(PinSet { label: format!("{:?}/explicit:{:#x}", hint.target, value), pins });
    }

    Ok(sets)
}

/// 候选批与既有固定初态（CLI --prestate）的寄存器冲突检测：同一寄存器既被
/// CLI 钉值又被 hint 钉值是歧义配置，硬失败。
pub fn detect_prestate_conflicts<B: BV>(
    pins: &[(String, u128, PinWidth)],
    prestate: &HashMap<Name, Val<B>>,
    symtab: &Symtab,
) -> Result<(), String> {
    for (reg_name, _, _) in pins {
        if let Some(reg_id) = symtab.get(&zencode::encode(reg_name)) {
            if prestate.contains_key(&reg_id) {
                return Err(format!("值域 hint 与 --prestate 重复钉值寄存器 {}", reg_name));
            }
        }
    }
    Ok(())
}

/// 求解批：自由批（label 为 None，prestate 即 CLI 固定初态）或值域 hint 批
/// （label 携带维度/模式/候选值，prestate 为 CLI 固定初态 + 候选钉值的并集）。
/// 批间不共享假设——每批独立重置 checkpoint 后求解（机制 (b) 的批化形态）。
///
/// P2 编码维度预分片扩展：`instruction` 钉死本批的指令编码（None = 自由
/// 求解指令），`case_limit`/`timeout` 为分片批的预算覆写（None 沿用全局）。
pub struct SolveBatch<B: BV> {
    pub label: Option<String>,
    pub prestate: HashMap<Name, Val<B>>,
    pub instruction: Option<super::exec::FixedInstruction>,
    pub case_limit: Option<u32>,
    pub timeout: Option<u64>,
}

/// 计算一个 clause 的求解批序列：首批恒为自由批（保留无提示档做对照，
/// signposting 不压缩纯符号路径），其后为作用域内全部 hint 候选批（按
/// 维度和标签去重）。
pub fn plan_solve_batches<'ir, B: BV>(
    target: &dyn Target<B>,
    value_hints: &[ValueHintConfig],
    clause: &str,
    memory_regions: Option<&[MemoryRegionConfig]>,
    shared_state: &SharedState<'ir, B>,
    regs: &RegisterBindings<'ir, B>,
    lets: &Bindings<'ir, B>,
    cli_prestate: &HashMap<Name, Val<B>>,
) -> Result<Vec<SolveBatch<B>>, String> {
    let mut batches = vec![SolveBatch {
        label: None,
        prestate: cli_prestate.clone(),
        instruction: None,
        case_limit: None,
        timeout: None,
    }];

    let matching: Vec<&ValueHintConfig> = value_hints.iter().filter(|hint| hint_matches_clause(hint, clause)).collect();
    if matching.is_empty() {
        return Ok(batches);
    }

    let anchors = region_anchors(target.value_hint_regions(), memory_regions)?;

    let mut seen_hints = std::collections::HashSet::new();
    for hint in matching {
        for pin_set in hint_pin_sets(target, hint, clause, &anchors)? {
            if !seen_hints.insert((hint.target, pin_set.label.clone())) {
                continue;
            }
            detect_prestate_conflicts(&pin_set.pins, cli_prestate, &shared_state.symtab)?;
            let mut prestate = cli_prestate.clone();
            prestate.extend(materialize_pins(&pin_set.pins, shared_state, lets, regs)?);
            batches.push(SolveBatch {
                label: Some(pin_set.label),
                prestate,
                instruction: None,
                case_limit: None,
                timeout: None,
            });
        }
    }
    Ok(batches)
}

/// 为候选批构造 fixed_prestate 通道的固定值表：按寄存器 IR 类型构造具体
/// Val::Bits 并复用 validate_fixed_prestate_value 做严格类型校验。
pub fn materialize_pins<B: BV>(
    pins: &[(String, u128, PinWidth)],
    shared_state: &SharedState<B>,
    lets: &Bindings<B>,
    regs: &RegisterBindings<B>,
) -> Result<HashMap<Name, Val<B>>, String> {
    let mut fixed = HashMap::new();
    for (reg_name, value, width_kind) in pins {
        let reg_id = shared_state
            .symtab
            .get(&zencode::encode(reg_name))
            .ok_or_else(|| format!("值域 hint 未知寄存器 {}", reg_name))?;
        let ty = shared_state.registers.get(&reg_id).ok_or_else(|| format!("值域 hint {} 不是寄存器", reg_name))?;
        let Ty::Bits(width) = ty else {
            return Err(format!("值域 hint 寄存器 {} 不是定宽位向量（类型 {:?}）", reg_name, ty));
        };
        let bits = bits_from_candidate::<B>(*value, *width_kind, *width)?;
        let value = Val::Bits(bits);
        super::target::validate_fixed_prestate_value(reg_name, reg_id, &value, ty, shared_state, lets, regs)?;
        fixed.insert(reg_id, value);
    }
    Ok(fixed)
}

/// 候选值 → 指定宽度位向量。Exact 超宽即配置错误；RepeatToFill 用低 64 位
/// 模式重复填充（64 位寄存器取原样，128 位寄存器 双份重复后截断）。
fn bits_from_candidate<B: BV>(value: u128, width_kind: PinWidth, width: u32) -> Result<B, String> {
    if width > B::MAX_WIDTH {
        return Err(format!("寄存器宽度 {} 超出位向量后端上限 {}", width, B::MAX_WIDTH));
    }
    let filled = match width_kind {
        PinWidth::Exact => {
            // width 可达 128，u128 >> 128 会溢出 panic，用移位前宽度判断
            if width < 128 && (value >> width) != 0 {
                return Err(format!("候选值 {:#x} 超出寄存器宽度 {} 位", value, width));
            }
            value
        }
        PinWidth::RepeatToFill => {
            let low = value as u64;
            if width <= 64 {
                u128::from(low & mask_u64(width))
            } else {
                // 高于 64 位的部分用低 64 位模式重复填充
                (u128::from(low) << 64) | u128::from(low)
            }
        }
    };
    Ok(bits_from_u128::<B>(filled, width))
}

fn mask_u64(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1_u64 << width) - 1
    }
}

/// u128 → B（按位分片装配，支持超过 64 位的宽度如 128 位寄存器）。
fn bits_from_u128<B: BV>(value: u128, width: u32) -> B {
    if width <= 64 {
        B::new((value as u64) & mask_u64(width), width)
    } else {
        let low = B::new(value as u64, 64);
        let high_width = width - 64;
        let high = B::new((value >> 64) as u64 & mask_u64(high_width), high_width);
        B::zeros(width).set_slice(0, low).set_slice(64, high)
    }
}
