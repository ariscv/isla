//! 从认证样本读取模型向量宽度和具体前态。
use super::{
    sample::{bit_text, bits, csr_value},
    RiscvVectorState,
};
use serde_json::Value;
use std::collections::BTreeMap;

pub(crate) fn uses_vector(bytes: &[u8]) -> bool {
    match bytes {
        [a, b, ..] if bytes.len() == 4 => {
            let opcode = a & 127;
            matches!(opcode, 0x57 | 0x77) || (matches!(opcode, 0x07 | 0x27) && !matches!((b >> 4) & 7, 1..=3))
        }
        _ => false,
    }
}

/// vsetvl[i]/vsetivli 只建立配置，不读取既有的 `vtype`、`vl` 或 `vstart`。
pub(crate) fn is_vector_configuration(bytes: &[u8]) -> bool {
    matches!(bytes, [a, b, ..] if bytes.len() == 4 && a & 127 == 0x57 && (b >> 4) & 7 == 7)
}

pub(crate) fn requires_vector_configuration(bytes: &[u8]) -> bool {
    uses_vector(bytes) && !is_vector_configuration(bytes)
}

/// 阴影运算会在主指令后的可恢复前态执行；缺少任何配置字段、`vill` 或超出 VLMAX 的范围均不可证明安全。
pub(crate) fn has_valid_prestate(pre: &BTreeMap<String, Value>) -> bool {
    let Ok(state) = prestate(pre) else { return false };
    has_valid_state(&state)
}

fn decode_vtype(vtype: u64) -> Option<(i32, i32)> {
    let lmul_encoding = (vtype & 7) as i32;
    let sew = ((vtype >> 3) & 7) as i32;
    if vtype >> 8 != 0 || sew > 3 || lmul_encoding == 4 {
        return None;
    }
    let lmul = if lmul_encoding > 4 { lmul_encoding - 8 } else { lmul_encoding };
    Some((lmul, sew))
}

pub(crate) fn has_valid_state(state: &RiscvVectorState) -> bool {
    let Some((lmul, sew)) = decode_vtype(state.vtype) else {
        return false;
    };
    let vlen_bytes = u64::from(state.vlen_bits / 8);
    let vlmax = (vlen_bytes << (lmul + 3)) >> (sew + 3);
    state.vl <= vlmax && state.vstart < u64::from(state.vlen_bits)
}

/// 标准 `vill = 1` 状态（仅 bit 63 置位且 `vl == 0`、`vstart < vlen_bits`），可由 `vsetvl` + `csrw vstart` 忠实装载。
pub(crate) fn is_valid_vill_state(state: &RiscvVectorState) -> bool {
    state.vtype == (1u64 << 63) && state.vl == 0 && state.vstart < u64::from(state.vlen_bits)
}

pub(crate) fn vector_bytes(value: &Value, width: usize) -> Result<Vec<u8>, String> {
    Ok(bit_text(value, width)?
        .as_bytes()
        .rchunks_exact(8)
        .map(|byte| u8::from_str_radix(std::str::from_utf8(byte).unwrap(), 2).unwrap())
        .collect())
}

pub(super) fn prestate(pre: &BTreeMap<String, Value>) -> Result<RiscvVectorState, String> {
    let required = |name: &str| pre.get(name).ok_or_else(|| format!("缺少向量前态 {name}"));
    let vstart = bits(required("vstart")?, 64)?;
    let vtype = csr_value(required("vtype")?)?;
    let vcsr = csr_value(required("vcsr")?)?;
    let vl = bits(required("vl")?, 64)?;
    let mut vregs = BTreeMap::new();
    let mut width = pre
        .get("vlenb")
        .map(|value| bits(value, 64))
        .transpose()?
        .map(|value| usize::try_from(value.checked_mul(8).expect("VLEN 不得溢出")).unwrap());
    for index in 0..32 {
        for name in [format!("vr{index}"), format!("v{index}")] {
            let Some(value) = pre.get(&name) else { continue };
            let length = value["bits"].as_str().ok_or("向量前态必须为位串")?.len();
            let length = *width.get_or_insert(length);
            let bytes = vector_bytes(value, length).map_err(|error| format!("{name}：{error}"))?;
            if vregs.insert(index, bytes).is_some() {
                return Err(format!("v{index} 与 vr{index} 重复指定向量前态"));
            }
        }
    }
    let width = width.filter(|width| *width >= 128 && width.is_power_of_two()).ok_or("缺少合法模型 VLEN")?;
    Ok(RiscvVectorState { vstart, vtype, vl, vcsr, vlen_bits: width.try_into().unwrap(), vregs })
}

// Sail 给出活动元素的值。只解码影响目的布局、执行范围或未定策略的字段。
pub(crate) struct VectorCheck {
    pub width: usize,
    pub bytes: Vec<u8>,
    // 普通目的每元素一字节。0 严格相等，1 另允许全一，2 允许首次故障加载的额外写入。
    // 掩码目的则按位记录可变位。
    pub agnostic: Vec<u8>,
    // 掩码目的逐位判定，普通目的逐元素判定。
    pub packed_mask: bool,
}

pub(crate) fn poststate_elements(
    instruction: &[u8],
    state: &RiscvVectorState,
    index: u32,
    mut expected: Vec<u8>,
    written: bool,
    registers: &super::RegInit,
    post_vl: Option<u64>,
) -> Result<VectorCheck, String> {
    let original = || state.vregs.get(&(index as u8)).ok_or_else(|| format!("vr{index} 缺少前态"));
    let preserved = || Ok(VectorCheck { width: 1, bytes: original()?.clone(), agnostic: vec![], packed_mask: false });
    if !written {
        return preserved();
    }
    let word = u32::from_le_bytes(instruction.try_into().map_err(|_| "向量指令必须是 32 位")?);
    let opcode = word & 127;
    let vd = (word >> 7) & 31;
    let form = (word >> 12) & 7;
    let vs1 = (word >> 15) & 31;
    let vs2 = (word >> 20) & 31;
    let vm = word & (1 << 25) != 0;
    let op = word >> 26;
    let load = opcode == 0x07;
    let arithmetic = opcode == 0x57;
    let integer = arithmetic && matches!(form, 0 | 3 | 4);
    let float = arithmetic && matches!(form, 1 | 5);
    let multiply = arithmetic && matches!(form, 2 | 6);
    let unit = load && (word >> 26) & 3 == 0;
    let whole_load = unit && vs2 == 8;
    let whole_move = integer && form == 3 && op == 0x27;
    let mask_load = unit && vs2 == 11;
    let nf = (word >> 29) + 1;
    let eew = match form {
        0 => 1,
        5..=7 => 1usize << (form - 4),
        _ if load => return Err("保留的向量加载宽度".into()),
        _ => 0,
    };
    if load && (word & (1 << 28) != 0 || unit && !matches!(vs2, 0 | 8 | 11 | 16)) {
        return Err("保留的向量加载编码".into());
    }
    if whole_load || whole_move {
        // 整组转移与 vl 无关，整组加载即使 vill 置位也可执行。
        let group = if whole_load { nf } else { vs1 + 1 };
        if !matches!(group, 1 | 2 | 4 | 8) || !vm || vd % group != 0 || !(vd..vd + group).contains(&index) {
            return Err("整组向量转移的寄存器组无效".into());
        }
        let width = if whole_load { eew } else { 1 << ((state.vtype >> 3) & 7) };
        let start = (state.vstart as usize).saturating_mul(width);
        let kept = start.saturating_sub((index - vd) as usize * expected.len()).min(expected.len());
        if kept != 0 {
            expected[..kept].copy_from_slice(&original()?[..kept]);
        }
        return Ok(VectorCheck { width: 1, bytes: expected, agnostic: vec![], packed_mask: false });
    }
    if !load && !(arithmetic && form != 7 || opcode == 0x77) {
        return Err("指令没有向量寄存器目的".into());
    }
    let (lmul, sew) = decode_vtype(state.vtype).ok_or("向量写回使用了无效 vtype")?;
    let vlen = state.vlen_bits as usize / 8;
    let vlmax = (vlen << (lmul + 3)) >> (sew + 3);
    if state.vl > vlmax as u64 || expected.len() != vlen {
        return Err("向量写回超出有效长度".into());
    }
    let reduction = multiply && form == 2 && op <= 7
        || float && form == 1 && matches!(op, 1 | 3 | 5 | 7 | 0x31 | 0x33)
        || integer && form == 0 && matches!(op, 0x30 | 0x31);
    let scalar_move = (multiply || float) && matches!(form, 5 | 6) && op == 0x10;
    let mask_logic = multiply && form == 2 && matches!(op, 0x18..=0x1f);
    let mask_prefix = multiply && form == 2 && op == 0x14 && matches!(vs1, 1..=3);
    let packed_mask = (integer || float) && matches!(op, 0x18..=0x1f)
        || integer && matches!(op, 0x11 | 0x13)
        || mask_logic
        || mask_prefix;
    let widening = (multiply || float) && op >= 0x30
        || integer && (reduction || matches!(op, 0x35 | 0x3d | 0x3e))
        || float && form == 1 && op == 0x12 && matches!(vs1, 8..=15);
    // 索引访存的 width 编码描述索引，数据仍按 SEW 写回。
    let width = if mask_load {
        1
    } else if load && word & (1 << 26) == 0 {
        eew
    } else {
        1usize << (sew + i32::from(widening))
    };
    let single = reduction || scalar_move || packed_mask || mask_load;
    let emul = if single { 0 } else { lmul + width.ilog2() as i32 - sew };
    let group = 1u32 << emul.max(0);
    let fields = if load { nf } else { 1 };
    if !(-3..=3).contains(&emul)
        || width > 8
        || group * fields > 8
        || vd % group != 0
        || vd + group * fields > 32
        || !(vd..vd + group * fields).contains(&index)
    {
        return Err("向量写回超出目的寄存器组或元素宽度".into());
    }
    let vl = if mask_load { state.vl.div_ceil(8) } else { state.vl };
    if state.vstart >= vl {
        return preserved();
    }
    let bit = |bytes: &[u8], i: usize| bytes[i / 8] & (1 << (i % 8)) != 0;
    let compress = multiply && form == 2 && op == 0x17;
    let fault_only_first = unit && vs2 == 16;
    let limit = if reduction || scalar_move {
        1
    } else if compress {
        let select = state.vregs.get(&(vs1 as u8)).ok_or("缺少压缩选择掩码")?;
        (0..vl as usize).filter(|&i| bit(select, i)).count()
    } else if fault_only_first {
        let shortened = post_vl.unwrap_or(vl);
        if shortened > vl {
            return Err("首次故障加载不能增大 vl".into());
        }
        shortened as usize
    } else {
        vl as usize
    };
    // 进位、借位和合并把 v0 当成数据。归约的掩码选择输入，不屏蔽目的元素 0。
    let mask_operand = integer && matches!(op, 0x10..=0x13 | 0x17) || float && op == 0x17;
    let masked = !vm && !mask_operand && !reduction;
    if masked && vd == 0 && !packed_mask {
        return Err("被掩码的目的组覆盖 v0".into());
    }
    let mask = if masked { Some(state.vregs.get(&0).ok_or("缺少 v0 掩码前态")?) } else { None };
    let start = if integer && op == 0x0e {
        let offset = match form {
            3 => vs1 as u64,
            4 if vs1 != 0 => *registers.get(&format!("x{vs1}")).ok_or("缺少滑动偏移寄存器")?,
            _ => 0,
        };
        state.vstart.max(offset.min(vl))
    } else {
        state.vstart
    } as usize;
    let tail_agnostic = packed_mask || mask_load || state.vtype & 0x40 != 0;
    let mask_agnostic = state.vtype & 0x80 != 0;
    let count = if packed_mask { vlen * 8 } else { vlen / width };
    let base = ((index - vd) % group) as usize * count;
    let mut agnostic = vec![0; if packed_mask { vlen } else { count }];
    for slot in 0..count {
        let i = base + slot;
        let prestart = i < start;
        let tail = i >= limit;
        // 首次故障加载缩短 vl 时，原活动范围内越过故障点的写入值没有约束。
        // 分段访存还可部分完成故障段。原掩码关闭的元素仍按 vma 检查。
        let trimmed = fault_only_first && tail && i < vl as usize;
        let inactive = !prestart && (!tail || trimmed) && mask.is_some_and(|m| !bit(m, i));
        if trimmed && !prestart && !inactive && (i > limit || fields > 1) {
            agnostic[slot] = 2;
            continue;
        }
        if !prestart && !tail && !inactive {
            continue;
        }
        let flexible = !prestart && if inactive { mask_agnostic } else { tail && tail_agnostic };
        if packed_mask {
            let byte = slot / 8;
            let flag = 1 << (slot % 8);
            let old = original()?[byte] & flag;
            expected[byte] = (expected[byte] & !flag) | old;
            if flexible && old == 0 {
                agnostic[byte] |= flag;
            }
        } else {
            let range = slot * width..(slot + 1) * width;
            expected[range.clone()].copy_from_slice(&original()?[range]);
            agnostic[slot] = u8::from(flexible);
        }
    }
    if agnostic.iter().all(|&policy| policy == 0) {
        agnostic.clear();
    }
    Ok(VectorCheck { width: if packed_mask { 1 } else { width }, bytes: expected, agnostic, packed_mask })
}

#[cfg(test)]
#[test]
fn vector_policy_keeps_prestart_and_accepts_both_agnostic_element_values() {
    let state = RiscvVectorState {
        vstart: 1,
        vl: 3,
        vtype: 0xc8,
        vcsr: 0,
        vlen_bits: 128,
        vregs: BTreeMap::from([(0, vec![0b10; 16]), (3, vec![0x55; 16])]),
    };
    let expected = vec![0x24; 16];
    let word = 0x002081d7u32.to_le_bytes(); // vadd.vv v3, v2, v1, v0.t
    let VectorCheck { width, bytes: values, agnostic, .. } =
        poststate_elements(&word, &state, 3, expected, true, &BTreeMap::new(), None).unwrap();
    assert_eq!(width, 2);
    assert_eq!(&values[..8], &[0x55, 0x55, 0x24, 0x24, 0x55, 0x55, 0x55, 0x55]);
    assert_eq!(&agnostic, &[0, 0, 1, 1, 1, 1, 1, 1]);
    let matches = |actual: &[u8]| {
        actual
            .chunks_exact(width)
            .zip(values.chunks_exact(width))
            .zip(&agnostic)
            .all(|((actual, expected), policy)| actual == expected || *policy == 1 && actual == [0xff; 2])
    };
    assert!(matches(&values));
    let mut actual = values.clone();
    actual[4..6].fill(0xff);
    assert!(matches(&actual));
    actual[2] = 0xff;
    assert!(!matches(&actual));
    actual[2] = values[2];
    actual[4] = 0x55;
    assert!(!matches(&actual));
    let mask_result = 0x622081d7u32.to_le_bytes(); // vmseq.vv v3, v2, v1
    let VectorCheck { bytes: values, .. } =
        poststate_elements(&mask_result, &state, 3, vec![0; 16], true, &BTreeMap::new(), None).unwrap();
    assert_eq!(values[0] & 7, 1);
}

#[cfg(test)]
#[test]
fn arithmetic_load_slide_and_float_share_element_policy() {
    let state = RiscvVectorState {
        vstart: 1,
        vl: 3,
        vtype: 0xd0,
        vcsr: 0,
        vlen_bits: 128,
        vregs: BTreeMap::from([(0, vec![2; 16]), (3, vec![0x55; 16])]),
    };
    // vsub.vv、vmul.vv、vle32.v、vslideup.vi、vfadd.vv、vrgather.vv
    for word in [0x082081d7u32, 0x9420a1d7, 0x0000e187, 0x3820b1d7, 0x002091d7, 0x302081d7] {
        let VectorCheck { width, bytes: values, agnostic: policy, .. } =
            poststate_elements(&word.to_le_bytes(), &state, 3, vec![0x24; 16], true, &BTreeMap::new(), None).unwrap();
        assert_eq!(width, 4);
        assert_eq!(
            values,
            [0x55, 0x55, 0x55, 0x55, 0x24, 0x24, 0x24, 0x24, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55]
        );
        assert_eq!(policy, [0, 0, 1, 1]);
    }
}

#[cfg(test)]
#[test]
fn vector_destination_layouts() {
    let mut state = RiscvVectorState {
        vstart: 0,
        vl: 3,
        vtype: 0x48,
        vcsr: 0,
        vlen_bits: 128,
        vregs: BTreeMap::from([
            (0, vec![0x02; 16]),
            (1, vec![0x05; 16]),
            (3, vec![0x55; 16]),
            (4, vec![0x55; 16]),
            (5, vec![0x55; 16]),
        ]),
    };
    let check = |word: u32, index, state: &RiscvVectorState| {
        poststate_elements(&word.to_le_bytes(), state, index, vec![0x24; 16], true, &BTreeMap::new(), None).unwrap()
    };
    // vredsum.vs、vcompress.vm、vmerge.vvm、vslideup.vi
    assert_eq!(check(0x0020a1d7, 3, &state).agnostic, [0, 1, 1, 1, 1, 1, 1, 1]);
    assert_eq!(check(0x5e20a1d7, 3, &state).agnostic, [0, 0, 1, 1, 1, 1, 1, 1]);
    assert_eq!(&check(0x5c2081d7, 3, &state).bytes[..6], [0x24; 6]);
    assert_eq!(&check(0x3a2131d7, 3, &state).bytes[..6], [0x55, 0x55, 0x55, 0x55, 0x24, 0x24]);
    // vwadd.vv 的第二个物理寄存器，vlseg2e16 的第二个字段。
    state.vl = 6;
    assert_eq!(check(0xc620a257, 5, &state).agnostic, [0, 0, 1, 1]);
    assert_eq!(check(0xd6208257, 5, &state).agnostic, [0, 0, 1, 1]);
    assert_eq!(check(0x2200d207, 5, &state).agnostic, [0, 0, 0, 0, 0, 0, 1, 1]);
}

#[cfg(test)]
#[test]
fn packed_masks_fractional_groups_and_whole_loads() {
    let mut state = RiscvVectorState {
        vstart: 1,
        vl: 4,
        vtype: 0x87,
        vcsr: 0,
        vlen_bits: 128,
        vregs: BTreeMap::from([(0, vec![0x02; 16]), (3, vec![0x55; 16])]),
    };
    let check = |word: u32, state: &RiscvVectorState, vl| {
        poststate_elements(&word.to_le_bytes(), state, 3, vec![0; 16], true, &BTreeMap::new(), vl).unwrap()
    };
    // vmseq.vv 仅第 1 位活动，第 0 位保持，第 2 位原本为 1，也必须保持。
    let result = check(0x602081d7, &state, None);
    assert!(result.packed_mask);
    assert_eq!(result.bytes[0], 0x55);
    // 第 3 位和尾部原为 0 的第 5、7 位允许置 1，第 4、6 位原为 1，必须核对。
    assert_eq!(result.agnostic[0], 0xa8);
    assert_eq!(result.agnostic[1], 0xaa);
    // vmsbf.m 和 vmand.mm 越过 VLMAX 的尾部也只放宽原为 0 的位。
    state.vstart = 0;
    for word in [0x5220a1d7, 0x6620a1d7] {
        let result = check(word, &state, None);
        assert_eq!(result.bytes[1], 0x55);
        assert_eq!(result.agnostic[1], 0xaa);
    }
    state.vstart = 4;
    let none = check(0x0a2081d7, &state, None);
    assert_eq!(none.bytes, [0x55; 16]);
    assert!(none.agnostic.is_empty());
    // vl1re16.v 使用由寄存器长度决定的有效元素数。
    let whole = check(0x0280d187, &state, None);
    assert_eq!(whole.bytes, [0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0, 0, 0, 0, 0, 0, 0, 0]);
    state.vtype = 0x47;
    state.vstart = 0;
    let shortened = check(0x03008187, &state, Some(2));
    assert_eq!(shortened.agnostic, [0, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]);
    // 原掩码关闭的元素不能被当作首次故障加载可额外更新的活动元素。
    state.vtype = 7;
    let masked = check(0x01008187, &state, Some(2));
    assert!(masked.agnostic.is_empty());
}

#[cfg(test)]
#[test]
fn valid_vector_state_allows_vstart_gt_vl_and_standard_vill() {
    let base = RiscvVectorState {
        vstart: 0,
        vl: 1,
        vtype: 0x18,
        vcsr: 0,
        vlen_bits: 128,
        vregs: BTreeMap::from([(3, vec![0x55; 16])]),
    };

    // vstart > vl 且仍在硬件 vstart 位宽 (< vlen_bits) 内是合法 RVV 1.0 状态。
    let vstart_gt_vl = RiscvVectorState { vstart: 5, ..base.clone() };
    assert!(has_valid_state(&vstart_gt_vl));
    assert!(!is_valid_vill_state(&vstart_gt_vl));
    let noop =
        poststate_elements(&0x022081d7u32.to_le_bytes(), &vstart_gt_vl, 3, vec![0; 16], true, &BTreeMap::new(), None)
            .unwrap();
    assert_eq!(noop.bytes, vec![0x55; 16]);
    assert!(noop.agnostic.is_empty());

    // vstart >= vlen_bits 无法由 log2(VLEN) 位的硬件 vstart 忠实装载，必须拒绝。
    let vstart_oob = RiscvVectorState { vstart: 128, ..base.clone() };
    assert!(!has_valid_state(&vstart_oob));

    // 标准 vill = 1 (vtype = 1 << 63, vl = 0) 由 is_valid_vill_state 接受，但仍被 has_valid_state 拒绝。
    let vill = RiscvVectorState { vtype: 1u64 << 63, vl: 0, vstart: 7, ..base.clone() };
    assert!(!has_valid_state(&vill));
    assert!(is_valid_vill_state(&vill));

    // vill = 1 时非零 vtype[62:0]、vl != 0 或 vstart >= vlen_bits 均不可接受。
    assert!(!is_valid_vill_state(&RiscvVectorState { vtype: (1u64 << 63) | 1, vl: 0, ..base.clone() }));
    assert!(!is_valid_vill_state(&RiscvVectorState { vtype: 1u64 << 63, vl: 1, ..base.clone() }));
    assert!(!is_valid_vill_state(&RiscvVectorState { vtype: 1u64 << 63, vl: 0, vstart: 128, ..base }));
}
