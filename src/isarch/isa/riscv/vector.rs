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
            opcode == 0x57 || (matches!(opcode, 0x07 | 0x27) && !matches!((b >> 4) & 7, 1..=3))
        }
        _ => false,
    }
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

// 对同宽 vadd 可由指令字段和前态确定每个物理元素的约束。其他带未定元素的
// 写回需要各自的 EEW、EMUL、掩码结果或访存重启语义，暂不认证这些约束。
pub(crate) fn poststate_elements(
    instruction: &[u8],
    state: &RiscvVectorState,
    index: u32,
    mut expected: Vec<u8>,
    written: bool,
) -> Result<(usize, Vec<u8>, Vec<u8>), String> {
    let original = || state.vregs.get(&(index as u8)).ok_or_else(|| format!("vr{index} 缺少前态"));
    if !written {
        return Ok((1, original()?.clone(), Vec::new()));
    }
    let instruction = u32::from_le_bytes(instruction.try_into().expect("向量指令必须是 32 位"));
    let tail_agnostic = state.vtype & 0x40 != 0;
    let mask_agnostic = state.vtype & 0x80 != 0;
    let masked = instruction & (1 << 25) == 0;
    if instruction & 0xfc00_007f != 0x57 || !matches!((instruction >> 12) & 7, 0 | 3 | 4) {
        return Err("向量写回缺少逐元素约束".into());
    }
    let destination = (instruction >> 7) & 31;
    let lmul = (state.vtype & 7) as i32;
    let sew = (state.vtype >> 3) & 7;
    if state.vtype >> 8 != 0 || sew > 3 || lmul == 4 {
        return Err("向量写回使用了无效 vtype".into());
    }
    let width = 1usize << sew;
    let per_register = state.vlen_bits as usize / (8 * width);
    let group = 1 << if lmul < 4 { lmul } else { 0 };
    let vlmax = if lmul < 4 { per_register * group as usize } else { per_register >> (8 - lmul) };
    if destination % group != 0
        || !(destination..destination + group).contains(&index)
        || state.vl > vlmax as u64
        || masked && destination == 0
    {
        return Err("向量写回超出目的寄存器组或有效长度".into());
    }
    let mask = if masked && state.vstart < state.vl {
        Some(state.vregs.get(&0).ok_or("缺少 v0 掩码前态")?)
    } else {
        None
    };
    let mut agnostic = Vec::with_capacity(per_register);
    for (slot, bytes) in expected.chunks_exact_mut(width).enumerate() {
        let element = ((index - destination) as usize * per_register + slot) as u64;
        let prestart = element < state.vstart || state.vstart >= state.vl;
        let tail = element >= state.vl;
        let inactive =
            !prestart && !tail && mask.is_some_and(|mask| mask[element as usize / 8] & (1 << (element % 8)) == 0);
        if prestart || tail || inactive {
            bytes.copy_from_slice(&original()?[slot * width..(slot + 1) * width]);
        }
        agnostic.push(u8::from(!prestart && (tail && tail_agnostic || inactive && mask_agnostic)));
    }
    if agnostic.iter().all(|&policy| policy == 0) {
        agnostic.clear();
    }
    Ok((width, expected, agnostic))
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
    let (width, values, agnostic) = poststate_elements(&word, &state, 3, expected, true).unwrap();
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
    assert!(poststate_elements(&mask_result, &state, 3, vec![0; 16], true).is_err());
}
