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
        let name = format!("vr{index}");
        if let Some(value) = pre.get(&name) {
            let length = value["bits"].as_str().ok_or("向量前态必须为位串")?.len();
            let length = *width.get_or_insert(length);
            vregs.insert(index, vector_bytes(value, length).map_err(|error| format!("{name}：{error}"))?);
        }
    }
    let width = width.filter(|width| *width >= 128 && width.is_power_of_two()).ok_or("缺少合法模型 VLEN")?;
    Ok(RiscvVectorState { vstart, vtype, vl, vcsr, vlen_bits: width.try_into().unwrap(), vregs })
}
