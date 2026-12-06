//! 从 samples v1 读取向量算术指令与具体前态。
use super::{
    sample::{bit_text, bits},
    Access, Instruction, RiscvVectorState,
};
use isla_lib::executor::samples::Sample;
use serde_json::Value;
use std::collections::BTreeMap;

pub(super) fn instruction(sample: &Sample) -> Result<Option<Instruction>, String> {
    let (vm, vs2, vs1, vd) = if let Some(ctor) = sample.pre_registers.get("$instruction") {
        if ctor["ctor"] != "VVTYPE" {
            return Ok(None);
        }
        let prefix = "tuple#%enum zvvfunct6_%bv1_%bv5_%bv5_%bv5";
        let fields = ctor["value"]["struct"].as_object().ok_or("VVTYPE 构造子必须含结构体")?;
        if fields.len() != 5 {
            return Err("VVTYPE 构造子必须含 5 个字段".into());
        }
        let field = |index| fields.get(&format!("{prefix}{index}")).ok_or("VVTYPE 构造子缺少字段");
        if field(0)?["enum"] != "VV_VADD" {
            return Err("向量样本仅支持 VVTYPE 的 vadd.vv".into());
        }
        (bits(field(1)?, 1)?, bits(field(2)?, 5)?, bits(field(3)?, 5)?, bits(field(4)?, 5)?)
    } else {
        let Some((mnemonic, operands)) =
            sample.isa_state.get("$instruction").and_then(|text| text.split_once(char::is_whitespace))
        else {
            return Ok(None);
        };
        if mnemonic != "vadd.vv" {
            return Ok(None);
        }
        let registers: Vec<_> = operands.split(',').map(str::trim).collect();
        let (registers, vm) = match registers.as_slice() {
            [vd, vs2, vs1] => ([vd, vs2, vs1], 1),
            [vd, vs2, vs1, "v0.t"] => ([vd, vs2, vs1], 0),
            _ => return Err("vadd.vv 要求三个向量寄存器和可选的 v0.t 掩码".into()),
        };
        let [vd, vs2, vs1] = registers.map(|register| {
            let number = register.strip_prefix('v').and_then(|number| number.parse::<u64>().ok());
            number.filter(|&number| number <= 31).ok_or("向量操作数必须为 v0..=v31")
        });
        (vm, vs2?, vs1?, vd?)
    };
    let word = ((vm << 25) | (vs2 << 20) | (vs1 << 15) | (vd << 7) | 0x57) as u32;
    let mask = if vm == 0 { ", v0.t" } else { "" };
    Ok(Some(Instruction {
        access: Access::Vector,
        width: 0,
        unsigned: false,
        offset: 0,
        base: 0,
        register: 0,
        word,
        assembly: format!("vadd.vv v{vd}, v{vs2}, v{vs1}{mask}"),
    }))
}

pub(super) fn prestate(pre: &BTreeMap<String, Value>, vlen_bits: Option<u32>) -> Result<RiscvVectorState, String> {
    let vlen_bits = vlen_bits.ok_or("向量样本要求平台配置 vlen_bits")? as usize;
    if vlen_bits == 0 || vlen_bits % 8 != 0 {
        return Err("向量样本要求 vlen_bits 为正的 8 的倍数".into());
    }
    let required = |name: &str| pre.get(name).ok_or_else(|| format!("缺少向量前态 {name}"));
    let vstart = bits(required("vstart")?, 64)?;
    let vtype = required("vtype")?;
    let vtype = bits(vtype.get("struct").map_or(vtype, |fields| &fields["bits"]), 64)?;
    let vl = bits(required("vl")?, 64)?;
    let mut vregs = BTreeMap::new();
    for vd in 0..=31 {
        let name = format!("vr{vd}");
        if let Some(value) = pre.get(&name) {
            let text = bit_text(value, vlen_bits).map_err(|error| format!("{name}：{error}"))?;
            let bytes = text
                .as_bytes()
                .rchunks_exact(8)
                .map(|byte| u8::from_str_radix(std::str::from_utf8(byte).unwrap(), 2).unwrap());
            vregs.insert(vd, bytes.collect());
        }
    }
    Ok(RiscvVectorState { vstart, vtype, vl, vregs })
}
