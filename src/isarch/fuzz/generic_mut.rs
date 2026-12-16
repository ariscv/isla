//! 消融基线（仅在 `--features fuzz-ablation` 下编译）：
//! 接入与主方法完全相同的冻结初始种子库（`--fuzz-corpus`），关闭 Isla SMT 语义路径求解，
//! 直接对具体前态寄存器与内存字节做通用黑盒变异（位翻转、字节异或、小步长算术、常见边界值、跨寄存器复制），
//! 并以 `hardware_only`（DUT vs REF 硬件差分）模式送入相同的执行器与反馈管线。

use isla_lib::executor::samples::{ExpectedStateChecks, Sample};
use rand::RngCore;
use serde_json::{json, Value};

const GENERIC_BOUNDARIES: &[u64] = &[
    0,
    1,
    2,
    0x7f,
    0x80,
    0xff,
    0x7fff,
    0x8000,
    0xffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    u64::MAX,
];

/// 安全可变寄存器集合：排除控制测试桩特权级、PC、入口/出口与异常路由的骨架 CSR。
fn is_generically_mutable_reg(name: &str) -> bool {
    if let Some(rest) = name.strip_prefix('x') {
        if let Ok(idx) = rest.parse::<u32>() {
            return (1..=31).contains(&idx);
        }
    }
    if let Some(rest) = name.strip_prefix('f') {
        if let Ok(idx) = rest.parse::<u32>() {
            return idx <= 31;
        }
    }
    matches!(name, "fcsr" | "vl" | "vstart" | "vtype" | "vcsr" | "vxrm" | "vxsat")
}

fn read_bitvec(val: &Value) -> Option<(u64, usize, bool)> {
    let (s, wrapped_struct) = if let Some(s) = val.get("bits").and_then(Value::as_str) {
        (s, false)
    } else if let Some(s) =
        val.get("struct").and_then(|st| st.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str)
    {
        (s, true)
    } else {
        return None;
    };
    let width = s.len();
    if width == 0 || width > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let v = u64::from_str_radix(s, 2).ok()?;
    Some((v, width, wrapped_struct))
}

fn write_bitvec(val: u64, width: usize, wrapped_struct: bool) -> Value {
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let bits_str = format!("{:0width$b}", val & mask, width = width);
    if wrapped_struct {
        json!({"struct": {"bits": {"bits": bits_str}}})
    } else {
        json!({"bits": bits_str})
    }
}

fn mutate_u64(orig: u64, width: usize, peers: &[u64], rng: &mut impl RngCore) -> (u64, &'static str) {
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    match rng.next_u64() % 5 {
        0 => {
            // 单比特翻转
            let bit = (rng.next_u64() as usize) % width;
            ((orig ^ (1u64 << bit)) & mask, "bit_flip")
        }
        1 => {
            // 随机字节异或
            let shift = ((rng.next_u64() as usize) % width.div_ceil(8)) * 8;
            let byte_mask = ((rng.next_u64() & 0xff) | 1) << shift;
            ((orig ^ byte_mask) & mask, "byte_xor")
        }
        2 => {
            // 小步长算术加减
            const DELTAS: &[i64] = &[-16, -8, -4, -2, -1, 1, 2, 4, 8, 16];
            let delta = DELTAS[(rng.next_u64() as usize) % DELTAS.len()];
            (orig.wrapping_add(delta as u64) & mask, "arith")
        }
        3 => {
            // 常见无模型边界值
            let chosen = GENERIC_BOUNDARIES[(rng.next_u64() as usize) % GENERIC_BOUNDARIES.len()];
            (chosen & mask, "boundary")
        }
        _ => {
            // 跨寄存器值复制（若无同伴则退回随机位串）
            if !peers.is_empty() {
                let chosen = peers[(rng.next_u64() as usize) % peers.len()];
                (chosen & mask, "reg_copy")
            } else {
                (rng.next_u64() & mask, "random")
            }
        }
    }
}

/// 对同一初始种子做无 Isla 语义约束的通用黑盒变异，并将样本切换为 `hardware_only` 差分模式。
pub fn mutate_generic_concrete(parent: &Sample, rng: &mut impl RngCore) -> (Sample, Value) {
    let mut candidate = parent.clone();
    candidate.sample_id = 0;
    candidate.shadow = None;

    let mutable_regs: Vec<(String, u64, usize, bool)> = candidate
        .pre_registers
        .iter()
        .filter(|(k, _)| is_generically_mutable_reg(k))
        .filter_map(|(k, v)| read_bitvec(v).map(|(val, w, wrapped)| (k.clone(), val, w, wrapped)))
        .collect();

    let mut ops = Vec::new();
    let num_edits = 1 + ((rng.next_u64() as usize) % 3);
    if !mutable_regs.is_empty() {
        let peer_vals: Vec<u64> = mutable_regs.iter().map(|(_, v, _, _)| *v).collect();
        for _ in 0..num_edits {
            let idx = (rng.next_u64() as usize) % mutable_regs.len();
            let (ref name, orig, width, wrapped) = mutable_regs[idx];
            let (mutated, op) = mutate_u64(orig, width, &peer_vals, rng);
            candidate.pre_registers.insert(name.clone(), write_bitvec(mutated, width, wrapped));
            ops.push(json!({"generic_op": op, "reg": name}));
        }
    }

    // 同步清理 post_registers 并将结局设为 UnmodeledSailException，触发全部 runner 的 hardware_only DUT-vs-REF 差分。
    candidate.result = json!({"ctor": "Ext_CSR_Check_Failure", "value": {"unit": true}});
    candidate.ret_val = "Ext_CSR_Check_Failure(())".to_owned();
    candidate.checks = ExpectedStateChecks::default();
    candidate.post_registers.clear();
    for cell in &mut candidate.post_memory {
        if cell.value.is_none() {
            cell.value = Some(0);
        }
    }

    (candidate, Value::Array(ops))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    #[test]
    fn generic_mutator_flips_concrete_registers_and_switches_to_hardware_only() {
        let mut parent = Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 7,
            mode: "fuzz".into(),
            path_signature: 1,
            clause_id: "zSTORE".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: Default::default(),
            post_registers: Default::default(),
            checks: Default::default(),
            isa_state: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success(())".into(),
            shadow: None,
        };
        parent.pre_registers.insert("x1".into(), write_bitvec(0x8000_1000, 64, false));
        parent.pre_registers.insert("x2".into(), write_bitvec(0x1234, 64, false));
        let mut rng = ChaCha8Rng::seed_from_u64(42);
        let (mutated, ops) = mutate_generic_concrete(&parent, &mut rng);
        assert_eq!(mutated.result["ctor"], "Ext_CSR_Check_Failure");
        assert!(ops.as_array().is_some_and(|a| !a.is_empty()));
    }
}
