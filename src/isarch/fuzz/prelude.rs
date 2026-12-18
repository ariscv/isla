//! 通用架构透明前导序列化屏障（仅在 `--features fuzz-prelude` 下编译，独立于 `fuzz-shadow`）。
//! 不修改任何 GPR/FPR/VPR/CSR/内存，适用于全部指令与处理器，用于通用探测前端冲刷/流水线序列化边界。

use isla_lib::executor::samples::{Sample, ShadowSpec};
use rand::RngCore;
use serde_json::Value;

pub fn attach_serialization_prelude(sample: &mut Sample, rng: &mut impl RngCore) {
    let priv_str = sample
        .pre_registers
        .get("cur_privilege")
        .and_then(|v| v.as_str().or_else(|| v.get("enum").and_then(Value::as_str)));
    let is_machine = matches!(priv_str, Some("Machine"));
    let mstatus = sample
        .pre_registers
        .get("mstatus")
        .and_then(|v| {
            v.as_str()
                .or_else(|| {
                    v.get("struct").and_then(|s| s.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str)
                })
                .or_else(|| v.get("bits").and_then(Value::as_str))
        })
        .and_then(|s| {
            if s.len() == 64 && s.bytes().all(|b| b == b'0' || b == b'1') {
                u64::from_str_radix(s, 2).ok()
            } else {
                u64::from_str_radix(s.trim_start_matches("0x"), 16).ok()
            }
        })
        .unwrap_or(1 << 20);
    let is_supervisor_no_tvm = matches!(priv_str, Some("Supervisor")) && (mstatus & (1 << 20)) == 0;

    let mut choices: Vec<[u8; 4]> = vec![
        0x0000_100fu32.to_le_bytes(), // fence.i
        0x0330_000fu32.to_le_bytes(), // fence rw, rw
    ];
    if is_machine || is_supervisor_no_tvm {
        choices.push(0x1200_0073u32.to_le_bytes()); // sfence.vma x0, x0
    }
    let chosen = choices[(rng.next_u64() as usize) % choices.len()].to_vec();
    match &mut sample.shadow {
        Some(spec) => {
            if spec.prelude.is_empty() {
                spec.prelude.push(chosen);
            }
        }
        None => {
            sample.shadow = Some(ShadowSpec {
                topology: "prelude_barrier".to_owned(),
                prelude: vec![chosen],
                fallthrough: Vec::new(),
                untaken_target: Vec::new(),
            });
        }
    }
}
