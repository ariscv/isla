//! RISC-V 专属的 Fuzz 能力接口实现（寄存器域、退休判定、屏障前导、指令解码与模板）。
//! 所有 RISC-V 架构知识集中在此，通用 fuzz 引擎仅通过 `FuzzIsa` trait 访问。

use super::{RiscvIsa, RiscvReplayConfig};
#[cfg(feature = "fuzz-drvfuzz")]
use crate::isarch::isa::{DecodedFuzzInsn, DrvFuzzMemoryProfile, FuzzInsnClass};
#[cfg(feature = "fuzz-simfuzz")]
use crate::isarch::isa::{DecodedSimInsn, SimInsnField};
use crate::isarch::isa::{ExpectedOutcome, GeneratedCase, MemoryLayoutConstraint, RegBank};
use isla_lib::executor::samples::Sample;
use serde_json::Value;
use std::collections::BTreeMap;

pub(crate) fn classify_register(name: &str) -> Option<(RegBank, u8)> {
    if let Some(rest) = name.strip_prefix("vr") {
        let idx = rest.parse::<u8>().ok()?;
        return (idx < 32 && rest == idx.to_string()).then_some((RegBank::Vr, idx));
    }
    let first = name.as_bytes().first().copied()?;
    let bank = match first {
        b'x' => RegBank::Gpr,
        b'f' => RegBank::Fpr,
        _ => return None,
    };
    let rest = &name[1..];
    let idx = rest.parse::<u8>().ok()?;
    (idx < 32 && rest == idx.to_string()).then_some((bank, idx))
}

pub(crate) fn is_generically_mutable_register(name: &str) -> bool {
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

pub(crate) fn outcome_ctor_can_retire(ctor: &str) -> bool {
    // 严格匹配 Sail RISC-V 正常退休构造子，避免 Illegal_Instruction 等非 Exception/Trap 名称误判为可退休。
    ctor == "Retire_Success"
}

fn parse_register_u64(val: &Value) -> Option<u64> {
    let s = val
        .as_str()
        .or_else(|| val.get("struct").and_then(|s| s.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str))
        .or_else(|| val.get("bits").and_then(Value::as_str))?;
    if !s.is_empty() && s.len() <= 64 && s.bytes().all(|b| b == b'0' || b == b'1') {
        u64::from_str_radix(s, 2).ok()
    } else if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        None
    }
}

pub(crate) fn uses_float(bytes: &[u8], csr: Option<(u16, bool)>, xlen: usize) -> bool {
    match bytes {
        [_, b] => (matches!(b >> 5, 1 | 5) || xlen == 32 && matches!(b >> 5, 3 | 7)) && matches!(bytes[0] & 3, 0 | 2),
        [a, b, ..] => {
            matches!(a & 127, 0x43 | 0x47 | 0x4b | 0x4f | 0x53)
                || (matches!(a & 127, 0x07 | 0x27) && matches!((b >> 4) & 7, 1..=3))
                || (a & 127 == 0x57 && matches!((b >> 4) & 7, 1 | 5))
                || csr.is_some_and(|(csr, _)| matches!(csr, 1..=3))
        }
        _ => unreachable!("机器码宽度必须已通过认证"),
    }
}

pub(crate) const fn misa_extension(letter: u8) -> u64 {
    1 << (letter - b'A')
}

// 固定位必须同时受两侧支持。可写位按测试桩实际恢复的样本值判定。
// 样本没有 misa 时只接受平台明确给出的复位能力。
fn shadow_misa(sample: &Sample, replay: Option<&RiscvReplayConfig>) -> u64 {
    let requested = sample.pre_registers.get("misa").map(|v| parse_register_u64(v).unwrap_or(0));
    let Some(config) = replay else { return requested.unwrap_or(0) };
    let Some(init) = config.csr_init.get("misa") else { return 0 };
    let platform = if init.is_object() {
        ["dut", "reference"]
            .into_iter()
            .fold(u64::MAX, |bits, side| bits & super::sample::integer(&init[side]).unwrap_or(0))
    } else {
        super::sample::integer(init).unwrap_or(0)
    };
    requested.map_or(platform, |bits| bits & (platform | config.writable_misa_mask))
}

fn shadow_bank_enablement(sample: &Sample, misa: u64, replay: Option<&RiscvReplayConfig>) -> (bool, bool, bool) {
    let status = sample.pre_registers.get("mstatus").and_then(parse_register_u64).unwrap_or(0)
        & !replay.map_or(0, |config| config.mstatus_clear_mask);
    (
        misa & misa_extension(b'C') != 0,
        misa & misa_extension(b'F') != 0 && status & (3 << 13) != 0,
        misa & misa_extension(b'V') != 0 && status & (3 << 9) != 0,
    )
}

fn shadow_privilege(sample: &Sample) -> Option<crate::isarch::isa::Privilege> {
    sample.pre_registers.get("cur_privilege").and_then(|value| super::sample::privilege(value).ok())
}

fn system_encoding_allowed(word: u32, privilege: Option<crate::isarch::isa::Privilege>, mstatus: u64) -> bool {
    use crate::isarch::isa::Privilege;

    let funct3 = (word >> 12) & 7;
    match funct3 {
        0 => match word {
            0x0000_0073 | 0x0010_0073 => true, // ECALL / EBREAK
            0x1050_0073 => matches!(privilege, Some(Privilege::Machine | Privilege::Supervisor)), // WFI
            0x1020_0073 => {
                matches!(privilege, Some(Privilege::Machine))
                    || matches!(privilege, Some(Privilege::Supervisor)) && mstatus & (1 << 22) == 0
            } // SRET / TSR
            0x3020_0073 => matches!(privilege, Some(Privilege::Machine)), // MRET
            _ if word & 0xfe00_7fff == 0x1200_0073 => {
                matches!(privilege, Some(Privilege::Machine))
                    || matches!(privilege, Some(Privilege::Supervisor)) && mstatus & (1 << 20) == 0
                // SFENCE.VMA / TVM
            }
            _ => false,
        },
        1..=3 | 5..=7 => true, // CSR 指令的 CSR 可访问性由 Sail/执行路径判定。
        _ => false,
    }
}

fn integer_immediate_encoding_allowed(word: u32, xlen: usize) -> bool {
    let funct3 = (word >> 12) & 7;
    match funct3 {
        0 | 2 | 3 | 4 | 6 | 7 => true,
        1 => {
            if xlen == 32 {
                word >> 25 == 0
            } else {
                word >> 26 == 0
            }
        }
        5 => {
            if xlen == 32 {
                matches!(word >> 25, 0 | 0x20)
            } else {
                matches!(word >> 26, 0 | 0x10)
            }
        }
        _ => false,
    }
}

pub(super) fn chain_start_pc(sample: &Sample, xlen: usize) -> Option<u64> {
    if matches!(&sample.terminal, isla_lib::executor::samples::Terminal::SailException { throw_location } if throw_location == "hardware_only")
    {
        return None;
    }
    let main = super::sample::instruction_encoding(sample).ok()?;
    let pc = super::sample::bits(sample.pre_registers.get("PC")?, xlen).ok()?;
    let next = super::sample::bits(sample.pre_registers.get("nextPC")?, xlen).ok()?;
    (pc % 2 == 0 && pc.checked_add(main.len() as u64)? == next).then_some(pc)
}

fn chain_memory_addr_allowed(
    addr: u64,
    payload_start: u64,
    payload_end: u64,
    replay: Option<&RiscvReplayConfig>,
) -> bool {
    if (addr & !7) < payload_end && (addr | 7) >= payload_start {
        return false;
    }
    if let Some(cfg) = replay {
        let [res_start, res_end] = cfg.harness.reserved;
        if (res_start..res_end).contains(&addr) {
            return false;
        }
        if !cfg.readable_memory_range(addr & !7, 8) {
            return false;
        }
    }
    true
}

/// Sail encdec 和退休路径负责指令语法，具体化后按实际机器码复查宽度和样本可用扩展。
pub(super) fn shadow_encoding_allowed(
    sample: &Sample,
    bytes: &[u8],
    xlen: usize,
    replay: Option<&RiscvReplayConfig>,
) -> bool {
    let word = match bytes {
        [a, b] => u32::from(u16::from_le_bytes([*a, *b])),
        [a, b, c, d] => u32::from_le_bytes([*a, *b, *c, *d]),
        _ => return false,
    };
    if encoding_word_to_le_bytes(u64::from(word), (bytes.len() * 8) as u32).is_none() {
        return false;
    }
    let misa = shadow_misa(sample, replay);
    let (compressed, float, vector) = shadow_bank_enablement(sample, misa, replay);
    let csr = super::sample::instruction_csr(bytes);
    let fp = uses_float(bytes, csr, xlen);
    if fp && !float
        || (super::vector::uses_vector(bytes) || matches!(csr, Some((0x008..=0x00f | 0xc20..=0xc22, _)))) && !vector
    {
        return false;
    }
    if super::vector::requires_vector_configuration(bytes) && !super::vector::has_valid_prestate(&sample.pre_registers)
    {
        return false;
    }
    let double = misa & misa_extension(b'D') != 0;
    if bytes.len() == 2 {
        // C.ADDI4SPN 的非零立即数、栈加载目的寄存器和 RV32 保留位。
        let reserved = match (word & 3, word >> 13) {
            (0, 0) => word & 0x1fe0 == 0,
            (0, 4) => true,
            (1, 1) => xlen != 64 || word & 0x0f80 == 0, // C.ADDIW rd = x0 保留。
            (1, 3) => word & 0x107c == 0,
            (1, 4) if word & 0x1c00 == 0x1c00 => xlen == 32 || word & 0x60 >= 0x40,
            (2, 0) => xlen == 32 && word & 0x1000 != 0,
            (2, 2) => word & 0xf80 == 0,
            (2, 3) => xlen == 64 && word & 0xf80 == 0,
            (2, 4) => word == 0x8002,
            _ => false,
        };
        return compressed && !reserved && (!fp || !matches!(word >> 13, 1 | 5) || double);
    }
    let funct3 = (word >> 12) & 7;
    match word & 0x7f {
        0x03 => funct3 != 7 && (xlen == 64 || !matches!(funct3, 3 | 6)),
        0x23 => funct3 < 3 || (xlen == 64 && funct3 == 3),
        0x2f => misa & misa_extension(b'A') != 0 && (funct3 == 2 || xlen == 64 && funct3 == 3),
        0x33 | 0x3b if word >> 25 == 1 => misa & misa_extension(b'M') != 0 && (xlen == 64 || word & 0x7f == 0x33),
        0x07 | 0x27 if fp => funct3 == 2 || (funct3 == 3 && double),
        0x43 | 0x47 | 0x4b | 0x4f | 0x53 => {
            let fmt = (word >> 25) & 3;
            // FCVT.S.D 的源格式在 rs2，而目的格式为单精度。
            let convert = word & 0xf800_007f == 0x4000_0053;
            let source = (word >> 20) & 31;
            (fmt == 0 || fmt == 1 && double) && (!convert || source == 0 || source == 1 && double)
        }
        0x0f if funct3 == 1 => replay.is_some_and(|cfg| cfg.zifencei),
        0x13 => integer_immediate_encoding_allowed(word, xlen),
        0x1b => xlen == 64 && integer_immediate_encoding_allowed(word, 32),
        0x3b => xlen == 64,
        0x63 => !matches!(funct3, 2 | 3),
        0x67 | 0x0f => funct3 == 0,
        0x07 | 0x27 => matches!(funct3, 0 | 5..=7),
        0x17 | 0x33 | 0x37 | 0x57 | 0x6f => true,
        0x73 => system_encoding_allowed(
            word,
            shadow_privilege(sample),
            sample.pre_registers.get("mstatus").and_then(parse_register_u64).unwrap_or(0),
        ),
        _ => false,
    }
}

pub(crate) fn flush_slots_for_case(case: &GeneratedCase) -> (bool, bool, bool) {
    let is_sync_trap = matches!(case.expected, ExpectedOutcome::SyncTrap { .. });
    let fallthrough = is_sync_trap || crate::isarch::fuzz::platform::runners::riscv::branch_target(case).is_some();
    let untaken_target =
        !fallthrough && crate::isarch::fuzz::platform::runners::riscv::untaken_branch_target(case).is_some();
    (fallthrough, untaken_target, is_sync_trap)
}

pub(crate) fn encoding_word_to_le_bytes(word: u64, width: u32) -> Option<Vec<u8>> {
    match width {
        16 if word != 0 && (word & 3) != 3 => Some((word as u16).to_le_bytes().to_vec()),
        32 if (word & 3) == 3 && (word & 31) != 31 => Some((word as u32).to_le_bytes().to_vec()),
        _ => None,
    }
}

pub(crate) fn serialization_prelude_candidates(sample: &Sample, replay: Option<&RiscvReplayConfig>) -> Vec<Vec<u8>> {
    let priv_str = sample
        .pre_registers
        .get("cur_privilege")
        .and_then(|v| v.as_str().or_else(|| v.get("enum").and_then(Value::as_str)));
    let is_machine = matches!(priv_str, Some("Machine"));
    let mstatus = sample.pre_registers.get("mstatus").and_then(parse_register_u64).unwrap_or(1 << 20);
    let is_supervisor_no_tvm = matches!(priv_str, Some("Supervisor")) && (mstatus & (1 << 20)) == 0;
    let paging_supported = replay.is_some_and(|cfg| cfg.paging.is_some());
    let zifencei_supported = replay.map_or(true, |cfg| cfg.zifencei);

    let mut choices = vec![0x0330_000fu32.to_le_bytes().to_vec()]; // fence rw, rw
    if zifencei_supported {
        choices.push(0x0000_100fu32.to_le_bytes().to_vec()); // fence.i
    }
    if paging_supported && (is_machine || is_supervisor_no_tvm) {
        choices.push(0x1200_0073u32.to_le_bytes().to_vec()); // sfence.vma x0, x0
    }
    choices
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RiscvPreludeKind {
    Barrier,
    PureZeroInt { needs_m: bool, needs_rv64: bool },
    PureZeroFpToInt { needs_d: bool, needs_rv64: bool },
}

fn classify_riscv_prelude_word(word: u32) -> Option<RiscvPreludeKind> {
    let is_fence_i = word == 0x0000_100f;
    // fence pred, succ (fm=0, rs1=0, funct3=0, rd=0, opcode=0x0f)
    let is_fence = (word & 0xf00f_ffff) == 0x0000_000f;
    let is_sfence_vma = word == 0x1200_0073;
    if is_fence_i || is_fence || is_sfence_vma {
        return Some(RiscvPreludeKind::Barrier);
    }

    let opcode = word & 0x7f;
    let rd = (word >> 7) & 0x1f;
    let funct3 = (word >> 12) & 0x7;
    let rs2 = (word >> 20) & 0x1f;
    let funct7 = (word >> 25) & 0x7f;
    let funct6 = (word >> 26) & 0x3f;
    // 非屏障前导必须写入 x0，确保不改变任何软件可见通用寄存器。
    if rd != 0 {
        return None;
    }

    match opcode {
        // LUI / AUIPC x0, imm
        0x37 | 0x17 => Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false }),
        // OP-IMM (rd=x0)
        0x13 => match funct3 {
            0x1 => {
                // SLLI: RV32 requires funct7==0, RV64 allows funct6==0
                if funct7 == 0x00 {
                    Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false })
                } else if funct6 == 0x00 {
                    Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true })
                } else {
                    None
                }
            }
            0x5 => {
                // SRLI / SRAI
                if funct7 == 0x00 || funct7 == 0x20 {
                    Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false })
                } else if funct6 == 0x00 || funct6 == 0x10 {
                    Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true })
                } else {
                    None
                }
            }
            _ => Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false }),
        },
        // OP (rd=x0): 基础整数 ALU 或 M 扩展（RISC-V div/rem 不触发异常）
        0x33 => match funct7 {
            0x00 => Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false }),
            0x20 if funct3 == 0x0 || funct3 == 0x5 => {
                Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: false })
            }
            0x01 => Some(RiscvPreludeKind::PureZeroInt { needs_m: true, needs_rv64: false }),
            _ => None,
        },
        // OP-IMM-32 (rd=x0, RV64)
        0x1b => match funct3 {
            0x0 => Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true }),
            0x1 if funct7 == 0x00 => Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true }),
            0x5 if funct7 == 0x00 || funct7 == 0x20 => {
                Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true })
            }
            _ => None,
        },
        // OP-32 (rd=x0, RV64)
        0x3b => match funct7 {
            0x00 if matches!(funct3, 0x0 | 0x1 | 0x5) => {
                Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true })
            }
            0x20 if funct3 == 0x0 || funct3 == 0x5 => {
                Some(RiscvPreludeKind::PureZeroInt { needs_m: false, needs_rv64: true })
            }
            0x01 if matches!(funct3, 0x0 | 0x4 | 0x5 | 0x6 | 0x7) => {
                Some(RiscvPreludeKind::PureZeroInt { needs_m: true, needs_rv64: true })
            }
            _ => None,
        },
        // OP-FP: fmv.x.w / fclass.s / fmv.x.d / fclass.d (rd=x0, rs2=0, 不置 fflags)
        0x53 if rs2 == 0 => match (funct7, funct3) {
            (0x70, 0x0 | 0x1) => Some(RiscvPreludeKind::PureZeroFpToInt { needs_d: false, needs_rv64: false }),
            (0x71, 0x0) => Some(RiscvPreludeKind::PureZeroFpToInt { needs_d: true, needs_rv64: true }),
            (0x71, 0x1) => Some(RiscvPreludeKind::PureZeroFpToInt { needs_d: true, needs_rv64: false }),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn transparent_prelude_candidates(
    sample: &Sample,
    xlen: usize,
    replay: Option<&RiscvReplayConfig>,
    max_len: usize,
) -> Vec<Vec<u8>> {
    if max_len == 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    let target_word = sample.pre_registers.get("$encoding").and_then(parse_register_u64).unwrap_or(0) as u32;
    let target_is_32bit = (target_word & 3) == 3;
    let target_opcode = if target_is_32bit { target_word & 0x7f } else { 0 };
    let target_funct3 = (target_word >> 12) & 0x7;
    // 严格与平台 replay 能力（csr_init.misa / writable_misa_mask / mstatus_clear_mask）取交集，
    // 避免在不支持 M/F/D 的平台产出非法指令，同时覆盖样本未显式读 misa 的常规整数路径。
    let misa = shadow_misa(sample, replay);
    let has_m = (misa & misa_extension(b'M')) != 0;
    let has_f = (misa & misa_extension(b'F')) != 0;
    let has_d = has_f && (misa & misa_extension(b'D')) != 0;
    let mstatus = sample.pre_registers.get("mstatus").and_then(parse_register_u64).unwrap_or(0)
        & !replay.map_or(0, |cfg| cfg.mstatus_clear_mask);
    let fs_on = ((mstatus >> 13) & 3) != 0;

    let push_word = |buf: &mut Vec<Vec<u8>>, word: u32| {
        let bytes = word.to_le_bytes().to_vec();
        if !buf.contains(&bytes) {
            buf.push(bytes);
        }
    };

    // 1. 与目标指令语义相近、但对 prestate 严格无副作用的结构争用指令（优先放置）
    match target_opcode {
        // 浮点算术/访存/转换（0x07/0x27 仅 funct3 in 1..=3 为浮点访存，排除 RVV 向量访存）：
        // fclass/fmv.x.* 写 x0 且不修改 fflags，进入浮点流水线制造争用。
        0x53 | 0x43 | 0x47 | 0x4b | 0x4f if fs_on && has_f => {
            push_word(&mut out, 0xe000_1053); // fclass.s x0, f0
            push_word(&mut out, 0xe000_0053); // fmv.x.w x0, f0
            if has_d {
                push_word(&mut out, 0xe200_1053); // fclass.d x0, f0
                if xlen == 64 {
                    push_word(&mut out, 0xe200_0053); // fmv.x.d x0, f0
                }
            }
        }
        0x07 | 0x27 if matches!(target_funct3, 1..=3) && fs_on && has_f => {
            push_word(&mut out, 0xe000_1053); // fclass.s x0, f0
            push_word(&mut out, 0xe000_0053); // fmv.x.w x0, f0
            if has_d {
                push_word(&mut out, 0xe200_1053); // fclass.d x0, f0
                if xlen == 64 {
                    push_word(&mut out, 0xe200_0053); // fmv.x.d x0, f0
                }
            }
        }
        // 整数寄存器算术 / 乘除
        0x33 | 0x3b => {
            if has_m {
                push_word(&mut out, 0x0220_8033); // mul x0, x1, x2
                push_word(&mut out, 0x0220_c033); // div x0, x1, x2 (never traps)
            }
            push_word(&mut out, 0x0020_8033); // add x0, x1, x2
            push_word(&mut out, 0x4020_8033); // sub x0, x1, x2
            if xlen == 64 {
                push_word(&mut out, 0x0020_803b); // addw x0, x1, x2
            }
        }
        // 立即数算术 / 移位 / 上高位立即数
        0x13 | 0x1b | 0x37 | 0x17 => {
            push_word(&mut out, 0x0010_8013); // addi x0, x1, 1
            push_word(&mut out, 0x0010_9013); // slli x0, x1, 1
            push_word(&mut out, 0x0000_0017); // auipc x0, 0
            push_word(&mut out, 0x0000_0037); // lui x0, 0
        }
        _ => {}
    }

    // 2. 通用无副作用纯 x0 整数前导指令（为前端与发射队列施加背景压力）
    push_word(&mut out, 0x0000_0013); // addi x0, x0, 0 (nop)
    push_word(&mut out, 0x0020_8033); // add x0, x1, x2
    push_word(&mut out, 0x0010_c013); // xori x0, x1, 1
    push_word(&mut out, 0x0000_0017); // auipc x0, 0
    if has_m {
        push_word(&mut out, 0x0220_8033); // mul x0, x1, x2
    }

    // 3. 合法序列化屏障候选
    for barrier in serialization_prelude_candidates(sample, replay) {
        if !out.contains(&barrier) {
            out.push(barrier);
        }
    }
    out
}

pub(crate) fn validate_riscv_prelude_instructions(seq: &[Vec<u8>]) -> Result<(), String> {
    for insn in seq {
        if insn.len() != 4 {
            return Err("前导指令必须为 4 字节架构透明指令".into());
        }
        let word = u32::from_le_bytes([insn[0], insn[1], insn[2], insn[3]]);
        if classify_riscv_prelude_word(word).is_none() {
            return Err(format!("前导指令 0x{word:08x} 非架构透明前导（屏障或无副作用 x0 指令），禁止进入认证或回放"));
        }
    }
    Ok(())
}

pub(crate) fn validate_riscv_prelude_with_state(
    sample: &Sample,
    seq: &[Vec<u8>],
    xlen: usize,
    replay: Option<&RiscvReplayConfig>,
    parsed_mstatus: Option<u64>,
) -> Result<(), String> {
    validate_riscv_prelude_instructions(seq)?;
    let zifencei = replay.is_none_or(|p| p.zifencei);
    let paging_enabled = replay.is_none_or(|p| p.paging.is_some());
    let cur_priv = sample.pre_registers.get("cur_privilege").and_then(|v| super::sample::privilege(v).ok());
    let misa = shadow_misa(sample, replay);
    let mstatus_clear_mask = replay.map_or(0, |cfg| cfg.mstatus_clear_mask);
    let resolve_mstatus = || -> Result<u64, String> {
        match parsed_mstatus {
            Some(status) => Ok(status),
            None => {
                let raw = sample
                    .pre_registers
                    .get("mstatus")
                    .ok_or_else(|| "检查前导指令权限/扩展状态时缺少 mstatus".to_owned())?;
                super::sample::csr_value(raw).map_err(|e| format!("检查前导指令权限/扩展状态时解析 mstatus 失败：{e}"))
            }
        }
    };
    for insn in seq {
        let word = u32::from_le_bytes([insn[0], insn[1], insn[2], insn[3]]);
        match classify_riscv_prelude_word(word) {
            Some(RiscvPreludeKind::Barrier) => {
                if word == 0x0000_100f && !zifencei {
                    return Err("当前平台未启用 Zifencei 扩展，禁止使用 fence.i 前导".into());
                }
                if word == 0x1200_0073 {
                    let priv_ok = match cur_priv {
                        Some(crate::isarch::isa::Privilege::Machine) => true,
                        Some(crate::isarch::isa::Privilege::Supervisor) => (resolve_mstatus()? & (1 << 20)) == 0,
                        Some(crate::isarch::isa::Privilege::User) | None => false,
                    };
                    if !paging_enabled || !priv_ok {
                        return Err("当前特权级或分页扩展配置下不允许 sfence.vma 前导".into());
                    }
                }
            }
            Some(RiscvPreludeKind::PureZeroInt { needs_m, needs_rv64 }) => {
                if needs_rv64 && xlen != 64 {
                    return Err(format!("前导指令 0x{word:08x} 仅支持 RV64"));
                }
                if needs_m && (misa & misa_extension(b'M')) == 0 {
                    return Err(format!("当前未启用 M 扩展，禁止使用前导指令 0x{word:08x}"));
                }
            }
            Some(RiscvPreludeKind::PureZeroFpToInt { needs_d, needs_rv64 }) => {
                if needs_rv64 && xlen != 64 {
                    return Err(format!("前导指令 0x{word:08x} 仅支持 RV64"));
                }
                let effective_mstatus = resolve_mstatus()? & !mstatus_clear_mask;
                let fs_on = (effective_mstatus >> 13) & 3 != 0;
                if !fs_on {
                    return Err(format!("mstatus.FS 为 Off，禁止使用浮点前导指令 0x{word:08x}"));
                }
                let has_f = (misa & misa_extension(b'F')) != 0;
                let has_d = has_f && (misa & misa_extension(b'D')) != 0;
                if !has_f || (needs_d && !has_d) {
                    return Err(format!("当前未启用对应浮点扩展，禁止使用前导指令 0x{word:08x}"));
                }
            }
            None => return Err(format!("前导指令 0x{word:08x} 非架构透明前导")),
        }
    }
    Ok(())
}

#[cfg(feature = "fuzz-drvfuzz")]
fn active_satp_va_bits(sample: &Sample, xlen: usize) -> Option<usize> {
    if xlen != 64 {
        return None;
    }
    let pre = &sample.pre_registers;
    if let Some(priv_val) = pre.get("cur_privilege") {
        let cur_priv = super::sample::privilege(priv_val).ok()?;
        let status = pre
            .get("mstatus")
            .and_then(|v| {
                super::sample::bits(&v["struct"]["bits"], 64).ok().or_else(|| super::sample::bits(v, 64).ok())
            })
            .unwrap_or(0);
        if super::sample::effective_data_privilege(cur_priv, status) == crate::isarch::isa::Privilege::Machine {
            return None;
        }
    }
    let satp = pre.get("satp").and_then(|v| super::sample::bits(v, 64).ok())?;
    let levels = match satp >> 60 {
        0 => return None, // Bare
        8 => 3,           // Sv39
        9 => 4,           // Sv48
        10 => 5,          // Sv57
        _ => return None,
    };
    Some(12 + 9 * levels)
}

#[cfg(feature = "fuzz-drvfuzz")]
fn drvfuzz_memory_profile(sample: &Sample, replay: Option<&RiscvReplayConfig>, xlen: usize) -> DrvFuzzMemoryProfile {
    let ram = replay.and_then(|cfg| cfg.regions.iter().find(|r| r.attributes.readable && r.attributes.writable));
    let (ram_base, ram_size) = ram.map_or((0x8000_0000u64, 0x0800_0000u64), |r| (r.base, r.size));
    let ram_end_word = ram_base.saturating_add(ram_size).saturating_sub(8);
    let ram_edges = vec![
        ram_base,
        ram_base.saturating_add(0x0fff),
        ram_base.saturating_add(0x1ff8),
        ram_base.saturating_add(0x3ff8),
        ram_end_word,
    ];
    let non_canonical_addrs = match active_satp_va_bits(sample, xlen) {
        Some(39) => vec![0x0000_0040_0000_0000, 0x0000_8000_0000_0000, 0xffff_ffbf_ffff_fff8],
        Some(48) => vec![0x0000_8000_0000_0000, 0x7fff_ffff_ffff_fff8, 0xffff_7fff_ffff_fff8],
        Some(57) => vec![0x0100_0000_0000_0000, 0x7fff_ffff_ffff_fff8, 0xfeff_ffff_ffff_fff8],
        _ => Vec::new(),
    };
    DrvFuzzMemoryProfile { ram_base, default_anchor: ram_base.saturating_add(0x1000), ram_edges, non_canonical_addrs }
}

#[cfg(feature = "fuzz-drvfuzz")]
fn is_drvfuzz_memory_edge(addr: u64, replay: Option<&RiscvReplayConfig>) -> bool {
    let ram_base = replay
        .and_then(|cfg| cfg.regions.iter().find(|r| r.attributes.readable && r.attributes.writable))
        .map_or(0x8000_0000u64, |r| r.base);
    addr == ram_base || (addr & 0xfff) == 0 || (addr & 0xfff) >= 0xff8
}

#[cfg(feature = "fuzz-drvfuzz")]
fn is_drvfuzz_non_canonical_addr(sample: &Sample, addr: u64, xlen: usize) -> bool {
    active_satp_va_bits(sample, xlen).is_some_and(|va_bits| !super::sample::is_canonical(addr, va_bits))
}

#[cfg(feature = "fuzz-drvfuzz")]
fn sign_extend(val: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((val as i64) << shift) >> shift
}

#[cfg(feature = "fuzz-drvfuzz")]
fn reg_name(idx: u8) -> Option<String> {
    (idx != 0).then(|| format!("x{idx}"))
}

#[cfg(feature = "fuzz-drvfuzz")]
pub(crate) fn decode_rv32_drvfuzz(word: u32) -> DecodedFuzzInsn {
    let opcode = word & 0x7f;
    let funct3 = (word >> 12) & 0x7;
    let rs1 = ((word >> 15) & 0x1f) as u8;
    let rs2 = ((word >> 20) & 0x1f) as u8;
    let funct7 = (word >> 25) & 0x7f;

    match opcode {
        // LOAD
        0x03 => {
            let width = match funct3 & 0x3 {
                0 => 1,
                1 => 2,
                2 => 4,
                _ => 8,
            };
            let imm = sign_extend((word >> 20) & 0xfff, 12);
            DecodedFuzzInsn {
                class: FuzzInsnClass::MemoryLoad,
                rs1: reg_name(rs1),
                rs2: None,
                mem_width: Some(width),
                mem_imm: imm,
                is_word_op: false,
            }
        }
        // LOAD-FP
        0x07 => {
            let width = match funct3 {
                1 => 2,
                2 => 4,
                3 => 8,
                _ => 4,
            };
            let imm = sign_extend((word >> 20) & 0xfff, 12);
            DecodedFuzzInsn {
                class: FuzzInsnClass::FloatMem,
                rs1: reg_name(rs1),
                rs2: None,
                mem_width: Some(width),
                mem_imm: imm,
                is_word_op: false,
            }
        }
        // MISC-MEM (FENCE / FENCE.I)
        0x0f => DecodedFuzzInsn {
            class: FuzzInsnClass::Fence,
            rs1: None,
            rs2: None,
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
        // OP-IMM / OP-IMM-32
        0x13 | 0x1b => {
            let class = match funct3 {
                0x1 | 0x5 => FuzzInsnClass::IntShift,
                0x2 | 0x3 => FuzzInsnClass::IntCompare,
                _ => FuzzInsnClass::IntArith,
            };
            DecodedFuzzInsn {
                class,
                rs1: reg_name(rs1),
                rs2: None,
                mem_width: None,
                mem_imm: 0,
                is_word_op: opcode == 0x1b,
            }
        }
        // STORE
        0x23 => {
            let width = match funct3 & 0x3 {
                0 => 1,
                1 => 2,
                2 => 4,
                _ => 8,
            };
            let imm_raw = (((word >> 25) & 0x7f) << 5) | ((word >> 7) & 0x1f);
            let imm = sign_extend(imm_raw, 12);
            DecodedFuzzInsn {
                class: FuzzInsnClass::MemoryStore,
                rs1: reg_name(rs1),
                rs2: reg_name(rs2),
                mem_width: Some(width),
                mem_imm: imm,
                is_word_op: false,
            }
        }
        // STORE-FP
        0x27 => {
            let width = match funct3 {
                1 => 2,
                2 => 4,
                3 => 8,
                _ => 4,
            };
            let imm_raw = (((word >> 25) & 0x7f) << 5) | ((word >> 7) & 0x1f);
            let imm = sign_extend(imm_raw, 12);
            DecodedFuzzInsn {
                class: FuzzInsnClass::FloatMem,
                rs1: reg_name(rs1),
                rs2: Some(format!("f{rs2}")),
                mem_width: Some(width),
                mem_imm: imm,
                is_word_op: false,
            }
        }
        // AMO
        0x2f => {
            let width = if funct3 == 3 { 8 } else { 4 };
            DecodedFuzzInsn {
                class: FuzzInsnClass::Atomic,
                rs1: reg_name(rs1),
                rs2: reg_name(rs2),
                mem_width: Some(width),
                mem_imm: 0,
                is_word_op: funct3 == 2,
            }
        }
        // OP / OP-32
        0x33 | 0x3b => {
            let class = if funct7 == 0x01 {
                if funct3 < 4 {
                    FuzzInsnClass::IntMul
                } else {
                    FuzzInsnClass::IntDivRem
                }
            } else {
                match funct3 {
                    0x1 | 0x5 => FuzzInsnClass::IntShift,
                    0x2 | 0x3 => FuzzInsnClass::IntCompare,
                    _ => FuzzInsnClass::IntArith,
                }
            };
            DecodedFuzzInsn {
                class,
                rs1: reg_name(rs1),
                rs2: reg_name(rs2),
                mem_width: None,
                mem_imm: 0,
                is_word_op: opcode == 0x3b,
            }
        }
        // OP-FP & FMA
        0x43 | 0x47 | 0x4b | 0x4f | 0x53 => DecodedFuzzInsn {
            class: FuzzInsnClass::FloatOp,
            rs1: Some(format!("f{rs1}")),
            rs2: Some(format!("f{rs2}")),
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
        // BRANCH
        0x63 => DecodedFuzzInsn {
            class: FuzzInsnClass::BranchJump,
            rs1: reg_name(rs1),
            rs2: reg_name(rs2),
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
        // JALR / JAL
        0x67 | 0x6f => DecodedFuzzInsn {
            class: FuzzInsnClass::BranchJump,
            rs1: (opcode == 0x67).then(|| reg_name(rs1)).flatten(),
            rs2: None,
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
        // SYSTEM
        0x73 => {
            let class =
                if funct3 == 0 && (word >> 25) == 0x09 { FuzzInsnClass::Fence } else { FuzzInsnClass::CsrSystem };
            DecodedFuzzInsn {
                class,
                rs1: (funct3 != 0).then(|| reg_name(rs1)).flatten(),
                rs2: None,
                mem_width: None,
                mem_imm: 0,
                is_word_op: false,
            }
        }
        // LUI / AUIPC
        0x17 | 0x37 => DecodedFuzzInsn {
            class: FuzzInsnClass::IntArith,
            rs1: None,
            rs2: None,
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
        _ => DecodedFuzzInsn {
            class: FuzzInsnClass::Other,
            rs1: None,
            rs2: None,
            mem_width: None,
            mem_imm: 0,
            is_word_op: false,
        },
    }
}

#[cfg(feature = "fuzz-drvfuzz")]
pub(crate) fn classify_riscv_clause(clause_id: &str) -> FuzzInsnClass {
    let upper = clause_id.trim_start_matches('z').to_ascii_uppercase();
    // 优先匹配分支/跳转，避免 C_JALR 因含 "LR" 被误归入 Atomic。
    if upper.contains("BTYPE") || upper.contains("BRANCH") || upper.contains("JAL") || upper == "C_JR" || upper == "C_J"
    {
        FuzzInsnClass::BranchJump
    } else if upper.contains("FLOAD") || upper.contains("FSTORE") {
        FuzzInsnClass::FloatMem
    } else if upper.starts_with('F') && !upper.contains("FENCE") {
        FuzzInsnClass::FloatOp
    } else if upper.contains("FENCE") {
        FuzzInsnClass::Fence
    } else if upper.contains("LOAD") {
        FuzzInsnClass::MemoryLoad
    } else if upper.contains("STORE") {
        FuzzInsnClass::MemoryStore
    } else if upper.contains("AMO")
        || upper == "LOADRES"
        || upper == "STORECON"
        || upper.starts_with("LR_")
        || upper.starts_with("SC_")
    {
        FuzzInsnClass::Atomic
    } else if upper.contains("DIV") || upper.contains("REM") {
        FuzzInsnClass::IntDivRem
    } else if upper.contains("MUL") {
        FuzzInsnClass::IntMul
    } else if upper.contains("SHIFT") || upper.contains("SLL") || upper.contains("SRL") || upper.contains("SRA") {
        FuzzInsnClass::IntShift
    } else if upper.contains("SLT") {
        FuzzInsnClass::IntCompare
    } else if upper.contains("RTYPE") || upper.contains("ITYPE") || upper.contains("ADD") || upper.contains("SUB") {
        FuzzInsnClass::IntArith
    } else if upper.contains("CSR") || upper.contains("ECALL") || upper.contains("EBREAK") || upper.contains("RET") {
        FuzzInsnClass::CsrSystem
    } else {
        FuzzInsnClass::Other
    }
}

#[cfg(feature = "fuzz-drvfuzz")]
pub(crate) fn decode_drvfuzz_sample(sample: &Sample) -> DecodedFuzzInsn {
    if let Some(bits) = sample.pre_registers.get("$encoding").and_then(parse_register_u64) {
        let is_32 = sample
            .pre_registers
            .get("$encoding")
            .and_then(|v| v.get("bits").and_then(Value::as_str))
            .is_some_and(|s| s.len() == 32);
        if is_32 && (bits & 0x3) == 0x3 {
            let decoded = decode_rv32_drvfuzz(bits as u32);
            if decoded.class != FuzzInsnClass::Other {
                return decoded;
            }
        }
    }
    let class = classify_riscv_clause(&sample.clause_id);
    let is_mem = matches!(
        class,
        FuzzInsnClass::MemoryLoad | FuzzInsnClass::MemoryStore | FuzzInsnClass::Atomic | FuzzInsnClass::FloatMem
    );
    DecodedFuzzInsn { class, rs1: None, rs2: None, mem_width: is_mem.then_some(8), mem_imm: 0, is_word_op: false }
}

#[cfg(feature = "fuzz-drvfuzz")]
pub(crate) fn classify_raw_bytes(bytes: &[u8]) -> FuzzInsnClass {
    if bytes.len() >= 4 {
        let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        if (word & 0x3) == 0x3 {
            return decode_rv32_drvfuzz(word).class;
        }
    }
    FuzzInsnClass::Other
}

// SimFuzz RISC-V 32-bit decoder and non-CTI templates.
#[cfg(feature = "fuzz-simfuzz")]
const FMT_R: u8 = 0;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_I: u8 = 1;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_S: u8 = 2;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_B: u8 = 3;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_U: u8 = 4;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_J: u8 = 5;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_R4: u8 = 6;
#[cfg(feature = "fuzz-simfuzz")]
const FMT_OTHER: u8 = 7;

#[cfg(feature = "fuzz-simfuzz")]
fn format_field_mask(fmt: u8) -> u8 {
    match fmt {
        FMT_R => 0b01_1111,
        FMT_I => 0b10_0111,
        FMT_S => 0b10_1110,
        FMT_B => 0b10_1110,
        FMT_U => 0b10_0001,
        FMT_J => 0b10_0001,
        FMT_R4 => 0b01_1111,
        _ => 0,
    }
}

#[cfg(feature = "fuzz-simfuzz")]
pub(crate) fn is_riscv_cti(word: u32) -> bool {
    let opcode = (word & 0x7f) as u8;
    matches!(opcode, 0x63 | 0x67 | 0x6f | 0x73)
}

#[cfg(feature = "fuzz-simfuzz")]
fn extract_imm20(word: u32, fmt: u8) -> u32 {
    match fmt {
        FMT_I => (word >> 20) & 0xfff,
        FMT_S => (((word >> 25) & 0x7f) << 5) | ((word >> 7) & 0x1f),
        FMT_B => {
            let b12 = (word >> 31) & 1;
            let b10_5 = (word >> 25) & 0x3f;
            let b4_1 = (word >> 8) & 0xf;
            let b11 = (word >> 7) & 1;
            (b12 << 11) | (b11 << 10) | (b10_5 << 4) | b4_1
        }
        FMT_U => (word >> 12) & 0x000f_ffff,
        FMT_J => {
            let b20 = (word >> 31) & 1;
            let b10_1 = (word >> 21) & 0x3ff;
            let b11 = (word >> 20) & 1;
            let b19_12 = (word >> 12) & 0xff;
            (b20 << 19) | (b19_12 << 11) | (b11 << 10) | b10_1
        }
        _ => 0,
    }
}

#[cfg(feature = "fuzz-simfuzz")]
pub(crate) fn decode_simfuzz_rv32(word: u32) -> DecodedSimInsn {
    let opcode = (word & 0x7f) as u8;
    let rd = ((word >> 7) & 0x1f) as u8;
    let funct3 = ((word >> 12) & 0x7) as u8;
    let rs1 = ((word >> 15) & 0x1f) as u8;
    let rs2 = ((word >> 20) & 0x1f) as u8;
    let funct7 = ((word >> 25) & 0x7f) as u8;

    let (format_id, category_id, unit_id, sub_op_id, is_word_or_single) = match opcode {
        0x33 | 0x3b => {
            let is_w = opcode == 0x3b;
            if funct7 == 0x01 {
                let sub = if funct3 < 4 { 5 } else { 6 };
                (FMT_R, 1, 2, sub, is_w)
            } else {
                let sub = match funct3 {
                    0 => 1,
                    1 | 5 => 2,
                    2 | 3 => 3,
                    _ => 4,
                };
                (FMT_R, 1, 1, sub, is_w)
            }
        }
        0x13 | 0x1b => {
            let is_w = opcode == 0x1b;
            let sub = match funct3 {
                0 => 1,
                1 | 5 => 2,
                2 | 3 => 3,
                _ => 4,
            };
            (FMT_I, 1, 1, sub, is_w)
        }
        0x37 | 0x17 => (FMT_U, 1, 1, 7, false),
        0x03 => (FMT_I, 2, 3, 8, (funct3 & 0x3) < 3),
        0x23 => (FMT_S, 2, 3, 9, (funct3 & 0x3) < 3),
        0x2f => (FMT_R, 2, 3, 10, funct3 == 2),
        0x07 => (FMT_I, 2, 3, 11, funct3 == 2),
        0x27 => (FMT_S, 2, 3, 12, funct3 == 2),
        0x43 | 0x47 | 0x4b | 0x4f => (FMT_R4, 3, 4, 14, ((word >> 25) & 0x3) == 0),
        0x53 => {
            let sub = match funct7 >> 2 {
                0x00..=0x03 | 0x0b => 13,
                _ => 15,
            };
            (FMT_R, 3, 4, sub, (funct7 & 0x3) == 0)
        }
        0x63 => (FMT_B, 4, 5, 16, false),
        0x67 => (FMT_I, 4, 5, 17, false),
        0x6f => (FMT_J, 4, 5, 17, false),
        0x0f => (FMT_I, 5, 6, 18, funct3 == 1),
        0x73 => (FMT_I, 5, 7, if funct3 == 0 { 20 } else { 19 }, funct3 >= 4),
        _ => (FMT_OTHER, 0, 0, 0, false),
    };

    DecodedSimInsn {
        raw: u64::from(word),
        opcode,
        format_id,
        format_field_mask: format_field_mask(format_id),
        category_id,
        unit_id,
        sub_op_id,
        is_word_or_single,
        is_cti: is_riscv_cti(word),
        fields: vec![
            SimInsnField { value: u64::from(funct3), bits: 3, weight_milli: 200 },
            SimInsnField { value: u64::from(funct7), bits: 7, weight_milli: 200 },
            SimInsnField { value: u64::from(rd), bits: 5, weight_milli: 150 },
            SimInsnField { value: u64::from(rs1), bits: 5, weight_milli: 150 },
            SimInsnField { value: u64::from(rs2), bits: 5, weight_milli: 150 },
            SimInsnField { value: u64::from(extract_imm20(word, format_id)), bits: 20, weight_milli: 150 },
        ],
    }
}

#[cfg(feature = "fuzz-simfuzz")]
const NON_CTI_TEMPLATES: &[(u8, u8, u8, u8)] = &[
    (0x33, 0, 0x00, FMT_R),
    (0x33, 0, 0x20, FMT_R),
    (0x33, 1, 0x00, FMT_R),
    (0x33, 2, 0x00, FMT_R),
    (0x33, 4, 0x00, FMT_R),
    (0x33, 5, 0x20, FMT_R),
    (0x33, 6, 0x00, FMT_R),
    (0x33, 7, 0x00, FMT_R),
    (0x3b, 0, 0x00, FMT_R),
    (0x3b, 0, 0x20, FMT_R),
    (0x3b, 1, 0x00, FMT_R),
    (0x3b, 5, 0x20, FMT_R),
    (0x33, 0, 0x01, FMT_R),
    (0x33, 1, 0x01, FMT_R),
    (0x33, 4, 0x01, FMT_R),
    (0x33, 6, 0x01, FMT_R),
    (0x3b, 0, 0x01, FMT_R),
    (0x3b, 4, 0x01, FMT_R),
    (0x13, 0, 0x00, FMT_I),
    (0x13, 2, 0x00, FMT_I),
    (0x13, 4, 0x00, FMT_I),
    (0x13, 6, 0x00, FMT_I),
    (0x13, 7, 0x00, FMT_I),
    (0x1b, 0, 0x00, FMT_I),
    (0x37, 0, 0x00, FMT_U),
    (0x17, 0, 0x00, FMT_U),
    (0x03, 0, 0x00, FMT_I),
    (0x03, 2, 0x00, FMT_I),
    (0x03, 3, 0x00, FMT_I),
    (0x03, 6, 0x00, FMT_I),
    (0x23, 0, 0x00, FMT_S),
    (0x23, 2, 0x00, FMT_S),
    (0x23, 3, 0x00, FMT_S),
    (0x2f, 2, 0x00, FMT_R),
    (0x2f, 3, 0x00, FMT_R),
    (0x2f, 3, 0x04, FMT_R),
    (0x07, 2, 0x00, FMT_I),
    (0x07, 3, 0x00, FMT_I),
    (0x27, 2, 0x00, FMT_S),
    (0x27, 3, 0x00, FMT_S),
    (0x53, 0, 0x00, FMT_R),
    (0x53, 0, 0x01, FMT_R),
    (0x53, 0, 0x09, FMT_R),
    (0x53, 0, 0x0d, FMT_R),
    (0x0f, 0, 0x00, FMT_I),
];

#[cfg(feature = "fuzz-simfuzz")]
fn synthesize_non_cti_from_rng(rng_a: u64, rng_b: u64, rng_c: u64) -> u32 {
    let idx = (rng_a as usize) % NON_CTI_TEMPLATES.len();
    let (opcode, funct3, funct7, fmt) = NON_CTI_TEMPLATES[idx];
    let rd = (((rng_b & 0xffff) % 31) + 1) as u32;
    let rs1 = (((rng_b >> 16) & 0xffff) % 32) as u32;
    let rs2 = (((rng_b >> 32) & 0xffff) % 32) as u32;
    let imm = rng_c as u32;
    match fmt {
        FMT_R => {
            ((funct7 as u32) << 25) | (rs2 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (rd << 7) | (opcode as u32)
        }
        FMT_I => {
            let imm12 = if opcode == 0x0f { 0x0ff } else { imm & 0xfff };
            (imm12 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (rd << 7) | (opcode as u32)
        }
        FMT_S => {
            let imm12 = imm & 0xfff;
            let hi = (imm12 >> 5) & 0x7f;
            let lo = imm12 & 0x1f;
            (hi << 25) | (rs2 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (lo << 7) | (opcode as u32)
        }
        FMT_U => (imm & 0xffff_f000) | (rd << 7) | (opcode as u32),
        _ => ((funct7 as u32) << 25) | (rs2 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (rd << 7) | 0x33,
    }
}

#[cfg(feature = "fuzz-simfuzz")]
pub(crate) fn mutate_simfuzz_rv32(word: u32, rng_a: u64, rng_b: u64, rng_c: u64) -> u32 {
    if is_riscv_cti(word) {
        return word;
    }
    let choice = rng_a % 10;
    let candidate = if choice < 6 {
        synthesize_non_cti_from_rng(rng_a.rotate_right(7), rng_b, rng_c)
    } else if choice < 8 {
        let decoded = decode_simfuzz_rv32(word);
        let flip_mask = match decoded.format_id {
            FMT_R => {
                let rd = (((rng_b & 0xffff) % 31) + 1) as u32;
                let rs1 = (((rng_b >> 16) & 0xffff) % 32) as u32;
                let rs2 = (((rng_b >> 32) & 0xffff) % 32) as u32;
                let f3 = ((rng_b >> 48) % 8) as u32;
                return (word & 0xfe00_007f) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7);
            }
            FMT_I | FMT_S => 0xffff_f000 | (0x1f << 7),
            _ => 0xffff_ff80,
        };
        let rand_bits = rng_c as u32;
        (word & !flip_mask) | (rand_bits & flip_mask)
    } else {
        let rd = (((rng_b & 0xffff) % 31) + 1) as u32;
        let rs1 = (((rng_b >> 16) & 0xffff) % 32) as u32;
        let rs2 = (((rng_b >> 32) & 0xffff) % 32) as u32;
        (word & 0xfe00_707f) | (rs2 << 20) | (rs1 << 15) | (rd << 7)
    };
    if is_riscv_cti(candidate) || candidate == word {
        synthesize_non_cti_from_rng(rng_a.rotate_right(13), rng_b.rotate_right(11), rng_c)
    } else {
        candidate
    }
}

impl<const XLEN: usize> crate::isarch::isa::FuzzIsa for RiscvIsa<XLEN> {
    fn classify_register(&self, name: &str) -> Option<(RegBank, u8)> {
        classify_register(name)
    }

    fn zero_register_name(&self) -> Option<&'static str> {
        Some("x0")
    }

    fn zero_register_encoding(
        &self,
        bank: RegBank,
        field_width: u32,
        _domain: &BTreeMap<String, String>,
    ) -> Option<(&'static str, String)> {
        // 仅 5 位完整 GPR 编码域的 00000 对应 x0；3 位压缩寄存器域（rvc_rs1'/rvc_rs2'）的 000 对应 x8，绝不补 x0。
        (bank == RegBank::Gpr && field_width == 5).then(|| ("x0", "00000".to_owned()))
    }

    fn vector_register_group_max(&self) -> u8 {
        8
    }

    fn is_program_counter_register(&self, name: &str) -> bool {
        matches!(name, "PC" | "nextPC")
    }

    fn is_valid_shadow_encoding_width(&self, width: u32) -> bool {
        matches!(width, 16 | 32)
    }

    fn is_compressed_encoding_width(&self, width: u32) -> bool {
        width == 16
    }

    fn is_generically_mutable_register(&self, name: &str) -> bool {
        is_generically_mutable_register(name)
    }

    fn outcome_ctor_can_retire(&self, ctor: &str) -> bool {
        outcome_ctor_can_retire(ctor)
    }

    fn chain_entry_registers(&self) -> Option<(&'static str, &'static str)> {
        Some(("PC", "nextPC"))
    }

    fn chain_start_pc(&self, sample: &Sample) -> Option<u64> {
        chain_start_pc(sample, XLEN)
    }

    fn chain_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
        shadow_encoding_allowed(sample, bytes, XLEN, self.replay.as_deref())
    }

    fn restore_replay_inputs(&self, input: &Sample, judged: &mut Sample) {
        if let Some(config) = self.replay.as_deref() {
            super::replay::restore_inputs(config, input, judged);
        }
    }

    fn installation(&self) -> Option<&dyn super::super::Installation> {
        self.replay.as_deref().map(|platform| platform as &dyn super::super::Installation)
    }

    fn chain_installable(&self, sample: &Sample) -> bool {
        self.replay.as_ref().is_some_and(|config| super::sample::generate_case(sample, config, true).is_ok())
    }

    fn chain_memory_addr_allowed(&self, _sample: &Sample, addr: u64, payload_start: u64, payload_end: u64) -> bool {
        chain_memory_addr_allowed(addr, payload_start, payload_end, self.replay.as_deref())
    }

    fn memory_layout_constraint(&self) -> Option<MemoryLayoutConstraint> {
        let cfg = self.replay.as_deref()?;
        let allowed_ram_ranges: Vec<(u64, u64)> = cfg
            .regions
            .iter()
            .filter(|r| !r.forbidden && r.is_ram() && r.attributes.readable && r.attributes.writable && r.size > 0)
            .map(|r| (r.base, r.base.saturating_add(r.size)))
            .collect();
        let read_only_ranges: Vec<(u64, u64)> = cfg
            .regions
            .iter()
            .filter(|r| r.is_readable_memory() && !r.attributes.writable && r.size > 0)
            .map(|r| (r.base, r.base.saturating_add(r.size)))
            .collect();
        let mut excluded_ranges: Vec<(u64, u64)> = cfg
            .regions
            .iter()
            .filter(|r| r.forbidden && r.size > 0)
            .map(|r| (r.base, r.base.saturating_add(r.size)))
            .collect();
        let [res_start, res_end] = cfg.harness.reserved;
        if res_start < res_end {
            excluded_ranges.push((res_start, res_end));
        }
        if allowed_ram_ranges.is_empty() && read_only_ranges.is_empty() && excluded_ranges.is_empty() {
            return None;
        }
        Some(MemoryLayoutConstraint { allowed_ram_ranges, read_only_ranges, excluded_ranges })
    }

    fn shadow_bank_enablement(&self, sample: &Sample) -> (bool, bool, bool) {
        shadow_bank_enablement(sample, shadow_misa(sample, self.replay.as_deref()), self.replay.as_deref())
    }

    fn shadow_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
        shadow_encoding_allowed(sample, bytes, XLEN, self.replay.as_deref())
    }

    fn flush_slots_for_case(&self, case: &GeneratedCase) -> (bool, bool, bool) {
        flush_slots_for_case(case)
    }

    fn encoding_word_to_le_bytes(&self, word: u64, width: u32) -> Option<Vec<u8>> {
        encoding_word_to_le_bytes(word, width)
    }

    fn serialization_prelude_candidates(&self, sample: &Sample) -> Vec<Vec<u8>> {
        serialization_prelude_candidates(sample, self.replay.as_deref())
    }

    fn transparent_prelude_candidates(&self, sample: &Sample, max_len: usize) -> Vec<Vec<u8>> {
        transparent_prelude_candidates(sample, XLEN, self.replay.as_deref(), max_len)
    }

    fn validate_prelude(&self, sample: &Sample, prelude: &[Vec<u8>]) -> Result<(), String> {
        validate_riscv_prelude_with_state(sample, prelude, XLEN, self.replay.as_deref(), None)
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn decode_drvfuzz_insn(&self, sample: &Sample) -> DecodedFuzzInsn {
        decode_drvfuzz_sample(sample)
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn classify_raw_insn_bytes(&self, bytes: &[u8]) -> FuzzInsnClass {
        classify_raw_bytes(bytes)
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn drvfuzz_memory_profile(&self, sample: &Sample) -> DrvFuzzMemoryProfile {
        drvfuzz_memory_profile(sample, self.replay.as_deref(), XLEN)
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn is_drvfuzz_memory_edge(&self, addr: u64) -> bool {
        is_drvfuzz_memory_edge(addr, self.replay.as_deref())
    }

    #[cfg(feature = "fuzz-drvfuzz")]
    fn is_drvfuzz_non_canonical_addr(&self, sample: &Sample, addr: u64) -> bool {
        is_drvfuzz_non_canonical_addr(sample, addr, XLEN)
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn simfuzz_insn_width_bits(&self) -> Option<u32> {
        Some(32)
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn decode_simfuzz_word(&self, word: u64) -> Option<DecodedSimInsn> {
        u32::try_from(word).ok().map(decode_simfuzz_rv32)
    }

    #[cfg(feature = "fuzz-simfuzz")]
    fn mutate_simfuzz_word(&self, word: u64, rng_a: u64, rng_b: u64, rng_c: u64) -> u64 {
        u64::from(mutate_simfuzz_rv32(word as u32, rng_a, rng_b, rng_c))
    }
}

#[cfg(all(test, feature = "fuzz-drvfuzz"))]
mod tests {
    use super::*;
    use crate::isarch::isa::FuzzIsa;
    use serde_json::json;

    fn sample_with_satp(satp_mode: u64, priv_mode: &str) -> Sample {
        let satp = satp_mode << 60;
        serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "merge",
            "path_signature": 1,
            "class_id": 0,
            "truncated": false,
            "pre_registers": {
                "cur_privilege": {"enum": priv_mode},
                "mstatus": {"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}},
                "satp": {"bits": format!("{:064b}", satp)}
            },
            "post_registers": {},
            "isa_state": {},
            "pre_memory": [],
            "post_memory": [],
            "result": {"unit": true},
            "ret_val": "()"
        }))
        .unwrap()
    }

    #[test]
    fn drvfuzz_non_canonical_addr_respects_satp_mode() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let sv39_sample = sample_with_satp(8, "Supervisor");
        let sv48_sample = sample_with_satp(9, "Supervisor");
        let sv57_sample = sample_with_satp(10, "Supervisor");
        let bare_sample = sample_with_satp(0, "Supervisor");
        let machine_sample = sample_with_satp(8, "Machine");

        let sv39_non_canon = 0x0000_0040_0000_0000u64;
        assert!(isa.is_drvfuzz_non_canonical_addr(&sv39_sample, sv39_non_canon));
        assert!(!isa.is_drvfuzz_non_canonical_addr(&sv48_sample, sv39_non_canon));
        assert!(!isa.is_drvfuzz_non_canonical_addr(&sv57_sample, sv39_non_canon));
        assert!(!isa.is_drvfuzz_non_canonical_addr(&bare_sample, sv39_non_canon));
        assert!(!isa.is_drvfuzz_non_canonical_addr(&machine_sample, sv39_non_canon));

        assert!(isa.is_drvfuzz_non_canonical_addr(&sv48_sample, 0x0000_8000_0000_0000));
        assert!(!isa.is_drvfuzz_non_canonical_addr(&sv57_sample, 0x0000_8000_0000_0000));
        assert!(isa.is_drvfuzz_non_canonical_addr(&sv57_sample, 0x0100_0000_0000_0000));
    }
}

#[cfg(test)]
mod prelude_tvm_tests {
    use super::*;
    use crate::isarch::isa::FuzzIsa;
    use serde_json::json;

    fn supervisor_sample(mstatus: Option<Value>) -> Sample {
        let mut pre = serde_json::Map::new();
        pre.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
        if let Some(val) = mstatus {
            pre.insert("mstatus".into(), val);
        }
        serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "merge",
            "path_signature": 1,
            "class_id": 0,
            "truncated": false,
            "pre_registers": pre,
            "post_registers": {},
            "isa_state": {},
            "pre_memory": [],
            "post_memory": [],
            "result": {"unit": true},
            "ret_val": "()"
        }))
        .unwrap()
    }

    #[test]
    fn rv64_rejects_sfence_vma_prelude_with_32bit_tvm_or_missing_mstatus() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let sfence_vma = vec![0x1200_0073u32.to_le_bytes().to_vec()];

        // RV64 下提供 32 位且 TVM=1（bit 20）的 mstatus，必须被拒收而非因宽度不等于 64 视为 0 放行。
        let tvm_32bit = supervisor_sample(Some(json!({"struct": {"bits": {"bits": format!("{:032b}", 1u32 << 20)}}})));
        assert!(isa.validate_prelude(&tvm_32bit, &sfence_vma).is_err());

        // 缺少或不可解析的 mstatus 在需要检查 TVM 时必须返回错误。
        let missing = supervisor_sample(None);
        assert!(isa.validate_prelude(&missing, &sfence_vma).is_err());
        let malformed = supervisor_sample(Some(json!({"bits": "not-bits"})));
        assert!(isa.validate_prelude(&malformed, &sfence_vma).is_err());

        // 32 位且 TVM=0 时应合法放行。
        let clear_32bit = supervisor_sample(Some(json!({"struct": {"bits": {"bits": format!("{:032b}", 0u32)}}})));
        assert!(isa.validate_prelude(&clear_32bit, &sfence_vma).is_ok());
    }
}
