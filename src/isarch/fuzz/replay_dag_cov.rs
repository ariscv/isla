//! 离线 ELF 重放预处理子命令（`isarch replay-dag-cov`）：
//! - 全程零 Z3：直接从路径缓存加载 `ResidentPath` 与符号表，不初始化求解器；
//! - 流式消费 `spike --log-commits`（要求 Spike 构建时启用 `--enable-commitlog`）stderr 输出，
//!   维护单份滚动前态（零逐拍内存拷贝），到达 `--replay-max-steps` 或超时立即回收子进程；
//! - 静态编码掩码快速过滤 + 绑定后完整编码校验，杜绝错误指令误命中；
//! - 显式栈迭代纯具体常量代入求值器（防深层定义链栈溢出，不覆盖已有 `DefineConst`），
//!   支持访存读取投影、枚举与具体前态一致性校验，排除 `ExecutionError` 终态，检测多路径歧义；
//! - 复用 `OfflineDagCovTagger` 与 `DagCoverageTracker` 核心，保证在线与离线口径严格一致；
//! - 对不支持的极端表达式、未绑定符号、歧义步骤及未解析 Spike 写入做显式统计记录，绝不静默误判。

use super::dag_coverage::{
    aggregate_replay_timeseries, parse_replay_manifest, validate_replay_timeseries_bounds, DagClassKey,
    DagCoverageReport, DagCoverageTracker, GuardArm, OfflineDagCovTagger, OfflineElfTagRecord, ReplayManifestEntry,
};
use crate::isarch::resident::ResidentPath;
use goblin::elf::{program_header as ph, Elf};
use isla_lib::bitvector::BV;
use isla_lib::executor::samples::Terminal;
use isla_lib::executor::RegionRecordOutcome;
use isla_lib::ir::{BitsSegment, SharedState, Val};
use isla_lib::primop_util::smt_value;
use isla_lib::smt::smtlib::{bits64, Def, Exp};
use isla_lib::smt::{EnumMember, Event, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
#[cfg(not(unix))]
use std::io::BufReader;
use std::io::{BufRead, Write};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// `isarch replay-dag-cov` 运行配置。
#[derive(Clone, Debug)]
pub struct ReplayDagCovConfig {
    pub manifest_path: PathBuf,
    pub output_path: PathBuf,
    pub interval_secs: Option<f64>,
    pub timeseries_output_path: Option<PathBuf>,
    pub spike_bin: PathBuf,
    pub spike_isa: String,
    pub spike_timeout: Duration,
    pub max_steps_per_elf: usize,
    /// 额外禁止被输出文件覆盖的受保护输入路径（如 `--path-cache-read` 缓存目录及其中的 `manifest.json`/`paths.bin`/`segments.bin`）。
    pub protected_paths: Vec<PathBuf>,
}

impl ReplayDagCovConfig {
    pub fn resolved_timeseries_output(&self) -> PathBuf {
        if let Some(path) = &self.timeseries_output_path {
            return path.clone();
        }
        let stem =
            self.output_path.file_stem().and_then(|s| s.to_str()).filter(|s| !s.is_empty()).unwrap_or("replay-dag-cov");
        let parent = self.output_path.parent().unwrap_or_else(|| Path::new("."));
        parent.join(format!("{stem}.timeseries.jsonl"))
    }
}

/// 离线求值诊断统计：明确记录不支持表达式、未绑定符号、歧义步、未解析 Spike 写入等，绝不静默误判。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayEvalDiagnostics {
    pub total_steps: usize,
    pub matched_steps: usize,
    pub unmatched_encoding_steps: usize,
    pub ambiguous_steps: usize,
    pub assertion_rejected_paths: usize,
    pub unsupported_expr_events: usize,
    pub unbound_symbol_events: usize,
    pub unparsed_spike_commits: usize,
    pub spike_failures: usize,
    #[serde(default)]
    pub trap_events: usize,
}

/// 模型无关的具体前态输入值（由架构适配层构造，核心求值器不特判具体寄存器名）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConcreteInputVal {
    Bits {
        value: u64,
        width: u32,
    },
    /// 部分已知位域（例如仅观测到 `frm` 或 `fflags` 写入时的 `fcsr` 已知位）：仅校验 `known_mask` 中的位，不猜测未知位。
    PartialBits {
        known_mask: u64,
        value: u64,
        width: u32,
    },
    EnumName(String),
    /// 已知被异常入口等隐式路径修改、当前精确值未知的寄存器/CSR：
    /// 禁止通过路径自身断言反向推断其符号值，防止沿用旧值或伪造值错误点亮守卫臂。
    Unknown,
}

/// 模型无关的单步具体输入状态视图（引用滚动内存镜像，零逐拍拷贝）。
pub struct ConcreteStepInput<'a> {
    pub encoding: u32,
    pub width: u32,
    pub registers: BTreeMap<String, ConcreteInputVal>,
    /// 允许 PC 无关路径重定位的寄存器名集合（由架构适配层提供，核心求值器不硬编码具体寄存器名）。
    pub relocatable_regs: BTreeSet<String>,
    pub memory: &'a BTreeMap<u64, u8>,
    /// 独占写（如 RISC-V `SC.W`/`SC.D`）在参考模型上的实际成败结果：`Some(true)` 成功、`Some(false)` 失败、`None` 非独占写或未知。
    pub exclusive_write_succeeded: Option<bool>,
    /// 当参考模型报告独占写成功时，记录实际提交的 `(addr, data_le, bytes)`，用于与路径激活写事件逐项核验。
    pub exclusive_write_commit: Option<(u64, u128, u32)>,
}

/// 解析单行 Spike `--log-commits` 文本后的提交事件。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpikeCommit {
    XReg(usize, u64),
    FReg(usize, u64),
    Csr(String, u64),
    MemRead(u64),
    MemWrite(u64, u64, usize),
    /// 超过 64 位宽的内存写入（如 128/256 位向量写），按小端字节序列保存。
    MemWriteWide(u64, Vec<u8>),
}

/// 单行 Spike commitlog 指令条目。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpikeCommitLine {
    pub privilege: u8,
    pub pc: u64,
    pub encoding: u32,
    pub width: u32,
    pub commits: Vec<SpikeCommit>,
    pub unparsed_commits: usize,
}

fn parse_hex_u64(token: &str) -> Option<u64> {
    let hex = token.strip_prefix("0x").or_else(|| token.strip_prefix("0X"))?;
    if hex.is_empty() || hex.len() > 16 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(hex, 16).ok()
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SpikeLineParse {
    NotCommitLine,
    MalformedCommitLine,
    Parsed(SpikeCommitLine),
}

#[inline]
fn is_riscv_zalasr_load(encoding: u32, width: u32) -> bool {
    // Spike `riscv/encoding.h`: LB.AQ / LH.AQ / LW.AQ / LD.AQ (`MASK_*_AQ = 0xfdf0707f`, `MATCH = 0x3400{0..3}02f`)
    width == 32 && (encoding & 0xfdf0_407f) == 0x3400_002f && matches!((encoding >> 12) & 0x7, 0..=3)
}

#[inline]
fn is_riscv_zalasr_store(encoding: u32, width: u32) -> bool {
    // Spike `riscv/encoding.h`: SB.RL / SH.RL / SW.RL / SD.RL (`MASK_*_RL = 0xfa007fff`, `MATCH = 0x3a00{0..3}02f`)
    width == 32 && (encoding & 0xfa00_4fff) == 0x3a00_002f && matches!((encoding >> 12) & 0x7, 0..=3)
}

#[inline]
fn is_riscv_zcmp_encoding(encoding: u32, width: u32) -> bool {
    // Spike `riscv/encoding.h`: CM.MVA01S / CM.MVSA01 / CM.POP / CM.POPRET / CM.POPRETZ / CM.PUSH
    width == 16
        && ((encoding & 0xfc63) == 0xac62
            || (encoding & 0xfc63) == 0xac22
            || (encoding & 0xff03) == 0xba02
            || (encoding & 0xff03) == 0xbe02
            || (encoding & 0xff03) == 0xbc02
            || (encoding & 0xff03) == 0xb802)
}

#[inline]
fn is_riscv_zcmt_encoding(encoding: u32, width: u32) -> bool {
    // Spike `riscv/encoding.h`: CM.JT / CM.JALT (`MATCH_CM_JALT = 0xa002`, `MASK_CM_JALT = 0xfc03`)
    width == 16 && (encoding & 0xfc03) == 0xa002
}

/// 标量存储指令的最小预期写入字节数（退休且未陷入时必然产生至少该宽度的内存写）：
/// 32 位 `STORE` (`0x23`: SB=1, SH=2, SW=4, SD=8)、标量浮点存储 (`0x27`: FSH=2, FSW=4, FSD=8, FSQ=16)，
/// 以及 16 位压缩存储（C.FSD/C.FSDSP=8 [排除与 Zcmp/Zcmt 重叠的 (2,5) 编码，留待 ISA 感知校验],
/// C.SW/C.SWSP/C.SD/C.FSW/C.SDSP/C.FSWSP>=4, Zcb C.SB=1, C.SH=2）。
fn expected_riscv_scalar_store_bytes(encoding: u32, width: u32) -> Option<usize> {
    if width == 16 {
        let quad = encoding & 0x3;
        let funct3 = (encoding >> 13) & 0x7;
        match (quad, funct3) {
            (0, 5) => Some(8),
            (2, 5) => {
                if is_riscv_zcmp_encoding(encoding, 16) || is_riscv_zcmt_encoding(encoding, 16) {
                    None
                } else {
                    Some(8)
                }
            }
            (0 | 2, 6 | 7) => Some(4),
            (0, 4) => {
                let top6 = (encoding >> 10) & 0x3f;
                if top6 == 0b100010 {
                    Some(1)
                } else if top6 == 0b100011 && ((encoding >> 6) & 1) == 0 {
                    Some(2)
                } else {
                    None
                }
            }
            _ => None,
        }
    } else {
        let opcode = encoding & 0x7f;
        let funct3 = (encoding >> 12) & 0x7;
        match (opcode, funct3) {
            (0x23, 0) => Some(1),
            (0x23, 1) => Some(2),
            (0x23, 2) => Some(4),
            (0x23, 3) => Some(8),
            (0x27, 1) => Some(2),
            (0x27, 2) => Some(4),
            (0x27, 3) => Some(8),
            (0x27, 4) => Some(16),
            // Zalasr 单向释放存储 SB.RL/SH.RL/SW.RL/SD.RL（opcode=0x2f, funct5=0x07, rl=1, rd=0）
            (0x2f, 0..=3) if is_riscv_zalasr_store(encoding, 32) => Some(1usize << funct3),
            // H 扩展超管理器存储指令 HSV.B/H/W/D（opcode=0x73, funct3=4, rd=0）
            (0x73, 4) if ((encoding >> 7) & 0x1f) == 0 => match (encoding >> 25) & 0x7f {
                0x31 => Some(1),
                0x33 => Some(2),
                0x35 => Some(4),
                0x37 => Some(8),
                _ => None,
            },
            _ => None,
        }
    }
}

fn is_riscv_store_encoding(encoding: u32, width: u32) -> bool {
    expected_riscv_scalar_store_bytes(encoding, width).is_some() || (width == 32 && (encoding & 0x7f) == 0x27)
}

/// RISC-V `AMO*` 指令按 `funct3` 规定的内存写入宽度（Zabha `.B`=1B, `.H`=2B, `.W`=4B, `.D`=8B）。
/// 注：Zacas `AMOCAS`（`funct5 == 0x05`）在比较失败时不写内存且双倍宽写寄存器对，保守返回 `None` 拒绝。
fn expected_riscv_amo_write_bytes(encoding: u32, width: u32) -> Option<usize> {
    if width != 32 || (encoding & 0x7f) != 0x2f {
        return None;
    }
    let funct5 = (encoding >> 27) & 0x1f;
    if funct5 == 0x05 {
        return None;
    }
    match (encoding >> 12) & 0x7 {
        0 => Some(1),
        1 => Some(2),
        2 => Some(4),
        3 => Some(8),
        _ => None,
    }
}

/// RISC-V `SC` 指令按 `funct3` 规定的合法内存写入宽度（仅 `.W`=4B, `.D`=8B）。
fn expected_riscv_sc_write_bytes(encoding: u32, width: u32) -> Option<usize> {
    if !is_riscv_sc_encoding(encoding, width) {
        return None;
    }
    match (encoding >> 12) & 0x7 {
        2 => Some(4),
        3 => Some(8),
        _ => None,
    }
}

/// 判断 32 位 `SYSTEM` (`0x73`) 指令是否必然产生 CSR 写回提交：
/// `CSRRW`/`CSRRWI` 始终写 CSR；`CSRRS`/`CSRRC`/`CSRRSI`/`CSRRCI` 当 `rs1/uimm != 0` 时写 CSR。
fn is_riscv_guaranteed_csr_write(encoding: u32, width: u32) -> bool {
    if width != 32 || (encoding & 0x7f) != 0x73 {
        return false;
    }
    let funct3 = (encoding >> 12) & 0x7;
    let rs1_uimm = (encoding >> 15) & 0x1f;
    matches!(funct3, 1 | 5) || (matches!(funct3, 2 | 3 | 6 | 7) && rs1_uimm != 0)
}

/// 标准 RISC-V CSR 编号到规范名称的映射（用于校验 Spike `c<num>_<name>` 编号与名称一致）。
fn canonical_riscv_csr_name(csr_num: u16) -> Option<&'static str> {
    match csr_num {
        // Unprivileged FP / Vector
        0x001 => Some("fflags"),
        0x002 => Some("frm"),
        0x003 => Some("fcsr"),
        0x008 => Some("vstart"),
        0x009 => Some("vxsat"),
        0x00a => Some("vxrm"),
        0x00f => Some("vcsr"),
        0x017 => Some("jvt"),
        // Supervisor
        0x100 => Some("sstatus"),
        0x104 => Some("sie"),
        0x105 => Some("stvec"),
        0x106 => Some("scounteren"),
        0x10a => Some("senvcfg"),
        0x10c => Some("sstateen0"),
        0x10d => Some("sstateen1"),
        0x10e => Some("sstateen2"),
        0x10f => Some("sstateen3"),
        0x114 => Some("sieh"),
        0x120 => Some("scountinhibit"),
        0x140 => Some("sscratch"),
        0x141 => Some("sepc"),
        0x142 => Some("scause"),
        0x143 => Some("stval"),
        0x144 => Some("sip"),
        0x14d => Some("stimecmp"),
        0x150 => Some("siselect"),
        0x151 => Some("sireg"),
        0x152 => Some("sireg2"),
        0x153 => Some("sireg3"),
        0x181 => Some("srmcfg"),
        0x154 => Some("siph"),
        0x155 => Some("sireg4"),
        0x156 => Some("sireg5"),
        0x157 => Some("sireg6"),
        0x15c => Some("stopei"),
        0x15d => Some("stimecmph"),
        0x180 => Some("satp"),
        0x183 => Some("spmpen"),
        0x193 => Some("spmpenh"),
        0x5a8 => Some("scontext"),
        // Virtual Supervisor / Hypervisor
        0x200 => Some("vsstatus"),
        0x204 => Some("vsie"),
        0x205 => Some("vstvec"),
        0x214 => Some("vsieh"),
        0x240 => Some("vsscratch"),
        0x241 => Some("vsepc"),
        0x242 => Some("vscause"),
        0x243 => Some("vstval"),
        0x244 => Some("vsip"),
        0x24d => Some("vstimecmp"),
        0x250 => Some("vsiselect"),
        0x251 => Some("vsireg"),
        0x252 => Some("vsireg2"),
        0x253 => Some("vsireg3"),
        0x254 => Some("vsiph"),
        0x255 => Some("vsireg4"),
        0x256 => Some("vsireg5"),
        0x257 => Some("vsireg6"),
        0x25c => Some("vstopei"),
        0x25d => Some("vstimecmph"),
        0x280 => Some("vsatp"),
        0x600 => Some("hstatus"),
        0x602 => Some("hedeleg"),
        0x603 => Some("hideleg"),
        0x604 => Some("hie"),
        0x605 => Some("htimedelta"),
        0x606 => Some("hcounteren"),
        0x607 => Some("hgeie"),
        0x608 => Some("hvien"),
        0x609 => Some("hvictl"),
        0x60a => Some("henvcfg"),
        0x60c => Some("hstateen0"),
        0x60d => Some("hstateen1"),
        0x60e => Some("hstateen2"),
        0x60f => Some("hstateen3"),
        0x612 => Some("hedelegh"),
        0x613 => Some("hidelegh"),
        0x614 => Some("hieh"),
        0x615 => Some("htimedeltah"),
        0x618 => Some("hvienh"),
        0x61a => Some("henvcfgh"),
        0x61c => Some("hstateen0h"),
        0x61d => Some("hstateen1h"),
        0x61e => Some("hstateen2h"),
        0x61f => Some("hstateen3h"),
        0x643 => Some("htval"),
        0x644 => Some("hip"),
        0x645 => Some("hvip"),
        0x646 => Some("hviprio1"),
        0x647 => Some("hviprio2"),
        0x64a => Some("htinst"),
        0x654 => Some("hiph"),
        0x655 => Some("hviph"),
        0x656 => Some("hviprio1h"),
        0x657 => Some("hviprio2h"),
        0x680 => Some("hgatp"),
        0x6a8 => Some("hcontext"),
        0xe12 => Some("hgeip"),
        // Machine
        0x300 => Some("mstatus"),
        0x301 => Some("misa"),
        0x302 => Some("medeleg"),
        0x303 => Some("mideleg"),
        0x304 => Some("mie"),
        0x305 => Some("mtvec"),
        0x306 => Some("mcounteren"),
        0x308 => Some("mvien"),
        0x309 => Some("mvip"),
        0x30a => Some("menvcfg"),
        0x30c => Some("mstateen0"),
        0x30d => Some("mstateen1"),
        0x30e => Some("mstateen2"),
        0x30f => Some("mstateen3"),
        0x310 => Some("mstatush"),
        0x312 => Some("medelegh"),
        0x313 => Some("midelegh"),
        0x314 => Some("mieh"),
        0x316 => Some("mpmpdeleg"),
        0x318 => Some("mvienh"),
        0x319 => Some("mviph"),
        0x31a => Some("menvcfgh"),
        0x31c => Some("mstateen0h"),
        0x31d => Some("mstateen1h"),
        0x31e => Some("mstateen2h"),
        0x31f => Some("mstateen3h"),
        0x320 => Some("mcountinhibit"),
        0x321 => Some("mcyclecfg"),
        0x322 => Some("minstretcfg"),
        0x340 => Some("mscratch"),
        0x341 => Some("mepc"),
        0x342 => Some("mcause"),
        0x343 => Some("mtval"),
        0x344 => Some("mip"),
        0x34a => Some("mtinst"),
        0x34b => Some("mtval2"),
        0x350 => Some("miselect"),
        0x351 => Some("mireg"),
        0x352 => Some("mireg2"),
        0x353 => Some("mireg3"),
        0x354 => Some("miph"),
        0x355 => Some("mireg4"),
        0x356 => Some("mireg5"),
        0x357 => Some("mireg6"),
        0x35c => Some("mtopei"),
        0x721 => Some("mcyclecfgh"),
        0x722 => Some("minstretcfgh"),
        0x744 => Some("mnstatus"),
        0x747 => Some("mseccfg"),
        0x757 => Some("mseccfgh"),
        0x7a0 => Some("tselect"),
        0x7a1 => Some("tdata1"),
        0x7a2 => Some("tdata2"),
        0x7a3 => Some("tdata3"),
        0x7a4 => Some("tinfo"),
        0x7a5 => Some("tcontrol"),
        0x7a8 => Some("mcontext"),
        0x7b0 => Some("dcsr"),
        0x7b1 => Some("dpc"),
        0x7b2 => Some("dscratch0"),
        0x7b3 => Some("dscratch1"),
        // Counters / Vector RO / Machine ID
        0xb00 => Some("mcycle"),
        0xb02 => Some("minstret"),
        0xb80 => Some("mcycleh"),
        0xb82 => Some("minstreth"),
        0xc00 => Some("cycle"),
        0xc01 => Some("time"),
        0xc02 => Some("instret"),
        0xc20 => Some("vl"),
        0xc21 => Some("vtype"),
        0xc22 => Some("vlenb"),
        0xc23 => Some("mtype"),
        0xc80 => Some("cycleh"),
        0xc81 => Some("timeh"),
        0xc82 => Some("instreth"),
        0xf11 => Some("mvendorid"),
        0xf12 => Some("marchid"),
        0xf13 => Some("mimpid"),
        0xf14 => Some("mhartid"),
        0xf15 => Some("mconfigptr"),
        _ => None,
    }
}

/// 返回标准静态或动态编号段 CSR 的规范名称；未知/自定义编号返回 `None`。
fn canonical_standard_csr_name(csr_num: u16) -> Option<String> {
    if let Some(expected) = canonical_riscv_csr_name(csr_num) {
        return Some(expected.to_owned());
    }
    if (0x3a0..=0x3af).contains(&csr_num) {
        return Some(format!("pmpcfg{}", csr_num - 0x3a0));
    }
    if (0x3b0..=0x3ef).contains(&csr_num) {
        return Some(format!("pmpaddr{}", csr_num - 0x3b0));
    }
    if (0x323..=0x33f).contains(&csr_num) {
        return Some(format!("mhpmevent{}", csr_num - 0x320));
    }
    if (0x723..=0x73f).contains(&csr_num) {
        return Some(format!("mhpmevent{}h", csr_num - 0x720));
    }
    if (0xb03..=0xb1f).contains(&csr_num) {
        return Some(format!("mhpmcounter{}", csr_num - 0xb00));
    }
    if (0xb83..=0xb9f).contains(&csr_num) {
        return Some(format!("mhpmcounter{}h", csr_num - 0xb80));
    }
    if (0xc03..=0xc1f).contains(&csr_num) {
        return Some(format!("hpmcounter{}", csr_num - 0xc00));
    }
    if (0xc83..=0xc9f).contains(&csr_num) {
        return Some(format!("hpmcounter{}h", csr_num - 0xc80));
    }
    None
}

/// 校验 Spike `c<num>_<name>` 的 CSR 编号与规范名称是否精确一致（按编号生成规范名称比对，拒绝 `pmpaddr00`/`pmpaddr+0`）。
fn csr_num_matches_name(csr_num: u16, csr_name: &str) -> bool {
    if csr_num == 0x017 && csr_name == "unknown-csr" {
        // Sspmp 内部代理提交 `c23_unknown-csr`（spmpcfg[23]）与标准 CSR `0x017` (`jvt`) 同号，按名称区分。
        return true;
    }
    if let Some(expected) = canonical_standard_csr_name(csr_num) {
        return csr_name == expected;
    }
    // 反向检查：若 csr_name 属于标准动态编号段 CSR 名称、已知标准静态 CSR 名称，或与非 CSR 架构/模型寄存器冲突，一律拒绝。
    let is_dynamic_standard_csr_name = |name: &str| -> bool {
        name.strip_prefix("pmpcfg").and_then(|s| s.parse::<u16>().ok()).is_some_and(|n| n <= 15)
            || name.strip_prefix("pmpaddr").and_then(|s| s.parse::<u16>().ok()).is_some_and(|n| n <= 63)
            || name
                .strip_prefix("mhpmevent")
                .and_then(|s| s.strip_suffix('h').unwrap_or(s).parse::<u16>().ok())
                .is_some_and(|n| (3..=31).contains(&n))
            || name
                .strip_prefix("mhpmcounter")
                .and_then(|s| s.strip_suffix('h').unwrap_or(s).parse::<u16>().ok())
                .is_some_and(|n| (3..=31).contains(&n))
            || name
                .strip_prefix("hpmcounter")
                .and_then(|s| s.strip_suffix('h').unwrap_or(s).parse::<u16>().ok())
                .is_some_and(|n| (3..=31).contains(&n))
    };
    let is_arch_non_csr_reg = |name: &str| -> bool {
        matches!(
            name,
            "PC" | "pc"
                | "nextPC"
                | "cur_privilege"
                | "$encoding"
                | "$instruction"
                | "reservation_valid"
                | "reservation_addr"
                | "pc_reset_address"
                | "verbosity"
                | "pmpcfg_n"
                | "pmpaddr_n"
                | "mhpmevent"
        ) || name.starts_with("plat_")
            || name.starts_with("sys_")
            || name.starts_with("rvfi_")
            || name.starts_with("htif_")
            || name.starts_with("tdata1_")
            || name.starts_with("tdata2_")
            || name.starts_with("tdata3_")
            || name.starts_with("tinfo_")
            || name.starts_with("pmpcfg_")
            || name.starts_with("pmpaddr_")
            || name.starts_with("mhpmevent_")
            || name.starts_with("__custom_csr_")
            || name.strip_prefix("vr").is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            || name.strip_prefix('x').is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            || name.strip_prefix('f').is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            || name.strip_prefix('v').is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    };
    !is_arch_non_csr_reg(csr_name)
        && !is_dynamic_standard_csr_name(csr_name)
        && !(0u16..=0xfff).any(|n| canonical_riscv_csr_name(n) == Some(csr_name))
}

/// 在虚拟化模式（`V=true`，VS 态）下，将 S 态 CSR 编号映射至对应的 VS 态目标 CSR 编号（对齐 Spike `virtualized_csr_t`）。
fn virtualized_s_to_vs_csr(csr_num: u16) -> Option<u16> {
    match csr_num {
        0x100 => Some(0x200),
        0x104 => Some(0x204),
        0x105 => Some(0x205),
        0x114 => Some(0x214),
        0x140 => Some(0x240),
        0x141 => Some(0x241),
        0x142 => Some(0x242),
        0x143 => Some(0x243),
        0x144 => Some(0x244),
        0x14d => Some(0x24d),
        0x150 => Some(0x250),
        0x151..=0x157 => Some(csr_num + 0x100),
        0x15c => Some(0x25c),
        0x15d => Some(0x25d),
        0x180 => Some(0x280),
        _ => None,
    }
}

/// 将 RV32 高半部代理 CSR（对齐 Spike `csr_init.cc` 全部 `rv32_high_csr_t`/`aia_rv32_high_csr_t` 注册）映射为其底层 64 位基础 CSR。
fn rv32_high_csr_base(csr: u16) -> Option<u16> {
    match csr {
        0x310 => Some(0x300),               // mstatush -> mstatus
        0xb80 => Some(0xb00),               // mcycleh -> mcycle
        0xb82 => Some(0xb02),               // minstreth -> minstret
        0xb83..=0xb9f => Some(csr - 0x80),  // mhpmcounter3h..31h -> mhpmcounter3..31
        0x721 => Some(0x321),               // mcyclecfgh -> mcyclecfg
        0x722 => Some(0x322),               // minstretcfgh -> minstretcfg
        0x723..=0x73f => Some(csr - 0x400), // mhpmevent3h..31h -> mhpmevent3..31
        0x314 => Some(0x304),               // mieh -> mie
        0x354 => Some(0x344),               // miph -> mip
        0x254 => Some(0x244),               // vsiph -> vsip
        0x154 => Some(0x144),               // siph -> sip
        0x655 => Some(0x645),               // hviph -> hvip
        0x214 => Some(0x204),               // vsieh -> vsie
        0x114 => Some(0x104),               // sieh -> sie
        0x312 => Some(0x302),               // medelegh -> medeleg
        0x313 => Some(0x303),               // midelegh -> mideleg
        0x613 => Some(0x603),               // hidelegh -> hideleg
        0x31a => Some(0x30a),               // menvcfgh -> menvcfg
        0x615 => Some(0x605),               // htimedeltah -> htimedelta
        0x757 => Some(0x747),               // mseccfgh -> mseccfg
        0x61a => Some(0x60a),               // henvcfgh -> henvcfg
        0x31c..=0x31f => Some(csr - 0x10),  // mstateen0h..3h -> mstateen0..3
        0x61c..=0x61f => Some(csr - 0x10),  // hstateen0h..3h -> hstateen0..3
        0x15d => Some(0x14d),               // stimecmph -> stimecmp
        0x25d => Some(0x24d),               // vstimecmph -> vstimecmp
        0x318 => Some(0x308),               // mvienh -> mvien
        0x319 => Some(0x309),               // mviph -> mvip
        0x618 => Some(0x608),               // hvienh -> hvien
        0x656 => Some(0x646),               // hviprio1h -> hviprio1
        0x657 => Some(0x647),               // hviprio2h -> hviprio2
        _ => None,
    }
}

/// 按写入方向与完整位域覆盖关系校验目标 CSR 提交：
/// - 目标编号直接命中；
/// - RV32 高半部代理 CSR（`rv32_high_csr_base`）转发到底层基础 CSR 校验；
/// - 写组合 CSR `fcsr(0x003)` 时若未直接提交 `fcsr`，必须同时提交 `fflags(0x001)` 与 `frm(0x002)`；
/// - 写组合 CSR `vcsr(0x00f)` 时若未直接提交 `vcsr`，必须同时提交 `vxsat(0x009)` 与 `vxrm(0x00a)`；
/// - 写子视图/代理视图（`fflags`/`frm`、`vxsat`/`vxrm`、`sstatus`、`sie`/`hie`/`vsie`、`sip`/`hip`/`vsip`/`hvip`）允许由对应父级/底层代理视图提交覆盖；
/// - `vsstatus(0x200)` 具有独立状态，不得由 `mstatus(0x300)` 替代。
fn csr_commit_matches_target(written_csr_nums: &[u16], target_csr: u16) -> bool {
    if written_csr_nums.contains(&target_csr) {
        return true;
    }
    if let Some(base) = rv32_high_csr_base(target_csr) {
        if csr_commit_matches_target(written_csr_nums, base) {
            return true;
        }
    }
    match target_csr {
        0x003 => written_csr_nums.contains(&0x001) && written_csr_nums.contains(&0x002),
        0x001 | 0x002 => written_csr_nums.contains(&0x003),
        0x00f => written_csr_nums.contains(&0x009) && written_csr_nums.contains(&0x00a),
        0x009 | 0x00a => written_csr_nums.contains(&0x00f),
        0x100 => written_csr_nums.contains(&0x300),
        0x104 | 0x204 | 0x604 => written_csr_nums.contains(&0x304),
        0x114 | 0x214 | 0x614 => written_csr_nums.contains(&0x314) || written_csr_nums.contains(&0x304),
        0x120 => written_csr_nums.contains(&0x320),
        0x144 | 0x644 => written_csr_nums.contains(&0x344),
        0x154 | 0x654 => written_csr_nums.contains(&0x354) || written_csr_nums.contains(&0x344),
        0x244 => written_csr_nums.contains(&0x344) || written_csr_nums.contains(&0x645),
        0x254 => {
            written_csr_nums.contains(&0x354)
                || written_csr_nums.contains(&0x344)
                || written_csr_nums.contains(&0x655)
                || written_csr_nums.contains(&0x645)
        }
        0x645 => written_csr_nums.contains(&0x344),
        0x655 => {
            written_csr_nums.contains(&0x354) || written_csr_nums.contains(&0x344) || written_csr_nums.contains(&0x645)
        }
        0x7a8 => written_csr_nums.contains(&0x6a8),
        _ => false,
    }
}

/// 判断是否为 Zicboz `CBO.ZERO` 指令（opcode=0x0f, funct3=2, rd=0, imm12=0x004）。
fn is_riscv_cbo_zero(encoding: u32, width: u32) -> bool {
    width == 32
        && (encoding & 0x7f) == 0x0f
        && ((encoding >> 12) & 0x7) == 2
        && ((encoding >> 7) & 0x1f) == 0
        && ((encoding >> 20) & 0xfff) == 0x004
}

/// 判断针对 `target_csr` 的显式 CSR 写指令是否允许产生对 `written_csr` 的提交（按有向父子位域关系、RV32 高半部代理与 FS/VS 脏位更新校验，禁止兄弟/独立位域互写）。
fn csr_write_commit_allowed(target_csr: u16, written_csr: u16) -> bool {
    if written_csr == target_csr {
        return true;
    }
    if let Some(base) = rv32_high_csr_base(target_csr) {
        if written_csr == base || csr_write_commit_allowed(base, written_csr) {
            return true;
        }
    }
    match target_csr {
        // fflags(0x001) 与 frm(0x002) 为独立兄弟位域：写任一者仅允许同步父视图 fcsr(0x003) 与 FS 脏位(mstatus/sstatus/vsstatus)，禁止改写兄弟位域。
        0x001 | 0x002 => matches!(written_csr, 0x003 | 0x100 | 0x200 | 0x300),
        // 写父视图 fcsr(0x003) 允许同步子视图 fflags/frm 与 FS 脏位(mstatus/sstatus/vsstatus)。
        0x003 => matches!(written_csr, 0x001 | 0x002 | 0x100 | 0x200 | 0x300),
        // vstart(0x008) 独立于 vcsr/vxsat/vxrm：仅允许同步 VS 脏位(mstatus/sstatus/vsstatus)。
        0x008 => matches!(written_csr, 0x100 | 0x200 | 0x300),
        // vxsat(0x009) 与 vxrm(0x00a) 为独立兄弟位域：写任一者仅允许同步父视图 vcsr(0x00f) 与 VS 脏位(mstatus/sstatus/vsstatus)。
        0x009 | 0x00a => matches!(written_csr, 0x00f | 0x100 | 0x200 | 0x300),
        // 写父视图 vcsr(0x00f) 允许同步子视图 vxsat/vxrm 与 VS 脏位(mstatus/sstatus/vsstatus)，禁止改写 vstart。
        0x00f => matches!(written_csr, 0x009 | 0x00a | 0x100 | 0x200 | 0x300),
        0x100 => matches!(written_csr, 0x300),
        0x300 => matches!(written_csr, 0x100),
        // 清除 misa.H 时 Spike 会同步更新相关特权/虚拟化/计数配置 CSR（在 validate_commit_line 中结合前态与操作数校验确实在清除 H 位）。
        0x301 => matches!(
            written_csr,
            0x100
                | 0x300
                | 0x302
                | 0x303
                | 0x304
                | 0x310
                | 0x312
                | 0x313
                | 0x314
                | 0x321
                | 0x322
                | 0x323..=0x33f
                | 0x344
                | 0x354
                | 0x600
                | 0x602
                | 0x603
                | 0x604
                | 0x644
                | 0x645
                | 0x721
                | 0x722
                | 0x723..=0x73f
                | 0x744
        ),
        0x104 => matches!(written_csr, 0x304),
        0x114 => matches!(written_csr, 0x314 | 0x304 | 0x104),
        0x120 => matches!(written_csr, 0x320),
        0x320 => matches!(written_csr, 0x120),
        0x204 => matches!(written_csr, 0x304),
        0x214 => matches!(written_csr, 0x314 | 0x304 | 0x204),
        0x604 => matches!(written_csr, 0x304),
        0x614 => matches!(written_csr, 0x314 | 0x304 | 0x604),
        0x304 => matches!(written_csr, 0x104),
        0x144 => matches!(written_csr, 0x344 | 0x309),
        0x154 => matches!(written_csr, 0x354 | 0x344 | 0x319 | 0x309),
        0x15d => matches!(written_csr, 0x14d),
        0x244 => matches!(written_csr, 0x344 | 0x645),
        0x254 => matches!(written_csr, 0x354 | 0x344 | 0x655 | 0x645 | 0x244),
        0x25d => matches!(written_csr, 0x24d),
        0x644 => matches!(written_csr, 0x344),
        0x645 => matches!(written_csr, 0x344),
        0x654 => matches!(written_csr, 0x354 | 0x344 | 0x644),
        0x655 => matches!(written_csr, 0x354 | 0x344 | 0x645),
        0x309 => matches!(written_csr, 0x144 | 0x344),
        0x344 => matches!(written_csr, 0x144 | 0x309 | 0x319 | 0x354),
        0x354 => matches!(written_csr, 0x154 | 0x319),
        0x7a8 => matches!(written_csr, 0x6a8),
        _ => false,
    }
}

/// 按 Spike `encoding.h:3582-3587` 精确掩码识别三种 RVV 向量配置指令：`VSETVLI` / `VSETIVLI` / `VSETVL`（不误吞 Zvtbase `MSET*`）。
fn is_riscv_vector_config(encoding: u32, width: u32) -> bool {
    width == 32
        && ((encoding & 0x8000_707f) == 0x0000_7057
            || (encoding & 0xc000_707f) == 0xc000_7057
            || (encoding & 0xfe00_707f) == 0x8000_7057)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MatrixConfigKind {
    MsetMtype,
    MsetMtypei,
    MsetTk,
    MsetTm,
    MsetTn,
}

/// 按 Spike `encoding.h:1598-1607` 精确掩码识别 Zvtbase 矩阵配置指令并区分子类型。
fn classify_riscv_matrix_config(encoding: u32, width: u32) -> Option<MatrixConfigKind> {
    if width != 32 {
        return None;
    }
    if (encoding & 0xfe00_707f) == 0x8400_7057 {
        Some(MatrixConfigKind::MsetMtype)
    } else if (encoding & 0xee7e_707f) == 0x8840_7057 {
        Some(MatrixConfigKind::MsetMtypei)
    } else if (encoding & 0xfff0_707f) == 0x8820_7057 {
        Some(MatrixConfigKind::MsetTk)
    } else if (encoding & 0xfff0_707f) == 0x8810_7057 {
        Some(MatrixConfigKind::MsetTm)
    } else if (encoding & 0xfff0_707f) == 0x8800_7057 {
        Some(MatrixConfigKind::MsetTn)
    } else {
        None
    }
}

fn is_riscv_matrix_config(encoding: u32, width: u32) -> bool {
    classify_riscv_matrix_config(encoding, width).is_some()
}

/// P 扩展指令元数据位标志：bit0=RV32, bit1=RV64, bit2=RV32双寄存器对(WRITE_P_RD_PAIR), bit3=可置位vxsat。
const P_FLAG_RV32: u8 = 1;
const P_FLAG_RV64: u8 = 2;
const P_FLAG_PAIR: u8 = 4;
const P_FLAG_VXSAT: u8 = 8;

/// 由 Spike `riscv/encoding.h` + `p_ext_macros.h` + `insns/*.h` 精确生成的全量 P 扩展指令表（含宏展开饱和与双寄存器对）。
const P_EXT_OPS: &[(u32, u32, u8)] = &[
    (0xfc00707f, 0xa400401b, 10),
    (0xfc00707f, 0xd400401b, 2),
    (0xfc00707f, 0xe400401b, 10),
    (0xfc0070ff, 0x0400201b, 5),
    (0xfc0070ff, 0x4400201b, 5),
    (0xfc00f07f, 0x0400c01b, 1),
    (0xfc00f07f, 0x2400c01b, 9),
    (0xfc00f07f, 0x3400c01b, 9),
    (0xfc00f07f, 0x4400c01b, 1),
    (0xfc00f07f, 0x5400c01b, 1),
    (0xfc00f07f, 0x6400c01b, 9),
    (0xfc00f07f, 0x7400c01b, 9),
    (0xfe00707f, 0x8000003b, 3),
    (0xfe00707f, 0x8000203b, 10),
    (0xfe00707f, 0x8000303b, 3),
    (0xfe00707f, 0x8000403b, 3),
    (0xfe00707f, 0x8000503b, 11),
    (0xfe00707f, 0x8000603b, 3),
    (0xfe00707f, 0x8000703b, 3),
    (0xfe00707f, 0x8200003b, 2),
    (0xfe00707f, 0x8200201b, 2),
    (0xfe00707f, 0x8200203b, 10),
    (0xfe00707f, 0x8200303b, 3),
    (0xfe00707f, 0x8200401b, 2),
    (0xfe00707f, 0x8200403b, 3),
    (0xfe00707f, 0x8200503b, 10),
    (0xfe00707f, 0x8200603b, 2),
    (0xfe00707f, 0x8200703b, 2),
    (0xfe00707f, 0x8400003b, 3),
    (0xfe00707f, 0x8400503b, 11),
    (0xfe00707f, 0x8400603b, 3),
    (0xfe00707f, 0x8400703b, 3),
    (0xfe00707f, 0x8600203b, 10),
    (0xfe00707f, 0x8600303b, 2),
    (0xfe00707f, 0x8600503b, 10),
    (0xfe00707f, 0x8600603b, 2),
    (0xfe00707f, 0x8600703b, 3),
    (0xfe00707f, 0x8800201b, 3),
    (0xfe00707f, 0x8800401b, 3),
    (0xfe00707f, 0x8800503b, 11),
    (0xfe00707f, 0x8800703b, 3),
    (0xfe00707f, 0x8a00201b, 2),
    (0xfe00707f, 0x8a00303b, 3),
    (0xfe00707f, 0x8a00401b, 2),
    (0xfe00707f, 0x8a00503b, 10),
    (0xfe00707f, 0x8a00703b, 3),
    (0xfe00707f, 0x8c00201b, 3),
    (0xfe00707f, 0x8c00401b, 3),
    (0xfe00707f, 0x8c00503b, 11),
    (0xfe00707f, 0x8c00703b, 3),
    (0xfe00707f, 0x8e00103b, 3),
    (0xfe00707f, 0x8e00303b, 2),
    (0xfe00707f, 0x8e00503b, 10),
    (0xfe00707f, 0x8e00703b, 3),
    (0xfe00707f, 0x9000003b, 11),
    (0xfe00707f, 0x9000103b, 3),
    (0xfe00707f, 0x9000303b, 3),
    (0xfe00707f, 0x9000403b, 3),
    (0xfe00707f, 0x9000503b, 11),
    (0xfe00707f, 0x9000603b, 11),
    (0xfe00707f, 0x9000703b, 3),
    (0xfe00707f, 0x9200003b, 11),
    (0xfe00707f, 0x9200103b, 3),
    (0xfe00707f, 0x9200303b, 3),
    (0xfe00707f, 0x9200403b, 3),
    (0xfe00707f, 0x9200503b, 10),
    (0xfe00707f, 0x9200603b, 10),
    (0xfe00707f, 0x9200703b, 2),
    (0xfe00707f, 0x9400003b, 11),
    (0xfe00707f, 0x9400603b, 11),
    (0xfe00707f, 0x9400703b, 3),
    (0xfe00707f, 0x9600103b, 2),
    (0xfe00707f, 0x9600303b, 2),
    (0xfe00707f, 0x9600403b, 2),
    (0xfe00707f, 0x9600603b, 10),
    (0xfe00707f, 0x9600703b, 3),
    (0xfe00707f, 0x9800003b, 3),
    (0xfe00707f, 0x9800201b, 3),
    (0xfe00707f, 0x9800401b, 3),
    (0xfe00707f, 0x9800503b, 11),
    (0xfe00707f, 0x9800603b, 3),
    (0xfe00707f, 0x9800703b, 3),
    (0xfe00707f, 0x9a00003b, 3),
    (0xfe00707f, 0x9a00103b, 3),
    (0xfe00707f, 0x9a00201b, 2),
    (0xfe00707f, 0x9a00303b, 3),
    (0xfe00707f, 0x9a00401b, 2),
    (0xfe00707f, 0x9a00503b, 10),
    (0xfe00707f, 0x9a00603b, 2),
    (0xfe00707f, 0x9a00703b, 3),
    (0xfe00707f, 0x9c00003b, 3),
    (0xfe00707f, 0x9c00201b, 3),
    (0xfe00707f, 0x9c00401b, 3),
    (0xfe00707f, 0x9c00603b, 3),
    (0xfe00707f, 0x9c00703b, 3),
    (0xfe00707f, 0x9e00103b, 2),
    (0xfe00707f, 0x9e00303b, 2),
    (0xfe00707f, 0x9e00603b, 2),
    (0xfe00707f, 0x9e00703b, 3),
    (0xfe00707f, 0xa000203b, 3),
    (0xfe00707f, 0xa000303b, 3),
    (0xfe00707f, 0xa000403b, 3),
    (0xfe00707f, 0xa000503b, 3),
    (0xfe00707f, 0xa000703b, 3),
    (0xfe00707f, 0xa200203b, 2),
    (0xfe00707f, 0xa200303b, 3),
    (0xfe00707f, 0xa200401b, 11),
    (0xfe00707f, 0xa200403b, 3),
    (0xfe00707f, 0xa200503b, 2),
    (0xfe00707f, 0xa200703b, 3),
    (0xfe00707f, 0xa400503b, 3),
    (0xfe00707f, 0xa400703b, 3),
    (0xfe00707f, 0xa600303b, 2),
    (0xfe00707f, 0xa600403b, 2),
    (0xfe00707f, 0xa600503b, 2),
    (0xfe00707f, 0xa600703b, 3),
    (0xfe00707f, 0xa800103b, 3),
    (0xfe00707f, 0xa800201b, 11),
    (0xfe00707f, 0xa800503b, 3),
    (0xfe00707f, 0xa800703b, 3),
    (0xfe00707f, 0xaa00103b, 3),
    (0xfe00707f, 0xaa00201b, 11),
    (0xfe00707f, 0xaa00303b, 3),
    (0xfe00707f, 0xaa00503b, 2),
    (0xfe00707f, 0xaa00703b, 3),
    (0xfe00707f, 0xac00103b, 3),
    (0xfe00707f, 0xac00503b, 3),
    (0xfe00707f, 0xac00703b, 3),
    (0xfe00707f, 0xae00103b, 3),
    (0xfe00707f, 0xae00201b, 2),
    (0xfe00707f, 0xae00303b, 2),
    (0xfe00707f, 0xae00503b, 2),
    (0xfe00707f, 0xae00703b, 3),
    (0xfe00707f, 0xb000003b, 11),
    (0xfe00707f, 0xb000103b, 3),
    (0xfe00707f, 0xb000201b, 3),
    (0xfe00707f, 0xb000203b, 11),
    (0xfe00707f, 0xb000303b, 3),
    (0xfe00707f, 0xb000403b, 3),
    (0xfe00707f, 0xb000503b, 11),
    (0xfe00707f, 0xb000703b, 3),
    (0xfe00707f, 0xb200003b, 11),
    (0xfe00707f, 0xb200103b, 3),
    (0xfe00707f, 0xb200201b, 2),
    (0xfe00707f, 0xb200203b, 11),
    (0xfe00707f, 0xb200303b, 3),
    (0xfe00707f, 0xb200403b, 3),
    (0xfe00707f, 0xb200503b, 10),
    (0xfe00707f, 0xb200703b, 3),
    (0xfe00707f, 0xb400003b, 11),
    (0xfe00707f, 0xb400103b, 3),
    (0xfe00707f, 0xb400503b, 11),
    (0xfe00707f, 0xb400703b, 3),
    (0xfe00707f, 0xb600103b, 2),
    (0xfe00707f, 0xb600303b, 2),
    (0xfe00707f, 0xb600403b, 2),
    (0xfe00707f, 0xb600503b, 10),
    (0xfe00707f, 0xb600703b, 3),
    (0xfe00707f, 0xb800003b, 3),
    (0xfe00707f, 0xb800201b, 11),
    (0xfe00707f, 0xb800401b, 3),
    (0xfe00707f, 0xb800503b, 11),
    (0xfe00707f, 0xb800703b, 3),
    (0xfe00707f, 0xba00003b, 3),
    (0xfe00707f, 0xba00103b, 3),
    (0xfe00707f, 0xba00201b, 11),
    (0xfe00707f, 0xba00303b, 3),
    (0xfe00707f, 0xba00401b, 2),
    (0xfe00707f, 0xba00503b, 10),
    (0xfe00707f, 0xba00703b, 3),
    (0xfe00707f, 0xbc00003b, 3),
    (0xfe00707f, 0xbc00103b, 3),
    (0xfe00707f, 0xbc00401b, 3),
    (0xfe00707f, 0xbc00503b, 11),
    (0xfe00707f, 0xbc00703b, 3),
    (0xfe00707f, 0xbe00103b, 2),
    (0xfe00707f, 0xbe00201b, 2),
    (0xfe00707f, 0xbe00303b, 2),
    (0xfe00707f, 0xbe00503b, 10),
    (0xfe00707f, 0xbe00703b, 3),
    (0xfe00707f, 0xc000003b, 3),
    (0xfe00707f, 0xc000203b, 10),
    (0xfe00707f, 0xc000503b, 11),
    (0xfe00707f, 0xc000603b, 3),
    (0xfe00707f, 0xc000703b, 3),
    (0xfe00707f, 0xc200003b, 2),
    (0xfe00707f, 0xc200203b, 10),
    (0xfe00707f, 0xc200401b, 2),
    (0xfe00707f, 0xc200503b, 10),
    (0xfe00707f, 0xc200603b, 3),
    (0xfe00707f, 0xc200703b, 2),
    (0xfe00707f, 0xc400003b, 3),
    (0xfe00707f, 0xc400503b, 11),
    (0xfe00707f, 0xc400603b, 3),
    (0xfe00707f, 0xc400703b, 3),
    (0xfe00707f, 0xc600203b, 10),
    (0xfe00707f, 0xc600703b, 3),
    (0xfe00707f, 0xc800003b, 3),
    (0xfe00707f, 0xc800401b, 3),
    (0xfe00707f, 0xc800503b, 11),
    (0xfe00707f, 0xc800703b, 3),
    (0xfe00707f, 0xca00401b, 2),
    (0xfe00707f, 0xca00503b, 10),
    (0xfe00707f, 0xca00703b, 3),
    (0xfe00707f, 0xcc00003b, 3),
    (0xfe00707f, 0xcc00401b, 3),
    (0xfe00707f, 0xcc00703b, 3),
    (0xfe00707f, 0xce00703b, 3),
    (0xfe00707f, 0xd000003b, 11),
    (0xfe00707f, 0xd000503b, 11),
    (0xfe00707f, 0xd000603b, 3),
    (0xfe00707f, 0xd000703b, 11),
    (0xfe00707f, 0xd200003b, 11),
    (0xfe00707f, 0xd200201b, 11),
    (0xfe00707f, 0xd200401b, 3),
    (0xfe00707f, 0xd200503b, 10),
    (0xfe00707f, 0xd200603b, 3),
    (0xfe00707f, 0xd200703b, 11),
    (0xfe00707f, 0xd400003b, 11),
    (0xfe00707f, 0xd400503b, 11),
    (0xfe00707f, 0xd400603b, 3),
    (0xfe00707f, 0xd400703b, 11),
    (0xfe00707f, 0xd600703b, 11),
    (0xfe00707f, 0xd800003b, 3),
    (0xfe00707f, 0xd800503b, 11),
    (0xfe00707f, 0xd800603b, 3),
    (0xfe00707f, 0xda00003b, 3),
    (0xfe00707f, 0xda00503b, 10),
    (0xfe00707f, 0xda00603b, 3),
    (0xfe00707f, 0xdc00003b, 3),
    (0xfe00707f, 0xdc00603b, 3),
    (0xfe00707f, 0xe000203b, 2),
    (0xfe00707f, 0xe000303b, 3),
    (0xfe00707f, 0xe000503b, 11),
    (0xfe00707f, 0xe000603b, 3),
    (0xfe00707f, 0xe200203b, 2),
    (0xfe00707f, 0xe200303b, 3),
    (0xfe00707f, 0xe200401b, 11),
    (0xfe00707f, 0xe200503b, 10),
    (0xfe00707f, 0xe200603b, 2),
    (0xfe00707f, 0xe400203b, 2),
    (0xfe00707f, 0xe400503b, 11),
    (0xfe00707f, 0xe400603b, 3),
    (0xfe00707f, 0xe600203b, 2),
    (0xfe00707f, 0xe600303b, 2),
    (0xfe00707f, 0xe600503b, 10),
    (0xfe00707f, 0xe800003b, 3),
    (0xfe00707f, 0xe800201b, 11),
    (0xfe00707f, 0xe800503b, 11),
    (0xfe00707f, 0xe800603b, 3),
    (0xfe00707f, 0xe800703b, 3),
    (0xfe00707f, 0xea00201b, 11),
    (0xfe00707f, 0xea00303b, 3),
    (0xfe00707f, 0xea00503b, 10),
    (0xfe00707f, 0xea00603b, 2),
    (0xfe00707f, 0xea00703b, 2),
    (0xfe00707f, 0xec00003b, 3),
    (0xfe00707f, 0xec00503b, 11),
    (0xfe00707f, 0xec00603b, 3),
    (0xfe00707f, 0xec00703b, 3),
    (0xfe00707f, 0xee00201b, 2),
    (0xfe00707f, 0xee00303b, 2),
    (0xfe00707f, 0xee00503b, 10),
    (0xfe00707f, 0xee00703b, 2),
    (0xfe00707f, 0xf000003b, 11),
    (0xfe00707f, 0xf000201b, 3),
    (0xfe00707f, 0xf000203b, 2),
    (0xfe00707f, 0xf000303b, 3),
    (0xfe00707f, 0xf000603b, 3),
    (0xfe00707f, 0xf200003b, 11),
    (0xfe00707f, 0xf200201b, 2),
    (0xfe00707f, 0xf200203b, 2),
    (0xfe00707f, 0xf200303b, 3),
    (0xfe00707f, 0xf200603b, 2),
    (0xfe00707f, 0xf400003b, 11),
    (0xfe00707f, 0xf400203b, 2),
    (0xfe00707f, 0xf400603b, 3),
    (0xfe00707f, 0xf600203b, 2),
    (0xfe00707f, 0xf600303b, 2),
    (0xfe00707f, 0xf800003b, 3),
    (0xfe00707f, 0xf800201b, 11),
    (0xfe00707f, 0xf800503b, 3),
    (0xfe00707f, 0xf800603b, 3),
    (0xfe00707f, 0xf800703b, 3),
    (0xfe00707f, 0xfa00003b, 3),
    (0xfe00707f, 0xfa00201b, 11),
    (0xfe00707f, 0xfa00303b, 3),
    (0xfe00707f, 0xfa00503b, 2),
    (0xfe00707f, 0xfa00603b, 2),
    (0xfe00707f, 0xfa00703b, 2),
    (0xfe00707f, 0xfc00003b, 3),
    (0xfe00707f, 0xfc00503b, 3),
    (0xfe00707f, 0xfc00603b, 3),
    (0xfe00707f, 0xfc00703b, 3),
    (0xfe00707f, 0xfe00201b, 2),
    (0xfe00707f, 0xfe00303b, 2),
    (0xfe00707f, 0xfe00503b, 2),
    (0xfe00707f, 0xfe00703b, 2),
    (0xfe0070ff, 0x0000209b, 5),
    (0xfe0070ff, 0x0200201b, 5),
    (0xfe0070ff, 0x0200209b, 5),
    (0xfe0070ff, 0x0400209b, 5),
    (0xfe0070ff, 0x0600209b, 13),
    (0xfe0070ff, 0x0800201b, 5),
    (0xfe0070ff, 0x0800209b, 5),
    (0xfe0070ff, 0x0a00201b, 5),
    (0xfe0070ff, 0x0a00209b, 5),
    (0xfe0070ff, 0x0c00209b, 5),
    (0xfe0070ff, 0x0e00201b, 5),
    (0xfe0070ff, 0x0e00209b, 13),
    (0xfe0070ff, 0x1000209b, 5),
    (0xfe0070ff, 0x1200209b, 5),
    (0xfe0070ff, 0x1400209b, 5),
    (0xfe0070ff, 0x1600209b, 13),
    (0xfe0070ff, 0x1800209b, 5),
    (0xfe0070ff, 0x1a00209b, 5),
    (0xfe0070ff, 0x1c00209b, 5),
    (0xfe0070ff, 0x1e00209b, 13),
    (0xfe0070ff, 0x2000209b, 5),
    (0xfe0070ff, 0x2200209b, 5),
    (0xfe0070ff, 0x2400209b, 5),
    (0xfe0070ff, 0x2600209b, 13),
    (0xfe0070ff, 0x2800209b, 5),
    (0xfe0070ff, 0x2a00209b, 5),
    (0xfe0070ff, 0x2e00209b, 13),
    (0xfe0070ff, 0x3000201b, 5),
    (0xfe0070ff, 0x3000209b, 5),
    (0xfe0070ff, 0x3200209b, 5),
    (0xfe0070ff, 0x3400209b, 5),
    (0xfe0070ff, 0x3800209b, 5),
    (0xfe0070ff, 0x3a00209b, 5),
    (0xfe0070ff, 0x4000209b, 5),
    (0xfe0070ff, 0x4200201b, 5),
    (0xfe0070ff, 0x4200209b, 5),
    (0xfe0070ff, 0x4400209b, 5),
    (0xfe0070ff, 0x4600209b, 13),
    (0xfe0070ff, 0x4800201b, 5),
    (0xfe0070ff, 0x4800209b, 5),
    (0xfe0070ff, 0x4a00201b, 5),
    (0xfe0070ff, 0x4a00209b, 5),
    (0xfe0070ff, 0x4c00209b, 5),
    (0xfe0070ff, 0x4e00201b, 5),
    (0xfe0070ff, 0x4e00209b, 13),
    (0xfe0070ff, 0x5000209b, 5),
    (0xfe0070ff, 0x5200209b, 5),
    (0xfe0070ff, 0x5400209b, 5),
    (0xfe0070ff, 0x5600209b, 13),
    (0xfe0070ff, 0x5800209b, 5),
    (0xfe0070ff, 0x5a00209b, 5),
    (0xfe0070ff, 0x5c00209b, 5),
    (0xfe0070ff, 0x5e00209b, 13),
    (0xfe0070ff, 0x6000209b, 5),
    (0xfe0070ff, 0x6200209b, 5),
    (0xfe0070ff, 0x6400209b, 5),
    (0xfe0070ff, 0x6600209b, 13),
    (0xfe0070ff, 0x6800209b, 5),
    (0xfe0070ff, 0x6a00209b, 5),
    (0xfe0070ff, 0x6e00209b, 13),
    (0xfe0070ff, 0x7000201b, 5),
    (0xfe0070ff, 0x7800201b, 5),
    (0xfe0070ff, 0x7800209b, 5),
    (0xfe0070ff, 0x7a00201b, 5),
    (0xfe0070ff, 0x7a00209b, 5),
    (0xfe0070ff, 0x7c00209b, 5),
    (0xfe0070ff, 0x7e00209b, 5),
    (0xfe00f07f, 0x0200c01b, 1),
    (0xfe00f07f, 0x0800c01b, 1),
    (0xfe00f07f, 0x0a00c01b, 1),
    (0xfe00f07f, 0x0e00c01b, 1),
    (0xfe00f07f, 0x1800401b, 1),
    (0xfe00f07f, 0x1c00401b, 1),
    (0xfe00f07f, 0x2200c01b, 9),
    (0xfe00f07f, 0x2800c01b, 9),
    (0xfe00f07f, 0x2a00c01b, 9),
    (0xfe00f07f, 0x2e00c01b, 9),
    (0xfe00f07f, 0x3200c01b, 9),
    (0xfe00f07f, 0x3800401b, 1),
    (0xfe00f07f, 0x3800c01b, 9),
    (0xfe00f07f, 0x3a00c01b, 9),
    (0xfe00f07f, 0x3c00401b, 1),
    (0xfe00f07f, 0x3e00c01b, 9),
    (0xfe00f07f, 0x4200c01b, 1),
    (0xfe00f07f, 0x4800c01b, 1),
    (0xfe00f07f, 0x4a00c01b, 1),
    (0xfe00f07f, 0x4e00c01b, 1),
    (0xfe00f07f, 0x5200c01b, 1),
    (0xfe00f07f, 0x5800c01b, 1),
    (0xfe00f07f, 0x5a00c01b, 1),
    (0xfe00f07f, 0x5e00c01b, 1),
    (0xfe00f07f, 0x6200c01b, 9),
    (0xfe00f07f, 0x6800c01b, 9),
    (0xfe00f07f, 0x6a00c01b, 9),
    (0xfe00f07f, 0x6e00c01b, 9),
    (0xfe00f07f, 0x7200c01b, 9),
    (0xfe00f07f, 0x7800c01b, 9),
    (0xfe00f07f, 0x7a00c01b, 9),
    (0xfe00f07f, 0x7e00c01b, 9),
    (0xfe00f0ff, 0x0200601b, 5),
    (0xfe00f0ff, 0x0200e01b, 5),
    (0xfe00f0ff, 0x0800601b, 5),
    (0xfe00f0ff, 0x0800e01b, 5),
    (0xfe00f0ff, 0x0a00601b, 5),
    (0xfe00f0ff, 0x0a00e01b, 5),
    (0xfe00f0ff, 0x0c00601b, 5),
    (0xfe00f0ff, 0x0c00e01b, 5),
    (0xfe00f0ff, 0x1800601b, 5),
    (0xfe00f0ff, 0x1a00601b, 5),
    (0xfe00f0ff, 0x1c00601b, 5),
    (0xfe00f0ff, 0x2200e01b, 13),
    (0xfe00f0ff, 0x2800601b, 13),
    (0xfe00f0ff, 0x2a00601b, 13),
    (0xfe00f0ff, 0x3800601b, 13),
    (0xfe00f0ff, 0x3a00601b, 13),
    (0xfe00f0ff, 0x4200e01b, 5),
    (0xfe00f0ff, 0x4800e01b, 5),
    (0xfe00f0ff, 0x4a00e01b, 5),
    (0xfe00f0ff, 0x4c00e01b, 5),
    (0xfe00f0ff, 0x5200601b, 13),
    (0xfe00f0ff, 0x5200e01b, 5),
    (0xfe00f0ff, 0x6200e01b, 13),
    (0xfe00f0ff, 0x6800601b, 13),
    (0xfe00f0ff, 0x6a00601b, 13),
    (0xfe00f0ff, 0x7800601b, 13),
    (0xfe00f0ff, 0x7a00601b, 13),
    (0xfe10f0ff, 0x8000601b, 5),
    (0xfe10f0ff, 0x8000e01b, 5),
    (0xfe10f0ff, 0x8010e01b, 5),
    (0xfe10f0ff, 0x8200601b, 5),
    (0xfe10f0ff, 0x8200e01b, 5),
    (0xfe10f0ff, 0x8400601b, 5),
    (0xfe10f0ff, 0x8410e01b, 5),
    (0xfe10f0ff, 0x8600601b, 5),
    (0xfe10f0ff, 0x9000601b, 13),
    (0xfe10f0ff, 0x9000e01b, 5),
    (0xfe10f0ff, 0x9010e01b, 13),
    (0xfe10f0ff, 0x9200601b, 13),
    (0xfe10f0ff, 0x9200e01b, 5),
    (0xfe10f0ff, 0x9400601b, 13),
    (0xfe10f0ff, 0x9410e01b, 13),
    (0xfe10f0ff, 0x9800601b, 5),
    (0xfe10f0ff, 0x9810e01b, 5),
    (0xfe10f0ff, 0x9a00601b, 5),
    (0xfe10f0ff, 0x9c00601b, 5),
    (0xfe10f0ff, 0x9c10e01b, 5),
    (0xfe10f0ff, 0xa000e01b, 5),
    (0xfe10f0ff, 0xa010601b, 5),
    (0xfe10f0ff, 0xa200e01b, 5),
    (0xfe10f0ff, 0xa210601b, 5),
    (0xfe10f0ff, 0xb000601b, 13),
    (0xfe10f0ff, 0xb000e01b, 5),
    (0xfe10f0ff, 0xb010601b, 13),
    (0xfe10f0ff, 0xb200601b, 13),
    (0xfe10f0ff, 0xb200e01b, 5),
    (0xfe10f0ff, 0xb210601b, 13),
    (0xfe10f0ff, 0xb400601b, 13),
    (0xfe10f0ff, 0xb800601b, 5),
    (0xfe10f0ff, 0xba00601b, 5),
    (0xfe10f0ff, 0xbc00601b, 5),
    (0xfe10f0ff, 0xc000601b, 5),
    (0xfe10f0ff, 0xc010e01b, 5),
    (0xfe10f0ff, 0xc200601b, 5),
    (0xfe10f0ff, 0xc210e01b, 5),
    (0xfe10f0ff, 0xc400601b, 5),
    (0xfe10f0ff, 0xc410e01b, 5),
    (0xfe10f0ff, 0xc600601b, 5),
    (0xfe10f0ff, 0xc800601b, 5),
    (0xfe10f0ff, 0xcc00601b, 5),
    (0xfe10f0ff, 0xd000601b, 13),
    (0xfe10f0ff, 0xd010e01b, 5),
    (0xfe10f0ff, 0xd200601b, 13),
    (0xfe10f0ff, 0xd210e01b, 5),
    (0xfe10f0ff, 0xd400601b, 13),
    (0xfe10f0ff, 0xd410e01b, 5),
    (0xfe10f0ff, 0xd800601b, 5),
    (0xfe10f0ff, 0xd810e01b, 5),
    (0xfe10f0ff, 0xda00601b, 5),
    (0xfe10f0ff, 0xda10e01b, 5),
    (0xfe10f0ff, 0xdc00601b, 5),
    (0xfe10f0ff, 0xdc10e01b, 5),
    (0xfe10f0ff, 0xe010e01b, 5),
    (0xfe10f0ff, 0xe210e01b, 5),
    (0xfe10f0ff, 0xe410e01b, 5),
    (0xfe10f0ff, 0xe800601b, 5),
    (0xfe10f0ff, 0xe810e01b, 5),
    (0xfe10f0ff, 0xea10e01b, 5),
    (0xfe10f0ff, 0xec00601b, 5),
    (0xfe10f0ff, 0xec10e01b, 5),
    (0xfe10f0ff, 0xf000601b, 13),
    (0xfe10f0ff, 0xf010e01b, 5),
    (0xfe10f0ff, 0xf200601b, 13),
    (0xfe10f0ff, 0xf210e01b, 5),
    (0xfe10f0ff, 0xf400601b, 13),
    (0xfe10f0ff, 0xf410e01b, 5),
    (0xfe10f0ff, 0xf800601b, 5),
    (0xfe10f0ff, 0xf810e01b, 5),
    (0xfe10f0ff, 0xfa00601b, 5),
    (0xfe10f0ff, 0xfa10e01b, 5),
    (0xfe10f0ff, 0xfc00601b, 5),
    (0xfe10f0ff, 0xfc10e01b, 5),
    (0xff00707f, 0x8100201b, 3),
    (0xff00707f, 0x8100401b, 3),
    (0xff00707f, 0xa100401b, 11),
    (0xff00707f, 0xc100401b, 3),
    (0xff00707f, 0xd100201b, 11),
    (0xff00707f, 0xd100401b, 3),
    (0xff00707f, 0xe100401b, 11),
    (0xff0070ff, 0x0100201b, 5),
    (0xff0070ff, 0x4100201b, 5),
    (0xff00f07f, 0x0100c01b, 1),
    (0xff00f07f, 0x2100c01b, 9),
    (0xff00f07f, 0x3100c01b, 9),
    (0xff00f07f, 0x4100c01b, 1),
    (0xff00f07f, 0x5100c01b, 1),
    (0xff00f07f, 0x6100c01b, 9),
    (0xff00f07f, 0x7100c01b, 9),
    (0xff00f07f, 0xb400201b, 3),
    (0xff00f0ff, 0x0100601b, 5),
    (0xff00f0ff, 0x0100e01b, 5),
    (0xff00f0ff, 0x2100e01b, 13),
    (0xff00f0ff, 0x3400201b, 5),
    (0xff00f0ff, 0x4100e01b, 5),
    (0xff00f0ff, 0x5100601b, 13),
    (0xff00f0ff, 0x5100e01b, 5),
    (0xff00f0ff, 0x6100e01b, 13),
    (0xff80707f, 0x8080201b, 3),
    (0xff80707f, 0x8080401b, 3),
    (0xff80707f, 0xc080401b, 3),
    (0xff80f0ff, 0x0080601b, 5),
    (0xff80f0ff, 0x0080e01b, 5),
    (0xff80f0ff, 0x4080e01b, 5),
    (0xfff0707f, 0x60301013, 3),
    (0xfff0707f, 0x6030101b, 2),
    (0xfff0707f, 0x60701013, 3),
    (0xfff0707f, 0x6070101b, 2),
    (0xfff0707f, 0x69f05013, 3),
    (0xfff0707f, 0x6b005013, 2),
    (0xfff0707f, 0x6bf05013, 2),
    (0xfff0707f, 0xe040201b, 3),
    (0xfff0707f, 0xe070201b, 11),
    (0xfff0707f, 0xe240201b, 2),
    (0xfff0707f, 0xe250201b, 2),
    (0xfff0707f, 0xe470201b, 11),
    (0xfff0f0ff, 0x6040601b, 5),
    (0xfff0f0ff, 0x6070601b, 13),
    (0xfff0f0ff, 0x6240601b, 5),
    (0xfff0f0ff, 0x6250601b, 5),
    (0xfff0f0ff, 0x6470601b, 13),
];

/// 查询 32 位指令编码是否为 Spike P 扩展指令，返回元数据标志位（RV32/RV64/PAIR/VXSAT）。
fn lookup_riscv_p_ext_op(encoding: u32) -> Option<u8> {
    if !matches!(encoding & 0x7f, 0x13 | 0x1b | 0x3b) {
        return None;
    }
    P_EXT_OPS.iter().find_map(|&(mask, match_val, flags)| ((encoding & mask) == match_val).then_some(flags))
}

fn is_riscv_p_ext_vxsat_op(encoding: u32, width: u32) -> bool {
    width == 32 && lookup_riscv_p_ext_op(encoding).is_some_and(|f| (f & P_FLAG_VXSAT) != 0)
}

fn is_riscv_p_ext_pair_op(encoding: u32, width: u32) -> bool {
    width == 32 && lookup_riscv_p_ext_op(encoding).is_some_and(|f| (f & P_FLAG_PAIR) != 0)
}

/// 从 `SpikeCommit::Csr` 保存的规范名或自定义名（如 `__custom_csr_0x0_unknown-csr`）恢复原始 CSR 编号（用于 Sspmp 内部代理编号 0..63）。
fn spike_csr_name_to_low_num(name: &str) -> Option<u16> {
    if let Some(rest) = name.strip_prefix("__custom_csr_0x") {
        let hex_part = rest.split('_').next()?;
        let num = u16::from_str_radix(hex_part, 16).ok()?;
        return (num < 64).then_some(num);
    }
    match name {
        "fflags" => Some(0x001),
        "frm" => Some(0x002),
        "fcsr" => Some(0x003),
        "vstart" => Some(0x008),
        "vxsat" => Some(0x009),
        "vxrm" => Some(0x00a),
        "vcsr" => Some(0x00f),
        "ssp" => Some(0x011),
        "seed" => Some(0x015),
        "jvt" => Some(0x017),
        _ => None,
    }
}

/// 判断是否为已知绝不会产生内存写提交的标量 RISC-V 指令（含向量配置指令 `vsetvl*`，用于拒绝损坏日志中凭空出现的 `mem addr val`）。
fn is_riscv_guaranteed_no_mem_write(encoding: u32, width: u32) -> bool {
    if width == 16 {
        expected_riscv_scalar_store_bytes(encoding, 16).is_none()
            && !is_riscv_zcmp_encoding(encoding, 16)
            && !is_riscv_zcmt_encoding(encoding, 16)
    } else {
        if expected_riscv_scalar_store_bytes(encoding, 32).is_some() || is_riscv_cbo_zero(encoding, 32) {
            return false;
        }
        let opcode = encoding & 0x7f;
        let funct3 = (encoding >> 12) & 0x7;
        matches!(
            opcode,
            0x37 | 0x17
                | 0x6f
                | 0x67
                | 0x63
                | 0x03
                | 0x13
                | 0x33
                | 0x1b
                | 0x3b
                | 0x0f
                | 0x73
                | 0x43
                | 0x47
                | 0x4b
                | 0x4f
                | 0x53
        ) || (opcode == 0x07 && matches!(funct3, 1..=4))
            || (opcode == 0x2f && ((encoding >> 27) & 0x1f) == 0x02) // LR
            || is_riscv_zalasr_load(encoding, 32)
            || is_riscv_vector_config(encoding, 32)
            || is_riscv_matrix_config(encoding, 32)
    }
}

/// 判断标量指令是否明确不写任何通用/浮点寄存器（用于拒绝损坏日志中凭空出现的 `x<r>` / `f<r>`）。
fn is_riscv_guaranteed_no_reg_write(encoding: u32, width: u32) -> bool {
    if width == 16 {
        if expected_riscv_scalar_store_bytes(encoding, 16).is_some() {
            return true;
        }
        let quad = encoding & 0x3;
        let funct3 = (encoding >> 13) & 0x7;
        let rd = (encoding >> 7) & 0x1f;
        match (quad, funct3) {
            (1, 0 | 2) => rd == 0, // C.NOP, C.LI x0 (HINT)
            // C.LUI x0 (HINT) 与全部 Zcmop C.MOP.n（含与 Zicfiss C.SSPUSH/C.SSPOPCHK 重叠的 C.MOP.1/5）均绝不写 GPR/FPR。
            (1, 3) => rd == 0 || (encoding & 0xf8ff) == 0x6081,
            (1, 5 | 6 | 7) => true, // C.J, C.BEQZ, C.BNEZ
            (2, 0) => rd == 0,      // C.SLLI x0 (HINT)
            (2, 4) => {
                let bit12 = (encoding >> 12) & 1;
                let rs2 = (encoding >> 2) & 0x1f;
                (bit12 == 0 && rs2 == 0) || (rd == 0 && rs2 != 0) || (bit12 == 1 && rd == 0 && rs2 == 0)
            }
            _ => false,
        }
    } else {
        if is_riscv_zalasr_store(encoding, 32) {
            return true;
        }
        let opcode = encoding & 0x7f;
        let funct3 = (encoding >> 12) & 0x7;
        let rd = (encoding >> 7) & 0x1f;
        if matches!(opcode, 0x63 | 0x23 | 0x0f) || (opcode == 0x27 && matches!(funct3, 1..=4)) {
            return true;
        }
        if opcode == 0x73 && funct3 == 0 {
            return true;
        }
        if matches!(
            classify_riscv_matrix_config(encoding, 32),
            Some(MatrixConfigKind::MsetMtype | MatrixConfigKind::MsetMtypei)
        ) {
            return true;
        }
        // 写通用寄存器但 rd == 0 的标准标量/向量/矩阵配置指令不产生任何 XReg/FReg 写回。
        if rd == 0 {
            if matches!(opcode, 0x37 | 0x17 | 0x6f | 0x67 | 0x03 | 0x13 | 0x33 | 0x1b | 0x3b | 0x2f)
                || (opcode == 0x73 && funct3 != 0)
                || is_riscv_vector_config(encoding, 32)
                || is_riscv_matrix_config(encoding, 32)
            {
                return true;
            }
            if opcode == 0x53 && matches!((encoding >> 25) & 0x7f, 0x50..=0x53 | 0x60..=0x63 | 0x70..=0x73) {
                return true;
            }
        }
        false
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExpectedRegWrite {
    XReg(usize),
    XRegPair(usize),
    FReg(usize),
}

/// 确定必然写回目标寄存器的 32 位标准整数/浮点/访存/原子/CSR 及 16 位压缩指令。
fn expected_riscv_guaranteed_dest(encoding: u32, width: u32) -> Option<ExpectedRegWrite> {
    if width == 16 {
        let quad = encoding & 0x3;
        let funct3 = (encoding >> 13) & 0x7;
        match (quad, funct3) {
            // Quadrant 0: C.ADDI4SPN (非全 0 非法编码), C.FLD, C.LW, Zcb C.LBU/C.LHU/C.LH (funct3==4, top6 in 0b100000..=0b100001)
            (0, 0) if encoding != 0 => Some(ExpectedRegWrite::XReg((((encoding >> 2) & 7) + 8) as usize)),
            (0, 1) => Some(ExpectedRegWrite::FReg((((encoding >> 2) & 7) + 8) as usize)),
            (0, 2) => Some(ExpectedRegWrite::XReg((((encoding >> 2) & 7) + 8) as usize)),
            (0, 4) => {
                let top6 = (encoding >> 10) & 0x3f;
                if matches!(top6, 0b100000 | 0b100001) {
                    Some(ExpectedRegWrite::XReg((((encoding >> 2) & 7) + 8) as usize))
                } else {
                    None
                }
            }
            // Quadrant 1: C.ADDI (rd!=0), C.LI (rd!=0), C.ADDI16SP/C.LUI (rd!=0 且非 C.MOP.n), C.ALU (rd')
            (1, 0 | 2) => {
                let rd = ((encoding >> 7) & 0x1f) as usize;
                (rd != 0).then_some(ExpectedRegWrite::XReg(rd))
            }
            (1, 3) => {
                if (encoding & 0xf8ff) == 0x6081 {
                    None
                } else {
                    let rd = ((encoding >> 7) & 0x1f) as usize;
                    (rd != 0).then_some(ExpectedRegWrite::XReg(rd))
                }
            }
            (1, 4) => Some(ExpectedRegWrite::XReg((((encoding >> 7) & 7) + 8) as usize)),
            // Quadrant 2: C.SLLI (rd!=0), C.FLDSP (任意 f0..f31), C.LWSP (rd!=0), C.MV/C.ADD (rs2!=0 && rd!=0), C.JALR (-> x1)
            (2, 0 | 2) => {
                let rd = ((encoding >> 7) & 0x1f) as usize;
                (rd != 0).then_some(ExpectedRegWrite::XReg(rd))
            }
            (2, 1) => Some(ExpectedRegWrite::FReg(((encoding >> 7) & 0x1f) as usize)),
            (2, 4) => {
                let bit12 = (encoding >> 12) & 1;
                let rd = ((encoding >> 7) & 0x1f) as usize;
                let rs2 = ((encoding >> 2) & 0x1f) as usize;
                if rs2 != 0 && rd != 0 {
                    Some(ExpectedRegWrite::XReg(rd))
                } else if bit12 == 1 && rs2 == 0 && rd != 0 {
                    Some(ExpectedRegWrite::XReg(1))
                } else {
                    None
                }
            }
            _ => None,
        }
    } else {
        let opcode = encoding & 0x7f;
        let funct3 = (encoding >> 12) & 0x7;
        let rd = ((encoding >> 7) & 0x1f) as usize;
        // RV32 P 扩展双寄存器对指令（WRITE_P_RD_PAIR）：rd_p = rd & !1；rd_p == 0 不写，否则写 (rd_p, rd_p + 1)。
        if is_riscv_p_ext_pair_op(encoding, 32) {
            return Some(ExpectedRegWrite::XRegPair(rd & !1));
        }
        // RV32 Zilsd 下 LD (opcode=0x03, funct3=3) 写偶数寄存器对，RV64 下写单寄存器，移交 validate_commit_line_for_xlen 校验。
        if opcode == 0x03 && funct3 == 3 {
            return None;
        }
        // 标量整数 / 访存 / 原子 / CSR / 向量配置 / MSETTK|TM|TN（写非零 x<rd>）
        let guaranteed_xreg = matches!(opcode, 0x37 | 0x17 | 0x6f | 0x67 | 0x03 | 0x13 | 0x33 | 0x1b | 0x3b | 0x2f)
            || (opcode == 0x73 && funct3 != 0)
            || is_riscv_vector_config(encoding, 32)
            || matches!(
                classify_riscv_matrix_config(encoding, 32),
                Some(MatrixConfigKind::MsetTk | MatrixConfigKind::MsetTm | MatrixConfigKind::MsetTn)
            );
        if guaranteed_xreg {
            return (rd != 0).then_some(ExpectedRegWrite::XReg(rd));
        }
        // 标量浮点加载 LOAD-FP (FLH/FLW/FLD/FLQ: funct3 in 1..=4) 恒写 f<rd>（Zfinx 无此类加载）。
        if opcode == 0x07 && matches!(funct3, 1..=4) {
            return Some(ExpectedRegWrite::FReg(rd));
        }
        // OP-FP (0x53) 中写整数寄存器的比较/转整数/移至整数/分类指令在 F/D 与 Zfinx 下均写 x<rd>（rd!=0）；
        // 其余浮点运算（含 0x43/0x47/0x4b/0x4f 与 OP-FP 浮点目标）在 F/D 写 f<rd>、在 Zfinx 写 x<rd>（RV32 Zdinx 可写偶数寄存器对），
        // 移交 `SpikeRollingState::validate_commit_line` 按实际 ISA 与 XLEN 校验。
        if opcode == 0x53 {
            let funct7 = (encoding >> 25) & 0x7f;
            if matches!(funct7, 0x50..=0x53 | 0x60..=0x63 | 0x70..=0x73) {
                return (rd != 0).then_some(ExpectedRegWrite::XReg(rd));
            }
        }
        None
    }
}

/// XLEN 相关提交完整性校验（在已知当前架构 XLEN 后、单步求值前执行）：
/// 1. RV32 拒绝非法 64 位原子指令（LR.D / SC.D / AMO*.D，funct3 == 3）；
/// 2. 压缩存储 `C.SD`/`C.SDSP`（RV64: 8B）与 `C.FSW`/`C.FSWSP`（RV32: 4B）精确单次写入宽度；
/// 3. 依赖 XLEN 的压缩指令目标寄存器写回：RV64 `C.LD`/`C.LDSP`/`C.ADDIW` 与 RV32 `C.JAL`/`C.FLW`/`C.FLWSP`。
/// 判断 CSR 编号是否为 RV32 专属的高 32 位 `*h` CSR 或奇数 `pmpcfg`（RV64 上不存在）。
fn is_rv32_only_csr_num(csr_num: u16) -> bool {
    matches!(
        csr_num,
        0x114
            | 0x154
            | 0x15d
            | 0x193
            | 0x214
            | 0x254
            | 0x25d
            | 0x310
            | 0x312
            | 0x313
            | 0x314
            | 0x318
            | 0x319
            | 0x31a
            | 0x31c..=0x31f
            | 0x354
            | 0x3a1
            | 0x3a3
            | 0x3a5
            | 0x3a7
            | 0x3a9
            | 0x3ab
            | 0x3ad
            | 0x3af
            | 0x612
            | 0x613
            | 0x614
            | 0x615
            | 0x618
            | 0x61a
            | 0x61c..=0x61f
            | 0x654
            | 0x655
            | 0x656
            | 0x657
            | 0x721
            | 0x722
            | 0x723..=0x73f
            | 0x757
            | 0xb80
            | 0xb82
            | 0xb83..=0xb9f
            | 0xc80
            | 0xc81
            | 0xc82
            | 0xc83..=0xc9f
    )
}

/// 判断 CSR 名称是否为 RV32 专属的高 32 位 `*h` CSR 或奇数 `pmpcfg`（含动态编号段 `mhpmevent*h`/`mhpmcounter*h`/`hpmcounter*h`）。
fn is_rv32_only_csr_name(name: &str) -> bool {
    matches!(
        name,
        "mstatush"
            | "menvcfgh"
            | "mseccfgh"
            | "henvcfgh"
            | "htimedeltah"
            | "mstateen0h"
            | "mstateen1h"
            | "mstateen2h"
            | "mstateen3h"
            | "hstateen0h"
            | "hstateen1h"
            | "hstateen2h"
            | "hstateen3h"
            | "mcyclecfgh"
            | "minstretcfgh"
            | "stimecmph"
            | "vstimecmph"
            | "spmpenh"
            | "hviprio1h"
            | "hviprio2h"
            | "miph"
            | "siph"
            | "hiph"
            | "hviph"
            | "vsiph"
            | "mieh"
            | "sieh"
            | "hieh"
            | "vsieh"
            | "medelegh"
            | "midelegh"
            | "hedelegh"
            | "hidelegh"
            | "mvienh"
            | "hvienh"
            | "mviph"
            | "mcycleh"
            | "minstreth"
            | "cycleh"
            | "timeh"
            | "instreth"
    ) || name.strip_prefix("pmpcfg").and_then(|s| s.parse::<u16>().ok()).is_some_and(|n| n < 16 && (n & 1) == 1)
        || name
            .strip_prefix("mhpmevent")
            .or_else(|| name.strip_prefix("mhpmcounter"))
            .or_else(|| name.strip_prefix("hpmcounter"))
            .and_then(|s| s.strip_suffix('h'))
            .and_then(|s| s.parse::<u16>().ok())
            .is_some_and(|n| (3..=31).contains(&n))
}

fn validate_commit_line_for_xlen(line: &SpikeCommitLine, xlen: u32) -> bool {
    if xlen == 64 {
        // RV64 不存在 RV32 专属的高 32 位 `*h` CSR：同时检查 CSR 指令编码目标与实际提交项。
        if line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7)
        {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            if is_rv32_only_csr_num(target_csr) {
                return false;
            }
        }
        for c in &line.commits {
            if let SpikeCommit::Csr(name, _) = c {
                if is_rv32_only_csr_name(name) {
                    return false;
                }
            }
        }
    }
    if xlen == 32 {
        // RV32 通用寄存器写回值须为合法 32 位无符号或按第 31 位符号扩展的 64 位表示（拒绝如 0x1_0000_0000 导致 SC 成败歧义）。
        for c in &line.commits {
            if let SpikeCommit::XReg(_, val) = c {
                let hi = *val >> 32;
                let sign = (*val >> 31) & 1;
                if !(hi == 0 || (hi == 0xffff_ffff && sign == 1)) {
                    return false;
                }
            }
        }
        // RV32 不存在 RV64 专属整数指令（OP-IMM-32/OP-32/LWU）、64 位原子指令（LR.D/SC.D/AMO*.D）或 HSV.D；
        // LD(0x03/3) 与 SD(0x23/3) 在 RV32 Zilsd 下合法（LD 写偶数寄存器对，SD 写 8 字节），由 SpikeRollingState 复核 Zilsd 开关。
        if line.width == 32 {
            let opcode = line.encoding & 0x7f;
            let funct3 = (line.encoding >> 12) & 0x7;
            if (matches!(opcode, 0x1b | 0x3b)
                && !lookup_riscv_p_ext_op(line.encoding).is_some_and(|f| (f & P_FLAG_RV32) != 0))
                || (opcode == 0x03 && funct3 == 6)
                || (opcode == 0x2f && funct3 == 3)
            {
                return false;
            }
            if opcode == 0x03 && funct3 == 3 {
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                if (rd & 1) != 0 {
                    return false;
                }
                let xregs_written: Vec<usize> = line
                    .commits
                    .iter()
                    .filter_map(|c| match c {
                        SpikeCommit::XReg(r, _) => Some(*r),
                        _ => None,
                    })
                    .collect();
                let has_freg = line.commits.iter().any(|c| matches!(c, SpikeCommit::FReg(..)));
                let ok = if rd == 0 {
                    xregs_written.is_empty() && !has_freg
                } else {
                    xregs_written.len() == 2
                        && xregs_written.contains(&rd)
                        && xregs_written.contains(&(rd + 1))
                        && !has_freg
                };
                if !ok {
                    return false;
                }
            }
            if opcode == 0x73 && funct3 == 4 {
                let funct7 = (line.encoding >> 25) & 0x7f;
                let rs2 = (line.encoding >> 20) & 0x1f;
                let rd = (line.encoding >> 7) & 0x1f;
                // RV32 不存在 RV64 专属 H 扩展访存：HSV.D (funct7=0x37, rd=0)、HLV.D (funct7=0x36, rs2=0)、HLV.WU (funct7=0x34, rs2=1)。
                // 保留合法的 RV32 HLV.W (funct7=0x34, rs2=0) 与 HLVX.WU (funct7=0x34, rs2=3)。
                if (funct7 == 0x37 && rd == 0) || (funct7 == 0x36 && rs2 == 0) || (funct7 == 0x34 && rs2 == 1) {
                    return false;
                }
            }
        }
    } else if xlen == 64 && line.width == 32 {
        // RV64 拒绝仅存在于 RV32 的 P 扩展指令（如双寄存器对 PSADDU.DB），并校验 LD (0x03/3) 单目标写回。
        if lookup_riscv_p_ext_op(line.encoding).is_some_and(|f| (f & P_FLAG_RV64) == 0) {
            return false;
        }
        let opcode = line.encoding & 0x7f;
        let funct3 = (line.encoding >> 12) & 0x7;
        if opcode == 0x03 && funct3 == 3 {
            let rd = ((line.encoding >> 7) & 0x1f) as usize;
            let xregs_written: Vec<usize> = line
                .commits
                .iter()
                .filter_map(|c| match c {
                    SpikeCommit::XReg(r, _) => Some(*r),
                    _ => None,
                })
                .collect();
            let has_freg = line.commits.iter().any(|c| matches!(c, SpikeCommit::FReg(..)));
            let ok = if rd == 0 {
                xregs_written.is_empty() && !has_freg
            } else {
                xregs_written.as_slice() == [rd] && !has_freg
            };
            if !ok {
                return false;
            }
        }
    }
    if line.width == 16 {
        let quad = line.encoding & 0x3;
        let funct3 = (line.encoding >> 13) & 0x7;
        // Spike `c_lwsp.h:2`: RV32/RV64 下 C.LWSP 的 rd == 0 均为非法编码。
        if quad == 2 && funct3 == 2 && ((line.encoding >> 7) & 0x1f) == 0 {
            return false;
        }
        // RV64 下 (0|2, 3|7) 为纯整数压缩访存 C.LD/C.LDSP/C.SD/C.SDSP，不允许携带任何 CSR 提交；
        // RV32 下 (0|2, 7) 为压缩浮点存储 C.FSW/C.FSWSP，绝不修改任何 CSR。
        if matches!((quad, funct3), (0 | 2, 7)) && line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(..))) {
            return false;
        }
        if xlen == 64
            && matches!((quad, funct3), (0 | 2, 3))
            && line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(..)))
        {
            return false;
        }
        if matches!((quad, funct3), (0 | 2, 7)) {
            let writes: Vec<usize> = line
                .commits
                .iter()
                .filter_map(|c| match c {
                    SpikeCommit::MemWrite(_, _, blen) => Some(*blen),
                    SpikeCommit::MemWriteWide(_, bytes) => Some(bytes.len()),
                    _ => None,
                })
                .collect();
            let ok = if xlen == 64 {
                writes.as_slice() == [8]
            } else {
                // RV32 下 (0|2, 7) 可为 C.FSW/C.FSWSP (4B) 或 Zclsd C.SD/C.SDSP (8B)，由 SpikeRollingState 按 ISA 复核。
                writes.as_slice() == [4] || writes.as_slice() == [8]
            };
            if !ok {
                return false;
            }
        }
        let expected_dest: Option<ExpectedRegWrite> = if xlen == 64 {
            match (quad, funct3) {
                (0, 3) => Some(ExpectedRegWrite::XReg((((line.encoding >> 2) & 7) + 8) as usize)), // C.LD
                (1, 1) | (2, 3) => {
                    let rd = ((line.encoding >> 7) & 0x1f) as usize;
                    if rd == 0 {
                        // Spike `c_ldsp.h:3` / `c_jal.h:7` (RV64 C.ADDIW): rd == 0 非法。
                        return false;
                    }
                    Some(ExpectedRegWrite::XReg(rd)) // C.ADDIW / C.LDSP
                }
                _ => None,
            }
        } else if xlen == 32 {
            match (quad, funct3) {
                (1, 1) => Some(ExpectedRegWrite::XReg(1)), // C.JAL -> x1
                // RV32 (0|2, 3) 可为 C.FLW/C.FLWSP (FReg) 或 Zclsd C.LD/C.LDSP (偶数 XRegPair)，至少须写回目标寄存器。
                (0 | 2, 3) => {
                    if !line.commits.iter().any(|c| matches!(c, SpikeCommit::FReg(..) | SpikeCommit::XReg(..))) {
                        return false;
                    }
                    None
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(dest) = expected_dest {
            let mut matched = false;
            for c in &line.commits {
                match (dest, c) {
                    (ExpectedRegWrite::XReg(rd), SpikeCommit::XReg(r, _)) if *r == rd => matched = true,
                    (ExpectedRegWrite::FReg(rd), SpikeCommit::FReg(r, _)) if *r == rd => matched = true,
                    (_, SpikeCommit::XReg(r, _)) if *r != 0 => return false,
                    (_, SpikeCommit::FReg(..)) => return false,
                    _ => {}
                }
            }
            if !matched {
                return false;
            }
        }
    }
    true
}

/// 统一判定 SC 指令的提交一致性与实际成败：
/// - 写提交至多 1 次，且若发生写提交则字节数必须精确等于指令规定宽度（`.W`=4B, `.D`=8B）；
/// - `rd != 0` 时要求恰好存在一次 `XReg(rd, v)` 提交，且 `v == 0` 与精确单次写严格一致；
/// - 缺失、重复、截短/超宽写入或矛盾均返回 `Err(())`。
fn extract_sc_commit_outcome(encoding: u32, width: u32, commits: &[SpikeCommit]) -> Result<Option<bool>, ()> {
    if !is_riscv_sc_encoding(encoding, width) {
        return Ok(None);
    }
    let Some(expected_bytes) = expected_riscv_sc_write_bytes(encoding, width) else {
        return Err(());
    };
    let writes: Vec<usize> = commits
        .iter()
        .filter_map(|c| match c {
            SpikeCommit::MemWrite(_, _, blen) => Some(*blen),
            SpikeCommit::MemWriteWide(_, bytes) => Some(bytes.len()),
            _ => None,
        })
        .collect();
    let has_any_write = !writes.is_empty();
    let has_exact_single_write = writes.as_slice() == [expected_bytes];
    let rd = ((encoding >> 7) & 0x1f) as usize;
    if rd == 0 {
        if has_any_write && !has_exact_single_write {
            return Err(());
        }
        return Ok(Some(has_exact_single_write));
    }
    let mut rd_vals = commits.iter().filter_map(|c| match c {
        SpikeCommit::XReg(r, v) if *r == rd => Some(*v),
        _ => None,
    });
    let Some(first_val) = rd_vals.next() else {
        return Err(());
    };
    if rd_vals.next().is_some() {
        // 同一条 SC 出现重复的目标寄存器提交（如同时写 1 与 0）视为损坏提交。
        return Err(());
    }
    match (first_val == 0, has_any_write, has_exact_single_write) {
        (true, true, true) => Ok(Some(true)),
        (false, false, false) => Ok(Some(false)),
        _ => Err(()),
    }
}

/// RISC-V `SC.W` / `SC.D`（opcode `0x2f`, funct5 `0x03`）。
fn is_riscv_sc_encoding(encoding: u32, width: u32) -> bool {
    width == 32 && (encoding & 0x7f) == 0x2f && ((encoding >> 27) & 0x1f) == 0x03
}

/// RISC-V `AMO*`（opcode `0x2f`, 排除 `LR(0x02)`、`SC(0x03)` 与 Zalasr 单向 `*.AQ`/`*.RL`）：退休且未陷入时必然产生读改写。
fn is_riscv_amo_encoding(encoding: u32, width: u32) -> bool {
    if width != 32 || (encoding & 0x7f) != 0x2f {
        return false;
    }
    if is_riscv_zalasr_load(encoding, 32) || is_riscv_zalasr_store(encoding, 32) {
        return false;
    }
    let funct5 = (encoding >> 27) & 0x1f;
    funct5 != 0x02 && funct5 != 0x03
}

fn classify_spike_commit_line(line: &str) -> SpikeLineParse {
    let trimmed = line.trim();
    let Some(after_core) = trimmed.strip_prefix("core") else {
        return SpikeLineParse::NotCommitLine;
    };
    let Some((core_id_part, after_colon)) = after_core.split_once(':') else {
        return SpikeLineParse::NotCommitLine;
    };
    let core_id = core_id_part.trim();
    if core_id.is_empty() || !core_id.bytes().all(|b| b.is_ascii_digit()) {
        return SpikeLineParse::NotCommitLine;
    }
    let after_colon = after_colon.trim();
    let mut tok_iter = after_colon.split_whitespace();
    let Some(first_tok) = tok_iter.next() else {
        return SpikeLineParse::NotCommitLine;
    };
    let second_tok = tok_iter.next();
    // 明确识别 Spike `-l` 反汇编行（必须满足 `core <id>: 0x<pc> (0x<enc>) <mnemonic>...` 结构）、
    // 符号横幅（`>>>>`）与异常附加信息行（`tval`/`epc`/`exception`/`interrupt`）。
    // 若首 token 为 `0x...`、次 token 为 `(0x...)`，但剩余载荷为空或符合寄存器/CSR/内存提交语法
    // （如缺失特权级字段的损坏提交 `core 0: 0x80000000 (0x00500093) x1 0x5`），
    // 不得归为反汇编行，交由下方判为 `MalformedCommitLine`。
    let has_pc_enc_prefix = (first_tok.starts_with("0x") || first_tok.starts_with("0X"))
        && second_tok.is_some_and(|t| (t.starts_with("(0x") || t.starts_with("(0X")) && t.ends_with(')'));
    let is_disasm_line = if has_pc_enc_prefix {
        let rest: Vec<&str> = tok_iter.clone().collect();
        let looks_like_commit_payload = match rest.first().copied() {
            None => true,
            Some("mem") => rest.get(1).is_some_and(|t| t.starts_with("0x") || t.starts_with("0X")),
            Some(t) if matches!(t, "x" | "f" | "v") => {
                rest.get(1).is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            }
            Some(t)
                if t.starts_with('c')
                    && t.find('_').is_some_and(|idx| idx > 1 && t[1..idx].bytes().all(|b| b.is_ascii_digit())) =>
            {
                true
            }
            Some(t)
                if t.len() >= 2
                    && matches!(t.as_bytes()[0], b'x' | b'f' | b'v')
                    && t[1..].bytes().all(|b| b.is_ascii_digit()) =>
            {
                true
            }
            _ => false,
        };
        !looks_like_commit_payload
    } else {
        false
    };
    let is_executed_summary = first_tok == "Executed"
        && second_tok.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        && tok_iter.clone().next() == Some("times")
        && tok_iter.clone().nth(1).is_none();
    if is_disasm_line
        || is_executed_summary
        || first_tok.starts_with(">>>>")
        || matches!(first_tok, "tval" | "epc" | "exception" | "interrupt")
    {
        return SpikeLineParse::NotCommitLine;
    }
    match parse_spike_commit_after_colon(after_colon) {
        Some(parsed) => SpikeLineParse::Parsed(parsed),
        None => SpikeLineParse::MalformedCommitLine,
    }
}

/// 解析 Spike `--log-commits` 单行输出：
/// 兼容连续格式（`x1 0x...`、`f2 0x...`）与 `%c%2d` 空格填充格式（`x 1 0x...`、`f 2 0x...`）。
pub fn parse_spike_commit_line(line: &str) -> Option<SpikeCommitLine> {
    match classify_spike_commit_line(line) {
        SpikeLineParse::Parsed(parsed) => Some(parsed),
        SpikeLineParse::NotCommitLine | SpikeLineParse::MalformedCommitLine => None,
    }
}

fn parse_spike_commit_after_colon(after_colon: &str) -> Option<SpikeCommitLine> {
    let mut tokens = after_colon.split_whitespace();
    let priv_tok = tokens.next()?;
    let privilege: u8 = priv_tok.parse().ok()?;
    if !matches!(privilege, 0 | 1 | 3) {
        return None;
    }
    let pc = parse_hex_u64(tokens.next()?)?;
    let enc_tok = tokens.next()?;
    let enc_inner = enc_tok.strip_prefix('(')?.strip_suffix(')')?;
    let enc_hex = enc_inner.strip_prefix("0x").or_else(|| enc_inner.strip_prefix("0X"))?;
    if enc_hex.is_empty() || enc_hex.len() > 8 || !enc_hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let encoding = u32::from_str_radix(enc_hex, 16).ok()?;
    // 交叉校验十六进制编码长度与 RISC-V 低位长度标记（Spike 固定零填充 16 位为 4 位十六进制、32 位为 8 位十六进制）：
    // - 低 2 位 != 0b11 为 16 位压缩指令（必须恰好 4 位十六进制且值 <= 0xffff）；
    // - 低 2 位 == 0b11 且低 5 位 != 0b11111 为 32 位指令（必须恰好 8 位十六进制，拒绝截短的如 `0x0500093`）；
    // - 低 5 位 == 0b11111 为 >32 位指令（暂不支持，按损坏提交拒绝）。
    let width = if (encoding & 0x3) != 0x3 {
        if enc_hex.len() != 4 || encoding > 0xffff {
            return None;
        }
        16
    } else if (encoding & 0x1f) == 0x1f {
        return None;
    } else {
        if enc_hex.len() != 8 {
            return None;
        }
        32
    };

    let rest: Vec<&str> = tokens.collect();
    let mut commits = Vec::new();
    let mut written_csr_commits: Vec<(u16, u64)> = Vec::new();
    let mut unparsed_commits = 0usize;
    let mut i = 0usize;
    while i < rest.len() {
        let tok = rest[i];
        // 兼容空格填充形式：`x 1 0x...` / `f 2 0x...`
        if (tok == "x" || tok == "f") && i + 2 < rest.len() {
            if let Ok(reg_idx) = rest[i + 1].parse::<usize>() {
                if reg_idx < 32 {
                    if let Some(val) = parse_hex_u64(rest[i + 2]) {
                        if tok == "x" {
                            commits.push(SpikeCommit::XReg(reg_idx, val));
                        } else {
                            commits.push(SpikeCommit::FReg(reg_idx, val));
                        }
                        i += 3;
                        continue;
                    }
                }
            }
            unparsed_commits += 1;
            i += 1;
            continue;
        }
        // 连续形式：`x1 0x...` / `f12 0x...`
        if let Some(reg_idx_str) = tok.strip_prefix('x') {
            if let Ok(reg_idx) = reg_idx_str.parse::<usize>() {
                if reg_idx < 32 {
                    if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                        commits.push(SpikeCommit::XReg(reg_idx, val));
                        i += 2;
                        continue;
                    }
                }
            }
            unparsed_commits += 1;
            i += 1;
            continue;
        }
        if let Some(reg_idx_str) = tok.strip_prefix('f') {
            if let Ok(reg_idx) = reg_idx_str.parse::<usize>() {
                if reg_idx < 32 {
                    if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                        commits.push(SpikeCommit::FReg(reg_idx, val));
                        i += 2;
                        continue;
                    }
                }
            }
            unparsed_commits += 1;
            i += 1;
            continue;
        }
        if tok == "mem" {
            if let Some(addr) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                if let Some(val_tok) = rest.get(i + 2) {
                    if let Some(hex) = val_tok.strip_prefix("0x").or_else(|| val_tok.strip_prefix("0X")) {
                        // Spike `execute.cc` 始终按完整字节固定偶数位十六进制输出内存写值，拒绝奇数位截短十六进制字符串。
                        if hex.is_empty() || hex.len() % 2 == 1 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                            unparsed_commits += 1;
                            i += 3;
                            continue;
                        }
                        if let Some(val) = parse_hex_u64(val_tok) {
                            let byte_len = (hex.len() / 2).clamp(1, 8);
                            if addr.checked_add((byte_len as u64).saturating_sub(1)).is_none() {
                                unparsed_commits += 1;
                                i += 3;
                                continue;
                            }
                            commits.push(SpikeCommit::MemWrite(addr, val, byte_len));
                            i += 3;
                            continue;
                        }
                        // 超宽偶数位十六进制内存写（>16 位十六进制数字）：按小端字节序列精确解析，绝不误判为 MemRead。
                        let mut le_bytes = Vec::with_capacity(hex.len() / 2);
                        let mut pos = hex.len();
                        while pos >= 2 {
                            pos -= 2;
                            if let Ok(byte) = u8::from_str_radix(&hex[pos..pos + 2], 16) {
                                le_bytes.push(byte);
                            }
                        }
                        if addr.checked_add((le_bytes.len() as u64).saturating_sub(1)).is_none() {
                            unparsed_commits += 1;
                            i += 3;
                            continue;
                        }
                        commits.push(SpikeCommit::MemWriteWide(addr, le_bytes));
                        i += 3;
                        continue;
                    }
                }
                if is_riscv_store_encoding(encoding, width)
                    || is_riscv_sc_encoding(encoding, width)
                    || is_riscv_cbo_zero(encoding, width)
                {
                    // 明确属于存储、SC 或 CBO.ZERO 指令却缺失写值：记入 unparsed_commits 并阻断后续重放，绝不误判为 MemRead。
                    unparsed_commits += 1;
                    i += 2;
                    continue;
                }
                commits.push(SpikeCommit::MemRead(addr));
                i += 2;
                continue;
            }
            unparsed_commits += 1;
            i += 1;
            continue;
        }
        if let Some(rest_csr) = tok.strip_prefix('c') {
            if let Some((num_part, csr_name)) = rest_csr.split_once('_') {
                if !num_part.is_empty() && num_part.bytes().all(|b| b.is_ascii_digit()) && !csr_name.is_empty() {
                    if let Ok(csr_num) = num_part.parse::<u16>() {
                        if csr_num <= 0xfff && csr_num_matches_name(csr_num, csr_name) {
                            if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                                written_csr_commits.push((csr_num, val));
                                // 未知/自定义 CSR 编号隔离到独立命名空间，杜绝覆写任何架构或模型内部寄存器前态。
                                let state_key = if canonical_standard_csr_name(csr_num).is_some()
                                    && !(csr_num == 0x017 && csr_name == "unknown-csr")
                                {
                                    csr_name.to_owned()
                                } else {
                                    format!("__custom_csr_{csr_num:#x}_{csr_name}")
                                };
                                commits.push(SpikeCommit::Csr(state_key, val));
                                i += 2;
                                continue;
                            }
                        }
                    }
                }
            }
            unparsed_commits += 1;
            i += 1;
            continue;
        }
        // 其他未识别写入 token（如向量/非标准扩展输出）显式记账，避免静默忽略。
        unparsed_commits += 1;
        i += 1;
    }

    let write_byte_lens: Vec<usize> = commits
        .iter()
        .filter_map(|c| match c {
            SpikeCommit::MemWrite(_, _, blen) => Some(*blen),
            SpikeCommit::MemWriteWide(_, bytes) => Some(bytes.len()),
            _ => None,
        })
        .collect();
    if unparsed_commits == 0 {
        // 校验通用/浮点寄存器重复提交（单条标量指令不得重复写回同一非零目标寄存器）。
        let mut seen_xregs = [false; 32];
        let mut seen_fregs = [false; 32];
        let mut dup_reg = false;
        for c in &commits {
            match c {
                SpikeCommit::XReg(r, _) if *r != 0 && *r < 32 => {
                    if seen_xregs[*r] {
                        dup_reg = true;
                        break;
                    }
                    seen_xregs[*r] = true;
                }
                SpikeCommit::FReg(r, _) if *r < 32 => {
                    if seen_fregs[*r] {
                        dup_reg = true;
                        break;
                    }
                    seen_fregs[*r] = true;
                }
                _ => {}
            }
        }
        if dup_reg {
            unparsed_commits += 1;
        } else if let Some(expected) = expected_riscv_guaranteed_dest(encoding, width) {
            let x_count = seen_xregs.iter().filter(|&&b| b).count();
            let f_count = seen_fregs.iter().filter(|&&b| b).count();
            let ok = match expected {
                ExpectedRegWrite::XReg(rd) => seen_xregs[rd] && x_count == 1 && f_count == 0,
                ExpectedRegWrite::XRegPair(rd_p) => {
                    if rd_p == 0 {
                        x_count == 0 && f_count == 0
                    } else {
                        rd_p + 1 < 32 && seen_xregs[rd_p] && seen_xregs[rd_p + 1] && x_count == 2 && f_count == 0
                    }
                }
                ExpectedRegWrite::FReg(rd) => seen_fregs[rd] && f_count == 1 && x_count == 0,
            };
            if !ok {
                unparsed_commits += 1;
            }
        } else if is_riscv_guaranteed_no_reg_write(encoding, width)
            && (seen_xregs.iter().any(|&b| b) || seen_fregs.iter().any(|&b| b))
        {
            unparsed_commits += 1;
        }
    }
    if unparsed_commits == 0 && !write_byte_lens.is_empty() && is_riscv_guaranteed_no_mem_write(encoding, width) {
        unparsed_commits += 1;
    }
    if unparsed_commits == 0 && width == 32 {
        let opcode = encoding & 0x7f;
        let funct3 = (encoding >> 12) & 0x7;
        // 所有非配置类向量指令（0x57 funct3!=7、0x77 向量加密、0x07/0x27 funct3 不在 1..=4 的向量访存）：
        // 当前滚动前态未跟踪向量寄存器堆 vr0..vr31，统一保守拒绝以阻断不可信重放。
        if (opcode == 0x57 && funct3 != 7)
            || opcode == 0x77
            || (matches!(opcode, 0x07 | 0x27) && !matches!(funct3, 1..=4))
        {
            unparsed_commits += 1;
        }
    }
    if unparsed_commits == 0 && is_riscv_vector_config(encoding, width) {
        // VSETVLI/VSETIVLI/VSETVL 一致性校验：若提交了 vstart 须为 0；若 rd != 0 且提交了 vl 须等于 rd 写回值；
        // 对 VSETIVLI 静态核验有效 vl <= uimm AVL。
        let rd = ((encoding >> 7) & 0x1f) as usize;
        let vstart_bad = written_csr_commits.iter().any(|&(n, v)| n == 0x008 && v != 0);
        let rd_val = if rd != 0 {
            commits.iter().find_map(|c| match c {
                SpikeCommit::XReg(r, v) if *r == rd => Some(*v),
                _ => None,
            })
        } else {
            None
        };
        let vl_val = written_csr_commits.iter().find_map(|&(n, v)| (n == 0xc20).then_some(v));
        let vl_mismatch = matches!((rd_val, vl_val), (Some(rv), Some(vv)) if rv != vv);
        let effective_vl = vl_val.or(rd_val);
        let vsetivli_avl_bad =
            ((encoding >> 30) == 0b11) && effective_vl.is_some_and(|v| v > u64::from((encoding >> 15) & 0x1f));
        if vstart_bad || vl_mismatch || vsetivli_avl_bad {
            unparsed_commits += 1;
        }
    }
    if unparsed_commits == 0 && !written_csr_commits.is_empty() {
        // 1. 拒绝同编号重复 CSR 提交与父子组合视图（fcsr/fflags/frm、vcsr/vxsat/vxrm）重叠位矛盾。
        let mut seen_csr_map: HashMap<u16, u64> = HashMap::with_capacity(written_csr_commits.len());
        let mut csr_conflict = false;
        for &(num, val) in &written_csr_commits {
            if seen_csr_map.insert(num, val).is_some() {
                csr_conflict = true;
                break;
            }
        }
        if !csr_conflict {
            if let Some(&fcsr_v) = seen_csr_map.get(&0x003) {
                if seen_csr_map.get(&0x001).is_some_and(|&v| (v & 0x1f) != (fcsr_v & 0x1f))
                    || seen_csr_map.get(&0x002).is_some_and(|&v| (v & 0x7) != ((fcsr_v >> 5) & 0x7))
                {
                    csr_conflict = true;
                }
            }
            if let Some(&vcsr_v) = seen_csr_map.get(&0x00f) {
                if seen_csr_map.get(&0x009).is_some_and(|&v| (v & 0x1) != (vcsr_v & 0x1))
                    || seen_csr_map.get(&0x00a).is_some_and(|&v| (v & 0x3) != ((vcsr_v >> 1) & 0x3))
                {
                    csr_conflict = true;
                }
            }
        }
        // 2. 拒绝已知绝不修改 CSR 的标量整数/访存/分支/原子指令凭空携带 CSR 提交，以及浮点指令携带非 FP/状态 CSR。
        if !csr_conflict {
            if width == 32 {
                let opcode = encoding & 0x7f;
                let funct3 = (encoding >> 12) & 0x7;
                if matches!(opcode, 0x37 | 0x17 | 0x6f | 0x67 | 0x63 | 0x03 | 0x23 | 0x13 | 0x33 | 0x0f | 0x2f) {
                    csr_conflict = true;
                } else if matches!(opcode, 0x1b | 0x3b) {
                    // 仅 Spike 精确 P 扩展饱和运算允许携带 vxsat(0x009) 以及（当启用向量扩展时）状态置脏 CSR 提交。
                    if !is_riscv_p_ext_vxsat_op(encoding, 32)
                        || written_csr_commits.iter().any(|&(n, _)| !matches!(n, 0x009 | 0x100 | 0x200 | 0x300))
                    {
                        csr_conflict = true;
                    }
                } else if opcode == 0x73 {
                    if funct3 == 0 {
                        // SYSTEM 特权指令（funct3 == 0）：仅特权返回指令允许对应状态 CSR 更新，WFI/SFENCE.VMA/HFENCE.*/SINVAL.*/ECALL/EBREAK 等绝不写 CSR。
                        let allowed = match encoding {
                            0x3020_0073 => written_csr_commits.iter().all(|&(n, _)| matches!(n, 0x200 | 0x300 | 0x310)), // MRET（mstatus / RV32 mstatush / 返回 VU 态 vsstatus）
                            0x1020_0073 => {
                                written_csr_commits.iter().all(|&(n, _)| matches!(n, 0x100 | 0x200 | 0x300 | 0x600))
                            } // SRET
                            0x7020_0073 => {
                                written_csr_commits.iter().all(|&(n, _)| matches!(n, 0x200 | 0x300 | 0x310 | 0x744))
                            } // MNRET（mstatus / RV32 mstatush / 返回 VU 态 vsstatus / mnstatus）
                            0x7b20_0073 => written_csr_commits.iter().all(|&(n, _)| matches!(n, 0x200 | 0x300 | 0x7b0)), // DRET（mstatus / 返回 VU 态 vsstatus / dcsr）
                            _ => false,
                        };
                        if !allowed {
                            csr_conflict = true;
                        }
                    } else if funct3 == 4 {
                        // H 扩展 HLV/HSV 绝不写 CSR。
                        csr_conflict = true;
                    } else if !is_riscv_guaranteed_csr_write(encoding, 32) {
                        // 只读 CSR 操作（rs1/uimm == 0 的 CSRRS/CSRRC/CSRRSI/CSRRCI）绝不写 CSR。
                        csr_conflict = true;
                    } else {
                        let target_csr = ((encoding >> 20) & 0xfff) as u16;
                        let vs_alt = (privilege == 1).then(|| virtualized_s_to_vs_csr(target_csr)).flatten();
                        // 显式写只读 CSR 地址（csr[11:10] == 0b11，如 vl/vtype/cycle/mvendorid）必然非法；
                        // privilege == 1 写 S 态 CSR 时允许静态放行其 VS 态映射目标，具体按当前 V 标志在 validate_commit_line 复核。
                        let commits_ok = written_csr_commits.iter().all(|&(n, _)| {
                            csr_write_commit_allowed(target_csr, n)
                                || vs_alt.is_some_and(|vs| csr_write_commit_allowed(vs, n))
                                // Sspmp 下 mireg/mireg2/sireg/sireg2 代理到 spmpaddr/spmpcfg 时 Spike 以内部偏移 0..63 打印 CSR 编号，延迟到滚动状态校验。
                                || (matches!(target_csr, 0x351 | 0x352 | 0x151 | 0x152) && n < 64)
                        });
                        if (target_csr >> 10) == 0b11 || !commits_ok {
                            csr_conflict = true;
                        }
                    }
                } else if is_riscv_vector_config(encoding, 32) {
                    // 向量配置指令 vsetvl[i]/vsetivli 允许更新 vl/vtype/vstart、VS 脏位(mstatus/sstatus/vsstatus)
                    // 以及启用 Zvtbase 时的 mtype(0xc23) 清零（在 validate_commit_line 按 ISA 复核）。
                    if written_csr_commits
                        .iter()
                        .any(|&(n, _)| !matches!(n, 0x008 | 0x100 | 0x200 | 0x300 | 0xc20 | 0xc21 | 0xc23))
                    {
                        csr_conflict = true;
                    }
                } else if let Some(mkind) = classify_riscv_matrix_config(encoding, 32) {
                    // Spike `insns/mset*.h` 与 `vector_unit.cc:35-102`：五种 MSET 均写 vstart=0；
                    // MSETMTYPE[I]/MSETTN 还可写 vl/vtype/mtype，MSETTK/MSETTM 仅写 mtype/vstart/状态脏位。
                    let allowed = match mkind {
                        MatrixConfigKind::MsetMtype | MatrixConfigKind::MsetMtypei | MatrixConfigKind::MsetTn => {
                            written_csr_commits
                                .iter()
                                .all(|&(n, _)| matches!(n, 0x008 | 0x100 | 0x200 | 0x300 | 0xc20 | 0xc21 | 0xc23))
                        }
                        MatrixConfigKind::MsetTk | MatrixConfigKind::MsetTm => {
                            written_csr_commits.iter().all(|&(n, _)| matches!(n, 0x008 | 0x100 | 0x200 | 0x300 | 0xc23))
                        }
                    };
                    if !allowed {
                        csr_conflict = true;
                    }
                } else if opcode == 0x27 && matches!(funct3, 1..=4) {
                    // 标量浮点存储（FSH/FSW/FSD/FSQ）绝不修改 fflags/fcsr/mstatus。
                    csr_conflict = true;
                } else if opcode == 0x07 && matches!(funct3, 1..=4) {
                    // 标量浮点加载（FLH/FLW/FLD/FLQ）仅允许置 FS 脏位（mstatus/sstatus/vsstatus），绝不修改 fflags/fcsr。
                    if written_csr_commits.iter().any(|&(n, _)| !matches!(n, 0x100 | 0x200 | 0x300)) {
                        csr_conflict = true;
                    }
                } else if matches!(opcode, 0x43 | 0x47 | 0x4b | 0x4f | 0x53) {
                    if written_csr_commits.iter().any(|&(n, _)| !matches!(n, 0x001 | 0x003 | 0x100 | 0x200 | 0x300)) {
                        csr_conflict = true;
                    }
                }
            } else {
                let quad = encoding & 0x3;
                let funct3 = (encoding >> 13) & 0x7;
                // 压缩浮点存储 C.FSD/C.FSDSP (5) 绝不修改 CSR；压缩浮点加载 C.FLD/C.FLDSP (1) 及 RV32 C.FLW/C.FLWSP (3) 仅允许 FS 脏位(mstatus/sstatus/vsstatus)。
                let maybe_fp_load_c = matches!((quad, funct3), (0 | 2, 1 | 3));
                if !maybe_fp_load_c {
                    csr_conflict = true;
                } else if written_csr_commits.iter().any(|&(n, _)| !matches!(n, 0x100 | 0x200 | 0x300)) {
                    csr_conflict = true;
                }
            }
        }
        if csr_conflict {
            unparsed_commits += 1;
        }
    }
    let written_csr_nums: Vec<u16> = written_csr_commits.iter().map(|&(n, _)| n).collect();
    if unparsed_commits == 0 {
        let is_guaranteed_mem_read = if width == 32 {
            let opcode = encoding & 0x7f;
            let funct3 = (encoding >> 12) & 0x7;
            let funct5 = (encoding >> 27) & 0x1f;
            let funct7 = (encoding >> 25) & 0x7f;
            (opcode == 0x03 && matches!(funct3, 0..=6))
                || (opcode == 0x07 && matches!(funct3, 1..=4))
                || (opcode == 0x2f && funct5 == 0x02)
                || is_riscv_zalasr_load(encoding, 32)
                || is_riscv_amo_encoding(encoding, 32)
                || (opcode == 0x73 && funct3 == 4 && matches!(funct7, 0x30 | 0x32 | 0x34 | 0x36))
        } else {
            let quad = encoding & 0x3;
            let funct3 = (encoding >> 13) & 0x7;
            let is_zcb_load = quad == 0 && funct3 == 4 && matches!((encoding >> 10) & 0x3f, 0b100000 | 0b100001);
            matches!((quad, funct3), (0 | 2, 1 | 2 | 3)) || is_zcb_load
        };
        if is_guaranteed_mem_read && !commits.iter().any(|c| matches!(c, SpikeCommit::MemRead(_))) {
            unparsed_commits += 1;
        }
        if is_riscv_zalasr_load(encoding, width)
            && commits.iter().filter(|c| matches!(c, SpikeCommit::MemRead(_))).count() != 1
        {
            unparsed_commits += 1;
        }
        if is_riscv_zalasr_store(encoding, width) && commits.iter().any(|c| matches!(c, SpikeCommit::MemRead(_))) {
            unparsed_commits += 1;
        }
    }
    if unparsed_commits == 0 {
        let is_xlen_dep_cstore = width == 16 && matches!(encoding & 0x3, 0 | 2) && ((encoding >> 13) & 0x7) == 7;
        if let Some(expected_bytes) = expected_riscv_scalar_store_bytes(encoding, width) {
            if is_xlen_dep_cstore {
                // `C.SD`/`C.FSW` 精确宽度由 `validate_commit_line_for_xlen` 按 XLEN 校验；此处先要求恰好 1 次且 >= 4B。
                if write_byte_lens.len() != 1 || write_byte_lens[0] < expected_bytes {
                    unparsed_commits += 1;
                }
            } else if expected_bytes == 16 {
                // FSQ：接受单次 16B 写，或 Spike 按 reg_t 拆分的两段连续无重叠 8B 写。
                let single_16 = write_byte_lens.as_slice() == [16];
                let split_two_8 = if write_byte_lens.as_slice() == [8, 8] {
                    let mut addrs: Vec<u64> = commits
                        .iter()
                        .filter_map(|c| match c {
                            SpikeCommit::MemWrite(a, _, 8) => Some(*a),
                            SpikeCommit::MemWriteWide(a, b) if b.len() == 8 => Some(*a),
                            _ => None,
                        })
                        .collect();
                    addrs.sort_unstable();
                    addrs.len() == 2 && addrs[0].checked_add(8) == Some(addrs[1])
                } else {
                    false
                };
                if !single_16 && !split_two_8 {
                    unparsed_commits += 1;
                }
            } else if write_byte_lens.as_slice() != [expected_bytes] {
                // 固定宽度单次标量存储：缺失、截短、超宽或重复写均判为损坏提交。
                unparsed_commits += 1;
            }
        } else if is_riscv_amo_encoding(encoding, width) {
            let read_addrs: Vec<u64> = commits
                .iter()
                .filter_map(|c| match c {
                    SpikeCommit::MemRead(a) => Some(*a),
                    _ => None,
                })
                .collect();
            let write_addrs: Vec<u64> = commits
                .iter()
                .filter_map(|c| match c {
                    SpikeCommit::MemWrite(a, _, _) | SpikeCommit::MemWriteWide(a, _) => Some(*a),
                    _ => None,
                })
                .collect();
            match expected_riscv_amo_write_bytes(encoding, width) {
                Some(expected_amo_bytes)
                    if write_byte_lens.as_slice() == [expected_amo_bytes]
                        && read_addrs.len() == 1
                        && write_addrs.len() == 1
                        && read_addrs[0] == write_addrs[0] => {}
                // 未知/尚未支持的原子宽度（如 AMOCAS）、读写次数不符或读写地址不一致一律拒绝。
                _ => unparsed_commits += 1,
            }
        } else if extract_sc_commit_outcome(encoding, width, &commits).is_err() {
            unparsed_commits += 1;
        } else if is_riscv_cbo_zero(encoding, width) {
            let mut intervals: Vec<(u64, u64)> = Vec::new();
            let mut valid = true;
            for c in &commits {
                match c {
                    SpikeCommit::MemWrite(addr, val, blen) if *val == 0 && *blen > 0 => {
                        intervals.push((*addr, *blen as u64));
                    }
                    SpikeCommit::MemWriteWide(addr, bytes) if !bytes.is_empty() && bytes.iter().all(|&b| b == 0) => {
                        intervals.push((*addr, bytes.len() as u64));
                    }
                    SpikeCommit::MemWrite(..) | SpikeCommit::MemWriteWide(..) | SpikeCommit::MemRead(_) => {
                        valid = false;
                        break;
                    }
                    _ => {}
                }
            }
            if !valid || intervals.is_empty() {
                unparsed_commits += 1;
            } else {
                intervals.sort_unstable_by_key(|&(a, _)| a);
                let start = intervals[0].0;
                let mut total_len = 0u64;
                for (a, len) in intervals {
                    let Some(expected_addr) = start.checked_add(total_len) else {
                        valid = false;
                        break;
                    };
                    if a != expected_addr {
                        valid = false;
                        break;
                    }
                    let Some(next_total) = total_len.checked_add(len) else {
                        valid = false;
                        break;
                    };
                    total_len = next_total;
                }
                // Spike 默认 Zicboz 缓存块大小为 64 字节，要求连续无重叠且 64 字节对齐完整清零。
                const DEFAULT_CBO_ZERO_BLOCK_BYTES: u64 = 64;
                if !valid || total_len != DEFAULT_CBO_ZERO_BLOCK_BYTES || (start % DEFAULT_CBO_ZERO_BLOCK_BYTES) != 0 {
                    unparsed_commits += 1;
                }
            }
        } else if width == 32 && (encoding & 0x7f) == 0x73 && matches!((encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7) {
            let target_csr = ((encoding >> 20) & 0xfff) as u16;
            // 校验 CSR 最低访问特权级（csr[9:8]：0=U/S/M，1=S/M，2=HS/M，3=M）。
            let min_priv = ((target_csr >> 8) & 0x3) as u8;
            let priv_allowed = match min_priv {
                0 => true,
                1 | 2 => privilege >= 1,
                3 => privilege == 3,
                _ => false,
            };
            if !priv_allowed {
                unparsed_commits += 1;
            } else if is_riscv_guaranteed_csr_write(encoding, width) {
                let vs_alt = (privilege == 1).then(|| virtualized_s_to_vs_csr(target_csr)).flatten();
                let target_matched = csr_commit_matches_target(&written_csr_nums, target_csr)
                    || vs_alt.is_some_and(|vs| csr_commit_matches_target(&written_csr_nums, vs));
                if (target_csr >> 10) == 0b11 {
                    // 显式写只读 CSR（csr[11:10] == 0b11）直接阻断。
                    unparsed_commits += 1;
                } else if !target_matched
                    && !matches!(
                        target_csr,
                        0x301
                            | 0x316
                            | 0x151
                            | 0x152
                            | 0x351
                            | 0x352
                            | 0x3a0..=0x3ef
                            | 0x607
                            | 0x7a4
                            | 0xb03..=0xb1f
                            | 0xb83..=0xb9f
                    )
                {
                    // 缺失目标 CSR（或其合法别名/VS 映射）提交时阻断重放；
                    // `misa`(0x301)、`mpmpdeleg`(0x316)、`mireg2`(0x352 Sspmp 代理)、`pmpcfg0..15`/`pmpaddr0..63`(0x3a0..=0x3ef)、
                    // `hgeie`(0x607) 与 `mhpmcounter3..31[h]` 延迟到 `SpikeRollingState::validate_commit_line` 严格判定。
                    unparsed_commits += 1;
                }
            }
        }
    }

    Some(SpikeCommitLine { privilege, pc, encoding, width, commits, unparsed_commits })
}

/// 检测 Spike `-l --log-commits` 输出中的异常/中断/陷阱入口行
/// （如 `core   0: exception trap_..., epc 0x...` 或 `core   0: interrupt trap_..., epc 0x...`）。
pub fn is_spike_exception_line(line: &str) -> bool {
    line.trim().strip_prefix("core").and_then(|rest| rest.split_once(':')).is_some_and(|(_, body)| {
        let b = body.trim_start();
        b.starts_with("exception ") || b.starts_with("interrupt ")
    })
}

/// 从 ELF 的 `PT_LOAD` 段加载初始内存镜像（校验 `p_filesz <= p_memsz`、地址不溢出与总容量上限）。
pub fn load_elf_initial_memory(elf_path: &Path) -> Result<BTreeMap<u64, u8>, String> {
    const MAX_ELF_LOAD_BYTES: usize = 64 * 1024 * 1024;
    let bytes = fs::read(elf_path).map_err(|e| format!("读取 ELF {} 失败：{e}", elf_path.display()))?;
    let elf = Elf::parse(&bytes).map_err(|e| format!("解析 ELF {} 失败：{e}", elf_path.display()))?;
    // 与 Spike `fesvr/elfloader.cc` 一致：ET_DYN 镜像按默认 DRAM_BASE (0x8000_0000) 偏置装载。
    const SPIKE_DRAM_BASE: u64 = 0x8000_0000;
    let load_bias = if elf.header.e_type == goblin::elf::header::ET_DYN { SPIKE_DRAM_BASE } else { 0 };
    let mut mem = BTreeMap::new();
    let mut total_loaded = 0usize;
    for phdr in &elf.program_headers {
        if phdr.p_type != ph::PT_LOAD {
            continue;
        }
        if phdr.p_filesz > phdr.p_memsz {
            return Err(format!("ELF {} 的 PT_LOAD 段非法（p_filesz > p_memsz）", elf_path.display()));
        }
        let file_offset =
            usize::try_from(phdr.p_offset).map_err(|_| format!("ELF {} 段偏移溢出", elf_path.display()))?;
        let file_size =
            usize::try_from(phdr.p_filesz).map_err(|_| format!("ELF {} 段文件长度溢出", elf_path.display()))?;
        let mem_size =
            usize::try_from(phdr.p_memsz).map_err(|_| format!("ELF {} 段内存长度溢出", elf_path.display()))?;
        if file_offset.checked_add(file_size).is_none_or(|end| end > bytes.len()) {
            return Err(format!("ELF {} 的 PT_LOAD 段越界", elf_path.display()));
        }
        total_loaded = total_loaded
            .checked_add(mem_size)
            .filter(|&n| n <= MAX_ELF_LOAD_BYTES)
            .ok_or_else(|| format!("ELF {} 的 PT_LOAD 总内存超过安全上限（64 MiB）", elf_path.display()))?;
        let base_addr = phdr
            .p_paddr
            .checked_add(load_bias)
            .ok_or_else(|| format!("ELF {} 的 PT_LOAD 偏置地址溢出", elf_path.display()))?;
        if mem_size > 0 && base_addr.checked_add((mem_size - 1) as u64).is_none() {
            return Err(format!("ELF {} 的 PT_LOAD 装载地址溢出", elf_path.display()));
        }
        for (i, &b) in bytes[file_offset..file_offset + file_size].iter().enumerate() {
            mem.insert(base_addr + (i as u64), b);
        }
        for i in file_size..mem_size {
            mem.insert(base_addr + (i as u64), 0);
        }
    }
    Ok(mem)
}

/// 根据 Spike `--isa` 字符串判断是否启用了 Zfinx（含隐含 Zfinx 的 Zdinx/Zqinx/Zhinx/Zhinxmin；
/// 兼容 Spike `isa_parser.cc` 允许单字母扩展间带下划线及首个多字母扩展前省略下划线的格式，如 `rv64izfinx`、`rv64im_azfinx`）。
pub fn spike_isa_enables_zfinx(isa: &str) -> bool {
    let lower = isa.to_ascii_lowercase();
    let rest = lower.strip_prefix("rv64").or_else(|| lower.strip_prefix("rv32")).unwrap_or(&lower);
    let mut in_single_letter_prefix = true;
    for tok in rest.split('_') {
        let candidate = if in_single_letter_prefix {
            match tok.find(['z', 's', 'x']) {
                Some(pos) => {
                    in_single_letter_prefix = false;
                    &tok[pos..]
                }
                None => continue,
            }
        } else {
            tok
        };
        let base = candidate.trim_end_matches(|c: char| c.is_ascii_digit() || c == 'p');
        if matches!(base, "zfinx" | "zdinx" | "zqinx" | "zhinx" | "zhinxmin") {
            return true;
        }
    }
    false
}

/// 剥离 RISC-V 扩展名尾部的版本号后缀（如 `2p0`、`1p12`），绝不误删扩展名自身末尾字母（如 `sspmp`/`ssdbltrp`/`zcmop` 的 `p`）。
fn strip_isa_version_suffix(tok: &str) -> &str {
    let bytes = tok.as_bytes();
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1].is_ascii_digit() {
        end -= 1;
    }
    if end < bytes.len() && end >= 2 && bytes[end - 1] == b'p' && bytes[end - 2].is_ascii_digit() {
        end -= 1;
        while end > 0 && bytes[end - 1].is_ascii_digit() {
            end -= 1;
        }
    }
    &tok[..end]
}

/// 扫描单字母扩展段（对齐 Spike `disasm/isa_parser.cc:424-427`，跳过 `<digits>[p][<digits>]` 版本号，绝不将 `2p0` 或尾随 `2p` 误判为 P 扩展）。
fn push_single_letter_exts(part: &str, singles: &mut String) {
    let bytes = part.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() {
            singles.push(b as char);
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
                if i < bytes.len() && bytes[i] == b'p' {
                    i += 1;
                }
            }
        } else {
            i += 1;
        }
    }
}

/// 解析 Spike `--isa` 字符串，返回 `(single_letters, multi_letter_tokens)`（均转小写且剥离尾部版本号）。
fn parse_spike_isa_tokens(isa: &str) -> (String, Vec<String>) {
    let lower = isa.to_ascii_lowercase();
    let rest = lower.strip_prefix("rv64").or_else(|| lower.strip_prefix("rv32")).unwrap_or(&lower);
    let mut singles = String::new();
    let mut multis = Vec::new();
    let mut in_multi = false;
    for tok in rest.split('_') {
        if tok.is_empty() {
            continue;
        }
        if !in_multi {
            if let Some(pos) = tok.find(['z', 's', 'x']) {
                push_single_letter_exts(&tok[..pos], &mut singles);
                let ext = strip_isa_version_suffix(&tok[pos..]);
                if !ext.is_empty() {
                    multis.push(ext.to_owned());
                }
                in_multi = true;
            } else {
                push_single_letter_exts(tok, &mut singles);
            }
        } else {
            let ext = strip_isa_version_suffix(tok);
            if ext.len() == 1 && ext.bytes().all(|b| b.is_ascii_alphabetic()) {
                singles.push_str(ext);
            } else if !ext.is_empty() {
                multis.push(ext.to_owned());
            }
        }
    }
    (singles, multis)
}

/// 对齐 Spike `disasm/isa_parser.cc` 扩展依赖表，计算 Spike `--isa` 的单字母与多字母扩展传递闭包。
fn expand_spike_isa_closure(isa: &str) -> (HashSet<char>, HashSet<String>) {
    let (singles_str, multis_vec) = parse_spike_isa_tokens(isa);
    let mut singles: HashSet<char> = singles_str.chars().collect();
    let mut multis: HashSet<String> = multis_vec.into_iter().collect();
    let mut changed = true;
    while changed {
        changed = false;
        if singles.contains(&'g') {
            for c in ['i', 'm', 'a', 'f', 'd'] {
                changed |= singles.insert(c);
            }
        }
        if singles.contains(&'q') {
            changed |= singles.insert('d');
            changed |= singles.insert('f');
        }
        if singles.contains(&'d') {
            changed |= singles.insert('f');
        }
        if singles.contains(&'v') {
            changed |= multis.insert("zve64d".into());
        }
        let snapshot: Vec<String> = multis.iter().cloned().collect();
        for ext in snapshot {
            match ext.as_str() {
                "sha" => {
                    changed |= singles.insert('h');
                    for imp in ["shcounterenw", "shvstvala", "shtvala", "shvstvecd", "shvsatpa", "shgatpa"] {
                        changed |= multis.insert(imp.into());
                    }
                }
                "shcounterenw" | "shvstvala" | "shtvala" | "shvstvecd" | "shvsatpa" | "shgatpa" => {
                    changed |= singles.insert('h');
                }
                "zce" => {
                    changed |= multis.insert("zcb".into());
                    changed |= multis.insert("zcmp".into());
                    changed |= multis.insert("zcmt".into());
                }
                "zcb" | "zcmp" | "zcmt" | "zcmop" => {
                    changed |= multis.insert("zca".into());
                }
                "zcf" => {
                    changed |= singles.insert('f');
                    changed |= multis.insert("zca".into());
                }
                "zcd" => {
                    changed |= singles.insert('d');
                    changed |= multis.insert("zca".into());
                }
                "zclsd" => {
                    changed |= multis.insert("zilsd".into());
                    changed |= multis.insert("zca".into());
                }
                "zfh" => {
                    changed |= multis.insert("zfhmin".into());
                }
                "zfhmin" | "zfbfmin" => {
                    changed |= singles.insert('f');
                }
                "zvfh" => {
                    changed |= multis.insert("zvfhmin".into());
                    changed |= multis.insert("zfhmin".into());
                }
                "zvfhmin" | "zvfofp4min" | "zvfofp8min" => {
                    changed |= multis.insert("zve32f".into());
                }
                "zvfbfmin" | "zvfbfa" => {
                    changed |= multis.insert("zve32f".into());
                    changed |= multis.insert("zfbfmin".into());
                }
                "zvfbfwma" => {
                    changed |= multis.insert("zvfbfmin".into());
                    changed |= multis.insert("zfbfmin".into());
                }
                "zve64d" => {
                    changed |= singles.insert('d');
                    changed |= multis.insert("zve64f".into());
                }
                "zve64f" => {
                    changed |= singles.insert('f');
                    changed |= multis.insert("zve64x".into());
                    changed |= multis.insert("zve32f".into());
                }
                "zve32f" => {
                    changed |= singles.insert('f');
                    changed |= multis.insert("zve32x".into());
                }
                "smaia" => {
                    changed |= multis.insert("ssaia".into());
                    changed |= multis.insert("smcsrind".into());
                    changed |= multis.insert("sscsrind".into());
                }
                "ssaia" => {
                    changed |= multis.insert("sscsrind".into());
                }
                "sspmp" => {
                    changed |= multis.insert("smpmpdeleg".into());
                    changed |= multis.insert("smcsrind".into());
                    changed |= multis.insert("sscsrind".into());
                }
                "sstc" => {
                    changed |= multis.insert("zicntr".into());
                }
                "zvtbase" => {
                    changed |= multis.insert("zve32x".into());
                }
                "zvt8t" | "zvt8e" | "zvt16e" => {
                    changed |= multis.insert("zvtbase".into());
                }
                "zvt64e" => {
                    changed |= multis.insert("zvtbase".into());
                    changed |= multis.insert("zve64x".into());
                }
                "zvti8i32mm" => {
                    changed |= multis.insert("zvt8e".into());
                }
                "zvtofp8fmm" => {
                    changed |= multis.insert("zvt8e".into());
                    changed |= multis.insert("zve32f".into());
                }
                "zvtfp16fmm" | "zvtbf16fmm" => {
                    changed |= multis.insert("zvt16e".into());
                    changed |= multis.insert("zve32f".into());
                }
                "zvtfmm" => {
                    changed |= multis.insert("zvtbase".into());
                    changed |= multis.insert("zve32f".into());
                }
                "zvtdmm" => {
                    changed |= multis.insert("zvt64e".into());
                    changed |= multis.insert("zve64d".into());
                }
                "zvt16t" => {
                    changed |= multis.insert("zvt8t".into());
                }
                "zvt32t" => {
                    changed |= multis.insert("zvt16t".into());
                }
                "zvt64t" => {
                    changed |= multis.insert("zvt32t".into());
                }
                "zvt128t" => {
                    changed |= multis.insert("zvt64t".into());
                }
                "zvt256t" => {
                    changed |= multis.insert("zvt128t".into());
                }
                _ => {}
            }
        }
    }
    (singles, multis)
}

/// 根据 Spike `--isa` 字符串判断是否启用了 H（Hypervisor）扩展（含 `sha`/`shcounterenw` 等隐式启用关系，对齐 Spike `disasm/isa_parser.cc:105-113`）。
pub fn spike_isa_enables_h(isa: &str) -> bool {
    let (singles, _) = expand_spike_isa_closure(isa);
    singles.contains(&'h')
}

/// 根据 Spike `--isa` 字符串判断是否启用了 C（压缩指令）单字母扩展（用于首条 `misa` 访问 `rd=x0` 时的复位位证据）。
fn spike_isa_enables_c(isa: &str) -> bool {
    let (singles, _) = parse_spike_isa_tokens(isa);
    singles.bytes().any(|b| b == b'c')
}

/// 根据 Spike `--isa` 扩展传递闭包推导 FLEN（对齐 Spike `processor.h:273-276` 与 `isa_parser.cc`；受 64 位 Sail 模型上限约束，D/Q 为 64，仅 F 为 32）。
fn spike_isa_flen(isa: &str) -> u32 {
    let (singles, multis) = expand_spike_isa_closure(isa);
    if singles.contains(&'d') || singles.contains(&'q') || multis.contains("zdinx") || multis.contains("zqinx") {
        return 64;
    }
    if singles.contains(&'f') {
        32
    } else {
        64
    }
}

/// 根据 Spike `--isa` 扩展传递闭包推导向量 ELEN（仅 `zve32*` 闭包且无 `zve64*` 时为 32，否则 64）。
fn spike_isa_elen(isa: &str) -> u32 {
    let (_, multis) = expand_spike_isa_closure(isa);
    if multis.contains("zve64x") || multis.contains("zve64f") || multis.contains("zve64d") {
        return 64;
    }
    if multis.contains("zve32x") || multis.contains("zve32f") {
        return 32;
    }
    64
}

/// 根据 Spike `--isa` 扩展传递闭包推导允许 `vtype.altfmt=1` 的 SEW 位掩码（bit 0 = SEW 8, bit 1 = SEW 16，对齐 Spike `vector_unit.cc:118-145`）。
fn spike_isa_altfmt_sew_mask(isa: &str) -> u32 {
    let (_, multis) = expand_spike_isa_closure(isa);
    let mut mask = 0u32;
    for m in &multis {
        match m.as_str() {
            "zvqwbdota8i" | "zvfqwbdota8f" | "zvqwdota8i" | "zvfqwdota8f" | "zvfofp8min" | "zvti8i32mm"
            | "zvtofp8fmm" => mask |= 1 << 0,
            "zvqwbdota16i" | "zvfwbdota16bf" | "zvqwdota16i" | "zvfwdota16bf" | "zvtbf16fmm" => mask |= 1 << 1,
            "zvfbfa" => mask |= (1 << 0) | (1 << 1),
            _ => {}
        }
    }
    mask
}

/// 根据 Spike `--isa` 扩展传递闭包推导默认向量 VLEN（对齐 Spike `disasm/isa_parser.cc`：`v`>=128，`zve64*`>=64，`zve32*`>=32，`zvl<N>b`>=N）。
fn spike_isa_vlen(isa: &str) -> Option<u32> {
    let (singles, multis) = expand_spike_isa_closure(isa);
    let mut vlen = 0u32;
    if singles.contains(&'v') {
        vlen = vlen.max(128);
    }
    if multis.contains("zve64x") || multis.contains("zve64f") || multis.contains("zve64d") {
        vlen = vlen.max(64);
    }
    if multis.contains("zve32x") || multis.contains("zve32f") {
        vlen = vlen.max(32);
    }
    for m in &multis {
        if let Some(rest) = m.strip_prefix("zvl").and_then(|s| s.strip_suffix('b')) {
            if let Ok(bits) = rest.parse::<u32>() {
                if bits >= 32 && bits.is_power_of_two() {
                    vlen = vlen.max(bits);
                }
            }
        }
    }
    (vlen > 0).then_some(vlen)
}

/// Spike 滚动架构状态（单份原地更新，零逐拍内存拷贝；所有 RISC-V 寄存器/特权级命名映射均收敛在此适配层）。
pub struct SpikeRollingState {
    pub xlen: u32,
    /// 当前 Spike `--isa` 推导的模型浮点寄存器位宽 FLEN（32 或 64）。
    pub flen: u32,
    /// 当前 Spike `--isa` 推导的向量元素最大位宽 ELEN（32 或 64）。
    pub elen: u32,
    /// 当前 Spike `--isa` 推导的向量寄存器位宽 VLEN（用于核验 `VSET*VL*` 的 VLMAX）。
    pub vlen: Option<u32>,
    /// 已实现的 PMP 项数（对齐 Spike `cfg.cc:42` 默认 16 项，超出范围的 `pmpcfg` 写入合法无提交，`pmpaddr` 写 0）。
    pub pmp_regions: usize,
    /// `mpmpdeleg` 缩减 PMP 项数时被 Spike 从 `csrmap` 删除而不可访问的 `pmpaddr` 索引标记。
    pub pmp_unmapped: [bool; 64],
    /// 逐项跟踪 PMP/SPMP 原始 16 位底层配置（含 L/A/R/W/X 及 SPMP 高字节），按 Spike `csrs.cc:255-259` 精确重建 `pmpcfg*`。
    pub pmp_cfg_raw: [Option<u16>; 64],
    /// 按代理偏移 `off = 0..64` 独立跟踪 `spmpcfg_csr_t` 自身 10 位完整值（掩码 `0x39f`，`mpmpdeleg` 重建地址对象时不清空）。
    pub spmp_cfg_proxy_vals: [Option<u16>; 64],
    /// 是否启用 RV32 `Zilsd` / `Zclsd` 双字加载存储扩展及 `Zca` / `Zcf` 压缩扩展。
    pub zilsd_enabled: bool,
    pub zclsd_enabled: bool,
    pub zca_enabled: bool,
    pub zcf_enabled: bool,
    pub zcd_enabled: bool,
    pub zcb_enabled: bool,
    pub zcmop_enabled: bool,
    pub zicfiss_enabled: bool,
    pub m_ext_enabled: bool,
    pub zba_enabled: bool,
    pub zbb_enabled: bool,
    pub zcmp_enabled: bool,
    pub zcmt_enabled: bool,
    pub e_ext_enabled: bool,
    pub zalasr_enabled: bool,
    pub ssqosid_enabled: bool,
    /// 是否经由 `new_with_isa` 显式配置了 Spike ISA（用于区分复位态 VS=Off 与无 ISA 信息的通用单测）。
    pub isa_configured: bool,
    /// 是否启用向量扩展（`V`/`Zve*`/`Zvf*`/`Zvt*`）。
    pub vector_enabled: bool,
    /// 是否启用 P（Packed SIMD）扩展（单独启用 P 时 `vxsat` 不依赖 `mstatus.VS` 且不置脏 VS）。
    pub p_ext_enabled: bool,
    /// 是否启用 `Smpmpdeleg` 扩展（控制 `mpmpdeleg(0x316)` 访问能力）。
    pub smpmpdeleg_enabled: bool,
    /// 是否启用 `Sspmp` 扩展（控制 `mireg2(0x352)` 代理写入 `spmpcfg`）。
    pub sspmp_enabled: bool,
    /// 允许 `vtype.altfmt=1` 的 SEW 位掩码（bit 0 = SEW 8, bit 1 = SEW 16）。
    pub altfmt_sew_mask: u32,
    /// 当前 Spike `--isa` 是否启用了 Zfinx（Zfinx 下浮点 CSR 与浮点运算不依赖 `mstatus.FS` 且不置脏 FS/SD）。
    pub zfinx: bool,
    /// 当前 Spike `--isa` 是否可能启用 H（Hypervisor）扩展；为 `false` 时始终保持 `virtualized == Some(false)`。
    pub h_ext_enabled: bool,
    /// 是否启用 `Zicntr`（控制 `mcountinhibit`/`scountinhibit` 的 CY/IR 位可写性）。
    pub zicntr_enabled: bool,
    /// 是否启用 `Smcdeleg` 或 `Ssccfg`（控制 `scountinhibit(0x120)` 注册能力，对齐 Spike `csr_init.cc:451`）。
    pub scountinhibit_enabled: bool,
    /// 是否启用 `Smcdeleg`（控制 `sireg*` 的 0x40..=0x5f 间接代理）。
    pub smcdeleg_enabled: bool,
    /// 当前 Spike `--isa` 是否启用了 `Zihpm`（未启用时 `mhpmcounter3..31[h]` 为只读常量 0，写入被合法忽略）。
    pub zihpm_enabled: bool,
    /// 当前 Spike `--isa` 是否启用了 `Smaia`（控制 `mireg` 的 AIA 间接代理）。
    pub smaia_enabled: bool,
    /// 当前 Spike `--isa` 是否启用了 `Ssaia`/`Smaia`（未启用时 `hgeie` 写入可能无提交）。
    pub ssaia_enabled: bool,
    /// 是否启用 `Smcsrind` / `Sscsrind` / `Smstateen` / `Smcntrpmf` / `Sscofpmf`（控制间接 CSR 注册与权限检查）。
    pub smcsrind_enabled: bool,
    pub sscsrind_enabled: bool,
    pub smstateen_enabled: bool,
    pub smcntrpmf_enabled: bool,
    pub sscofpmf_enabled: bool,
    /// 当前 Spike `--isa` 是否启用了 `Zvtbase`（启用时向量配置指令会合法清零并记录 `mtype(0xc23)`，且支持 `sstatus.MS`）。
    pub zvtbase_enabled: bool,
    /// Zvt 矩阵子扩展与 TE（对齐 Spike `vector_unit.cc:55-64`、`isa_parser.cc:525-531`）。
    pub zvt8e_enabled: bool,
    pub zvt16e_enabled: bool,
    pub zvt64e_enabled: bool,
    pub zvtfp16fmm_enabled: bool,
    pub zvtbf16fmm_enabled: bool,
    pub zvti8i32mm_enabled: bool,
    pub zvtofp8fmm_enabled: bool,
    pub zvt_te: u32,
    /// `menvcfg.DTE` / `henvcfg.DTE` 关闭后底层 `SDT` 可能被隐藏为 1（使 `CSRRWI sstatus, 2` 合法清零 SIE）。
    pub hidden_sdt_possible: bool,
    pub hidden_vsdt_possible: bool,
    /// 从已确认的 Spike `--isa` 复位配置推导出的 `misa` 已知位掩码与值（如 H/C 位，在首次观测/写入 `misa` 前提供证据）。
    pub isa_misa_known_mask: u64,
    pub isa_misa_known_val: u64,
    /// 滚动跟踪 RISC-V H 扩展虚拟化模式标志 `V`（`Some(false)`=非虚拟化，`Some(true)`=VS/VU，`None`=未知）。
    pub virtualized: Option<bool>,
    pub xregs: [u64; 32],
    pub fregs: [u64; 32],
    pub csrs: BTreeMap<String, u64>,
    /// 尚未掌握完整值的 CSR 部分已知位域 `(known_mask, known_value)`（如仅观测到 `frm` 或 `fflags` 时的 `fcsr`）。
    pub partial_csrs: BTreeMap<String, (u64, u64)>,
    /// 被异常/陷阱入口隐式修改、在后续显式提交写回前值未知的 CSR 集合。
    pub invalidated_csrs: BTreeSet<String>,
    pub memory: BTreeMap<u64, u8>,
}

impl SpikeRollingState {
    pub fn new(xlen: u32, initial_memory: BTreeMap<u64, u8>) -> Self {
        Self {
            xlen,
            flen: 64,
            elen: 64,
            vlen: None,
            pmp_regions: 16,
            pmp_unmapped: [false; 64],
            pmp_cfg_raw: [None; 64],
            spmp_cfg_proxy_vals: [None; 64],
            zilsd_enabled: false,
            zclsd_enabled: false,
            zca_enabled: true,
            zcf_enabled: true,
            zcd_enabled: true,
            zcb_enabled: true,
            zcmop_enabled: true,
            zicfiss_enabled: true,
            m_ext_enabled: true,
            zba_enabled: true,
            zbb_enabled: true,
            zcmp_enabled: false,
            zcmt_enabled: false,
            e_ext_enabled: false,
            zalasr_enabled: true,
            ssqosid_enabled: false,
            isa_configured: false,
            vector_enabled: true,
            p_ext_enabled: false,
            smpmpdeleg_enabled: false,
            sspmp_enabled: false,
            altfmt_sew_mask: (1 << 0) | (1 << 1),
            zfinx: false,
            h_ext_enabled: true,
            zicntr_enabled: true,
            scountinhibit_enabled: true,
            smcdeleg_enabled: true,
            zihpm_enabled: true,
            smaia_enabled: true,
            ssaia_enabled: true,
            smcsrind_enabled: true,
            sscsrind_enabled: true,
            smstateen_enabled: false,
            smcntrpmf_enabled: true,
            sscofpmf_enabled: true,
            zvtbase_enabled: false,
            zvt8e_enabled: false,
            zvt16e_enabled: false,
            zvt64e_enabled: false,
            zvtfp16fmm_enabled: false,
            zvtbf16fmm_enabled: false,
            zvti8i32mm_enabled: false,
            zvtofp8fmm_enabled: false,
            zvt_te: 0,
            hidden_sdt_possible: false,
            hidden_vsdt_possible: false,
            isa_misa_known_mask: 0,
            isa_misa_known_val: 0,
            virtualized: Some(false),
            xregs: [0u64; 32],
            // 对齐 Spike `riscv/processor.cc:109` (`FPR.reset(freg(f32(-1)))`)：浮点寄存器复位值为全 1。
            fregs: [u64::MAX; 32],
            csrs: BTreeMap::new(),
            partial_csrs: BTreeMap::new(),
            invalidated_csrs: BTreeSet::new(),
            memory: initial_memory,
        }
    }

    pub fn new_with_isa(xlen: u32, initial_memory: BTreeMap<u64, u8>, spike_isa: &str) -> Self {
        let mut state = Self::new(xlen, initial_memory);
        let (singles, multis) = expand_spike_isa_closure(spike_isa);
        state.isa_configured = true;
        state.pmp_cfg_raw = [Some(0); 64];
        state.spmp_cfg_proxy_vals = [Some(0); 64];
        state.zilsd_enabled = multis.contains("zilsd");
        state.zclsd_enabled = multis.contains("zclsd");
        let c_en = spike_isa_enables_c(spike_isa);
        let f_en = singles.contains(&'f') || singles.contains(&'g');
        let d_en = singles.contains(&'d') || singles.contains(&'g');
        state.zca_enabled = c_en || multis.contains("zca");
        state.zcf_enabled = xlen == 32 && (multis.contains("zcf") || ((c_en || multis.contains("zce")) && f_en));
        state.zcd_enabled = multis.contains("zcd") || (c_en && d_en);
        state.zcb_enabled = multis.contains("zcb");
        state.zicfiss_enabled = multis.contains("zicfiss");
        // Spike `disasm/isa_parser.cc:286-312`: Zicfiss + Zca 隐式启用整个 Zcmop。
        state.zcmop_enabled = multis.contains("zcmop") || (state.zicfiss_enabled && state.zca_enabled);
        state.m_ext_enabled = singles.contains(&'m') || singles.contains(&'g') || multis.contains("zmmul");
        state.zba_enabled = singles.contains(&'b') || multis.contains("zba");
        state.zbb_enabled = singles.contains(&'b') || multis.contains("zbb");
        state.zcmp_enabled = multis.contains("zcmp");
        state.zcmt_enabled = multis.contains("zcmt");
        state.e_ext_enabled = singles.contains(&'e');
        state.zalasr_enabled = multis.contains("zalasr");
        state.ssqosid_enabled = multis.contains("ssqosid");
        state.vector_enabled = singles.contains(&'v') || multis.contains("zve32x") || multis.contains("zve64x");
        state.p_ext_enabled = singles.contains(&'p');
        state.smpmpdeleg_enabled = multis.contains("smpmpdeleg");
        state.sspmp_enabled = multis.contains("sspmp");
        state.flen = spike_isa_flen(spike_isa);
        state.elen = spike_isa_elen(spike_isa);
        state.vlen = spike_isa_vlen(spike_isa);
        state.altfmt_sew_mask = spike_isa_altfmt_sew_mask(spike_isa);
        state.zfinx = spike_isa_enables_zfinx(spike_isa);
        state.h_ext_enabled = spike_isa_enables_h(spike_isa);
        state.zicntr_enabled = multis.contains("zicntr");
        state.smcdeleg_enabled = multis.contains("smcdeleg");
        state.scountinhibit_enabled = multis.contains("smcdeleg") || multis.contains("ssccfg");
        state.zihpm_enabled = multis.contains("zihpm");
        state.smaia_enabled = multis.contains("smaia");
        state.ssaia_enabled = multis.contains("ssaia");
        state.smcsrind_enabled = multis.contains("smcsrind");
        state.sscsrind_enabled = multis.contains("sscsrind");
        state.smstateen_enabled = multis.contains("smstateen");
        state.smcntrpmf_enabled = multis.contains("smcntrpmf");
        state.sscofpmf_enabled = multis.contains("sscofpmf");
        state.zvtbase_enabled = multis.contains("zvtbase");
        state.zvt8e_enabled = multis.contains("zvt8e");
        state.zvt16e_enabled = multis.contains("zvt16e");
        state.zvt64e_enabled = multis.contains("zvt64e");
        state.zvtfp16fmm_enabled = multis.contains("zvtfp16fmm");
        state.zvtbf16fmm_enabled = multis.contains("zvtbf16fmm");
        state.zvti8i32mm_enabled = multis.contains("zvti8i32mm");
        state.zvtofp8fmm_enabled = multis.contains("zvtofp8fmm");
        state.zvt_te = if multis.contains("zvt256t") {
            256
        } else if multis.contains("zvt128t") {
            128
        } else if multis.contains("zvt64t") {
            64
        } else if multis.contains("zvt32t") {
            32
        } else if multis.contains("zvt16t") {
            16
        } else if multis.contains("zvt8t") {
            8
        } else if state.zvtbase_enabled {
            4
        } else {
            0
        };
        let c_en_misa = spike_isa_enables_c(spike_isa);
        state.isa_misa_known_mask = (1u64 << 7) | (1u64 << 2);
        state.isa_misa_known_val =
            (if state.h_ext_enabled { 1u64 << 7 } else { 0 }) | (if c_en_misa { 1u64 << 2 } else { 0 });
        state
    }

    /// 根据当前已知 `misa` 动态推导 Spike 日志打印使用的 FLEN（对齐 Spike `processor.h:273-276` 与 `execute.cc:22,98`）。
    fn effective_log_flen(&self) -> u32 {
        if let Some(&m) = self.csrs.get("misa") {
            if (m & ((1 << 3) | (1 << 16))) != 0 {
                return 64;
            }
            if (m & (1 << 5)) != 0 {
                return 32;
            }
        }
        self.flen
    }

    fn h_ext_disabled(&self) -> bool {
        !self.h_ext_enabled || self.csrs.get("misa").is_some_and(|&m| (m & (1 << 7)) == 0)
    }

    fn effective_zca_enabled(&self) -> bool {
        // Spike `csrs.cc:917`: 仅当初始 ISA 启用 'C' 时清除 misa.C 才会关闭 Zca；独立启用 Zca/Zclsd 时不受 misa.C=0 影响。
        let c_originally_enabled = (self.isa_misa_known_val & (1 << 2)) != 0;
        self.zca_enabled && !(c_originally_enabled && self.csrs.get("misa").is_some_and(|&m| (m & (1 << 2)) == 0))
    }

    fn effective_zcf_enabled(&self) -> bool {
        // Spike `csrs.cc:918`: Zcf 依赖有效 Zca 且 misa.F(bit 5) != 0。
        self.zcf_enabled && self.effective_zca_enabled() && !self.csrs.get("misa").is_some_and(|&m| (m & (1 << 5)) == 0)
    }

    fn effective_zcd_enabled(&self) -> bool {
        // Spike `csrs.cc:919`: Zcd 依赖有效 Zca 且 misa.D(bit 3) != 0。
        self.zcd_enabled && self.effective_zca_enabled() && !self.csrs.get("misa").is_some_and(|&m| (m & (1 << 3)) == 0)
    }

    fn effective_virtualized(&self, privilege: u8) -> Option<bool> {
        if privilege == 3 || self.h_ext_disabled() {
            Some(false)
        } else {
            self.virtualized
        }
    }

    /// 将当前 Spike 滚动前态投影为模型无关的 `ConcreteStepInput`（零内存拷贝）。
    pub fn prestate_for_line(&self, line: &SpikeCommitLine) -> ConcreteStepInput<'_> {
        let mut registers = BTreeMap::new();
        let next_pc = line.pc.wrapping_add(u64::from(line.width / 8));
        registers.insert("PC".into(), ConcreteInputVal::Bits { value: line.pc, width: self.xlen });
        registers.insert("pc".into(), ConcreteInputVal::Bits { value: line.pc, width: self.xlen });
        registers.insert("nextPC".into(), ConcreteInputVal::Bits { value: next_pc, width: self.xlen });
        let base_eff_v = self.effective_virtualized(line.privilege);
        let eff_v = if line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7)
        {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            let is_write = is_riscv_guaranteed_csr_write(line.encoding, line.width);
            self.resolve_indirect_eff_v(target_csr, line.privilege, is_write, base_eff_v).flatten().or(base_eff_v)
        } else {
            base_eff_v
        };
        let priv_val = match (line.privilege, eff_v) {
            (3, _) => ConcreteInputVal::EnumName("Machine".into()),
            (1, Some(false)) => ConcreteInputVal::EnumName("Supervisor".into()),
            (0, Some(false)) => ConcreteInputVal::EnumName("User".into()),
            (1, Some(true)) => ConcreteInputVal::EnumName("VirtualSupervisor".into()),
            (0, Some(true)) => ConcreteInputVal::EnumName("VirtualUser".into()),
            _ => ConcreteInputVal::Unknown,
        };
        registers.insert("cur_privilege".into(), priv_val);
        for i in 0..32 {
            registers.insert(format!("x{i}"), ConcreteInputVal::Bits { value: self.xregs[i], width: self.xlen });
            registers.insert(
                format!("f{i}"),
                ConcreteInputVal::Bits { value: self.fregs[i] & mask_u64(self.flen), width: self.flen },
            );
        }
        fn csr_bit_width(name: &str, xlen: u32) -> u32 {
            if let Some(rest) = name.strip_prefix("mhpmevent") {
                if let Some(num) = rest.strip_suffix('h') {
                    if !num.is_empty() && num.bytes().all(|b| b.is_ascii_digit()) {
                        return 32;
                    }
                } else if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                    return 64;
                }
            }
            match name {
                "mstatus" | "menvcfg" | "mseccfg" | "henvcfg" | "mcyclecfg" | "minstretcfg" | "stimecmp"
                | "vstimecmp" | "medeleg" | "mstateen0" | "mstateen1" | "mstateen2" | "mstateen3" | "hstateen0"
                | "hstateen1" | "hstateen2" | "hstateen3" => 64,
                "mstatush" | "menvcfgh" | "mseccfgh" | "henvcfgh" | "mcyclecfgh" | "minstretcfgh" | "stimecmph"
                | "vstimecmph" | "medelegh" | "mstateen0h" | "mstateen1h" | "mstateen2h" | "mstateen3h"
                | "hstateen0h" | "hstateen1h" | "hstateen2h" | "hstateen3h" | "sstateen0" | "sstateen1"
                | "sstateen2" | "sstateen3" | "mcounteren" | "scounteren" | "fcsr" | "mcountinhibit"
                | "scountinhibit" => 32,
                "fflags" => 5,
                "frm" => 3,
                "vcsr" => 3,
                "vxsat" => 1,
                "vxrm" => 2,
                _ => xlen,
            }
        }
        for (name, &val) in &self.csrs {
            if !registers.contains_key(name) {
                let w = csr_bit_width(name, self.xlen);
                registers.insert(name.clone(), ConcreteInputVal::Bits { value: val & mask_u64(w), width: w });
            }
        }
        // 首次访问 misa 且 rd!=x0 时，利用交叉核验后的旧值证据补全当前指令前态中的 misa。
        if !registers.contains_key("misa") {
            if let Ok(Some(old_misa)) = self.resolved_old_misa(line) {
                let w = csr_bit_width("misa", self.xlen);
                registers.insert("misa".into(), ConcreteInputVal::Bits { value: old_misa & mask_u64(w), width: w });
            }
        }
        for (name, &(known_mask, value)) in &self.partial_csrs {
            if !self.csrs.contains_key(name) && !registers.contains_key(name) && known_mask != 0 {
                let w = csr_bit_width(name, self.xlen);
                registers.insert(
                    name.clone(),
                    ConcreteInputVal::PartialBits {
                        known_mask: known_mask & mask_u64(w),
                        value: value & mask_u64(w),
                        width: w,
                    },
                );
            }
        }
        for name in &self.invalidated_csrs {
            if !self.csrs.contains_key(name) && !self.partial_csrs.contains_key(name) && !registers.contains_key(name) {
                registers.insert(name.clone(), ConcreteInputVal::Unknown);
            }
        }
        let exclusive_write_succeeded =
            extract_sc_commit_outcome(line.encoding, line.width, &line.commits).ok().flatten();
        let exclusive_write_commit = if exclusive_write_succeeded == Some(true) {
            line.commits.iter().find_map(|c| match c {
                SpikeCommit::MemWrite(addr, val, blen) => Some((*addr, u128::from(*val), *blen as u32)),
                SpikeCommit::MemWriteWide(addr, bytes) if bytes.len() <= 16 => {
                    let mut v = 0u128;
                    for (idx, &b) in bytes.iter().enumerate() {
                        v |= u128::from(b) << (idx * 8);
                    }
                    Some((*addr, v, bytes.len() as u32))
                }
                _ => None,
            })
        } else {
            None
        };
        let relocatable_regs = BTreeSet::from(["PC".into(), "pc".into(), "nextPC".into()]);
        ConcreteStepInput {
            encoding: line.encoding,
            width: line.width,
            registers,
            relocatable_regs,
            memory: &self.memory,
            exclusive_write_succeeded,
            exclusive_write_commit,
        }
    }

    /// 原地应用提交事件序列，推进到下一步前态（按序列顺序执行关联视图失效）。
    pub fn apply_commits(&mut self, commits: &[SpikeCommit]) {
        self.apply_commits_inner(commits, false);
    }

    /// `preserve_same_line == true` 用于单条指令的 `apply_line_commits`：
    /// 同条指令同时显式提交多个关联视图（如 MRET 同时提交 `vsstatus` 与 `mstatus`）时，保留本条全部显式提交值，仅失效未在本条出现的关联视图。
    fn apply_commits_inner(&mut self, commits: &[SpikeCommit], preserve_same_line: bool) {
        let committed_csrs: HashSet<&str> = if preserve_same_line {
            commits
                .iter()
                .filter_map(|c| match c {
                    SpikeCommit::Csr(n, _) => Some(n.as_str()),
                    _ => None,
                })
                .collect()
        } else {
            HashSet::new()
        };
        let pre_log_flen = self.effective_log_flen();
        for commit in commits {
            match commit {
                SpikeCommit::XReg(idx, val) => {
                    if *idx != 0 && *idx < 32 {
                        self.xregs[*idx] = *val;
                    }
                }
                SpikeCommit::FReg(idx, val) => {
                    if *idx < 32 {
                        // 对齐 Spike `decode_macros.h:283` 与 `execute.cc:22,98`：动态关闭 misa.D 时日志仅输出 32 位，
                        // 写入 64 位浮点寄存器须执行 NaN-boxing（高 32 位置全 1）。
                        self.fregs[*idx] = if self.flen == 64 && pre_log_flen == 32 {
                            0xffff_ffff_0000_0000u64 | (*val & 0xffff_ffffu64)
                        } else {
                            *val
                        };
                    }
                }
                SpikeCommit::Csr(name, val) => {
                    // 硬件计数类 CSR（mcycle/minstret/time/mhpmcounter* 等）在每条指令执行时隐式递增而 Spike 不逐拍记录 commitlog；
                    // 一旦观测到任意别名或高半部（如 mcycleh/cycle/instret）写入，统一失效该计数器及其 Sail 底层寄存器。
                    let counter_group: Option<Vec<String>> = match name.as_str() {
                        "mcycle" | "mcycleh" | "cycle" | "cycleh" => {
                            Some(vec!["mcycle".into(), "mcycleh".into(), "cycle".into(), "cycleh".into()])
                        }
                        "minstret" | "minstreth" | "instret" | "instreth" => {
                            Some(vec!["minstret".into(), "minstreth".into(), "instret".into(), "instreth".into()])
                        }
                        "time" | "timeh" | "mtime" => Some(vec!["time".into(), "timeh".into(), "mtime".into()]),
                        "mhpmcounter" | "hpmcounter" => Some(vec!["mhpmcounter".into(), "hpmcounter".into()]),
                        other => {
                            let rest = other.strip_prefix("mhpmcounter").or_else(|| other.strip_prefix("hpmcounter"));
                            rest.and_then(|r| {
                                let num = r.strip_suffix('h').unwrap_or(r);
                                if !num.is_empty() && num.bytes().all(|b| b.is_ascii_digit()) {
                                    Some(vec![
                                        "mhpmcounter".into(),
                                        "hpmcounter".into(),
                                        format!("mhpmcounter{num}"),
                                        format!("mhpmcounter{num}h"),
                                        format!("hpmcounter{num}"),
                                        format!("hpmcounter{num}h"),
                                    ])
                                } else {
                                    None
                                }
                            })
                        }
                    };
                    if let Some(group) = counter_group {
                        for alias in group {
                            self.csrs.remove(&alias);
                            self.partial_csrs.remove(&alias);
                            self.invalidated_csrs.insert(alias);
                        }
                        continue;
                    }
                    // 中断挂起位（含 mvip/mviph 及 RV32 高半部 miph/siph/hiph/hviph/vsiph）可由硬件异步更新而不产生 CSR 写提交：
                    // 始终标记为未观测（Unknown），杜绝中断到达后沿用过期挂起位。
                    const VOLATILE_INT_PENDING_CSRS: &[&str] = &[
                        "mip", "miph", "sip", "siph", "hip", "hiph", "hvip", "hviph", "vsip", "vsiph", "mvip", "mviph",
                    ];
                    if VOLATILE_INT_PENDING_CSRS.contains(&name.as_str()) {
                        for &alias in VOLATILE_INT_PENDING_CSRS {
                            self.csrs.remove(alias);
                            self.partial_csrs.remove(alias);
                            self.invalidated_csrs.insert(alias.into());
                        }
                        continue;
                    }
                    // Sail 将事件选择器建模为向量寄存器 `mhpmevent`；无论 RV32 还是 RV64，写入任意 `mhpmevent*` 均同步失效原名 `mhpmevent`。
                    if name == "mhpmevent" {
                        self.csrs.remove("mhpmevent");
                        self.partial_csrs.remove("mhpmevent");
                        self.invalidated_csrs.insert("mhpmevent".into());
                        continue;
                    }
                    if let Some(rest) = name.strip_prefix("mhpmevent") {
                        let num = rest.strip_suffix('h').unwrap_or(rest);
                        if !num.is_empty() && num.bytes().all(|b| b.is_ascii_digit()) {
                            self.csrs.remove("mhpmevent");
                            self.partial_csrs.remove("mhpmevent");
                            self.invalidated_csrs.insert("mhpmevent".into());
                        }
                    }
                    // 共享位 CSR 视图（sstatus/mstatus、sie/mie、sip/mip、mideleg、pmp*、tselect/tdata*）：
                    // 写入任一侧时失效关联视图或底层向量，杜绝共享位/多槽/向量前态过期。
                    if name == "pmpcfg_n" || name.starts_with("pmpcfg") {
                        self.csrs.remove("pmpcfg_n");
                        self.partial_csrs.remove("pmpcfg_n");
                        self.invalidated_csrs.insert("pmpcfg_n".into());
                        if name == "pmpcfg_n" {
                            continue;
                        }
                        if let Ok(cfg_idx) = name["pmpcfg".len()..].parse::<usize>() {
                            let (base, count) = if self.xlen == 64 { ((cfg_idx / 2) * 8, 8) } else { (cfg_idx * 4, 4) };
                            for i in 0..count {
                                // 仅更新 M 态 PMP 项（0..self.pmp_regions）；SPMP 项由 mireg2/sireg2 按原始写入独立维护，
                                // 避免 Spike `csrs.cc:255-259` 拼接 16 位 SPMP cfg 导致相邻字节锁定位误判。
                                if base + i < self.pmp_regions.min(64) {
                                    self.pmp_cfg_raw[base + i] = Some(((*val >> (i * 8)) & 0xff) as u16);
                                }
                            }
                        }
                    }
                    if name == "pmpaddr_n" || name.starts_with("pmpaddr") {
                        self.csrs.remove("pmpaddr_n");
                        self.partial_csrs.remove("pmpaddr_n");
                        self.invalidated_csrs.insert("pmpaddr_n".into());
                        if name == "pmpaddr_n" {
                            continue;
                        }
                    }
                    let shared_view_invalidation: &[&str] = match name.as_str() {
                        "sstatus" => &["mstatus", "mstatush", "vsstatus"],
                        "mstatus" | "mstatush" => &["sstatus"],
                        "vsstatus" => &["sstatus"],
                        // Spike `csrs.cc:2602-2615, 2694-2699`: 切换 hstatus.VGEIN 会切换访客 IMSIC 文件，失效对应视图。
                        "hstatus" => &[
                            "vsireg", "vsireg2", "vsireg3", "vsireg4", "vsireg5", "vsireg6", "vstopei", "vsip", "vsiph",
                        ],
                        "sie" | "sieh" => &["mie", "mieh", "hie", "hieh", "vsie", "vsieh"],
                        "mie" | "mieh" => &["sie", "sieh", "hie", "hieh", "vsie", "vsieh"],
                        "hie" | "hieh" => &["mie", "mieh", "sie", "sieh", "vsie", "vsieh"],
                        "vsie" | "vsieh" => &["mie", "mieh", "sie", "sieh", "hie", "hieh"],
                        "sip" | "siph" => &["mip", "miph", "hip", "hiph", "hvip", "hviph", "vsip", "vsiph"],
                        "mip" | "miph" => &["sip", "siph", "hip", "hiph", "hvip", "hviph", "vsip", "vsiph"],
                        "mideleg" | "midelegh" => &[
                            "sie", "sieh", "sip", "siph", "hie", "hieh", "hip", "hiph", "vsie", "vsieh", "vsip",
                            "vsiph",
                        ],
                        "hideleg" | "hidelegh" => &[
                            "vsie", "vsieh", "vsip", "vsiph", "hie", "hieh", "hip", "hiph", "mie", "mieh", "mip",
                            "miph",
                        ],
                        "mvien" | "mvienh" => &["sie", "sieh", "sip", "siph", "vsie", "vsieh", "vsip", "vsiph"],
                        "hvien" | "hvienh" => &["vsie", "vsieh", "vsip", "vsiph"],
                        "tselect" => &[
                            "tdata1", "tdata2", "tdata3", "tinfo", "tdata1_0", "tdata1_1", "tdata1_2", "tdata1_3",
                            "tdata2_0", "tdata2_1", "tdata2_2", "tdata2_3", "tdata3_0", "tdata3_1", "tdata3_2",
                            "tdata3_3",
                        ],
                        "miselect" => &["mireg", "mireg2", "mireg3", "mireg4", "mireg5", "mireg6"],
                        "siselect" => &["sireg", "sireg2", "sireg3", "sireg4", "sireg5", "sireg6"],
                        "vsiselect" => &["vsireg", "vsireg2", "vsireg3", "vsireg4", "vsireg5", "vsireg6"],
                        // Spike `csrs.cc:2694-2699`、`imsic.cc:68-73`: 领取 *topei 会清除对应 EIP。
                        "mtopei" => &["mireg", "mip", "miph"],
                        "stopei" => &["sireg", "sip", "siph"],
                        "vstopei" => &["vsireg", "vsip", "vsiph"],
                        "tdata1" => &["tdata1_0", "tdata1_1", "tdata1_2", "tdata1_3"],
                        "tdata2" => &["tdata2_0", "tdata2_1", "tdata2_2", "tdata2_3"],
                        "tdata3" => &["tdata3_0", "tdata3_1", "tdata3_2", "tdata3_3"],
                        "scountinhibit" => &["mcountinhibit"],
                        "mcountinhibit" | "mcounteren" => &["scountinhibit"],
                        "mstateen1" | "mstateen1h" => &["hstateen1", "hstateen1h", "sstateen1"],
                        "mstateen2" | "mstateen2h" => &["hstateen2", "hstateen2h", "sstateen2"],
                        "mstateen3" | "mstateen3h" => &["hstateen3", "hstateen3h", "sstateen3"],
                        "hstateen0" | "hstateen0h" => &["sstateen0"],
                        "hstateen1" | "hstateen1h" => &["sstateen1"],
                        "hstateen2" | "hstateen2h" => &["sstateen2"],
                        "hstateen3" | "hstateen3h" => &["sstateen3"],
                        "hcontext" => &["mcontext"],
                        "mcontext" => &["hcontext"],
                        _ => &[],
                    };
                    for &alias in shared_view_invalidation {
                        if committed_csrs.contains(alias) {
                            continue;
                        }
                        if alias == "sstateen0"
                            && self.isa_configured
                            && !self.csrs.contains_key(alias)
                            && !self.partial_csrs.contains_key(alias)
                            && !self.invalidated_csrs.contains(alias)
                        {
                            continue;
                        }
                        self.csrs.remove(alias);
                        self.partial_csrs.remove(alias);
                        self.invalidated_csrs.insert(alias.into());
                    }
                    // Spike `csrs.cc:787-792, 1866-1876`: 写入 mstateen0/mstateen0h 时仅在本次写入半部范围内比较完整/部分旧值，
                    // 仅失效发生变化或旧值未知的位，保留未变化位与从未写入复位 0 位的已知证据。
                    if matches!(name.as_str(), "mstateen0" | "mstateen0h") {
                        let is_hi = name == "mstateen0h";
                        let write_mask: u64 = if self.xlen == 32 {
                            if is_hi {
                                0xffff_ffff_0000_0000u64
                            } else {
                                0xffff_ffffu64
                            }
                        } else {
                            u64::MAX
                        };
                        let new_m = if is_hi { (*val & 0xffff_ffff) << 32 } else { *val & write_mask };
                        let (mut old_known_mask, mut old_known_val) = if let Some(&ov) = self.csrs.get("mstateen0") {
                            (u64::MAX, ov)
                        } else if let Some(&(pm, pv)) = self.partial_csrs.get("mstateen0") {
                            (pm, pv)
                        } else {
                            (0u64, 0u64)
                        };
                        if is_hi {
                            if let Some(&ovh) = self.csrs.get("mstateen0h") {
                                old_known_mask |= 0xffff_ffff_0000_0000u64;
                                old_known_val = (old_known_val & 0xffff_ffff) | ((ovh & 0xffff_ffff) << 32);
                            }
                        }
                        if self.isa_configured {
                            if !self.invalidated_csrs.contains("mstateen0") {
                                old_known_mask |= 0xffff_ffffu64;
                            }
                            if !self.invalidated_csrs.contains("mstateen0")
                                && (self.xlen == 64 || !self.invalidated_csrs.contains("mstateen0h"))
                            {
                                old_known_mask |= 0xffff_ffff_0000_0000u64;
                            }
                        }
                        let affected = (((old_known_val ^ new_m) & old_known_mask) | !old_known_mask) & write_mask;
                        if affected != 0 {
                            for alias in ["hstateen0", "hstateen0h", "sstateen0"] {
                                if committed_csrs.contains(alias) {
                                    continue;
                                }
                                if self.isa_configured
                                    && !self.csrs.contains_key(alias)
                                    && !self.partial_csrs.contains_key(alias)
                                    && !self.invalidated_csrs.contains(alias)
                                {
                                    continue;
                                }
                                let mask = if alias == "hstateen0h" {
                                    (affected >> 32) & 0xffff_ffff
                                } else if alias == "sstateen0" {
                                    affected & 0xffff_ffff
                                } else {
                                    affected
                                };
                                let full_bits = if alias == "hstateen0" { u64::MAX } else { 0xffff_ffffu64 };
                                if mask != 0 {
                                    if let Some(ov) = self.csrs.remove(alias) {
                                        self.partial_csrs.insert(alias.into(), (full_bits & !mask, ov & !mask));
                                        self.invalidated_csrs.insert(alias.into());
                                    } else if let Some((pm, pv)) = self.partial_csrs.get_mut(alias) {
                                        *pm &= !mask;
                                        *pv &= !mask;
                                        // 标记已失效，避免 RV32 重新开放父级位后被 known_stateen_half 误当成复位零。
                                        self.invalidated_csrs.insert(alias.into());
                                        if (mask >> 32) != 0 {
                                            self.invalidated_csrs.insert(format!("{alias}h"));
                                        }
                                    } else {
                                        self.invalidated_csrs.insert(alias.into());
                                    }
                                }
                            }
                        }
                    }
                    // Spike `csrs.cc:665-705, 1938-1962`: menvcfg 的 DTE(59)/ADUE(61)/PBMTE(62)/STCE(63)/SSE(3) 分别屏蔽 henvcfg/senvcfg 对应位，
                    // henvcfg 的 DTE(59)/SSE(3) 控制 vsstatus.SDT 与 senvcfg.SSE；仅失效发生变化的下级控制位，保留 PMM 等其他已知位。
                    if matches!(name.as_str(), "menvcfg" | "menvcfgh" | "henvcfg" | "henvcfgh") {
                        let is_menv = matches!(name.as_str(), "menvcfg" | "menvcfgh");
                        let base_env = if is_menv { "menvcfg" } else { "henvcfg" };
                        let is_hi = name.ends_with('h');
                        let invalidate_bits = |this: &mut Self, csr: &str, mask: u64, full_bits: u64| {
                            if mask == 0 || committed_csrs.contains(csr) {
                                return;
                            }
                            if let Some(ov) = this.csrs.remove(csr) {
                                this.partial_csrs.insert(csr.into(), (full_bits & !mask, ov & !mask));
                                this.invalidated_csrs.insert(csr.into());
                            } else if let Some((pm, pv)) = this.partial_csrs.get_mut(csr) {
                                *pm &= !mask;
                                *pv &= !mask;
                            } else if !this.invalidated_csrs.contains(csr) {
                                this.partial_csrs.insert(csr.into(), (full_bits & !mask, 0));
                                this.invalidated_csrs.insert(csr.into());
                            }
                        };
                        let env_bit_changed = |this: &Self, bit64: u32, new_bit: u64| -> bool {
                            let old_bit: Option<u64> = if let Some(&ov) = this.csrs.get(base_env) {
                                Some((ov >> bit64) & 1)
                            } else if let Some(&(pm, pv)) = this.partial_csrs.get(base_env) {
                                ((pm & (1u64 << bit64)) != 0).then_some((pv >> bit64) & 1)
                            } else if !this.invalidated_csrs.contains(base_env) {
                                Some(0)
                            } else {
                                None
                            };
                            old_bit != Some(new_bit)
                        };
                        // 检查低半部 SSE(bit 3) 变化（RV64 或 RV32 低半部写入）。
                        if !is_hi {
                            let new_sse = (*val >> 3) & 1;
                            if env_bit_changed(self, 3, new_sse) {
                                if is_menv {
                                    invalidate_bits(self, "henvcfg", 1u64 << 3, u64::MAX);
                                }
                                invalidate_bits(self, "senvcfg", 1u64 << 3, u64::MAX);
                            }
                        }
                        // 检查高半部控制位 DTE(59)/ADUE(61)/PBMTE(62)/STCE(63) 变化（RV64 或 RV32 高半部写入）。
                        if is_hi || self.xlen == 64 {
                            let new_dte = if is_hi { (*val >> 27) & 1 } else { (*val >> 59) & 1 };
                            let dte_changed = env_bit_changed(self, 59, new_dte);
                            if is_menv {
                                let mut henv_mask = 0u64;
                                let mut henvh_mask = 0u64;
                                for (b64, b32) in [(59u32, 27u32), (61, 29), (62, 30), (63, 31)] {
                                    let nb = if is_hi { (*val >> b32) & 1 } else { (*val >> b64) & 1 };
                                    if env_bit_changed(self, b64, nb) {
                                        henv_mask |= 1u64 << b64;
                                        henvh_mask |= 1u64 << b32;
                                    }
                                }
                                invalidate_bits(self, "henvcfg", henv_mask, u64::MAX);
                                invalidate_bits(self, "henvcfgh", henvh_mask, 0xffff_ffffu64);
                                if dte_changed {
                                    if new_dte == 0 {
                                        self.hidden_sdt_possible = true;
                                        self.hidden_vsdt_possible = true;
                                    }
                                    for st in ["mstatus", "sstatus", "vsstatus"] {
                                        if !committed_csrs.contains(st) {
                                            self.csrs.remove(st);
                                            self.partial_csrs.remove(st);
                                            self.invalidated_csrs.insert(st.into());
                                        }
                                    }
                                }
                            } else if dte_changed {
                                if new_dte == 0 {
                                    self.hidden_vsdt_possible = true;
                                }
                                if !committed_csrs.contains("vsstatus") {
                                    self.csrs.remove("vsstatus");
                                    self.partial_csrs.remove("vsstatus");
                                    self.invalidated_csrs.insert("vsstatus".into());
                                }
                            }
                        }
                    } else if name == "mpmpdeleg" {
                        // Spike `csrs.cc:314-338`：mpmpdeleg 写入成功会擦除 0..old_n_pmp 并仅重建 0..new_n_pmp，同步更新映射表与 PMP 前态。
                        let old_n = self.pmp_regions.min(64);
                        let new_n = (*val & 0x7f).min(64) as usize;
                        for idx in 0..old_n {
                            self.pmp_unmapped[idx] = true;
                        }
                        for idx in 0..new_n {
                            self.pmp_unmapped[idx] = false;
                        }
                        self.pmp_regions = new_n;
                        self.pmp_cfg_raw = [Some(0); 64];
                        for idx in 0..16 {
                            let cfg = format!("pmpcfg{idx}");
                            if !committed_csrs.contains(cfg.as_str())
                                && (self.csrs.contains_key(&cfg) || self.partial_csrs.contains_key(&cfg))
                            {
                                self.invalidate_csr_entry(&cfg);
                            }
                        }
                        for idx in 0..64 {
                            let addr = format!("pmpaddr{idx}");
                            if !committed_csrs.contains(addr.as_str())
                                && (self.csrs.contains_key(&addr) || self.partial_csrs.contains_key(&addr))
                            {
                                self.invalidate_csr_entry(&addr);
                            }
                        }
                    } else if matches!(name.as_str(), "mstatus" | "sstatus") {
                        // DTE=1 时观测到 SDT=0 可证明底层 SDT 已清零。
                        let menv_dte_on = self.csrs.get("menvcfg").is_some_and(|&v| ((v >> 59) & 1) == 1)
                            || self
                                .partial_csrs
                                .get("menvcfg")
                                .is_some_and(|&(pm, pv)| (pm & (1u64 << 59)) != 0 && ((pv >> 59) & 1) == 1);
                        if menv_dte_on && ((*val >> 24) & 1) == 0 {
                            self.hidden_sdt_possible = false;
                        }
                    } else if name == "vsstatus" {
                        let henv_dte_on = self.csrs.get("henvcfg").is_some_and(|&v| ((v >> 59) & 1) == 1)
                            || self
                                .partial_csrs
                                .get("henvcfg")
                                .is_some_and(|&(pm, pv)| (pm & (1u64 << 59)) != 0 && ((pv >> 59) & 1) == 1);
                        if henv_dte_on && ((*val >> 24) & 1) == 0 {
                            self.hidden_vsdt_possible = false;
                        }
                    }
                    // RV32 下 Sail 的 64 位 CSR（mstatus/menvcfg/mseccfg/henvcfg/mcyclecfg/minstretcfg/stimecmp/vstimecmp/medeleg/mstateen*/hstateen*/mhpmevent*）
                    // 在 Spike 中按低/高 32 位成对提交，须按高低半部累计已知位，全 64 位均观测后才提升为完整值。
                    let rv32_split: Option<(String, bool)> = if self.xlen == 32 {
                        match name.as_str() {
                            "mstatus" => Some(("mstatus".into(), false)),
                            "mstatush" => Some(("mstatus".into(), true)),
                            "medeleg" => Some(("medeleg".into(), false)),
                            "medelegh" => Some(("medeleg".into(), true)),
                            "menvcfg" => Some(("menvcfg".into(), false)),
                            "menvcfgh" => Some(("menvcfg".into(), true)),
                            "mseccfg" => Some(("mseccfg".into(), false)),
                            "mseccfgh" => Some(("mseccfg".into(), true)),
                            "henvcfg" => Some(("henvcfg".into(), false)),
                            "henvcfgh" => Some(("henvcfg".into(), true)),
                            "mcyclecfg" => Some(("mcyclecfg".into(), false)),
                            "mcyclecfgh" => Some(("mcyclecfg".into(), true)),
                            "minstretcfg" => Some(("minstretcfg".into(), false)),
                            "minstretcfgh" => Some(("minstretcfg".into(), true)),
                            "stimecmp" => Some(("stimecmp".into(), false)),
                            "stimecmph" => Some(("stimecmp".into(), true)),
                            "vstimecmp" => Some(("vstimecmp".into(), false)),
                            "vstimecmph" => Some(("vstimecmp".into(), true)),
                            "mstateen0" => Some(("mstateen0".into(), false)),
                            "mstateen0h" => Some(("mstateen0".into(), true)),
                            "mstateen1" => Some(("mstateen1".into(), false)),
                            "mstateen1h" => Some(("mstateen1".into(), true)),
                            "mstateen2" => Some(("mstateen2".into(), false)),
                            "mstateen2h" => Some(("mstateen2".into(), true)),
                            "mstateen3" => Some(("mstateen3".into(), false)),
                            "mstateen3h" => Some(("mstateen3".into(), true)),
                            "hstateen0" => Some(("hstateen0".into(), false)),
                            "hstateen0h" => Some(("hstateen0".into(), true)),
                            "hstateen1" => Some(("hstateen1".into(), false)),
                            "hstateen1h" => Some(("hstateen1".into(), true)),
                            "hstateen2" => Some(("hstateen2".into(), false)),
                            "hstateen2h" => Some(("hstateen2".into(), true)),
                            "hstateen3" => Some(("hstateen3".into(), false)),
                            "hstateen3h" => Some(("hstateen3".into(), true)),
                            other => other.strip_prefix("mhpmevent").and_then(|r| {
                                if let Some(num) = r.strip_suffix('h') {
                                    if !num.is_empty() && num.bytes().all(|b| b.is_ascii_digit()) {
                                        Some((format!("mhpmevent{num}"), true))
                                    } else {
                                        None
                                    }
                                } else if !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()) {
                                    Some((other.to_owned(), false))
                                } else {
                                    None
                                }
                            }),
                        }
                    } else {
                        None
                    };
                    if let Some((base, is_high)) = rv32_split {
                        if is_high {
                            self.csrs.insert(name.clone(), *val & 0xffff_ffff);
                            self.invalidated_csrs.remove(name);
                        }
                        let (half_mask, shifted) = if is_high {
                            (0xffff_ffff_0000_0000u64, (*val & 0xffff_ffff) << 32)
                        } else {
                            (0x0000_0000_ffff_ffffu64, *val & 0xffff_ffff)
                        };
                        // Spike `csrs.cc:729`：RV32 写入 mstatush.MDT(bit 10 = mstatus bit 42)=1 时同步清零 mstatus.MIE(bit 3)。
                        let mstatush_sets_mdt = name == "mstatush" && (*val & (1u64 << 10)) != 0;
                        if let Some(old) = self.csrs.get(&base).copied() {
                            let mut merged = (old & !half_mask) | shifted;
                            if mstatush_sets_mdt {
                                merged &= !(1u64 << 3);
                            }
                            self.csrs.insert(base, merged);
                        } else {
                            let entry = self.partial_csrs.entry(base.clone()).or_insert((0, 0));
                            entry.0 |= half_mask;
                            entry.1 = (entry.1 & !half_mask) | shifted;
                            if mstatush_sets_mdt {
                                entry.0 |= 1u64 << 3;
                                entry.1 &= !(1u64 << 3);
                            }
                            if entry.0 == u64::MAX {
                                let full = entry.1;
                                self.partial_csrs.remove(&base);
                                self.csrs.insert(base.clone(), full);
                                self.invalidated_csrs.remove(&base);
                            }
                        }
                        continue;
                    }
                    self.csrs.insert(name.clone(), *val);
                    self.invalidated_csrs.remove(name);
                    // 同步 RISC-V 浮点/向量 CSR 别名。
                    match name.as_str() {
                        "fcsr" => {
                            self.partial_csrs.remove("fcsr");
                            self.csrs.insert("fflags".into(), *val & 0x1f);
                            self.csrs.insert("frm".into(), (*val >> 5) & 0x7);
                        }
                        "fflags" => {
                            if let Some(old_fcsr) = self.csrs.get("fcsr").copied() {
                                self.csrs.insert("fcsr".into(), (old_fcsr & !0x1f) | (*val & 0x1f));
                            } else {
                                let entry = self.partial_csrs.entry("fcsr".into()).or_insert((0, 0));
                                entry.0 |= 0x1f;
                                entry.1 = (entry.1 & !0x1f) | (*val & 0x1f);
                            }
                        }
                        "frm" => {
                            if let Some(old_fcsr) = self.csrs.get("fcsr").copied() {
                                self.csrs.insert("fcsr".into(), (old_fcsr & !0xe0) | ((*val & 0x7) << 5));
                            } else {
                                let entry = self.partial_csrs.entry("fcsr".into()).or_insert((0, 0));
                                entry.0 |= 0xe0;
                                entry.1 = (entry.1 & !0xe0) | ((*val & 0x7) << 5);
                            }
                        }
                        // 同步 RISC-V 向量定点控制状态 CSR 别名（vcsr[0]=vxsat, vcsr[2:1]=vxrm），对齐 extensions/V/vext_regs.sail。
                        "vcsr" => {
                            self.partial_csrs.remove("vcsr");
                            self.csrs.insert("vxsat".into(), *val & 0x1);
                            self.csrs.insert("vxrm".into(), (*val >> 1) & 0x3);
                        }
                        "vxsat" => {
                            if let Some(old_vcsr) = self.csrs.get("vcsr").copied() {
                                self.csrs.insert("vcsr".into(), (old_vcsr & !0x1) | (*val & 0x1));
                            } else {
                                let entry = self.partial_csrs.entry("vcsr".into()).or_insert((0, 0));
                                entry.0 |= 0x1;
                                entry.1 = (entry.1 & !0x1) | (*val & 0x1);
                                // 当 vxsat 与 vxrm 均已观测（全部 3 位已知）时，提升为完整 vcsr。
                                if entry.0 == 0x7 {
                                    let full = entry.1;
                                    self.partial_csrs.remove("vcsr");
                                    self.csrs.insert("vcsr".into(), full);
                                }
                            }
                        }
                        "vxrm" => {
                            if let Some(old_vcsr) = self.csrs.get("vcsr").copied() {
                                self.csrs.insert("vcsr".into(), (old_vcsr & !0x6) | ((*val & 0x3) << 1));
                            } else {
                                let entry = self.partial_csrs.entry("vcsr".into()).or_insert((0, 0));
                                entry.0 |= 0x6;
                                entry.1 = (entry.1 & !0x6) | ((*val & 0x3) << 1);
                                if entry.0 == 0x7 {
                                    let full = entry.1;
                                    self.partial_csrs.remove("vcsr");
                                    self.csrs.insert("vcsr".into(), full);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                SpikeCommit::MemRead(_) => {}
                SpikeCommit::MemWrite(addr, val, byte_len) => {
                    for b in 0..*byte_len {
                        if let Some(a) = addr.checked_add(b as u64) {
                            self.memory.insert(a, ((val >> (b * 8)) & 0xff) as u8);
                        }
                    }
                }
                SpikeCommit::MemWriteWide(addr, bytes) => {
                    for (b, &byte) in bytes.iter().enumerate() {
                        if let Some(a) = addr.checked_add(b as u64) {
                            self.memory.insert(a, byte);
                        }
                    }
                }
            }
        }
    }

    /// 判断指定 CSR 的 `mask` 位域是否可证明为 0：
    /// 优先查完整值 `csrs`，其次查新观测的 `partial_csrs`（即使其他位仍处于 `invalidated_csrs`，已观测位仍有效），
    /// 若均未命中且未失效则为架构复位值 0。
    fn csr_bits_known_zero_or_reset(&self, name: &str, mask: u64) -> bool {
        if let Some(&v) = self.csrs.get(name) {
            return (v & mask) == 0;
        }
        if let Some(&(pmask, pval)) = self.partial_csrs.get(name) {
            if (pmask & mask) == mask {
                return (pval & mask) == 0;
            }
            if (pval & pmask & mask) != 0 {
                return false;
            }
            // 未观测位（如 RV32 仅写 menvcfg 低 32 位时未修改的高 32 位）若未被失效则仍处于架构复位态 0。
            let hi_invalid =
                self.xlen == 32 && ((mask & !pmask) >> 32) != 0 && self.invalidated_csrs.contains(&format!("{name}h"));
            return !self.invalidated_csrs.contains(name) && !hi_invalid;
        }
        !self.invalidated_csrs.contains(name)
    }

    /// 提取 `VSETVLI`/`VSETIVLI`/`VSETVL` 在执行前请求的 `vtype` 值（必须在 `apply_commits` 覆盖 `xregs` 之前调用）。
    fn requested_vtype_for_vector_config(&self, encoding: u32) -> u64 {
        let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
        if (encoding >> 31) == 0 {
            u64::from((encoding >> 20) & 0x7ff)
        } else if (encoding >> 30) == 0b11 {
            u64::from((encoding >> 20) & 0x3ff)
        } else {
            let rs2 = ((encoding >> 20) & 0x1f) as usize;
            self.xregs[rs2] & full_mask
        }
    }

    /// 保守判定本条指令产生的数据访存地址是否可证明为物理地址且未经指针掩码改写（Bare 且有效 PMM=0）：
    /// - 无访存提交的指令不涉及内存镜像地址空间，直接返回 `true`；
    /// - 存在 `MemRead`/`MemWrite`/`MemWriteWide` 时，结合有效特权级（含 RV32 异常后新观测的部分已知 `mstatus` 的 `MPRV=0`/`MPP=3`）、
    ///   分页模式（`satp`/`vsatp`/`hgatp`）及 RV64 指针掩码（普通 U 态使用 `senvcfg.PMM`/`menvcfg.PMM`，仅 `HLV`/`HSV` 依赖 `hstatus.HUPMM`）
    ///   严格证明日志地址等于物理地址；否则阻断可信重放。
    fn is_data_mem_provably_physical(&self, line: &SpikeCommitLine) -> bool {
        let has_mem = line
            .commits
            .iter()
            .any(|c| matches!(c, SpikeCommit::MemRead(_) | SpikeCommit::MemWrite(..) | SpikeCommit::MemWriteWide(..)));
        if !has_mem {
            return true;
        }
        let mode_mask = if self.xlen == 64 { 0xfu64 << 60 } else { 1u64 << 31 };
        let satp_bare = self.csr_bits_known_zero_or_reset("satp", mode_mask);
        let vsatp_bare = self.csr_bits_known_zero_or_reset("vsatp", mode_mask);
        let hgatp_bare = self.csr_bits_known_zero_or_reset("hgatp", mode_mask);
        let pmm_mask = 0x3u64 << 32;
        let m_pmm_off = self.xlen != 64 || self.csr_bits_known_zero_or_reset("mseccfg", pmm_mask);
        let s_pmm_off = self.xlen != 64
            || (self.csr_bits_known_zero_or_reset("menvcfg", pmm_mask)
                && self.csr_bits_known_zero_or_reset("henvcfg", pmm_mask));
        // 普通 U 态访存由 senvcfg.PMM / menvcfg.PMM / henvcfg.PMM 控制，不依赖 hstatus.HUPMM；
        // 仅 HLV/HSV 强制虚拟访存依赖 hstatus.HUPMM（对齐 Spike `riscv/mmu.cc:845-861`）。
        let u_pmm_off = self.xlen != 64 || (s_pmm_off && self.csr_bits_known_zero_or_reset("senvcfg", pmm_mask));
        let hlv_hsv_pmm_off =
            u_pmm_off && (self.xlen != 64 || self.csr_bits_known_zero_or_reset("hstatus", 0x3u64 << 48));
        let is_hlv_hsv = line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && ((line.encoding >> 12) & 0x7) == 4
            && ((line.encoding >> 25) & 0x7f) >= 0x30;
        if is_hlv_hsv {
            return vsatp_bare && hgatp_bare && hlv_hsv_pmm_off;
        }
        if line.privilege == 3 {
            let eff_m_mode = if let Some(ms) = self.csrs.get("mstatus").copied() {
                ((ms >> 17) & 1) == 0 || ((ms >> 11) & 3) == 3
            } else if let Some(&(pmask, pval)) = self.partial_csrs.get("mstatus") {
                let mprv_zero = (pmask & (1 << 17)) != 0 && (pval & (1 << 17)) == 0;
                let mpp_is_m = (pmask & (0x3 << 11)) == (0x3 << 11) && ((pval >> 11) & 0x3) == 3;
                mprv_zero || mpp_is_m
            } else {
                // 未写入且未失效的复位态 MPRV=0 为 M 态；已失效则未知。
                !self.invalidated_csrs.contains("mstatus")
            };
            if eff_m_mode {
                return m_pmm_off;
            }
            return satp_bare && vsatp_bare && hgatp_bare && m_pmm_off && u_pmm_off;
        }
        if line.privilege == 1 {
            return satp_bare && vsatp_bare && hgatp_bare && s_pmm_off;
        }
        satp_bare && vsatp_bare && hgatp_bare && u_pmm_off
    }

    /// 统一提取并交叉核验 `misa`(0x301) 旧值证据（仅在当前指令真实访问 `misa` 时才允许采用 `rd != x0` 返回值）：
    /// 若滚动状态与同条 `rd` 返回值同时存在却不一致，或首次观测与已知 ISA 复位配置矛盾，返回 `Err(())` 阻断矛盾日志。
    fn resolved_old_misa(&self, line: &SpikeCommitLine) -> Result<Option<u64>, ()> {
        let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
        let is_misa_access = line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7)
            && (((line.encoding >> 20) & 0xfff) as u16) == 0x301;
        if !is_misa_access {
            return Ok(self.csrs.get("misa").copied());
        }
        let rd = ((line.encoding >> 7) & 0x1f) as usize;
        let rd_val = if rd != 0 {
            line.commits.iter().find_map(|c| match c {
                SpikeCommit::XReg(r, v) if *r == rd => Some(*v & full_mask),
                _ => None,
            })
        } else {
            None
        };
        match (self.csrs.get("misa").copied(), rd_val) {
            (Some(ov), Some(rv)) => {
                if (ov & full_mask) != rv {
                    Err(())
                } else {
                    Ok(Some(ov))
                }
            }
            (Some(ov), None) => Ok(Some(ov)),
            (None, Some(rv)) => {
                if !self.invalidated_csrs.contains("misa")
                    && self.isa_misa_known_mask != 0
                    && (rv & self.isa_misa_known_mask) != (self.isa_misa_known_val & self.isa_misa_known_mask)
                {
                    return Err(());
                }
                Ok(Some(rv))
            }
            (None, None) => Ok(None),
        }
    }

    /// 查询 `misa` 单个位（如 bit 7 = H、bit 2 = C）的已知旧值：优先用完整 `old_misa`，其次用 ISA 复位配置已知位。
    fn misa_old_bit(&self, old_misa: Option<u64>, bit: u32) -> Option<bool> {
        if let Some(ov) = old_misa {
            return Some(((ov >> bit) & 1) != 0);
        }
        if !self.csrs.contains_key("misa")
            && !self.invalidated_csrs.contains("misa")
            && ((self.isa_misa_known_mask >> bit) & 1) != 0
        {
            return Some(((self.isa_misa_known_val >> bit) & 1) != 0);
        }
        None
    }

    /// 判断显式 CSR 写指令对指定位 `bit` 的操作意图（无需知道其他位即可对单比特求新值）。
    fn csr_write_bit_after(&self, encoding: u32, old_bit: bool, bit: u32) -> Option<bool> {
        let funct3 = (encoding >> 12) & 0x7;
        let src_bit = match funct3 {
            1 | 2 | 3 => {
                let rs1 = ((encoding >> 15) & 0x1f) as usize;
                ((self.xregs[rs1] >> bit) & 1) != 0
            }
            5 | 6 | 7 => {
                let uimm = u64::from((encoding >> 15) & 0x1f);
                ((uimm >> bit) & 1) != 0
            }
            _ => return None,
        };
        match funct3 {
            1 | 5 => Some(src_bit),
            2 | 6 => Some(old_bit || src_bit),
            3 | 7 => Some(old_bit && !src_bit),
            _ => None,
        }
    }

    /// 按已知滚动前态判断对 `misa`(0x301) 或 `pmpaddr0..63`(0x3b0..=0x3ef) 的显式 CSR 写是否被硬件合法忽略
    /// （对齐 Spike `riscv/csrs.cc:58-62, 195-199, 900-905`）：同时检查完整与部分已知 `mseccfg.RLB`，
    /// 并复用统一的 `old_misa` 证据（含首次访问时 `rd != x0` 返回值与 ISA 复位 `misa.C` 位）。
    fn is_csr_write_provably_ignored(&self, line: &SpikeCommitLine, target_csr: u16, old_misa: Option<u64>) -> bool {
        if target_csr == 0x316 {
            // Spike `csrs.cc:314-338`：当最高锁定 PMP 项编号 >= 请求的新项数时，mpmpdeleg 写入被忽略且无提交。
            let req_n = self.expected_mpmpdeleg_val(line.encoding);
            let max_locked = self.max_locked_pmp_index();
            return req_n.is_some_and(|n| max_locked >= n as isize);
        }
        if (0x3a0..=0x3af).contains(&target_csr) {
            let cfg_idx = (target_csr - 0x3a0) as usize;
            let first_entry = if self.xlen == 64 { (cfg_idx / 2) * 8 } else { cfg_idx * 4 };
            return first_entry >= self.pmp_regions;
        }
        if (0x3b0..=0x3ef).contains(&target_csr) {
            let pmpidx = (target_csr - 0x3b0) as usize;
            // Spike `csrs.cc:192-193`：越界 pmpaddr 写入返回 true 并记录值为 0 的提交（不可忽略无提交）。
            if pmpidx >= self.pmp_regions {
                return false;
            }
            let rlb_known_zero = self.csr_bits_known_zero_or_reset("mseccfg", 1u64 << 2);
            if !rlb_known_zero {
                return false;
            }
            let pmpcfg_byte = |idx: usize| -> Option<u8> {
                if let Some(b) = self.pmp_cfg_raw.get(idx).copied().flatten() {
                    return Some((b & 0xff) as u8);
                }
                let (csr_name, shift) = if self.xlen == 64 {
                    (format!("pmpcfg{}", (idx / 8) * 2), (idx % 8) * 8)
                } else {
                    (format!("pmpcfg{}", idx / 4), (idx % 4) * 8)
                };
                self.csrs.get(&csr_name).map(|&v| ((v >> shift) & 0xff) as u8)
            };
            let locked = pmpcfg_byte(pmpidx).is_some_and(|cfg| (cfg & 0x80) != 0);
            let next_locked_tor = pmpidx + 1 < 64
                && pmpcfg_byte(pmpidx + 1).is_some_and(|cfg| (cfg & 0x80) != 0 && ((cfg >> 3) & 0x3) == 1);
            return locked || next_locked_tor;
        }
        if target_csr == 0x301 {
            let Some(old_c) = self.misa_old_bit(old_misa, 2) else {
                return false;
            };
            if !old_c || (line.pc & 2) == 0 {
                return false;
            }
            return self.csr_write_bit_after(line.encoding, old_c, 2) == Some(false);
        }
        if matches!(target_csr, 0xb03..=0xb1f | 0xb83..=0xb9f) {
            return !self.zihpm_enabled;
        }
        if target_csr == 0x607 {
            return !self.ssaia_enabled;
        }
        if target_csr == 0x7a4 {
            // Spike `csrs.h:734-740`: tinfo 写函数恒返回 false（静默忽略写入，不记录 CSR 提交）。
            return true;
        }
        false
    }

    /// 扫描当前已知 M 态 PMP 锁定位（优先查 `pmp_cfg_raw`，不因 SPMP 失效 `pmpcfg*` 而丢失 M 态锁定证据），返回 `0..self.pmp_regions` 中最高已锁定项编号（无返回 -1）。
    fn max_locked_pmp_index(&self) -> isize {
        let mut max_locked = -1isize;
        for idx in 0..self.pmp_regions.min(64) {
            let locked = if let Some(b) = self.pmp_cfg_raw[idx] {
                (b & 0x80) != 0
            } else {
                let (csr_name, shift) = if self.xlen == 64 {
                    (format!("pmpcfg{}", (idx / 8) * 2), (idx % 8) * 8)
                } else {
                    (format!("pmpcfg{}", idx / 4), (idx % 4) * 8)
                };
                self.csrs.get(&csr_name).is_some_and(|&v| ((v >> shift) & 0x80) != 0)
            };
            if locked {
                max_locked = idx as isize;
            }
        }
        max_locked
    }

    /// 按当前 `pmp_regions` 与 CSR 指令操作数计算写入 `mpmpdeleg(0x316)` 的目标项数（0..=64）。
    fn expected_mpmpdeleg_val(&self, encoding: u32) -> Option<usize> {
        let funct3 = (encoding >> 12) & 0x7;
        let rs1_uimm = ((encoding >> 15) & 0x1f) as usize;
        let old = self.pmp_regions as u64;
        let src = if funct3 >= 5 { u64::from(rs1_uimm as u32) } else { self.xregs[rs1_uimm] };
        let raw = match funct3 {
            1 | 5 => src,
            2 | 6 => old | src,
            3 | 7 => old & !src,
            _ => return None,
        };
        Some((raw & 0x7f).min(64) as usize)
    }

    /// 精确识别间接 CSR 选择器与数据寄存器（排除 RV32 中断挂起高半部 `0x154(siph)`/`0x254(vsiph)`/`0x354(miph)`）。
    #[inline]
    fn is_indirect_select_csr(csr: u16) -> bool {
        matches!(csr, 0x150 | 0x250 | 0x350)
    }

    #[inline]
    fn is_indirect_reg_csr(csr: u16) -> bool {
        matches!(csr, 0x151..=0x153 | 0x155..=0x157 | 0x251..=0x253 | 0x255..=0x257 | 0x351..=0x353 | 0x355..=0x357)
    }

    #[inline]
    fn is_aia_direct_perm_csr(csr: u16) -> bool {
        matches!(
            csr,
            0x001..=0x003
                | 0x017
                | 0x104
                | 0x10a
                | 0x10c..=0x10f
                | 0x114
                | 0x144
                | 0x154
                | 0x15c
                | 0x181
                | 0x214
                | 0x254
                | 0x25c
                | 0x308
                | 0x309
                | 0x30c..=0x30f
                | 0x313
                | 0x314
                | 0x318
                | 0x319
                | 0x31c..=0x31f
                | 0x354
                | 0x35c
                | 0x5a8
                | 0x608
                | 0x609
                | 0x60a
                | 0x60c..=0x60f
                | 0x612
                | 0x613
                | 0x614
                | 0x618
                | 0x61a
                | 0x61c..=0x61f
                | 0x646
                | 0x647
                | 0x654
                | 0x655
                | 0x656
                | 0x657
                | 0x6a8
                | 0x7b0..=0x7b3
                | 0xdb0
                | 0xeb0
                | 0xfb0
        )
    }

    /// Spike `csr_init.cc:389-419`, `encoding.h:221-222`: 返回 Smstateen CSR 的硬件可写掩码（PRIV114=bit 55, PRIV113=bit 56）。
    fn stateen_writable_mask(&self, target_csr: u16) -> u64 {
        let sstateen0_mask: u64 =
            1u64 | (if self.zfinx { 1u64 << 1 } else { 0 }) | (if self.zcmt_enabled { 1u64 << 2 } else { 0 });
        let hstateen0_mask: u64 = sstateen0_mask
            | (1u64 << 63)
            | (1u64 << 62)
            | (1u64 << 57)
            | (if self.sscsrind_enabled { 1u64 << 60 } else { 0 })
            | (if self.ssaia_enabled { (1u64 << 58) | (1u64 << 59) } else { 0 });
        let mstateen0_mask: u64 = hstateen0_mask
            | (if self.h_ext_enabled && self.xlen == 32 { 1u64 << 56 } else { 0 })
            | (if self.ssqosid_enabled { 1u64 << 55 } else { 0 });
        let full64 = match target_csr {
            0x10c => sstateen0_mask,
            0x10d..=0x10f => 0,
            0x60c | 0x61c => hstateen0_mask,
            0x60d..=0x60f | 0x61d..=0x61f => 1u64 << 63,
            0x30c | 0x31c => mstateen0_mask,
            0x30d..=0x30f | 0x31d..=0x31f => 1u64 << 63,
            _ => u64::MAX,
        };
        if matches!(target_csr, 0x31c..=0x31f | 0x61c..=0x61f) {
            full64 >> 32
        } else if self.xlen == 32 {
            full64 & 0xffff_ffff
        } else {
            full64
        }
    }

    /// 提取 Smstateen CSR 当前半部（RV32 低/高 32 位或 RV64 全 64 位）的已知 `(known_mask, known_val)`（未写入且未失效位按复位 0）。
    fn known_stateen_half(&self, base_name: &str, is_hi: bool) -> Option<(u64, u64)> {
        let shift = if is_hi { 32 } else { 0 };
        let wmask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
        if let Some(&v) = self.csrs.get(base_name) {
            return Some((wmask, (v >> shift) & wmask));
        }
        let hi_invalid = is_hi && self.invalidated_csrs.contains(&format!("{base_name}h"));
        let not_inv = !self.invalidated_csrs.contains(base_name) && !hi_invalid;
        if let Some(&(pm, pv)) = self.partial_csrs.get(base_name) {
            let p_half_m = (pm >> shift) & wmask;
            let p_half_v = (pv >> shift) & wmask;
            if self.isa_configured && not_inv {
                return Some((wmask, p_half_v));
            }
            return Some((p_half_m, p_half_v));
        }
        if self.isa_configured && not_inv {
            return Some((wmask, 0));
        }
        None
    }

    /// 校验 Smstateen 子级值 `val`（按 `target_csr` 所在 32/64 位视图）不得在父级已知为 0 的位上出现 1。
    fn stateen_parent_bits_allow(&self, target_csr: u16, val: u64, eff_v: Option<bool>) -> bool {
        if val == 0 {
            return true;
        }
        let is_hi = matches!(target_csr, 0x61c..=0x61f);
        let idx = match target_csr {
            0x10c..=0x10f => target_csr - 0x10c,
            0x60c..=0x60f => target_csr - 0x60c,
            0x61c..=0x61f => target_csr - 0x61c,
            _ => return true,
        };
        if let Some((pm, pv)) = self.known_stateen_half(&format!("mstateen{idx}"), is_hi) {
            if (val & pm & !pv) != 0 {
                return false;
            }
        }
        if matches!(target_csr, 0x10c..=0x10f) && eff_v == Some(true) {
            if let Some((pm, pv)) = self.known_stateen_half(&format!("hstateen{idx}"), false) {
                if (val & pm & !pv) != 0 {
                    return false;
                }
            }
        }
        true
    }

    #[inline]
    fn is_indirect_csr(csr: u16) -> bool {
        Self::is_indirect_select_csr(csr) || Self::is_indirect_reg_csr(csr)
    }

    #[inline]
    fn topei_val_ok(val: u64) -> bool {
        // Spike `imsic.h:21-22, 71`: IID 与 IPRIO 均为同一 11 位中断号，其余位恒 0。
        (val & !0x07ff_07ff) == 0 && ((val >> 16) & 0x7ff) == (val & 0x7ff)
    }

    /// 检查 `hstatus.VGEIN`（bits 17:12）是否可证明超出 Spike 实现范围 `1..=31`（`GEILEN = 31`）。
    fn hstatus_vgein_invalid(&self) -> bool {
        const VGEIN_MASK: u64 = 0x0003_f000;
        let vgein = if let Some(&hv) = self.csrs.get("hstatus") {
            Some((hv >> 12) & 0x3f)
        } else if let Some(&(pm, pv)) = self.partial_csrs.get("hstatus") {
            ((pm & VGEIN_MASK) == VGEIN_MASK).then_some((pv >> 12) & 0x3f)
        } else if self.isa_configured && !self.invalidated_csrs.contains("hstatus") {
            Some(0)
        } else {
            None
        };
        vgein.is_some_and(|g| g == 0 || g > 31)
    }

    /// 计算 SPMP 配置代理偏移 `off` 在当前 `pmp_regions` 下的可见读回值（对齐 Spike `csrs.cc:400-404`：越界恒读 0）。
    fn spmp_cfg_visible_old(&self, off: usize) -> Option<u64> {
        if self.pmp_regions + off >= 64 {
            Some(0)
        } else {
            self.spmp_cfg_proxy_vals.get(off).copied().flatten().map(u64::from)
        }
    }

    #[inline]
    fn is_imsic_reserved_slot(sel: u64) -> bool {
        sel == 0x71 || (0x73..=0x7f).contains(&sel)
    }

    /// 校验 AIA 间接槽位的值约束（对齐 Spike `imsic.cc:28-35, 134-150`）：
    /// - IPRIO `0x30..=0x3f`（非虚拟化）与保留槽位 `0x71`/`0x73..=0x7f` 恒为 0；
    /// - `0x70` (`EIDELIVERY`) 仅 bit 0 有效；
    /// - `0x80` (`EIP0`) 与 `0xc0` (`EIE0`) 的 bit 0 恒为 0。
    #[inline]
    fn aia_slot_val_ok(sel: u64, eff_vs: bool, val: u64) -> bool {
        if Self::is_imsic_reserved_slot(sel) || (!eff_vs && (0x30..=0x3f).contains(&sel)) {
            val == 0
        } else if sel == 0x70 {
            (val & !1) == 0
        } else if matches!(sel, 0x80 | 0xc0) {
            (val & 1) == 0
        } else {
            true
        }
    }

    /// 按具体虚拟化态 `v` 查询间接 CSR 选择器（`miselect`/`siselect`/`vsiselect`）的已知前态（含复位态 0）。
    fn indirect_selector_val(&self, target_csr: u16, eff_v: Option<bool>) -> Option<u64> {
        let sel_name = match target_csr {
            0x351..=0x353 | 0x355..=0x357 => "miselect",
            0x251..=0x253 | 0x255..=0x257 => "vsiselect",
            0x151..=0x153 | 0x155..=0x157 if eff_v == Some(false) => "siselect",
            0x151..=0x153 | 0x155..=0x157 if eff_v == Some(true) => "vsiselect",
            _ => return None,
        };
        if let Some(&v) = self.csrs.get(sel_name) {
            Some(v)
        } else if self.isa_configured && !self.invalidated_csrs.contains(sel_name) {
            Some(0)
        } else {
            None
        }
    }

    /// 判断在给定具体虚拟化态 `v` 与特权级下，间接 CSR（精确排除 `0x154`/`0x254`/`0x354`）访问是否合法
    /// （对齐 Spike `csr_init.cc:15-20, 455-579`、`imsic.cc:25-29, 134-153`、`csrs.cc:36-53, 1468-1484, 2093-2184, 2531-2540, 2618-2644`）。
    fn indirect_csr_access_allowed_for_v(&self, target_csr: u16, privilege: u8, is_write: bool, v: bool) -> bool {
        // 0. 直接 AIA / VTI / Smstateen CSR 权限检查：
        // - sip/sie (0x144/0x104): VS 态下 hvictl.VTI(bit 30)==1 触发虚拟指令异常；
        // - RV32 mieh/miph/sieh/siph/vsieh/vsiph (0x314/0x354/0x114/0x154/0x214/0x254) 与 *topei (0x35c/0x15c/0x25c)；
        // - Smstateen mstateen0..3[h] / hstateen0..3[h] / sstateen0..3 (0x30c..0x30f, 0x31c..0x31f, 0x60c..0x60f, 0x61c..0x61f, 0x10c..0x10f)。
        if Self::is_aia_direct_perm_csr(target_csr) {
            let vti_one = self.csrs.get("hvictl").is_some_and(|&val| (val & (1u64 << 30)) != 0)
                || self
                    .partial_csrs
                    .get("hvictl")
                    .is_some_and(|&(pm, pv)| (pm & (1u64 << 30)) != 0 && (pv & (1u64 << 30)) != 0);
            let mvien_seip_one = self.csrs.get("mvien").is_some_and(|&val| (val & 0x200) != 0)
                || self.partial_csrs.get("mvien").is_some_and(|&(pm, pv)| (pm & 0x200) != 0 && (pv & 0x200) != 0);
            match target_csr {
                0x001..=0x003 => {
                    // Spike `csrs.cc:1738-1758`: Zfinx 下 fflags/frm/fcsr 受 Smstateen.FCSR (bit 1) 门控。
                    if self.zfinx && self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 1) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 1) {
                            return false;
                        }
                        if privilege < 1 && self.csr_bits_known_zero_or_reset("sstateen0", 1u64 << 1) {
                            return false;
                        }
                    }
                    return true;
                }
                0x017 => {
                    // Spike `csrs.cc:917-922, 2054-2073`: jvt 要求 Zcmt、动态有效 Zca 与各级 stateen0.JVT (bit 2)。
                    if !self.zcmt_enabled || !self.effective_zca_enabled() {
                        return false;
                    }
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 2) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 2) {
                            return false;
                        }
                        if privilege < 1 && self.csr_bits_known_zero_or_reset("sstateen0", 1u64 << 2) {
                            return false;
                        }
                    }
                    return true;
                }
                0x104 | 0x144 => {
                    // Spike `csrs.cc:1086-1092, 1110-1116`: VS 态下 hvictl.VTI==1 访问 sie/sip 触发虚拟指令异常。
                    return !(v && vti_one);
                }
                0x10a => {
                    // Spike `csrs.cc:1926-1935`: senvcfg 受 mstateen0.HENVCFG(62) 与 hstateen0.SENVCFG(62) 门控。
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 62) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 62) {
                            return false;
                        }
                    }
                    return true;
                }
                0x60a | 0x61a => {
                    if self.h_ext_disabled() || v {
                        return false;
                    }
                    if target_csr == 0x61a && self.xlen != 32 {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 62)
                    {
                        return false;
                    }
                    return true;
                }
                0x181 => {
                    // Spike `csrs.cc:2243-2256`: srmcfg 要求 Ssqosid、非虚拟化态与 mstateen0.PRIV114(55)。
                    if !self.ssqosid_enabled || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 55)
                    {
                        return false;
                    }
                    return true;
                }
                0x5a8 => {
                    // Spike `csrs.cc:2271-2281`: scontext 受 mstateen0.HCONTEXT(57) 与 hstateen0.SCONTEXT(57) 门控。
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 57) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 57) {
                            return false;
                        }
                    }
                    return true;
                }
                0x6a8 => {
                    if self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 57)
                    {
                        return false;
                    }
                    return true;
                }
                0x7b0..=0x7b3 => return false, // Debug-mode-only CSRs (dcsr/dpc/dscratch0/dscratch1)
                0x612 => {
                    // Spike `csrs.cc:838-844`, `encoding.h:222`: RV32 hedelegh 受 mstateen0.PRIV113(56) 门控。
                    if self.xlen != 32 || self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 56)
                    {
                        return false;
                    }
                    return true;
                }
                0x308 | 0x309 | 0xfb0 => return self.smaia_enabled,
                0x313 | 0x318 | 0x319 => return self.xlen == 32 && self.smaia_enabled,
                0x614 | 0x654 => return false, // Spike 未注册 hieh / hiph
                0x608 | 0x609 | 0x646 | 0x647 | 0xeb0 => {
                    if !self.ssaia_enabled || self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 59)
                    {
                        return false;
                    }
                    return true;
                }
                0x613 | 0x618 | 0x655 | 0x656 | 0x657 => {
                    if self.xlen != 32 || !self.ssaia_enabled || self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 59)
                    {
                        return false;
                    }
                    return true;
                }
                0xdb0 => {
                    // Spike `csrs.cc:2435-2445, 2492-2521`: hvictl.VTI==1 不陷阱 stopi，而是选择虚拟中断返回值。
                    if !self.ssaia_enabled {
                        return false;
                    }
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 59) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 59) {
                            return false;
                        }
                    }
                    return true;
                }
                0x30c..=0x30f => return self.smstateen_enabled,
                0x31c..=0x31f => return self.xlen == 32 && self.smstateen_enabled,
                0x60c..=0x60f | 0x61c..=0x61f => {
                    if !self.smstateen_enabled || self.h_ext_disabled() || v {
                        return false;
                    }
                    if (0x61c..=0x61f).contains(&target_csr) && self.xlen != 32 {
                        return false;
                    }
                    let idx = if target_csr >= 0x61c { target_csr - 0x61c } else { target_csr - 0x60c };
                    let mname = format!("mstateen{idx}");
                    return !(privilege < 3 && self.csr_bits_known_zero_or_reset(&mname, 1u64 << 63));
                }
                0x10c..=0x10f => {
                    if !self.smstateen_enabled {
                        return false;
                    }
                    let idx = target_csr - 0x10c;
                    if privilege < 3 && self.csr_bits_known_zero_or_reset(&format!("mstateen{idx}"), 1u64 << 63) {
                        return false;
                    }
                    if v && self.csr_bits_known_zero_or_reset(&format!("hstateen{idx}"), 1u64 << 63) {
                        return false;
                    }
                    return true;
                }
                0x314 | 0x354 => return self.xlen == 32 && self.smaia_enabled,
                0x114 | 0x154 => {
                    if self.xlen != 32 || !self.ssaia_enabled {
                        return false;
                    }
                    // Spike `csrs.cc:805-830, 1086-1092, 2004-2006`: hvictl.VTI(bit 30)==1 时 VS 访问 sieh/siph 触发虚拟指令异常。
                    if v && vti_one {
                        return false;
                    }
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 59) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 59) {
                            return false;
                        }
                    }
                    return true;
                }
                0x214 | 0x254 => {
                    if self.xlen != 32 || !self.ssaia_enabled || self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 59)
                    {
                        return false;
                    }
                    return true;
                }
                0x35c => return self.smaia_enabled,
                0x15c => {
                    if !self.ssaia_enabled {
                        return false;
                    }
                    if !v && privilege < 3 && mvien_seip_one {
                        return false;
                    }
                    if v && self.hstatus_vgein_invalid() {
                        return false;
                    }
                    if self.smstateen_enabled {
                        if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 58) {
                            return false;
                        }
                        if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 58) {
                            return false;
                        }
                    }
                    return true;
                }
                0x25c => {
                    if !self.ssaia_enabled || self.h_ext_disabled() || v {
                        return false;
                    }
                    if self.hstatus_vgein_invalid() {
                        return false;
                    }
                    if self.smstateen_enabled
                        && privilege < 3
                        && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 58)
                    {
                        return false;
                    }
                    return true;
                }
                _ => {}
            }
        }
        if !Self::is_indirect_csr(target_csr) {
            return true;
        }
        // 1. 扩展注册与 HS/VS 权限检查（Smcsrind / Sscsrind / H）
        let is_m_ind = matches!(target_csr, 0x350..=0x353 | 0x355..=0x357);
        let is_s_ind = matches!(target_csr, 0x150..=0x153 | 0x155..=0x157);
        let is_vs_ind = matches!(target_csr, 0x250..=0x253 | 0x255..=0x257);
        if is_m_ind && !self.smcsrind_enabled {
            return false;
        }
        if is_s_ind && !self.sscsrind_enabled {
            return false;
        }
        if is_vs_ind && (!self.sscsrind_enabled || self.h_ext_disabled() || v) {
            // 直接访问 HS 专属 `vsiselect`/`vsireg*` 在 V=true 下必触发虚拟指令异常（Spike `csrs.cc:36-53`）。
            return false;
        }
        // 2. Smstateen CSRIND(bit 60) 权限检查（Spike `csrs.cc:2097-2103`）
        if self.smstateen_enabled && (is_s_ind || is_vs_ind) {
            if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", 1u64 << 60) {
                return false;
            }
            if v && self.csr_bits_known_zero_or_reset("hstateen0", 1u64 << 60) {
                return false;
            }
        }
        // 选择器本身（miselect/siselect/vsiselect）无需查代理槽位。
        if Self::is_indirect_select_csr(target_csr) {
            return true;
        }
        // 3. 确定规范视图：vsireg* 直接访问等价于虚拟化视图。
        let eff_vs = is_vs_ind || (is_s_ind && v);
        let Some(sel) = self.indirect_selector_val(target_csr, Some(eff_vs)) else {
            // 选择器未知时，仅放行 Spike 至少可能注册过代理的间接寄存器。
            return matches!(target_csr, 0x151 | 0x152 | 0x251 | 0x351 | 0x352)
                || (self.xlen == 32 && matches!(target_csr, 0x155 | 0x156));
        };
        // 4. Sspmp 代理（mireg/mireg2 与非虚拟化 sireg/sireg2，0x100..=0x13f）
        let mapped_sspmp = self.sspmp_enabled
            && (0x100..=0x13f).contains(&sel)
            && (matches!(target_csr, 0x351 | 0x352) || (matches!(target_csr, 0x151 | 0x152) && !eff_vs));
        if mapped_sspmp {
            return true;
        }
        // 5. AIA IPRIO / IMSIC 代理（仅 mireg/sireg/vsireg）
        let aia_reg = matches!(target_csr, 0x351 | 0x151 | 0x251)
            && ((target_csr == 0x351 && self.smaia_enabled)
                || (matches!(target_csr, 0x151 | 0x251) && self.ssaia_enabled));
        if aia_reg {
            let iprio_hit = !eff_vs && (0x30..=0x3f).contains(&sel) && (self.xlen == 32 || (sel & 1) == 0);
            let imsic_hit =
                (0x70..=0x7f).contains(&sel) || ((0x80..=0xff).contains(&sel) && (self.xlen == 32 || (sel & 1) == 0));
            if iprio_hit || imsic_hit {
                // Spike `csrs.cc:2622-2626`: mvien.SEIP(bit 9) == 1 时，S 态显式访问非虚拟化 IMSIC 触发非法指令异常。
                if !eff_vs && !is_m_ind && imsic_hit && privilege < 3 {
                    let mvien_seip_one = self.csrs.get("mvien").is_some_and(|&val| (val & 0x200) != 0)
                        || self
                            .partial_csrs
                            .get("mvien")
                            .is_some_and(|&(pm, pv)| (pm & 0x200) != 0 && (pv & 0x200) != 0);
                    if mvien_seip_one {
                        return false;
                    }
                }
                // Smstateen AIA(bit 59) / IMSIC(bit 58) 检查
                if self.smstateen_enabled && !is_m_ind {
                    let st_bit = if iprio_hit { 1u64 << 59 } else { 1u64 << 58 };
                    if privilege < 3 && self.csr_bits_known_zero_or_reset("mstateen0", st_bit) {
                        return false;
                    }
                    if v && self.csr_bits_known_zero_or_reset("hstateen0", st_bit) {
                        return false;
                    }
                }
                // VS IMSIC（vsireg 或虚拟化 sireg）要求 hstatus.VGEIN(bits 17:12) 在 1..=31 内（Spike `platform.h:11`、`csrs.cc:2661-2664`）。
                if eff_vs && imsic_hit && self.hstatus_vgein_invalid() {
                    return false;
                }
                return true;
            }
        }
        // 6. Ssccfg / Smcdeleg 计数器间接代理（仅非虚拟化 sireg/sireg2 及 RV32 sireg4/sireg5，0x40/0x42/0x43..=0x5f[sireg5:0x5e]）
        if self.scountinhibit_enabled && !eff_vs && matches!(target_csr, 0x151 | 0x152 | 0x155 | 0x156) {
            let slot_ok = match target_csr {
                0x151 | 0x152 => {
                    (matches!(sel, 0x40 | 0x42) && self.zicntr_enabled)
                        || ((0x43..=0x5f).contains(&sel) && self.zihpm_enabled)
                }
                0x155 if self.xlen == 32 => {
                    (matches!(sel, 0x40 | 0x42) && self.zicntr_enabled)
                        || ((0x43..=0x5f).contains(&sel) && self.zihpm_enabled)
                }
                0x156 if self.xlen == 32 => {
                    // Spike `csr_init.cc:551-553` 循环使用严格小于，仅注册 0x43..=0x5e。
                    (matches!(sel, 0x40 | 0x42) && self.zicntr_enabled && self.smcntrpmf_enabled)
                        || ((0x43..=0x5e).contains(&sel) && self.zihpm_enabled && self.sscofpmf_enabled)
                }
                _ => false,
            };
            if slot_ok {
                // Spike `csr_init.cc:491-555`、`csrs.cc:46-47, 1468-1469`: 计数器及配置代理均使用只读 CSR 编号，禁止写入。
                if is_write {
                    return false;
                }
                let offset = sel - 0x40;
                // Smcdeleg 独有检查：所有特权级须 menvcfg.CDE == 1 且 mcounteren[offset] == 1。
                if self.smcdeleg_enabled {
                    if self.csr_bits_known_zero_or_reset("menvcfg", 1u64 << 60)
                        || self.csr_bits_known_zero_or_reset("mcounteren", 1u64 << offset)
                    {
                        return false;
                    }
                } else if privilege < 3 && self.csr_bits_known_zero_or_reset("mcounteren", 1u64 << offset) {
                    // 仅启用 Ssccfg 时，底层 counter_csr_t / counter_proxy_csr_t 在 S 态仍检查 mcounteren[offset]。
                    return false;
                }
                return true;
            }
        }
        false
    }

    /// 依据前态（绝不看日志）消解间接 CSR 访问的有效虚拟化态 `V`：
    /// - 返回 `None` 表示当前唯一或全部可行虚拟化上下文均必触发陷阱（应拒绝）；
    /// - 返回 `Some(resolved_v)` 表示可行上下文（若原 `eff_v == None` 且仅 S 或 VS 之一可行，则唯一确定为 `Some(false)` / `Some(true)`）。
    fn resolve_indirect_eff_v(
        &self,
        target_csr: u16,
        privilege: u8,
        is_write: bool,
        eff_v: Option<bool>,
    ) -> Option<Option<bool>> {
        if !Self::is_indirect_csr(target_csr) && !Self::is_aia_direct_perm_csr(target_csr) {
            return Some(eff_v);
        }
        match eff_v {
            Some(v) => self.indirect_csr_access_allowed_for_v(target_csr, privilege, is_write, v).then_some(Some(v)),
            None => {
                let s_ok = self.indirect_csr_access_allowed_for_v(target_csr, privilege, is_write, false);
                let vs_ok = self.indirect_csr_access_allowed_for_v(target_csr, privilege, is_write, true);
                match (s_ok, vs_ok) {
                    (false, false) => None,
                    (true, false) => Some(Some(false)),
                    (false, true) => Some(Some(true)),
                    (true, true) => Some(None),
                }
            }
        }
    }

    /// 在给定具体虚拟化态 `v` 下校验间接 CSR（`mireg*`/`sireg*`/`vsireg*`）写入提交（支持 Sspmp 代理与普通外层提交）。
    fn validate_indirect_write_for_v(&self, line: &SpikeCommitLine, target_csr: u16, v: bool) -> bool {
        if !self.indirect_csr_access_allowed_for_v(target_csr, line.privilege, true, v) {
            return false;
        }
        let csr_commits: Vec<(&str, u64)> = line
            .commits
            .iter()
            .filter_map(|c| match c {
                SpikeCommit::Csr(n, val) => Some((n.as_str(), *val)),
                _ => None,
            })
            .collect();
        match self.sspmp_proxy_target(target_csr, line.privilege, Some(v)) {
            Some((is_cfg, off, Some(exp_raw_num), must_commit)) => {
                if csr_commits.is_empty() {
                    if must_commit {
                        return false;
                    }
                } else if csr_commits.len() != 1 || spike_csr_name_to_low_num(csr_commits[0].0) != Some(exp_raw_num) {
                    return false;
                } else if is_cfg {
                    // Spike `csr_init.cc:634`、`encoding.h:394-409`: spmpcfg 有效掩码为 0x39f（bits 5..=6 保留为 0）。
                    const SPMPCFG_MASK: u64 = 0x39f;
                    let committed_val = csr_commits[0].1;
                    if (committed_val & !SPMPCFG_MASK) != 0 {
                        return false;
                    }
                    let funct3 = (line.encoding >> 12) & 0x7;
                    let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                    let src = if funct3 >= 5 { u64::from(rs1_uimm as u32) } else { self.xregs[rs1_uimm] };
                    let old_proxy = self.spmp_cfg_proxy_vals.get(off).copied().flatten().map(u64::from);
                    let rd = ((line.encoding >> 7) & 0x1f) as usize;
                    if rd != 0 {
                        if let Some(old_v) = old_proxy {
                            if line
                                .commits
                                .iter()
                                .any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && *val != old_v))
                            {
                                return false;
                            }
                        }
                    }
                    match funct3 {
                        1 | 5 => {
                            if committed_val != (src & SPMPCFG_MASK) {
                                return false;
                            }
                        }
                        2 | 6 => {
                            let req_set = src & SPMPCFG_MASK;
                            if (committed_val & req_set) != req_set {
                                return false;
                            }
                            if let Some(old_v) = old_proxy {
                                if committed_val != ((old_v | req_set) & SPMPCFG_MASK) {
                                    return false;
                                }
                            }
                        }
                        3 | 7 => {
                            let req_clr = src & SPMPCFG_MASK;
                            if (committed_val & req_clr) != 0 {
                                return false;
                            }
                            if let Some(old_v) = old_proxy {
                                if committed_val != ((old_v & !req_clr) & SPMPCFG_MASK) {
                                    return false;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                true
            }
            Some((_, _, None, _)) => csr_commits.is_empty(),
            None => {
                // Spike `imsic.cc:25-35, 134-150`、`csrs.cc:2653-2658`：校验 IPRIO / IMSIC 槽位固定零位与掩码及 rd 返回值。
                let eff_t = if v { virtualized_s_to_vs_csr(target_csr).unwrap_or(target_csr) } else { target_csr };
                let expected_outer = canonical_standard_csr_name(eff_t);
                let eff_vs = matches!(target_csr, 0x251..=0x253 | 0x255..=0x257)
                    || (matches!(target_csr, 0x151..=0x153 | 0x155..=0x157) && v);
                let aia_sel = matches!(target_csr, 0x151 | 0x251 | 0x351)
                    .then(|| self.indirect_selector_val(target_csr, Some(eff_vs)))
                    .flatten();
                if let Some(sel) = aia_sel {
                    let rd = ((line.encoding >> 7) & 0x1f) as usize;
                    if rd != 0
                        && line
                            .commits
                            .iter()
                            .any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && !Self::aia_slot_val_ok(sel, eff_vs, *val)))
                    {
                        return false;
                    }
                    if csr_commits.iter().any(|&(_, val)| !Self::aia_slot_val_ok(sel, eff_vs, val)) {
                        return false;
                    }
                }
                !csr_commits.is_empty() && csr_commits.iter().all(|&(nm, _)| expected_outer.as_deref() == Some(nm))
            }
        }
    }

    /// 依据指令目标与前态（绝不依赖日志内容）判断是否走 Sspmp 间接代理（对齐 Spike `csr_init.cc:633-642`、`processor.cc:231-240`、`csrs.cc:97-102, 351-420`）：
    /// 返回 `Some((is_cfg, off, outcome))`：
    /// - `outcome = (None, false)`：确定无 CSR 提交（越界、命中 `const_csr_t`、已锁定或 `next_locked_and_tor()`）；
    /// - `outcome = (Some(raw_num), true)`：确定必须提交唯一底层编号 `raw_num`；
    /// - `outcome = (Some(raw_num), false)`：锁定/RLB 状态未知，允许提交 `raw_num` 或空提交（均禁止外层 `mireg*`/`sireg*`）。
    fn sspmp_proxy_target(
        &self,
        target_csr: u16,
        privilege: u8,
        eff_v: Option<bool>,
    ) -> Option<(bool, usize, Option<u16>, bool)> {
        if !self.sspmp_enabled {
            return None;
        }
        let is_cfg = match target_csr {
            0x351 => false,
            0x352 => true,
            0x151 if eff_v == Some(false) => false,
            0x152 if eff_v == Some(false) => true,
            _ => return None,
        };
        let sel = self.indirect_selector_val(target_csr, eff_v)?;
        if !(0x100..=0x13f).contains(&sel) {
            return None;
        }
        let off = (sel - 0x100) as usize;
        const MAX_PMP: usize = 64;
        let idx = self.pmp_regions + off;
        if idx >= MAX_PMP {
            return Some((is_cfg, off, None, false));
        }
        if is_cfg {
            // Spike `csrs.cc:406-419`: idx >= 64 或 locked 时返回 false（无提交）。
            match self.pmp_cfg_raw[idx] {
                Some(cfg) if (cfg & 0x80) != 0 => Some((true, off, None, false)),
                Some(_) => Some((true, off, Some(off as u16), true)),
                None => Some((true, off, Some(off as u16), false)),
            }
        } else {
            // Spike `csrs.cc:97-102, 351-358`:
            // `(prv != PRV_M && locked) || (!mseccfg.RLB && next_locked && next_tor)` 时返回 false（无提交）。
            let self_locked =
                if privilege != 3 { self.pmp_cfg_raw[idx].map(|cfg| (cfg & 0x80) != 0) } else { Some(false) };
            let rlb_zero = self.csr_bits_known_zero_or_reset("mseccfg", 1u64 << 2);
            let rlb_one = self.csrs.get("mseccfg").is_some_and(|&v| (v & 4) != 0)
                || self.partial_csrs.get("mseccfg").is_some_and(|&(pm, pv)| (pm & 4) != 0 && (pv & 4) != 0);
            let next_locked_tor = if idx + 1 >= MAX_PMP || rlb_one {
                Some(false)
            } else if let Some(cfg) = self.pmp_cfg_raw[idx + 1] {
                if (cfg & 0x80) == 0 || ((cfg >> 3) & 0x3) != 1 {
                    Some(false)
                } else if rlb_zero {
                    Some(true)
                } else {
                    None
                }
            } else {
                None
            };
            if self_locked == Some(true) || next_locked_tor == Some(true) {
                Some((false, off, None, false))
            } else if self_locked == Some(false) && next_locked_tor == Some(false) {
                Some((false, off, Some(idx as u16), true))
            } else {
                Some((false, off, Some(idx as u16), false))
            }
        }
    }

    /// 结合当前滚动状态与 XLEN 校验单条已解析提交：
    /// 1. 执行 `validate_commit_line_for_xlen` 与物理访存地址证明（分页模式阻断 VA/PA 混用）；
    /// 2. 全部 CSR 访问（含只读）：校验 FS/VS 非 Off（区分 Zfinx）、`mstatus`/`sstatus` 跨视图共享位一致性；
    /// 3. 显式 CSR 写：核验 `misa`/`pmpaddr` 缺失写回仅在可证明被硬件忽略时放行，统一核验 `CSRRWI` 立即数与父子/状态位掩码；
    /// 4. 浮点运算/访存与向量配置：校验前态 FS/VS 非 Off、`fflags` 只增不减、`frm` 不被篡改、
    ///    `mstatus`/`sstatus` 跨视图非目标位保护与 FS/VS->Dirty+SD=1 合法迁移，以及 `VSET*VL*` 的 `vill`/`AVL`（含 `rd=rs1=x0`）一致性。
    pub fn validate_commit_line(&self, line: &SpikeCommitLine) -> bool {
        if !validate_commit_line_for_xlen(line, self.xlen) {
            return false;
        }
        if !self.is_data_mem_provably_physical(line) {
            return false;
        }
        let known_field = |sub: &str, parent: &str, shift: u32, width_mask: u64| -> Option<u64> {
            if let Some(&v) = self.csrs.get(sub) {
                return Some(v & width_mask);
            }
            if let Some(&pv) = self.csrs.get(parent) {
                return Some((pv >> shift) & width_mask);
            }
            if let Some(&(pmask, pval)) = self.partial_csrs.get(parent) {
                let field_mask = width_mask << shift;
                if (pmask & field_mask) == field_mask {
                    return Some((pval >> shift) & width_mask);
                }
            }
            None
        };
        let known_status_field = |shift: u32| -> Option<u64> {
            let field_mask = 0x3u64 << shift;
            for name in ["mstatus", "sstatus"] {
                if let Some(&v) = self.csrs.get(name) {
                    return Some((v >> shift) & 0x3);
                }
                if let Some(&(pmask, pval)) = self.partial_csrs.get(name) {
                    if (pmask & field_mask) == field_mask {
                        return Some((pval >> shift) & 0x3);
                    }
                }
            }
            None
        };
        let known_vsstatus_field = |shift: u32| -> Option<u64> {
            let field_mask = 0x3u64 << shift;
            if let Some(&v) = self.csrs.get("vsstatus") {
                return Some((v >> shift) & 0x3);
            }
            if let Some(&(pmask, pval)) = self.partial_csrs.get("vsstatus") {
                if (pmask & field_mask) == field_mask {
                    return Some((pval >> shift) & 0x3);
                }
            }
            None
        };
        let eff_virtualized = self.effective_virtualized(line.privilege);
        let allow_vsstatus_dirty = line.privilege < 3 && eff_virtualized != Some(false);
        let status_off_for_context = |shift: u32| -> bool {
            known_status_field(shift) == Some(0)
                || (eff_virtualized == Some(true) && known_vsstatus_field(shift) == Some(0))
        };
        // 区分复位态（未写过且未失效的 mstatus/sstatus 在 Spike 中复位 FS=VS=0）与陷阱失效后的未知态。
        let status_off_or_reset_for_context = |shift: u32| -> bool {
            let m_off = match known_status_field(shift) {
                Some(v) => v == 0,
                None => !self.invalidated_csrs.contains("mstatus") && !self.invalidated_csrs.contains("sstatus"),
            };
            let vs_off = eff_virtualized == Some(true)
                && match known_vsstatus_field(shift) {
                    Some(v) => v == 0,
                    None => !self.invalidated_csrs.contains("vsstatus"),
                };
            m_off || vs_off
        };
        let status_off_for_vec = || -> bool {
            if self.isa_configured {
                status_off_or_reset_for_context(9)
            } else {
                status_off_for_context(9)
            }
        };
        let status_off_for_fp = || -> bool {
            if self.isa_configured {
                status_off_or_reset_for_context(13)
            } else {
                status_off_for_context(13)
            }
        };
        let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
        let sd_bit = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
        // 区分 sstatus 共享读掩码（含 RV64 只读 UXL[33:32]、只读 UBE[6]、Zvtbase MS[30:29] 与派生 SD）和可写掩码（不含 UXL/UBE/SD）。
        let ms_mask = if self.zvtbase_enabled { 0x6000_0000u64 } else { 0u64 };
        let sstatus_mask = (if self.xlen == 64 { 0x8000_0003_018d_e762u64 } else { 0x818d_e762u64 }) | ms_mask;
        let sstatus_write_mask = 0x018d_e722u64 | ms_mask;
        let check_sstatus_sd = |val: u64| -> bool {
            let fs = (val >> 13) & 0x3;
            let vs = (val >> 9) & 0x3;
            let xs = (val >> 15) & 0x3;
            let ms = if self.zvtbase_enabled { (val >> 29) & 0x3 } else { 0 };
            let expected_sd = fs == 3 || vs == 3 || xs == 3 || ms == 3;
            ((val & sd_bit) != 0) == expected_sd
        };
        // 若同条提交同时包含 mstatus 与 sstatus，核验共享位严格一致。
        let line_mstatus = line.commits.iter().find_map(|c| match c {
            SpikeCommit::Csr(n, v) if n == "mstatus" => Some(*v),
            _ => None,
        });
        let line_sstatus = line.commits.iter().find_map(|c| match c {
            SpikeCommit::Csr(n, v) if n == "sstatus" => Some(*v),
            _ => None,
        });
        if let (Some(ms), Some(ss)) = (line_mstatus, line_sstatus) {
            if ((ms ^ ss) & sstatus_mask) != 0 {
                return false;
            }
        }
        let status_unrelated_changed = |csr_name: &str, new_val: u64, allowed_change_mask: u64| -> bool {
            let check_mask = full_mask & !allowed_change_mask;
            let check_against = |other: &str, mask: u64| -> bool {
                if let Some(&old_val) = self.csrs.get(other) {
                    if ((old_val ^ new_val) & mask) != 0 {
                        return true;
                    }
                }
                if let Some(&(pmask, pval)) = self.partial_csrs.get(other) {
                    let m = pmask & mask;
                    if ((pval ^ new_val) & m) != 0 {
                        return true;
                    }
                }
                false
            };
            if check_against(csr_name, check_mask) {
                return true;
            }
            // 跨视图投影校验：切换 mstatus / sstatus 提交视图时仍核验共享无关位。
            match csr_name {
                "sstatus" => check_against("mstatus", check_mask & sstatus_mask),
                "mstatus" => check_against("sstatus", check_mask & sstatus_mask),
                _ => false,
            }
        };
        let check_dirty_status_commit = |csr_name: &str, new_val: u64, shift: u32| -> bool {
            if csr_name == "vsstatus" && !allow_vsstatus_dirty {
                return false;
            }
            let allowed_mask = sd_bit | (0x3u64 << shift);
            if status_unrelated_changed(csr_name, new_val, allowed_mask) {
                return false;
            }
            ((new_val >> shift) & 0x3) == 3 && (new_val & sd_bit) != 0
        };
        let is_csr_access = line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7);
        // RV32E 仅允许 x0..x15；正常执行模式下必陷阱指令 (ECALL/EBREAK/C.EBREAK) 与调试专用 DRET 不得作为退休提交。
        if self.e_ext_enabled && line.commits.iter().any(|c| matches!(c, SpikeCommit::XReg(r, _) if *r >= 16)) {
            return false;
        }
        if (line.width == 32 && matches!(line.encoding, 0x0000_0073 | 0x0010_0073 | 0x7b20_0073))
            || (line.width == 16 && line.encoding == 0x9002)
        {
            return false;
        }

        let mut resolved_misa_old: Option<u64> = None;
        if is_csr_access {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            // HS 专属 CSR（csr[9:8] == 2）：VS 态或未启用 H 扩展时一律拒绝（覆盖 M/HS/VS 上下文）。
            if ((target_csr >> 8) & 0x3) == 2 && (eff_virtualized == Some(true) || self.h_ext_disabled()) {
                return false;
            }
            if target_csr == 0x301 {
                match self.resolved_old_misa(line) {
                    Ok(v) => resolved_misa_old = v,
                    Err(()) => return false,
                }
            }
            if target_csr == 0x316 && !self.smpmpdeleg_enabled {
                return false;
            }
            if (0x3a0..=0x3af).contains(&target_csr) && self.pmp_regions == 0 {
                return false;
            }
            if (0x3b0..=0x3ef).contains(&target_csr) {
                let pmpidx = (target_csr - 0x3b0) as usize;
                if self.pmp_regions == 0 || self.pmp_unmapped[pmpidx] {
                    return false;
                }
            }
            if target_csr == 0x120 {
                // Spike `csr_init.cc:451-452`、`csrs.cc:2363-2379`：注册需 Smcdeleg || Ssccfg，访问在所有特权级（含 M 态）均须 menvcfg.CDE == 1；
                // rd != 0 时核验返回旧值等于 `mcountinhibit & mcounteren`。
                if !self.scountinhibit_enabled || self.csr_bits_known_zero_or_reset("menvcfg", 1u64 << 60) {
                    return false;
                }
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                if rd != 0 {
                    let known_mce = self.csrs.get("mcounteren").copied().or_else(|| {
                        (self.isa_configured && !self.invalidated_csrs.contains("mcounteren")).then_some(0)
                    });
                    let old_mci = self.csrs.get("mcountinhibit").copied().or_else(|| {
                        (self.isa_configured && !self.invalidated_csrs.contains("mcountinhibit")).then_some(0)
                    });
                    if let (Some(mce), Some(om)) = (known_mce, old_mci) {
                        let exp_old = om & (mce & 0xffff_ffff);
                        if line
                            .commits
                            .iter()
                            .any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && *val != exp_old))
                        {
                            return false;
                        }
                    }
                }
            }
            if Self::is_indirect_csr(target_csr) || Self::is_aia_direct_perm_csr(target_csr) {
                let is_write = is_riscv_guaranteed_csr_write(line.encoding, line.width);
                let Some(res_v) = self.resolve_indirect_eff_v(target_csr, line.privilege, is_write, eff_virtualized)
                else {
                    return false;
                };
                // 校验 AIA IPRIO/IMSIC 槽位读回固定零位/掩码、`*topei` 固定掩码与字段相等性、以及 Sspmp 配置代理可见旧值（含只读/正常/锁定/越界写）。
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                if matches!(target_csr, 0x15c | 0x25c | 0x35c) {
                    let topei_name = match target_csr {
                        0x35c => Some("mtopei"),
                        0x25c => Some("vstopei"),
                        0x15c => match res_v {
                            Some(false) => Some("stopei"),
                            Some(true) => Some("vstopei"),
                            None => None,
                        },
                        _ => None,
                    };
                    let cached_old = topei_name.and_then(|n| self.csrs.get(n).copied());
                    let mut rd_topei_val: Option<u64> = None;
                    if rd != 0 {
                        for c in &line.commits {
                            if let SpikeCommit::XReg(r, val) = c {
                                if *r == rd {
                                    if !Self::topei_val_ok(*val) {
                                        return false;
                                    }
                                    if let Some(co) = cached_old {
                                        if *val != co {
                                            return false;
                                        }
                                    }
                                    rd_topei_val = Some(*val);
                                }
                            }
                        }
                    }
                    let mut new_topei_val: Option<u64> = None;
                    for c in &line.commits {
                        if let SpikeCommit::Csr(n, val) = c {
                            if matches!(n.as_str(), "mtopei" | "stopei" | "vstopei") {
                                if !Self::topei_val_ok(*val) {
                                    return false;
                                }
                                new_topei_val = Some(*val);
                            }
                        }
                    }
                    // Spike `imsic.cc:53-73`: 写 *topei 认领最高优先级挂起中断（较小 IID 优先），
                    // 故旧值==0 时新值必为 0；旧值!=0 时新值必为 0 或严格更大的 IID（rd==0 时利用未失效的已知旧值）。
                    if is_write {
                        if let (Some(old_v), Some(new_v)) = (rd_topei_val.or(cached_old), new_topei_val) {
                            if old_v == 0 {
                                if new_v != 0 {
                                    return false;
                                }
                            } else if new_v != 0 && (new_v & 0x7ff) <= (old_v & 0x7ff) {
                                return false;
                            }
                        }
                    }
                }
                // JVT(0x017) 低 6 位恒零且禁止 c23_unknown-csr 冒充，同时核验 rd 旧值与写入意图；
                // srmcfg(0x181) 掩码 0x0fff_0fff；scontext(0x5a8)/hcontext(0x6a8) 按位宽掩码；
                // RV32 hedelegh(0x612)/hidelegh(0x613)/midelegh(0x313) 与 hvien/hviprio1/2 恒零；hvictl(0x609) 核验 rd 与掩码。
                if target_csr == 0x017 {
                    let old_jvt = self
                        .csrs
                        .get("jvt")
                        .copied()
                        .or_else(|| (self.isa_configured && !self.invalidated_csrs.contains("jvt")).then_some(0));
                    if rd != 0 {
                        for c in &line.commits {
                            if let SpikeCommit::XReg(r, val) = c {
                                if *r == rd && ((*val & 0x3f) != 0 || old_jvt.is_some_and(|ov| *val != ov)) {
                                    return false;
                                }
                            }
                        }
                    }
                    // 直接写 jvt 时禁止任何非 "jvt" 的 CSR 提交（防止 c23_unknown-csr 冒充）。
                    if line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(n, _) if n != "jvt")) {
                        return false;
                    }
                    if line
                        .commits
                        .iter()
                        .any(|c| matches!(c, SpikeCommit::Csr(n, val) if n == "jvt" && (*val & 0x3f) != 0))
                    {
                        return false;
                    }
                }
                if target_csr == 0x181 {
                    const SRMCFG_MASK: u64 = 0x0fff_0fff;
                    let old_srm =
                        self.csrs.get("srmcfg").copied().or_else(|| {
                            (self.isa_configured && !self.invalidated_csrs.contains("srmcfg")).then_some(0)
                        });
                    if rd != 0
                        && line.commits.iter().any(|c| {
                            matches!(c, SpikeCommit::XReg(r, val) if *r == rd && ((*val & !SRMCFG_MASK) != 0 || old_srm.is_some_and(|ov| *val != ov)))
                        })
                    {
                        return false;
                    }
                    if line
                        .commits
                        .iter()
                        .any(|c| matches!(c, SpikeCommit::Csr(n, val) if n == "srmcfg" && (*val & !SRMCFG_MASK) != 0))
                    {
                        return false;
                    }
                }
                if matches!(target_csr, 0x5a8 | 0x6a8) {
                    let ctx_mask: u64 = if target_csr == 0x5a8 {
                        if self.xlen == 32 {
                            0xffff
                        } else {
                            0xffff_ffff
                        }
                    } else {
                        let bits = (if self.xlen == 32 { 6 } else { 13 }) + u32::from(self.h_ext_enabled);
                        (1u64 << bits) - 1
                    };
                    if rd != 0
                        && line
                            .commits
                            .iter()
                            .any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && (*val & !ctx_mask) != 0))
                    {
                        return false;
                    }
                    if line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(_, val) if (*val & !ctx_mask) != 0)) {
                        return false;
                    }
                }
                if matches!(target_csr, 0x313 | 0x608 | 0x612 | 0x613 | 0x618 | 0x646 | 0x647 | 0x656 | 0x657) {
                    if rd != 0
                        && line.commits.iter().any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && *val != 0))
                    {
                        return false;
                    }
                    if line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(_, val) if *val != 0)) {
                        return false;
                    }
                }
                if target_csr == 0x609 && rd != 0 {
                    const HVICTL_MASK: u64 = 0x403f_03ff;
                    let old_hvictl =
                        self.csrs.get("hvictl").copied().or_else(|| {
                            (self.isa_configured && !self.invalidated_csrs.contains("hvictl")).then_some(0)
                        });
                    if line.commits.iter().any(|c| {
                        matches!(c, SpikeCommit::XReg(r, val) if *r == rd && ((*val & !HVICTL_MASK) != 0 || old_hvictl.is_some_and(|ov| *val != ov)))
                    }) {
                        return false;
                    }
                }
                // Smstateen 只读与可见位校验：精确按可写掩码、已知前态与父级可见位约束 rd 读回值。
                if matches!(
                    target_csr,
                    0x10c..=0x10f | 0x30c..=0x30f | 0x31c..=0x31f | 0x60c..=0x60f | 0x61c..=0x61f
                ) && rd != 0
                {
                    let allowed_mask = self.stateen_writable_mask(target_csr);
                    let is_hi = matches!(target_csr, 0x31c..=0x31f | 0x61c..=0x61f);
                    let base_name = match target_csr {
                        0x10c..=0x10f => format!("sstateen{}", target_csr - 0x10c),
                        0x30c..=0x30f => format!("mstateen{}", target_csr - 0x30c),
                        0x31c..=0x31f => format!("mstateen{}", target_csr - 0x31c),
                        0x60c..=0x60f => format!("hstateen{}", target_csr - 0x60c),
                        0x61c..=0x61f => format!("hstateen{}", target_csr - 0x61c),
                        _ => String::new(),
                    };
                    let known_old = self.known_stateen_half(&base_name, is_hi);
                    for c in &line.commits {
                        if let SpikeCommit::XReg(r, val) = c {
                            if *r == rd {
                                if (*val & !allowed_mask) != 0
                                    || !self.stateen_parent_bits_allow(target_csr, *val, res_v)
                                {
                                    return false;
                                }
                                if matches!(target_csr, 0x30c..=0x30f | 0x31c..=0x31f) {
                                    if let Some((om, ov)) = known_old {
                                        if (*val & om) != (ov & om) {
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if rd != 0 && matches!(target_csr, 0x151 | 0x251 | 0x351) {
                    let check_rd_for_v = |v: bool| -> bool {
                        let eff_vs = target_csr == 0x251 || (target_csr == 0x151 && v);
                        if let Some(sel) = self.indirect_selector_val(target_csr, Some(eff_vs)) {
                            if line.commits.iter().any(|c| {
                                matches!(c, SpikeCommit::XReg(r, val) if *r == rd && !Self::aia_slot_val_ok(sel, eff_vs, *val))
                            }) {
                                return false;
                            }
                        }
                        true
                    };
                    let ok = match res_v {
                        Some(v) => check_rd_for_v(v),
                        None => check_rd_for_v(false) || check_rd_for_v(true),
                    };
                    if !ok {
                        return false;
                    }
                }
                if rd != 0 && matches!(target_csr, 0x152 | 0x352) {
                    if let Some((true, off, _, _)) = self.sspmp_proxy_target(target_csr, line.privilege, res_v) {
                        if let Some(old_v) = self.spmp_cfg_visible_old(off) {
                            if line
                                .commits
                                .iter()
                                .any(|c| matches!(c, SpikeCommit::XReg(r, val) if *r == rd && *val != old_v))
                            {
                                return false;
                            }
                        }
                    }
                }
            }
            if !self.zfinx && matches!(target_csr, 0x001 | 0x002 | 0x003) && status_off_for_fp() {
                return false;
            }
            if target_csr == 0x009 {
                // Spike `csrs.cc:1847-1858`：vxsat 可由 P 扩展或向量扩展提供；仅启用向量扩展时才检查 VS。
                if !self.vector_enabled && !self.p_ext_enabled {
                    return false;
                }
                if self.vector_enabled && status_off_for_vec() {
                    return false;
                }
            } else if matches!(target_csr, 0x008 | 0x00a | 0x00f | 0xc20 | 0xc21 | 0xc22)
                && (!self.vector_enabled || status_off_for_vec())
            {
                return false;
            }
            if target_csr == 0x7a4 && line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(..))) {
                // Spike `csrs.h:734-740`: tinfo 写入恒返回 false，绝不记录 CSR 提交。
                return false;
            }
            if target_csr == 0x600 {
                // Spike `csrs.cc:2336-2345`: 读或读改写 hstatus 时，rd 中旧 VGEIN 须 <= 31（无 Ssaia 时为 0）且与已知前态一致。
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                if rd != 0 {
                    let old_vgein = self
                        .csrs
                        .get("hstatus")
                        .map(|&hv| (hv >> 12) & 0x3f)
                        .or_else(|| {
                            self.partial_csrs
                                .get("hstatus")
                                .and_then(|&(pm, pv)| ((pm & 0x0003_f000) == 0x0003_f000).then_some((pv >> 12) & 0x3f))
                        })
                        .or_else(|| (self.isa_configured && !self.invalidated_csrs.contains("hstatus")).then_some(0));
                    for c in &line.commits {
                        if let SpikeCommit::XReg(r, val) = c {
                            if *r == rd {
                                let rd_vgein = (*val >> 12) & 0x3f;
                                if (!self.ssaia_enabled && rd_vgein != 0) || rd_vgein > 31 {
                                    return false;
                                }
                                if let Some(ov) = old_vgein {
                                    if rd_vgein != ov {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if target_csr == 0xc23 && (!self.zvtbase_enabled || status_off_or_reset_for_context(9)) {
                return false;
            }
        }

        if is_riscv_guaranteed_csr_write(line.encoding, line.width) {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            // 虚拟化状态下的 S 态 CSR 写目标与允许列表复核（V=true -> VS 态 CSR；V=false -> S 态 CSR）。
            // 间接 CSR 代理寄存器（0x151..=0x153 | 0x155..=0x157）由下方 `validate_indirect_write_for_v` 统一校验（含双上下文候选）。
            let indirect_eff_v =
                self.resolve_indirect_eff_v(target_csr, line.privilege, true, eff_virtualized).flatten();
            if line.privilege == 1 && !matches!(target_csr, 0x151..=0x153 | 0x155..=0x157) {
                if let Some(vs_csr) = virtualized_s_to_vs_csr(target_csr) {
                    let effective_target = match indirect_eff_v.or(eff_virtualized) {
                        Some(true) => Some(vs_csr),
                        Some(false) => Some(target_csr),
                        None => None,
                    };
                    if let Some(eff_t) = effective_target {
                        let written_nums: Vec<u16> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::Csr(n, _) => [
                                    (0x100, "sstatus"),
                                    (0x104, "sie"),
                                    (0x105, "stvec"),
                                    (0x114, "sieh"),
                                    (0x140, "sscratch"),
                                    (0x141, "sepc"),
                                    (0x142, "scause"),
                                    (0x143, "stval"),
                                    (0x144, "sip"),
                                    (0x14d, "stimecmp"),
                                    (0x150, "siselect"),
                                    (0x151, "sireg"),
                                    (0x152, "sireg2"),
                                    (0x153, "sireg3"),
                                    (0x154, "siph"),
                                    (0x155, "sireg4"),
                                    (0x156, "sireg5"),
                                    (0x157, "sireg6"),
                                    (0x15c, "stopei"),
                                    (0x15d, "stimecmph"),
                                    (0x180, "satp"),
                                    (0x200, "vsstatus"),
                                    (0x204, "vsie"),
                                    (0x205, "vstvec"),
                                    (0x214, "vsieh"),
                                    (0x240, "vsscratch"),
                                    (0x241, "vsepc"),
                                    (0x242, "vscause"),
                                    (0x243, "vstval"),
                                    (0x244, "vsip"),
                                    (0x24d, "vstimecmp"),
                                    (0x250, "vsiselect"),
                                    (0x251, "vsireg"),
                                    (0x252, "vsireg2"),
                                    (0x253, "vsireg3"),
                                    (0x254, "vsiph"),
                                    (0x255, "vsireg4"),
                                    (0x256, "vsireg5"),
                                    (0x257, "vsireg6"),
                                    (0x25c, "vstopei"),
                                    (0x25d, "vstimecmph"),
                                    (0x280, "vsatp"),
                                    (0x300, "mstatus"),
                                    (0x304, "mie"),
                                    (0x309, "mvip"),
                                    (0x314, "mieh"),
                                    (0x319, "mviph"),
                                    (0x344, "mip"),
                                    (0x354, "miph"),
                                    (0x645, "hvip"),
                                    (0x655, "hviph"),
                                ]
                                .iter()
                                .find_map(|&(num, nm)| (nm == n.as_str()).then_some(num)),
                                _ => None,
                            })
                            .collect();
                        if !csr_commit_matches_target(&written_nums, eff_t)
                            || written_nums.iter().any(|&wn| !csr_write_commit_allowed(eff_t, wn))
                        {
                            return false;
                        }
                    }
                }
            }
            if matches!(target_csr, 0x301 | 0x316 | 0x3a0..=0x3ef | 0x607 | 0xb03..=0xb1f | 0xb83..=0xb9f) {
                let target_name = canonical_standard_csr_name(target_csr);
                let base_name = rv32_high_csr_base(target_csr).and_then(canonical_standard_csr_name);
                let has_target_commit = line.commits.iter().any(|c| {
                    matches!(c, SpikeCommit::Csr(n, _)
                        if target_name.as_deref() == Some(n.as_str()) || base_name.as_deref() == Some(n.as_str()))
                });
                let provably_ignored = self.is_csr_write_provably_ignored(line, target_csr, resolved_misa_old);
                if provably_ignored {
                    if has_target_commit {
                        return false;
                    }
                } else if !has_target_commit {
                    return false;
                }
            }
            if Self::is_indirect_reg_csr(target_csr) {
                // 依据前态确定可行虚拟化上下文；若 S 与 VS 两侧均可行（indirect_eff_v == None），则分别按两侧规则校验并取并集。
                let ok = match indirect_eff_v {
                    Some(v) => self.validate_indirect_write_for_v(line, target_csr, v),
                    None => {
                        self.validate_indirect_write_for_v(line, target_csr, false)
                            || self.validate_indirect_write_for_v(line, target_csr, true)
                    }
                };
                if !ok {
                    return false;
                }
            }
            if target_csr == 0x316 {
                if let Some(committed_n) = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "mpmpdeleg" => Some(*v),
                    _ => None,
                }) {
                    if let Some(exp_n) = self.expected_mpmpdeleg_val(line.encoding) {
                        if committed_n != exp_n as u64 {
                            return false;
                        }
                    }
                }
            }
            // 对 misa(0x301) 在进入逐项校验前统一核算旧值（滚动状态、同条指令 rd!=x0 返回值或 ISA 复位位）、操作数意图与实际新值：
            // 结合已知 ISA 支持掩码双向核验 H(bit 7)/C(bit 2) 位（无论是否跳变），保留无 ISA 配置时的未知能力语义。
            let (misa_clearing_h, misa_new_val) = if target_csr == 0x301 {
                let new_misa = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "misa" => Some(*v),
                    _ => None,
                });
                let mut clearing_h = false;
                let mut new_misa_val: Option<u64> = None;
                if let Some(nv) = new_misa {
                    new_misa_val = Some(nv);
                    let has_isa_support_info = self.isa_misa_known_mask != 0;
                    if let Some(old_h) = self.misa_old_bit(resolved_misa_old, 7) {
                        let new_h = (nv & (1 << 7)) != 0;
                        let req_h = self.csr_write_bit_after(line.encoding, old_h, 7);
                        if has_isa_support_info {
                            if let Some(rh) = req_h {
                                let exp_h = rh && self.h_ext_enabled;
                                if new_h != exp_h {
                                    return false;
                                }
                            }
                            if old_h && !new_h {
                                clearing_h = true;
                            }
                        } else if old_h && !new_h {
                            if req_h != Some(false) {
                                return false;
                            }
                            clearing_h = true;
                        } else if !old_h && new_h && (req_h != Some(true) || !self.h_ext_enabled) {
                            return false;
                        }
                    }
                    if let Some(old_c) = self.misa_old_bit(resolved_misa_old, 2) {
                        let new_c = (nv & (1 << 2)) != 0;
                        let req_c = self.csr_write_bit_after(line.encoding, old_c, 2);
                        if has_isa_support_info {
                            let c_supported = (self.isa_misa_known_val & (1 << 2)) != 0;
                            if let Some(rc) = req_c {
                                let exp_c = if old_c && !rc && (line.pc & 2) != 0 { true } else { rc && c_supported };
                                if new_c != exp_c {
                                    return false;
                                }
                            }
                        } else if old_c && !new_c {
                            if req_c != Some(false) || (line.pc & 2) != 0 {
                                return false;
                            }
                        } else if !old_c && new_c && req_c != Some(true) {
                            return false;
                        }
                    }
                }
                (clearing_h, new_misa_val)
            } else {
                (false, None)
            };
            // 对 scountinhibit(0x120) / mcountinhibit(0x320) 核验 32 位范围、TIME 硬连 0 (bit 1)、Zihpm 可写位及双提交联动约束。
            if matches!(target_csr, 0x120 | 0x320) {
                let mci_raw = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "mcountinhibit" => Some(*v),
                    _ => None,
                });
                let sci_raw = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "scountinhibit" => Some(*v),
                    _ => None,
                });
                let writable_inhibit_mask = (if self.zicntr_enabled { 0x5u64 } else { 0u64 })
                    | (if self.zihpm_enabled { 0xffff_fff8u64 } else { 0u64 });
                for raw in [mci_raw, sci_raw].into_iter().flatten() {
                    if (raw >> 32) != 0 || (raw & !writable_inhibit_mask) != 0 {
                        return false;
                    }
                }
                if target_csr == 0x120 && (mci_raw.is_none() || sci_raw.is_none()) {
                    // Spike `scntinhibit_csr_t::unlogged_write` 必然先写 mcountinhibit 再返回 true 提交 scountinhibit。
                    return false;
                }
                if let (Some(m), Some(s)) = (mci_raw, sci_raw) {
                    if target_csr == 0x120 && s != m {
                        return false;
                    }
                    if (s & !m) != 0 {
                        return false;
                    }
                    let known_mce = self.csrs.get("mcounteren").copied().or_else(|| {
                        (self.isa_configured && !self.invalidated_csrs.contains("mcounteren")).then_some(0)
                    });
                    if let Some(mce) = known_mce {
                        if s != (m & (mce & 0xffff_ffff)) {
                            return false;
                        }
                    }
                    // 对齐 Spike `csrs.cc:2373-2379`：核验 scountinhibit 六种写操作与旧值、`mcounteren` 及可写掩码的精确双提交结果。
                    if target_csr == 0x120 {
                        let funct3 = (line.encoding >> 12) & 0x7;
                        let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                        let src =
                            if funct3 >= 5 { u64::from(rs1_uimm as u32) } else { self.xregs[rs1_uimm] } & 0xffff_ffff;
                        let old_mci = self.csrs.get("mcountinhibit").copied().or_else(|| {
                            (self.isa_configured && !self.invalidated_csrs.contains("mcountinhibit")).then_some(0)
                        });
                        match funct3 {
                            1 | 5 => {
                                if (m & !src) != 0 {
                                    return false;
                                }
                                if let Some(mce) = known_mce {
                                    let exp = src & (mce & 0xffff_ffff) & writable_inhibit_mask;
                                    if m != exp || s != exp {
                                        return false;
                                    }
                                }
                            }
                            2 | 6 => {
                                if let Some(mce) = known_mce {
                                    let mce32 = mce & 0xffff_ffff;
                                    if let Some(om) = old_mci {
                                        let exp = ((om & mce32) | src) & mce32 & writable_inhibit_mask;
                                        if m != exp || s != exp {
                                            return false;
                                        }
                                    } else {
                                        let must_set = src & mce32 & writable_inhibit_mask;
                                        if (m & must_set) != must_set {
                                            return false;
                                        }
                                    }
                                }
                            }
                            3 | 7 => {
                                if (m & src) != 0 {
                                    return false;
                                }
                                if let (Some(mce), Some(om)) = (known_mce, old_mci) {
                                    let mce32 = mce & 0xffff_ffff;
                                    let exp = ((om & mce32) & !src) & mce32 & writable_inhibit_mask;
                                    if m != exp || s != exp {
                                        return false;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            // mcontext(0x7a8) 代理写入仅记录 hcontext(0x6a8)，禁止同时提交矛盾的 mcontext 与 hcontext。
            if target_csr == 0x7a8 {
                let mctx = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "mcontext" => Some(*v),
                    _ => None,
                });
                let hctx = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "hcontext" => Some(*v),
                    _ => None,
                });
                if let (Some(m), Some(h)) = (mctx, hctx) {
                    if m != h {
                        return false;
                    }
                }
            }
            let is_csrrwi = ((line.encoding >> 12) & 0x7) == 5;
            let uimm = u64::from((line.encoding >> 15) & 0x1f);
            for c in &line.commits {
                if let SpikeCommit::Csr(name, val) = c {
                    match (target_csr, name.as_str()) {
                        (0x001, "fflags") => {
                            if is_csrrwi && (*val & 0x1f) != uimm {
                                return false;
                            }
                        }
                        (0x001, "fcsr") => {
                            if is_csrrwi && (*val & 0x1f) != uimm {
                                return false;
                            }
                            if let Some(known_frm) = known_field("frm", "fcsr", 5, 0x7) {
                                if ((*val >> 5) & 0x7) != known_frm {
                                    return false;
                                }
                            }
                        }
                        (0x002, "frm") => {
                            if is_csrrwi && (*val & 0x7) != (uimm & 0x7) {
                                return false;
                            }
                        }
                        (0x002, "fcsr") => {
                            if is_csrrwi && ((*val >> 5) & 0x7) != (uimm & 0x7) {
                                return false;
                            }
                            if let Some(known_fflags) = known_field("fflags", "fcsr", 0, 0x1f) {
                                if (*val & 0x1f) != known_fflags {
                                    return false;
                                }
                            }
                        }
                        (0x003, "fcsr") => {
                            if is_csrrwi && (*val & 0xff) != uimm {
                                return false;
                            }
                        }
                        (0x003, "fflags") => {
                            if is_csrrwi && (*val & 0x1f) != uimm {
                                return false;
                            }
                        }
                        (0x003, "frm") => {
                            if is_csrrwi && (*val & 0x7) != 0 {
                                return false;
                            }
                        }
                        (0x009, "vxsat") => {
                            if is_csrrwi && (*val & 0x1) != (uimm & 0x1) {
                                return false;
                            }
                        }
                        (0x009, "vcsr") => {
                            if is_csrrwi && (*val & 0x1) != (uimm & 0x1) {
                                return false;
                            }
                            if let Some(known_vxrm) = known_field("vxrm", "vcsr", 1, 0x3) {
                                if ((*val >> 1) & 0x3) != known_vxrm {
                                    return false;
                                }
                            }
                        }
                        (0x00a, "vxrm") => {
                            if is_csrrwi && (*val & 0x3) != (uimm & 0x3) {
                                return false;
                            }
                        }
                        (0x00a, "vcsr") => {
                            if is_csrrwi && ((*val >> 1) & 0x3) != (uimm & 0x3) {
                                return false;
                            }
                            if let Some(known_vxsat) = known_field("vxsat", "vcsr", 0, 0x1) {
                                if (*val & 0x1) != known_vxsat {
                                    return false;
                                }
                            }
                        }
                        (0x00f, "vcsr") => {
                            if is_csrrwi && (*val & 0x7) != (uimm & 0x7) {
                                return false;
                            }
                        }
                        (0x00f, "vxsat") => {
                            if is_csrrwi && (*val & 0x1) != (uimm & 0x1) {
                                return false;
                            }
                        }
                        (0x00f, "vxrm") => {
                            if is_csrrwi && (*val & 0x3) != ((uimm >> 1) & 0x3) {
                                return false;
                            }
                        }
                        (0x001 | 0x002 | 0x003, "mstatus" | "sstatus" | "vsstatus") => {
                            if self.zfinx {
                                if status_unrelated_changed(name, *val, 0) {
                                    return false;
                                }
                            } else if !check_dirty_status_commit(name, *val, 13) {
                                return false;
                            }
                        }
                        (0x008 | 0x009 | 0x00a | 0x00f, "mstatus" | "sstatus" | "vsstatus") => {
                            // 仅 P 扩展（无向量扩展）写 vxsat(0x009) 不置脏 VS。
                            if target_csr == 0x009 && !self.vector_enabled {
                                return false;
                            }
                            if !check_dirty_status_commit(name, *val, 9) {
                                return false;
                            }
                        }
                        (0x100, "mstatus" | "sstatus" | "vsstatus") | (0x200, "vsstatus") => {
                            // 写 sstatus/vsstatus 仅允许修改可写位与派生 SD，只读 UXL/UBE 与 M 态专属位均须保持不变；
                            // 未启用 Zvtbase 时禁止非零 MS[30:29]；
                            // CSRRWI 校验高位可写位清零；vsstatus 独立校验 SIE==uimm[1]（CSRRWI 清零可写 SDT），
                            // mstatus/sstatus 在底层 SDT 可证明为 0 时校验 SIE==uimm[1]，存在隐藏 SDT 时仅阻止 uimm[1]==0 却置位 SIE=1。
                            if !self.zvtbase_enabled && ((*val >> 29) & 0x3) != 0 {
                                return false;
                            }
                            if status_unrelated_changed(name, *val, sstatus_write_mask | sd_bit) {
                                return false;
                            }
                            if !check_sstatus_sd(*val) {
                                return false;
                            }
                            if is_csrrwi {
                                if (*val & sstatus_write_mask & !0x1fu64) != 0 {
                                    return false;
                                }
                                let uimm_sie = (uimm >> 1) & 1;
                                let val_sie = (*val >> 1) & 1;
                                if name == "vsstatus" {
                                    if val_sie != uimm_sie {
                                        return false;
                                    }
                                } else if uimm_sie == 0 {
                                    if val_sie != 0 {
                                        return false;
                                    }
                                } else {
                                    let sdt_known_zero = !self.hidden_sdt_possible
                                        && self.csr_bits_known_zero_or_reset(name, 1u64 << 24);
                                    if sdt_known_zero && val_sie != 1 {
                                        return false;
                                    }
                                }
                            }
                        }
                        (0x3b0..=0x3ef, _) => {
                            // Spike `csrs.cc:174-193`：超出已实现 PMP 项数的 pmpaddr 写入合法记录 0 值提交，非零即矛盾。
                            let pmpidx = (target_csr - 0x3b0) as usize;
                            if pmpidx >= self.pmp_regions && *val != 0 {
                                return false;
                            }
                        }
                        (0x301, other) if other != "misa" => {
                            if !misa_clearing_h {
                                return false;
                            }
                            // 清除 misa.H 对 mstatus 仅允许清零 GVA(38)/MPV(39)（RV32 为 mstatush[7:6]），禁止置位或篡改其他位；
                            // 对 mie/mideleg 仅允许清零 MIP_HS_MASK(0x1444)；对 medeleg 仅允许清零 HS 专属异常委托位；对 hstatus 严格核验固定只读位与可写清零。
                            if other == "mstatus" {
                                let gva_mpv = if self.xlen == 64 { (1u64 << 38) | (1u64 << 39) } else { 0u64 };
                                if status_unrelated_changed("mstatus", *val, gva_mpv) || (*val & gva_mpv) != 0 {
                                    return false;
                                }
                            } else if other == "mstatush" && self.xlen == 32 {
                                let gva_mpv_h = (1u64 << 6) | (1u64 << 7);
                                if status_unrelated_changed("mstatush", *val, gva_mpv_h) || (*val & gva_mpv_h) != 0 {
                                    return false;
                                }
                            } else if other == "sstatus" && status_unrelated_changed("sstatus", *val, 0) {
                                return false;
                            } else if other == "hstatus" {
                                // 对齐 Spike `csrs.cc:2316-2332`：hstatus->write(0) 清零全部可写位并保持固定只读位（RV64: VSXL=2, VSBE=0 -> 0x2_0000_0000；RV32: 0）。
                                let expected_hstatus = if self.xlen == 64 { 2u64 << 32 } else { 0u64 };
                                if *val != expected_hstatus {
                                    return false;
                                }
                            } else if other == "medeleg" {
                                // Spike `csrs.cc:917, 942-946, 1177-1197`：清 H 同时依据新 misa.C (IALIGN=16) 清零 medeleg[0]。
                                const MEDELEG_HS_MASK: u64 =
                                    (1u64 << 10) | (1u64 << 20) | (1u64 << 21) | (1u64 << 22) | (1u64 << 23);
                                let new_c_on = misa_new_val.is_some_and(|nv| (nv & (1 << 2)) != 0);
                                let medeleg_clear_mask = MEDELEG_HS_MASK | if new_c_on { 1u64 } else { 0u64 };
                                if status_unrelated_changed("medeleg", *val, medeleg_clear_mask)
                                    || (*val & medeleg_clear_mask) != 0
                                {
                                    return false;
                                }
                            } else if matches!(other, "mie" | "mideleg") {
                                const MIP_HS_MASK: u64 = 0x1444;
                                if status_unrelated_changed(other, *val, MIP_HS_MASK) || (*val & MIP_HS_MASK) != 0 {
                                    return false;
                                }
                            }
                        }
                        (0x104, "mie") => {
                            if status_unrelated_changed("mie", *val, !0x888u64) {
                                return false;
                            }
                        }
                        (0x144, "mip") => {
                            if status_unrelated_changed("mip", *val, !0x888u64) {
                                return false;
                            }
                        }
                        (0x017, "jvt") => {
                            let jvt_mask = if self.xlen == 64 { !0x3fu64 } else { 0xffff_ffc0u64 };
                            let funct3 = (line.encoding >> 12) & 0x7;
                            let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                            let src = if funct3 >= 5 {
                                u64::from(rs1_uimm as u32)
                            } else if rs1_uimm == 0 {
                                0
                            } else {
                                self.xregs[rs1_uimm]
                            };
                            let old_jvt = self.csrs.get("jvt").copied().or_else(|| {
                                (self.isa_configured && !self.invalidated_csrs.contains("jvt")).then_some(0)
                            });
                            match funct3 {
                                1 | 5 => {
                                    if *val != (src & jvt_mask) {
                                        return false;
                                    }
                                }
                                2 | 6 => {
                                    if let Some(ov) = old_jvt {
                                        if *val != ((ov | src) & jvt_mask) {
                                            return false;
                                        }
                                    }
                                }
                                3 | 7 => {
                                    if (*val & src) != 0 {
                                        return false;
                                    }
                                    if let Some(ov) = old_jvt {
                                        if *val != ((ov & !src) & jvt_mask) {
                                            return false;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        (0x609, "hvictl") => {
                            // Spike `csr_init.cc:601`: hvictl 仅 HVICTL_MASK(0x403f_03ff) 可写，按写入意图核验结果。
                            const HVICTL_MASK: u64 = 0x403f_03ff;
                            if (*val & !HVICTL_MASK) != 0 {
                                return false;
                            }
                            let funct3 = (line.encoding >> 12) & 0x7;
                            let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                            let src = if funct3 >= 5 {
                                u64::from(rs1_uimm as u32)
                            } else if rs1_uimm == 0 {
                                0
                            } else {
                                self.xregs[rs1_uimm]
                            };
                            let old_hvictl = self.csrs.get("hvictl").copied().or_else(|| {
                                (self.isa_configured && !self.invalidated_csrs.contains("hvictl")).then_some(0)
                            });
                            match funct3 {
                                1 | 5 => {
                                    if *val != (src & HVICTL_MASK) {
                                        return false;
                                    }
                                }
                                2 | 6 => {
                                    if let Some(ov) = old_hvictl {
                                        if *val != ((ov | src) & HVICTL_MASK) {
                                            return false;
                                        }
                                    }
                                }
                                3 | 7 => {
                                    if (*val & src) != 0 {
                                        return false;
                                    }
                                    if let Some(ov) = old_hvictl {
                                        if *val != ((ov & !src) & HVICTL_MASK) {
                                            return false;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        (0x10c..=0x10f | 0x30c..=0x30f | 0x31c..=0x31f | 0x60c..=0x60f | 0x61c..=0x61f, _) => {
                            // Spike `csr_init.cc:389-419`, `csrs.cc:1866-1917`: 核验 Smstateen 可写掩码、半部前态、写入意图与父级可见位。
                            let allowed_mask = self.stateen_writable_mask(target_csr);
                            if (*val & !allowed_mask) != 0
                                || !self.stateen_parent_bits_allow(target_csr, *val, indirect_eff_v.or(eff_virtualized))
                            {
                                return false;
                            }
                            let is_hi = matches!(target_csr, 0x31c..=0x31f | 0x61c..=0x61f);
                            let base_name = match target_csr {
                                0x10c..=0x10f => format!("sstateen{}", target_csr - 0x10c),
                                0x30c..=0x30f => format!("mstateen{}", target_csr - 0x30c),
                                0x31c..=0x31f => format!("mstateen{}", target_csr - 0x31c),
                                0x60c..=0x60f => format!("hstateen{}", target_csr - 0x60c),
                                0x61c..=0x61f => format!("hstateen{}", target_csr - 0x61c),
                                _ => name.clone(),
                            };
                            let funct3 = (line.encoding >> 12) & 0x7;
                            let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                            let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
                            let src = if funct3 >= 5 {
                                u64::from(rs1_uimm as u32)
                            } else if rs1_uimm == 0 {
                                0
                            } else {
                                self.xregs[rs1_uimm] & full_mask
                            };
                            let known_old = self.known_stateen_half(&base_name, is_hi);
                            let is_mstateen = matches!(target_csr, 0x30c..=0x30f | 0x31c..=0x31f);
                            match funct3 {
                                1 | 5 => {
                                    if is_mstateen {
                                        if *val != (src & allowed_mask) {
                                            return false;
                                        }
                                    } else if (*val & !src) != 0 {
                                        return false;
                                    }
                                }
                                2 | 6 => {
                                    if let Some((om, ov)) = known_old {
                                        if is_mstateen {
                                            if (*val & om) != ((ov | (src & allowed_mask)) & om) {
                                                return false;
                                            }
                                        } else if ((*val & om) & !(ov | src)) != 0 {
                                            return false;
                                        }
                                    }
                                }
                                3 | 7 => {
                                    if (*val & src) != 0 {
                                        return false;
                                    }
                                    if let Some((om, ov)) = known_old {
                                        if is_mstateen {
                                            if (*val & om) != ((ov & !src) & om) {
                                                return false;
                                            }
                                        } else if ((*val & om) & !(ov & !src)) != 0 {
                                            return false;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        (0x600, "hstatus") => {
                            // Spike `csrs.cc:2336-2345`: VGEIN (bits 17:12) 为 WLRL（GEILEN=31）；
                            // 无 Ssaia 时只读 0；有 Ssaia 时 0..=31 按请求写入，32..=63 保持旧 VGEIN。
                            let new_vgein = (*val >> 12) & 0x3f;
                            if !self.ssaia_enabled {
                                if new_vgein != 0 {
                                    return false;
                                }
                            } else {
                                if new_vgein > 31 {
                                    return false;
                                }
                                let funct3 = (line.encoding >> 12) & 0x7;
                                let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                                let src = if funct3 >= 5 {
                                    u64::from(rs1_uimm as u32)
                                } else if rs1_uimm == 0 {
                                    0
                                } else {
                                    self.xregs[rs1_uimm]
                                };
                                let src_vgein = (src >> 12) & 0x3f;
                                let old_vgein = self
                                    .csrs
                                    .get("hstatus")
                                    .map(|&hv| (hv >> 12) & 0x3f)
                                    .or_else(|| {
                                        self.partial_csrs.get("hstatus").and_then(|&(pm, pv)| {
                                            ((pm & 0x0003_f000) == 0x0003_f000).then_some((pv >> 12) & 0x3f)
                                        })
                                    })
                                    .or_else(|| {
                                        (self.isa_configured && !self.invalidated_csrs.contains("hstatus")).then_some(0)
                                    });
                                let req_vgein = match funct3 {
                                    1 | 5 => Some(src_vgein),
                                    2 | 6 => old_vgein.map(|ov| ov | src_vgein),
                                    3 | 7 => old_vgein.map(|ov| ov & !src_vgein),
                                    _ => None,
                                };
                                if let Some(rv) = req_vgein {
                                    if rv <= 31 {
                                        if new_vgein != rv {
                                            return false;
                                        }
                                    } else if let Some(ov) = old_vgein {
                                        if new_vgein != ov {
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        } else if line.width == 32 {
            let opcode = line.encoding & 0x7f;
            let funct3 = (line.encoding >> 12) & 0x7;
            if matches!(opcode, 0x43 | 0x47 | 0x4b | 0x4f | 0x53) {
                if self.zfinx {
                    // Spike `insns/fadd_s.h`, `decode_macros.h:184`, `csrs.cc:1746-1757`: Zfinx 浮点运算受 Smstateen.FCSR (bit 1) 门控。
                    if self.smstateen_enabled
                        && self.resolve_indirect_eff_v(0x003, line.privilege, false, eff_virtualized).is_none()
                    {
                        return false;
                    }
                } else if status_off_for_fp() {
                    return false;
                }
                // 校验浮点目标运算的目标寄存器写回（F/D 写 f<rd>；Zfinx 写 x<rd>，rd=x0 不写，RV32 Zdinx 双精度写偶数对）。
                let funct7 = (line.encoding >> 25) & 0x7f;
                let is_fp_dest_op = opcode != 0x53 || !matches!(funct7, 0x50..=0x53 | 0x60..=0x63 | 0x70..=0x73);
                if is_fp_dest_op {
                    let rd = ((line.encoding >> 7) & 0x1f) as usize;
                    let fmt = (line.encoding >> 25) & 0x3;
                    let x_regs: Vec<usize> = line
                        .commits
                        .iter()
                        .filter_map(|c| match c {
                            SpikeCommit::XReg(r, _) => Some(*r),
                            _ => None,
                        })
                        .collect();
                    let f_regs: Vec<usize> = line
                        .commits
                        .iter()
                        .filter_map(|c| match c {
                            SpikeCommit::FReg(r, _) => Some(*r),
                            _ => None,
                        })
                        .collect();
                    if !self.zfinx {
                        if !(f_regs.as_slice() == [rd] && x_regs.is_empty()) {
                            return false;
                        }
                    } else {
                        if !f_regs.is_empty() {
                            return false;
                        }
                        if rd == 0 {
                            if !x_regs.is_empty() {
                                return false;
                            }
                        } else if self.xlen == 32 && fmt == 1 {
                            if rd % 2 != 0 || x_regs.len() != 2 || !x_regs.contains(&rd) || !x_regs.contains(&(rd + 1))
                            {
                                return false;
                            }
                        } else if x_regs.as_slice() != [rd] {
                            return false;
                        }
                    }
                }
                let dirties_fs = !self.zfinx
                    && line.commits.iter().any(|c| {
                        matches!(c, SpikeCommit::FReg(..))
                            || matches!(c, SpikeCommit::Csr(n, _) if matches!(n.as_str(), "fflags" | "fcsr"))
                    });
                for c in &line.commits {
                    if let SpikeCommit::Csr(name, val) = c {
                        if matches!(name.as_str(), "fflags" | "fcsr") {
                            if let Some(old_flags) = known_field("fflags", "fcsr", 0, 0x1f) {
                                if (old_flags & !(*val & 0x1f)) != 0 {
                                    return false;
                                }
                            }
                        }
                        if name == "fcsr" {
                            if let Some(known_frm) = known_field("frm", "fcsr", 5, 0x7) {
                                if ((*val >> 5) & 0x7) != known_frm {
                                    return false;
                                }
                            }
                        } else if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus") {
                            if dirties_fs {
                                if !check_dirty_status_commit(name, *val, 13) {
                                    return false;
                                }
                            } else if status_unrelated_changed(name, *val, 0) {
                                return false;
                            }
                        }
                    }
                }
            } else if opcode == 0x07 && matches!(funct3, 1..=4) {
                if status_off_for_fp() {
                    return false;
                }
                for c in &line.commits {
                    if let SpikeCommit::Csr(name, val) = c {
                        if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus")
                            && !check_dirty_status_commit(name, *val, 13)
                        {
                            return false;
                        }
                    }
                }
            } else if opcode == 0x27 && matches!(funct3, 1..=4) {
                if status_off_for_fp() {
                    return false;
                }
            } else if let Some(p_flags) = lookup_riscv_p_ext_op(line.encoding) {
                // P 扩展指令统一按 P 扩展开关与 XLEN 校验；饱和指令携带 vxsat=1，启用向量扩展时须 VS!=Off 且状态 CSR 置脏合法。
                let xlen_bit = if self.xlen == 32 { P_FLAG_RV32 } else { P_FLAG_RV64 };
                if !self.p_ext_enabled || (p_flags & xlen_bit) == 0 {
                    return false;
                }
                let has_vxsat = line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(n, _) if n == "vxsat"));
                if self.vector_enabled && has_vxsat && status_off_for_vec() {
                    return false;
                }
                for c in &line.commits {
                    if let SpikeCommit::Csr(name, val) = c {
                        if name == "vxsat" {
                            if (p_flags & P_FLAG_VXSAT) == 0 || *val != 1 {
                                return false;
                            }
                        } else if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus") {
                            if !self.vector_enabled || !has_vxsat || !check_dirty_status_commit(name, *val, 9) {
                                return false;
                            }
                        } else {
                            return false;
                        }
                    }
                }
            } else if is_riscv_vector_config(line.encoding, 32) {
                if !self.vector_enabled || status_off_for_vec() {
                    return false;
                }
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                let rd_val = if rd != 0 {
                    line.commits.iter().find_map(|c| match c {
                        SpikeCommit::XReg(r, v) if *r == rd => Some(*v),
                        _ => None,
                    })
                } else {
                    None
                };
                let vl_csr = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "vl" => Some(*v),
                    _ => None,
                });
                let effective_vl = vl_csr.or(rd_val);
                let keep_existing_vl = (line.encoding >> 30) != 0b11 && rd == 0 && ((line.encoding >> 15) & 0x1f) == 0;
                let avl = if (line.encoding >> 30) == 0b11 {
                    Some(u64::from((line.encoding >> 15) & 0x1f))
                } else {
                    let rs1 = ((line.encoding >> 15) & 0x1f) as usize;
                    if rs1 != 0 {
                        Some(self.xregs[rs1] & full_mask)
                    } else if rd == 0 {
                        self.csrs.get("vl").copied()
                    } else {
                        None
                    }
                };
                if let (Some(a), Some(v)) = (avl, effective_vl) {
                    if v > a {
                        return false;
                    }
                }
                let vill_bit = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
                let req_vtype = self.requested_vtype_for_vector_config(line.encoding);
                let vtype_uncond_illegal = |vt: u64| -> bool {
                    if (vt & vill_bit) != 0 {
                        return true;
                    }
                    let vlmul_raw = (vt & 0x7) as i32;
                    let vsew = (vt >> 3) & 0x7;
                    if vlmul_raw == 4 || vsew >= 4 || (vt >> 9) != 0 {
                        return true;
                    }
                    let altfmt = ((vt >> 8) & 1) != 0;
                    if altfmt {
                        let sew_allowed = match vsew {
                            0 => (self.altfmt_sew_mask & (1 << 0)) != 0,
                            1 => (self.altfmt_sew_mask & (1 << 1)) != 0,
                            _ => false,
                        };
                        if !sew_allowed {
                            return true;
                        }
                    }
                    let lmul_exp = if vlmul_raw >= 4 { vlmul_raw - 8 } else { vlmul_raw };
                    let sew_bits = 8u32 << vsew;
                    let max_sew_for_lmul = if lmul_exp < 0 { self.elen >> (-lmul_exp) } else { self.elen };
                    sew_bits > max_sew_for_lmul
                };
                let vlmax_ratio_key = |vt: u64| -> Option<i32> {
                    if (vt & vill_bit) != 0 {
                        return None;
                    }
                    let vlmul_raw = (vt & 0x7) as i32;
                    let vsew = ((vt >> 3) & 0x7) as i32;
                    if vlmul_raw == 4 || vsew >= 4 {
                        return None;
                    }
                    let lmul_exp = if vlmul_raw >= 4 { vlmul_raw - 8 } else { vlmul_raw };
                    Some(lmul_exp - vsew)
                };
                // 即使日志缺失 vtype 提交，若请求值必然非法或 rd=rs1=x0 改变了已知 VLMAX（含复位/旧 vtype.vill=1 时旧 VLMAX=0），也必须进入 vill 且 vl==0。
                let known_old_vtype =
                    self.csrs.get("vtype").copied().or_else(|| {
                        (self.isa_configured && !self.invalidated_csrs.contains("vtype")).then_some(vill_bit)
                    });
                let keep_vl_vlmax_changed = keep_existing_vl
                    && known_old_vtype
                        .is_some_and(|ov| (ov & vill_bit) != 0 || vlmax_ratio_key(ov) != vlmax_ratio_key(req_vtype));
                let req_must_vill = vtype_uncond_illegal(req_vtype) || keep_vl_vlmax_changed;
                let req_provably_legal = self.isa_configured
                    && !vtype_uncond_illegal(req_vtype)
                    && (!keep_existing_vl
                        || known_old_vtype.is_some_and(|ov| {
                            (ov & vill_bit) == 0 && vlmax_ratio_key(ov) == vlmax_ratio_key(req_vtype)
                        }));
                if req_must_vill && effective_vl.is_some_and(|v| v != 0) {
                    return false;
                }
                let mut vtype_is_vill = false;
                for c in &line.commits {
                    if let SpikeCommit::Csr(name, val) = c {
                        if name == "vtype" {
                            if (*val & vill_bit) != 0 {
                                vtype_is_vill = true;
                                if req_provably_legal
                                    || (*val & full_mask & !vill_bit) != 0
                                    || effective_vl.is_some_and(|v| v != 0)
                                {
                                    return false;
                                }
                            } else {
                                let v = *val & full_mask;
                                if req_must_vill || v != req_vtype || vtype_uncond_illegal(v) {
                                    return false;
                                }
                            }
                        } else if name == "mtype" {
                            if !self.zvtbase_enabled || *val != 0 {
                                return false;
                            }
                        } else if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus")
                            && !check_dirty_status_commit(name, *val, 9)
                        {
                            return false;
                        }
                    }
                }
                // Spike `vector_unit.cc:106-160`: 请求类型与已知旧 vtype 不同时，必写回 vtype（即使结果仍为 vill）。
                if let Some(ov) = known_old_vtype {
                    if req_vtype != ov
                        && !line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(n, _) if n == "vtype"))
                    {
                        return false;
                    }
                }
                // Spike `vector_unit.cc:161-166`: 启用 Zvtbase 时每次 VSET* 均清零并写出 mtype。
                if self.zvtbase_enabled
                    && !line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(n, _) if n == "mtype"))
                {
                    return false;
                }
                if keep_existing_vl && !vtype_is_vill {
                    if let (Some(old_vl), Some(new_vl)) = (self.csrs.get("vl").copied(), effective_vl) {
                        if new_vl != old_vl {
                            return false;
                        }
                    }
                } else if !req_must_vill && !vtype_is_vill {
                    // 已知 VLEN 时按 Spike `vector_unit.cc:104-112, 168-176` 核验 VLMAX 约束。
                    if let (Some(vlen), Some(new_vl)) = (self.vlen, effective_vl) {
                        let vlmul_raw = (req_vtype & 0x7) as i32;
                        let vsew = ((req_vtype >> 3) & 0x7) as u32;
                        let lmul_exp = if vlmul_raw >= 4 { vlmul_raw - 8 } else { vlmul_raw };
                        let base_elems = u64::from(vlen) >> (vsew + 3);
                        let vlmax = if lmul_exp >= 0 { base_elems << lmul_exp } else { base_elems >> (-lmul_exp) };
                        if new_vl > vlmax {
                            return false;
                        }
                        let is_set_max_vl =
                            (line.encoding >> 30) != 0b11 && rd != 0 && ((line.encoding >> 15) & 0x1f) == 0;
                        if is_set_max_vl && new_vl != vlmax {
                            return false;
                        }
                        if let Some(a) = avl {
                            if new_vl != a.min(vlmax) {
                                return false;
                            }
                        }
                    }
                }
            } else if let Some(mkind) = classify_riscv_matrix_config(line.encoding, line.width) {
                if !self.zvtbase_enabled || status_off_or_reset_for_context(9) {
                    return false;
                }
                // 复位态或已知 widen == 0 时 MSETTK/MSETTM 不得正常退休（对齐 Spike `insns/msettk.h`、`msettm.h`）。
                let old_mtype = self
                    .csrs
                    .get("mtype")
                    .copied()
                    .or_else(|| (self.isa_configured && !self.invalidated_csrs.contains("mtype")).then_some(0));
                let mtype_widen_zero = old_mtype.is_some_and(|mt| (mt & 0x3) == 0);
                let mtype_widen_nonzero = old_mtype.is_some_and(|mt| (mt & 0x3) != 0);
                if matches!(mkind, MatrixConfigKind::MsetTk | MatrixConfigKind::MsetTm) && mtype_widen_zero {
                    return false;
                }
                let rd = ((line.encoding >> 7) & 0x1f) as usize;
                let rd_val = (rd != 0)
                    .then(|| {
                        line.commits.iter().find_map(|c| match c {
                            SpikeCommit::XReg(r, v) if *r == rd => Some(*v),
                            _ => None,
                        })
                    })
                    .flatten();
                let committed_mtype = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "mtype" => Some(*v),
                    _ => None,
                });
                let committed_vl = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "vl" => Some(*v),
                    _ => None,
                });
                let committed_vtype = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(n, v) if n == "vtype" => Some(*v),
                    _ => None,
                });
                // 按子类型核验必需提交、禁止提交与源寄存器 RS1 容量上限（对齐 Spike `vector_unit.cc:35-102`）。
                let rs1 = ((line.encoding >> 15) & 0x1f) as usize;
                let rs1_val = self.xregs[rs1];
                let cur_vtype_info = self.csrs.get("vtype").copied().and_then(|vt| {
                    let vill_bit_local = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
                    if (vt & vill_bit_local) != 0 {
                        return None;
                    }
                    let sew_enc = (vt >> 3) & 0x7;
                    let vsew = (sew_enc <= 3).then(|| 8u32 << sew_enc)?;
                    let lmul_enc = (vt & 0x7) as u8;
                    let vflmul_num_den: Option<(u64, u64)> = match lmul_enc {
                        0 => Some((1, 1)),
                        1 => Some((2, 1)),
                        2 => Some((4, 1)),
                        3 => Some((8, 1)),
                        5 => Some((1, 8)),
                        6 => Some((1, 4)),
                        7 => Some((1, 2)),
                        _ => None,
                    };
                    Some((vsew, vflmul_num_den?))
                });
                let matrix_max_tm_tn = |widen_code: u64| -> Option<u64> {
                    let twiden = (1u64 << (widen_code & 0x3)) >> 1;
                    if twiden == 0 || self.zvt_te == 0 {
                        return None;
                    }
                    let (vsew, (lmul_num, lmul_den)) = cur_vtype_info?;
                    let vlen = self.vlen?;
                    let tew = u64::from(vsew) * twiden;
                    let ete = u64::from(if tew == 64 { self.zvt_te / 2 } else { self.zvt_te });
                    let eve = u64::from((vlen / vsew.max(1)).max(1));
                    let vflmul_eve = (eve * lmul_num) / lmul_den;
                    Some(vflmul_eve.min(ete))
                };
                match mkind {
                    MatrixConfigKind::MsetTk => {
                        let Some(mt) = committed_mtype else {
                            return false;
                        };
                        if committed_vl.is_some() || committed_vtype.is_some() || (mt & 0x3) == 0 {
                            return false;
                        }
                        if let Some(old_mt) = old_mtype {
                            if (mt & 0x3) != (old_mt & 0x3) || ((mt >> 10) & 0x3fff) != ((old_mt >> 10) & 0x3fff) {
                                return false;
                            }
                        }
                        let tk = (mt >> 5) & 0x7;
                        if tk > rs1_val {
                            return false;
                        }
                        if let Some((vsew, _)) = cur_vtype_info {
                            let kmax = u64::from((32 / vsew.max(1)).max(1));
                            if tk != rs1_val.min(kmax) {
                                return false;
                            }
                        }
                        if let Some(rv) = rd_val {
                            if rv != tk {
                                return false;
                            }
                        }
                    }
                    MatrixConfigKind::MsetTm => {
                        let Some(mt) = committed_mtype else {
                            return false;
                        };
                        if committed_vl.is_some() || committed_vtype.is_some() || (mt & 0x3) == 0 {
                            return false;
                        }
                        if let Some(old_mt) = old_mtype {
                            if (mt & 0x3) != (old_mt & 0x3) || ((mt >> 5) & 0x7) != ((old_mt >> 5) & 0x7) {
                                return false;
                            }
                        }
                        let tm = (mt >> 10) & 0x3fff;
                        if tm > rs1_val {
                            return false;
                        }
                        if let Some(max_tm) = old_mtype.and_then(|om| matrix_max_tm_tn(om & 0x3)) {
                            if tm != rs1_val.min(max_tm) {
                                return false;
                            }
                        }
                        if let Some(rv) = rd_val {
                            if rv != tm {
                                return false;
                            }
                        }
                    }
                    MatrixConfigKind::MsetTn => {
                        let Some(vl) = committed_vl else {
                            return false;
                        };
                        // Spike `vector_unit.cc:79-88`: MSETTN 无论 widen 是否为 0 均不会修改 vtype。
                        if committed_vtype.is_some() || vl > rs1_val {
                            return false;
                        }
                        if let Some(rv) = rd_val {
                            if rv != vl {
                                return false;
                            }
                        }
                        if mtype_widen_nonzero {
                            if committed_mtype.is_some() {
                                return false;
                            }
                            if let Some(max_tn) = old_mtype.and_then(|om| matrix_max_tm_tn(om & 0x3)) {
                                if vl != rs1_val.min(max_tn) {
                                    return false;
                                }
                            }
                        } else if mtype_widen_zero {
                            if committed_mtype != Some(0) {
                                return false;
                            }
                            let vill_bit_local = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
                            let old_vtype = self.csrs.get("vtype").copied().or_else(|| {
                                (self.isa_configured && !self.invalidated_csrs.contains("vtype"))
                                    .then_some(vill_bit_local)
                            });
                            if let Some(ovt) = old_vtype {
                                if (ovt & vill_bit_local) != 0 {
                                    if vl != 0 {
                                        return false;
                                    }
                                } else if let (Some((vsew, (lmul_num, lmul_den))), Some(vlen)) =
                                    (cur_vtype_info, self.vlen)
                                {
                                    let vlmax = (u64::from(vlen / vsew.max(1)) * lmul_num) / lmul_den;
                                    if vl != rs1_val.min(vlmax) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    MatrixConfigKind::MsetMtype | MatrixConfigKind::MsetMtypei => {
                        if committed_mtype.is_none() || committed_vl.is_none() {
                            return false;
                        }
                    }
                }
                // Spike `vector_unit.cc:71-77`：read_mtype() 有效位仅为 widen[1:0] | tk[7:5] | tm[23:10] (0x00ff_fce3)。
                const MTYPE_VALID_MASK: u64 = 0x00ff_fce3;
                let vill_bit = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
                // 统一推导 MSETMTYPE（RS1/RS2）与 MSETMTYPEI（立即数）的两次 set_vl 合法性、精确 LMUL、完整 mtype 及 vtype 必提交判定。
                let msetmtype_info =
                    matches!(mkind, MatrixConfigKind::MsetMtype | MatrixConfigKind::MsetMtypei).then(|| {
                        let (req_mtype_full, req_vtype) = if mkind == MatrixConfigKind::MsetMtypei {
                            (u64::from((line.encoding >> 15) & 0x3), u64::from((line.encoding >> 20) & 0x118))
                        } else {
                            let rs2 = ((line.encoding >> 20) & 0x1f) as usize;
                            (self.xregs[rs1], self.xregs[rs2])
                        };
                        let req_widen_code = req_mtype_full & 0x3;
                        let twiden = (1u64 << req_widen_code) >> 1; // 0, 1, 2, 4
                        let sew_enc = (req_vtype >> 3) & 0x7;
                        let altfmt = (req_vtype >> 8) & 1;
                        let req_lmul_enc = (req_vtype & 0x7) as u8;
                        let req_lmul_ok = matches!(req_lmul_enc, 0..=3 | 5..=7);
                        let vsew = if sew_enc <= 3 { 8u32 << sew_enc } else { 0 };
                        let min_flmul_elen = match req_lmul_enc {
                            5 => self.elen / 8,
                            6 => self.elen / 4,
                            7 => self.elen / 2,
                            _ => self.elen,
                        };
                        let vsew_ok = vsew != 0 && vsew <= min_flmul_elen;
                        let altfmt_ok = altfmt == 0 || (sew_enc <= 1 && (self.altfmt_sew_mask & (1 << sew_enc)) != 0);
                        let first_set_vl_legal =
                            !self.isa_configured || ((req_vtype >> 9) == 0 && req_lmul_ok && vsew_ok && altfmt_ok);
                        let matrix_ok = match twiden {
                            0 => true,
                            1 => {
                                (vsew == 8 && self.zvt8e_enabled)
                                    || (vsew == 16 && self.zvt16e_enabled)
                                    || vsew == 32
                                    || (vsew == 64 && self.zvt64e_enabled)
                            }
                            2 => vsew == 16 && (self.zvtfp16fmm_enabled || self.zvtbf16fmm_enabled),
                            4 => vsew == 8 && (self.zvti8i32mm_enabled || self.zvtofp8fmm_enabled),
                            _ => false,
                        };
                        let is_legal = first_set_vl_legal && (!self.isa_configured || matrix_ok);
                        let (exact_vlmul, max_vlmul) = if twiden == 0 {
                            (Some(req_vtype & 0x7), req_vtype & 0x7)
                        } else {
                            let kmax = (32 / vsew.max(1)).max(1) as u64;
                            let bound = (8 / kmax).min(8 / twiden).max(1);
                            let cap = bound.trailing_zeros() as u64;
                            if let (Some(vlen), true) = (self.vlen, self.zvt_te > 0) {
                                let tew = u64::from(vsew) * twiden;
                                let ete = u64::from(if tew == 64 { self.zvt_te / 2 } else { self.zvt_te });
                                let eve = u64::from((vlen / vsew.max(1)).max(1));
                                let ratio = (ete / eve).max(1);
                                let exact = bound.min(ratio).max(1).trailing_zeros() as u64;
                                (Some(exact), exact)
                            } else {
                                (None, cap)
                            }
                        };
                        let expected_mtype_exact = if !is_legal {
                            Some(0u64)
                        } else if twiden == 0 || mkind == MatrixConfigKind::MsetMtypei {
                            Some(req_widen_code)
                        } else if let (Some(vlen), Some(ex_lmul), true) = (self.vlen, exact_vlmul, self.zvt_te > 0) {
                            let kmax = u64::from((32 / vsew.max(1)).max(1));
                            let tew = u64::from(vsew) * twiden;
                            let ete = u64::from(if tew == 64 { self.zvt_te / 2 } else { self.zvt_te });
                            let eve = u64::from((vlen / vsew.max(1)).max(1));
                            let max_tm = (eve * (1u64 << ex_lmul)).min(ete);
                            let tk = ((req_mtype_full >> 5) & 0x7).min(kmax);
                            let tm = ((req_mtype_full >> 10) & 0x3fff).min(max_tm);
                            Some(req_widen_code | (tk << 5) | (tm << 10))
                        } else {
                            None
                        };
                        (
                            req_widen_code,
                            req_vtype,
                            twiden,
                            first_set_vl_legal,
                            is_legal,
                            exact_vlmul,
                            max_vlmul,
                            expected_mtype_exact,
                        )
                    });
                // 按 Spike `vector_unit.cc:38-66` 两次 set_vl 过程判定是否允许省略 vtype 提交：
                // 1) 即使旧值未知，只要 first_legal && (!is_legal || (twiden != 0 && (req_vt & 0xc0) != 0xc0))，两次 set_vl 间必发生状态变化，必有 vtype 提交；
                // 2) 旧值已知时，还须满足 req_vt == old_vt 且最终值等于 old_vt。
                if let Some((_, req_vt, twiden, first_legal, is_legal, exact_vlmul, _, _)) = msetmtype_info {
                    if committed_vtype.is_none() {
                        let lmul_must_change = twiden != 0 && exact_vlmul.is_some_and(|ex| (req_vt & 0x7) != ex);
                        if (first_legal && (!is_legal || (twiden != 0 && (req_vt & 0xc0) != 0xc0) || lmul_must_change))
                            || (!first_legal && req_vt != vill_bit)
                        {
                            return false;
                        }
                        let old_vtype = self.csrs.get("vtype").copied().or_else(|| {
                            (self.isa_configured && !self.invalidated_csrs.contains("vtype")).then_some(vill_bit)
                        });
                        if let Some(old_vt) = old_vtype {
                            if !first_legal {
                                if old_vt != req_vt {
                                    return false;
                                }
                            } else {
                                let final_hi = if twiden != 0 { req_vt | 0xc0 } else { req_vt };
                                let same_as_first = old_vt == req_vt;
                                let same_as_final = (old_vt & vill_bit) == 0
                                    && (old_vt & !0x1ff) == 0
                                    && (old_vt & 0x1f8) == (final_hi & 0x1f8)
                                    && exact_vlmul.is_some_and(|ex| (old_vt & 0x7) == ex);
                                if !(same_as_first && same_as_final) {
                                    return false;
                                }
                            }
                        }
                    }
                }
                for c in &line.commits {
                    if let SpikeCommit::Csr(name, val) = c {
                        if name == "mtype" {
                            if (*val & !MTYPE_VALID_MASK) != 0 {
                                return false;
                            }
                            if let Some((req_wc, _, _, _, is_legal, _, _, exp_mt_exact)) = msetmtype_info {
                                if let Some(exp_mt) = exp_mt_exact {
                                    if *val != exp_mt {
                                        return false;
                                    }
                                } else if is_legal && (*val & 0x3) != req_wc {
                                    return false;
                                }
                            }
                        } else if name == "vstart" && *val != 0 {
                            return false;
                        } else if name == "vl" && msetmtype_info.is_some() && *val != 0 {
                            return false;
                        } else if name == "vtype" {
                            if let Some((_, req_vt, twiden, _, is_legal, exact_vlmul, max_vlmul, _)) = msetmtype_info {
                                if is_legal {
                                    if (*val & vill_bit) != 0 {
                                        return false;
                                    }
                                    let expected_hi =
                                        if twiden != 0 { (req_vt & 0x1f8) | 0xc0 } else { req_vt & 0x1f8 };
                                    let vlmul = *val & 0x7;
                                    let lmul_ok = exact_vlmul.map_or(vlmul <= max_vlmul, |ex| vlmul == ex);
                                    if (*val & !0x1ff) != 0 || (*val & 0x1f8) != expected_hi || !lmul_ok {
                                        return false;
                                    }
                                } else if *val != vill_bit {
                                    return false;
                                }
                            }
                        } else if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus")
                            && !check_dirty_status_commit(name, *val, 9)
                        {
                            return false;
                        }
                    }
                }
            } else if is_riscv_zalasr_load(line.encoding, 32) || is_riscv_zalasr_store(line.encoding, 32) {
                let funct3 = (line.encoding >> 12) & 0x7;
                if !self.zalasr_enabled || (funct3 == 3 && self.xlen != 64) {
                    return false;
                }
                // M 态直访物理内存时核对 rs1 基址与存储值（Spike `insns/sw_rl.h`, `lw_aq.h`）。
                if line.privilege == 3 {
                    let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
                    let rs1 = ((line.encoding >> 15) & 0x1f) as usize;
                    let exp_addr = (if rs1 == 0 { 0 } else { self.xregs[rs1] }) & full_mask;
                    if is_riscv_zalasr_load(line.encoding, 32) {
                        if !line
                            .commits
                            .iter()
                            .any(|c| matches!(c, SpikeCommit::MemRead(a) if (*a & full_mask) == exp_addr))
                        {
                            return false;
                        }
                    } else {
                        let rs2 = ((line.encoding >> 20) & 0x1f) as usize;
                        let bytes = 1usize << funct3;
                        let vmask = if bytes == 8 { u64::MAX } else { (1u64 << (bytes * 8)) - 1 };
                        let exp_val = (if rs2 == 0 { 0 } else { self.xregs[rs2] }) & vmask;
                        if !line.commits.iter().any(|c| match c {
                            SpikeCommit::MemWrite(a, v, blen) => {
                                (*a & full_mask) == exp_addr && *blen == bytes && (*v & vmask) == exp_val
                            }
                            _ => false,
                        }) {
                            return false;
                        }
                    }
                }
            } else if self.xlen == 32 && ((opcode == 0x03 && funct3 == 3) || (opcode == 0x23 && funct3 == 3)) {
                // RV32 LD/SD 仅在启用 Zilsd 扩展时合法，且 SD 的源寄存器对 rs2 必须为偶数（对齐 Spike `insns/sd.h`）。
                if !self.zilsd_enabled {
                    return false;
                }
                if opcode == 0x23 && (((line.encoding >> 20) & 0x1f) & 1) != 0 {
                    return false;
                }
            }
        } else {
            // 全部 16 位压缩指令均依赖动态 Zca（对齐 Spike `c_sw.h:1` 等 `require_extension(EXT_ZCA)`）。
            if !self.effective_zca_enabled() {
                return false;
            }
            let quad = line.encoding & 0x3;
            let funct3 = (line.encoding >> 13) & 0x7;
            // Zca 立即数、寄存器与 XLEN 合法性限制（C.ADDI4SPN/C.ADDI16SP/C.LUI 非零立即数、C.JR rs1!=0、RV32 C.SUBW/C.ADDW/shamt[5]）。
            match (quad, funct3) {
                (0, 0) if ((line.encoding >> 5) & 0xff) == 0 => return false, // C.ADDI4SPN nzuimm == 0
                (1, 3) => {
                    let rd = (line.encoding >> 7) & 0x1f;
                    let is_mop = (line.encoding & 0xf8ff) == 0x6081 && rd != 0;
                    if !is_mop {
                        let nzimm = ((line.encoding >> 12) & 1) | ((line.encoding >> 2) & 0x1f);
                        if nzimm == 0 {
                            return false; // C.ADDI16SP / C.LUI nzimm == 0
                        }
                    }
                }
                (1, 4) => {
                    let top3 = (line.encoding >> 10) & 0x7;
                    let sub = (line.encoding >> 5) & 0x3;
                    if top3 == 0b111 && matches!(sub, 0b00 | 0b01) && self.xlen == 32 {
                        return false; // RV32 无 C.SUBW / C.ADDW
                    }
                    if matches!((line.encoding >> 10) & 0x3, 0 | 1)
                        && self.xlen == 32
                        && ((line.encoding >> 12) & 1) != 0
                    {
                        return false; // RV32 C.SRLI / C.SRAI shamt[5] == 1
                    }
                }
                (2, 0) if self.xlen == 32 && ((line.encoding >> 12) & 1) != 0 => return false, // RV32 C.SLLI shamt[5] == 1
                (2, 4)
                    if ((line.encoding >> 12) & 1) == 0
                        && ((line.encoding >> 2) & 0x1f) == 0
                        && ((line.encoding >> 7) & 0x1f) == 0 =>
                {
                    return false; // C.JR x0
                }
                _ => {}
            }
            // Zcb (含依赖扩展 M/Zmmul, Zbb, Zba 及保留编码拒绝) 与 Zcmop (C.MOP.n) 扩展授权。
            if quad == 0 && funct3 == 4 {
                let top6 = (line.encoding >> 10) & 0x3f;
                if matches!(top6, 0b100000..=0b100011) {
                    if !self.zcb_enabled || (top6 == 0b100011 && ((line.encoding >> 6) & 1) != 0) {
                        return false;
                    }
                }
            }
            if quad == 1 && funct3 == 4 && ((line.encoding >> 10) & 0x7) == 0b111 {
                let sub = (line.encoding >> 5) & 0x3;
                if sub == 0b10 {
                    // C.MUL: 需 Zcb && (M || Zmmul)
                    if !self.zcb_enabled || !self.m_ext_enabled {
                        return false;
                    }
                } else if sub == 0b11 {
                    let op3 = (line.encoding >> 2) & 0x7;
                    let ok = match op3 {
                        0 | 5 => self.zcb_enabled,                                    // C.ZEXT.B, C.NOT
                        1 | 2 | 3 => self.zcb_enabled && self.zbb_enabled,            // C.SEXT.B, C.ZEXT.H, C.SEXT.H
                        4 => self.zcb_enabled && self.zba_enabled && self.xlen == 64, // C.ZEXT.W
                        _ => false,                                                   // 保留编码
                    };
                    if !ok {
                        return false;
                    }
                }
            }
            let is_zcmop_insn =
                quad == 1 && funct3 == 3 && (line.encoding & 0xf8ff) == 0x6081 && ((line.encoding >> 7) & 0x1f) != 0;
            if is_zcmop_insn {
                let mop_rd = (line.encoding >> 7) & 0x1f;
                let zicfiss_ok = matches!(mop_rd, 1 | 5) && self.zicfiss_enabled;
                if !self.zcmop_enabled && !zicfiss_ok {
                    return false;
                }
            }
            // RV32 下启用 Zclsd 时 (0|2, 3|7) 为整数压缩双字访存 C.LD/C.LDSP/C.SD/C.SDSP（需动态 Zca）；否则为压缩浮点访存（需动态 Zcf）。
            if self.xlen == 32 && matches!((quad, funct3), (0 | 2, 3)) {
                if self.zclsd_enabled {
                    if !self.effective_zca_enabled()
                        || line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(..) | SpikeCommit::FReg(..)))
                    {
                        return false;
                    }
                    let rd = if quad == 0 {
                        (((line.encoding >> 2) & 7) + 8) as usize
                    } else {
                        ((line.encoding >> 7) & 0x1f) as usize
                    };
                    if (rd & 1) != 0 || (quad == 2 && rd == 0) {
                        return false;
                    }
                    let xs: Vec<usize> = line
                        .commits
                        .iter()
                        .filter_map(|c| match c {
                            SpikeCommit::XReg(r, _) => Some(*r),
                            _ => None,
                        })
                        .collect();
                    if xs.len() != 2 || !xs.contains(&rd) || !xs.contains(&(rd + 1)) {
                        return false;
                    }
                } else {
                    if !self.effective_zcf_enabled() || status_off_for_fp() {
                        return false;
                    }
                    let rd = if quad == 0 {
                        (((line.encoding >> 2) & 7) + 8) as usize
                    } else {
                        ((line.encoding >> 7) & 0x1f) as usize
                    };
                    let mut matched = false;
                    for c in &line.commits {
                        match c {
                            SpikeCommit::FReg(r, _) if *r == rd => matched = true,
                            SpikeCommit::XReg(r, _) if *r != 0 => return false,
                            SpikeCommit::FReg(..) => return false,
                            SpikeCommit::Csr(name, val)
                                if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus") =>
                            {
                                if !check_dirty_status_commit(name, *val, 13) {
                                    return false;
                                }
                            }
                            _ => {}
                        }
                    }
                    if !matched {
                        return false;
                    }
                }
            } else if self.xlen == 32 && matches!((quad, funct3), (0 | 2, 7)) {
                let writes: Vec<usize> = line
                    .commits
                    .iter()
                    .filter_map(|c| match c {
                        SpikeCommit::MemWrite(_, _, blen) => Some(*blen),
                        SpikeCommit::MemWriteWide(_, bytes) => Some(bytes.len()),
                        _ => None,
                    })
                    .collect();
                if self.zclsd_enabled {
                    let rs2 = if quad == 0 {
                        (((line.encoding >> 2) & 7) + 8) as usize
                    } else {
                        ((line.encoding >> 2) & 0x1f) as usize
                    };
                    if !self.effective_zca_enabled() || (rs2 & 1) != 0 || writes.as_slice() != [8] {
                        return false;
                    }
                } else if !self.effective_zcf_enabled() || writes.as_slice() != [4] || status_off_for_fp() {
                    return false;
                }
            } else if self.xlen == 64 && matches!((quad, funct3), (0 | 2, 3 | 7)) {
                // RV64 压缩双字访存 C.LD/C.LDSP/C.SD/C.SDSP 依赖动态 Zca。
                if !self.effective_zca_enabled() {
                    return false;
                }
            } else {
                let is_fp_load_c = matches!((quad, funct3), (0 | 2, 1));
                let is_c_fsd = quad == 0 && funct3 == 5;
                let is_q2_f5 = quad == 2 && funct3 == 5;
                if is_fp_load_c {
                    if !self.effective_zcd_enabled() || status_off_for_fp() {
                        return false;
                    }
                    for c in &line.commits {
                        if let SpikeCommit::Csr(name, val) = c {
                            if matches!(name.as_str(), "mstatus" | "sstatus" | "vsstatus")
                                && !check_dirty_status_commit(name, *val, 13)
                            {
                                return false;
                            }
                        }
                    }
                } else if is_c_fsd {
                    if !self.effective_zcd_enabled() || status_off_for_fp() {
                        return false;
                    }
                } else if is_q2_f5 {
                    let is_zcmp = is_riscv_zcmp_encoding(line.encoding, 16) && self.zcmp_enabled;
                    let is_zcmt = is_riscv_zcmt_encoding(line.encoding, 16) && self.zcmt_enabled;
                    if is_zcmp {
                        let has_freg_or_csr =
                            line.commits.iter().any(|c| matches!(c, SpikeCommit::FReg(..) | SpikeCommit::Csr(..)));
                        if has_freg_or_csr {
                            return false;
                        }
                        let x_commits: Vec<(usize, u64)> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::XReg(r, v) => Some((*r, *v)),
                                _ => None,
                            })
                            .collect();
                        let mem_read_addrs: Vec<u64> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::MemRead(a) => Some(*a),
                                _ => None,
                            })
                            .collect();
                        let mem_writes: Vec<(u64, u64, usize)> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::MemWrite(a, v, blen) => Some((*a, *v, *blen)),
                                SpikeCommit::MemWriteWide(a, bytes) => Some((*a, 0, bytes.len())),
                                _ => None,
                            })
                            .collect();
                        let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
                        let sreg = |c: usize| -> usize {
                            if c <= 1 {
                                c + 8
                            } else {
                                c + 16
                            }
                        };
                        if (line.encoding & 0xfc63) == 0xac22 {
                            // CM.MVSA01: r1sc != r2sc, RV32E 下均须 < 16, 无访存, 精确写 {r1=a0, r2=a1}
                            let r1sc = ((line.encoding >> 7) & 7) as usize;
                            let r2sc = ((line.encoding >> 2) & 7) as usize;
                            let r1 = sreg(r1sc);
                            let r2 = sreg(r2sc);
                            let exp_r1 = self.xregs[10] & full_mask;
                            let exp_r2 = self.xregs[11] & full_mask;
                            if r1sc == r2sc
                                || (self.e_ext_enabled && (r1 >= 16 || r2 >= 16))
                                || !mem_read_addrs.is_empty()
                                || !mem_writes.is_empty()
                                || x_commits.len() != 2
                                || !x_commits.iter().any(|&(r, v)| r == r1 && (v & full_mask) == exp_r1)
                                || !x_commits.iter().any(|&(r, v)| r == r2 && (v & full_mask) == exp_r2)
                            {
                                return false;
                            }
                        } else if (line.encoding & 0xfc63) == 0xac62 {
                            // CM.MVA01S: RV32E 下源寄存器须 < 16, 无访存, 精确写 {a0=r1, a1=r2}
                            let r1 = sreg(((line.encoding >> 7) & 7) as usize);
                            let r2 = sreg(((line.encoding >> 2) & 7) as usize);
                            let exp_a0 = self.xregs[r1] & full_mask;
                            let exp_a1 = self.xregs[r2] & full_mask;
                            if (self.e_ext_enabled && (r1 >= 16 || r2 >= 16))
                                || !mem_read_addrs.is_empty()
                                || !mem_writes.is_empty()
                                || x_commits.len() != 2
                                || !x_commits.iter().any(|&(r, v)| r == 10 && (v & full_mask) == exp_a0)
                                || !x_commits.iter().any(|&(r, v)| r == 11 && (v & full_mask) == exp_a1)
                            {
                                return false;
                            }
                        } else if matches!(line.encoding & 0xff03, 0xb802 | 0xba02 | 0xbc02 | 0xbe02) {
                            // CM.PUSH / CM.POP / CM.POPRETZ / CM.POPRET:
                            // Spike `decode_macros.h:208-216` & `decode.h:177-211`: rlist >= 4, E 扩展下 rlist <= 6，精确校验 SP、地址与值。
                            let rlist = ((line.encoding >> 4) & 0xf) as usize;
                            if rlist < 4 || (self.e_ext_enabled && rlist > 6) {
                                return false;
                            }
                            let mut saved_regs: Vec<usize> = vec![1]; // ra
                            for i in 5..=rlist {
                                saved_regs.push(if i <= 6 { i + 3 } else { i + 11 });
                                // s0(8),s1(9),s2(18)..s10(26)
                            }
                            if rlist == 15 {
                                saved_regs.push(27); // s11
                            }
                            // Spike `cm_push.h`/`cm_pop.h`: 按寄存器编号降序依次递减 addr -= xlen/8。
                            let mut desc_regs = saved_regs.clone();
                            desc_regs.sort_unstable_by(|a, b| b.cmp(a));
                            let reg_count = saved_regs.len();
                            let xlen_bytes = (self.xlen / 8) as usize;
                            let spimm = (((line.encoding >> 2) & 0x3) as u64) << 4;
                            let mut stack_adj_base = 16u64;
                            if rlist >= 6 && self.xlen == 64 {
                                stack_adj_base += 16;
                            }
                            if rlist >= 8 {
                                stack_adj_base += 16;
                            }
                            if rlist >= 10 && self.xlen == 64 {
                                stack_adj_base += 16;
                            }
                            if rlist >= 12 {
                                stack_adj_base += 16;
                            }
                            if rlist >= 14 && self.xlen == 64 {
                                stack_adj_base += 16;
                            }
                            if rlist == 15 {
                                stack_adj_base += 16;
                            }
                            let stack_adj = stack_adj_base + spimm;
                            let old_sp = self.xregs[2] & full_mask;
                            let op = line.encoding & 0xff03;
                            if op == 0xb802 {
                                // CM.PUSH: 仅写 x2 = old_sp - stack_adj，且精确按降序寄存器值写入对应栈地址。
                                let exp_sp = old_sp.wrapping_sub(stack_adj) & full_mask;
                                let mut exp_pairs: Vec<(u64, u64)> = desc_regs
                                    .iter()
                                    .enumerate()
                                    .map(|(idx, &reg)| {
                                        let a = old_sp.wrapping_sub(((idx + 1) * xlen_bytes) as u64) & full_mask;
                                        (a, self.xregs[reg] & full_mask)
                                    })
                                    .collect();
                                exp_pairs.sort_unstable();
                                let mut got_pairs: Vec<(u64, u64)> =
                                    mem_writes.iter().map(|&(a, v, _)| (a & full_mask, v & full_mask)).collect();
                                got_pairs.sort_unstable();
                                if !mem_read_addrs.is_empty()
                                    || mem_writes.len() != reg_count
                                    || mem_writes.iter().any(|&(_, _, b)| b != xlen_bytes)
                                    || got_pairs != exp_pairs
                                    || x_commits.len() != 1
                                    || x_commits[0].0 != 2
                                    || (x_commits[0].1 & full_mask) != exp_sp
                                {
                                    return false;
                                }
                            } else {
                                // CM.POP / CM.POPRET / CM.POPRETZ: x2 = old_sp + stack_adj，精确读取并核对已知内存恢复值。
                                let exp_sp = old_sp.wrapping_add(stack_adj) & full_mask;
                                let mut exp_addrs: Vec<u64> = (1..=reg_count)
                                    .map(|k| exp_sp.wrapping_sub((k * xlen_bytes) as u64) & full_mask)
                                    .collect();
                                exp_addrs.sort_unstable();
                                let mut got_addrs: Vec<u64> = mem_read_addrs.iter().map(|&a| a & full_mask).collect();
                                got_addrs.sort_unstable();
                                if !mem_writes.is_empty()
                                    || got_addrs != exp_addrs
                                    || !x_commits.iter().any(|&(r, v)| r == 2 && (v & full_mask) == exp_sp)
                                {
                                    return false;
                                }
                                for (idx, &reg) in desc_regs.iter().enumerate() {
                                    let a = exp_sp.wrapping_sub(((idx + 1) * xlen_bytes) as u64) & full_mask;
                                    if (0..xlen_bytes)
                                        .all(|off| self.memory.contains_key(&(a.wrapping_add(off as u64))))
                                    {
                                        let mut exp_v = 0u64;
                                        for off in 0..xlen_bytes {
                                            exp_v |= u64::from(self.memory[&(a.wrapping_add(off as u64))]) << (off * 8);
                                        }
                                        if !x_commits.iter().any(|&(r, v)| r == reg && (v & full_mask) == exp_v) {
                                            return false;
                                        }
                                    }
                                }
                                let mut expected_regs = saved_regs;
                                expected_regs.push(2); // sp
                                if op == 0xbc02 {
                                    expected_regs.push(10); // a0 = 0
                                    if !x_commits.iter().any(|&(r, v)| r == 10 && v == 0) {
                                        return false;
                                    }
                                }
                                if x_commits.len() != expected_regs.len()
                                    || expected_regs.iter().any(|&er| !x_commits.iter().any(|&(r, _)| r == er))
                                {
                                    return false;
                                }
                            }
                        }
                    } else if is_zcmt {
                        // CM.JT / CM.JALT: 复用 jvt(0x017) 权限检查；无数据内存读写/FPR/CSR；JT 无寄存器写，JALT 仅写 x1 = pc+2。
                        if self.resolve_indirect_eff_v(0x017, line.privilege, false, eff_virtualized).is_none() {
                            return false;
                        }
                        let has_freg_or_csr =
                            line.commits.iter().any(|c| matches!(c, SpikeCommit::FReg(..) | SpikeCommit::Csr(..)));
                        let has_mem_any = line.commits.iter().any(|c| {
                            matches!(
                                c,
                                SpikeCommit::MemRead(_) | SpikeCommit::MemWrite(..) | SpikeCommit::MemWriteWide(..)
                            )
                        });
                        let x_commits: Vec<(usize, u64)> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::XReg(r, v) => Some((*r, *v)),
                                _ => None,
                            })
                            .collect();
                        let index = (line.encoding >> 2) & 0xff;
                        let full_mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
                        let expected_ra = line.pc.wrapping_add(2) & full_mask;
                        if has_freg_or_csr || has_mem_any {
                            return false;
                        }
                        if index < 32 {
                            if !x_commits.is_empty() {
                                return false;
                            }
                        } else if x_commits.len() != 1
                            || x_commits[0].0 != 1
                            || (x_commits[0].1 & full_mask) != expected_ra
                        {
                            return false;
                        }
                    } else {
                        // C.FSDSP：需动态 Zcd、FS!=Off、无寄存器写、且单次 8B 写。
                        let writes: Vec<usize> = line
                            .commits
                            .iter()
                            .filter_map(|c| match c {
                                SpikeCommit::MemWrite(_, _, blen) => Some(*blen),
                                SpikeCommit::MemWriteWide(_, bytes) => Some(bytes.len()),
                                _ => None,
                            })
                            .collect();
                        let has_reg_write =
                            line.commits.iter().any(|c| matches!(c, SpikeCommit::XReg(..) | SpikeCommit::FReg(..)));
                        if !self.effective_zcd_enabled()
                            || status_off_for_fp()
                            || has_reg_write
                            || writes.as_slice() != [8]
                        {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    fn invalidate_csr_entry(&mut self, name: &str) {
        self.csrs.remove(name);
        self.partial_csrs.remove(name);
        self.invalidated_csrs.insert(name.to_owned());
    }

    fn mark_status_dirty(&mut self, shift: u32, eff_virtualized: Option<bool>, has_csr: &impl Fn(&str) -> bool) {
        let sd_bit = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
        let dirty_bits = sd_bit | (0x3u64 << shift);
        for name in ["mstatus", "sstatus"] {
            if has_csr(name) {
                continue;
            }
            if let Some(val) = self.csrs.get_mut(name) {
                *val |= dirty_bits;
            } else if let Some((pmask, pval)) = self.partial_csrs.get_mut(name) {
                *pmask |= dirty_bits;
                *pval |= dirty_bits;
            }
        }
        // 按有效虚拟化状态处理 vsstatus：非虚拟化(Some(false))保持不变，虚拟化(Some(true))推进脏位，未知(None)保守失效。
        if !has_csr("vsstatus") {
            match eff_virtualized {
                Some(false) => {}
                Some(true) => {
                    if let Some(val) = self.csrs.get_mut("vsstatus") {
                        *val |= dirty_bits;
                    } else if let Some((pmask, pval)) = self.partial_csrs.get_mut("vsstatus") {
                        *pmask |= dirty_bits;
                        *pval |= dirty_bits;
                    }
                }
                None => {
                    if self.csrs.contains_key("vsstatus") || self.partial_csrs.contains_key("vsstatus") {
                        self.invalidate_csr_entry("vsstatus");
                    }
                }
            }
        }
    }

    /// 应用单条指令的全部提交，并对必然受影响但日志未显式提交的隐式状态执行保守更新/失效：
    /// - 浮点加载 / 写浮点寄存器或 `fflags`/`fcsr` 的运算 / 浮点 CSR 写：同步推进已知 `mstatus`/`sstatus` 的 `FS=Dirty, SD=1`；
    /// - `VSETVLI`/`VSETIVLI`/`VSETVL` 与向量 CSR 写：推进 `VS=Dirty, SD=1`，确保 `vstart=0`，缺失 `vl`/`vtype` 时失效；
    /// - `MRET`/`SRET`/`MNRET`/`DRET`：按返回指令与 XLEN 逐项失效未提交的受影响状态（含 RV32 `mstatush`、`SRET` 的 `hstatus`、`MNRET` 的 `mnstatus`、`DRET` 的 `dcsr`）。
    pub fn apply_line_commits(&mut self, line: &SpikeCommitLine) {
        let base_eff_v = self.effective_virtualized(line.privilege);
        let eff_v = if line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7)
        {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            let is_write = is_riscv_guaranteed_csr_write(line.encoding, line.width);
            self.resolve_indirect_eff_v(target_csr, line.privilege, is_write, base_eff_v).flatten().or(base_eff_v)
        } else {
            base_eff_v
        };
        // 在 apply_commits 覆盖通用寄存器前提取 VSET*VL* 请求的 vtype、misa 旧值/H 迁移标志与 MRET/SRET 虚拟化迁移状态。
        let pre_req_vtype = is_riscv_vector_config(line.encoding, line.width)
            .then(|| self.requested_vtype_for_vector_config(line.encoding));
        let pre_old_misa = self.resolved_old_misa(line).ok().flatten();
        let is_misa_write = is_riscv_guaranteed_csr_write(line.encoding, line.width)
            && (((line.encoding >> 20) & 0xfff) as u16) == 0x301;
        let committed_new_misa = if is_misa_write {
            line.commits.iter().find_map(|c| match c {
                SpikeCommit::Csr(n, v) if n == "misa" => Some(*v),
                _ => None,
            })
        } else {
            None
        };
        let pre_misa_clearing_h = self.misa_old_bit(pre_old_misa, 7) == Some(true)
            && committed_new_misa.is_some_and(|nv| (nv & (1 << 7)) == 0);
        let pre_misa_setting_h = self.misa_old_bit(pre_old_misa, 7) == Some(false)
            && committed_new_misa.is_some_and(|nv| (nv & (1 << 7)) != 0);
        let pre_misa_toggling_c = committed_new_misa.is_some_and(|nv| {
            let new_c = (nv & (1 << 2)) != 0;
            self.misa_old_bit(pre_old_misa, 2) != Some(new_c)
        });
        let next_virtualized_after_ret: Option<Option<bool>> = if line.width == 32 {
            match line.encoding {
                0x3020_0073 => {
                    if self.h_ext_disabled() {
                        Some(Some(false))
                    } else {
                        // MRET: 读取执行前 mstatus.MPP(12:11) 与 MPV(RV64 bit 39 / RV32 mstatush bit 7)。
                        let mpp = self.csrs.get("mstatus").map(|&v| (v >> 11) & 3).or_else(|| {
                            self.partial_csrs
                                .get("mstatus")
                                .and_then(|&(pm, pv)| ((pm & (3 << 11)) == (3 << 11)).then_some((pv >> 11) & 3))
                        });
                        let mpv = if self.xlen == 64 {
                            self.csrs.get("mstatus").map(|&v| (v >> 39) & 1).or_else(|| {
                                self.partial_csrs
                                    .get("mstatus")
                                    .and_then(|&(pm, pv)| ((pm & (1 << 39)) != 0).then_some((pv >> 39) & 1))
                            })
                        } else {
                            self.csrs
                                .get("mstatush")
                                .map(|&v| (v >> 7) & 1)
                                .or_else(|| self.csrs.get("mstatus").map(|&v| (v >> 39) & 1))
                                .or_else(|| {
                                    self.partial_csrs
                                        .get("mstatus")
                                        .and_then(|&(pm, pv)| ((pm & (1 << 39)) != 0).then_some((pv >> 39) & 1))
                                })
                        };
                        Some(match (mpp, mpv) {
                            (Some(3), _) => Some(false),
                            (Some(_), Some(v)) => Some(v == 1),
                            _ => None,
                        })
                    }
                }
                0x1020_0073 => {
                    if self.h_ext_disabled() {
                        Some(Some(false))
                    } else {
                        // SRET: VS 态下保持 V=true；HS 态下按 hstatus.SPV(bit 7) 决定。
                        let cur_v = if line.privilege == 3 { Some(false) } else { self.virtualized };
                        Some(match cur_v {
                            Some(true) => Some(true),
                            Some(false) => self.csrs.get("hstatus").map(|&h| ((h >> 7) & 1) == 1),
                            None => None,
                        })
                    }
                }
                0x7020_0073 | 0x7b20_0073 => Some(if self.h_ext_disabled() { Some(false) } else { None }),
                _ => None,
            }
        } else {
            None
        };
        let prev_v_before_line = self.virtualized;
        if line.privilege == 3 || self.h_ext_disabled() {
            self.virtualized = Some(false);
        }
        // Sspmp 间接代理写入（mireg/mireg2/sireg/sireg2）：依据前态（含只读与双上下文候选）消解 V 与代理身份，
        // 禁止将其内部偏移提交污染真实 fflags/fcsr 等 CSR，并同步更新 `spmp_cfg_proxy_vals`/`pmp_cfg_bytes`/`pmpcfg*`。
        let resolved_indirect_v = if eff_v.is_some() {
            eff_v
        } else if is_riscv_guaranteed_csr_write(line.encoding, line.width) {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            if matches!(target_csr, 0x151..=0x153 | 0x155..=0x157) {
                let s_ok = self.validate_indirect_write_for_v(line, target_csr, false);
                let vs_ok = self.validate_indirect_write_for_v(line, target_csr, true);
                match (s_ok, vs_ok) {
                    (true, false) => Some(false),
                    (false, true) => Some(true),
                    _ => None,
                }
            } else {
                None
            }
        } else {
            None
        };
        if self.virtualized.is_none() && resolved_indirect_v.is_some() {
            self.virtualized = resolved_indirect_v;
        }
        let sspmp_proxy = if is_riscv_guaranteed_csr_write(line.encoding, line.width) {
            self.sspmp_proxy_target(((line.encoding >> 20) & 0xfff) as u16, line.privilege, resolved_indirect_v)
        } else {
            None
        };
        if let Some((is_cfg, off, _, _)) = sspmp_proxy {
            // 在非 CSR 写回覆盖 xregs 前，计算 Spike `csrs.cc:414` 写入底层 `pmpaddr[idx]->cfg` 的原始未掩码请求值。
            let raw_spmp_req = if is_cfg {
                let funct3 = (line.encoding >> 12) & 0x7;
                let rs1_uimm = ((line.encoding >> 15) & 0x1f) as usize;
                let src = if funct3 >= 5 { u64::from(rs1_uimm as u32) } else { self.xregs[rs1_uimm] };
                let old_proxy = self.spmp_cfg_proxy_vals.get(off).copied().flatten().map(u64::from);
                match funct3 {
                    1 | 5 => Some(src),
                    2 | 6 => old_proxy.map(|ov| ov | src),
                    3 | 7 => old_proxy.map(|ov| ov & !src),
                    _ => None,
                }
            } else {
                None
            };
            let non_csr: Vec<SpikeCommit> =
                line.commits.iter().filter(|c| !matches!(c, SpikeCommit::Csr(..))).cloned().collect();
            self.apply_commits_inner(&non_csr, true);
            if is_cfg {
                if let Some(val) = line.commits.iter().find_map(|c| match c {
                    SpikeCommit::Csr(_, v) => Some(*v),
                    _ => None,
                }) {
                    if off < 64 {
                        self.spmp_cfg_proxy_vals[off] = Some((val & 0x39f) as u16);
                    }
                    let idx = self.pmp_regions + off;
                    if idx < 64 {
                        let raw_cfg = raw_spmp_req.unwrap_or(val) as u16;
                        self.pmp_cfg_raw[idx] = Some(raw_cfg);
                        // 对齐 Spike `csrs.cc:255-259`：按原始 16 位配置执行按位或拼接重建受影响的 pmpcfg{k}；
                        // 若同槽位存在未知项则保守失效整个 pmpcfg{k}。
                        let stride = if self.xlen == 64 { 8usize } else { 4usize };
                        let base = (idx / stride) * stride;
                        let csr_name = if self.xlen == 64 {
                            format!("pmpcfg{}", (idx / 8) * 2)
                        } else {
                            format!("pmpcfg{}", idx / 4)
                        };
                        let mut acc = 0u64;
                        let mut all_known = true;
                        for j in 0..stride {
                            if let Some(raw_j) = self.pmp_cfg_raw[base + j] {
                                acc |= u64::from(raw_j) << (j * 8);
                            } else {
                                all_known = false;
                                break;
                            }
                        }
                        if all_known {
                            let mask = if self.xlen == 64 { u64::MAX } else { 0xffff_ffffu64 };
                            self.csrs.insert(csr_name.clone(), acc & mask);
                            self.partial_csrs.remove(&csr_name);
                            self.invalidated_csrs.remove(&csr_name);
                        } else {
                            self.invalidate_csr_entry(&csr_name);
                        }
                    }
                }
            }
        } else {
            self.apply_commits_inner(&line.commits, true);
        }
        let has_csr = |target: &str| line.commits.iter().any(|c| matches!(c, SpikeCommit::Csr(n, _) if n == target));
        // H 扩展下陷阱将 virtualized 置为 None 后，若后续已验证的 S 态 CSR 写回显式落到非虚拟化 S CSR 或 VS CSR，则恢复可证明的 V 状态。
        if line.privilege == 1
            && !self.h_ext_disabled()
            && self.virtualized.is_none()
            && is_riscv_guaranteed_csr_write(line.encoding, line.width)
        {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            if let Some(vs_csr) = virtualized_s_to_vs_csr(target_csr) {
                let s_hit = canonical_standard_csr_name(target_csr).as_deref().is_some_and(&has_csr);
                let vs_hit = canonical_standard_csr_name(vs_csr).as_deref().is_some_and(&has_csr);
                if s_hit && !vs_hit {
                    self.virtualized = Some(false);
                } else if vs_hit && !s_hit {
                    self.virtualized = Some(true);
                }
            }
        }
        if is_riscv_guaranteed_csr_write(line.encoding, line.width) {
            let target_csr = ((line.encoding >> 20) & 0xfff) as u16;
            // 领取 *topei 中断可能清除对应 EIP 位且不提交 *ireg，保守失效对应视图（Spike `imsic.cc:68-73`）。
            match target_csr {
                0x35c => {
                    for k in ["mireg", "mip", "miph"] {
                        if !has_csr(k) {
                            self.invalidate_csr_entry(k);
                        }
                    }
                }
                0x15c => {
                    let targets: &[&str] = match eff_v {
                        Some(false) => &["sireg", "sip", "siph"],
                        Some(true) => &["vsireg", "vsip", "vsiph"],
                        None => &["sireg", "sip", "siph", "vsireg", "vsip", "vsiph"],
                    };
                    for k in targets {
                        if !has_csr(k) {
                            self.invalidate_csr_entry(k);
                        }
                    }
                }
                0x25c => {
                    for k in ["vsireg", "vsip", "vsiph"] {
                        if !has_csr(k) {
                            self.invalidate_csr_entry(k);
                        }
                    }
                }
                // Spike `imsic.cc:12-17, 53-66`、`csrs.cc:2682-2699`：写入 IMSIC 间接寄存器（EIDELIVERY/EITHRESHOLD/EIP/EIE）会更新对应 *topei。
                0x351 => {
                    if self.indirect_selector_val(0x351, Some(false)).is_some_and(|s| (0x70..=0xff).contains(&s))
                        && !has_csr("mtopei")
                    {
                        self.invalidate_csr_entry("mtopei");
                    }
                }
                0x151 => {
                    let targets: &[&str] = match resolved_indirect_v {
                        Some(false) => &["stopei"],
                        Some(true) => &["vstopei"],
                        None => &["stopei", "vstopei"],
                    };
                    for &k in targets {
                        if !has_csr(k) {
                            self.invalidate_csr_entry(k);
                        }
                    }
                }
                0x251 => {
                    if self.indirect_selector_val(0x251, Some(true)).is_some_and(|s| (0x70..=0xff).contains(&s))
                        && !has_csr("vstopei")
                    {
                        self.invalidate_csr_entry("vstopei");
                    }
                }
                _ => {}
            }
            if !self.zfinx && matches!(target_csr, 0x001 | 0x002 | 0x003) {
                self.mark_status_dirty(13, eff_v, &has_csr);
            } else if matches!(target_csr, 0x008 | 0x00a | 0x00f) || (target_csr == 0x009 && self.vector_enabled) {
                self.mark_status_dirty(9, eff_v, &has_csr);
            } else if target_csr == 0x301 {
                if pre_misa_clearing_h {
                    // 清除 misa.H 必然退出虚拟化，并同步清除 mideleg/mie/mip/mstatus/mstatush/medeleg/hstatus
                    // 及计数配置高半部的 VSINH(59)/VUINH(58)（避免仅提交 misa 时残留过期虚拟化状态）。
                    self.virtualized = Some(false);
                    const MIP_HS_MASK: u64 = 0x1444;
                    const MSTATUS_GVA_MPV: u64 = (1u64 << 38) | (1u64 << 39);
                    const MSTATUSH_GVA_MPV: u64 = (1u64 << 6) | (1u64 << 7);
                    const MEDELEG_HS_MASK: u64 =
                        (1u64 << 10) | (1u64 << 20) | (1u64 << 21) | (1u64 << 22) | (1u64 << 23);
                    let new_c_on = committed_new_misa.is_some_and(|nv| (nv & (1 << 2)) != 0);
                    let medeleg_clear_mask = MEDELEG_HS_MASK | if new_c_on { 1u64 } else { 0u64 };
                    const VSINH_VUINH_MASK: u64 = (1u64 << 59) | (1u64 << 58);
                    const VSINH_VUINH_HI_MASK: u64 = 0x0c00_0000u64;
                    for (name, clear_mask) in [
                        ("mideleg", MIP_HS_MASK),
                        ("mie", MIP_HS_MASK),
                        ("mip", MIP_HS_MASK),
                        ("mstatus", MSTATUS_GVA_MPV),
                        ("medeleg", medeleg_clear_mask),
                    ] {
                        if !has_csr(name) {
                            if let Some(v) = self.csrs.get_mut(name) {
                                *v &= !clear_mask;
                            }
                            if let Some((_, v)) = self.partial_csrs.get_mut(name) {
                                *v &= !clear_mask;
                            }
                        }
                    }
                    if self.xlen == 32 && !has_csr("mstatush") {
                        // RV32 即使提交了低半部 mstatus，高半部 GVA(38)/MPV(39) 及 mstatush[7:6] 也须同步清除。
                        if let Some(v) = self.csrs.get_mut("mstatus") {
                            *v &= !MSTATUS_GVA_MPV;
                        }
                        if let Some((_, v)) = self.partial_csrs.get_mut("mstatus") {
                            *v &= !MSTATUS_GVA_MPV;
                        }
                        if let Some(v) = self.csrs.get_mut("mstatush") {
                            *v &= !MSTATUSH_GVA_MPV;
                        }
                        if let Some((_, v)) = self.partial_csrs.get_mut("mstatush") {
                            *v &= !MSTATUSH_GVA_MPV;
                        }
                    }
                    if !has_csr("hstatus") {
                        // 对齐 Spike `hstatus_csr_t::unlogged_write(0)`：仅清零可写位，保留只读位 VSXL(33:32) 与 VSBE(5)。
                        let ro_mask = if self.xlen == 64 { (3u64 << 32) | (1u64 << 5) } else { 1u64 << 5 };
                        if let Some(v) = self.csrs.get_mut("hstatus") {
                            *v &= ro_mask;
                        } else if self.partial_csrs.contains_key("hstatus") {
                            self.invalidate_csr_entry("hstatus");
                        }
                    }
                    for name in ["mnstatus", "hie", "hip", "hvip", "vsie", "vsip"] {
                        if !has_csr(name) && (self.csrs.contains_key(name) || self.partial_csrs.contains_key(name)) {
                            self.invalidate_csr_entry(name);
                        }
                    }
                    let mut clear_cfg_pair = |base: &str, hi: &str| {
                        if let Some(v) = self.csrs.get_mut(base) {
                            *v &= !VSINH_VUINH_MASK;
                        }
                        if let Some((_, v)) = self.partial_csrs.get_mut(base) {
                            *v &= !VSINH_VUINH_MASK;
                        }
                        if let Some(v) = self.csrs.get_mut(hi) {
                            *v &= !VSINH_VUINH_HI_MASK;
                        }
                    };
                    clear_cfg_pair("mcyclecfg", "mcyclecfgh");
                    clear_cfg_pair("minstretcfg", "minstretcfgh");
                    for n in 3..=31 {
                        let base = format!("mhpmevent{n}");
                        let hi = format!("mhpmevent{n}h");
                        clear_cfg_pair(&base, &hi);
                    }
                } else if pre_misa_setting_h {
                    // 启用 misa.H 后，Spike 的 mideleg::read() 强制置位 MIDELEG_FORCED_MASK (0x1444)。
                    if !has_csr("mideleg") {
                        const MIDELEG_FORCED_MASK: u64 = 0x1444;
                        if let Some(v) = self.csrs.get_mut("mideleg") {
                            *v |= MIDELEG_FORCED_MASK;
                        }
                        if let Some((pm, pv)) = self.partial_csrs.get_mut("mideleg") {
                            *pm |= MIDELEG_FORCED_MASK;
                            *pv |= MIDELEG_FORCED_MASK;
                        }
                    }
                } else if !has_csr("misa") {
                    // 被 Spike 合法忽略的首次 misa 写（如 2 字节对齐 PC 尝试清 C）：仅在未知时用旧值证据补齐，绝不覆盖已有值。
                    if let Some(ov) = pre_old_misa {
                        self.csrs.entry("misa".into()).or_insert(ov);
                        self.invalidated_csrs.remove("misa");
                    }
                }
                if pre_misa_toggling_c {
                    // Spike `csrs.cc:546-554`：EPC 底层保留 bit 1，读取时按 misa.C 对齐掩码；C 位切换后失效未提交的 EPC 视图。
                    for epc in ["mepc", "sepc", "vsepc", "mnepc", "dpc"] {
                        if !has_csr(epc) && (self.csrs.contains_key(epc) || self.partial_csrs.contains_key(epc)) {
                            self.invalidate_csr_entry(epc);
                        }
                    }
                }
            } else if self.xlen == 32 {
                // RV32 高半部代理 CSR（rv32_high_csr_t）写回时 Spike 往往仅记录底层基础 CSR 的 32 位截断值：
                // 若虚拟化状态未知，先按实际提交识别 S/VS 代理组；仍无法唯一确定时同时失效 S 与 VS 两组，防止保留过期高半部。
                let invalidate_hi_pair = |this: &mut Self, hi_csr: u16| {
                    if let Some(base_csr) = rv32_high_csr_base(hi_csr) {
                        if let Some(hi_name) = canonical_standard_csr_name(hi_csr) {
                            if !has_csr(&hi_name) {
                                this.invalidate_csr_entry(&hi_name);
                                if let Some(base_name) = canonical_standard_csr_name(base_csr) {
                                    this.invalidate_csr_entry(&base_name);
                                }
                            }
                        }
                    }
                };
                match eff_v {
                    Some(true) => invalidate_hi_pair(self, virtualized_s_to_vs_csr(target_csr).unwrap_or(target_csr)),
                    Some(false) => invalidate_hi_pair(self, target_csr),
                    None => {
                        if let Some(vs_csr) = virtualized_s_to_vs_csr(target_csr) {
                            let s_base = rv32_high_csr_base(target_csr).and_then(canonical_standard_csr_name);
                            let vs_base = rv32_high_csr_base(vs_csr).and_then(canonical_standard_csr_name);
                            let hit_s = s_base.as_deref().is_some_and(&has_csr);
                            let hit_vs = vs_base.as_deref().is_some_and(&has_csr);
                            if hit_vs && !hit_s {
                                invalidate_hi_pair(self, vs_csr);
                            } else if hit_s && !hit_vs {
                                invalidate_hi_pair(self, target_csr);
                            } else {
                                invalidate_hi_pair(self, target_csr);
                                invalidate_hi_pair(self, vs_csr);
                            }
                        } else {
                            invalidate_hi_pair(self, target_csr);
                        }
                    }
                }
            }
        } else if line.width == 32
            && (line.encoding & 0x7f) == 0x73
            && matches!((line.encoding >> 12) & 0x7, 1 | 2 | 3 | 5 | 6 | 7)
            && (((line.encoding >> 20) & 0xfff) as u16) == 0x301
        {
            // 只读 misa 且 rd!=0 时，仅在未知时用返回值建立滚动状态中的 misa 前态证据，绝不覆盖已有正确值。
            if let Some(ov) = pre_old_misa {
                self.csrs.entry("misa".into()).or_insert(ov);
                self.invalidated_csrs.remove("misa");
            }
        } else if is_riscv_vector_config(line.encoding, line.width) {
            self.mark_status_dirty(9, eff_v, &has_csr);
            let vill_bit = if self.xlen == 64 { 1u64 << 63 } else { 1u64 << 31 };
            let rd = ((line.encoding >> 7) & 0x1f) as usize;
            let rs1 = ((line.encoding >> 15) & 0x1f) as usize;
            let is_keep_vl = (line.encoding >> 30) != 0b11 && rd == 0 && rs1 == 0;
            let committed_vtype = line.commits.iter().find_map(|c| match c {
                SpikeCommit::Csr(n, v) if n == "vtype" => Some(*v),
                _ => None,
            });
            // 判断未提交 vtype 时是否可证明 vtype 未发生变化（含复位态 vill == req_vt 情形，对齐 Spike `vector_unit.cc:106`）。
            let known_old_vtype = self
                .csrs
                .get("vtype")
                .copied()
                .or_else(|| (self.isa_configured && !self.invalidated_csrs.contains("vtype")).then_some(vill_bit));
            let vtype_provably_unchanged = if committed_vtype.is_none() {
                match (known_old_vtype, pre_req_vtype) {
                    (Some(old_vt), Some(req_vt)) => old_vt == req_vt,
                    _ => false,
                }
            } else {
                false
            };
            let vtype_provably_unchanged_valid =
                vtype_provably_unchanged && known_old_vtype.is_some_and(|ov| (ov & vill_bit) == 0);
            if !has_csr("vstart") {
                self.csrs.insert("vstart".into(), 0);
                self.invalidated_csrs.remove("vstart");
            }
            if !has_csr("vl") {
                if rd != 0 {
                    if let Some(rd_val) = line.commits.iter().find_map(|c| match c {
                        SpikeCommit::XReg(r, v) if *r == rd => Some(*v),
                        _ => None,
                    }) {
                        self.csrs.insert("vl".into(), rd_val);
                        self.invalidated_csrs.remove("vl");
                    } else {
                        self.invalidate_csr_entry("vl");
                    }
                } else if is_keep_vl {
                    if let Some(vt) = committed_vtype {
                        if (vt & vill_bit) != 0 {
                            self.csrs.insert("vl".into(), 0);
                            self.invalidated_csrs.remove("vl");
                        }
                        // vill == 0 时 Spike 保持原 vl 且不输出 vl 提交，保留已知 self.csrs["vl"]。
                    } else if !vtype_provably_unchanged_valid {
                        self.invalidate_csr_entry("vl");
                    }
                } else {
                    self.invalidate_csr_entry("vl");
                }
            }
            if !has_csr("vtype") {
                if vtype_provably_unchanged {
                    if let Some(ov) = known_old_vtype {
                        self.csrs.insert("vtype".into(), ov);
                        self.invalidated_csrs.remove("vtype");
                    }
                } else {
                    self.invalidate_csr_entry("vtype");
                }
            }
        } else if is_riscv_matrix_config(line.encoding, line.width) {
            self.mark_status_dirty(9, eff_v, &has_csr);
            if !has_csr("vstart") {
                self.csrs.insert("vstart".into(), 0);
                self.invalidated_csrs.remove("vstart");
            }
        } else if line.width == 32 {
            let opcode = line.encoding & 0x7f;
            let funct3 = (line.encoding >> 12) & 0x7;
            let fp_load = opcode == 0x07 && matches!(funct3, 1..=4);
            let fp_op_dirty = !self.zfinx
                && matches!(opcode, 0x43 | 0x47 | 0x4b | 0x4f | 0x53)
                && line.commits.iter().any(|c| {
                    matches!(c, SpikeCommit::FReg(..))
                        || matches!(c, SpikeCommit::Csr(n, _) if matches!(n.as_str(), "fflags" | "fcsr"))
                });
            if fp_load || fp_op_dirty {
                self.mark_status_dirty(13, eff_v, &has_csr);
            } else if self.p_ext_enabled
                && self.vector_enabled
                && is_riscv_p_ext_vxsat_op(line.encoding, 32)
                && has_csr("vxsat")
            {
                self.mark_status_dirty(9, eff_v, &has_csr);
            } else {
                match line.encoding {
                    0x3020_0073 => {
                        // MRET: RV64 若缺 mstatus 则失效状态视图；RV32 须高低半部同时提交才保留完整 64 位 mstatus。
                        if !has_csr("mstatus") {
                            for alias in ["mstatus", "sstatus", "vsstatus", "hstatus"] {
                                self.invalidate_csr_entry(alias);
                            }
                        }
                        if self.xlen == 32 && !has_csr("mstatush") {
                            for alias in ["mstatush", "mstatus", "sstatus", "vsstatus", "hstatus"] {
                                self.invalidate_csr_entry(alias);
                            }
                        }
                    }
                    0x1020_0073 => {
                        // SRET: 未提交对应状态视图或 hstatus 时分别失效，杜绝沿用旧特权/虚拟化位；
                        // RV32 在 M 态执行 SRET 时 Spike 会清除 MSTATUS_MDT(bit 42 / mstatush bit 10) 而仅打印低 32 位 mstatus，须同步清除。
                        if !has_csr("mstatus") && !has_csr("sstatus") && !has_csr("vsstatus") {
                            for alias in ["mstatus", "mstatush", "sstatus", "vsstatus"] {
                                self.invalidate_csr_entry(alias);
                            }
                        } else if self.xlen == 32 && line.privilege == 3 && !has_csr("mstatush") {
                            if let Some(v) = self.csrs.get_mut("mstatus") {
                                *v &= !(1u64 << 42);
                            }
                            if let Some((pm, pv)) = self.partial_csrs.get_mut("mstatus") {
                                *pm |= 1u64 << 42;
                                *pv &= !(1u64 << 42);
                            }
                            if let Some(v) = self.csrs.get_mut("mstatush") {
                                *v &= !(1u64 << 10);
                            }
                            if let Some((pm, pv)) = self.partial_csrs.get_mut("mstatush") {
                                *pm |= 1u64 << 10;
                                *pv &= !(1u64 << 10);
                            }
                        }
                        if !has_csr("hstatus") {
                            self.invalidate_csr_entry("hstatus");
                        }
                    }
                    0x7020_0073 => {
                        // MNRET: 缺失 mstatus 或 mnstatus 时分别失效。
                        if !has_csr("mstatus") {
                            for alias in ["mstatus", "mstatush", "sstatus", "vsstatus"] {
                                self.invalidate_csr_entry(alias);
                            }
                        }
                        if !has_csr("mnstatus") {
                            self.invalidate_csr_entry("mnstatus");
                        }
                    }
                    0x7b20_0073 => {
                        // DRET: 缺失 mstatus 或 dcsr 时分别失效。
                        if !has_csr("mstatus") {
                            for alias in ["mstatus", "mstatush", "sstatus", "vsstatus"] {
                                self.invalidate_csr_entry(alias);
                            }
                        }
                        if !has_csr("dcsr") {
                            self.invalidate_csr_entry("dcsr");
                        }
                    }
                    _ => {}
                }
            }
        } else {
            let quad = line.encoding & 0x3;
            let funct3 = (line.encoding >> 13) & 0x7;
            let is_fp_load_c = matches!((quad, funct3), (0 | 2, 1))
                || (self.xlen == 32 && !self.zclsd_enabled && matches!((quad, funct3), (0 | 2, 3)));
            if is_fp_load_c {
                self.mark_status_dirty(13, eff_v, &has_csr);
            }
        }
        // 启用 AIA 时，内存写回可能命中 IMSIC MMIO (`0x2400_0000..0x2c00_0000`, `seteipnum_le`) 并改变 `*topei`/`*ireg`/`*ip`，
        // 且 IMSIC MMIO 地址读回为 0 而非写入值：保守失效相关 CSR 视图并清除落入 IMSIC MMIO 窗口的内存缓存。
        if self.ssaia_enabled {
            let mut had_mem_write = false;
            for c in &line.commits {
                match c {
                    SpikeCommit::MemWrite(addr, _, blen) => {
                        had_mem_write = true;
                        for off in 0..(*blen as u64) {
                            if let Some(a) = addr.checked_add(off) {
                                if (0x2400_0000..0x2c00_0000).contains(&a) {
                                    self.memory.remove(&a);
                                }
                            }
                        }
                    }
                    SpikeCommit::MemWriteWide(addr, bytes) => {
                        had_mem_write = true;
                        for off in 0..(bytes.len() as u64) {
                            if let Some(a) = addr.checked_add(off) {
                                if (0x2400_0000..0x2c00_0000).contains(&a) {
                                    self.memory.remove(&a);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if had_mem_write {
                for k in [
                    "mtopei", "stopei", "vstopei", "mireg", "sireg", "vsireg", "mip", "miph", "sip", "siph", "vsip",
                    "vsiph",
                ] {
                    if !has_csr(k) && (self.csrs.contains_key(k) || self.partial_csrs.contains_key(k)) {
                        self.invalidate_csr_entry(k);
                    }
                }
            }
        }
        if let Some(next_v) = next_virtualized_after_ret {
            self.virtualized = next_v;
        }
        // 虚拟化状态 V 发生变化或特权返回后结果仍未知时，senvcfg.SSE(bit 3) 与 sstateen0 的上级掩码来源可能切换：
        // 失效 senvcfg.SSE（保留 PMM），并在 sstateen0 曾被写入时保守失效 sstateen0（对齐 Spike `csrs.cc:1891-1900, 1938-1947`）。
        if self.virtualized != prev_v_before_line
            || (next_virtualized_after_ret.is_some() && self.virtualized.is_none())
        {
            if !has_csr("senvcfg") {
                if let Some(ov) = self.csrs.remove("senvcfg") {
                    self.partial_csrs.insert("senvcfg".into(), (u64::MAX & !(1u64 << 3), ov & !(1u64 << 3)));
                    self.invalidated_csrs.insert("senvcfg".into());
                } else if let Some((pm, pv)) = self.partial_csrs.get_mut("senvcfg") {
                    *pm &= !(1u64 << 3);
                    *pv &= !(1u64 << 3);
                }
            }
            if !has_csr("sstateen0")
                && (self.csrs.contains_key("sstateen0") || self.partial_csrs.contains_key("sstateen0"))
            {
                self.invalidate_csr_entry("sstateen0");
            }
        }
    }

    /// 发生异常/陷阱入口时，Spike 的 `take_trap` 会修改 `mstatus`/`sstatus`/`mepc`/`mcause` 等 CSR 而不产生对应 commitlog；
    /// 立即失效所有受异常入口影响的 CSR 与虚拟化标志，防止后续指令沿用过期状态错误点亮守卫臂。
    pub fn invalidate_trap_affected_csrs(&mut self) {
        self.virtualized = if self.h_ext_disabled() { Some(false) } else { None };
        // 启用 H 时陷阱入口可能改变 V（即使跟踪状态此前已为 None），须保守失效 senvcfg.SSE(bit 3)（保留 PMM）与已写入的 sstateen0。
        if !self.h_ext_disabled() {
            if let Some(ov) = self.csrs.remove("senvcfg") {
                self.partial_csrs.insert("senvcfg".into(), (u64::MAX & !(1u64 << 3), ov & !(1u64 << 3)));
                self.invalidated_csrs.insert("senvcfg".into());
            } else if let Some((pm, pv)) = self.partial_csrs.get_mut("senvcfg") {
                *pm &= !(1u64 << 3);
                *pv &= !(1u64 << 3);
            }
            if self.csrs.contains_key("sstateen0") || self.partial_csrs.contains_key("sstateen0") {
                self.invalidate_csr_entry("sstateen0");
            }
        }
        // Spike `processor.cc:531-537`：陷阱入口仅改写 hstatus 的 SPVP/SPV/GVA，保留 VGEIN(bits 17:12)，含复位 0 证据。
        const HSTATUS_VGEIN_MASK: u64 = 0x0003_f000;
        let preserved_vgein: Option<u64> = if let Some(&hv) = self.csrs.get("hstatus") {
            Some(hv & HSTATUS_VGEIN_MASK)
        } else if let Some(&(pm, pv)) = self.partial_csrs.get("hstatus") {
            ((pm & HSTATUS_VGEIN_MASK) == HSTATUS_VGEIN_MASK).then_some(pv & HSTATUS_VGEIN_MASK)
        } else if self.isa_configured && !self.invalidated_csrs.contains("hstatus") {
            Some(0)
        } else {
            None
        };
        const TRAP_AFFECTED_CSRS: &[&str] = &[
            "mstatus", "mstatush", "sstatus", "vsstatus", "hstatus", "mepc", "mcause", "mtval", "mtval2", "mtinst",
            "sepc", "scause", "stval", "htval", "htinst", "vsepc", "vscause", "vstval", "tcontrol", "mip", "miph",
            "sip", "siph", "hip", "hiph", "hvip", "hviph", "vsip", "vsiph",
        ];
        for csr in TRAP_AFFECTED_CSRS {
            self.csrs.remove(*csr);
            self.partial_csrs.remove(*csr);
            self.invalidated_csrs.insert((*csr).to_owned());
        }
        if let Some(vgein_val) = preserved_vgein {
            self.partial_csrs.insert("hstatus".into(), (HSTATUS_VGEIN_MASK, vgein_val));
        }
    }
}

/// 静态编码掩码：用于在零 Z3 下 O(1) 过滤候选 `ResidentPath`。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticEncodingMask {
    pub width: u32,
    pub fixed_mask: u32,
    pub fixed_value: u32,
}

impl StaticEncodingMask {
    #[inline]
    pub fn matches(&self, encoding: u32, width: u32) -> bool {
        self.width == width && (encoding & self.fixed_mask) == self.fixed_value
    }
}

#[inline]
fn mask_u64(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn mask_u128(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else if width == 0 {
        0
    } else {
        (1u128 << width) - 1
    }
}

/// 从 `Exp<Sym>` 提取静态位掩码（返回 `(width, fixed_mask, fixed_value)`，全程使用 `u64` 中间值防 32 位移位溢出）。
/// 遇到无定义但有已知位宽的声明符号时，返回 `(width, 0, 0)` 以保留同 `Concat` 内其他常量位！
fn exp_encoding_mask(
    root: &Exp<Sym>,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    _depth: usize,
) -> Option<(u32, u64, u64)> {
    enum Task<'e> {
        Enter(&'e Exp<Sym>),
        FinishConcatHi(&'e Exp<Sym>),
        FinishConcatLo((u32, u64, u64)),
        FinishExtract { w: u32, lo: u32 },
        FinishZeroExtend(u32),
        LeaveSym(Sym),
    }
    let mut stack = vec![Task::Enter(root)];
    let mut results: Vec<Option<(u32, u64, u64)>> = Vec::new();
    let mut visiting: HashSet<Sym> = HashSet::new();
    let mut memo: HashMap<Sym, Option<(u32, u64, u64)>> = HashMap::new();

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(exp) => match exp {
                Exp::Bits64(bv) => {
                    let w = bv.len();
                    if w == 0 || w > 32 {
                        results.push(None);
                    } else {
                        let m = mask_u64(w);
                        results.push(Some((w, m, bv.lower_u64() & m)));
                    }
                }
                Exp::Bits(bits) => {
                    let w = bits.len() as u32;
                    if w == 0 || w > 32 {
                        results.push(None);
                    } else {
                        let mut val = 0u64;
                        for (i, &b) in bits.iter().enumerate() {
                            if b {
                                val |= 1u64 << i;
                            }
                        }
                        results.push(Some((w, mask_u64(w), val)));
                    }
                }
                Exp::Var(sym) => {
                    if let Some(&cached) = memo.get(sym) {
                        results.push(cached);
                    } else if let Some(def) = defs.get(sym) {
                        if visiting.insert(*sym) {
                            stack.push(Task::LeaveSym(*sym));
                            stack.push(Task::Enter(def));
                        } else {
                            results.push(None);
                        }
                    } else if let Some(&w) = sym_lengths.get(sym) {
                        if w > 0 && w <= 32 {
                            results.push(Some((w, 0, 0)));
                        } else {
                            results.push(None);
                        }
                    } else {
                        results.push(None);
                    }
                }
                Exp::Concat(hi, lo) => {
                    stack.push(Task::FinishConcatHi(lo));
                    stack.push(Task::Enter(hi));
                }
                Exp::Extract(hi, lo, inner) => {
                    let Some(w) = hi.checked_sub(*lo).and_then(|v| v.checked_add(1)) else {
                        results.push(None);
                        continue;
                    };
                    if w == 0 || w > 32 {
                        results.push(None);
                    } else {
                        stack.push(Task::FinishExtract { w, lo: *lo });
                        stack.push(Task::Enter(inner));
                    }
                }
                Exp::ZeroExtend(ext, inner) => {
                    stack.push(Task::FinishZeroExtend(*ext));
                    stack.push(Task::Enter(inner));
                }
                _ => results.push(None),
            },
            Task::FinishConcatHi(lo) => {
                if let Some(hi_res) = results.pop().flatten() {
                    stack.push(Task::FinishConcatLo(hi_res));
                    stack.push(Task::Enter(lo));
                } else {
                    results.push(None);
                }
            }
            Task::FinishConcatLo((hw, hm, hv)) => {
                let out = results.pop().flatten().and_then(|(lw, lm, lv)| {
                    let w = hw.checked_add(lw)?;
                    if w == 0 || w > 32 {
                        None
                    } else {
                        Some((w, (hm << lw) | lm, (hv << lw) | lv))
                    }
                });
                results.push(out);
            }
            Task::FinishExtract { w, lo } => {
                let out = match results.pop().flatten() {
                    Some((iw, im, iv)) => {
                        if lo.checked_add(w).is_some_and(|end| end <= iw) && lo < 64 {
                            let m = mask_u64(w);
                            Some((w, (im >> lo) & m, (iv >> lo) & m))
                        } else {
                            None
                        }
                    }
                    None => Some((w, 0, 0)),
                };
                results.push(out);
            }
            Task::FinishZeroExtend(ext) => {
                let out = results.pop().flatten().and_then(|(iw, im, iv)| {
                    let w = iw.checked_add(ext)?;
                    if w == 0 || w > 32 {
                        None
                    } else {
                        let ext_mask = if ext == 0 { 0 } else { mask_u64(ext) << iw };
                        Some((w, im | ext_mask, iv))
                    }
                });
                results.push(out);
            }
            Task::LeaveSym(sym) => {
                visiting.remove(&sym);
                if let Some(&res) = results.last() {
                    memo.insert(sym, res);
                }
            }
        }
    }
    results.pop().flatten()
}

/// 从 `Val<B>` 与符号定义表提取静态编码掩码（全程 `u64` 移位，安全支持 32 位整段）。
pub fn extract_static_encoding_mask<B: BV>(
    val: &Val<B>,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
) -> Option<StaticEncodingMask> {
    match val {
        Val::Bits(bv) => {
            let w = bv.len();
            if w != 16 && w != 32 {
                return None;
            }
            let m = mask_u64(w);
            Some(StaticEncodingMask { width: w, fixed_mask: m as u32, fixed_value: (bv.lower_u64() & m) as u32 })
        }
        Val::MixedBits(segments) => {
            // `MixedBits` 高位在前、低位在后。
            let mut total_w = 0u32;
            let mut fixed_mask = 0u64;
            let mut fixed_value = 0u64;
            for seg in segments {
                match seg {
                    BitsSegment::Concrete(bv) => {
                        let w = bv.len();
                        if w == 0 || total_w.checked_add(w)? > 32 {
                            return None;
                        }
                        let m = mask_u64(w);
                        fixed_mask = (fixed_mask << w) | m;
                        fixed_value = (fixed_value << w) | (bv.lower_u64() & m);
                        total_w += w;
                    }
                    BitsSegment::Symbolic(sym) => {
                        let (w, m, v) = exp_encoding_mask(&Exp::Var(*sym), defs, sym_lengths, 0)?;
                        if w == 0 || total_w.checked_add(w)? > 32 {
                            return None;
                        }
                        fixed_mask = (fixed_mask << w) | m;
                        fixed_value = (fixed_value << w) | v;
                        total_w += w;
                    }
                }
            }
            if total_w == 16 || total_w == 32 {
                Some(StaticEncodingMask {
                    width: total_w,
                    fixed_mask: fixed_mask as u32,
                    fixed_value: fixed_value as u32,
                })
            } else {
                None
            }
        }
        Val::Symbolic(sym) => {
            let (w, m, v) = exp_encoding_mask(&Exp::Var(*sym), defs, sym_lengths, 0)?;
            if w == 16 || w == 32 {
                Some(StaticEncodingMask { width: w, fixed_mask: m as u32, fixed_value: v as u32 })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// 纯具体常量求值结果：显式区分具体值、不支持表达式与未绑定符号。
#[derive(Clone, Debug, PartialEq)]
pub enum ConcreteEvalResult {
    Value(Exp<Sym>),
    Unsupported(&'static str),
    Unbound(Sym),
}

/// 显式栈迭代求值帧（彻底防深层无环 `DefineConst` / 嵌套 `Select` 链栈溢出）。
enum EvalFrame<'a> {
    Enter(&'a Exp<Sym>),
    FinishSym(Sym),
    FinishUnary(&'a Exp<Sym>),
    FinishAndB(&'a Exp<Sym>),
    FinishOrB(&'a Exp<Sym>),
    FinishIte(&'a Exp<Sym>, &'a Exp<Sym>),
    FinishBinLhs(&'a Exp<Sym>, &'a Exp<Sym>),
    FinishBinRhs(&'a Exp<Sym>, Exp<Sym>),
    FinishDistinct {
        remaining: &'a [Exp<Sym>],
        collected: Vec<Exp<Sym>>,
    },
    FinishExtract {
        hi: u32,
        lo: u32,
    },
    ExtractSlice {
        exp: &'a Exp<Sym>,
        hi: u32,
        lo: u32,
    },
    FinishSliceSym(Sym, u32, u32),
    FinishConcatSlices,
    FinishSliceOr,
    ExtractAndMask {
        lhs: &'a Exp<Sym>,
        hi: u32,
        lo: u32,
    },
    FinishSliceMaskedRuns {
        runs: Vec<(u32, u128)>,
        w: u32,
    },
    FinishSliceAnd(Exp<Sym>),
    ExtractIte {
        t: &'a Exp<Sym>,
        e: &'a Exp<Sym>,
        hi: u32,
        lo: u32,
    },
    FinishZeroExtend(u32),
    ExtractLshr {
        inner: &'a Exp<Sym>,
        hi: u32,
        lo: u32,
    },
    FinishLshrConst {
        shift_u128: u128,
        shift_w: u32,
    },
    SelectIdx {
        array: &'a Exp<Sym>,
        bit_slice: Option<(u32, u32)>,
    },
    SelectStep {
        array: &'a Exp<Sym>,
        target_idx: u128,
        target_w: u32,
        bit_slice: Option<(u32, u32)>,
        seen_syms: HashSet<Sym>,
    },
    SelectCheckStore {
        prev: &'a Exp<Sym>,
        wval: &'a Exp<Sym>,
        target_idx: u128,
        target_w: u32,
        bit_slice: Option<(u32, u32)>,
        seen_syms: HashSet<Sym>,
    },
}

/// 纯具体常量代入求值器（零 Z3、显式堆栈迭代、记忆化缓存）：
/// - 替换 `Exp::Var(sym)`（优先查具体输入绑定 `env`，再查 `DefineConst` 定义 `defs`）；
/// - 完整实现 SMT-LIB 2 位向量与布尔精确语义，以及基于具体内存镜像的数组 `Select`/`Store` 求值；
/// - 遇到浮点原语或未解释函数 `App` 时显式返回 `Unsupported`，绝不静默猜值。
pub struct ConcreteEvaluator<'a> {
    defs: &'a HashMap<Sym, Exp<Sym>>,
    env: HashMap<Sym, Exp<Sym>>,
    sym_lengths: Option<&'a HashMap<Sym, u32>>,
    partial_sym_known: HashMap<Sym, (u64, u64)>,
    memory: Option<&'a BTreeMap<u64, u8>>,
    array_val_bits: Option<&'a HashMap<Sym, u32>>,
    cache: HashMap<Sym, ConcreteEvalResult>,
    slice_cache: HashMap<(Sym, u32, u32), ConcreteEvalResult>,
    const_sym_cache: HashMap<Sym, bool>,
    visiting: HashSet<Sym>,
}

impl<'a> ConcreteEvaluator<'a> {
    pub fn new(defs: &'a HashMap<Sym, Exp<Sym>>, env: HashMap<Sym, Exp<Sym>>) -> Self {
        Self {
            defs,
            env,
            sym_lengths: None,
            partial_sym_known: HashMap::new(),
            memory: None,
            array_val_bits: None,
            cache: HashMap::new(),
            slice_cache: HashMap::new(),
            const_sym_cache: HashMap::new(),
            visiting: HashSet::new(),
        }
    }

    pub fn with_memory(
        defs: &'a HashMap<Sym, Exp<Sym>>,
        env: HashMap<Sym, Exp<Sym>>,
        memory: &'a BTreeMap<u64, u8>,
        array_val_bits: &'a HashMap<Sym, u32>,
    ) -> Self {
        Self {
            defs,
            env,
            sym_lengths: None,
            partial_sym_known: HashMap::new(),
            memory: Some(memory),
            array_val_bits: Some(array_val_bits),
            cache: HashMap::new(),
            slice_cache: HashMap::new(),
            const_sym_cache: HashMap::new(),
            visiting: HashSet::new(),
        }
    }

    /// 显式堆栈 + 记忆化判定表达式是否为零自由输入的纯常量表达式（O(V+E)，无递归）。
    fn is_const_exp(&mut self, root: &Exp<Sym>) -> bool {
        if matches!(root, Exp::Bits64(_) | Exp::Bits(_) | Exp::Bool(_) | Exp::Enum(_)) {
            return true;
        }
        enum Task<'e> {
            Enter(&'e Exp<Sym>),
            Combine(usize),
            LeaveSym(Sym),
        }
        let mut stack = vec![Task::Enter(root)];
        let mut results: Vec<bool> = Vec::new();
        let mut visiting: HashSet<Sym> = HashSet::new();
        while let Some(task) = stack.pop() {
            match task {
                Task::Enter(exp) => match exp {
                    Exp::Bits(_)
                    | Exp::Bits64(_)
                    | Exp::Bool(_)
                    | Exp::Enum(_)
                    | Exp::FPConstant(..)
                    | Exp::FPRoundingMode(_) => results.push(true),
                    Exp::Var(s) => {
                        if let Some(&cached) = self.const_sym_cache.get(s) {
                            results.push(cached);
                        } else if !visiting.insert(*s) {
                            results.push(false);
                        } else if let Some(def) = self.defs.get(s) {
                            stack.push(Task::LeaveSym(*s));
                            stack.push(Task::Enter(def));
                        } else {
                            visiting.remove(s);
                            self.const_sym_cache.insert(*s, false);
                            results.push(false);
                        }
                    }
                    Exp::Not(a)
                    | Exp::Bvnot(a)
                    | Exp::Bvneg(a)
                    | Exp::Extract(_, _, a)
                    | Exp::ZeroExtend(_, a)
                    | Exp::SignExtend(_, a)
                    | Exp::FPUnary(_, a) => stack.push(Task::Enter(a)),
                    Exp::And(a, b)
                    | Exp::Or(a, b)
                    | Exp::Eq(a, b)
                    | Exp::Neq(a, b)
                    | Exp::Bvand(a, b)
                    | Exp::Bvor(a, b)
                    | Exp::Bvxor(a, b)
                    | Exp::Bvnand(a, b)
                    | Exp::Bvnor(a, b)
                    | Exp::Bvxnor(a, b)
                    | Exp::Bvadd(a, b)
                    | Exp::Bvsub(a, b)
                    | Exp::Bvmul(a, b)
                    | Exp::Bvudiv(a, b)
                    | Exp::Bvsdiv(a, b)
                    | Exp::Bvurem(a, b)
                    | Exp::Bvsrem(a, b)
                    | Exp::Bvsmod(a, b)
                    | Exp::Bvult(a, b)
                    | Exp::Bvslt(a, b)
                    | Exp::Bvule(a, b)
                    | Exp::Bvsle(a, b)
                    | Exp::Bvuge(a, b)
                    | Exp::Bvsge(a, b)
                    | Exp::Bvugt(a, b)
                    | Exp::Bvsgt(a, b)
                    | Exp::Bvshl(a, b)
                    | Exp::Bvlshr(a, b)
                    | Exp::Bvashr(a, b)
                    | Exp::Concat(a, b)
                    | Exp::FPRoundingUnary(_, a, b)
                    | Exp::FPBinary(_, a, b) => {
                        stack.push(Task::Combine(2));
                        stack.push(Task::Enter(b));
                        stack.push(Task::Enter(a));
                    }
                    Exp::Ite(a, b, c) | Exp::FPRoundingBinary(_, a, b, c) => {
                        stack.push(Task::Combine(3));
                        stack.push(Task::Enter(c));
                        stack.push(Task::Enter(b));
                        stack.push(Task::Enter(a));
                    }
                    Exp::FPfma(a, b, c, d) => {
                        stack.push(Task::Combine(4));
                        stack.push(Task::Enter(d));
                        stack.push(Task::Enter(c));
                        stack.push(Task::Enter(b));
                        stack.push(Task::Enter(a));
                    }
                    Exp::Distinct(items) => {
                        if items.is_empty() {
                            results.push(true);
                        } else {
                            stack.push(Task::Combine(items.len()));
                            for item in items.iter().rev() {
                                stack.push(Task::Enter(item));
                            }
                        }
                    }
                    Exp::Select(..) | Exp::Store(..) | Exp::App(..) => results.push(false),
                },
                Task::Combine(n) => {
                    let mut all = true;
                    for _ in 0..n {
                        all &= results.pop().unwrap_or(false);
                    }
                    results.push(all);
                }
                Task::LeaveSym(s) => {
                    visiting.remove(&s);
                    let val = results.last().copied().unwrap_or(false);
                    self.const_sym_cache.insert(s, val);
                }
            }
        }
        results.pop().unwrap_or(false)
    }

    /// 绑定声明位宽表（供 `infer_bv_width` 推断未绑定自由符号位宽，避免跨段 Concat 退化为整值求值）。
    pub fn set_sym_lengths(&mut self, sym_lengths: &'a HashMap<Sym, u32>) {
        self.sym_lengths = Some(sym_lengths);
        self.cache.clear();
        self.slice_cache.clear();
    }

    /// 同步部分已知位域约束（供 `ExtractSlice` 在已知掩码完整覆盖目标位段时安全求值，不猜测未知位）。
    pub fn set_partial_sym_known(&mut self, partial: &HashMap<Sym, (u64, u64)>) {
        self.partial_sym_known = partial.clone();
        self.cache.clear();
        self.slice_cache.clear();
    }

    /// 绑定一个具体符号值并失效求值缓存。
    pub fn bind(&mut self, sym: Sym, val: Exp<Sym>) {
        self.env.insert(sym, val);
        self.cache.clear();
        self.slice_cache.clear();
    }

    pub fn eval_sym(&mut self, sym: Sym) -> ConcreteEvalResult {
        self.eval_exp(&Exp::Var(sym))
    }

    pub fn eval_bool(&mut self, exp: &Exp<Sym>) -> Result<bool, ConcreteEvalResult> {
        match self.eval_exp(exp) {
            ConcreteEvalResult::Value(Exp::Bool(b)) => Ok(b),
            ConcreteEvalResult::Value(_) => Err(ConcreteEvalResult::Unsupported("non_bool_guard")),
            other => Err(other),
        }
    }

    /// 显式栈迭代静态推断表达式位宽（无固定深度截断、防定义链成环，供 `Extract(Concat(hi, lo))` 按需拆分使用）。
    fn infer_bv_width(&self, root: &Exp<Sym>) -> Option<u32> {
        enum WidthTask<'e> {
            Enter(&'e Exp<Sym>),
            AddConst(u32),
            FinishAddLhs(&'e Exp<Sym>),
            FinishAddRhs(u32),
            FallbackElse(&'e Exp<Sym>),
            LeaveSym(Sym),
        }
        let mut stack: Vec<WidthTask<'_>> = vec![WidthTask::Enter(root)];
        let mut results: Vec<Option<u32>> = Vec::new();
        let mut visiting: HashSet<Sym> = HashSet::new();
        let mut memo: HashMap<Sym, Option<u32>> = HashMap::new();

        while let Some(task) = stack.pop() {
            match task {
                WidthTask::Enter(exp) => match exp {
                    Exp::Bits(bits) => results.push(Some(bits.len() as u32)),
                    Exp::Bits64(bv) => results.push(Some(bv.len())),
                    Exp::Var(sym) => {
                        if let Some(val) = self.env.get(sym) {
                            stack.push(WidthTask::Enter(val));
                        } else if let Some(&w) = self.sym_lengths.and_then(|m| m.get(sym)) {
                            results.push(Some(w));
                        } else if let Some(&cached) = memo.get(sym) {
                            results.push(cached);
                        } else if let Some(def) = self.defs.get(sym) {
                            if visiting.insert(*sym) {
                                stack.push(WidthTask::LeaveSym(*sym));
                                stack.push(WidthTask::Enter(def));
                            } else {
                                results.push(None);
                            }
                        } else {
                            results.push(None);
                        }
                    }
                    Exp::Extract(hi, lo, _) => {
                        results.push(hi.checked_sub(*lo).and_then(|d| d.checked_add(1)));
                    }
                    Exp::ZeroExtend(ext, a) | Exp::SignExtend(ext, a) => {
                        stack.push(WidthTask::AddConst(*ext));
                        stack.push(WidthTask::Enter(a));
                    }
                    Exp::Concat(a, b) => {
                        stack.push(WidthTask::FinishAddLhs(b));
                        stack.push(WidthTask::Enter(a));
                    }
                    Exp::Select(arr, _) => {
                        let mut cur = arr.as_ref();
                        let mut seen_arr: HashSet<Sym> = HashSet::new();
                        let mut found = None;
                        loop {
                            match cur {
                                Exp::Store(prev, _, _) => cur = prev,
                                Exp::Var(s) => {
                                    if !seen_arr.insert(*s) {
                                        break;
                                    }
                                    if let Some(def) = self.defs.get(s) {
                                        cur = def;
                                    } else {
                                        found = self.array_val_bits.and_then(|m| m.get(s).copied());
                                        break;
                                    }
                                }
                                _ => break,
                            }
                        }
                        results.push(found);
                    }
                    Exp::Bvnot(a)
                    | Exp::Bvneg(a)
                    | Exp::Bvand(a, _)
                    | Exp::Bvor(a, _)
                    | Exp::Bvxor(a, _)
                    | Exp::Bvnand(a, _)
                    | Exp::Bvnor(a, _)
                    | Exp::Bvxnor(a, _)
                    | Exp::Bvadd(a, _)
                    | Exp::Bvsub(a, _)
                    | Exp::Bvmul(a, _)
                    | Exp::Bvudiv(a, _)
                    | Exp::Bvsdiv(a, _)
                    | Exp::Bvurem(a, _)
                    | Exp::Bvsrem(a, _)
                    | Exp::Bvsmod(a, _)
                    | Exp::Bvshl(a, _)
                    | Exp::Bvlshr(a, _)
                    | Exp::Bvashr(a, _) => {
                        stack.push(WidthTask::Enter(a));
                    }
                    Exp::Ite(_, t, e) => {
                        stack.push(WidthTask::FallbackElse(e));
                        stack.push(WidthTask::Enter(t));
                    }
                    _ => results.push(None),
                },
                WidthTask::FallbackElse(e) => match results.pop().flatten() {
                    Some(w) => results.push(Some(w)),
                    None => stack.push(WidthTask::Enter(e)),
                },
                WidthTask::AddConst(ext) => {
                    let w = results.pop().flatten();
                    results.push(w.and_then(|v| v.checked_add(ext)));
                }
                WidthTask::FinishAddLhs(b) => {
                    if let Some(wa) = results.pop().flatten() {
                        stack.push(WidthTask::FinishAddRhs(wa));
                        stack.push(WidthTask::Enter(b));
                    } else {
                        results.push(None);
                    }
                }
                WidthTask::FinishAddRhs(wa) => {
                    let wb = results.pop().flatten();
                    results.push(wb.and_then(|b| wa.checked_add(b)));
                }
                WidthTask::LeaveSym(sym) => {
                    visiting.remove(&sym);
                    if let Some(&w) = results.last() {
                        memo.insert(sym, w);
                    }
                }
            }
        }
        results.pop().flatten()
    }

    /// 显式堆栈迭代求值，支持数千层无环 `DefineConst` 链绝不栈溢出。
    pub fn eval_exp<'b>(&mut self, root: &'b Exp<Sym>) -> ConcreteEvalResult
    where
        'a: 'b,
    {
        let mut stack: Vec<EvalFrame<'b>> = vec![EvalFrame::Enter(root)];
        let mut results: Vec<ConcreteEvalResult> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                EvalFrame::Enter(exp) => match exp {
                    Exp::Var(sym) => {
                        if let Some(val) = self.env.get(sym) {
                            results.push(ConcreteEvalResult::Value(val.clone()));
                        } else if let Some(cached) = self.cache.get(sym) {
                            results.push(cached.clone());
                        } else if !self.visiting.insert(*sym) {
                            results.push(ConcreteEvalResult::Unsupported("cyclic_define_const"));
                        } else if let Some(def) = self.defs.get(sym) {
                            stack.push(EvalFrame::FinishSym(*sym));
                            stack.push(EvalFrame::Enter(def));
                        } else {
                            self.visiting.remove(sym);
                            results.push(ConcreteEvalResult::Unbound(*sym));
                        }
                    }
                    Exp::Bits(_) | Exp::Bits64(_) | Exp::Bool(_) | Exp::Enum(_) => {
                        results.push(ConcreteEvalResult::Value(exp.clone()));
                    }
                    Exp::Extract(hi, lo, a) => {
                        if hi >= lo {
                            stack.push(EvalFrame::ExtractSlice { exp: a, hi: *hi, lo: *lo });
                        } else {
                            results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                        }
                    }
                    Exp::Not(a) | Exp::Bvnot(a) | Exp::Bvneg(a) | Exp::ZeroExtend(_, a) | Exp::SignExtend(_, a) => {
                        stack.push(EvalFrame::FinishUnary(exp));
                        stack.push(EvalFrame::Enter(a));
                    }
                    Exp::And(a, b) => {
                        stack.push(EvalFrame::FinishAndB(b));
                        stack.push(EvalFrame::Enter(a));
                    }
                    Exp::Or(a, b) => {
                        stack.push(EvalFrame::FinishOrB(b));
                        stack.push(EvalFrame::Enter(a));
                    }
                    Exp::Ite(c, t, e) => {
                        stack.push(EvalFrame::FinishIte(t, e));
                        stack.push(EvalFrame::Enter(c));
                    }
                    Exp::Eq(a, b)
                    | Exp::Neq(a, b)
                    | Exp::Bvand(a, b)
                    | Exp::Bvor(a, b)
                    | Exp::Bvxor(a, b)
                    | Exp::Bvnand(a, b)
                    | Exp::Bvnor(a, b)
                    | Exp::Bvxnor(a, b)
                    | Exp::Bvadd(a, b)
                    | Exp::Bvsub(a, b)
                    | Exp::Bvmul(a, b)
                    | Exp::Bvudiv(a, b)
                    | Exp::Bvsdiv(a, b)
                    | Exp::Bvurem(a, b)
                    | Exp::Bvsrem(a, b)
                    | Exp::Bvsmod(a, b)
                    | Exp::Bvult(a, b)
                    | Exp::Bvslt(a, b)
                    | Exp::Bvule(a, b)
                    | Exp::Bvsle(a, b)
                    | Exp::Bvuge(a, b)
                    | Exp::Bvsge(a, b)
                    | Exp::Bvugt(a, b)
                    | Exp::Bvsgt(a, b)
                    | Exp::Bvshl(a, b)
                    | Exp::Bvlshr(a, b)
                    | Exp::Bvashr(a, b)
                    | Exp::Concat(a, b) => {
                        stack.push(EvalFrame::FinishBinLhs(exp, b));
                        stack.push(EvalFrame::Enter(a));
                    }
                    Exp::Distinct(items) => {
                        if items.len() <= 1 {
                            results.push(ConcreteEvalResult::Value(Exp::Bool(true)));
                        } else {
                            stack.push(EvalFrame::FinishDistinct {
                                remaining: &items[1..],
                                collected: Vec::with_capacity(items.len()),
                            });
                            stack.push(EvalFrame::Enter(&items[0]));
                        }
                    }
                    Exp::App(..) => results.push(ConcreteEvalResult::Unsupported("uninterpreted_app")),
                    Exp::Select(arr, idx) => {
                        stack.push(EvalFrame::SelectIdx { array: arr, bit_slice: None });
                        stack.push(EvalFrame::Enter(idx));
                    }
                    Exp::Store(..) => results.push(ConcreteEvalResult::Unsupported("smt_array_op")),
                    Exp::FPConstant(..)
                    | Exp::FPRoundingMode(..)
                    | Exp::FPUnary(..)
                    | Exp::FPRoundingUnary(..)
                    | Exp::FPBinary(..)
                    | Exp::FPRoundingBinary(..)
                    | Exp::FPfma(..) => results.push(ConcreteEvalResult::Unsupported("floating_point_op")),
                },
                EvalFrame::FinishSym(sym) => {
                    let res = results.pop().expect("FinishSym 缺少求值结果");
                    self.visiting.remove(&sym);
                    self.cache.insert(sym, res.clone());
                    results.push(res);
                }
                EvalFrame::FinishUnary(exp) => {
                    let res = results.pop().expect("FinishUnary 缺少求值结果");
                    let out = match res {
                        ConcreteEvalResult::Value(va) => eval_unary_op(exp, va),
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::FinishAndB(b) => {
                    let res = results.pop().expect("FinishAndB 缺少左值结果");
                    match res {
                        ConcreteEvalResult::Value(Exp::Bool(false)) => {
                            results.push(ConcreteEvalResult::Value(Exp::Bool(false)));
                        }
                        ConcreteEvalResult::Value(Exp::Bool(true)) => {
                            stack.push(EvalFrame::Enter(b));
                        }
                        ConcreteEvalResult::Value(_) => {
                            results.push(ConcreteEvalResult::Unsupported("non_bool_and"));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishOrB(b) => {
                    let res = results.pop().expect("FinishOrB 缺少左值结果");
                    match res {
                        ConcreteEvalResult::Value(Exp::Bool(true)) => {
                            results.push(ConcreteEvalResult::Value(Exp::Bool(true)));
                        }
                        ConcreteEvalResult::Value(Exp::Bool(false)) => {
                            stack.push(EvalFrame::Enter(b));
                        }
                        ConcreteEvalResult::Value(_) => {
                            results.push(ConcreteEvalResult::Unsupported("non_bool_or"));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishIte(t, e) => {
                    let res = results.pop().expect("FinishIte 缺少条件结果");
                    match res {
                        ConcreteEvalResult::Value(Exp::Bool(true)) => stack.push(EvalFrame::Enter(t)),
                        ConcreteEvalResult::Value(Exp::Bool(false)) => stack.push(EvalFrame::Enter(e)),
                        ConcreteEvalResult::Value(_) => {
                            results.push(ConcreteEvalResult::Unsupported("non_bool_ite_cond"));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishBinLhs(exp, b) => {
                    let res = results.pop().expect("FinishBinLhs 缺少左值结果");
                    match res {
                        ConcreteEvalResult::Value(va) => {
                            stack.push(EvalFrame::FinishBinRhs(exp, va));
                            stack.push(EvalFrame::Enter(b));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishBinRhs(exp, va) => {
                    let res = results.pop().expect("FinishBinRhs 缺少右值结果");
                    let out = match res {
                        ConcreteEvalResult::Value(vb) => eval_binary_op(exp, va, vb),
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::FinishDistinct { remaining, mut collected } => {
                    let res = results.pop().expect("FinishDistinct 缺少元素结果");
                    match res {
                        ConcreteEvalResult::Value(v) => {
                            collected.push(v);
                            if let Some((next, rest)) = remaining.split_first() {
                                stack.push(EvalFrame::FinishDistinct { remaining: rest, collected });
                                stack.push(EvalFrame::Enter(next));
                            } else {
                                let mut verdict = ConcreteEvalResult::Value(Exp::Bool(true));
                                'outer: for i in 0..collected.len() {
                                    for j in (i + 1)..collected.len() {
                                        match concrete_eq(&collected[i], &collected[j]) {
                                            Some(true) => {
                                                verdict = ConcreteEvalResult::Value(Exp::Bool(false));
                                                break 'outer;
                                            }
                                            Some(false) => {}
                                            None => {
                                                verdict = ConcreteEvalResult::Unsupported("incomparable_distinct");
                                                break 'outer;
                                            }
                                        }
                                    }
                                }
                                results.push(verdict);
                            }
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishExtract { hi, lo } => {
                    let res = results.pop().expect("FinishExtract 缺少求值结果");
                    let out = match res {
                        ConcreteEvalResult::Value(va) => {
                            if let Some(bits) = exp_to_bits_vec(&va) {
                                let (hi_u, lo_u) = (hi as usize, lo as usize);
                                if lo_u > hi_u || hi_u >= bits.len() {
                                    ConcreteEvalResult::Unsupported("oob_extract")
                                } else {
                                    ConcreteEvalResult::Value(bits_vec_to_exp(bits[lo_u..=hi_u].to_vec()))
                                }
                            } else {
                                ConcreteEvalResult::Unsupported("non_bv_extract")
                            }
                        }
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::FinishSliceSym(sym, hi, lo) => {
                    let res = results.pop().expect("FinishSliceSym 缺少切片求值结果");
                    self.visiting.remove(&sym);
                    self.slice_cache.insert((sym, hi, lo), res.clone());
                    results.push(res);
                }
                EvalFrame::ExtractSlice { exp, hi, lo } => match exp {
                    Exp::Var(sym) => {
                        if !self.defs.contains_key(sym) {
                            if let Some(sym_lengths) = self.sym_lengths {
                                match sym_lengths.get(sym).copied() {
                                    Some(decl_w) if hi >= decl_w => {
                                        results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                                        continue;
                                    }
                                    None => {
                                        results.push(ConcreteEvalResult::Unsupported("unknown_extract_sym_width"));
                                        continue;
                                    }
                                    Some(_) => {}
                                }
                            }
                        }
                        if let Some(val) = self.env.get(sym) {
                            results.push(eval_unary_op(&Exp::Extract(hi, lo, Box::new(Exp::Bool(false))), val.clone()));
                        } else if let Some(cached) = self.slice_cache.get(&(*sym, hi, lo)) {
                            results.push(cached.clone());
                        } else if let Some(ConcreteEvalResult::Value(v)) = self.cache.get(sym) {
                            results.push(eval_unary_op(&Exp::Extract(hi, lo, Box::new(Exp::Bool(false))), v.clone()));
                        } else if let Some(def) = self.defs.get(sym) {
                            if !self.visiting.insert(*sym) {
                                results.push(ConcreteEvalResult::Unsupported("cyclic_define_const"));
                            } else {
                                stack.push(EvalFrame::FinishSliceSym(*sym, hi, lo));
                                stack.push(EvalFrame::ExtractSlice { exp: def, hi, lo });
                            }
                        } else {
                            if hi < 64 && lo <= hi {
                                if let Some(&(known_mask, known_val)) = self.partial_sym_known.get(sym) {
                                    let out_w = hi - lo + 1;
                                    let req_mask = mask_u64(out_w) << lo;
                                    if (known_mask & req_mask) == req_mask {
                                        let sliced = (known_val >> lo) & mask_u64(out_w);
                                        results.push(ConcreteEvalResult::Value(bits64(sliced, out_w)));
                                        continue;
                                    }
                                }
                            }
                            results.push(ConcreteEvalResult::Unbound(*sym));
                        }
                    }
                    Exp::Select(arr, idx) => {
                        stack.push(EvalFrame::SelectIdx { array: arr, bit_slice: Some((hi, lo)) });
                        stack.push(EvalFrame::Enter(idx));
                    }
                    Exp::Bvlshr(inner, shift_exp) => {
                        stack.push(EvalFrame::ExtractLshr { inner, hi, lo });
                        stack.push(EvalFrame::Enter(shift_exp));
                    }
                    Exp::Bvor(a, b) => {
                        stack.push(EvalFrame::FinishSliceOr);
                        stack.push(EvalFrame::ExtractSlice { exp: b, hi, lo });
                        stack.push(EvalFrame::ExtractSlice { exp: a, hi, lo });
                    }
                    Exp::Bvand(a, b) => {
                        if !matches!(b.as_ref(), Exp::Bits64(_) | Exp::Bits(_))
                            && self.is_const_exp(a)
                            && !self.is_const_exp(b)
                        {
                            stack.push(EvalFrame::ExtractAndMask { lhs: b, hi, lo });
                            stack.push(EvalFrame::ExtractSlice { exp: a, hi, lo });
                        } else {
                            stack.push(EvalFrame::ExtractAndMask { lhs: a, hi, lo });
                            stack.push(EvalFrame::ExtractSlice { exp: b, hi, lo });
                        }
                    }
                    Exp::Ite(c, t, e) => {
                        stack.push(EvalFrame::ExtractIte { t, e, hi, lo });
                        stack.push(EvalFrame::Enter(c));
                    }
                    Exp::Extract(ihi, ilo, inner) => {
                        if let Some(inner_w) = ihi.checked_sub(*ilo).and_then(|d| d.checked_add(1)) {
                            if hi < inner_w {
                                match self.infer_bv_width(inner) {
                                    Some(src_w) if *ihi >= src_w => {
                                        results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                                        continue;
                                    }
                                    Some(_) => {
                                        if let (Some(new_hi), Some(new_lo)) =
                                            (hi.checked_add(*ilo), lo.checked_add(*ilo))
                                        {
                                            stack.push(EvalFrame::ExtractSlice { exp: inner, hi: new_hi, lo: new_lo });
                                            continue;
                                        }
                                    }
                                    None => {
                                        stack.push(EvalFrame::FinishExtract { hi, lo });
                                        stack.push(EvalFrame::Enter(exp));
                                        continue;
                                    }
                                }
                            }
                        }
                        results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                    }
                    Exp::Concat(high, low) => {
                        if let Some(low_w) = self.infer_bv_width(low) {
                            if hi < low_w {
                                stack.push(EvalFrame::ExtractSlice { exp: low, hi, lo });
                            } else if lo >= low_w {
                                stack.push(EvalFrame::ExtractSlice { exp: high, hi: hi - low_w, lo: lo - low_w });
                            } else {
                                stack.push(EvalFrame::FinishConcatSlices);
                                stack.push(EvalFrame::ExtractSlice { exp: low, hi: low_w - 1, lo });
                                stack.push(EvalFrame::ExtractSlice { exp: high, hi: hi - low_w, lo: 0 });
                            }
                        } else {
                            stack.push(EvalFrame::FinishExtract { hi, lo });
                            stack.push(EvalFrame::Enter(exp));
                        }
                    }
                    _ => {
                        stack.push(EvalFrame::FinishExtract { hi, lo });
                        stack.push(EvalFrame::Enter(exp));
                    }
                },
                EvalFrame::FinishSliceOr => {
                    let b_res = results.pop().expect("FinishSliceOr 缺少右值结果");
                    let a_res = results.pop().expect("FinishSliceOr 缺少左值结果");
                    let out = match (a_res, b_res) {
                        (ConcreteEvalResult::Value(av), ConcreteEvalResult::Value(bv)) => {
                            eval_binary_op(&Exp::Bvor(Box::new(Exp::Bool(false)), Box::new(Exp::Bool(false))), av, bv)
                        }
                        (other @ ConcreteEvalResult::Unsupported(_), _)
                        | (other @ ConcreteEvalResult::Unbound(_), _) => other,
                        (_, other) => other,
                    };
                    results.push(out);
                }
                EvalFrame::ExtractAndMask { lhs, hi, lo } => {
                    let rhs_res = results.pop().expect("ExtractAndMask 缺少右值掩码结果");
                    match rhs_res {
                        ConcreteEvalResult::Value(rv) => {
                            if let Some((mask, w)) = exp_to_u128(&rv) {
                                if mask == 0 {
                                    results.push(ConcreteEvalResult::Value(u128_to_exp(0, w)));
                                    continue;
                                }
                                // 按实际非零掩码连续区间（跳过被清零的字节/位段）下推切片，避免读取已被部分写覆盖的缺失旧字节。
                                if w <= 128 {
                                    let mut runs: Vec<(u32, u32, u128)> = Vec::new();
                                    let mut bit = 0u32;
                                    while bit < w {
                                        if ((mask >> bit) & 1) == 0 {
                                            bit += 1;
                                            continue;
                                        }
                                        let start = bit;
                                        while bit < w && ((mask >> bit) & 1) != 0 {
                                            bit += 1;
                                        }
                                        let run_w = bit - start;
                                        let sub_mask = (mask >> start) & bv_mask(run_w);
                                        runs.push((start, bit - 1, sub_mask));
                                    }
                                    if runs.len() == 1 && runs[0].0 == 0 && runs[0].1 == w - 1 {
                                        stack.push(EvalFrame::FinishSliceAnd(rv));
                                        stack.push(EvalFrame::ExtractSlice { exp: lhs, hi, lo });
                                    } else {
                                        let finish_runs: Vec<(u32, u128)> =
                                            runs.iter().map(|&(s, _, m)| (s, m)).collect();
                                        stack.push(EvalFrame::FinishSliceMaskedRuns { runs: finish_runs, w });
                                        for &(s, e, _) in runs.iter().rev() {
                                            stack.push(EvalFrame::ExtractSlice { exp: lhs, hi: lo + e, lo: lo + s });
                                        }
                                    }
                                    continue;
                                }
                            }
                            stack.push(EvalFrame::FinishSliceAnd(rv));
                            stack.push(EvalFrame::ExtractSlice { exp: lhs, hi, lo });
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishSliceMaskedRuns { runs, w } => {
                    let mut acc = 0u128;
                    let mut err: Option<ConcreteEvalResult> = None;
                    for &(shift, sub_mask) in runs.iter().rev() {
                        let res = results.pop().expect("FinishSliceMaskedRuns 缺少分段结果");
                        match res {
                            ConcreteEvalResult::Value(v) if err.is_none() => {
                                if let Some((bits, _)) = exp_to_u128(&v) {
                                    acc |= (bits & sub_mask) << shift;
                                } else {
                                    err = Some(ConcreteEvalResult::Unsupported("wide_or_non_bv_slice_and"));
                                }
                            }
                            ConcreteEvalResult::Value(_) => {}
                            other => {
                                if err.is_none() {
                                    err = Some(other);
                                }
                            }
                        }
                    }
                    results.push(err.unwrap_or_else(|| ConcreteEvalResult::Value(u128_to_exp(acc, w))));
                }
                EvalFrame::FinishSliceAnd(rv) => {
                    let lhs_res = results.pop().expect("FinishSliceAnd 缺少左值结果");
                    let out = match lhs_res {
                        ConcreteEvalResult::Value(lv) => {
                            eval_binary_op(&Exp::Bvand(Box::new(Exp::Bool(false)), Box::new(Exp::Bool(false))), lv, rv)
                        }
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::ExtractIte { t, e, hi, lo } => {
                    let res = results.pop().expect("ExtractIte 缺少条件结果");
                    match res {
                        ConcreteEvalResult::Value(Exp::Bool(true)) => {
                            stack.push(EvalFrame::ExtractSlice { exp: t, hi, lo });
                        }
                        ConcreteEvalResult::Value(Exp::Bool(false)) => {
                            stack.push(EvalFrame::ExtractSlice { exp: e, hi, lo });
                        }
                        ConcreteEvalResult::Value(_) => {
                            results.push(ConcreteEvalResult::Unsupported("non_bool_ite_cond"));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishConcatSlices => {
                    let low_res = results.pop().expect("FinishConcatSlices 缺少低位结果");
                    let high_res = results.pop().expect("FinishConcatSlices 缺少高位结果");
                    let out = match (high_res, low_res) {
                        (ConcreteEvalResult::Value(hv), ConcreteEvalResult::Value(lv)) => {
                            eval_binary_op(&Exp::Concat(Box::new(Exp::Bool(false)), Box::new(Exp::Bool(false))), hv, lv)
                        }
                        (other @ ConcreteEvalResult::Unsupported(_), _)
                        | (other @ ConcreteEvalResult::Unbound(_), _) => other,
                        (_, other) => other,
                    };
                    results.push(out);
                }
                EvalFrame::FinishZeroExtend(ext) => {
                    let res = results.pop().expect("FinishZeroExtend 缺少求值结果");
                    let out = match res {
                        ConcreteEvalResult::Value(va) => {
                            eval_unary_op(&Exp::ZeroExtend(ext, Box::new(Exp::Bool(false))), va)
                        }
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::ExtractLshr { inner, hi, lo } => {
                    let res = results.pop().expect("ExtractLshr 缺少移位量结果");
                    match res {
                        ConcreteEvalResult::Value(shift_val) => {
                            let Some((shift_u128, shift_w)) = exp_to_u128(&shift_val) else {
                                results.push(ConcreteEvalResult::Unsupported("non_bv_lshr_shift"));
                                continue;
                            };
                            if hi >= shift_w {
                                results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                                continue;
                            }
                            let Some(out_w) = hi.checked_sub(lo).and_then(|d| d.checked_add(1)) else {
                                results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                                continue;
                            };
                            // 逻辑右移使得目标位段完全落在零填充区时，结果恒为 0，无需读取无关字节。
                            if shift_u128 >= u128::from(shift_w)
                                || u128::from(lo).saturating_add(shift_u128) >= u128::from(shift_w)
                            {
                                results.push(ConcreteEvalResult::Value(u128_to_exp(0, out_w)));
                                continue;
                            }
                            if let Ok(shift_u32) = u32::try_from(shift_u128) {
                                if let (Some(new_hi), Some(new_lo)) =
                                    (hi.checked_add(shift_u32), lo.checked_add(shift_u32))
                                {
                                    // 统一通过 ExtractSlice 下推至 Select / Concat，支持跨字及跨零填充边界。
                                    let eff_hi = new_hi.min(shift_w - 1);
                                    let zero_ext = new_hi.saturating_sub(shift_w - 1);
                                    if zero_ext > 0 {
                                        stack.push(EvalFrame::FinishZeroExtend(zero_ext));
                                    }
                                    stack.push(EvalFrame::ExtractSlice { exp: inner, hi: eff_hi, lo: new_lo });
                                    continue;
                                }
                            }
                            stack.push(EvalFrame::FinishExtract { hi, lo });
                            stack.push(EvalFrame::FinishLshrConst { shift_u128, shift_w });
                            stack.push(EvalFrame::Enter(inner));
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::FinishLshrConst { shift_u128, shift_w } => {
                    let res = results.pop().expect("FinishLshrConst 缺少左值结果");
                    let out = match res {
                        ConcreteEvalResult::Value(inner_val) => eval_binary_op(
                            &Exp::Bvlshr(Box::new(Exp::Bool(false)), Box::new(Exp::Bool(false))),
                            inner_val,
                            u128_to_exp(shift_u128, shift_w),
                        ),
                        other => other,
                    };
                    results.push(out);
                }
                EvalFrame::SelectIdx { array, bit_slice } => {
                    let res = results.pop().expect("SelectIdx 缺少索引求值结果");
                    match res {
                        ConcreteEvalResult::Value(idx_val) => {
                            if let Some((idx_u128, idx_w)) = exp_to_u128(&idx_val) {
                                stack.push(EvalFrame::SelectStep {
                                    array,
                                    target_idx: idx_u128,
                                    target_w: idx_w,
                                    bit_slice,
                                    seen_syms: HashSet::new(),
                                });
                            } else {
                                results.push(ConcreteEvalResult::Unsupported("non_bv_select_index"));
                            }
                        }
                        other => results.push(other),
                    }
                }
                EvalFrame::SelectStep { array, target_idx, target_w, bit_slice, mut seen_syms } => match array {
                    Exp::Store(prev, waddr_exp, wval_exp) => {
                        stack.push(EvalFrame::SelectCheckStore {
                            prev,
                            wval: wval_exp,
                            target_idx,
                            target_w,
                            bit_slice,
                            seen_syms,
                        });
                        stack.push(EvalFrame::Enter(waddr_exp));
                    }
                    Exp::Var(sym) => {
                        if let Some(def) = self.defs.get(sym) {
                            if !seen_syms.insert(*sym) {
                                results.push(ConcreteEvalResult::Unsupported("cyclic_array_def"));
                                continue;
                            }
                            stack.push(EvalFrame::SelectStep {
                                array: def,
                                target_idx,
                                target_w,
                                bit_slice,
                                seen_syms,
                            });
                        } else if let (Some(mem), Some(arr_bits_map)) = (self.memory, self.array_val_bits) {
                            let Some(&val_bits) = arr_bits_map.get(sym) else {
                                results.push(ConcreteEvalResult::Unsupported("undeclared_array_select"));
                                continue;
                            };
                            if !matches!(val_bits, 8 | 16 | 32 | 64) {
                                results.push(ConcreteEvalResult::Unsupported("unsupported_array_val_width"));
                                continue;
                            }
                            let Ok(target_u64) = u64::try_from(target_idx) else {
                                results.push(ConcreteEvalResult::Unsupported("array_addr_out_of_u64_range"));
                                continue;
                            };
                            let stride = u64::from(val_bits / 8);
                            let Some(byte_base) = target_u64.checked_mul(stride) else {
                                results.push(ConcreteEvalResult::Unsupported("array_addr_overflow"));
                                continue;
                            };
                            let (first_byte, last_byte) = match bit_slice {
                                Some((hi, lo)) => {
                                    if lo > hi || hi >= val_bits {
                                        results.push(ConcreteEvalResult::Unsupported("oob_extract"));
                                        continue;
                                    }
                                    (u64::from(lo / 8), u64::from(hi / 8))
                                }
                                None => (0, stride - 1),
                            };
                            let mut word = 0u64;
                            let mut missing = false;
                            let mut overflow = false;
                            for b in first_byte..=last_byte {
                                let Some(addr) = byte_base.checked_add(b) else {
                                    overflow = true;
                                    break;
                                };
                                match mem.get(&addr) {
                                    Some(&byte) => word |= u64::from(byte) << (b * 8),
                                    None => {
                                        missing = true;
                                        break;
                                    }
                                }
                            }
                            if overflow {
                                results.push(ConcreteEvalResult::Unsupported("array_addr_overflow"));
                            } else if missing {
                                results.push(ConcreteEvalResult::Unbound(*sym));
                            } else if let Some((hi, lo)) = bit_slice {
                                let out_w = hi - lo + 1;
                                let sliced = (word >> lo) & mask_u64(out_w);
                                results.push(ConcreteEvalResult::Value(bits64(sliced, out_w)));
                            } else {
                                results.push(ConcreteEvalResult::Value(bits64(word, val_bits)));
                            }
                        } else {
                            results.push(ConcreteEvalResult::Unsupported("smt_array_op"));
                        }
                    }
                    _ => results.push(ConcreteEvalResult::Unsupported("smt_array_op")),
                },
                EvalFrame::SelectCheckStore { prev, wval, target_idx, target_w, bit_slice, seen_syms } => {
                    let res = results.pop().expect("SelectCheckStore 缺少写入索引结果");
                    match res {
                        ConcreteEvalResult::Value(waddr_val) => {
                            let Some((wa_u128, wa_w)) = exp_to_u128(&waddr_val) else {
                                results.push(ConcreteEvalResult::Unsupported("non_bv_store_index"));
                                continue;
                            };
                            // 完整 128 位索引与位宽比对，绝不截断为 u64。
                            if wa_u128 == target_idx && wa_w == target_w {
                                if let Some((hi, lo)) = bit_slice {
                                    stack.push(EvalFrame::ExtractSlice { exp: wval, hi, lo });
                                } else if let Some(w) = self.infer_bv_width(wval).filter(|&w| w > 0) {
                                    stack.push(EvalFrame::ExtractSlice { exp: wval, hi: w - 1, lo: 0 });
                                } else {
                                    stack.push(EvalFrame::Enter(wval));
                                }
                            } else {
                                stack.push(EvalFrame::SelectStep {
                                    array: prev,
                                    target_idx,
                                    target_w,
                                    bit_slice,
                                    seen_syms,
                                });
                            }
                        }
                        other => results.push(other),
                    }
                }
            }
        }
        results.pop().expect("显式求值栈未产出结果")
    }
}

fn eval_unary_op(exp: &Exp<Sym>, va: Exp<Sym>) -> ConcreteEvalResult {
    match exp {
        Exp::Not(_) => match va {
            Exp::Bool(b) => ConcreteEvalResult::Value(Exp::Bool(!b)),
            _ => ConcreteEvalResult::Unsupported("non_bool_not"),
        },
        Exp::Bvnot(_) => match exp_to_u128(&va) {
            Some((x, w)) => ConcreteEvalResult::Value(u128_to_exp((!x) & bv_mask(w), w)),
            None => ConcreteEvalResult::Unsupported("wide_or_non_bv_unary"),
        },
        Exp::Bvneg(_) => match exp_to_u128(&va) {
            Some((x, w)) => ConcreteEvalResult::Value(u128_to_exp(0u128.wrapping_sub(x) & bv_mask(w), w)),
            None => ConcreteEvalResult::Unsupported("wide_or_non_bv_unary"),
        },
        Exp::Extract(hi, lo, _) => {
            let Some(bits) = exp_to_bits_vec(&va) else {
                return ConcreteEvalResult::Unsupported("non_bv_extract");
            };
            let (hi, lo) = (*hi as usize, *lo as usize);
            if lo > hi || hi >= bits.len() {
                return ConcreteEvalResult::Unsupported("oob_extract");
            }
            ConcreteEvalResult::Value(bits_vec_to_exp(bits[lo..=hi].to_vec()))
        }
        Exp::ZeroExtend(ext, _) => {
            let Some(mut bits) = exp_to_bits_vec(&va) else {
                return ConcreteEvalResult::Unsupported("non_bv_zero_extend");
            };
            bits.resize(bits.len() + (*ext as usize), false);
            ConcreteEvalResult::Value(bits_vec_to_exp(bits))
        }
        Exp::SignExtend(ext, _) => {
            let Some(mut bits) = exp_to_bits_vec(&va) else {
                return ConcreteEvalResult::Unsupported("non_bv_sign_extend");
            };
            let sign = bits.last().copied().unwrap_or(false);
            bits.resize(bits.len() + (*ext as usize), sign);
            ConcreteEvalResult::Value(bits_vec_to_exp(bits))
        }
        _ => ConcreteEvalResult::Unsupported("unhandled_unary_op"),
    }
}

fn eval_binary_op(exp: &Exp<Sym>, va: Exp<Sym>, vb: Exp<Sym>) -> ConcreteEvalResult {
    match exp {
        Exp::Eq(..) => match concrete_eq(&va, &vb) {
            Some(eq) => ConcreteEvalResult::Value(Exp::Bool(eq)),
            None => ConcreteEvalResult::Unsupported("incomparable_eq"),
        },
        Exp::Neq(..) => match concrete_eq(&va, &vb) {
            Some(eq) => ConcreteEvalResult::Value(Exp::Bool(!eq)),
            None => ConcreteEvalResult::Unsupported("incomparable_neq"),
        },
        Exp::Concat(..) => match (exp_to_bits_vec(&va), exp_to_bits_vec(&vb)) {
            (Some(hi_bits), Some(mut lo_bits)) => {
                lo_bits.extend_from_slice(&hi_bits);
                ConcreteEvalResult::Value(bits_vec_to_exp(lo_bits))
            }
            _ => ConcreteEvalResult::Unsupported("non_bv_concat"),
        },
        _ => {
            let (Some((x, wx)), Some((y, wy))) = (exp_to_u128(&va), exp_to_u128(&vb)) else {
                return ConcreteEvalResult::Unsupported("wide_or_non_bv_binary");
            };
            if wx != wy || wx == 0 {
                return ConcreteEvalResult::Unsupported("bv_width_mismatch");
            }
            let w = wx;
            match exp {
                Exp::Bvand(..) => ConcreteEvalResult::Value(u128_to_exp((x & y) & bv_mask(w), w)),
                Exp::Bvor(..) => ConcreteEvalResult::Value(u128_to_exp((x | y) & bv_mask(w), w)),
                Exp::Bvxor(..) => ConcreteEvalResult::Value(u128_to_exp((x ^ y) & bv_mask(w), w)),
                Exp::Bvnand(..) => ConcreteEvalResult::Value(u128_to_exp((!(x & y)) & bv_mask(w), w)),
                Exp::Bvnor(..) => ConcreteEvalResult::Value(u128_to_exp((!(x | y)) & bv_mask(w), w)),
                Exp::Bvxnor(..) => ConcreteEvalResult::Value(u128_to_exp((!(x ^ y)) & bv_mask(w), w)),
                Exp::Bvadd(..) => ConcreteEvalResult::Value(u128_to_exp(x.wrapping_add(y) & bv_mask(w), w)),
                Exp::Bvsub(..) => ConcreteEvalResult::Value(u128_to_exp(x.wrapping_sub(y) & bv_mask(w), w)),
                Exp::Bvmul(..) => ConcreteEvalResult::Value(u128_to_exp(x.wrapping_mul(y) & bv_mask(w), w)),
                Exp::Bvudiv(..) => {
                    let r = if y == 0 { bv_mask(w) } else { (x / y) & bv_mask(w) };
                    ConcreteEvalResult::Value(u128_to_exp(r, w))
                }
                Exp::Bvurem(..) => {
                    let r = if y == 0 { x & bv_mask(w) } else { (x % y) & bv_mask(w) };
                    ConcreteEvalResult::Value(u128_to_exp(r, w))
                }
                Exp::Bvsdiv(..) => ConcreteEvalResult::Value(u128_to_exp(bv_sdiv(x, y, w), w)),
                Exp::Bvsrem(..) => ConcreteEvalResult::Value(u128_to_exp(bv_srem(x, y, w), w)),
                Exp::Bvsmod(..) => ConcreteEvalResult::Value(u128_to_exp(bv_smod(x, y, w), w)),
                Exp::Bvult(..) => ConcreteEvalResult::Value(Exp::Bool(x < y)),
                Exp::Bvule(..) => ConcreteEvalResult::Value(Exp::Bool(x <= y)),
                Exp::Bvugt(..) => ConcreteEvalResult::Value(Exp::Bool(x > y)),
                Exp::Bvuge(..) => ConcreteEvalResult::Value(Exp::Bool(x >= y)),
                Exp::Bvslt(..) => ConcreteEvalResult::Value(Exp::Bool(bv_signed(x, w) < bv_signed(y, w))),
                Exp::Bvsle(..) => ConcreteEvalResult::Value(Exp::Bool(bv_signed(x, w) <= bv_signed(y, w))),
                Exp::Bvsgt(..) => ConcreteEvalResult::Value(Exp::Bool(bv_signed(x, w) > bv_signed(y, w))),
                Exp::Bvsge(..) => ConcreteEvalResult::Value(Exp::Bool(bv_signed(x, w) >= bv_signed(y, w))),
                Exp::Bvshl(..) => {
                    let r = if y >= u128::from(w) { 0 } else { (x << (y as u32)) & bv_mask(w) };
                    ConcreteEvalResult::Value(u128_to_exp(r, w))
                }
                Exp::Bvlshr(..) => {
                    let r = if y >= u128::from(w) { 0 } else { (x >> (y as u32)) & bv_mask(w) };
                    ConcreteEvalResult::Value(u128_to_exp(r, w))
                }
                Exp::Bvashr(..) => {
                    let s = bv_signed(x, w);
                    let r = if y >= u128::from(w) {
                        if s < 0 {
                            bv_mask(w)
                        } else {
                            0
                        }
                    } else {
                        ((s >> (y as u32)) as u128) & bv_mask(w)
                    };
                    ConcreteEvalResult::Value(u128_to_exp(r, w))
                }
                _ => ConcreteEvalResult::Unsupported("unhandled_binary_op"),
            }
        }
    }
}

#[inline]
fn bv_mask(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else if width == 0 {
        0
    } else {
        (1u128 << width) - 1
    }
}

#[inline]
fn bv_signed(val: u128, width: u32) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        val as i128
    } else {
        let shift = 128 - width;
        ((val << shift) as i128) >> shift
    }
}

fn bv_sdiv(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return if sx < 0 { 1 } else { bv_mask(w) };
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let q = ax / ay;
    if (sx < 0) ^ (sy < 0) {
        0u128.wrapping_sub(q) & bv_mask(w)
    } else {
        q & bv_mask(w)
    }
}

fn bv_srem(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return x & bv_mask(w);
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let r = ax % ay;
    if sx < 0 {
        0u128.wrapping_sub(r) & bv_mask(w)
    } else {
        r & bv_mask(w)
    }
}

fn bv_smod(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return x & bv_mask(w);
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let u = ax % ay;
    if u == 0 {
        return 0;
    }
    let res = match (sx < 0, sy < 0) {
        (false, false) => u,
        (true, false) => ay.wrapping_sub(u),
        (false, true) => u.wrapping_sub(ay),
        (true, true) => 0u128.wrapping_sub(u),
    };
    res & bv_mask(w)
}

fn exp_to_u128(exp: &Exp<Sym>) -> Option<(u128, u32)> {
    match exp {
        Exp::Bits64(bv) => Some((u128::from(bv.lower_u64()) & bv_mask(bv.len()), bv.len())),
        Exp::Bits(bits) if bits.len() <= 128 => {
            let mut val = 0u128;
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    val |= 1u128 << i;
                }
            }
            Some((val, bits.len() as u32))
        }
        _ => None,
    }
}

fn u128_to_exp(val: u128, width: u32) -> Exp<Sym> {
    if width <= 64 {
        bits64((val & bv_mask(width)) as u64, width)
    } else {
        let mut bits = Vec::with_capacity(width as usize);
        for i in 0..width {
            bits.push(((val >> i) & 1) == 1);
        }
        Exp::Bits(bits)
    }
}

fn exp_to_bits_vec(exp: &Exp<Sym>) -> Option<Vec<bool>> {
    match exp {
        Exp::Bits(bits) => Some(bits.clone()),
        Exp::Bits64(bv) => {
            let v = bv.lower_u64();
            Some((0..bv.len()).map(|i| ((v >> i) & 1) == 1).collect())
        }
        _ => None,
    }
}

fn bits_vec_to_exp(bits: Vec<bool>) -> Exp<Sym> {
    if bits.len() <= 64 {
        let mut val = 0u64;
        for (i, &b) in bits.iter().enumerate() {
            if b {
                val |= 1u64 << i;
            }
        }
        bits64(val, bits.len() as u32)
    } else {
        Exp::Bits(bits)
    }
}

fn concrete_eq(a: &Exp<Sym>, b: &Exp<Sym>) -> Option<bool> {
    match (a, b) {
        (Exp::Bool(x), Exp::Bool(y)) => Some(x == y),
        (Exp::Enum(x), Exp::Enum(y)) => Some(x == y),
        (Exp::Bits64(_) | Exp::Bits(_), Exp::Bits64(_) | Exp::Bits(_)) => {
            let ba = exp_to_bits_vec(a)?;
            let bb = exp_to_bits_vec(b)?;
            Some(ba == bb)
        }
        _ => None,
    }
}

/// 将具体机器码位段绑定到 `$encoding` 表达式中真正的自由声明符号（绝不覆盖 `defs` 中的 `DefineConst`）。
/// 返回 `Err(None)` 表示机器码与具体位段不匹配，`Err(Some(reason))` 表示位段宽度无法静态推断。
fn bind_encoding_bits<B: BV>(
    val: &Val<B>,
    encoding: u32,
    width: u32,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    array_val_bits: &HashMap<Sym, u32>,
    env: &mut HashMap<Sym, Exp<Sym>>,
    partial_enc: &mut HashMap<Sym, (u64, u64)>,
) -> Result<(), Option<&'static str>> {
    match val {
        Val::Bits(bv) => {
            if bv.len() != width || (bv.lower_u64() as u32 & (mask_u64(width) as u32)) != encoding {
                return Err(None);
            }
            Ok(())
        }
        Val::Symbolic(sym) => {
            if let Some(def) = defs.get(sym) {
                bind_exp_from_bits(
                    def,
                    u64::from(encoding),
                    width,
                    defs,
                    sym_lengths,
                    array_val_bits,
                    env,
                    partial_enc,
                )
                .map_err(|_| None)?;
            } else {
                match sym_lengths.get(sym).copied() {
                    Some(decl_w) if decl_w == width => {
                        env.insert(*sym, bits64(u64::from(encoding), width));
                    }
                    Some(_) => return Err(None),
                    None => return Err(Some("unknown_encoding_sym_width")),
                }
            }
            Ok(())
        }
        Val::MixedBits(segments) => {
            let mut shift = width;
            for seg in segments {
                let seg_w = match seg {
                    BitsSegment::Concrete(bv) => bv.len(),
                    BitsSegment::Symbolic(sym) => {
                        match exp_width(&Exp::Var(*sym), defs, sym_lengths, Some(array_val_bits)) {
                            Some(w) if w > 0 => w,
                            _ => return Err(Some("unknown_encoding_sym_width")),
                        }
                    }
                };
                if seg_w == 0 || seg_w > shift {
                    return Err(None);
                }
                shift -= seg_w;
                let slice = (u64::from(encoding) >> shift) & mask_u64(seg_w);
                match seg {
                    BitsSegment::Concrete(bv) => {
                        if (bv.lower_u64() & mask_u64(seg_w)) != slice {
                            return Err(None);
                        }
                    }
                    BitsSegment::Symbolic(sym) => {
                        if let Some(def) = defs.get(sym) {
                            bind_exp_from_bits(def, slice, seg_w, defs, sym_lengths, array_val_bits, env, partial_enc)
                                .map_err(|_| None)?;
                        } else {
                            env.insert(*sym, bits64(slice, seg_w));
                        }
                    }
                }
            }
            if shift != 0 {
                return Err(None);
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn bind_exp_from_bits(
    root: &Exp<Sym>,
    root_value: u64,
    root_width: u32,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    array_val_bits: &HashMap<Sym, u32>,
    env: &mut HashMap<Sym, Exp<Sym>>,
    partial_enc: &mut HashMap<Sym, (u64, u64)>,
) -> Result<(), bool> {
    enum Task<'e> {
        Enter(&'e Exp<Sym>, u64, u32),
        LeaveSym(Sym),
    }
    let mut stack = vec![Task::Enter(root, root_value, root_width)];
    let mut visiting: HashSet<Sym> = HashSet::new();

    while let Some(task) = stack.pop() {
        match task {
            Task::LeaveSym(sym) => {
                visiting.remove(&sym);
            }
            Task::Enter(exp, value, width) => {
                if width == 0 || width > 64 {
                    continue;
                }
                match exp {
                    Exp::Bits64(bv) => {
                        if bv.len() != width || (bv.lower_u64() & mask_u64(width)) != (value & mask_u64(width)) {
                            return Err(false);
                        }
                    }
                    Exp::Bits(bits) => {
                        if bits.len() as u32 != width {
                            return Err(false);
                        }
                        let mut expected = 0u64;
                        for (i, &b) in bits.iter().enumerate() {
                            if b {
                                expected |= 1u64 << i;
                            }
                        }
                        if expected != (value & mask_u64(width)) {
                            return Err(false);
                        }
                    }
                    Exp::Var(sym) => {
                        if let Some(def) = defs.get(sym) {
                            if visiting.insert(*sym) {
                                stack.push(Task::LeaveSym(*sym));
                                stack.push(Task::Enter(def, value, width));
                            }
                        } else {
                            if sym_lengths.get(sym).copied() != Some(width) {
                                return Err(false);
                            }
                            let bound = bits64(value & mask_u64(width), width);
                            if let Some(existing) = env.get(sym) {
                                if concrete_eq(existing, &bound) != Some(true) {
                                    return Err(false);
                                }
                            } else {
                                env.insert(*sym, bound);
                            }
                        }
                    }
                    Exp::Concat(hi, lo) => {
                        let lw = exp_width(lo, defs, sym_lengths, Some(array_val_bits));
                        let hw = exp_width(hi, defs, sym_lengths, Some(array_val_bits));
                        if let (Some(hw), Some(lw)) = (hw, lw) {
                            if hw.checked_add(lw) == Some(width) {
                                stack.push(Task::Enter(hi, value >> lw, hw));
                                stack.push(Task::Enter(lo, value & mask_u64(lw), lw));
                            }
                        }
                    }
                    Exp::Extract(hi, lo, inner) => {
                        // 拆分立即数（含嵌套 Extract 与 DefineConst 别名链，如 STORE/BRANCH/JAL）：
                        // 合并内外切片偏移，按源自由符号累计已知位并检测重叠冲突，全位齐备后立即绑定。
                        if hi.checked_sub(*lo).and_then(|d| d.checked_add(1)) == Some(width) {
                            let mut eff_lo = *lo;
                            let mut eff_hi = *hi;
                            let mut cur = inner.as_ref();
                            let mut seen = HashSet::new();
                            let mut ok_chain = true;
                            loop {
                                match cur {
                                    Exp::Var(s) => {
                                        if !seen.insert(*s) {
                                            ok_chain = false;
                                            break;
                                        }
                                        if let Some(def) = defs.get(s) {
                                            cur = def;
                                        } else {
                                            break;
                                        }
                                    }
                                    Exp::Extract(ihi, ilo, next) => {
                                        if let Some(inner_w) = ihi.checked_sub(*ilo).and_then(|d| d.checked_add(1)) {
                                            if eff_hi < inner_w {
                                                if let (Some(nhi), Some(nlo)) =
                                                    (eff_hi.checked_add(*ilo), eff_lo.checked_add(*ilo))
                                                {
                                                    eff_hi = nhi;
                                                    eff_lo = nlo;
                                                    cur = next.as_ref();
                                                    continue;
                                                }
                                            }
                                        }
                                        ok_chain = false;
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                            if ok_chain && eff_hi < 64 {
                                if let Exp::Var(sym) = cur {
                                    if !defs.contains_key(sym) {
                                        let Some(&decl_w) = sym_lengths.get(sym) else {
                                            return Err(false);
                                        };
                                        if eff_hi >= decl_w {
                                            return Err(false);
                                        }
                                        let seg_mask = mask_u64(width) << eff_lo;
                                        let seg_val = (value & mask_u64(width)) << eff_lo;
                                        let entry = partial_enc.entry(*sym).or_insert((0, 0));
                                        let overlap = entry.0 & seg_mask;
                                        if (entry.1 & overlap) != (seg_val & overlap) {
                                            return Err(false);
                                        }
                                        entry.0 |= seg_mask;
                                        entry.1 = (entry.1 & !seg_mask) | seg_val;
                                        let full_mask = mask_u64(decl_w);
                                        if decl_w > 0 && decl_w <= 64 && (entry.0 & full_mask) == full_mask {
                                            let bound = bits64(entry.1 & full_mask, decl_w);
                                            if let Some(existing) = env.get(sym) {
                                                if concrete_eq(existing, &bound) != Some(true) {
                                                    return Err(false);
                                                }
                                            } else {
                                                env.insert(*sym, bound);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

fn exp_width(
    root: &Exp<Sym>,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    array_val_bits: Option<&HashMap<Sym, u32>>,
) -> Option<u32> {
    enum Task<'e> {
        Enter(&'e Exp<Sym>),
        AddConst(u32),
        FinishAddLhs(&'e Exp<Sym>),
        FinishAddRhs(u32),
        FallbackElse(&'e Exp<Sym>),
        LeaveSym(Sym),
    }
    let mut stack = vec![Task::Enter(root)];
    let mut results: Vec<Option<u32>> = Vec::new();
    let mut visiting: HashSet<Sym> = HashSet::new();
    let mut memo: HashMap<Sym, Option<u32>> = HashMap::new();

    while let Some(task) = stack.pop() {
        match task {
            Task::Enter(exp) => match exp {
                Exp::Bits64(bv) => results.push(Some(bv.len())),
                Exp::Bits(bits) => results.push(Some(bits.len() as u32)),
                Exp::Select(arr, _) => {
                    let mut cur = arr.as_ref();
                    let mut seen_arr: HashSet<Sym> = HashSet::new();
                    let mut found = None;
                    loop {
                        match cur {
                            Exp::Store(prev, _, _) => cur = prev,
                            Exp::Var(s) => {
                                if !seen_arr.insert(*s) {
                                    break;
                                }
                                if let Some(def) = defs.get(s) {
                                    cur = def;
                                } else {
                                    found = array_val_bits.and_then(|m| m.get(s).copied());
                                    break;
                                }
                            }
                            _ => break,
                        }
                    }
                    results.push(found);
                }
                Exp::Var(sym) => {
                    if let Some(&w) = sym_lengths.get(sym) {
                        results.push(Some(w));
                    } else if let Some(&cached) = memo.get(sym) {
                        results.push(cached);
                    } else if let Some(d) = defs.get(sym) {
                        if visiting.insert(*sym) {
                            stack.push(Task::LeaveSym(*sym));
                            stack.push(Task::Enter(d));
                        } else {
                            results.push(None);
                        }
                    } else {
                        results.push(None);
                    }
                }
                Exp::Extract(hi, lo, _) => results.push(hi.checked_sub(*lo).and_then(|v| v.checked_add(1))),
                Exp::Concat(a, b) => {
                    stack.push(Task::FinishAddLhs(b));
                    stack.push(Task::Enter(a));
                }
                Exp::ZeroExtend(ext, a) | Exp::SignExtend(ext, a) => {
                    stack.push(Task::AddConst(*ext));
                    stack.push(Task::Enter(a));
                }
                Exp::Bvnot(a)
                | Exp::Bvneg(a)
                | Exp::Bvand(a, _)
                | Exp::Bvor(a, _)
                | Exp::Bvxor(a, _)
                | Exp::Bvnand(a, _)
                | Exp::Bvnor(a, _)
                | Exp::Bvxnor(a, _)
                | Exp::Bvadd(a, _)
                | Exp::Bvsub(a, _)
                | Exp::Bvmul(a, _)
                | Exp::Bvudiv(a, _)
                | Exp::Bvsdiv(a, _)
                | Exp::Bvurem(a, _)
                | Exp::Bvsrem(a, _)
                | Exp::Bvsmod(a, _)
                | Exp::Bvshl(a, _)
                | Exp::Bvlshr(a, _)
                | Exp::Bvashr(a, _) => stack.push(Task::Enter(a)),
                Exp::Ite(_, t, e) => {
                    stack.push(Task::FallbackElse(e));
                    stack.push(Task::Enter(t));
                }
                _ => results.push(None),
            },
            Task::AddConst(ext) => {
                let w = results.pop().flatten();
                results.push(w.and_then(|v| v.checked_add(ext)));
            }
            Task::FinishAddLhs(b) => {
                if let Some(wa) = results.pop().flatten() {
                    stack.push(Task::FinishAddRhs(wa));
                    stack.push(Task::Enter(b));
                } else {
                    results.push(None);
                }
            }
            Task::FinishAddRhs(wa) => {
                let wb = results.pop().flatten();
                results.push(wb.and_then(|b| wa.checked_add(b)));
            }
            Task::FallbackElse(e) => match results.pop().flatten() {
                Some(w) => results.push(Some(w)),
                None => stack.push(Task::Enter(e)),
            },
            Task::LeaveSym(sym) => {
                visiting.remove(&sym);
                if let Some(&w) = results.last() {
                    memo.insert(sym, w);
                }
            }
        }
    }
    results.pop().flatten()
}

/// 递归解包 Sail 单字段 bitfield 包装结构体（如 CSR 的 `struct { bits: bv64 }`），保持模型无关。
fn unwrap_single_field_struct<B: BV>(mut val: &Val<B>) -> &Val<B> {
    while let Val::Struct(fields) = val {
        if fields.len() == 1 {
            val = fields.values().next().unwrap();
        } else {
            break;
        }
    }
    val
}

/// 绑定后逐位段验证 `$encoding` 确实求值为实际机器码（同时覆盖 `Val::Bits`、`Val::Symbolic` 与 `Val::MixedBits`）。
fn verify_bound_encoding<B: BV>(
    enc_val: &Val<B>,
    encoding: u32,
    width: u32,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    array_val_bits: &HashMap<Sym, u32>,
    evaluator: &mut ConcreteEvaluator<'_>,
) -> Result<bool, ConcreteEvalResult> {
    match enc_val {
        Val::Bits(bv) => Ok(bv.len() == width && (bv.lower_u64() as u32 & (mask_u64(width) as u32)) == encoding),
        Val::Symbolic(enc_sym) => {
            if !defs.contains_key(enc_sym) {
                match sym_lengths.get(enc_sym).copied() {
                    Some(decl_w) if decl_w == width => {}
                    Some(_) => return Ok(false),
                    None => return Err(ConcreteEvalResult::Unsupported("unknown_encoding_sym_width")),
                }
            }
            let expected = bits64(u64::from(encoding), width);
            match evaluator.eval_sym(*enc_sym) {
                ConcreteEvalResult::Value(actual) => Ok(concrete_eq(&actual, &expected) == Some(true)),
                other => Err(other),
            }
        }
        Val::MixedBits(segments) => {
            let mut shift = width;
            for seg in segments {
                let seg_w = match seg {
                    BitsSegment::Concrete(bv) => bv.len(),
                    BitsSegment::Symbolic(sym) => {
                        match exp_width(&Exp::Var(*sym), defs, sym_lengths, Some(array_val_bits)) {
                            Some(w) if w > 0 => w,
                            _ => return Err(ConcreteEvalResult::Unsupported("unknown_encoding_sym_width")),
                        }
                    }
                };
                if seg_w == 0 || seg_w > shift {
                    return Ok(false);
                }
                shift -= seg_w;
                let expected_slice = (u64::from(encoding) >> shift) & mask_u64(seg_w);
                match seg {
                    BitsSegment::Concrete(bv) => {
                        if (bv.lower_u64() & mask_u64(seg_w)) != expected_slice {
                            return Ok(false);
                        }
                    }
                    BitsSegment::Symbolic(sym) => {
                        let expected_exp = bits64(expected_slice, seg_w);
                        match evaluator.eval_sym(*sym) {
                            ConcreteEvalResult::Value(actual) => {
                                if concrete_eq(&actual, &expected_exp) != Some(true) {
                                    return Ok(false);
                                }
                            }
                            other => return Err(other),
                        }
                    }
                }
            }
            Ok(shift == 0)
        }
        _ => Err(ConcreteEvalResult::Unsupported("unsupported_encoding_val")),
    }
}

/// 步内 `ReadMem` 的读取值：符号绑定或具体/混合位串期望校验。
#[derive(Clone)]
enum CompiledMemReadValue {
    Symbolic(Sym),
    Expected(Exp<Sym>),
}

/// 步内有序访存事件（支持写后读字节前递，对齐 `isla-lib` 样本判定语义）。
#[derive(Clone)]
enum CompiledMemEvent {
    Read {
        value: CompiledMemReadValue,
        addr_exp: Exp<Sym>,
        guard_exp: Exp<Sym>,
        bytes: u32,
    },
    Write {
        data_exp: Exp<Sym>,
        addr_exp: Exp<Sym>,
        guard_exp: Exp<Sym>,
        bytes: u32,
        /// 若为独占写（SC），保存其结果布尔符号（激活守卫 `guard_exp` 与独占结果分开核验）。
        exclusive_sym: Option<Sym>,
    },
    /// 超宽（>16 字节）或无法转换地址/数据表达式的活跃访存事件：绝不静默忽略，活跃时返回 Unsupported。
    Unsupported {
        guard_exp: Exp<Sym>,
        reason: &'static str,
    },
}

/// 迭代检查 `Exp<Sym>` 是否包含指定字面量集合中的任意常量（用于保守证明路径 PC 无关性）。
fn exp_mentions_literal(root: &Exp<Sym>, targets: &[(u64, u32)]) -> bool {
    let mut stack = vec![root];
    while let Some(exp) = stack.pop() {
        match exp {
            Exp::Bits64(_) | Exp::Bits(_) => {
                if let Some((v, w)) = exp_to_u128(exp) {
                    if targets.iter().any(|&(tv, tw)| tw == w && u128::from(tv) == v) {
                        return true;
                    }
                }
            }
            Exp::Not(a)
            | Exp::Bvnot(a)
            | Exp::Bvneg(a)
            | Exp::Extract(_, _, a)
            | Exp::ZeroExtend(_, a)
            | Exp::SignExtend(_, a)
            | Exp::FPUnary(_, a) => stack.push(a),
            Exp::Eq(a, b)
            | Exp::Neq(a, b)
            | Exp::And(a, b)
            | Exp::Or(a, b)
            | Exp::Bvand(a, b)
            | Exp::Bvor(a, b)
            | Exp::Bvxor(a, b)
            | Exp::Bvnand(a, b)
            | Exp::Bvnor(a, b)
            | Exp::Bvxnor(a, b)
            | Exp::Bvadd(a, b)
            | Exp::Bvsub(a, b)
            | Exp::Bvmul(a, b)
            | Exp::Bvudiv(a, b)
            | Exp::Bvsdiv(a, b)
            | Exp::Bvurem(a, b)
            | Exp::Bvsrem(a, b)
            | Exp::Bvsmod(a, b)
            | Exp::Bvult(a, b)
            | Exp::Bvslt(a, b)
            | Exp::Bvule(a, b)
            | Exp::Bvsle(a, b)
            | Exp::Bvuge(a, b)
            | Exp::Bvsge(a, b)
            | Exp::Bvugt(a, b)
            | Exp::Bvsgt(a, b)
            | Exp::Bvshl(a, b)
            | Exp::Bvlshr(a, b)
            | Exp::Bvashr(a, b)
            | Exp::Concat(a, b)
            | Exp::Select(a, b)
            | Exp::FPRoundingUnary(_, a, b)
            | Exp::FPBinary(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Exp::Ite(a, b, c) | Exp::Store(a, b, c) | Exp::FPRoundingBinary(_, a, b, c) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
            }
            Exp::FPfma(a, b, c, d) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
                stack.push(d);
            }
            Exp::App(_, args) | Exp::Distinct(args) => {
                for a in args {
                    stack.push(a);
                }
            }
            Exp::Var(_) | Exp::Enum(_) | Exp::Bool(_) | Exp::FPConstant(..) | Exp::FPRoundingMode(_) => {}
        }
    }
    false
}

/// 预处理后的可零 Z3 具体求值路径索引项（完全模型无关）。
/// 路径终态结局（`path.path.result`）的编译表示，用于在具体求值阶段确认当前激活结局确实为正常退休。
#[derive(Clone, Debug)]
enum CompiledOutcome {
    /// 非 union 正常退休结局（`Val::Unit` / `Val::Bool(true)`）。
    AlwaysRetire,
    /// 静态构造子结局（`Val::Ctor`），预计算 `outcome_ctor_can_retire`。
    StaticCtor { can_retire: bool },
    /// 守卫分支结局（`Val::Guarded(cond, (t, f))`）。
    Guarded(Sym, Box<CompiledOutcome>, Box<CompiledOutcome>),
    /// 符号构造子结局（`Val::SymbolicCtor(tag, choices)`），键为 32 位 `Name` ID，值为 `Option<can_retire>`。
    SymbolicCtor { tag: Sym, choices: HashMap<u32, Option<bool>> },
    /// 其他无法证实可正常退休的结局（`Val::Bool(false)`、`Val::Poison`、`Val::Symbolic(_)` 或缺符号表的 `Val::Ctor`）。
    Unknown,
}

impl CompiledOutcome {
    fn from_val<B: BV>(val: &Val<B>, shared: Option<&SharedState<B>>) -> Self {
        match val {
            Val::Unit | Val::Bool(true) => Self::AlwaysRetire,
            Val::Ctor(name, _) => {
                if let Some(sh) = shared {
                    let decoded = zencode::decode(sh.symtab.to_str(*name));
                    Self::StaticCtor {
                        can_retire: crate::isarch::isa::riscv::fuzz_support::outcome_ctor_can_retire(&decoded),
                    }
                } else {
                    Self::Unknown
                }
            }
            Val::Guarded(cond, pair) => Self::Guarded(
                *cond,
                Box::new(Self::from_val(&pair.0, shared)),
                Box::new(Self::from_val(&pair.1, shared)),
            ),
            Val::SymbolicCtor(tag, choices) => {
                let map = choices
                    .keys()
                    .map(|name| {
                        let can_retire = shared.map(|sh| {
                            let decoded = zencode::decode(sh.symtab.to_str(*name));
                            crate::isarch::isa::riscv::fuzz_support::outcome_ctor_can_retire(&decoded)
                        });
                        (name.as_u32(), can_retire)
                    })
                    .collect();
                Self::SymbolicCtor { tag: *tag, choices: map }
            }
            _ => Self::Unknown,
        }
    }

    fn is_statically_non_retiring(&self) -> bool {
        matches!(self, Self::StaticCtor { can_retire: false })
    }

    fn collect_syms(&self, out: &mut Vec<Sym>) {
        match self {
            Self::AlwaysRetire | Self::StaticCtor { .. } | Self::Unknown => {}
            Self::Guarded(cond, t, f) => {
                out.push(*cond);
                t.collect_syms(out);
                f.collect_syms(out);
            }
            Self::SymbolicCtor { tag, .. } => {
                out.push(*tag);
            }
        }
    }

    fn eval_can_retire(&self, evaluator: &mut ConcreteEvaluator<'_>) -> Result<bool, ConcreteEvalResult> {
        match self {
            Self::AlwaysRetire => Ok(true),
            Self::StaticCtor { can_retire } => Ok(*can_retire),
            Self::Guarded(cond, t, f) => match evaluator.eval_bool(&Exp::Var(*cond)) {
                Ok(true) => t.eval_can_retire(evaluator),
                Ok(false) => f.eval_can_retire(evaluator),
                Err(err) => Err(err),
            },
            Self::SymbolicCtor { tag, choices } => match evaluator.eval_sym(*tag) {
                ConcreteEvalResult::Value(val) => {
                    let Some((raw, w)) = exp_to_u128(&val) else {
                        return Err(ConcreteEvalResult::Unsupported("non_bv_symbolic_ctor_tag"));
                    };
                    if w != 32 {
                        return Err(ConcreteEvalResult::Unsupported("non_32bit_symbolic_ctor_tag"));
                    }
                    match choices.get(&(raw as u32)) {
                        Some(Some(can_retire)) => Ok(*can_retire),
                        Some(None) => Err(ConcreteEvalResult::Unsupported("unknown_outcome_ctor_symtab")),
                        None => Ok(false),
                    }
                }
                other => Err(other),
            },
            Self::Unknown => Err(ConcreteEvalResult::Unsupported("unverifiable_retire_outcome")),
        }
    }
}

#[derive(Clone)]
struct CompiledResidentPath<B: BV> {
    clause_id: String,
    signature: u64,
    /// 非 `Terminal::Normal`（含 `Terminal::ExecutionError` 与 `Terminal::SailException`）绝不匹配正常退休提交。
    is_non_normal_terminal: bool,
    /// 编译后的路径终态结局，用于在具体求值阶段确认激活结局为正常退休（`Retire_Success`）。
    result_outcome: CompiledOutcome,
    /// 保守静态证明：路径是否与具体入口 PC 无关（仅当为 true 时允许对可重定位 PC 寄存器放行不同地址）。
    pc_independent: bool,
    encoding_mask: Option<StaticEncodingMask>,
    defs: HashMap<Sym, Exp<Sym>>,
    sym_lengths: HashMap<Sym, u32>,
    sym_bools: HashSet<Sym>,
    sym_enums: HashMap<Sym, isla_lib::smt::EnumId>,
    sym_array_val_bits: HashMap<Sym, u32>,
    enum_members_by_name: HashMap<(isla_lib::smt::EnumId, String), EnumMember>,
    enum_names_by_member: HashMap<EnumMember, String>,
    asserts: Vec<Exp<Sym>>,
    pre: BTreeMap<String, Val<B>>,
    /// 仅当跟踪配置已验证（`pc_tracking_verified == true`）、寄存器名在符号表可解析、确认未列入 `untraced_registers`
    /// 且整条执行迹中未出现 `Event::ReadReg` 时，记录该寄存器为“已证明受跟踪且未读取”。
    traced_unread_regs: HashSet<String>,
    /// 路径内有序访存读写事件（支持步内写后读前递）。
    mem_events: Vec<CompiledMemEvent>,
    /// 独占写（SC）提交结果布尔符号列表，用于按参考模型实际成败绑定并防止失败 SC 点亮成功守卫。
    exclusive_write_syms: Vec<Sym>,
    /// 按规范前序（与 `PathDagModel` / `MergeHistory` 一致）排列的守卫条件。
    preorder_guards: Vec<(Option<(usize, GuardArm)>, bool, Sym)>,
}

impl<B: BV> CompiledResidentPath<B> {
    fn from_resident(path: &ResidentPath<B>, shared: Option<&SharedState<B>>, pc_tracking_verified: bool) -> Self {
        let is_non_normal_terminal = !matches!(path.path.terminal, Terminal::Normal);
        let result_outcome = CompiledOutcome::from_val(&path.path.result, shared);
        let mut defs = HashMap::new();
        let mut sym_lengths = HashMap::new();
        let mut sym_bools = HashSet::new();
        let mut sym_enums = HashMap::new();
        let mut sym_array_val_bits = HashMap::new();
        let mut asserts = Vec::new();
        let mut read_reg_ids: HashSet<isla_lib::ir::Name> = HashSet::new();
        if let Some(trace) = path.checkpoint.trace() {
            for event in trace.to_vec().into_iter().rev() {
                if let Event::ReadReg(name_id, ..) = event {
                    read_reg_ids.insert(*name_id);
                }
                if let Event::Smt(def, ..) = event {
                    match def {
                        Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::BitVec(w)) => {
                            sym_lengths.insert(*sym, *w);
                        }
                        Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::Bool) => {
                            sym_bools.insert(*sym);
                        }
                        Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::Enum(enum_id)) => {
                            sym_enums.insert(*sym, *enum_id);
                        }
                        Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::Array(_, val_ty)) => {
                            if let isla_lib::smt::smtlib::Ty::BitVec(val_bits) = val_ty.as_ref() {
                                sym_array_val_bits.insert(*sym, *val_bits);
                            }
                        }
                        Def::DefineConst(sym, exp) => {
                            defs.insert(*sym, exp.clone());
                        }
                        Def::Assert(exp) => {
                            asserts.push(exp.clone());
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut enum_members_by_name = HashMap::new();
        let mut enum_names_by_member = HashMap::new();
        if let Some(shared) = shared {
            for (&enum_name, members) in &shared.type_info.enums {
                let enum_id = isla_lib::smt::EnumId::from_name(enum_name);
                for (member_idx, &name_id) in members.iter().enumerate() {
                    let member = EnumMember { enum_id, member: member_idx };
                    let decoded = zencode::decode(shared.symtab.to_str(name_id));
                    enum_members_by_name.insert((enum_id, decoded.clone()), member);
                    enum_names_by_member.insert(member, decoded);
                }
            }
        }

        let encoding_mask =
            path.path.pre.get("$encoding").and_then(|v| extract_static_encoding_mask(v, &defs, &sym_lengths));

        let mut mem_events = Vec::new();
        let mut exclusive_write_syms = Vec::new();
        for (idx, event) in path.path.memory.iter().enumerate() {
            let guard_exp = path.path.memory_guards.get(&idx).cloned().unwrap_or(Exp::Bool(true));
            match event {
                Event::ReadMem { address, value, bytes, .. } if *bytes > 0 => {
                    if *bytes > 16 {
                        mem_events.push(CompiledMemEvent::Unsupported {
                            guard_exp,
                            reason: "unsupported_mem_read_width_gt_16",
                        });
                    } else if let Ok(addr_exp) = smt_value(address, SourceLoc::unknown()) {
                        let compiled_val = match value {
                            Val::Symbolic(sym) => Some(CompiledMemReadValue::Symbolic(*sym)),
                            other => smt_value(other, SourceLoc::unknown()).ok().map(CompiledMemReadValue::Expected),
                        };
                        if let Some(value) = compiled_val {
                            mem_events.push(CompiledMemEvent::Read { value, addr_exp, guard_exp, bytes: *bytes });
                        } else {
                            mem_events.push(CompiledMemEvent::Unsupported {
                                guard_exp,
                                reason: "unsupported_mem_read_value_expr",
                            });
                        }
                    } else {
                        mem_events.push(CompiledMemEvent::Unsupported {
                            guard_exp,
                            reason: "unsupported_mem_read_addr_expr",
                        });
                    }
                }
                Event::WriteMem { address, data, value, bytes, opts, .. } if *bytes > 0 => {
                    // 保留原始激活守卫 `guard_exp` 与独占写结果符号 `exclusive_sym`：
                    // 求值时仅对激活的独占写核验/绑定实际成败，未激活事件不产生误拒或误提交。
                    let exclusive_sym = if opts.is_exclusive() {
                        exclusive_write_syms.push(*value);
                        Some(*value)
                    } else {
                        None
                    };
                    if *bytes > 16 {
                        let eff_guard = match exclusive_sym {
                            Some(s) => Exp::And(Box::new(guard_exp), Box::new(Exp::Var(s))),
                            None => guard_exp,
                        };
                        mem_events.push(CompiledMemEvent::Unsupported {
                            guard_exp: eff_guard,
                            reason: "unsupported_mem_write_width_gt_16",
                        });
                    } else if let (Ok(addr_exp), Ok(data_exp)) =
                        (smt_value(address, SourceLoc::unknown()), smt_value(data, SourceLoc::unknown()))
                    {
                        mem_events.push(CompiledMemEvent::Write {
                            data_exp,
                            addr_exp,
                            guard_exp,
                            bytes: *bytes,
                            exclusive_sym,
                        });
                    } else {
                        let eff_guard = match exclusive_sym {
                            Some(s) => Exp::And(Box::new(guard_exp), Box::new(Exp::Var(s))),
                            None => guard_exp,
                        };
                        mem_events.push(CompiledMemEvent::Unsupported {
                            guard_exp: eff_guard,
                            reason: "unsupported_mem_write_expr",
                        });
                    }
                }
                _ => {}
            }
        }

        // 复用 path_cache::adapt_paths_to_target (path_cache.rs:2675-2795) 的保守静态 PC 无关性证明：
        // 要求调用方明确确认 `untraced_registers` 已可靠恢复（`pc_tracking_verified == true`）、
        // 实际存在的全部 PC 键（`PC` 与 `pc`）及 `nextPC` 均可被追踪、后态与写守卫均未修改、
        // checkpoint.trace 在 entry_events 之后未读/写/假设任一 PC 键或 nextPC、
        // old_next - old_pc == insn_bytes，且字面量未出现在 defs/asserts/mem_events 中。
        let pc_entries: Vec<(&str, &Val<B>)> =
            ["PC", "pc"].into_iter().filter_map(|k| path.path.pre.get(k).map(|v| (k, v))).collect();
        let pc_independent = match (pc_tracking_verified, shared, path.path.pre.get("nextPC"), encoding_mask) {
            (true, Some(shared), Some(Val::Bits(old_next)), Some(mask)) if !pc_entries.is_empty() => {
                let insn_bytes = u64::from(mask.width / 8);
                let mut pc_bits_ok = true;
                let mut shared_pc: Option<(u32, u64)> = None;
                for &(_, v) in &pc_entries {
                    if let Val::Bits(bv) = v {
                        let bw = bv.len();
                        let bval = bv.lower_u64() & mask_u64(bw);
                        if let Some((ew, ev)) = shared_pc {
                            if ew != bw || ev != bval {
                                pc_bits_ok = false;
                                break;
                            }
                        } else {
                            shared_pc = Some((bw, bval));
                        }
                    } else {
                        pc_bits_ok = false;
                        break;
                    }
                }
                if let (true, Some((w, pc_v))) = (pc_bits_ok, shared_pc) {
                    let next_v = old_next.lower_u64() & mask_u64(w);
                    let step_ok = old_next.len() == w && (next_v.wrapping_sub(pc_v) & mask_u64(w)) == insn_bytes;
                    let next_pc_id = shared.symtab.get(&zencode::encode("nextPC"));
                    let mut watched_ids = Vec::with_capacity(pc_entries.len() + 1);
                    let mut can_trace_all = next_pc_id.is_some_and(|n| {
                        watched_ids.push(n);
                        !shared.untraced_registers.contains(&n)
                    });
                    let mut post_all_unchanged =
                        path.path.post.get("nextPC").is_none_or(|v| matches!(v, Val::Bits(b) if *b == *old_next))
                            && path.path.register_write_guards.get("nextPC").is_none_or(|g| *g == Exp::Bool(false));
                    for &(pc_name, pc_val) in &pc_entries {
                        let Val::Bits(old_pc) = pc_val else {
                            can_trace_all = false;
                            break;
                        };
                        match shared.symtab.get(&zencode::encode(pc_name)) {
                            Some(pid) if !shared.untraced_registers.contains(&pid) => watched_ids.push(pid),
                            _ => {
                                can_trace_all = false;
                                break;
                            }
                        }
                        let post_ok =
                            path.path.post.get(pc_name).is_none_or(|v| matches!(v, Val::Bits(b) if *b == *old_pc))
                                && path.path.register_write_guards.get(pc_name).is_none_or(|g| *g == Exp::Bool(false));
                        if !post_ok {
                            post_all_unchanged = false;
                            break;
                        }
                    }
                    let trace_pc_untouched = if can_trace_all {
                        if let Some(trace) = path.checkpoint.trace() {
                            let events = trace.to_vec();
                            let entry_events = path.coverage.entry_events;
                            if entry_events > events.len() {
                                false
                            } else {
                                !events.iter().rev().enumerate().any(|(idx, event)| {
                                    idx >= entry_events
                                        && matches!(
                                            event,
                                            Event::ReadReg(name, ..)
                                                | Event::WriteReg(name, ..)
                                                | Event::AssumeReg(name, ..)
                                                if watched_ids.contains(name)
                                        )
                                })
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if step_ok && can_trace_all && post_all_unchanged && trace_pc_untouched {
                        let targets = [(pc_v, w), (next_v, w)];
                        let used_in_defs = defs.values().any(|e| exp_mentions_literal(e, &targets));
                        let used_in_asserts = asserts.iter().any(|e| exp_mentions_literal(e, &targets));
                        let used_in_mem = mem_events.iter().any(|ev| match ev {
                            CompiledMemEvent::Read { addr_exp, guard_exp, .. } => {
                                exp_mentions_literal(addr_exp, &targets) || exp_mentions_literal(guard_exp, &targets)
                            }
                            CompiledMemEvent::Write { addr_exp, data_exp, guard_exp, .. } => {
                                exp_mentions_literal(addr_exp, &targets)
                                    || exp_mentions_literal(data_exp, &targets)
                                    || exp_mentions_literal(guard_exp, &targets)
                            }
                            CompiledMemEvent::Unsupported { guard_exp, .. } => {
                                exp_mentions_literal(guard_exp, &targets)
                            }
                        });
                        !used_in_defs && !used_in_asserts && !used_in_mem
                    } else {
                        false
                    }
                } else {
                    false
                }
            }
            _ => false,
        };

        // 按与 PathDagModel 严格相同的显式栈前序构造守卫评估顺序。
        let n = path.records.len();
        let mut preorder_guards = Vec::with_capacity(n);
        if n > 0 {
            let mut id_to_idx = HashMap::with_capacity(n);
            for (idx, r) in path.records.iter().enumerate() {
                id_to_idx.insert(r.record_id, idx);
            }
            let mut roots = Vec::new();
            let mut children: Vec<Vec<(usize, GuardArm)>> = vec![Vec::new(); n];
            for (idx, r) in path.records.iter().enumerate() {
                match (r.parent_record, r.arm) {
                    (None, "root") => roots.push(idx),
                    (Some(pid), "then") => {
                        if let Some(&pidx) = id_to_idx.get(&pid) {
                            children[pidx].push((idx, GuardArm::Then));
                        }
                    }
                    (Some(pid), "else") => {
                        if let Some(&pidx) = id_to_idx.get(&pid) {
                            children[pidx].push((idx, GuardArm::Else));
                        }
                    }
                    _ => {}
                }
            }
            let mut stack: Vec<(usize, Option<(usize, GuardArm)>, bool)> = Vec::with_capacity(n);
            for &r in roots.iter().rev() {
                stack.push((r, None, true));
            }
            while let Some((idx, parent_coord, parent_live)) = stack.pop() {
                let rec = &path.records[idx];
                let live = parent_live && rec.outcome != RegionRecordOutcome::Dead;
                let coord = preorder_guards.len();
                preorder_guards.push((parent_coord, live, rec.condition));
                for &(cidx, arm) in children[idx].iter().rev() {
                    stack.push((cidx, Some((coord, arm)), live));
                }
            }
        }

        let mut traced_unread_regs = HashSet::new();
        if pc_tracking_verified {
            if let (Some(sh), Some(_)) = (shared, path.checkpoint.trace()) {
                for reg_name in path.path.pre.keys() {
                    if reg_name == "$encoding" || reg_name == "$instruction" {
                        continue;
                    }
                    if let Some(name_id) = sh.symtab.get(&zencode::encode(reg_name)) {
                        if !sh.untraced_registers.contains(&name_id) && !read_reg_ids.contains(&name_id) {
                            traced_unread_regs.insert(reg_name.clone());
                        }
                    }
                }
            }
        }
        Self {
            clause_id: path.clause_id.clone(),
            signature: path.signature,
            is_non_normal_terminal,
            result_outcome,
            pc_independent,
            encoding_mask,
            defs,
            sym_lengths,
            sym_bools,
            sym_enums,
            sym_array_val_bits,
            enum_members_by_name,
            enum_names_by_member,
            asserts,
            pre: path.path.pre.clone(),
            traced_unread_regs,
            mem_events,
            exclusive_write_syms,
            preorder_guards,
        }
    }

    /// 用模型无关的具体前态对当前路径求值（零 Z3）：
    /// - 执行错误终态或静态/具体编码或前态不匹配：返回 `Ok(None)`；
    /// - 路径缺少 `$encoding`、存在不支持表达式或未绑定符号：返回 `Err(ConcreteEvalResult)` 供显式记录；
    /// - 路径断言全部为 `true` 且所有激活 live 守卫求值为具体布尔：返回 `Ok(Some(DagClassKey))`。
    fn evaluate_step(&self, step: &ConcreteStepInput<'_>) -> Result<Option<DagClassKey>, ConcreteEvalResult> {
        if self.is_non_normal_terminal || self.result_outcome.is_statically_non_retiring() {
            return Ok(None);
        }
        let Some(enc_val) = self.pre.get("$encoding") else {
            return Err(ConcreteEvalResult::Unsupported("missing_encoding_prestate"));
        };
        let mut env = HashMap::new();
        let mut partial_sym_known: HashMap<Sym, (u64, u64)> = HashMap::new();
        let mut partial_sym_expected_widths: HashMap<Sym, u32> = HashMap::new();
        match bind_encoding_bits(
            enc_val,
            step.encoding,
            step.width,
            &self.defs,
            &self.sym_lengths,
            &self.sym_array_val_bits,
            &mut env,
            &mut partial_sym_known,
        ) {
            Ok(()) => {}
            Err(None) => return Ok(None),
            Err(Some(reason)) => return Err(ConcreteEvalResult::Unsupported(reason)),
        }

        // 绑定并校验全部顶层前态寄存器（支持 Sail 单字段 bitfield 结构体、已证明 PC 无关重定位、共享符号冲突、派生定义、Val::Guarded 与部分已知位域校验）。
        let mut derived_pre_checks: Vec<(Sym, Exp<Sym>)> = Vec::new();
        let mut derived_enum_checks: Vec<(Sym, String)> = Vec::new();
        let mut guarded_pre_checks: Vec<(&Val<B>, &ConcreteInputVal)> = Vec::new();
        // 异常失效 CSR 对应的自由符号集合：禁止 propagate_free_equalities 通过路径断言反向绑定。
        let mut forbidden_free_syms: HashSet<Sym> = HashSet::new();
        // 异常失效 CSR 直接引用的自由符号：若同时被其他真实观测寄存器绑定，等价于断言未知 CSR 等于该寄存器值，须报 Unsupported。
        let mut unknown_direct_syms: Vec<Sym> = Vec::new();
        // 所有出现在未知/未观测/PartialBits 未观测位上的自由符号集合：
        // 无论跨寄存器还是同寄存器不同位段（如 `MixedBits([s, s])`），重复出现即引入未经观测证实的等值约束，一律拒绝。
        let mut unknown_sym_seen: HashSet<Sym> = HashSet::new();
        let mut partial_unknown_masks: HashMap<Sym, u64> = HashMap::new();
        // 独占写（SC）自由结果符号及其纯别名链末端禁止由路径断言反向盲猜；
        // 复合定义（如未激活分支的 `Not(g)`）不阻断独立可由已观测输入推导的守卫缩写 `g`。
        for &sc_sym in &self.exclusive_write_syms {
            forbidden_free_syms.insert(sc_sym);
            let mut cur = sc_sym;
            let mut seen = HashSet::new();
            while seen.insert(cur) {
                match self.defs.get(&cur) {
                    None => {
                        forbidden_free_syms.insert(cur);
                        break;
                    }
                    Some(Exp::Var(next)) => cur = *next,
                    Some(_) => break,
                }
            }
        }
        let record_partial_sym = |sym: Sym,
                                  seg_mask: u64,
                                  seg_val: u64,
                                  partial_sym_known: &mut HashMap<Sym, (u64, u64)>,
                                  env: &mut HashMap<Sym, Exp<Sym>>,
                                  defs: &HashMap<Sym, Exp<Sym>>,
                                  sym_lengths: &HashMap<Sym, u32>|
         -> bool {
            if seg_mask == 0 {
                return true;
            }
            let entry = partial_sym_known.entry(sym).or_insert((0, 0));
            let overlap = entry.0 & seg_mask;
            if (entry.1 & overlap) != (seg_val & overlap) {
                return false;
            }
            entry.0 |= seg_mask;
            entry.1 = (entry.1 & !seg_mask) | (seg_val & seg_mask);
            if let Some(&w) = sym_lengths.get(&sym) {
                let full_mask = mask_u64(w);
                if w > 0 && w <= 64 && (entry.0 & full_mask) == full_mask && !defs.contains_key(&sym) {
                    let bound = bits64(entry.1 & full_mask, w);
                    if let Some(existing) = env.get(&sym) {
                        if concrete_eq(existing, &bound) != Some(true) {
                            return false;
                        }
                    } else {
                        env.insert(sym, bound);
                    }
                }
            }
            true
        };
        for (name, val) in &self.pre {
            if name == "$encoding" || name == "$instruction" {
                continue;
            }
            static UNKNOWN_INPUT_VAL: ConcreteInputVal = ConcreteInputVal::Unknown;
            let Some(observed) = step.registers.get(name) else {
                // 未观测寄存器前态区分模型固定配置与动态架构输入：
                // - 固定模型配置参数（`pc_reset_address`/`mvendorid`/`marchid`/`mimpid`/`mhartid`/`mconfigptr`/`plat_*` 等）
                //   或真实路径缓存中本路径完全未读取的纯具体初态寄存器，允许以静态配置放行；
                // - 其余动态架构输入与显式 `Unknown` 同样严格校验。
                let leaf_unobs = self.peel_const_guarded(unwrap_single_field_struct(val));
                let mut deps = HashSet::new();
                self.collect_free_deps_from_val(leaf_unobs, &mut deps);
                forbidden_free_syms.extend(deps.iter().copied());
                let is_static_config_reg = matches!(
                    name.as_str(),
                    "pc_reset_address" | "mvendorid" | "marchid" | "mimpid" | "mhartid" | "mconfigptr" | "verbosity"
                ) || name.starts_with("plat_")
                    || name.starts_with("sys_")
                    || name.starts_with("rvfi_")
                    || name.starts_with("htif_");
                let is_unread_in_trace = self.traced_unread_regs.contains(name);
                if is_unread_in_trace && !matches!(leaf_unobs, Val::Poison) {
                    // 已静态证明受跟踪且本路径完全未读取的未观测寄存器（如全局初态约束中的 vtype/vl/mstatus/misa）：
                    // 其自由符号仍已纳入 forbidden_free_syms（禁止反向推断），仅跳过非 Poison 前态校验。
                    continue;
                }
                let is_pure_concrete = deps.is_empty()
                    && !matches!(leaf_unobs, Val::Poison | Val::Symbolic(_) | Val::MixedBits(_) | Val::Guarded(..));
                if is_pure_concrete && is_static_config_reg {
                    continue;
                }
                match leaf_unobs {
                    Val::Poison => return Ok(None),
                    Val::Unit => {}
                    Val::Guarded(..) => guarded_pre_checks.push((leaf_unobs, &UNKNOWN_INPUT_VAL)),
                    Val::Symbolic(sym) => {
                        if self.defs.contains_key(sym) || !unknown_sym_seen.insert(*sym) {
                            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                        }
                        unknown_direct_syms.push(*sym);
                    }
                    Val::MixedBits(segments) => {
                        for seg in segments {
                            match seg {
                                BitsSegment::Concrete(_) => {
                                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                }
                                BitsSegment::Symbolic(sym) => {
                                    if self.defs.contains_key(sym) || !unknown_sym_seen.insert(*sym) {
                                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                    }
                                    unknown_direct_syms.push(*sym);
                                }
                            }
                        }
                    }
                    _ => return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr")),
                }
                continue;
            };
            let leaf_val = self.peel_const_guarded(unwrap_single_field_struct(val));
            // 对未知（异常失效）或部分已知的寄存器前态，先剥离静态恒真/恒假 Guarded 分支，
            // 再递归收集有效候选分支及其 DefineConst 依赖链上的自由符号，避免未激活死分支阻断独立守卫缩写。
            if matches!(observed, ConcreteInputVal::Unknown | ConcreteInputVal::PartialBits { .. }) {
                self.collect_free_deps_from_val(leaf_val, &mut forbidden_free_syms);
            }
            if matches!(observed, ConcreteInputVal::Unknown)
                && self.traced_unread_regs.contains(name)
                && !matches!(leaf_val, Val::Poison)
            {
                // 异常入口失效的显式 Unknown 寄存器若已证明受跟踪且本路径完全未读取，
                // 其自由符号仍已纳入 forbidden_free_syms，跳过非 Poison 前态校验，允许无关指令正常重放。
                continue;
            }
            match (leaf_val, observed) {
                (Val::Bits(expected_bv), ConcreteInputVal::Bits { value, width }) => {
                    let w = expected_bv.len();
                    if w != *width {
                        return Ok(None);
                    }
                    if self.pc_independent && step.relocatable_regs.contains(name) {
                        // 仅当路径已被静态证明 PC 无关时，允许同位宽可重定位 PC 寄存器在不同地址执行。
                    } else if (expected_bv.lower_u64() & mask_u64(w)) != (*value & mask_u64(w)) {
                        return Ok(None);
                    }
                }
                (Val::Bits(expected_bv), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                    let w = expected_bv.len();
                    if w != *width {
                        return Ok(None);
                    }
                    let full_mask = mask_u64(w);
                    let mask = *known_mask & full_mask;
                    if (expected_bv.lower_u64() & mask) != (*value & mask) {
                        return Ok(None);
                    }
                    // 未观测位上存在具体常量约束：无法证实运行态高位与常量一致，保守拒绝。
                    if (full_mask & !mask) != 0 {
                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                    }
                }
                (Val::Symbolic(sym), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                    let w = if self.defs.contains_key(sym) {
                        if let Some(def_w) =
                            exp_width(&Exp::Var(*sym), &self.defs, &self.sym_lengths, Some(&self.sym_array_val_bits))
                        {
                            if def_w != *width {
                                return Ok(None);
                            }
                            def_w
                        } else {
                            *width
                        }
                    } else {
                        let Some(&decl_w) = self.sym_lengths.get(sym) else {
                            return Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"));
                        };
                        if decl_w != *width {
                            return Ok(None);
                        }
                        decl_w
                    };
                    partial_sym_expected_widths.insert(*sym, w);
                    let full_mask = mask_u64(w);
                    let unk_mask = full_mask & !*known_mask;
                    // 若 PartialBits 存在未观测位且符号为 DefineConst（含纯常量定义），拒绝用缓存常量补全未知位。
                    if unk_mask != 0 && self.defs.contains_key(sym) {
                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                    }
                    if unk_mask != 0 && !unknown_sym_seen.insert(*sym) {
                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                    }
                    self.record_partial_unknown_sym(
                        *sym,
                        *known_mask,
                        *width,
                        &mut unknown_direct_syms,
                        &mut partial_unknown_masks,
                    );
                    if !record_partial_sym(
                        *sym,
                        *known_mask,
                        *value,
                        &mut partial_sym_known,
                        &mut env,
                        &self.defs,
                        &self.sym_lengths,
                    ) {
                        return Ok(None);
                    }
                }
                (Val::MixedBits(segments), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                    let mut seg_widths = Vec::with_capacity(segments.len());
                    let mut total_w = 0u32;
                    for seg in segments {
                        let seg_w = match seg {
                            BitsSegment::Concrete(bv) => bv.len(),
                            BitsSegment::Symbolic(sym) => {
                                match exp_width(
                                    &Exp::Var(*sym),
                                    &self.defs,
                                    &self.sym_lengths,
                                    Some(&self.sym_array_val_bits),
                                ) {
                                    Some(w) => w,
                                    None => {
                                        return Err(ConcreteEvalResult::Unsupported("unknown_mixedbits_reg_sym_width"));
                                    }
                                }
                            }
                        };
                        seg_widths.push(seg_w);
                        total_w = total_w.saturating_add(seg_w);
                    }
                    if total_w == 0 || total_w != *width {
                        return Ok(None);
                    }
                    let mut shift = total_w;
                    for (seg, seg_w) in segments.iter().zip(seg_widths.into_iter()) {
                        if seg_w == 0 || seg_w > shift {
                            return Ok(None);
                        }
                        shift -= seg_w;
                        let seg_mask = if shift >= 64 { 0 } else { (*known_mask >> shift) & mask_u64(seg_w) };
                        let seg_full = mask_u64(seg_w);
                        let seg_unk = seg_full & !seg_mask;
                        if let BitsSegment::Symbolic(sym) = seg {
                            if seg_unk != 0 && (self.defs.contains_key(sym) || !unknown_sym_seen.insert(*sym)) {
                                return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                            }
                            self.record_partial_unknown_sym(
                                *sym,
                                seg_mask,
                                seg_w,
                                &mut unknown_direct_syms,
                                &mut partial_unknown_masks,
                            );
                        }
                        let seg_val = if shift >= 64 { 0 } else { (*value >> shift) & mask_u64(seg_w) };
                        match seg {
                            BitsSegment::Concrete(bv) => {
                                if (bv.lower_u64() & seg_mask) != (seg_val & seg_mask) {
                                    return Ok(None);
                                }
                                if seg_unk != 0 {
                                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                }
                            }
                            BitsSegment::Symbolic(sym) => {
                                if seg_mask == 0 {
                                    continue;
                                }
                                if !record_partial_sym(
                                    *sym,
                                    seg_mask,
                                    seg_val,
                                    &mut partial_sym_known,
                                    &mut env,
                                    &self.defs,
                                    &self.sym_lengths,
                                ) {
                                    return Ok(None);
                                }
                            }
                        }
                    }
                }
                (Val::Enum(expected_enum), ConcreteInputVal::EnumName(obs_name)) => {
                    let Some(exp_name) = self.enum_names_by_member.get(expected_enum) else {
                        return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                    };
                    if exp_name != obs_name {
                        return Ok(None);
                    }
                }
                (Val::Symbolic(sym), ConcreteInputVal::Bits { value, width }) => {
                    if self.defs.contains_key(sym) {
                        let bound = bits64(*value & mask_u64(*width), *width);
                        derived_pre_checks.push((*sym, bound));
                    } else {
                        let Some(&w) = self.sym_lengths.get(sym) else {
                            return Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"));
                        };
                        if w != *width {
                            return Ok(None);
                        }
                        let bound = bits64(*value & mask_u64(w), w);
                        if let Some(existing) = env.get(sym) {
                            if concrete_eq(existing, &bound) != Some(true) {
                                return Ok(None);
                            }
                        } else {
                            env.insert(*sym, bound);
                        }
                    }
                }
                (Val::Symbolic(sym), ConcreteInputVal::EnumName(obs_name)) => {
                    if self.defs.contains_key(sym) {
                        // 派生枚举符号不在 sym_enums 声明表中，单独记录并在求值后按枚举名核对。
                        derived_enum_checks.push((*sym, obs_name.clone()));
                    } else if let Some(&enum_id) = self.sym_enums.get(sym) {
                        if let Some(&member) = self.enum_members_by_name.get(&(enum_id, obs_name.clone())) {
                            let bound = Exp::Enum(member);
                            if let Some(existing) = env.get(sym) {
                                if concrete_eq(existing, &bound) != Some(true) {
                                    return Ok(None);
                                }
                            } else {
                                env.insert(*sym, bound);
                            }
                        } else {
                            return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                        }
                    } else {
                        return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                    }
                }
                (Val::MixedBits(segments), ConcreteInputVal::Bits { value, width }) => {
                    // 按 MSB-to-LSB 校验所有混凝土位段并绑定符号位段（含 DefineConst 派生位段宽度推断与核对）。
                    let mut seg_widths = Vec::with_capacity(segments.len());
                    let mut total_w = 0u32;
                    for seg in segments {
                        let seg_w = match seg {
                            BitsSegment::Concrete(bv) => bv.len(),
                            BitsSegment::Symbolic(sym) => {
                                match exp_width(
                                    &Exp::Var(*sym),
                                    &self.defs,
                                    &self.sym_lengths,
                                    Some(&self.sym_array_val_bits),
                                ) {
                                    Some(w) => w,
                                    None => {
                                        return Err(ConcreteEvalResult::Unsupported("unknown_mixedbits_reg_sym_width"));
                                    }
                                }
                            }
                        };
                        seg_widths.push(seg_w);
                        total_w = total_w.saturating_add(seg_w);
                    }
                    if total_w == 0 || total_w != *width {
                        return Ok(None);
                    }
                    let mut shift = total_w;
                    for (seg, seg_w) in segments.iter().zip(seg_widths.into_iter()) {
                        if seg_w == 0 || seg_w > shift {
                            return Ok(None);
                        }
                        shift -= seg_w;
                        let slice = if shift >= 64 { 0 } else { (*value >> shift) & mask_u64(seg_w) };
                        match seg {
                            BitsSegment::Concrete(bv) => {
                                if (bv.lower_u64() & mask_u64(seg_w)) != slice {
                                    return Ok(None);
                                }
                            }
                            BitsSegment::Symbolic(sym) => {
                                let bound = bits64(slice, seg_w);
                                if self.defs.contains_key(sym) {
                                    derived_pre_checks.push((*sym, bound));
                                } else if let Some(existing) = env.get(sym) {
                                    if concrete_eq(existing, &bound) != Some(true) {
                                        return Ok(None);
                                    }
                                } else {
                                    env.insert(*sym, bound);
                                }
                            }
                        }
                    }
                }
                (Val::Guarded(..), obs) => {
                    guarded_pre_checks.push((leaf_val, obs));
                }
                (Val::Symbolic(sym), ConcreteInputVal::Unknown) => {
                    if self.defs.contains_key(sym) || env.contains_key(sym) || !unknown_sym_seen.insert(*sym) {
                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                    }
                    forbidden_free_syms.insert(*sym);
                    unknown_direct_syms.push(*sym);
                }
                (Val::MixedBits(segments), ConcreteInputVal::Unknown) => {
                    for seg in segments {
                        match seg {
                            BitsSegment::Concrete(_) => {
                                return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                            }
                            BitsSegment::Symbolic(sym) => {
                                if self.defs.contains_key(sym)
                                    || env.contains_key(sym)
                                    || !unknown_sym_seen.insert(*sym)
                                {
                                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                }
                                forbidden_free_syms.insert(*sym);
                                unknown_direct_syms.push(*sym);
                            }
                        }
                    }
                }
                (
                    Val::Bits(_) | Val::Enum(_) | Val::Vector(_) | Val::OverlayVector(_) | Val::VectorPrefix { .. },
                    ConcreteInputVal::Unknown,
                ) => {
                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                }
                (Val::Poison, _) => return Ok(None),
                (Val::Unit, _) => {}
                _ => return Err(ConcreteEvalResult::Unsupported("unsupported_register_prestate_val")),
            }
        }

        if unknown_direct_syms.iter().any(|s| {
            env.contains_key(s)
                || partial_sym_known.get(s).is_some_and(|&(m, _)| m != 0)
                || self.sym_array_val_bits.contains_key(s)
        }) || partial_unknown_masks.iter().any(|(s, &unk_mask)| {
            unk_mask != 0
                && (env.contains_key(s)
                    || partial_sym_known.get(s).is_some_and(|&(m, _)| (m & unk_mask) != 0)
                    || self.sym_array_val_bits.contains_key(s))
        }) {
            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
        }

        let mut evaluator = ConcreteEvaluator::with_memory(&self.defs, env, step.memory, &self.sym_array_val_bits);
        evaluator.set_sym_lengths(&self.sym_lengths);
        evaluator.set_partial_sym_known(&partial_sym_known);

        // 先收集访存读取符号并与异常失效 CSR 符号合并，禁止自由等式传播反向猜测这些符号。
        for ev in &self.mem_events {
            if let CompiledMemEvent::Read { value: CompiledMemReadValue::Symbolic(val_sym), .. } = ev {
                forbidden_free_syms.insert(*val_sym);
            }
        }
        self.propagate_free_equalities(&mut evaluator, &forbidden_free_syms);

        // 在派生前态校验、编码校验及访存事件之前，先解析已可求值的 `Val::Guarded` 寄存器前态，
        // 复用与普通前态一致的自由符号/枚举/MixedBits 绑定与冲突校验；若守卫依赖步内 ReadMem 则延迟到访存后解析。
        if !self.resolve_guarded_pre_checks(
            &mut guarded_pre_checks,
            &mut evaluator,
            &mut forbidden_free_syms,
            &mut unknown_direct_syms,
            &mut unknown_sym_seen,
            &mut partial_unknown_masks,
            &mut derived_pre_checks,
            &mut derived_enum_checks,
            &mut partial_sym_known,
            true,
        )? {
            return Ok(None);
        }

        // 校验派生寄存器前态（位向量与枚举）；若依赖尚未执行的 ReadMem 或待收敛守卫前态，则延迟到访存后复核。
        let can_defer_derived = !self.mem_events.is_empty() || !guarded_pre_checks.is_empty();
        let mut deferred_derived_pre = Vec::new();
        for (sym, expected) in derived_pre_checks.drain(..) {
            match evaluator.eval_sym(sym) {
                ConcreteEvalResult::Value(actual) => {
                    if concrete_eq(&actual, &expected) != Some(true) {
                        return Ok(None);
                    }
                }
                ConcreteEvalResult::Unbound(_) if can_defer_derived => {
                    deferred_derived_pre.push((sym, expected));
                }
                other => return Err(other),
            }
        }
        derived_pre_checks = deferred_derived_pre;
        let mut deferred_derived_enum = Vec::new();
        for (sym, obs_name) in derived_enum_checks.drain(..) {
            match evaluator.eval_sym(sym) {
                ConcreteEvalResult::Value(Exp::Enum(actual_member)) => {
                    let Some(actual_name) = self.enum_names_by_member.get(&actual_member) else {
                        return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                    };
                    if actual_name != &obs_name {
                        return Ok(None);
                    }
                }
                ConcreteEvalResult::Value(_) => return Err(ConcreteEvalResult::Unsupported("non_enum_derived_pre")),
                ConcreteEvalResult::Unbound(_) if can_defer_derived => {
                    deferred_derived_enum.push((sym, obs_name));
                }
                other => return Err(other),
            }
        }
        derived_enum_checks = deferred_derived_enum;

        // 验证绑定后的完整 `$encoding`（涵盖 Val::Symbolic 与 Val::MixedBits 所有位段）确实等于实际机器码。
        match verify_bound_encoding(
            enc_val,
            step.encoding,
            step.width,
            &self.defs,
            &self.sym_lengths,
            &self.sym_array_val_bits,
            &mut evaluator,
        ) {
            Ok(true) => {}
            Ok(false) => return Ok(None),
            Err(err) => return Err(err),
        }

        // 按顺序执行步内访存事件（支持写后读字节前递，独占写按各自激活守卫与参考模型实际成败核验/绑定）。
        let mut local_writes: BTreeMap<u64, u8> = BTreeMap::new();
        let mut active_exclusive_count = 0usize;
        let mut active_exclusive_committed_count = 0usize;
        for ev in &self.mem_events {
            match ev {
                CompiledMemEvent::Write { data_exp, addr_exp, guard_exp, bytes, exclusive_sym } => {
                    match evaluator.eval_bool(guard_exp) {
                        Ok(false) => continue,
                        Ok(true) => {}
                        Err(err) => return Err(err),
                    }
                    if let Some(sc_sym) = *exclusive_sym {
                        active_exclusive_count += 1;
                        if active_exclusive_count > 1 {
                            // 单条 SC 指令无论成功或失败均至多对应一次独占写事件，拒绝双激活路径。
                            return Ok(None);
                        }
                        let Some(succeeded) = step.exclusive_write_succeeded else {
                            return Err(ConcreteEvalResult::Unsupported("unknown_exclusive_write_outcome"));
                        };
                        // 沿纯 `DefineConst(a, Var(b))` 别名链找到末端自由符号（如 `sc_ok = Var(b)`），
                        // 允许由参考模型实际成败绑定并保留冲突校验；复杂定义则直接求值比对。
                        let mut cur = sc_sym;
                        let mut seen = HashSet::new();
                        let mut leaf_free: Option<Sym> = None;
                        while seen.insert(cur) {
                            match self.defs.get(&cur) {
                                None => {
                                    leaf_free = Some(cur);
                                    break;
                                }
                                Some(Exp::Var(next)) => cur = *next,
                                Some(_) => break,
                            }
                        }
                        if let Some(leaf) = leaf_free {
                            if !self.sym_bools.contains(&leaf) {
                                return Err(ConcreteEvalResult::Unsupported("non_bool_exclusive_write_sym"));
                            }
                            let expected_bool = Exp::Bool(succeeded);
                            if let Some(existing) = evaluator.env.get(&leaf) {
                                if concrete_eq(existing, &expected_bool) != Some(true) {
                                    return Ok(None);
                                }
                            } else {
                                evaluator.bind(leaf, expected_bool);
                                self.propagate_free_equalities(&mut evaluator, &forbidden_free_syms);
                            }
                        } else {
                            match evaluator.eval_bool(&Exp::Var(sc_sym)) {
                                Ok(actual) if actual == succeeded => {}
                                Ok(_) => return Ok(None),
                                Err(err) => return Err(err),
                            }
                        }
                        if !succeeded {
                            // 独占写失败：不执行字节前递。
                            continue;
                        }
                        active_exclusive_committed_count += 1;
                        if active_exclusive_committed_count > 1 {
                            // 单条 SC 在参考模型上至多提交一次独占写，拒绝重复激活独占写事件的路径。
                            return Ok(None);
                        }
                    }
                    let addr_val = match evaluator.eval_exp(addr_exp) {
                        ConcreteEvalResult::Value(v) => v,
                        other => return Err(other),
                    };
                    let data_val = match evaluator.eval_exp(data_exp) {
                        ConcreteEvalResult::Value(v) => v,
                        other => return Err(other),
                    };
                    let (Some((addr_u128, _)), Some((data_u128, data_w))) =
                        (exp_to_u128(&addr_val), exp_to_u128(&data_val))
                    else {
                        return Err(ConcreteEvalResult::Unsupported("non_bv_mem_write"));
                    };
                    let Ok(base) = u64::try_from(addr_u128) else {
                        return Err(ConcreteEvalResult::Unsupported("mem_write_addr_out_of_u64_range"));
                    };
                    if data_w < *bytes * 8 {
                        return Err(ConcreteEvalResult::Unsupported("narrow_mem_write_data"));
                    }
                    if exclusive_sym.is_some() {
                        // 参考模型报告 SC 成功时，核验实际提交的写入宽度、数据与地址与路径激活独占写一致。
                        if let Some((obs_addr, obs_data, obs_bytes)) = step.exclusive_write_commit {
                            let mask = if *bytes >= 16 { u128::MAX } else { (1u128 << (*bytes * 8)) - 1 };
                            if *bytes != obs_bytes || base != obs_addr || (data_u128 & mask) != (obs_data & mask) {
                                return Ok(None);
                            }
                        }
                    }
                    for b in 0..*bytes {
                        let Some(byte_addr) = base.checked_add(u64::from(b)) else {
                            return Err(ConcreteEvalResult::Unsupported("mem_write_addr_overflow"));
                        };
                        local_writes.insert(byte_addr, ((data_u128 >> (b * 8)) & 0xff) as u8);
                    }
                }
                CompiledMemEvent::Unsupported { guard_exp, reason } => match evaluator.eval_bool(guard_exp) {
                    Ok(false) => continue,
                    Ok(true) => return Err(ConcreteEvalResult::Unsupported(reason)),
                    Err(err) => return Err(err),
                },
                CompiledMemEvent::Read { value, addr_exp, guard_exp, bytes } => {
                    match evaluator.eval_bool(guard_exp) {
                        Ok(false) => continue,
                        Ok(true) => {}
                        Err(err) => return Err(err),
                    }
                    let addr_val = match evaluator.eval_exp(addr_exp) {
                        ConcreteEvalResult::Value(v) => v,
                        other => return Err(other),
                    };
                    let Some((addr_u128, _)) = exp_to_u128(&addr_val) else {
                        return Err(ConcreteEvalResult::Unsupported("non_bv_mem_read_addr"));
                    };
                    let Ok(base) = u64::try_from(addr_u128) else {
                        return Err(ConcreteEvalResult::Unsupported("mem_read_addr_out_of_u64_range"));
                    };
                    let mut read_val = 0u128;
                    let mut all_present = true;
                    for b in 0..*bytes {
                        let Some(byte_addr) = base.checked_add(u64::from(b)) else {
                            return Err(ConcreteEvalResult::Unsupported("mem_read_addr_overflow"));
                        };
                        match local_writes.get(&byte_addr).or_else(|| step.memory.get(&byte_addr)) {
                            Some(&byte) => read_val |= u128::from(byte) << (b * 8),
                            None => {
                                all_present = false;
                                break;
                            }
                        }
                    }
                    if !all_present {
                        return Err(ConcreteEvalResult::Unsupported("missing_mem_read_bytes"));
                    }
                    match value {
                        CompiledMemReadValue::Symbolic(val_sym) => {
                            let already_known = evaluator.env.contains_key(val_sym) || self.defs.contains_key(val_sym);
                            if already_known {
                                let actual_exp = u128_to_exp(read_val, *bytes * 8);
                                let expected_val = match evaluator.eval_sym(*val_sym) {
                                    ConcreteEvalResult::Value(v) => v,
                                    other => return Err(other),
                                };
                                match concrete_eq(&actual_exp, &expected_val) {
                                    Some(true) => {}
                                    Some(false) => return Ok(None),
                                    None => return Err(ConcreteEvalResult::Unsupported("non_bv_bound_mem_read")),
                                }
                            } else {
                                if self.sym_lengths.get(val_sym).copied() != Some(*bytes * 8) {
                                    return Err(ConcreteEvalResult::Unsupported("mismatched_mem_read_sym_decl"));
                                }
                                evaluator.bind(*val_sym, u128_to_exp(read_val, *bytes * 8));
                                // 步内读取产生新绑定后立即传播依赖等式并解析新解锁的 Val::Guarded 前态，
                                // 供后续访存事件的地址/守卫使用。
                                self.propagate_free_equalities(&mut evaluator, &forbidden_free_syms);
                                if !guarded_pre_checks.is_empty()
                                    && !self.resolve_guarded_pre_checks(
                                        &mut guarded_pre_checks,
                                        &mut evaluator,
                                        &mut forbidden_free_syms,
                                        &mut unknown_direct_syms,
                                        &mut unknown_sym_seen,
                                        &mut partial_unknown_masks,
                                        &mut derived_pre_checks,
                                        &mut derived_enum_checks,
                                        &mut partial_sym_known,
                                        true,
                                    )?
                                {
                                    return Ok(None);
                                }
                            }
                        }
                        CompiledMemReadValue::Expected(expected_exp) => {
                            let actual_exp = u128_to_exp(read_val, *bytes * 8);
                            let expected_val = match evaluator.eval_exp(expected_exp) {
                                ConcreteEvalResult::Value(v) => v,
                                other => return Err(other),
                            };
                            match concrete_eq(&actual_exp, &expected_val) {
                                Some(true) => {}
                                Some(false) => return Ok(None),
                                None => return Err(ConcreteEvalResult::Unsupported("non_bv_concrete_mem_read")),
                            }
                        }
                    }
                }
            }
        }

        self.propagate_free_equalities(&mut evaluator, &forbidden_free_syms);

        // 若有依赖步内 ReadMem 或跨寄存器依赖的 `Val::Guarded` 寄存器前态，此时迭代收敛至不动点。
        if step.exclusive_write_succeeded == Some(true) && active_exclusive_committed_count != 1 {
            // 参考模型报告 SC 成功提交内存写，但该路径未恰好激活一次独占写事件，拒绝该路径。
            return Ok(None);
        }
        if !guarded_pre_checks.is_empty() {
            if !self.resolve_guarded_pre_checks(
                &mut guarded_pre_checks,
                &mut evaluator,
                &mut forbidden_free_syms,
                &mut unknown_direct_syms,
                &mut unknown_sym_seen,
                &mut partial_unknown_masks,
                &mut derived_pre_checks,
                &mut derived_enum_checks,
                &mut partial_sym_known,
                false,
            )? {
                return Ok(None);
            }
        }
        // 在全部前态/守卫/访存绑定收敛后再次核验：任何异常失效 CSR 直接引用的自由符号
        // 若被其他寄存器/守卫/ReadMem 完整或部分绑定，均视为不可证实约束并拒绝。
        if unknown_direct_syms.iter().any(|s| {
            evaluator.env.contains_key(s)
                || partial_sym_known.get(s).is_some_and(|&(m, _)| m != 0)
                || self.sym_array_val_bits.contains_key(s)
        }) || partial_unknown_masks.iter().any(|(s, &unk_mask)| {
            unk_mask != 0
                && (evaluator.env.contains_key(s)
                    || partial_sym_known.get(s).is_some_and(|&(m, _)| (m & unk_mask) != 0)
                    || self.sym_array_val_bits.contains_key(s))
        }) {
            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
        }
        for (sym, expected) in derived_pre_checks.drain(..) {
            match evaluator.eval_sym(sym) {
                ConcreteEvalResult::Value(actual) => {
                    if concrete_eq(&actual, &expected) != Some(true) {
                        return Ok(None);
                    }
                }
                other => return Err(other),
            }
        }
        for (sym, obs_name) in derived_enum_checks.drain(..) {
            match evaluator.eval_sym(sym) {
                ConcreteEvalResult::Value(Exp::Enum(actual_member)) => {
                    let Some(actual_name) = self.enum_names_by_member.get(&actual_member) else {
                        return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                    };
                    if actual_name != &obs_name {
                        return Ok(None);
                    }
                }
                ConcreteEvalResult::Value(_) => {
                    return Err(ConcreteEvalResult::Unsupported("non_enum_derived_pre"));
                }
                other => return Err(other),
            }
        }

        // 核对部分已知位域（PartialBits）与已求值符号寄存器前态的已知位一致性：
        // - 冲突立即拒绝；
        // - 若派生符号（defs）整体求值返回 Unbound/Unsupported，绝不静默放行，显式返回 Err 诊断。
        for (&sym, &(known_mask, known_val)) in &partial_sym_known {
            match evaluator.eval_sym(sym) {
                ConcreteEvalResult::Value(actual) => {
                    if let Some((v, w)) = exp_to_u128(&actual) {
                        if let Some(&expected_w) = partial_sym_expected_widths.get(&sym) {
                            if w != expected_w {
                                return Ok(None);
                            }
                        }
                        let mask = known_mask & mask_u64(w);
                        if ((v as u64) & mask) != (known_val & mask) {
                            return Ok(None);
                        }
                    } else {
                        return Err(ConcreteEvalResult::Unsupported("non_bv_partial_sym_pre"));
                    }
                }
                other => {
                    if self.defs.contains_key(&sym) {
                        return Err(other);
                    }
                }
            }
        }

        // 若存在已证明受跟踪且未读取的未观测寄存器，预先计算路径相关自由符号集合：
        // 仅当某条断言返回 Unbound 且其传递自由符号与“$encoding / 访存 / 守卫 / 已观测寄存器 / 非未读取寄存器”
        // 所在的连通分量完全不相交（即纯未读取寄存器的全局初态域约束，已由探索阶段 Z3 证明独立可满足）时投影忽略。
        let mut relevant_syms_opt: Option<HashSet<Sym>> = None;
        for assert_exp in &self.asserts {
            match evaluator.eval_bool(assert_exp) {
                Ok(true) => {}
                Ok(false) => return Ok(None),
                Err(err @ ConcreteEvalResult::Unbound(_)) => {
                    if !self.traced_unread_regs.is_empty() {
                        let relevant_syms = relevant_syms_opt.get_or_insert_with(|| {
                            let mut rel = HashSet::new();
                            // 具体内存镜像支持的自由数组符号必须纳入相关集合，避免涉及 Select(M, ...) 的断言被错误投影。
                            rel.extend(self.sym_array_val_bits.keys().copied());
                            for (rname, rval) in &self.pre {
                                let has_concrete_obs =
                                    step.registers.get(rname).is_some_and(|v| !matches!(v, ConcreteInputVal::Unknown));
                                if rname == "$encoding"
                                    || rname == "$instruction"
                                    || has_concrete_obs
                                    || !self.traced_unread_regs.contains(rname)
                                {
                                    self.collect_free_deps_from_val(rval, &mut rel);
                                }
                            }
                            for ev in &self.mem_events {
                                match ev {
                                    CompiledMemEvent::Read { value, addr_exp, guard_exp, .. } => {
                                        self.collect_free_deps_from_exp(addr_exp, &mut rel);
                                        self.collect_free_deps_from_exp(guard_exp, &mut rel);
                                        match value {
                                            CompiledMemReadValue::Symbolic(s) => {
                                                self.collect_free_deps_from_exp(&Exp::Var(*s), &mut rel);
                                            }
                                            CompiledMemReadValue::Expected(e) => {
                                                self.collect_free_deps_from_exp(e, &mut rel);
                                            }
                                        }
                                    }
                                    CompiledMemEvent::Write {
                                        data_exp, addr_exp, guard_exp, exclusive_sym, ..
                                    } => {
                                        self.collect_free_deps_from_exp(data_exp, &mut rel);
                                        self.collect_free_deps_from_exp(addr_exp, &mut rel);
                                        self.collect_free_deps_from_exp(guard_exp, &mut rel);
                                        if let Some(s) = exclusive_sym {
                                            self.collect_free_deps_from_exp(&Exp::Var(*s), &mut rel);
                                        }
                                    }
                                    CompiledMemEvent::Unsupported { guard_exp, .. } => {
                                        self.collect_free_deps_from_exp(guard_exp, &mut rel);
                                    }
                                }
                            }
                            for &(_, live, cond_sym) in &self.preorder_guards {
                                if live {
                                    self.collect_free_deps_from_exp(&Exp::Var(cond_sym), &mut rel);
                                }
                            }
                            let mut outcome_syms = Vec::new();
                            self.result_outcome.collect_syms(&mut outcome_syms);
                            for s in outcome_syms {
                                self.collect_free_deps_from_exp(&Exp::Var(s), &mut rel);
                            }
                            let assert_deps: Vec<HashSet<Sym>> = self
                                .asserts
                                .iter()
                                .map(|a| {
                                    let mut d = HashSet::new();
                                    self.collect_free_deps_from_exp(a, &mut d);
                                    d
                                })
                                .collect();
                            loop {
                                let before = rel.len();
                                for d in &assert_deps {
                                    if d.iter().any(|s| rel.contains(s)) {
                                        rel.extend(d.iter().copied());
                                    }
                                }
                                if rel.len() == before {
                                    break;
                                }
                            }
                            rel
                        });
                        let mut a_deps = HashSet::new();
                        self.collect_free_deps_from_exp(assert_exp, &mut a_deps);
                        if !a_deps.is_empty() && a_deps.iter().all(|s| !relevant_syms.contains(s)) {
                            continue;
                        }
                    }
                    return Err(err);
                }
                Err(err) => return Err(err),
            }
        }

        if !self.result_outcome.eval_can_retire(&mut evaluator)? {
            return Ok(None);
        }

        let n = self.preorder_guards.len();
        let mut active_nodes = vec![false; n];
        let mut values = vec![false; n];
        let mut gv = String::with_capacity(n);
        for (coord, &(parent, live, cond_sym)) in self.preorder_guards.iter().enumerate() {
            let parent_active = match parent {
                None => true,
                Some((pcoord, arm)) => {
                    active_nodes[pcoord]
                        && match arm {
                            GuardArm::Then => values[pcoord],
                            GuardArm::Else => !values[pcoord],
                        }
                }
            };
            if !live || !parent_active {
                gv.push('0');
                continue;
            }
            match evaluator.eval_bool(&Exp::Var(cond_sym)) {
                Ok(b) => {
                    active_nodes[coord] = true;
                    values[coord] = b;
                    gv.push(if b { '1' } else { '0' });
                }
                Err(err) => return Err(err),
            }
        }

        Ok(Some(DagClassKey::new(&self.clause_id, self.signature, gv)))
    }
    /// 轻量等式传播（仅绑定真正无定义、非访存读取且尚未绑定的自由声明符号，绝不覆写 `defs` 或访存符号）：
    /// - 直接等式：`Eq(Var(sym), other)` / `Eq(other, Var(sym))`（支持 `smt.rs:4432-4436` 的守卫缩写）；
    /// - 全位固定掩码等式：`Eq(Bvand(Var(sym), all_ones), val)`（支持 `target.rs:402-407` 的固定 CSR 约束如 `misa`）；
    ///   部分掩码不会猜测未固定位，仍保持未绑定以供显式诊断。
    fn propagate_free_equalities(&self, evaluator: &mut ConcreteEvaluator<'_>, mem_read_syms: &HashSet<Sym>) {
        let can_bind = |sym: Sym, eval: &ConcreteEvaluator<'_>| -> bool {
            !eval.env.contains_key(&sym) && !self.defs.contains_key(&sym) && !mem_read_syms.contains(&sym)
        };
        let try_full_mask_pin =
            |bvand_side: &Exp<Sym>, val_side: &Exp<Sym>, eval: &mut ConcreteEvaluator<'_>| -> Option<(Sym, Exp<Sym>)> {
                let Exp::Bvand(a, b) = bvand_side else {
                    return None;
                };
                let (sym, mask_exp) = match (a.as_ref(), b.as_ref()) {
                    (Exp::Var(s), m) if can_bind(*s, eval) => (*s, m),
                    (m, Exp::Var(s)) if can_bind(*s, eval) => (*s, m),
                    _ => return None,
                };
                let ConcreteEvalResult::Value(mask_val) = eval.eval_exp(mask_exp) else {
                    return None;
                };
                let (mask_bits, mask_w) = exp_to_u128(&mask_val)?;
                if mask_w == 0 || mask_bits != mask_u128(mask_w) {
                    return None;
                }
                if let Some(&decl_w) = self.sym_lengths.get(&sym) {
                    if decl_w != mask_w {
                        return None;
                    }
                }
                let ConcreteEvalResult::Value(target_val) = eval.eval_exp(val_side) else {
                    return None;
                };
                let (val_bits, val_w) = exp_to_u128(&target_val)?;
                if val_w != mask_w {
                    return None;
                }
                Some((sym, u128_to_exp(val_bits, val_w)))
            };

        // 不动点收敛：每轮至少绑定一个新符号，上限为断言总数，确保任意长度的逆序依赖链完全收敛。
        let max_rounds = self.asserts.len().max(1);
        for _ in 0..max_rounds {
            let mut progressed = false;
            for assert_exp in &self.asserts {
                // 展开顶层布尔 DefineConst 别名链（如 `ok = Eq(Extract(0,0,imm), #b0); Assert(Var(ok))`），
                // 同时保留自由布尔符号 `Assert(Var(sc_ok))`。
                let mut cur_assert = assert_exp;
                let mut seen_assert = HashSet::new();
                while let Exp::Var(s) = cur_assert {
                    if !seen_assert.insert(*s) {
                        break;
                    }
                    if let Some(def) = self.defs.get(s) {
                        cur_assert = def;
                    } else {
                        break;
                    }
                }
                match cur_assert {
                    Exp::Var(sym) if can_bind(*sym, evaluator) => {
                        // 默认数组内存模型以 `Assert(Var(sc_ok))` 表示独占写成功。
                        evaluator.bind(*sym, Exp::Bool(true));
                        progressed = true;
                    }
                    Exp::Not(inner) => {
                        if let Exp::Var(sym) = inner.as_ref() {
                            if can_bind(*sym, evaluator) {
                                evaluator.bind(*sym, Exp::Bool(false));
                                progressed = true;
                            }
                        }
                    }
                    Exp::Eq(lhs, rhs) => match (lhs.as_ref(), rhs.as_ref()) {
                        (Exp::Var(sym), other) if can_bind(*sym, evaluator) => {
                            if let ConcreteEvalResult::Value(v) = evaluator.eval_exp(other) {
                                evaluator.bind(*sym, v);
                                progressed = true;
                            }
                        }
                        (other, Exp::Var(sym)) if can_bind(*sym, evaluator) => {
                            if let ConcreteEvalResult::Value(v) = evaluator.eval_exp(other) {
                                evaluator.bind(*sym, v);
                                progressed = true;
                            }
                        }
                        (l, r) => {
                            if let Some((sym, v)) =
                                try_full_mask_pin(l, r, evaluator).or_else(|| try_full_mask_pin(r, l, evaluator))
                            {
                                evaluator.bind(sym, v);
                                progressed = true;
                            } else {
                                // 支持 `Extract(hi, lo, Var(sym)) == const`（含穿过 DefineConst 别名与嵌套 Extract，
                                // 如 JAL/BTYPE 固定最低位 0）与编码累计位拼接成完整符号。
                                let try_extract_pin = |ext_side: &Exp<Sym>,
                                                       val_side: &Exp<Sym>,
                                                       eval: &mut ConcreteEvaluator<'_>|
                                 -> Option<(Sym, u64, u64)> {
                                    let mut cur = ext_side;
                                    let mut seen_outer = HashSet::new();
                                    while let Exp::Var(s) = cur {
                                        if !seen_outer.insert(*s) {
                                            return None;
                                        }
                                        if let Some(def) = self.defs.get(s) {
                                            cur = def;
                                        } else {
                                            break;
                                        }
                                    }
                                    let Exp::Extract(hi, lo, inner) = cur else {
                                        return None;
                                    };
                                    let seg_w = hi.checked_sub(*lo).and_then(|d| d.checked_add(1))?;
                                    let mut eff_lo = *lo;
                                    let mut eff_hi = *hi;
                                    let mut inner_cur = inner.as_ref();
                                    let mut seen_inner = HashSet::new();
                                    loop {
                                        match inner_cur {
                                            Exp::Var(s) => {
                                                if !seen_inner.insert(*s) {
                                                    return None;
                                                }
                                                if let Some(def) = self.defs.get(s) {
                                                    inner_cur = def;
                                                } else {
                                                    break;
                                                }
                                            }
                                            Exp::Extract(ihi, ilo, next) => {
                                                let inner_w = ihi.checked_sub(*ilo).and_then(|d| d.checked_add(1))?;
                                                if eff_hi < inner_w {
                                                    eff_hi = eff_hi.checked_add(*ilo)?;
                                                    eff_lo = eff_lo.checked_add(*ilo)?;
                                                    inner_cur = next.as_ref();
                                                } else {
                                                    return None;
                                                }
                                            }
                                            _ => return None,
                                        }
                                    }
                                    let Exp::Var(sym) = inner_cur else {
                                        return None;
                                    };
                                    if !can_bind(*sym, eval) || eff_hi >= 64 {
                                        return None;
                                    }
                                    if let Some(&decl_w) = self.sym_lengths.get(sym) {
                                        if eff_hi >= decl_w {
                                            return None;
                                        }
                                    }
                                    let ConcreteEvalResult::Value(v) = eval.eval_exp(val_side) else {
                                        return None;
                                    };
                                    let (bits, w) = exp_to_u128(&v)?;
                                    if w != seg_w || w > 64 {
                                        return None;
                                    }
                                    Some((*sym, mask_u64(w) << eff_lo, ((bits as u64) & mask_u64(w)) << eff_lo))
                                };
                                if let Some((sym, seg_mask, seg_val)) =
                                    try_extract_pin(l, r, evaluator).or_else(|| try_extract_pin(r, l, evaluator))
                                {
                                    if let Some(&decl_w) = self.sym_lengths.get(&sym) {
                                        if decl_w > 0 && decl_w <= 64 {
                                            let prev = evaluator.partial_sym_known.get(&sym).copied().unwrap_or((0, 0));
                                            let overlap = prev.0 & seg_mask;
                                            if (prev.1 & overlap) == (seg_val & overlap) {
                                                let new_mask = prev.0 | seg_mask;
                                                let new_val = (prev.1 & !seg_mask) | seg_val;
                                                if new_mask != prev.0 {
                                                    evaluator.partial_sym_known.insert(sym, (new_mask, new_val));
                                                    evaluator.cache.clear();
                                                    evaluator.slice_cache.clear();
                                                    let full_mask = mask_u64(decl_w);
                                                    if (new_mask & full_mask) == full_mask {
                                                        evaluator.bind(sym, bits64(new_val & full_mask, decl_w));
                                                    }
                                                    progressed = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    },
                    _ => {}
                }
            }
            if !progressed {
                break;
            }
        }
    }

    fn collect_free_deps_from_exp(&self, root: &Exp<Sym>, out: &mut HashSet<Sym>) {
        let mut sym_worklist: Vec<Sym> = Vec::new();
        let mut visited_syms: HashSet<Sym> = HashSet::new();
        let mut exp_stack: Vec<&Exp<Sym>> = vec![root];
        loop {
            while let Some(e) = exp_stack.pop() {
                match e {
                    Exp::Var(s) => sym_worklist.push(*s),
                    Exp::Not(a)
                    | Exp::Bvnot(a)
                    | Exp::Bvneg(a)
                    | Exp::Extract(_, _, a)
                    | Exp::ZeroExtend(_, a)
                    | Exp::SignExtend(_, a)
                    | Exp::FPUnary(_, a) => exp_stack.push(a),
                    Exp::And(a, b)
                    | Exp::Or(a, b)
                    | Exp::Eq(a, b)
                    | Exp::Neq(a, b)
                    | Exp::Bvand(a, b)
                    | Exp::Bvor(a, b)
                    | Exp::Bvxor(a, b)
                    | Exp::Bvnand(a, b)
                    | Exp::Bvnor(a, b)
                    | Exp::Bvxnor(a, b)
                    | Exp::Bvadd(a, b)
                    | Exp::Bvsub(a, b)
                    | Exp::Bvmul(a, b)
                    | Exp::Bvudiv(a, b)
                    | Exp::Bvsdiv(a, b)
                    | Exp::Bvurem(a, b)
                    | Exp::Bvsrem(a, b)
                    | Exp::Bvsmod(a, b)
                    | Exp::Bvult(a, b)
                    | Exp::Bvslt(a, b)
                    | Exp::Bvule(a, b)
                    | Exp::Bvsle(a, b)
                    | Exp::Bvuge(a, b)
                    | Exp::Bvsge(a, b)
                    | Exp::Bvugt(a, b)
                    | Exp::Bvsgt(a, b)
                    | Exp::Bvshl(a, b)
                    | Exp::Bvlshr(a, b)
                    | Exp::Bvashr(a, b)
                    | Exp::Concat(a, b)
                    | Exp::Select(a, b)
                    | Exp::FPRoundingUnary(_, a, b)
                    | Exp::FPBinary(_, a, b) => {
                        exp_stack.push(a);
                        exp_stack.push(b);
                    }
                    Exp::Ite(a, b, c) | Exp::Store(a, b, c) | Exp::FPRoundingBinary(_, a, b, c) => {
                        exp_stack.push(a);
                        exp_stack.push(b);
                        exp_stack.push(c);
                    }
                    Exp::FPfma(a, b, c, d) => {
                        exp_stack.push(a);
                        exp_stack.push(b);
                        exp_stack.push(c);
                        exp_stack.push(d);
                    }
                    Exp::Distinct(items) | Exp::App(_, items) => {
                        for item in items {
                            exp_stack.push(item);
                        }
                    }
                    Exp::Bits(_)
                    | Exp::Bits64(_)
                    | Exp::Bool(_)
                    | Exp::Enum(_)
                    | Exp::FPConstant(..)
                    | Exp::FPRoundingMode(_) => {}
                }
            }
            let Some(sym) = sym_worklist.pop() else {
                break;
            };
            if !visited_syms.insert(sym) {
                continue;
            }
            if let Some(def) = self.defs.get(&sym) {
                exp_stack.push(def);
            } else {
                out.insert(sym);
            }
        }
    }

    /// 剥离顶层可静态常量求值（无需任何自由输入）的 `Val::Guarded`（含复合常量表达式如 `Not(Bool(false))` 及嵌套 `Guarded`），
    /// 避免未知/部分已知寄存器的死分支依赖污染 `forbidden_free_syms` 阻断独立守卫缩写。
    fn peel_const_guarded<'p>(&'p self, mut cur: &'p Val<B>) -> &'p Val<B> {
        let mut const_eval = ConcreteEvaluator::new(&self.defs, HashMap::new());
        const_eval.set_sym_lengths(&self.sym_lengths);
        while let Val::Guarded(guard_sym, branches) = cur {
            match const_eval.eval_bool(&Exp::Var(*guard_sym)) {
                Ok(true) => cur = unwrap_single_field_struct(&branches.0),
                Ok(false) => cur = unwrap_single_field_struct(&branches.1),
                Err(_) => break,
            }
        }
        cur
    }

    /// 收集寄存器前态有效候选分支引用的全部自由符号：
    /// 迭代遍历 `Val<B>`，遇到任意层级 `Val::Guarded` 时先尝试零自由输入常量求值剪除恒假死分支，
    /// 再沿 `DefineConst` 定义链展开，禁止 `propagate_free_equalities` 通过路径断言反向猜测未知/部分已知 CSR。
    fn collect_free_deps_from_val(&self, root: &Val<B>, out: &mut HashSet<Sym>) {
        let mut const_eval = ConcreteEvaluator::new(&self.defs, HashMap::new());
        const_eval.set_sym_lengths(&self.sym_lengths);
        let mut sym_worklist: Vec<Sym> = Vec::new();
        let mut val_stack: Vec<&Val<B>> = vec![root];
        while let Some(v) = val_stack.pop() {
            match v {
                Val::Guarded(guard_sym, branches) => match const_eval.eval_bool(&Exp::Var(*guard_sym)) {
                    Ok(true) => val_stack.push(&branches.0),
                    Ok(false) => val_stack.push(&branches.1),
                    Err(_) => {
                        sym_worklist.push(*guard_sym);
                        val_stack.push(&branches.0);
                        val_stack.push(&branches.1);
                    }
                },
                Val::Struct(fields) => {
                    for f in fields.values() {
                        val_stack.push(f);
                    }
                }
                Val::Vector(items) | Val::List(items) => {
                    for item in items {
                        val_stack.push(item);
                    }
                }
                Val::Ctor(_, inner) => val_stack.push(inner),
                Val::SymbolicCtor(sym, fields) => {
                    sym_worklist.push(*sym);
                    for f in fields.values() {
                        val_stack.push(f);
                    }
                }
                Val::VectorPrefix { len, slots } => {
                    sym_worklist.push(*len);
                    for item in slots {
                        val_stack.push(item);
                    }
                }
                Val::StringConcat(pair) => {
                    val_stack.push(&pair.0);
                    val_stack.push(&pair.1);
                }
                other => {
                    let mut direct = Default::default();
                    other.collect_symbolic_variables(&mut direct);
                    sym_worklist.extend(direct);
                }
            }
        }
        let mut visited_syms: HashSet<Sym> = HashSet::new();
        let mut exp_stack: Vec<&Exp<Sym>> = Vec::new();
        while let Some(sym) = sym_worklist.pop() {
            if !visited_syms.insert(sym) {
                continue;
            }
            if let Some(def) = self.defs.get(&sym) {
                exp_stack.push(def);
                while let Some(e) = exp_stack.pop() {
                    match e {
                        Exp::Var(s) => sym_worklist.push(*s),
                        Exp::Not(a)
                        | Exp::Bvnot(a)
                        | Exp::Bvneg(a)
                        | Exp::Extract(_, _, a)
                        | Exp::ZeroExtend(_, a)
                        | Exp::SignExtend(_, a)
                        | Exp::FPUnary(_, a) => exp_stack.push(a),
                        Exp::And(a, b)
                        | Exp::Or(a, b)
                        | Exp::Eq(a, b)
                        | Exp::Neq(a, b)
                        | Exp::Bvand(a, b)
                        | Exp::Bvor(a, b)
                        | Exp::Bvxor(a, b)
                        | Exp::Bvnand(a, b)
                        | Exp::Bvnor(a, b)
                        | Exp::Bvxnor(a, b)
                        | Exp::Bvadd(a, b)
                        | Exp::Bvsub(a, b)
                        | Exp::Bvmul(a, b)
                        | Exp::Bvudiv(a, b)
                        | Exp::Bvsdiv(a, b)
                        | Exp::Bvurem(a, b)
                        | Exp::Bvsrem(a, b)
                        | Exp::Bvsmod(a, b)
                        | Exp::Bvult(a, b)
                        | Exp::Bvslt(a, b)
                        | Exp::Bvule(a, b)
                        | Exp::Bvsle(a, b)
                        | Exp::Bvuge(a, b)
                        | Exp::Bvsge(a, b)
                        | Exp::Bvugt(a, b)
                        | Exp::Bvsgt(a, b)
                        | Exp::Bvshl(a, b)
                        | Exp::Bvlshr(a, b)
                        | Exp::Bvashr(a, b)
                        | Exp::Concat(a, b)
                        | Exp::Select(a, b)
                        | Exp::FPRoundingUnary(_, a, b)
                        | Exp::FPBinary(_, a, b) => {
                            exp_stack.push(a);
                            exp_stack.push(b);
                        }
                        Exp::Ite(a, b, c) | Exp::Store(a, b, c) | Exp::FPRoundingBinary(_, a, b, c) => {
                            exp_stack.push(a);
                            exp_stack.push(b);
                            exp_stack.push(c);
                        }
                        Exp::FPfma(a, b, c, d) => {
                            exp_stack.push(a);
                            exp_stack.push(b);
                            exp_stack.push(c);
                            exp_stack.push(d);
                        }
                        Exp::Distinct(items) | Exp::App(_, items) => {
                            for item in items {
                                exp_stack.push(item);
                            }
                        }
                        Exp::Bits(_)
                        | Exp::Bits64(_)
                        | Exp::Bool(_)
                        | Exp::Enum(_)
                        | Exp::FPConstant(..)
                        | Exp::FPRoundingMode(_) => {}
                    }
                }
            } else {
                out.insert(sym);
            }
        }
    }

    /// 记录在 `PartialBits` 寄存器中被部分或全部未观测到的自由符号位掩码：
    /// - 若符号为 `DefineConst`，或其全部位均未观测（`known_mask == 0`），其传递自由依赖不得被其他来源绑定；
    /// - 若自由符号仅有部分位未观测（`unk_mask != 0`），则该符号不得被其他来源完整绑定或补全未观测位。
    fn record_partial_unknown_sym(
        &self,
        sym: Sym,
        known_mask: u64,
        width: u32,
        unknown_direct_syms: &mut Vec<Sym>,
        partial_unknown_masks: &mut HashMap<Sym, u64>,
    ) {
        let w = self.sym_lengths.get(&sym).copied().unwrap_or(width);
        let full_mask = mask_u64(w);
        let unk_mask = full_mask & !known_mask;
        if unk_mask == 0 {
            return;
        }
        if self.defs.contains_key(&sym) {
            let mut deps = HashSet::new();
            self.collect_free_deps_from_val(&Val::Symbolic(sym), &mut deps);
            unknown_direct_syms.extend(deps);
        } else if (known_mask & full_mask) == 0 {
            unknown_direct_syms.push(sym);
        } else {
            *partial_unknown_masks.entry(sym).or_insert(0) |= unk_mask;
        }
    }

    /// 迭代解析 `Val::Guarded` 寄存器前态，复用与普通前态一致的自由符号/枚举/MixedBits 绑定与冲突校验。
    /// 返回 `Ok(true)` 表示全部已解析分支与观测一致，`Ok(false)` 表示不匹配（拒绝路径），`Err` 表示求值诊断错误。
    #[allow(clippy::too_many_arguments)]
    fn resolve_guarded_pre_checks<'p>(
        &'p self,
        pending: &mut Vec<(&'p Val<B>, &'p ConcreteInputVal)>,
        evaluator: &mut ConcreteEvaluator<'_>,
        forbidden_free_syms: &mut HashSet<Sym>,
        unknown_direct_syms: &mut Vec<Sym>,
        unknown_sym_seen: &mut HashSet<Sym>,
        partial_unknown_masks: &mut HashMap<Sym, u64>,
        derived_pre_checks: &mut Vec<(Sym, Exp<Sym>)>,
        derived_enum_checks: &mut Vec<(Sym, String)>,
        partial_sym_known: &mut HashMap<Sym, (u64, u64)>,
        allow_defer_unbound: bool,
    ) -> Result<bool, ConcreteEvalResult> {
        while !pending.is_empty() {
            let mut progressed = false;
            let mut next_pending = Vec::new();
            let mut first_unbound_err: Option<ConcreteEvalResult> = None;
            for (orig_val, observed) in std::mem::take(pending) {
                let mut cur_val = orig_val;
                let mut deferred = false;
                let has_unobserved_bits = match observed {
                    ConcreteInputVal::Unknown => true,
                    ConcreteInputVal::PartialBits { known_mask, width, .. } => (mask_u64(*width) & !*known_mask) != 0,
                    _ => false,
                };
                while let Val::Guarded(guard_sym, branches) = cur_val {
                    if has_unobserved_bits {
                        // 若寄存器存在未观测位，禁止 Guarded 选择器通过滚动内存数组读取（Select(M, ...)）
                        // 间接决定未知位分支。
                        let mut g_deps = HashSet::new();
                        self.collect_free_deps_from_val(&Val::Symbolic(*guard_sym), &mut g_deps);
                        if g_deps.iter().any(|s| self.sym_array_val_bits.contains_key(s)) {
                            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                        }
                    }
                    match evaluator.eval_bool(&Exp::Var(*guard_sym)) {
                        Ok(true) => cur_val = unwrap_single_field_struct(&branches.0),
                        Ok(false) => cur_val = unwrap_single_field_struct(&branches.1),
                        Err(err @ ConcreteEvalResult::Unbound(_)) => {
                            if first_unbound_err.is_none() {
                                first_unbound_err = Some(err);
                            }
                            next_pending.push((cur_val, observed));
                            deferred = true;
                            break;
                        }
                        Err(err) => return Err(err),
                    }
                }
                if deferred {
                    continue;
                }
                progressed = true;
                match (cur_val, observed) {
                    (Val::Poison, _) => return Ok(false),
                    (Val::Unit, _) => {}
                    (Val::Symbolic(sym), ConcreteInputVal::Unknown) => {
                        if self.defs.contains_key(sym)
                            || evaluator.env.contains_key(sym)
                            || !unknown_sym_seen.insert(*sym)
                        {
                            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                        }
                        forbidden_free_syms.insert(*sym);
                        unknown_direct_syms.push(*sym);
                    }
                    (Val::MixedBits(segments), ConcreteInputVal::Unknown) => {
                        for seg in segments {
                            match seg {
                                BitsSegment::Concrete(_) => {
                                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                }
                                BitsSegment::Symbolic(sym) => {
                                    if self.defs.contains_key(sym)
                                        || evaluator.env.contains_key(sym)
                                        || !unknown_sym_seen.insert(*sym)
                                    {
                                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                    }
                                    forbidden_free_syms.insert(*sym);
                                    unknown_direct_syms.push(*sym);
                                }
                            }
                        }
                    }
                    (Val::Bits(_) | Val::Enum(_), ConcreteInputVal::Unknown) => {
                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                    }
                    (Val::Bits(expected_bv), ConcreteInputVal::Bits { value, width }) => {
                        let w = expected_bv.len();
                        if w != *width || (expected_bv.lower_u64() & mask_u64(w)) != (*value & mask_u64(w)) {
                            return Ok(false);
                        }
                    }
                    (Val::Bits(expected_bv), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                        let w = expected_bv.len();
                        if w != *width {
                            return Ok(false);
                        }
                        let full_mask = mask_u64(w);
                        let mask = *known_mask & full_mask;
                        if (expected_bv.lower_u64() & mask) != (*value & mask) {
                            return Ok(false);
                        }
                        if (full_mask & !mask) != 0 {
                            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                        }
                    }
                    (Val::Symbolic(sym), ConcreteInputVal::Bits { value, width }) => {
                        if self.defs.contains_key(sym) {
                            let bound = bits64(*value & mask_u64(*width), *width);
                            derived_pre_checks.push((*sym, bound));
                        } else {
                            let Some(&w) = self.sym_lengths.get(sym) else {
                                return Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"));
                            };
                            if w != *width {
                                return Ok(false);
                            }
                            let bound = bits64(*value & mask_u64(w), w);
                            if let Some(existing) = evaluator.env.get(sym) {
                                if concrete_eq(existing, &bound) != Some(true) {
                                    return Ok(false);
                                }
                            } else {
                                evaluator.bind(*sym, bound);
                            }
                        }
                    }
                    (Val::Symbolic(sym), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                        let w = if self.defs.contains_key(sym) {
                            if let Some(def_w) = exp_width(
                                &Exp::Var(*sym),
                                &self.defs,
                                &self.sym_lengths,
                                Some(&self.sym_array_val_bits),
                            ) {
                                if def_w != *width {
                                    return Ok(false);
                                }
                                def_w
                            } else {
                                *width
                            }
                        } else {
                            let Some(&decl_w) = self.sym_lengths.get(sym) else {
                                return Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"));
                            };
                            if decl_w != *width {
                                return Ok(false);
                            }
                            decl_w
                        };
                        let full_mask = mask_u64(w);
                        let unk_mask = full_mask & !*known_mask;
                        if unk_mask != 0 && (self.defs.contains_key(sym) || !unknown_sym_seen.insert(*sym)) {
                            return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                        }
                        self.record_partial_unknown_sym(
                            *sym,
                            *known_mask,
                            *width,
                            unknown_direct_syms,
                            partial_unknown_masks,
                        );
                        let mask = *known_mask & full_mask;
                        let val = *value & mask;
                        if mask != 0 {
                            if !self.defs.contains_key(sym) {
                                if let Some(existing) = evaluator.env.get(sym) {
                                    if let Some((ev, ew)) = exp_to_u128(existing) {
                                        let m = mask & mask_u64(ew);
                                        if ((ev as u64) & m) != (val & m) {
                                            return Ok(false);
                                        }
                                    } else {
                                        return Err(ConcreteEvalResult::Unsupported("non_bv_guarded_partial_sym"));
                                    }
                                }
                            }
                            let (acc_mask, acc_val) = if let Some(prev) = partial_sym_known.get_mut(sym) {
                                let overlap = prev.0 & mask;
                                if (prev.1 & overlap) != (val & overlap) {
                                    return Ok(false);
                                }
                                prev.0 |= mask;
                                prev.1 = (prev.1 & !mask) | val;
                                *prev
                            } else {
                                partial_sym_known.insert(*sym, (mask, val));
                                (mask, val)
                            };
                            if let Some(&decl_w) = self.sym_lengths.get(sym) {
                                let full_mask = mask_u64(decl_w);
                                if decl_w > 0
                                    && decl_w <= 64
                                    && (acc_mask & full_mask) == full_mask
                                    && !self.defs.contains_key(sym)
                                {
                                    let bound = bits64(acc_val & full_mask, decl_w);
                                    if let Some(existing) = evaluator.env.get(sym) {
                                        if concrete_eq(existing, &bound) != Some(true) {
                                            return Ok(false);
                                        }
                                    } else {
                                        evaluator.bind(*sym, bound);
                                    }
                                }
                            }
                        }
                    }
                    (Val::Symbolic(sym), ConcreteInputVal::EnumName(obs_name)) => {
                        if self.defs.contains_key(sym) {
                            derived_enum_checks.push((*sym, obs_name.clone()));
                        } else if let Some(&enum_id) = self.sym_enums.get(sym) {
                            if let Some(&member) = self.enum_members_by_name.get(&(enum_id, obs_name.clone())) {
                                let bound = Exp::Enum(member);
                                if let Some(existing) = evaluator.env.get(sym) {
                                    if concrete_eq(existing, &bound) != Some(true) {
                                        return Ok(false);
                                    }
                                } else {
                                    evaluator.bind(*sym, bound);
                                }
                            } else {
                                return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                            }
                        } else {
                            return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                        }
                    }
                    (Val::Enum(expected_enum), ConcreteInputVal::EnumName(obs_name)) => {
                        let Some(exp_name) = self.enum_names_by_member.get(expected_enum) else {
                            return Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate"));
                        };
                        if exp_name != obs_name {
                            return Ok(false);
                        }
                    }
                    (Val::MixedBits(segments), ConcreteInputVal::Bits { value, width }) => {
                        let mut seg_widths = Vec::with_capacity(segments.len());
                        let mut total_w = 0u32;
                        for seg in segments {
                            let w = match seg {
                                BitsSegment::Concrete(bv) => bv.len(),
                                BitsSegment::Symbolic(sym) => {
                                    match exp_width(
                                        &Exp::Var(*sym),
                                        &self.defs,
                                        &self.sym_lengths,
                                        Some(&self.sym_array_val_bits),
                                    ) {
                                        Some(w) if w > 0 => w,
                                        _ => {
                                            return Err(ConcreteEvalResult::Unsupported(
                                                "unknown_guarded_mixedbits_sym_width",
                                            ));
                                        }
                                    }
                                }
                            };
                            let Some(next_total) = total_w.checked_add(w) else {
                                return Ok(false);
                            };
                            total_w = next_total;
                            seg_widths.push(w);
                        }
                        if total_w == 0 || total_w != *width {
                            return Ok(false);
                        }
                        let mut shift = total_w;
                        for (seg, seg_w) in segments.iter().zip(seg_widths.into_iter()) {
                            if seg_w == 0 || seg_w > shift {
                                return Ok(false);
                            }
                            shift -= seg_w;
                            let slice = if shift >= 64 { 0 } else { (*value >> shift) & mask_u64(seg_w) };
                            match seg {
                                BitsSegment::Concrete(bv) => {
                                    if (bv.lower_u64() & mask_u64(seg_w)) != slice {
                                        return Ok(false);
                                    }
                                }
                                BitsSegment::Symbolic(sym) => {
                                    let bound = bits64(slice, seg_w);
                                    if self.defs.contains_key(sym) {
                                        derived_pre_checks.push((*sym, bound));
                                    } else if let Some(existing) = evaluator.env.get(sym) {
                                        if concrete_eq(existing, &bound) != Some(true) {
                                            return Ok(false);
                                        }
                                    } else {
                                        evaluator.bind(*sym, bound);
                                    }
                                }
                            }
                        }
                    }
                    (Val::MixedBits(segments), ConcreteInputVal::PartialBits { known_mask, value, width }) => {
                        let mut seg_widths = Vec::with_capacity(segments.len());
                        let mut total_w = 0u32;
                        for seg in segments {
                            let seg_w = match seg {
                                BitsSegment::Concrete(bv) => bv.len(),
                                BitsSegment::Symbolic(sym) => {
                                    match exp_width(
                                        &Exp::Var(*sym),
                                        &self.defs,
                                        &self.sym_lengths,
                                        Some(&self.sym_array_val_bits),
                                    ) {
                                        Some(w) if w > 0 => w,
                                        _ => {
                                            return Err(ConcreteEvalResult::Unsupported(
                                                "unknown_guarded_mixedbits_sym_width",
                                            ));
                                        }
                                    }
                                }
                            };
                            let Some(next_total) = total_w.checked_add(seg_w) else {
                                return Ok(false);
                            };
                            total_w = next_total;
                            seg_widths.push(seg_w);
                        }
                        if total_w == 0 || total_w != *width {
                            return Ok(false);
                        }
                        let mut shift = total_w;
                        for (seg, seg_w) in segments.iter().zip(seg_widths.into_iter()) {
                            if seg_w == 0 || seg_w > shift {
                                return Ok(false);
                            }
                            shift -= seg_w;
                            let seg_mask = if shift >= 64 { 0 } else { (*known_mask >> shift) & mask_u64(seg_w) };
                            let seg_full = mask_u64(seg_w);
                            let seg_unk = seg_full & !seg_mask;
                            if let BitsSegment::Symbolic(sym) = seg {
                                if seg_unk != 0 && (self.defs.contains_key(sym) || !unknown_sym_seen.insert(*sym)) {
                                    return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                }
                                self.record_partial_unknown_sym(
                                    *sym,
                                    seg_mask,
                                    seg_w,
                                    unknown_direct_syms,
                                    partial_unknown_masks,
                                );
                            }
                            let seg_val = if shift >= 64 { 0 } else { (*value >> shift) & mask_u64(seg_w) };
                            match seg {
                                BitsSegment::Concrete(bv) => {
                                    if (bv.lower_u64() & seg_mask) != (seg_val & seg_mask) {
                                        return Ok(false);
                                    }
                                    if seg_unk != 0 {
                                        return Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"));
                                    }
                                }
                                BitsSegment::Symbolic(sym) => {
                                    if seg_mask == 0 {
                                        continue;
                                    }
                                    let (acc_mask, acc_val) = if let Some(prev) = partial_sym_known.get_mut(sym) {
                                        let overlap = prev.0 & seg_mask;
                                        if (prev.1 & overlap) != (seg_val & overlap) {
                                            return Ok(false);
                                        }
                                        prev.0 |= seg_mask;
                                        prev.1 = (prev.1 & !seg_mask) | (seg_val & seg_mask);
                                        *prev
                                    } else {
                                        partial_sym_known.insert(*sym, (seg_mask, seg_val & seg_mask));
                                        (seg_mask, seg_val & seg_mask)
                                    };
                                    if let Some(&decl_w) = self.sym_lengths.get(sym) {
                                        let full_mask = mask_u64(decl_w);
                                        if decl_w > 0
                                            && decl_w <= 64
                                            && (acc_mask & full_mask) == full_mask
                                            && !self.defs.contains_key(sym)
                                        {
                                            let bound = bits64(acc_val & full_mask, decl_w);
                                            if let Some(existing) = evaluator.env.get(sym) {
                                                if concrete_eq(existing, &bound) != Some(true) {
                                                    return Ok(false);
                                                }
                                            } else {
                                                evaluator.bind(*sym, bound);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => return Err(ConcreteEvalResult::Unsupported("unsupported_guarded_prestate_branch")),
                }
            }
            *pending = next_pending;
            if progressed {
                evaluator.set_partial_sym_known(partial_sym_known);
                self.propagate_free_equalities(evaluator, forbidden_free_syms);
            } else {
                if !allow_defer_unbound {
                    if let Some(err) = first_unbound_err {
                        return Err(err);
                    }
                }
                break;
            }
        }
        Ok(true)
    }
}

/// 离线具体路径评估引擎（共享于全部待打标 ELF；无歧义唯一接纳，支持流式逐行消费）。
pub struct OfflineReplayEvaluator<B: BV> {
    paths: Vec<CompiledResidentPath<B>>,
}

impl<B: BV> OfflineReplayEvaluator<B> {
    pub fn new(resident_paths: &[ResidentPath<B>], shared: Option<&SharedState<B>>) -> Self {
        Self::new_with_tracking(resident_paths, shared, false)
    }

    pub fn new_with_tracking(
        resident_paths: &[ResidentPath<B>],
        shared: Option<&SharedState<B>>,
        pc_tracking_verified: bool,
    ) -> Self {
        let paths = resident_paths
            .iter()
            .map(|p| CompiledResidentPath::from_resident(p, shared, pc_tracking_verified))
            .collect();
        Self { paths }
    }

    /// 评估单步具体输入：检查全部非错误候选路径，仅唯一接纳时返回 `Some(DagClassKey)`，
    /// 若多条路径同时接纳则显式记录 `ambiguous_steps` 且不随意择一。
    pub fn evaluate_single_step(
        &self,
        step: &ConcreteStepInput<'_>,
        diag: &mut ReplayEvalDiagnostics,
    ) -> Option<DagClassKey> {
        diag.total_steps += 1;
        let mut any_encoding_match = false;
        let mut accepted: Vec<DagClassKey> = Vec::new();
        for path in &self.paths {
            if path.is_non_normal_terminal || path.result_outcome.is_statically_non_retiring() {
                continue;
            }
            if let Some(mask) = path.encoding_mask {
                if !mask.matches(step.encoding, step.width) {
                    continue;
                }
            }
            any_encoding_match = true;
            match path.evaluate_step(step) {
                Ok(Some(class_key)) => accepted.push(class_key),
                Ok(None) => diag.assertion_rejected_paths += 1,
                Err(ConcreteEvalResult::Unsupported(_)) => diag.unsupported_expr_events += 1,
                Err(ConcreteEvalResult::Unbound(_)) => diag.unbound_symbol_events += 1,
                Err(ConcreteEvalResult::Value(_)) => {}
            }
        }
        match accepted.len() {
            1 => {
                diag.matched_steps += 1;
                accepted.into_iter().next()
            }
            0 => {
                if !any_encoding_match {
                    diag.unmatched_encoding_steps += 1;
                }
                None
            }
            _ => {
                diag.ambiguous_steps += 1;
                None
            }
        }
    }

    /// 流式消费 commitlog 文本并逐行更新滚动状态（零逐拍内存拷贝）。
    /// 在线 Spike 子进程与离线 commitlog 流共用的单行校验、求值与滚动状态推进入口。
    /// 返回 `true` 表示可继续处理后续行，`false` 表示本行存在损坏或矛盾提交、须立即停止该 ELF 后续可信重放。
    fn process_commitlog_line(
        &self,
        line: &str,
        rolling: &mut SpikeRollingState,
        diag: &mut ReplayEvalDiagnostics,
        observations: &mut Vec<DagClassKey>,
        step_count: &mut usize,
    ) -> bool {
        if is_spike_exception_line(line) {
            rolling.invalidate_trap_affected_csrs();
            diag.trap_events += 1;
            return true;
        }
        match classify_spike_commit_line(line) {
            SpikeLineParse::NotCommitLine => true,
            SpikeLineParse::MalformedCommitLine => {
                diag.unparsed_spike_commits += 1;
                false
            }
            SpikeLineParse::Parsed(parsed) => {
                diag.unparsed_spike_commits += parsed.unparsed_commits;
                if parsed.unparsed_commits > 0 {
                    return false;
                }
                if !rolling.validate_commit_line(&parsed) {
                    diag.unparsed_spike_commits += 1;
                    return false;
                }
                let prestate = rolling.prestate_for_line(&parsed);
                if let Some(obs) = self.evaluate_single_step(&prestate, diag) {
                    observations.push(obs);
                }
                rolling.apply_line_commits(&parsed);
                *step_count += 1;
                true
            }
        }
    }

    pub fn evaluate_commitlog_stream<R: BufRead>(
        &self,
        mut reader: R,
        rolling: &mut SpikeRollingState,
        max_steps: usize,
        diag: &mut ReplayEvalDiagnostics,
    ) -> Result<Vec<DagClassKey>, String> {
        let mut observations = Vec::new();
        let mut step_count = 0usize;
        let mut line = String::new();
        while step_count < max_steps {
            line.clear();
            let bytes_read = reader.read_line(&mut line).map_err(|e| format!("读取 Spike commitlog 失败：{e}"))?;
            if bytes_read == 0 {
                break;
            }
            if !self.process_commitlog_line(&line, rolling, diag, &mut observations, &mut step_count) {
                break;
            }
        }
        Ok(observations)
    }
}

fn kill_process_group(child: &mut std::process::Child) {
    #[cfg(unix)]
    unsafe {
        let pgid = child.id() as libc::pid_t;
        if pgid > 0 {
            let _ = libc::killpg(pgid, libc::SIGKILL);
        }
    }
    let _ = child.kill();
}

/// 流式调用 `spike --isa=<isa> --log-commits <elf>`，放入独立进程组，
/// 在 Unix 下直接用 `libc::poll` + `read` 在主线程逐行消费 stderr（零后台线程、零 FD 泄漏，即使 `setsid` 后代持有 stderr 也不会泄漏资源或阻塞超时）。
fn stream_spike_and_evaluate<B: BV>(
    config: &ReplayDagCovConfig,
    elf_path: &Path,
    evaluator: &OfflineReplayEvaluator<B>,
    rolling: &mut SpikeRollingState,
    diag: &mut ReplayEvalDiagnostics,
) -> Result<Vec<DagClassKey>, String> {
    let mut cmd = Command::new(&config.spike_bin);
    cmd.arg(format!("--isa={}", config.spike_isa))
        .arg("-l")
        .arg("--log-commits")
        .arg(elf_path)
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    cmd.process_group(0);
    let mut child = cmd.spawn().map_err(|e| format!("启动 Spike ({}) 失败：{e}", config.spike_bin.display()))?;

    let mut stderr = child.stderr.take().ok_or_else(|| "无法接管 Spike stderr 管道".to_owned())?;
    let started = Instant::now();
    let mut observations = Vec::new();
    let mut step_count = 0usize;
    let mut stopped_by_limit = false;
    let mut aborted_untrusted = false;
    let mut read_error: Option<String> = None;

    let mut process_line = |line: &str, step_count: &mut usize| -> bool {
        evaluator.process_commitlog_line(line, rolling, diag, &mut observations, step_count)
    };

    #[cfg(unix)]
    {
        use std::io::Read;
        use std::os::unix::io::AsRawFd;
        let fd = stderr.as_raw_fd();
        let mut pending = Vec::<u8>::new();
        let mut chunk = [0u8; 8192];
        loop {
            if step_count >= config.max_steps_per_elf {
                stopped_by_limit = true;
                kill_process_group(&mut child);
                break;
            }
            let remaining = config.spike_timeout.saturating_sub(started.elapsed());
            if remaining.is_zero() {
                kill_process_group(&mut child);
                drop(stderr);
                let _ = child.wait();
                return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
            }
            let wait_ms = remaining.min(Duration::from_millis(50)).as_millis().min(i32::MAX as u128) as i32;
            let mut pfd = libc::pollfd { fd, events: libc::POLLIN | libc::POLLHUP, revents: 0 };
            let rc = unsafe { libc::poll(&mut pfd, 1, wait_ms) };
            if rc < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                read_error = Some(format!("poll Spike stderr 失败：{err}"));
                kill_process_group(&mut child);
                break;
            }
            if rc == 0 {
                continue;
            }
            match stderr.read(&mut chunk) {
                Ok(0) => {
                    if !pending.is_empty() && step_count < config.max_steps_per_elf {
                        if started.elapsed() >= config.spike_timeout {
                            kill_process_group(&mut child);
                            drop(stderr);
                            let _ = child.wait();
                            return Err(format!(
                                "Spike 执行 {} 超时（{:?}）",
                                elf_path.display(),
                                config.spike_timeout
                            ));
                        }
                        let line = match std::str::from_utf8(&pending) {
                            Ok(s) => s,
                            Err(e) => {
                                read_error = Some(format!("读取 Spike commitlog 失败：{e}"));
                                kill_process_group(&mut child);
                                break;
                            }
                        };
                        let keep_going = process_line(line.trim_end_matches('\r'), &mut step_count);
                        if started.elapsed() >= config.spike_timeout {
                            kill_process_group(&mut child);
                            drop(stderr);
                            let _ = child.wait();
                            return Err(format!(
                                "Spike 执行 {} 超时（{:?}）",
                                elf_path.display(),
                                config.spike_timeout
                            ));
                        }
                        if !keep_going {
                            aborted_untrusted = true;
                            kill_process_group(&mut child);
                        } else if step_count >= config.max_steps_per_elf {
                            stopped_by_limit = true;
                            kill_process_group(&mut child);
                        }
                    }
                    break;
                }
                Ok(n) => {
                    pending.extend_from_slice(&chunk[..n]);
                    while let Some(pos) = pending.iter().position(|&b| b == b'\n') {
                        if started.elapsed() >= config.spike_timeout {
                            kill_process_group(&mut child);
                            drop(stderr);
                            let _ = child.wait();
                            return Err(format!(
                                "Spike 执行 {} 超时（{:?}）",
                                elf_path.display(),
                                config.spike_timeout
                            ));
                        }
                        let line_bytes: Vec<u8> = pending.drain(..=pos).collect();
                        let line = match std::str::from_utf8(&line_bytes[..line_bytes.len() - 1]) {
                            Ok(s) => s,
                            Err(e) => {
                                read_error = Some(format!("读取 Spike commitlog 失败：{e}"));
                                kill_process_group(&mut child);
                                break;
                            }
                        };
                        let keep_going = process_line(line.trim_end_matches('\r'), &mut step_count);
                        if started.elapsed() >= config.spike_timeout {
                            kill_process_group(&mut child);
                            drop(stderr);
                            let _ = child.wait();
                            return Err(format!(
                                "Spike 执行 {} 超时（{:?}）",
                                elf_path.display(),
                                config.spike_timeout
                            ));
                        }
                        if !keep_going {
                            aborted_untrusted = true;
                            kill_process_group(&mut child);
                            break;
                        }
                        if step_count >= config.max_steps_per_elf {
                            stopped_by_limit = true;
                            kill_process_group(&mut child);
                            break;
                        }
                    }
                    if stopped_by_limit || aborted_untrusted || read_error.is_some() {
                        break;
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    read_error = Some(format!("读取 Spike stderr 失败：{e}"));
                    kill_process_group(&mut child);
                    break;
                }
            }
        }
        drop(stderr);
    }

    #[cfg(not(unix))]
    {
        let (tx, rx) = std::sync::mpsc::channel::<std::io::Result<String>>();
        std::thread::spawn(move || {
            let reader = BufReader::new(stderr);
            for line in reader.lines() {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        loop {
            if step_count >= config.max_steps_per_elf {
                stopped_by_limit = true;
                kill_process_group(&mut child);
                break;
            }
            let remaining = config.spike_timeout.saturating_sub(started.elapsed());
            if remaining.is_zero() {
                kill_process_group(&mut child);
                let _ = child.wait();
                return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
            }
            match rx.recv_timeout(remaining.min(Duration::from_millis(50))) {
                Ok(Ok(l)) => {
                    if started.elapsed() >= config.spike_timeout {
                        kill_process_group(&mut child);
                        let _ = child.wait();
                        return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
                    }
                    let keep_going = process_line(&l, &mut step_count);
                    if started.elapsed() >= config.spike_timeout {
                        kill_process_group(&mut child);
                        let _ = child.wait();
                        return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
                    }
                    if !keep_going {
                        aborted_untrusted = true;
                        kill_process_group(&mut child);
                        break;
                    }
                }
                Ok(Err(e)) => {
                    read_error = Some(format!("读取 Spike stderr 失败：{e}"));
                    kill_process_group(&mut child);
                    break;
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => continue,
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
            }
        }
    }

    let status = if stopped_by_limit || aborted_untrusted || read_error.is_some() {
        child.wait().map_err(|e| format!("等待 Spike 进程退出失败：{e}"))?
    } else {
        // 即使子进程提前关闭 stderr，仍须严格遵守 spike_timeout，绝不无限制阻塞在 wait() 或接收超时后的退出。
        loop {
            if started.elapsed() >= config.spike_timeout {
                kill_process_group(&mut child);
                let _ = child.wait();
                return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
            }
            match child.try_wait() {
                Ok(Some(status)) => {
                    if started.elapsed() >= config.spike_timeout {
                        return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
                    }
                    break status;
                }
                Ok(None) => {
                    let remaining = config.spike_timeout.saturating_sub(started.elapsed());
                    if remaining.is_zero() {
                        kill_process_group(&mut child);
                        let _ = child.wait();
                        return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
                    }
                    std::thread::sleep(remaining.min(Duration::from_millis(10)));
                }
                Err(e) => return Err(format!("等待 Spike 进程退出失败：{e}")),
            }
        }
    };
    if let Some(err) = read_error {
        return Err(err);
    }
    if !stopped_by_limit && !aborted_untrusted && !status.success() {
        return Err(format!("Spike 执行 {} 异常退出（{status}）", elf_path.display()));
    }
    Ok(observations)
}

/// 按 POSIX 逐分量语义规范化可能尚不存在的路径（先逐分量展开符号链接再处理 `..`，支持悬空符号链接与 `/a/link/../target`），
/// 用于精确识别相对/绝对路径、符号链接及尚不存在目标文件的碰撞。
fn normalize_path_for_collision(path: &Path) -> PathBuf {
    if let Ok(canon) = path.canonicalize() {
        return canon;
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")).join(path)
    };
    let mut queue: std::collections::VecDeque<std::ffi::OsString> = std::collections::VecDeque::new();
    let mut resolved = PathBuf::new();
    for comp in abs.components() {
        match comp {
            std::path::Component::RootDir => resolved.push(comp.as_os_str()),
            std::path::Component::Prefix(p) => resolved.push(p.as_os_str()),
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => queue.push_back(std::ffi::OsString::from("..")),
            std::path::Component::Normal(name) => queue.push_back(name.to_os_string()),
        }
    }
    let mut symlink_hops = 0usize;
    while let Some(part) = queue.pop_front() {
        if part == "." {
            continue;
        }
        if part == ".." {
            if let Ok(canon) = resolved.canonicalize() {
                resolved = canon;
            }
            resolved.pop();
            continue;
        }
        resolved.push(&part);
        if symlink_hops < 40 {
            if let Ok(meta) = fs::symlink_metadata(&resolved) {
                if meta.file_type().is_symlink() {
                    if let Ok(target) = fs::read_link(&resolved) {
                        symlink_hops += 1;
                        if target.is_absolute() {
                            resolved = PathBuf::new();
                            let mut front = Vec::new();
                            for c in target.components() {
                                match c {
                                    std::path::Component::RootDir => resolved.push(c.as_os_str()),
                                    std::path::Component::Prefix(p) => resolved.push(p.as_os_str()),
                                    std::path::Component::CurDir => {}
                                    std::path::Component::ParentDir => front.push(std::ffi::OsString::from("..")),
                                    std::path::Component::Normal(n) => front.push(n.to_os_string()),
                                }
                            }
                            for item in front.into_iter().rev() {
                                queue.push_front(item);
                            }
                        } else {
                            resolved.pop();
                            let mut front = Vec::new();
                            for c in target.components() {
                                match c {
                                    std::path::Component::CurDir => {}
                                    std::path::Component::ParentDir => front.push(std::ffi::OsString::from("..")),
                                    std::path::Component::Normal(n) => front.push(n.to_os_string()),
                                    _ => {}
                                }
                            }
                            for item in front.into_iter().rev() {
                                queue.push_front(item);
                            }
                        }
                        continue;
                    }
                }
            }
        }
    }
    resolved.canonicalize().unwrap_or(resolved)
}

pub(crate) fn paths_collide(a: &Path, b: &Path) -> bool {
    if a == b || normalize_path_for_collision(a) == normalize_path_for_collision(b) {
        return true;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(ma), Ok(mb)) = (fs::metadata(a), fs::metadata(b)) {
            if ma.dev() == mb.dev() && ma.ino() == mb.ino() {
                return true;
            }
        }
    }
    false
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        let Ok(c_path) = CString::new(path.as_os_str().as_bytes()) else {
            return false;
        };
        // 与内核 execvp 一致：使用 access(X_OK) 按当前进程真实 uid/gid/补充组/ACL 判定可执行权限。
        unsafe { libc::access(c_path.as_ptr(), libc::X_OK) == 0 }
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// 保守拒绝覆盖/追加已存在的多硬链接普通文件（`nlink > 1`），防止经由外部硬链接别名破坏受保护目录内的输入文件。
pub(crate) fn reject_multi_hardlink_output(output_path: &Path, label: &str) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let Ok(meta) = fs::metadata(output_path) {
            if meta.is_file() && meta.nlink() > 1 {
                return Err(format!(
                    "{label}（{}）指向存在多硬链接的普通文件（nlink={}），为防止修改受保护输入文件已拒绝写入",
                    output_path.display(),
                    meta.nlink()
                ));
            }
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (output_path, label);
    }
    Ok(())
}

/// 判断 `candidate` 是否与 `protected` 碰撞，或规范化后位于 `protected` 子树之下（拦截符号链接指向受保护子树及 `-S` 源码目录内文件），
/// 或 `protected` 位于 `candidate` 子树之下，或 `candidate` 原始未消解父路径分量中直接经过 `protected`（拦截 `<output>/campaign-stop.json/../series.jsonl` 在建目录时创建同名目录）。
pub(crate) fn path_collides_or_descends(candidate: &Path, protected: &Path) -> bool {
    if paths_collide(candidate, protected) {
        return true;
    }
    let norm_cand = normalize_path_for_collision(candidate);
    let norm_prot = normalize_path_for_collision(protected);
    if norm_cand == norm_prot || norm_cand.starts_with(&norm_prot) || norm_prot.starts_with(&norm_cand) {
        return true;
    }
    // 检查原始路径的每一级父目录分量（含 `..` 之前将由 `create_dir_all` 创建的中间分量）。
    candidate.ancestors().skip(1).any(|anc| {
        if anc.as_os_str().is_empty() {
            return false;
        }
        let norm_anc = normalize_path_for_collision(anc);
        norm_anc == norm_prot || norm_anc.starts_with(&norm_prot)
    })
}

/// 递归收集路径缓存根目录及全部嵌套叶子缓存目录中的受保护文件（遇到含 `manifest.json` 的叶子缓存目录即停止向下递归，对齐 `path_cache.rs:2096-2105`，不跟随叶子内部目录符号链接）。
pub fn collect_cache_protected_paths(root: &Path, out: &mut Vec<PathBuf>) {
    let mut stack = vec![root.to_path_buf()];
    let mut visited = HashSet::new();
    while let Some(dir) = stack.pop() {
        let canon = dir.canonicalize().unwrap_or_else(|_| dir.clone());
        if !visited.insert(canon) {
            continue;
        }
        out.push(dir.clone());
        for name in [
            "manifest.json",
            "paths.bin",
            "paths.json",
            "segments.bin",
            "segments.json",
            "provenance.json",
            "path-cache-stages.jsonl",
        ] {
            out.push(dir.join(name));
        }
        if dir.join("manifest.json").is_file() {
            // 已到达叶子缓存目录：保护目录本身（配合 `path_collides_or_descends` 拦截其下全部文件）后停止向下递归。
            continue;
        }
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else {
                    out.push(p);
                }
            }
        }
    }
}

/// 保护 TOML 配置文件及其通过 `includes = [...]` 递归引用的所有基础配置文件（沿用配置加载器的每链判环语义，按声明文件目录解析相对路径，无人工深度截断）。
pub fn collect_toml_with_includes(path: &Path, out: &mut Vec<PathBuf>) {
    fn rec(cur: &Path, active_chain: &mut HashSet<PathBuf>, out: &mut Vec<PathBuf>) {
        let canon = cur.canonicalize().unwrap_or_else(|_| cur.to_path_buf());
        if !active_chain.insert(canon.clone()) {
            return;
        }
        out.push(cur.to_path_buf());
        if let Ok(text) = fs::read_to_string(cur) {
            if let Ok(val) = text.parse::<toml::Value>() {
                if let Some(includes) = val.get("includes").and_then(|v| v.as_array()) {
                    let base_dir = cur.parent().unwrap_or_else(|| Path::new("."));
                    for inc in includes {
                        if let Some(rel) = inc.as_str() {
                            let inc_path = Path::new(rel);
                            let resolved =
                                if inc_path.is_absolute() { inc_path.to_path_buf() } else { base_dir.join(inc_path) };
                            rec(&resolved, active_chain, out);
                        }
                    }
                }
            }
        }
        active_chain.remove(&canon);
    }
    let mut active_chain = HashSet::new();
    rec(path, &mut active_chain, out);
}

pub(crate) fn resolve_all_executables_in_path(bin: &Path) -> Vec<PathBuf> {
    if bin.components().count() > 1 {
        return vec![bin.to_path_buf()];
    }
    let Some(path_var) = std::env::var_os("PATH") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if is_executable_file(&candidate) {
            found.push(candidate);
        }
    }
    found
}

fn validate_output_not_colliding(
    output_path: &Path,
    label: &str,
    manifest_path: &Path,
    entries: &[ReplayManifestEntry],
    protected_paths: &[PathBuf],
    spike_bin: &Path,
    other_output: Option<&Path>,
) -> Result<(), String> {
    reject_multi_hardlink_output(output_path, label)?;
    if let Some(other) = other_output {
        if path_collides_or_descends(output_path, other) {
            return Err(format!(
                "{label} 与另一输出路径存在碰撞或父子路径冲突（{}），请指定不同路径",
                output_path.display()
            ));
        }
    }
    if paths_collide(manifest_path, output_path) {
        return Err(format!("{label} 不得覆盖输入清单 {}", manifest_path.display()));
    }
    if paths_collide(spike_bin, output_path)
        || resolve_all_executables_in_path(spike_bin).iter().any(|p| paths_collide(p, output_path))
    {
        return Err(format!("{label} 不得覆盖 Spike 可执行文件 {}", spike_bin.display()));
    }
    for protected in protected_paths {
        if path_collides_or_descends(output_path, protected) {
            return Err(format!("{label} 不得覆盖受保护的输入路径 {}", protected.display()));
        }
    }
    for entry in entries {
        if paths_collide(&entry.elf, output_path) {
            return Err(format!("{label} 不得覆盖输入 ELF {}", entry.elf.display()));
        }
    }
    Ok(())
}

/// `isarch replay-dag-cov` 主入口（全程零 Z3）：加载清单 -> 逐 ELF 流式运行 Spike & 具体求值 -> 写出 JSONL（可选 `--interval` 分桶）。
pub fn run_replay_dag_cov<B: BV>(
    config: &ReplayDagCovConfig,
    resident_paths: &[ResidentPath<B>],
    shared: &SharedState<B>,
    xlen: u32,
    pc_tracking_verified: bool,
) -> Result<(Vec<OfflineElfTagRecord>, DagCoverageReport, ReplayEvalDiagnostics), String> {
    let ts_path_opt = if let Some(interval) = config.interval_secs {
        if !interval.is_finite() || interval <= 0.0 {
            return Err(format!("--interval 必须为有限正数，收到 {interval}"));
        }
        let ts_path = config.resolved_timeseries_output();
        if path_collides_or_descends(&config.output_path, &ts_path) {
            return Err(format!(
                "--replay-output 与时间序列输出路径存在碰撞或父子路径冲突（{}），请指定不同路径",
                config.output_path.display()
            ));
        }
        if paths_collide(&config.manifest_path, &ts_path) {
            return Err(format!("时间序列输出路径不得覆盖输入清单 {}", config.manifest_path.display()));
        }
        Some(ts_path)
    } else {
        None
    };
    if paths_collide(&config.manifest_path, &config.output_path) {
        return Err(format!("--replay-output 不得覆盖输入清单 {}", config.manifest_path.display()));
    }
    let manifest_text = fs::read_to_string(&config.manifest_path)
        .map_err(|e| format!("读取重放清单 {} 失败：{e}", config.manifest_path.display()))?;
    let entries = parse_replay_manifest(&manifest_text)?;
    if let Some(interval_secs) = config.interval_secs {
        let mut timestamps = Vec::with_capacity(entries.len());
        for entry in &entries {
            match entry.ts {
                Some(ts) if ts.is_finite() && ts >= 0.0 => timestamps.push(ts),
                Some(ts) => {
                    return Err(format!("启用 --interval 时清单条目 {} 的时间戳无效（{ts}）", entry.id));
                }
                None => {
                    return Err(format!(
                        "启用 --interval 时清单条目 {} 缺少时间戳（ts），请提供含时间戳的清单或省略 --interval",
                        entry.id
                    ));
                }
            }
        }
        validate_replay_timeseries_bounds(&timestamps, interval_secs)?;
    }
    validate_output_not_colliding(
        &config.output_path,
        "--replay-output",
        &config.manifest_path,
        &entries,
        &config.protected_paths,
        &config.spike_bin,
        ts_path_opt.as_deref(),
    )?;
    if let Some(ts_path) = &ts_path_opt {
        validate_output_not_colliding(
            ts_path,
            "时间序列输出路径",
            &config.manifest_path,
            &entries,
            &config.protected_paths,
            &config.spike_bin,
            Some(&config.output_path),
        )?;
    }

    let tracker = DagCoverageTracker::from_resident_paths(resident_paths)?;
    let mut tagger = OfflineDagCovTagger::new(tracker);
    let evaluator = OfflineReplayEvaluator::new_with_tracking(resident_paths, Some(shared), pc_tracking_verified);
    let mut diag = ReplayEvalDiagnostics::default();
    let mut records = Vec::with_capacity(entries.len());

    if let Some(parent) = config.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("创建输出目录 {} 失败：{e}", parent.display()))?;
        }
    }
    // 创建父目录后、打开输出文件前再次校验真实路径身份（防止通过新建目录 + `..` / 符号链接截断输入文件）。
    validate_output_not_colliding(
        &config.output_path,
        "--replay-output",
        &config.manifest_path,
        &entries,
        &config.protected_paths,
        &config.spike_bin,
        ts_path_opt.as_deref(),
    )?;
    let mut out_file = File::create(&config.output_path)
        .map_err(|e| format!("创建输出文件 {} 失败：{e}", config.output_path.display()))?;

    for entry in &entries {
        let observations = match load_elf_initial_memory(&entry.elf) {
            Ok(initial_mem) => {
                let mut rolling = SpikeRollingState::new_with_isa(xlen, initial_mem, &config.spike_isa);
                match stream_spike_and_evaluate(config, &entry.elf, &evaluator, &mut rolling, &mut diag) {
                    Ok(obs) => obs,
                    Err(err) => {
                        diag.spike_failures += 1;
                        eprintln!("警告：Spike 重放失败（{}）：{err}", entry.elf.display());
                        Vec::new()
                    }
                }
            }
            Err(err) => {
                diag.spike_failures += 1;
                eprintln!("警告：跳过无效 ELF {}（{err}）", entry.elf.display());
                Vec::new()
            }
        };
        let record = tagger.tag_elf(&entry.id, entry.ts, entry.elf.display().to_string(), &observations);
        let line = serde_json::to_string(&record).map_err(|e| format!("序列化打标记录失败：{e}"))?;
        writeln!(out_file, "{line}").map_err(|e| format!("写入打标输出失败：{e}"))?;
        records.push(record);
    }
    out_file.flush().map_err(|e| format!("刷新打标输出失败：{e}"))?;

    if let Some(interval_secs) = config.interval_secs {
        let buckets = aggregate_replay_timeseries(&records, interval_secs)?;
        let ts_path = config.resolved_timeseries_output();
        if let Some(parent) = ts_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| format!("创建分桶输出目录 {} 失败：{e}", parent.display()))?;
            }
        }
        validate_output_not_colliding(
            &ts_path,
            "时间序列输出路径",
            &config.manifest_path,
            &entries,
            &config.protected_paths,
            &config.spike_bin,
            Some(&config.output_path),
        )?;
        let mut ts_file =
            File::create(&ts_path).map_err(|e| format!("创建分桶输出文件 {} 失败：{e}", ts_path.display()))?;
        for point in &buckets {
            let line = serde_json::to_string(point).map_err(|e| format!("序列化时间分桶点失败：{e}"))?;
            writeln!(ts_file, "{line}").map_err(|e| format!("写入时间分桶输出失败：{e}"))?;
        }
        ts_file.flush().map_err(|e| format!("刷新时间分桶输出失败：{e}"))?;
    }

    let report = tagger.report();
    Ok((records, report, diag))
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::smtlib::FPUnary;

    #[test]
    fn spike_commitlog_parser_supports_contiguous_and_space_padded_registers_and_diagnoses_unparsed() {
        let log = "\
core   0: 3 0x0000000080000000 (0x00500093) x 1 0x0000000000000005
core   0: 3 0x0000000080000004 (0x00108133) x2  0x000000000000000a
core   0: 3 0x0000000080000008 (0x00202023) mem 0x0000000080001000 0x0000000a
core   0: 3 0x000000008000000c (0x30001073) c768_mstatus 0x0000000a00000000 f 3 0x00000000000000ff
core   0: 3 0x0000000080000010 (0x0001) x0 0xdeadbeef unknown_tok
core   0: exception trap_illegal_instruction, epc 0x0000000080000012
";
        let mut rolling = SpikeRollingState::new(64, BTreeMap::new());
        let mut lines = Vec::new();
        for l in log.lines() {
            if let Some(parsed) = parse_spike_commit_line(l) {
                let pre = rolling.prestate_for_line(&parsed);
                lines.push((parsed.clone(), pre.registers));
                rolling.apply_commits(&parsed.commits);
            }
        }
        assert_eq!(lines.len(), 5);
        // Step 0: before x 1 = 5 commit, x1 == 0.
        assert_eq!(lines[0].1.get("x1"), Some(&ConcreteInputVal::Bits { value: 0, width: 64 }));
        // Step 1: space-padded `x 1 0x5` was applied -> x1 == 5!
        assert_eq!(lines[1].1.get("x1"), Some(&ConcreteInputVal::Bits { value: 5, width: 64 }));
        assert_eq!(lines[1].1.get("x2"), Some(&ConcreteInputVal::Bits { value: 0, width: 64 }));
        // Step 2: x2 == 10.
        assert_eq!(lines[2].1.get("x2"), Some(&ConcreteInputVal::Bits { value: 10, width: 64 }));
        // Step 4: sees f 3 = 0xff, mstatus, x0 remains 0, and unparsed token is diagnosed.
        assert_eq!(lines[4].1.get("f3"), Some(&ConcreteInputVal::Bits { value: 0xff, width: 64 }));
        assert_eq!(
            lines[4].1.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x0000_000a_0000_0000, width: 64 })
        );
        assert_eq!(lines[4].1.get("x0"), Some(&ConcreteInputVal::Bits { value: 0, width: 64 }));
        assert_eq!(lines[4].0.unparsed_commits, 1);
        assert_eq!(rolling.memory.get(&0x8000_1000), Some(&0x0a));
    }

    #[test]
    fn static_encoding_mask_preserves_opcode_across_symbolic_concat_and_32bit_segments() {
        // 1. Symbolic Concat encoding for ADD (opcode 0x33, funct7=0, funct3=0) must NOT match ADDI (0x00500093)!
        let rs2 = Sym::from_u32(1);
        let rs1 = Sym::from_u32(2);
        let rd = Sym::from_u32(3);
        let enc_sym = Sym::from_u32(4);
        let mut sym_lengths = HashMap::from([(rs2, 5u32), (rs1, 5), (rd, 5), (enc_sym, 32)]);
        let mut defs = HashMap::new();
        // Concat(0:7, Concat(rs2:5, Concat(rs1:5, Concat(0:3, Concat(rd:5, 0x33:7)))))
        let add_enc = Exp::Concat(
            Box::new(bits64(0, 7)),
            Box::new(Exp::Concat(
                Box::new(Exp::Var(rs2)),
                Box::new(Exp::Concat(
                    Box::new(Exp::Var(rs1)),
                    Box::new(Exp::Concat(
                        Box::new(bits64(0, 3)),
                        Box::new(Exp::Concat(Box::new(Exp::Var(rd)), Box::new(bits64(0x33, 7)))),
                    )),
                )),
            )),
        );
        defs.insert(enc_sym, add_enc);
        let mask = extract_static_encoding_mask::<B64>(&Val::Symbolic(enc_sym), &defs, &sym_lengths).unwrap();
        assert_eq!(mask.width, 32);
        assert_eq!(mask.fixed_mask, 0xfe00_707f);
        assert_eq!(mask.fixed_value, 0x0000_0033);
        assert!(mask.matches(0x0010_8133, 32)); // add x2, x1, x1
        assert!(!mask.matches(0x0050_0093, 32)); // addi x1, x0, 5 MUST NOT match ADD!

        // 2. Single 32-bit MixedBits concrete segment & ZeroExtend(0, 32-bit) must never panic on shift!
        let full_32: Val<B64> = Val::MixedBits(vec![BitsSegment::Concrete(B64::new(0x0000_0013, 32))]);
        let m32 = extract_static_encoding_mask(&full_32, &defs, &sym_lengths).unwrap();
        assert_eq!(m32.fixed_mask, u32::MAX);
        assert_eq!(m32.fixed_value, 0x0000_0013);

        let zext_sym = Sym::from_u32(10);
        sym_lengths.insert(zext_sym, 32);
        defs.insert(zext_sym, Exp::ZeroExtend(0, Box::new(bits64(0x0000_0013, 32))));
        let mz = extract_static_encoding_mask::<B64>(&Val::Symbolic(zext_sym), &defs, &sym_lengths).unwrap();
        assert_eq!(mz.fixed_mask, u32::MAX);
        assert_eq!(mz.fixed_value, 0x0000_0013);
    }

    #[test]
    fn concrete_evaluator_rejects_def_conflict_handles_deep_chain_and_reports_unsupported() {
        // 1. Deep 5000-node acyclic DefineConst chain must evaluate iteratively without stack overflow!
        let mut defs = HashMap::new();
        let base = Sym::from_u32(0);
        for i in 1..=5000u32 {
            defs.insert(
                Sym::from_u32(i),
                Exp::Bvadd(Box::new(Exp::Var(Sym::from_u32(i - 1))), Box::new(bits64(1, 64))),
            );
        }
        let mut env = HashMap::new();
        env.insert(base, bits64(10, 64));
        let mut eval = ConcreteEvaluator::new(&defs, env);
        assert_eq!(eval.eval_sym(Sym::from_u32(5000)), ConcreteEvalResult::Value(bits64(5010, 64)));

        // 2. Unbound & Unsupported explicitly reported.
        let s_missing = Sym::from_u32(99_999);
        assert_eq!(eval.eval_bool(&Exp::Var(s_missing)), Err(ConcreteEvalResult::Unbound(s_missing)));
        let fp_exp = Exp::FPUnary(FPUnary::IsNaN, Box::new(Exp::Var(base)));
        assert_eq!(eval.eval_bool(&fp_exp), Err(ConcreteEvalResult::Unsupported("floating_point_op")));
        let app_exp = Exp::App(Sym::from_u32(5), vec![Exp::Var(base)]);
        assert_eq!(eval.eval_bool(&app_exp), Err(ConcreteEvalResult::Unsupported("uninterpreted_app")));
    }

    #[test]
    fn path_evaluator_rejects_def_conflict_concrete_prestate_mismatch_execution_error_and_ambiguity() {
        // Counterexample from Astra P1 #2: x = 1, DefineConst(y, x + 1), Assert(y == 3) MUST be rejected!
        let x = Sym::from_u32(1);
        let y = Sym::from_u32(2);
        let defs = HashMap::from([(y, Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(bits64(1, 64))))]);
        let enc_fixed: Val<B64> = Val::Bits(B64::new(0x0050_0093, 32));
        let compiled_conflict = CompiledResidentPath::<B64> {
            clause_id: "CONFLICT".into(),
            signature: 1,
            is_non_normal_terminal: false,
            result_outcome: CompiledOutcome::AlwaysRetire,
            pc_independent: false,
            encoding_mask: Some(StaticEncodingMask { width: 32, fixed_mask: 0x7f, fixed_value: 0x13 }),
            defs,
            sym_lengths: HashMap::from([(x, 64), (y, 64)]),
            sym_bools: HashSet::new(),
            sym_enums: HashMap::new(),
            sym_array_val_bits: HashMap::new(),
            enum_members_by_name: HashMap::new(),
            enum_names_by_member: HashMap::new(),
            asserts: vec![Exp::Eq(Box::new(Exp::Var(y)), Box::new(bits64(3, 64)))],
            pre: BTreeMap::from([("$encoding".into(), enc_fixed.clone()), ("x1".into(), Val::Symbolic(x))]),
            traced_unread_regs: HashSet::new(),
            mem_events: Vec::new(),
            exclusive_write_syms: Vec::new(),
            preorder_guards: Vec::new(),
        };
        let empty_mem = BTreeMap::new();
        let step = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(compiled_conflict.evaluate_step(&step), Ok(None));

        // Counterexample from Astra P1 #4: concrete prestate x1=5 vs observed x1=7 MUST be rejected!
        let compiled_concrete_pre = CompiledResidentPath::<B64> {
            clause_id: "CONC_PRE".into(),
            signature: 2,
            is_non_normal_terminal: false,
            result_outcome: CompiledOutcome::AlwaysRetire,
            pc_independent: false,
            encoding_mask: Some(StaticEncodingMask { width: 32, fixed_mask: 0x7f, fixed_value: 0x13 }),
            defs: HashMap::new(),
            sym_lengths: HashMap::new(),
            sym_bools: HashSet::new(),
            sym_enums: HashMap::new(),
            sym_array_val_bits: HashMap::new(),
            enum_members_by_name: HashMap::new(),
            enum_names_by_member: HashMap::new(),
            asserts: Vec::new(),
            pre: BTreeMap::from([("$encoding".into(), enc_fixed.clone()), ("x1".into(), Val::Bits(B64::new(5, 64)))]),
            traced_unread_regs: HashSet::new(),
            mem_events: Vec::new(),
            exclusive_write_syms: Vec::new(),
            preorder_guards: Vec::new(),
        };
        let step_mismatch = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 7, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(compiled_concrete_pre.evaluate_step(&step_mismatch), Ok(None));

        // Missing `$encoding` in legacy path prestate MUST return Unsupported rather than accepting any encoding!
        let compiled_no_enc = CompiledResidentPath::<B64> { pre: BTreeMap::new(), ..compiled_concrete_pre.clone() };
        assert_eq!(
            compiled_no_enc.evaluate_step(&step_mismatch),
            Err(ConcreteEvalResult::Unsupported("missing_encoding_prestate"))
        );

        // Counterexample from Astra P1 #5: ExecutionError excluded, and ambiguous 2-path match rejected & diagnosed!
        let p_err = CompiledResidentPath::<B64> { is_non_normal_terminal: true, ..compiled_concrete_pre };
        let p_ok1 = CompiledResidentPath::<B64> {
            clause_id: "OK1".into(),
            signature: 10,
            is_non_normal_terminal: false,
            result_outcome: CompiledOutcome::AlwaysRetire,
            pc_independent: false,
            encoding_mask: Some(StaticEncodingMask { width: 32, fixed_mask: 0x7f, fixed_value: 0x13 }),
            defs: HashMap::new(),
            sym_lengths: HashMap::new(),
            sym_bools: HashSet::new(),
            sym_enums: HashMap::new(),
            sym_array_val_bits: HashMap::new(),
            enum_members_by_name: HashMap::new(),
            enum_names_by_member: HashMap::new(),
            asserts: Vec::new(),
            pre: BTreeMap::from([("$encoding".into(), enc_fixed.clone())]),
            traced_unread_regs: HashSet::new(),
            mem_events: Vec::new(),
            exclusive_write_syms: Vec::new(),
            preorder_guards: Vec::new(),
        };
        let p_ok2 = CompiledResidentPath::<B64> {
            clause_id: "OK2".into(),
            signature: 11,
            is_non_normal_terminal: false,
            result_outcome: CompiledOutcome::AlwaysRetire,
            pc_independent: false,
            encoding_mask: Some(StaticEncodingMask { width: 32, fixed_mask: 0x7f, fixed_value: 0x13 }),
            defs: HashMap::new(),
            sym_lengths: HashMap::new(),
            sym_bools: HashSet::new(),
            sym_enums: HashMap::new(),
            sym_array_val_bits: HashMap::new(),
            enum_members_by_name: HashMap::new(),
            enum_names_by_member: HashMap::new(),
            asserts: Vec::new(),
            pre: BTreeMap::from([("$encoding".into(), enc_fixed)]),
            traced_unread_regs: HashSet::new(),
            mem_events: Vec::new(),
            exclusive_write_syms: Vec::new(),
            preorder_guards: Vec::new(),
        };
        let eval_ambig = OfflineReplayEvaluator { paths: vec![p_err, p_ok1, p_ok2] };
        let mut diag = ReplayEvalDiagnostics::default();
        assert_eq!(eval_ambig.evaluate_single_step(&step_mismatch, &mut diag), None);
        assert_eq!(diag.ambiguous_steps, 1);
        assert_eq!(diag.matched_steps, 0);
    }

    #[test]
    fn stream_spike_enforces_timeout_even_when_child_closes_stderr_early() {
        let dir = std::env::temp_dir().join(format!(
            "isla-replay-timeout-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        let mock_spike = dir.join("mock_spike.sh");
        fs::write(&mock_spike, "#!/bin/sh\nexec 2>&-\nsleep 2\nexit 0\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&mock_spike).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&mock_spike, perms).unwrap();
        }
        let dummy_elf = dir.join("dummy.elf");
        fs::write(&dummy_elf, b"").unwrap();
        let config = ReplayDagCovConfig {
            manifest_path: dir.join("m.txt"),
            output_path: dir.join("out.jsonl"),
            interval_secs: None,
            timeseries_output_path: None,
            spike_bin: mock_spike,
            spike_isa: "rv64gc".into(),
            spike_timeout: Duration::from_millis(120),
            max_steps_per_elf: 100,
            protected_paths: Vec::new(),
        };
        let evaluator = OfflineReplayEvaluator::<B64> { paths: Vec::new() };
        let mut rolling = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag = ReplayEvalDiagnostics::default();
        let started = Instant::now();
        let res = stream_spike_and_evaluate(&config, &dummy_elf, &evaluator, &mut rolling, &mut diag);
        assert!(res.is_err(), "提前关闭 stderr 但超时的子进程必须返回超时错误");
        assert!(started.elapsed() < Duration::from_millis(800), "超时控制不得等满子进程的 2s 睡眠");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn array_select_word_stride_store_forwarding_and_pc_relocation_work_without_z3() {
        let word_arr = Sym::from_u32(10);
        let tag_arr = Sym::from_u32(12);
        let read_sym = Sym::from_u32(11);
        let defs = HashMap::new();
        // 1. 生产 sequential.rs 64-bit word 数组（索引为 address >> 3）：8 字节小端 0x0102030405060708 位于 0x80001000。
        let mut mem = BTreeMap::new();
        let expected_word: u64 = 0x0102_0304_0506_0708;
        for b in 0..8u64 {
            mem.insert(0x8000_1000 + b, ((expected_word >> (b * 8)) & 0xff) as u8);
        }
        let arr_bits = HashMap::from([(word_arr, 64u32), (tag_arr, 1u32)]);
        let mut eval = ConcreteEvaluator::with_memory(&defs, HashMap::new(), &mem, &arr_bits);
        let word_idx = bits64(0x8000_1000u64 >> 3, 61);
        let sel_word = Exp::Select(Box::new(Exp::Var(word_arr)), Box::new(word_idx.clone()));
        assert_eq!(eval.eval_exp(&sel_word), ConcreteEvalResult::Value(bits64(expected_word, 64)));
        // 1-bit tag 数组必须返回 Unsupported，绝不误判。
        let sel_tag = Exp::Select(Box::new(Exp::Var(tag_arr)), Box::new(bits64(0x8000_1000, 64)));
        assert_eq!(eval.eval_exp(&sel_tag), ConcreteEvalResult::Unsupported("unsupported_array_val_width"));

        // 2. 步内写后读字节前递（WriteMem -> ReadMem）+ PC 相关路径拒绝重定位 + PC 无关路径允许重定位。
        let enc_fixed: Val<B64> = Val::Bits(B64::new(0x0050_0093, 32));
        let path_pc_dep = CompiledResidentPath::<B64> {
            clause_id: "AUIPC".into(),
            signature: 1,
            is_non_normal_terminal: false,
            result_outcome: CompiledOutcome::AlwaysRetire,
            pc_independent: false,
            encoding_mask: Some(StaticEncodingMask { width: 32, fixed_mask: 0x7f, fixed_value: 0x13 }),
            defs: HashMap::new(),
            sym_lengths: HashMap::from([(read_sym, 8)]),
            sym_bools: HashSet::new(),
            sym_enums: HashMap::new(),
            sym_array_val_bits: arr_bits.clone(),
            enum_members_by_name: HashMap::new(),
            enum_names_by_member: HashMap::new(),
            asserts: vec![Exp::Eq(Box::new(Exp::Var(read_sym)), Box::new(bits64(0xaa, 8)))],
            pre: BTreeMap::from([
                ("$encoding".into(), enc_fixed.clone()),
                ("PC".into(), Val::Bits(B64::new(0x8000_0000, 64))),
            ]),
            traced_unread_regs: HashSet::new(),
            mem_events: vec![
                CompiledMemEvent::Write {
                    data_exp: bits64(0xaa, 8),
                    addr_exp: bits64(0x8000_1000, 64),
                    guard_exp: Exp::Bool(true),
                    bytes: 1,
                    exclusive_sym: None,
                },
                CompiledMemEvent::Read {
                    value: CompiledMemReadValue::Symbolic(read_sym),
                    addr_exp: bits64(0x8000_1000, 64),
                    guard_exp: Exp::Bool(true),
                    bytes: 1,
                },
            ],
            exclusive_write_syms: Vec::new(),
            preorder_guards: Vec::new(),
        };
        let step_reloc = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([("PC".into(), ConcreteInputVal::Bits { value: 0x8000_0040, width: 64 })]),
            relocatable_regs: BTreeSet::from(["PC".into()]),
            memory: &mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        // PC 相关路径（pc_independent = false）在不同 PC 下必须拒绝！
        assert_eq!(path_pc_dep.evaluate_step(&step_reloc), Ok(None));

        // PC 无关路径（pc_independent = true）在同一条件下通过步内写后读前递（0xaa）成功命中！
        let path_pc_indep = CompiledResidentPath::<B64> { pc_independent: true, ..path_pc_dep };
        assert_eq!(path_pc_indep.evaluate_step(&step_reloc), Ok(Some(DagClassKey::new("AUIPC", 1, ""))));
    }

    #[test]
    fn r5_fixes_cover_path_collision_pc_proof_pinned_csr_exclusive_write_and_mem_guard_abbrev() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::ir::Symtab;
        use isla_lib::smt::{checkpoint, smtlib::Ty, Config, Context, ReadOpts, Solver, WriteOpts};

        // 1. P1 #1: `new/../input.elf` 含未创建目录与 `..` 时必须被识别为与 `input.elf` 冲突！
        let dir = std::env::temp_dir().join(format!(
            "isla-replay-collision-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        let input_elf = dir.join("input.elf");
        fs::write(&input_elf, b"elf-content").unwrap();
        let sneaky_out = dir.join("nonexistent_subdir").join("..").join("input.elf");
        assert!(paths_collide(&input_elf, &sneaky_out), "new/../input.elf 必须识别为与 input.elf 冲突");
        let _ = fs::remove_dir_all(&dir);

        // 2. P1 #2: 真实 `CompiledResidentPath::from_resident` 静态 PC 无关性判定（复用 path_cache 规则）。
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let pc_enc = zencode::encode("PC");
        let next_pc_enc = zencode::encode("nextPC");
        let mut symtab = Symtab::new();
        let pc_sym_name = symtab.intern(&pc_enc);
        let _next_pc_sym_name = symtab.intern(&next_pc_enc);
        let shared = SharedState::<B64>::empty(symtab);
        let context = Context::new(Config::new());

        // 2a. 真正 PC 无关路径：trace 中 entry_events 之后不读写 PC/nextPC，post 未修改，old_next - old_pc == 4。
        let mut solver_indep = Solver::<B64>::new(&context);
        let pc_val = Val::Bits(B64::new(0x8000_0000, 64));
        let next_pc_val = Val::Bits(B64::new(0x8000_0004, 64));
        let indep_resident = ResidentPath {
            coverage: Default::default(),
            clause_id: "ADDI".into(),
            signature: 7,
            checkpoint: checkpoint(&mut solver_indep),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("PC".into(), pc_val.clone()),
                    ("nextPC".into(), next_pc_val.clone()),
                ]
                .into(),
                post: [("PC".into(), pc_val.clone()), ("nextPC".into(), next_pc_val.clone())].into(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let compiled_indep = CompiledResidentPath::from_resident(&indep_resident, Some(&shared), true);
        assert!(compiled_indep.pc_independent, "已验证跟踪配置且未读写 PC/nextPC 的顺序路径应判定为 PC 无关");
        // 未验证跟踪配置（旧缓存缺少 untraced_registers 快照）时必须禁止重定位！
        let compiled_unverified = CompiledResidentPath::from_resident(&indep_resident, Some(&shared), false);
        assert!(!compiled_unverified.pc_independent, "缺少 untraced_registers 快照时必须禁止 PC 重定位");
        // 后态改写 PC 时必须禁止重定位！
        let mut post_mod_resident = indep_resident.clone();
        post_mod_resident.path.post.insert("PC".into(), Val::Bits(B64::new(0x8000_0008, 64)));
        let compiled_post_mod = CompiledResidentPath::from_resident(&post_mod_resident, Some(&shared), true);
        assert!(!compiled_post_mod.pc_independent, "后态改写 PC 的路径必须判定为 PC 相关并拒绝重定位");

        // 2b. PC 相关路径（如 AUIPC）：trace 在 entry_events 之后包含 ReadReg(PC)，即使断言中没有完整 PC 字面量也必须判定为 PC 相关！
        let mut solver_dep = Solver::<B64>::new(&context);
        solver_dep.add_event(Event::ReadReg(pc_sym_name, Vec::new(), pc_val.clone()));
        let dep_resident = ResidentPath { checkpoint: checkpoint(&mut solver_dep), ..indep_resident.clone() };
        let compiled_dep = CompiledResidentPath::from_resident(&dep_resident, Some(&shared), true);
        assert!(!compiled_dep.pc_independent, "body 读取 PC 的路径必须判定为 PC 相关并拒绝重定位");

        // 3. P1 #3 + P2 #4 + P2 #5:
        //    - 全位固定 CSR `Eq(Bvand(Var(misa), all_ones), pinned)` 在无 CSR 写入时自动绑定；
        //    - 部分掩码 `Bvand` 绝不猜测；
        //    - 守卫缩写 `Eq(Var(g_abbr), x1 == 1)` 在访存事件求值前生效；
        //    - 失败的独占写（SC: opts.is_exclusive() == true, value == false）不进入 local_writes，后续 ReadMem 读到原始内存 0x55！
        let mut solver_m = Solver::<B64>::new(&context);
        let loc = SourceLoc::unknown();
        let misa_sym = solver_m.declare_const(Ty::BitVec(64), loc);
        let x1_sym = solver_m.declare_const(Ty::BitVec(64), loc);
        let g_abbr = solver_m.declare_const(Ty::Bool, loc);
        let sc_ok = solver_m.declare_const(Ty::Bool, loc);
        let read_sym = solver_m.declare_const(Ty::BitVec(8), loc);
        let pinned_misa: u64 = 0x8000_0000_0014_112d;
        // misa 全位固定断言（完全复现 target.rs:402-407 形态）
        solver_m.assert(Exp::Eq(
            Box::new(Exp::Bvand(Box::new(Exp::Var(misa_sym)), Box::new(bits64(u64::MAX, 64)))),
            Box::new(bits64(pinned_misa, 64)),
        ));
        // 守卫缩写（完全复现 smt.rs:4432-4436 形态）
        solver_m.assert(Exp::Eq(
            Box::new(Exp::Var(g_abbr)),
            Box::new(Exp::Eq(Box::new(Exp::Var(x1_sym)), Box::new(bits64(1, 64)))),
        ));
        // 独占写失败：sc_ok == false
        solver_m.assert(Exp::Eq(Box::new(Exp::Var(sc_ok)), Box::new(Exp::Bool(false))));
        // ReadMem 结果必须等于原始内存 0x55（证明失败的 SC 0xAA 没有前递进来！）
        solver_m.assert(Exp::Eq(Box::new(Exp::Var(read_sym)), Box::new(bits64(0x55, 8))));

        let excl_write = Event::WriteMem {
            value: sc_ok,
            write_kind: Val::Unit,
            address: Val::Bits(B64::new(0x8000_2000, 64)),
            data: Val::Bits(B64::new(0xaa, 8)),
            bytes: 1,
            tag_value: None,
            opts: WriteOpts::exclusive(),
            region: "ram",
        };
        let guarded_read = Event::ReadMem {
            value: Val::Symbolic(read_sym),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0x8000_2000, 64)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "ram",
        };
        let m_resident = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_TEST".into(),
            signature: 99,
            checkpoint: checkpoint(&mut solver_m),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))), ("x1".into(), Val::Symbolic(x1_sym))]
                    .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![excl_write, guarded_read],
                memory_guards: [(0, Exp::Var(g_abbr)), (1, Exp::Var(g_abbr))].into(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let compiled_m = CompiledResidentPath::from_resident(&m_resident, Some(&shared), true);
        let mem = BTreeMap::from([(0x8000_2000u64, 0x55u8)]);
        let step = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &mem,
            exclusive_write_succeeded: Some(false),
            exclusive_write_commit: None,
        };
        assert_eq!(
            compiled_m.evaluate_step(&step),
            Ok(Some(DagClassKey::new("SC_TEST", 99, ""))),
            "全位固定 misa + 访存前守卫缩写 + 失败独占写不前递 均应精确通过"
        );

        // 部分掩码 `Bvand(Var(partial), 0xff) == 0x55` 绝不猜测未固定高位，必须保持 Unbound！
        let partial_sym = Sym::from_u32(77);
        let mut compiled_partial = compiled_m;
        compiled_partial.sym_lengths.insert(partial_sym, 64);
        compiled_partial.asserts.push(Exp::Eq(
            Box::new(Exp::Bvand(Box::new(Exp::Var(partial_sym)), Box::new(bits64(0xff, 64)))),
            Box::new(bits64(0x55, 64)),
        ));
        assert_eq!(compiled_partial.evaluate_step(&step), Err(ConcreteEvalResult::Unbound(partial_sym)));
    }

    #[test]
    fn r6_fixes_cover_untraced_restore_protected_cache_bare_sc_ok_chained_read_guard_and_empty_manifest() {
        use isla_lib::executor::path_cache::NameEnvironment;
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::executor::RegionMergeRecord;
        use isla_lib::ir::{regions::RegionPoint, Symtab, TOP_LEVEL_LET};
        use isla_lib::smt::{checkpoint, smtlib::Ty, Config, Context, ReadOpts, Solver, WriteOpts};
        use std::sync::Arc;

        // 1. P1 #1: NameEnvironment 保存并恢复 untraced_registers；无快照时 has_verified_untraced_registers() == false。
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let pc_enc = zencode::encode("PC");
        let next_pc_enc = zencode::encode("nextPC");
        let mut symtab = Symtab::new();
        let pc_name = symtab.intern(&pc_enc);
        let _next_pc_name = symtab.intern(&next_pc_enc);
        let mut shared_orig = SharedState::<B64>::empty(symtab);
        shared_orig.untraced_registers.insert(pc_name);
        let env_legacy = NameEnvironment::capture(&shared_orig.symtab, &shared_orig.type_info);
        assert!(!env_legacy.has_verified_untraced_registers());
        let env_with_untraced = NameEnvironment::capture_with_untraced(
            &shared_orig.symtab,
            &shared_orig.type_info,
            &shared_orig.untraced_registers,
        );
        assert!(env_with_untraced.has_verified_untraced_registers());
        let restored = env_with_untraced.restore::<B64>();
        assert!(restored.untraced_registers.contains(&pc_name), "恢复后必须保留 PC 在 untraced_registers 中");

        // 2. P2 #3 + P2 #4: 默认内存模型裸 `Assert(Var(sc_ok))` 成功独占写前递 + 步内先 ReadMem 后触发守卫缩写再 ReadMem。
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let loc = SourceLoc::unknown();
        let sc_ok = solver.declare_const(Ty::Bool, loc);
        let r1_sym = solver.declare_const(Ty::BitVec(8), loc);
        let g_after_r1 = solver.declare_const(Ty::Bool, loc);
        let r2_sym = solver.declare_const(Ty::BitVec(8), loc);
        // 裸 Assert(Var(sc_ok)) 表示默认数组模型中独占写成功
        solver.assert(Exp::Var(sc_ok));
        // 守卫缩写依赖第一次 ReadMem 的结果 r1_sym
        solver.assert(Exp::Eq(
            Box::new(Exp::Var(g_after_r1)),
            Box::new(Exp::Eq(Box::new(Exp::Var(r1_sym)), Box::new(bits64(0xaa, 8)))),
        ));
        solver.assert(Exp::Eq(Box::new(Exp::Var(r2_sym)), Box::new(bits64(0xbb, 8))));
        let sc_write = Event::WriteMem {
            value: sc_ok,
            write_kind: Val::Unit,
            address: Val::Bits(B64::new(0x8000_3000, 64)),
            data: Val::Bits(B64::new(0xaa, 8)),
            bytes: 1,
            tag_value: None,
            opts: WriteOpts::exclusive(),
            region: "ram",
        };
        let read1 = Event::ReadMem {
            value: Val::Symbolic(r1_sym),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0x8000_3000, 64)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "ram",
        };
        let read2 = Event::ReadMem {
            value: Val::Symbolic(r2_sym),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0x8000_3008, 64)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "ram",
        };
        let resident = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_CHAIN".into(),
            signature: 5,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![sc_write, read1, read2],
                memory_guards: [(2, Exp::Var(g_after_r1))].into(),
                register_write_guards: Default::default(),
            },
            records: vec![RegionMergeRecord {
                record_id: 1,
                parent_record: None,
                arm: "root",
                function: TOP_LEVEL_LET,
                branch_pc: 0,
                join: RegionPoint::FunctionExit,
                condition: sc_ok,
                source_loc: loc,
                depth: 0,
                outcome: RegionRecordOutcome::Merged,
                value_symbols: Arc::new(HashSet::new()),
                input_symbols: Arc::new(HashSet::new()),
                single_arm_reads: Arc::from([]),
                memory_reads: Arc::from([]),
            }]
            .into(),
            pure_definitions: Vec::new(),
        };
        let compiled = CompiledResidentPath::from_resident(&resident, Some(&restored), true);
        let mem = BTreeMap::from([(0x8000_3000u64, 0x11u8), (0x8000_3008u64, 0xbbu8)]);
        let step = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &mem,
            exclusive_write_succeeded: Some(true),
            exclusive_write_commit: None,
        };
        assert_eq!(
            compiled.evaluate_step(&step),
            Ok(Some(DagClassKey::new("SC_CHAIN", 5, "1"))),
            "裸 Assert(Var(sc_ok)) 独占写前递 + 步内先读后用守卫缩写 均应精确命中"
        );
        let step_sc_fail = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &mem,
            exclusive_write_succeeded: Some(false),
            exclusive_write_commit: None,
        };
        assert_eq!(compiled.evaluate_step(&step_sc_fail), Ok(None), "失败 SC 不得点亮成功守卫臂");

        // 3. P1 #2 + P2 #6: 保护缓存 manifest.json 不被截断 + 空清单返回真实 total_guards = 2！
        let dir = std::env::temp_dir().join(format!(
            "isla-replay-r6-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        let cache_manifest = dir.join("manifest.json");
        fs::write(&cache_manifest, b"{\"keep\":true}").unwrap();
        let empty_manifest = dir.join("empty.manifest");
        fs::write(&empty_manifest, "# comment only\n\n").unwrap();
        let bad_cfg = ReplayDagCovConfig {
            manifest_path: empty_manifest.clone(),
            output_path: cache_manifest.clone(),
            interval_secs: None,
            timeseries_output_path: None,
            spike_bin: PathBuf::from("spike"),
            spike_isa: "rv64gc".into(),
            spike_timeout: Duration::from_secs(1),
            max_steps_per_elf: 10,
            protected_paths: vec![cache_manifest.clone()],
        };
        let err = run_replay_dag_cov(&bad_cfg, &[resident.clone()], &restored, 64, true).unwrap_err();
        assert!(err.contains("受保护"), "覆盖缓存文件必须被拒绝：{err}");
        assert_eq!(fs::read(&cache_manifest).unwrap(), b"{\"keep\":true}", "缓存文件绝不能被截断");

        let ok_cfg = ReplayDagCovConfig { output_path: dir.join("out.jsonl"), ..bad_cfg };
        let (records, report, _diag) = run_replay_dag_cov(&ok_cfg, &[resident], &restored, 64, true).unwrap();
        assert!(records.is_empty());
        assert_eq!(report.covered_guards(), 0);
        assert_eq!(report.total_guards(), 2, "空重放清单也必须返回真实 total_guards = 2");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r7_fixes_cover_concrete_readmem_mixedbits_reg_long_chain_and_protected_spike() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::ir::{BitsSegment, Symtab};
        use isla_lib::smt::{checkpoint, smtlib::Ty, Config, Context, ReadOpts, Solver};

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let context = Context::new(Config::new());
        let loc = SourceLoc::unknown();

        // 1. P1 #3: 具体 ReadMem（期望字节 0xAA），实际内存为 0x55 必须拒绝，0xAA 才接纳。
        let mut solver1 = Solver::<B64>::new(&context);
        let read_concrete = Event::ReadMem {
            value: Val::Bits(B64::new(0xaa, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0x1000, 64)),
            bytes: 1,
            tag_value: None,
            opts: ReadOpts::default(),
            region: "ram",
        };
        let res1 = ResidentPath {
            coverage: Default::default(),
            clause_id: "LOAD_CONC".into(),
            signature: 1,
            checkpoint: checkpoint(&mut solver1),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![read_concrete],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c1 = CompiledResidentPath::from_resident(&res1, Some(&shared), true);
        let mem_wrong = BTreeMap::from([(0x1000u64, 0x55u8)]);
        let mem_right = BTreeMap::from([(0x1000u64, 0xaau8)]);
        assert_eq!(
            c1.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem_wrong,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(None),
            "具体 ReadMem 字节不匹配（0x55 != 0xAA）必须拒绝"
        );
        assert_eq!(
            c1.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem_right,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("LOAD_CONC", 1, "")))
        );

        // 2. P2 #3: 普通寄存器 MixedBits([Concrete(0xff:8), Symbolic(s:56)]) 高 8 位冲突必须拒绝，匹配时绑定低 56 位。
        let mut solver2 = Solver::<B64>::new(&context);
        let low_sym = solver2.declare_const(Ty::BitVec(56), loc);
        solver2.assert(Exp::Eq(Box::new(Exp::Var(low_sym)), Box::new(bits64(0x1234, 56))));
        let res2 = ResidentPath {
            coverage: Default::default(),
            clause_id: "MIXED_REG".into(),
            signature: 2,
            checkpoint: checkpoint(&mut solver2),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    (
                        "x1".into(),
                        Val::MixedBits(vec![BitsSegment::Concrete(B64::new(0xff, 8)), BitsSegment::Symbolic(low_sym)]),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c2 = CompiledResidentPath::from_resident(&res2, Some(&shared), true);
        let empty_mem = BTreeMap::new();
        assert_eq!(
            c2.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::from([(
                    "x1".into(),
                    ConcreteInputVal::Bits { value: 0x0000_0000_0000_1234, width: 64 }
                )]),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(None),
            "MixedBits 寄存器高 8 位混凝土位段不匹配必须拒绝"
        );
        assert_eq!(
            c2.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::from([(
                    "x1".into(),
                    ConcreteInputVal::Bits { value: 0xff00_0000_0000_1234, width: 64 }
                )]),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("MIXED_REG", 2, "")))
        );

        // 3. P2 #4: 5 跳反向依赖链 g1=g2, g2=g3, g3=g4, g4=g5, g5=(r1==0xAA) 必须在 ReadMem 后完全收敛。
        let mut solver3 = Solver::<B64>::new(&context);
        let r1 = solver3.declare_const(Ty::BitVec(8), loc);
        let r2 = solver3.declare_const(Ty::BitVec(8), loc);
        let g1 = solver3.declare_const(Ty::Bool, loc);
        let g2 = solver3.declare_const(Ty::Bool, loc);
        let g3 = solver3.declare_const(Ty::Bool, loc);
        let g4 = solver3.declare_const(Ty::Bool, loc);
        let g5 = solver3.declare_const(Ty::Bool, loc);
        solver3.assert(Exp::Eq(Box::new(Exp::Var(g1)), Box::new(Exp::Var(g2))));
        solver3.assert(Exp::Eq(Box::new(Exp::Var(g2)), Box::new(Exp::Var(g3))));
        solver3.assert(Exp::Eq(Box::new(Exp::Var(g3)), Box::new(Exp::Var(g4))));
        solver3.assert(Exp::Eq(Box::new(Exp::Var(g4)), Box::new(Exp::Var(g5))));
        solver3.assert(Exp::Eq(
            Box::new(Exp::Var(g5)),
            Box::new(Exp::Eq(Box::new(Exp::Var(r1)), Box::new(bits64(0xaa, 8)))),
        ));
        solver3.assert(Exp::Eq(Box::new(Exp::Var(r2)), Box::new(bits64(0xbb, 8))));
        let res3 = ResidentPath {
            coverage: Default::default(),
            clause_id: "LONG_CHAIN".into(),
            signature: 3,
            checkpoint: checkpoint(&mut solver3),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![
                    Event::ReadMem {
                        value: Val::Symbolic(r1),
                        read_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1000, 64)),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    },
                    Event::ReadMem {
                        value: Val::Symbolic(r2),
                        read_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1008, 64)),
                        bytes: 1,
                        tag_value: None,
                        opts: ReadOpts::default(),
                        region: "ram",
                    },
                ],
                memory_guards: [(1, Exp::Var(g1))].into(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c3 = CompiledResidentPath::from_resident(&res3, Some(&shared), true);
        let mem3 = BTreeMap::from([(0x1000u64, 0xaau8), (0x1008u64, 0xbbu8)]);
        assert_eq!(
            c3.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem3,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("LONG_CHAIN", 3, "")))
        );

        // 4. P1 #2: 离线输出不得覆盖 spike_bin 可执行文件。
        let dir = std::env::temp_dir().join(format!(
            "isla-replay-r7-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        fs::create_dir_all(&dir).unwrap();
        let fake_spike = dir.join("spike");
        fs::write(&fake_spike, b"#!/bin/sh\nexit 0\n").unwrap();
        let empty_manifest = dir.join("empty.manifest");
        fs::write(&empty_manifest, "").unwrap();
        let cfg_spike_collision = ReplayDagCovConfig {
            manifest_path: empty_manifest,
            output_path: fake_spike.clone(),
            interval_secs: None,
            timeseries_output_path: None,
            spike_bin: fake_spike.clone(),
            spike_isa: "rv64gc".into(),
            spike_timeout: Duration::from_secs(1),
            max_steps_per_elf: 10,
            protected_paths: Vec::new(),
        };
        let err = run_replay_dag_cov(&cfg_spike_collision, &[res1], &shared, 64, true).unwrap_err();
        assert!(err.contains("Spike"), "覆盖 spike 可执行文件必须被拒绝：{err}");
        assert_eq!(fs::read(&fake_spike).unwrap(), b"#!/bin/sh\nexit 0\n");

        // 5. r8 P2 #2 + r9 P2 #2: 悬空符号链接及 `/a/link/../campaign-stop.json` 组合路径必须识别碰撞。
        #[cfg(unix)]
        {
            let non_existent_target = dir.join("campaign-stop.json");
            let dangling_link = dir.join("series-link");
            std::os::unix::fs::symlink(&non_existent_target, &dangling_link).unwrap();
            assert!(
                paths_collide(&dangling_link, &non_existent_target),
                "悬空符号链接必须被识别为与尚未创建的目标文件碰撞"
            );
            let sub_dir = dir.join("sub");
            let other_dir = dir.join("other");
            fs::create_dir_all(&sub_dir).unwrap();
            fs::create_dir_all(&other_dir).unwrap();
            let dir_link = other_dir.join("link");
            std::os::unix::fs::symlink(&sub_dir, &dir_link).unwrap();
            let via_link_dotdot = dir_link.join("..").join("campaign-stop.json");
            assert!(
                paths_collide(&via_link_dotdot, &non_existent_target),
                "经由符号链接 + `..` 指向尚不存在的目标文件必须识别碰撞"
            );
        }
        let _ = fs::remove_dir_all(&dir);

        // 5b. r9 P1 #4: 未绑定的活跃 ReadMem 缺少内存字节时必须返回 Unsupported，绝不误接纳。
        let mut solver_missing = Solver::<B64>::new(&context);
        let r_free = solver_missing.declare_const(Ty::BitVec(8), loc);
        let res_missing = ResidentPath {
            coverage: Default::default(),
            clause_id: "FREE_READ_MISS".into(),
            signature: 7,
            checkpoint: checkpoint(&mut solver_missing),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(r_free),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x2000, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_missing = CompiledResidentPath::from_resident(&res_missing, Some(&shared), true);
        assert_eq!(
            c_missing.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Err(ConcreteEvalResult::Unsupported("missing_mem_read_bytes")),
            "活跃自由 ReadMem 缺少内存字节时必须返回 Unsupported，不得误命中"
        );

        // 6. r8 P1 #3: DefineConst 已定义的 ReadMem 符号必须仍与实际内存比对 + >16 字节访存返回 Unsupported。
        let mut solver_def_read = Solver::<B64>::new(&context);
        let r_def = solver_def_read.define_const(bits64(0xaa, 8), loc);
        let res_def_read = ResidentPath {
            coverage: Default::default(),
            clause_id: "DEF_READ".into(),
            signature: 4,
            checkpoint: checkpoint(&mut solver_def_read),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(r_def),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_def_read = CompiledResidentPath::from_resident(&res_def_read, Some(&shared), true);
        assert_eq!(
            c_def_read.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem_wrong,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(None),
            "DefineConst 约束为 0xAA 的 ReadMem 在实际内存为 0x55 时必须拒绝"
        );
        assert_eq!(
            c_def_read.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem_right,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("DEF_READ", 4, "")))
        );

        let mut solver_wide = Solver::<B64>::new(&context);
        let r_wide = solver_wide.declare_const(Ty::BitVec(256), loc);
        let res_wide = ResidentPath {
            coverage: Default::default(),
            clause_id: "WIDE_READ".into(),
            signature: 5,
            checkpoint: checkpoint(&mut solver_wide),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(r_wide),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    bytes: 32,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_wide = CompiledResidentPath::from_resident(&res_wide, Some(&shared), true);
        assert!(matches!(
            c_wide.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &mem_right,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Err(ConcreteEvalResult::Unsupported("unsupported_mem_read_width_gt_16"))
        ));

        // 7. r8 P2 #3: MixedBits 含 DefineConst 派生位段（Extract(55, 0, x2)）必须推断位宽并完成派生前态校验。
        let mut solver_mb_def = Solver::<B64>::new(&context);
        let x2_sym = solver_mb_def.declare_const(Ty::BitVec(64), loc);
        let derived_low = solver_mb_def.define_const(Exp::Extract(55, 0, Box::new(Exp::Var(x2_sym))), loc);
        let res_mb_def = ResidentPath {
            coverage: Default::default(),
            clause_id: "MIXED_DEF".into(),
            signature: 6,
            checkpoint: checkpoint(&mut solver_mb_def),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("x2".into(), Val::Symbolic(x2_sym)),
                    (
                        "x1".into(),
                        Val::MixedBits(vec![
                            BitsSegment::Concrete(B64::new(0xff, 8)),
                            BitsSegment::Symbolic(derived_low),
                        ]),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_mb_def = CompiledResidentPath::from_resident(&res_mb_def, Some(&shared), true);
        assert_eq!(
            c_mb_def.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::from([
                    ("x1".into(), ConcreteInputVal::Bits { value: 0xff00_0000_0000_1234, width: 64 }),
                    ("x2".into(), ConcreteInputVal::Bits { value: 0xaa00_0000_0000_1234, width: 64 }),
                ]),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("MIXED_DEF", 6, "")))
        );
    }

    #[test]
    fn r18_fixes_trap_csr_invalidation_guarded_free_sym_mstatush_and_narrow_select() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        // 1. P1 #1: Spike 异常入口行识别与受影响 CSR 失效。
        assert!(is_spike_exception_line("core   0: exception trap_machine_ecall, epc 0x0000000080000004"));
        assert!(!is_spike_exception_line("core   0: 3 0x0000000080000004 (0x00000073)"));
        let mut rolling = SpikeRollingState::new(64, BTreeMap::new());
        rolling.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x8), SpikeCommit::Csr("fcsr".into(), 0x20)]);
        assert_eq!(rolling.csrs.get("mstatus"), Some(&0x8));
        rolling.invalidate_trap_affected_csrs();
        assert!(!rolling.csrs.contains_key("mstatus"));
        assert!(!rolling.partial_csrs.contains_key("mstatus"));
        assert_eq!(rolling.csrs.get("fcsr"), Some(&0x20));

        // 2. P2 #4: RV32 mstatus / mstatush 按高低半部累计，合并为 64 位 Sail mstatus。
        let mut rv32 = SpikeRollingState::new(32, BTreeMap::new());
        rv32.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0)]);
        assert!(!rv32.csrs.contains_key("mstatus"));
        assert_eq!(rv32.partial_csrs.get("mstatus"), Some(&(0x0000_0000_ffff_ffff, 0)));
        rv32.apply_commits(&[SpikeCommit::Csr("mstatush".into(), 0x200)]);
        assert!(!rv32.partial_csrs.contains_key("mstatus"));
        assert_eq!(rv32.csrs.get("mstatus"), Some(&(0x200u64 << 32)));
        let line = SpikeCommitLine {
            privilege: 3,
            pc: 0x8000_0000,
            encoding: 0x0000_0013,
            width: 32,
            commits: Vec::new(),
            unparsed_commits: 0,
        };
        let pre = rv32.prestate_for_line(&line);
        assert_eq!(pre.registers.get("mstatus"), Some(&ConcreteInputVal::Bits { value: 0x200u64 << 32, width: 64 }));

        // 3. P2 #5: Extract(7, 0, Select(mem, idx)) 仅要求被提取字节存在，不要求同字其余 7 字节存在。
        let mem_arr = Sym::from_u32(900);
        let mem_idx = bits64(0x8000_1000 / 8, 64);
        let mut mem = BTreeMap::new();
        mem.insert(0x8000_1000, 0xaa);
        let defs = HashMap::new();
        let arr_bits = HashMap::from([(mem_arr, 64u32)]);
        let mut eval = ConcreteEvaluator::with_memory(&defs, HashMap::new(), &mem, &arr_bits);
        let extract_low =
            Exp::Extract(7, 0, Box::new(Exp::Select(Box::new(Exp::Var(mem_arr)), Box::new(mem_idx.clone()))));
        assert_eq!(eval.eval_exp(&extract_low), ConcreteEvalResult::Value(bits64(0xaa, 8)));
        // 缺失的相邻字节（bit 15..8）仍必须返回 Unbound，绝不猜值。
        let extract_missing =
            Exp::Extract(15, 8, Box::new(Exp::Select(Box::new(Exp::Var(mem_arr)), Box::new(mem_idx))));
        assert_eq!(eval.eval_exp(&extract_missing), ConcreteEvalResult::Unbound(mem_arr));

        // 4. P2 #2: Val::Guarded 选中分支中的自由符号必须绑定并可供后续断言/守卫使用。
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Config, Context, Solver};
        let context = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&context);
        let g_sym = solver.define_const(Exp::Bool(true), loc);
        let s_sym = solver.declare_const(Ty::BitVec(64), loc);
        solver.assert_eq(Exp::Var(s_sym), bits64(5, 64));
        let res_guarded = ResidentPath {
            coverage: Default::default(),
            clause_id: "GUARDED_FREE".into(),
            signature: 42,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("x1".into(), Val::Guarded(g_sym, Box::new((Val::Symbolic(s_sym), Val::Poison)))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let compiled = CompiledResidentPath::from_resident(&res_guarded, None, true);
        let empty_mem = BTreeMap::new();
        assert_eq!(
            compiled.evaluate_step(&ConcreteStepInput {
                encoding: 0x0050_0093,
                width: 32,
                registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 5, width: 64 })]),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("GUARDED_FREE", 42, "")))
        );
    }

    #[test]
    fn r19b_fixes_invalidated_csr_no_rebind_cache_order_lshr_zero_pad_and_stream_limit() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Config, Context, Solver};

        // 1. P1 #1: 异常失效 CSR（ConcreteInputVal::Unknown）禁止被路径断言反向绑定。
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&context);
        let mepc_sym = solver.declare_const(Ty::BitVec(64), loc);
        solver.assert_eq(Exp::Var(mepc_sym), bits64(0x8000_0000, 64));
        let res_trap = ResidentPath {
            coverage: Default::default(),
            clause_id: "TRAP_MEPC".into(),
            signature: 77,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x3020_0073, 32))),
                    ("mepc".into(), Val::Symbolic(mepc_sym)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let mut rolling = SpikeRollingState::new(64, BTreeMap::new());
        rolling.apply_commits(&[SpikeCommit::Csr("mepc".into(), 0x8000_0000)]);
        rolling.invalidate_trap_affected_csrs();
        let line = SpikeCommitLine {
            privilege: 3,
            pc: 0x8000_0010,
            encoding: 0x3020_0073,
            width: 32,
            commits: Vec::new(),
            unparsed_commits: 0,
        };
        let pre = rolling.prestate_for_line(&line);
        assert_eq!(pre.registers.get("mepc"), Some(&ConcreteInputVal::Unknown));
        let compiled_trap = CompiledResidentPath::from_resident(&res_trap, None, true);
        assert_eq!(compiled_trap.evaluate_step(&pre), Err(ConcreteEvalResult::Unbound(mepc_sym)));

        // 2. P2 #4 & #5: 整字 Unbound 缓存不得污染后续窄切片，且右移跨零填充边界仅需实际有效字节。
        let mem_arr = Sym::from_u32(901);
        let w_sym = Sym::from_u32(902);
        let mem_idx = bits64(0x8000_1000 / 8, 64);
        let defs = HashMap::from([(w_sym, Exp::Select(Box::new(Exp::Var(mem_arr)), Box::new(mem_idx)))]);
        let arr_bits = HashMap::from([(mem_arr, 64u32)]);
        let mem_lo = BTreeMap::from([(0x8000_1000u64, 0xaau8)]);
        let mut eval_lo = ConcreteEvaluator::with_memory(&defs, HashMap::new(), &mem_lo, &arr_bits);
        // 先求整字得到 Unbound 并写入 cache
        assert_eq!(eval_lo.eval_sym(w_sym), ConcreteEvalResult::Unbound(mem_arr));
        // 再求窄切片 Extract(7, 0, Var(w_sym)) 仍必须穿透 Unbound 缓存成功返回 0xaa
        let slice_lo = Exp::Extract(7, 0, Box::new(Exp::Var(w_sym)));
        assert_eq!(eval_lo.eval_exp(&slice_lo), ConcreteEvalResult::Value(bits64(0xaa, 8)));

        // 右移 60 位取低 8 位（仅最高字节 0x8000_1007 = 0xab 存在）-> 结果 0x0a
        let mem_hi = BTreeMap::from([(0x8000_1007u64, 0xabu8)]);
        let mut eval_hi = ConcreteEvaluator::with_memory(&defs, HashMap::new(), &mem_hi, &arr_bits);
        let lshr_slice = Exp::Extract(7, 0, Box::new(Exp::Bvlshr(Box::new(Exp::Var(w_sym)), Box::new(bits64(60, 64)))));
        assert_eq!(eval_hi.eval_exp(&lshr_slice), ConcreteEvalResult::Value(bits64(0x0a, 8)));

        // 3. P2 #6: evaluate_commitlog_stream 达到 max_steps 后不得再多读一行。
        struct FailingSecondRead {
            reads: usize,
        }
        impl std::io::Read for FailingSecondRead {
            fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
                if self.reads == 0 {
                    self.reads += 1;
                    let line = b"core   0: 3 0x0000000080000000 (0x00000013)\n";
                    buf[..line.len()].copy_from_slice(line);
                    Ok(line.len())
                } else {
                    Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "should not read past max_steps"))
                }
            }
        }
        let empty_eval = OfflineReplayEvaluator::<B64>::new(&[], None);
        let mut r_stream = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag = ReplayEvalDiagnostics::default();
        let res = empty_eval.evaluate_commitlog_stream(
            std::io::BufReader::new(FailingSecondRead { reads: 0 }),
            &mut r_stream,
            1,
            &mut diag,
        );
        assert!(res.is_ok(), "达到 max_steps 后不应继续读取第二行：{res:?}");

        // 4. r20 P1-1/P1-2/P1-3: Guarded 失效 CSR、DefineConst 派生失效 CSR、RV32 部分写回 mstatus 均不得被断言反向绑定。
        let mut s_p1 = Solver::<B64>::new(&context);
        let g_true = s_p1.define_const(Exp::Bool(true), loc);
        let s_free = s_p1.declare_const(Ty::BitVec(64), loc);
        let d_alias = s_p1.define_const(Exp::Var(s_free), loc);
        s_p1.assert_eq(Exp::Var(s_free), bits64(0x0000_0200_0000_0000, 64));
        let res_p1 = ResidentPath {
            coverage: Default::default(),
            clause_id: "TRAP_DERIVED_GUARDED".into(),
            signature: 88,
            checkpoint: checkpoint(&mut s_p1),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x3020_0073, 32))),
                    ("mstatus".into(), Val::Guarded(g_true, Box::new((Val::Symbolic(d_alias), Val::Poison)))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_p1 = CompiledResidentPath::from_resident(&res_p1, None, true);
        let mut rv32_trap = SpikeRollingState::new(32, BTreeMap::new());
        rv32_trap.invalidate_trap_affected_csrs();
        rv32_trap.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0)]);
        let pre_rv32_partial = rv32_trap.prestate_for_line(&line);
        assert_eq!(
            c_p1.evaluate_step(&pre_rv32_partial),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // 5. r20 P2-3: 跨字 Concat(word1, word0) 窄切片 Extract(71, 56, ...) 仅需 0x1007 与 0x1008 两字节。
        let arr2 = Sym::from_u32(910);
        let w0 = Exp::Select(Box::new(Exp::Var(arr2)), Box::new(bits64(0x1000 / 8, 64)));
        let w1 = Exp::Select(Box::new(Exp::Var(arr2)), Box::new(bits64(0x1008 / 8, 64)));
        let cross_extract = Exp::Extract(71, 56, Box::new(Exp::Concat(Box::new(w1), Box::new(w0))));
        let defs_empty = HashMap::new();
        let arr2_bits = HashMap::from([(arr2, 64u32)]);
        let mem_cross = BTreeMap::from([(0x1007u64, 0x34u8), (0x1008u64, 0x12u8)]);
        let mut eval_cross = ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_cross, &arr2_bits);
        assert_eq!(eval_cross.eval_exp(&cross_extract), ConcreteEvalResult::Value(bits64(0x1234, 16)));

        // 6. r21 P2-1: 写后读部分写掩码 (old & keep) | data 跨字切片（仅 0x1008 在初始内存，0x1007 由 Store 写入）。
        let store_word = Exp::Bvor(
            Box::new(Exp::Bvand(
                Box::new(Exp::Select(Box::new(Exp::Var(arr2)), Box::new(bits64(0x1000 / 8, 64)))),
                Box::new(bits64(0x00ff_ffff_ffff_ffff, 64)),
            )),
            Box::new(bits64(0x3400_0000_0000_0000, 64)),
        );
        let stored_arr = Exp::Store(Box::new(Exp::Var(arr2)), Box::new(bits64(0x1000 / 8, 64)), Box::new(store_word));
        let sw0 = Exp::Select(Box::new(stored_arr.clone()), Box::new(bits64(0x1000 / 8, 64)));
        let sw1 = Exp::Select(Box::new(stored_arr), Box::new(bits64(0x1008 / 8, 64)));
        let store_cross = Exp::Extract(71, 56, Box::new(Exp::Concat(Box::new(sw1), Box::new(sw0))));
        let mem_only_hi = BTreeMap::from([(0x1008u64, 0x12u8)]);
        let mut eval_store_cross =
            ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_only_hi, &arr2_bits);
        assert_eq!(eval_store_cross.eval_exp(&store_cross), ConcreteEvalResult::Value(bits64(0x1234, 16)));

        // 7. r21 P2-3: PartialBits 已知位支持独立切片求值，未知位仍返回 Unbound。
        let psym = Sym::from_u32(920);
        let mut eval_partial = ConcreteEvaluator::new(&defs_empty, HashMap::new());
        eval_partial.set_partial_sym_known(&HashMap::from([(psym, (0x0000_0000_ffff_ffffu64, 0x8u64))]));
        assert_eq!(
            eval_partial.eval_exp(&Exp::Extract(3, 3, Box::new(Exp::Var(psym)))),
            ConcreteEvalResult::Value(bits64(1, 1))
        );
        assert_eq!(
            eval_partial.eval_exp(&Exp::Extract(41, 41, Box::new(Exp::Var(psym)))),
            ConcreteEvalResult::Unbound(psym)
        );

        // 8. r22 P2-1: 部分掩码 0xff00 仅覆盖低字节，高字节读旧内存 0x1001=0x12，不得读取缺失的 0x1000。
        let partial_mask_word = Exp::Bvor(
            Box::new(Exp::Bvand(
                Box::new(Exp::Select(Box::new(Exp::Var(arr2)), Box::new(bits64(0x1000 / 8, 64)))),
                Box::new(bits64(0xffff_ffff_ffff_ff00, 64)),
            )),
            Box::new(bits64(0x34, 64)),
        );
        let mem_only_b1 = BTreeMap::from([(0x1001u64, 0x12u8)]);
        let mut eval_pm = ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_only_b1, &arr2_bits);
        assert_eq!(
            eval_pm.eval_exp(&Exp::Extract(15, 0, Box::new(partial_mask_word))),
            ConcreteEvalResult::Value(bits64(0x1234, 16))
        );

        // 9. r22 P2-4: 共享 DAG 定义链 s_i = Bvor(s_{i-1}, s_{i-1}) 切片求值经 slice_cache 线性完成。
        let mut dag_defs = HashMap::new();
        dag_defs.insert(Sym::from_u32(1000), bits64(0x5a, 64));
        for i in 1..=30u32 {
            let prev = Sym::from_u32(1000 + i - 1);
            dag_defs.insert(Sym::from_u32(1000 + i), Exp::Bvor(Box::new(Exp::Var(prev)), Box::new(Exp::Var(prev))));
        }
        let mut eval_dag = ConcreteEvaluator::new(&dag_defs, HashMap::new());
        assert_eq!(
            eval_dag.eval_exp(&Exp::Extract(7, 0, Box::new(Exp::Var(Sym::from_u32(1030))))),
            ConcreteEvalResult::Value(bits64(0x5a, 8))
        );

        // 10. r24 P1-1/P1-2: RV32 menvcfg/menvcfgh 64 位合并 + 计数器 CSR（minstret）标记 Unknown。
        let mut rv32_env = SpikeRollingState::new(32, BTreeMap::new());
        rv32_env.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 0),
            SpikeCommit::Csr("menvcfgh".into(), 0x8000_0000),
            SpikeCommit::Csr("minstret".into(), 0),
        ]);
        let pre_env = rv32_env.prestate_for_line(&line);
        assert_eq!(
            pre_env.registers.get("menvcfg"),
            Some(&ConcreteInputVal::Bits { value: 0x8000_0000_0000_0000, width: 64 })
        );
        assert_eq!(pre_env.registers.get("minstret"), Some(&ConcreteInputVal::Unknown));

        // 11. r24 P2-1/P2-2/P2-3: 嵌套 Extract 合并 + 自由符号声明位宽 Concat 切片 + Extract 拆分立即数编码绑定。
        let nested_ext = Exp::Extract(
            7,
            0,
            Box::new(Exp::Extract(31, 0, Box::new(Exp::Select(Box::new(Exp::Var(arr2)), Box::new(bits64(0, 64)))))),
        );
        let mem_zero = BTreeMap::from([(0u64, 0xaau8)]);
        let mut eval_nested = ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_zero, &arr2_bits);
        assert_eq!(eval_nested.eval_exp(&nested_ext), ConcreteEvalResult::Value(bits64(0xaa, 8)));

        let free_lo = Sym::from_u32(1100);
        let sym_lens = HashMap::from([(free_lo, 8u32)]);
        let mut eval_concat_free = ConcreteEvaluator::new(&defs_empty, HashMap::new());
        eval_concat_free.set_sym_lengths(&sym_lens);
        assert_eq!(
            eval_concat_free.eval_exp(&Exp::Extract(
                15,
                8,
                Box::new(Exp::Concat(Box::new(bits64(0xab, 8)), Box::new(Exp::Var(free_lo))))
            )),
            ConcreteEvalResult::Value(bits64(0xab, 8))
        );

        let imm_sym = Sym::from_u32(1200);
        let hi_sym = Sym::from_u32(1201);
        let lo_sym = Sym::from_u32(1202);
        let enc_defs = HashMap::from([
            (hi_sym, Exp::Extract(11, 5, Box::new(Exp::Var(imm_sym)))),
            (lo_sym, Exp::Extract(4, 0, Box::new(Exp::Var(imm_sym)))),
        ]);
        let enc_lens = HashMap::from([(imm_sym, 12u32)]);
        let enc_val: Val<B64> = Val::MixedBits(vec![
            BitsSegment::Symbolic(hi_sym),
            BitsSegment::Concrete(B64::new(0x02, 5)),
            BitsSegment::Concrete(B64::new(0x01, 5)),
            BitsSegment::Concrete(B64::new(0x2, 3)),
            BitsSegment::Symbolic(lo_sym),
            BitsSegment::Concrete(B64::new(0x23, 7)),
        ]);
        let mut enc_env = HashMap::new();
        let mut enc_partial = HashMap::new();
        assert_eq!(
            bind_encoding_bits(
                &enc_val,
                0x0020_a223,
                32,
                &enc_defs,
                &enc_lens,
                &HashMap::new(),
                &mut enc_env,
                &mut enc_partial
            ),
            Ok(())
        );
        assert_eq!(enc_env.get(&imm_sym), Some(&bits64(4, 12)));

        // 12. r25 P1-1/P1-2/P2-2/P2-3: mcycleh 同步失效 mcycle；mcyclecfg/mcyclecfgh 合并；嵌套 Extract 不掩盖内层越界；set_sym_lengths 清缓存。
        let mut rv32_r25 = SpikeRollingState::new(32, BTreeMap::new());
        rv32_r25.apply_commits(&[
            SpikeCommit::Csr("mcycleh".into(), 1),
            SpikeCommit::Csr("mcyclecfg".into(), 0),
            SpikeCommit::Csr("mcyclecfgh".into(), 0x4000_0000),
        ]);
        let pre_r25 = rv32_r25.prestate_for_line(&line);
        assert_eq!(pre_r25.registers.get("mcycle"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(
            pre_r25.registers.get("mcyclecfg"),
            Some(&ConcreteInputVal::Bits { value: 0x4000_0000_0000_0000, width: 64 })
        );
        let oob_nested = Exp::Extract(7, 0, Box::new(Exp::Extract(15, 0, Box::new(bits64(0xaa, 8)))));
        let mut eval_oob = ConcreteEvaluator::new(&defs_empty, HashMap::new());
        assert_eq!(eval_oob.eval_exp(&oob_nested), ConcreteEvalResult::Unsupported("oob_extract"));

        // 13. r27/r28 回归：RV64 mhpmevent3/mhpmcounter3 失效原名；sstatus/sie/mideleg 共享位失效；
        // DefineConst 包装等式断言恢复 JAL/BTYPE 最低位 0；未观测寄存器禁止被断言反向推断；越界静态/动态 Extract 诊断。
        let mut rv64_r27 = SpikeRollingState::new(64, BTreeMap::new());
        rv64_r27.apply_commits(&[
            SpikeCommit::Csr("mhpmevent3".into(), 1),
            SpikeCommit::Csr("mhpmcounter3".into(), 1),
            SpikeCommit::Csr("mstatus".into(), 0),
            SpikeCommit::Csr("sstatus".into(), 2),
            SpikeCommit::Csr("mideleg".into(), 0x2),
            SpikeCommit::Csr("mie".into(), 0x2),
            SpikeCommit::Csr("sie".into(), 0x0),
        ]);
        let pre_r27 = rv64_r27.prestate_for_line(&line);
        assert_eq!(pre_r27.registers.get("mhpmevent"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_r27.registers.get("mhpmcounter"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_r27.registers.get("hpmcounter"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_r27.registers.get("mstatus"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_r27.registers.get("mie"), Some(&ConcreteInputVal::Unknown));

        // 静态编码掩码越界 Extract(79, 64, bits64(0xaa, 8)) 不得移位溢出 panic，应返回 None。
        let oob_enc_exp = Exp::Extract(79, 64, Box::new(bits64(0xaa, 8)));
        assert_eq!(exp_encoding_mask(&oob_enc_exp, &defs_empty, &HashMap::new(), 0), None);

        // DefineConst 包装等式断言恢复 BTYPE 13 位立即数最低位 0。
        let empty_mem = BTreeMap::new();
        let mut s_btype = Solver::<B64>::new(&context);
        let b_imm = s_btype.declare_const(Ty::BitVec(13), loc);
        let b_hi = s_btype.define_const(Exp::Extract(12, 1, Box::new(Exp::Var(b_imm))), loc);
        let b_lo = s_btype.define_const(Exp::Extract(0, 0, Box::new(Exp::Var(b_imm))), loc);
        let b_ok = s_btype.define_const(Exp::Eq(Box::new(Exp::Var(b_lo)), Box::new(bits64(0, 1))), loc);
        s_btype.assert(Exp::Var(b_ok));
        let res_btype = ResidentPath {
            coverage: Default::default(),
            clause_id: "BTYPE_DEF_EQ".into(),
            signature: 99,
            checkpoint: checkpoint(&mut s_btype),
            path: SamplePath {
                terminal: Default::default(),
                pre: [(
                    "$encoding".into(),
                    Val::MixedBits(vec![BitsSegment::Symbolic(b_hi), BitsSegment::Concrete(B64::new(0x0_0063, 20))]),
                )]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_btype = CompiledResidentPath::from_resident(&res_btype, None, true);
        assert_eq!(
            c_btype.evaluate_step(&ConcreteStepInput {
                encoding: (0x004u32 << 20) | 0x0_0063,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Ok(Some(DagClassKey::new("BTYPE_DEF_EQ", 99, "")))
        );

        // 未观测寄存器前态禁止被顶层 DefineConst 断言反向推断。
        let mut s_unobs = Solver::<B64>::new(&context);
        let u_ms = s_unobs.declare_const(Ty::BitVec(64), loc);
        let u_ok = s_unobs
            .define_const(Exp::Eq(Box::new(Exp::Extract(3, 3, Box::new(Exp::Var(u_ms)))), Box::new(bits64(1, 1))), loc);
        s_unobs.assert(Exp::Var(u_ok));
        let res_unobs = ResidentPath {
            coverage: Default::default(),
            clause_id: "UNOBS_CSR".into(),
            signature: 100,
            checkpoint: checkpoint(&mut s_unobs),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mstatus".into(), Val::Symbolic(u_ms)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_unobs = CompiledResidentPath::from_resident(&res_unobs, None, true);
        assert_eq!(
            c_unobs.evaluate_step(&ConcreteStepInput {
                encoding: 0x0000_0013,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Err(ConcreteEvalResult::Unbound(u_ms))
        );

        // 越界断言 Extract(8, 8, x:8) == #b1 不得写入部分已知位并须返回 oob_extract。
        let mut s_oob_assert = Solver::<B64>::new(&context);
        let x8_sym = s_oob_assert.declare_const(Ty::BitVec(8), loc);
        let res_oob_assert = ResidentPath {
            coverage: Default::default(),
            clause_id: "OOB_EXTRACT_ASSERT".into(),
            signature: 101,
            checkpoint: checkpoint(&mut s_oob_assert),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let mut c_oob_assert = CompiledResidentPath::from_resident(&res_oob_assert, None, true);
        c_oob_assert
            .asserts
            .push(Exp::Eq(Box::new(Exp::Extract(8, 8, Box::new(Exp::Var(x8_sym)))), Box::new(bits64(1, 1))));
        assert_eq!(
            c_oob_assert.evaluate_step(&ConcreteStepInput {
                encoding: 0x0000_0013,
                width: 32,
                registers: BTreeMap::new(),
                relocatable_regs: BTreeSet::new(),
                memory: &empty_mem,
                exclusive_write_succeeded: None,
                exclusive_write_commit: None,
            }),
            Err(ConcreteEvalResult::Unsupported("oob_extract"))
        );

        let x8 = Sym::from_u32(1300);
        let x8_lens = HashMap::from([(x8, 8u32)]);
        let mut eval_x8 = ConcreteEvaluator::new(&defs_empty, HashMap::new());
        eval_x8.set_sym_lengths(&x8_lens);
        eval_x8.set_partial_sym_known(&HashMap::from([(x8, (0x1ffu64, 0x100u64))]));
        assert_eq!(
            eval_x8.eval_exp(&Exp::Extract(8, 8, Box::new(Exp::Var(x8)))),
            ConcreteEvalResult::Unsupported("oob_extract")
        );

        // 14. r29 回归：双向中断共享位（mie→sie, sip↔mip, mideleg→sie/sip）、PMP 向量失效、tselect 槽位失效、
        // 嵌套 Extract(u32::MAX, 0, ...) 不溢出且报 oob_extract、未观测寄存器共享符号拒绝。
        let mut rv64_bidir = SpikeRollingState::new(64, BTreeMap::new());
        rv64_bidir.apply_commits(&[SpikeCommit::Csr("sie".into(), 0x2), SpikeCommit::Csr("mie".into(), 0x0)]);
        assert_eq!(rv64_bidir.prestate_for_line(&line).registers.get("sie"), Some(&ConcreteInputVal::Unknown));
        rv64_bidir.apply_commits(&[SpikeCommit::Csr("mip".into(), 0x2), SpikeCommit::Csr("sip".into(), 0x0)]);
        assert_eq!(rv64_bidir.prestate_for_line(&line).registers.get("mip"), Some(&ConcreteInputVal::Unknown));
        rv64_bidir.apply_commits(&[SpikeCommit::Csr("sip".into(), 0x2), SpikeCommit::Csr("mip".into(), 0x0)]);
        assert_eq!(rv64_bidir.prestate_for_line(&line).registers.get("sip"), Some(&ConcreteInputVal::Unknown));
        rv64_bidir.apply_commits(&[
            SpikeCommit::Csr("sie".into(), 0x2),
            SpikeCommit::Csr("sip".into(), 0x2),
            SpikeCommit::Csr("mideleg".into(), 0x0),
            SpikeCommit::Csr("pmpaddr0".into(), 0x400),
            SpikeCommit::Csr("tselect".into(), 1),
            SpikeCommit::Csr("tdata2".into(), 0x1000),
            SpikeCommit::Csr("tselect".into(), 0),
        ]);
        let pre_bidir = rv64_bidir.prestate_for_line(&line);
        assert_eq!(pre_bidir.registers.get("sie"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_bidir.registers.get("sip"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_bidir.registers.get("pmpaddr_n"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_bidir.registers.get("tdata2"), Some(&ConcreteInputVal::Unknown));

        let max_oob = Exp::Extract(0, 0, Box::new(Exp::Extract(u32::MAX, 0, Box::new(bits64(0xaa, 8)))));
        let mut eval_max_oob = ConcreteEvaluator::new(&defs_empty, HashMap::new());
        assert_eq!(eval_max_oob.eval_exp(&max_oob), ConcreteEvalResult::Unsupported("oob_extract"));

        // 15. r30 回归：未观测寄存器经 DefineConst 派生别名或 Guarded 分支与已观测寄存器共享符号均须拒绝；
        // 超宽 128 位内存写 `mem 0x1000 0x0000...0001` 精确解析为 MemWriteWide 并更新滚动内存（不误判为 MemRead）。
        let mut s_shared = Solver::<B64>::new(&context);
        let sh_s = s_shared.declare_const(Ty::BitVec(64), loc);
        let sh_d = s_shared.define_const(Exp::Var(sh_s), loc);
        let sh_g = s_shared.define_const(Exp::Bool(true), loc);
        let res_sh_def = ResidentPath {
            coverage: Default::default(),
            clause_id: "UNOBS_SHARED_DEF".into(),
            signature: 110,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(sh_s)),
                    ("mstatus".into(), Val::Symbolic(sh_d)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sh_def = CompiledResidentPath::from_resident(&res_sh_def, None, true);
        let step_x1_only = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 5, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_sh_def.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        let res_sh_guard = ResidentPath {
            coverage: Default::default(),
            clause_id: "UNOBS_SHARED_GUARD".into(),
            signature: 111,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(sh_s)),
                    ("mstatus".into(), Val::Guarded(sh_g, Box::new((Val::Symbolic(sh_s), Val::Poison)))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sh_guard = CompiledResidentPath::from_resident(&res_sh_guard, None, true);
        assert_eq!(
            c_sh_guard.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        let wide_line = parse_spike_commit_line(
            "core   0: 3 0x0000000080000000 (0x00004027) mem 0x1000 0x00000000000000000000000000000001",
        )
        .unwrap();
        assert_eq!(wide_line.unparsed_commits, 0);
        assert!(
            matches!(wide_line.commits.as_slice(), [SpikeCommit::MemWriteWide(0x1000, bytes)] if bytes.len() == 16 && bytes[0] == 1 && bytes[15] == 0)
        );
        let mut wide_rolling = SpikeRollingState::new(64, BTreeMap::from([(0x1000u64, 0xffu8), (0x100fu64, 0xeeu8)]));
        wide_rolling.apply_commits(&wide_line.commits);
        assert_eq!(wide_rolling.memory.get(&0x1000), Some(&0x01));
        assert_eq!(wide_rolling.memory.get(&0x100f), Some(&0x00));

        // 16. r31 回归：未观测复合寄存器（Val::Vector）共享符号拒绝；>256B（512B）内存写无截断；
        // 非法 `0x+1` 写值拒绝；自由 `$encoding` 符号位宽不匹配（64 位声明 vs 32 位机器码）拒绝。
        let res_sh_vec = ResidentPath {
            coverage: Default::default(),
            clause_id: "UNOBS_SHARED_VEC".into(),
            signature: 112,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(sh_s)),
                    ("pmpaddr_n".into(), Val::Vector(vec![Val::Symbolic(sh_s)])),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sh_vec = CompiledResidentPath::from_resident(&res_sh_vec, None, true);
        assert_eq!(
            c_sh_vec.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        let hex_512b = format!("{}01", "00".repeat(511));
        let line_512b =
            parse_spike_commit_line(&format!("core   0: 3 0x0000000080000000 (0x00000027) mem 0x1000 0x{hex_512b}"))
                .unwrap();
        // 512B 宽写 token 完整无截断解析，同时向量存储本身按未跟踪向量指令保守标记 unparsed_commits == 1。
        assert_eq!(line_512b.unparsed_commits, 1);
        assert!(
            matches!(line_512b.commits.as_slice(), [SpikeCommit::MemWriteWide(0x1000, bytes)] if bytes.len() == 512 && bytes[0] == 1 && bytes[511] == 0)
        );
        let mut rolling_512b = SpikeRollingState::new(64, BTreeMap::from([(0x1000u64, 0xaa), (0x11ffu64, 0xbb)]));
        rolling_512b.apply_commits(&line_512b.commits);
        assert_eq!(rolling_512b.memory.get(&0x1000), Some(&0x01));
        assert_eq!(rolling_512b.memory.get(&0x11ff), Some(&0x00));

        let plus_line = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x00000023) mem 0x1000 0x+1").unwrap();
        assert_eq!(plus_line.unparsed_commits, 1);
        assert!(plus_line.commits.is_empty());

        // Spike 内存写值始终为完整字节的偶数位十六进制字符串，奇数位截短值必须拒绝。
        let odd_line = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x00001023) mem 0x1000 0x123").unwrap();
        assert_eq!(odd_line.unparsed_commits, 1);

        let mut s_enc64 = Solver::<B64>::new(&context);
        let enc64 = s_enc64.declare_const(Ty::BitVec(64), loc);
        let res_enc64 = ResidentPath {
            coverage: Default::default(),
            clause_id: "FREE_ENC_64BIT".into(),
            signature: 113,
            checkpoint: checkpoint(&mut s_enc64),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Symbolic(enc64))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_enc64 = CompiledResidentPath::from_resident(&res_enc64, None, true);
        assert_eq!(c_enc64.evaluate_step(&step_x1_only), Ok(None));

        // 17. r32b 回归：
        // (a) 自由 `$encoding` 声明为 Bool（缺少位向量宽度声明）必须拒绝；
        let mut s_enc_bool = Solver::<B64>::new(&context);
        let enc_bool = s_enc_bool.declare_const(Ty::Bool, loc);
        let res_enc_bool = ResidentPath {
            coverage: Default::default(),
            clause_id: "FREE_ENC_BOOL".into(),
            signature: 114,
            checkpoint: checkpoint(&mut s_enc_bool),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Symbolic(enc_bool))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_enc_bool = CompiledResidentPath::from_resident(&res_enc_bool, None, true);
        assert_eq!(
            c_enc_bool.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("unknown_encoding_sym_width"))
        );

        // (b) 部分已知寄存器（RV32 mstatus 低 32 位已知、高 32 位未知）与已观测 x1 共享高 32 位符号，必须拒绝；
        let mut s_part = Solver::<B64>::new(&context);
        let hi_sym = s_part.declare_const(Ty::BitVec(32), loc);
        let res_part_shared = ResidentPath {
            coverage: Default::default(),
            clause_id: "PARTIAL_SHARED_SYM".into(),
            signature: 115,
            checkpoint: checkpoint(&mut s_part),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(hi_sym)),
                    (
                        "mstatus".into(),
                        Val::MixedBits(vec![BitsSegment::Symbolic(hi_sym), BitsSegment::Concrete(B64::new(0, 32))]),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_part_shared = CompiledResidentPath::from_resident(&res_part_shared, None, true);
        let step_partial_shared = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([
                ("x1".into(), ConcreteInputVal::Bits { value: 1, width: 32 }),
                (
                    "mstatus".into(),
                    ConcreteInputVal::PartialBits { known_mask: 0x0000_0000_ffff_ffff, value: 0, width: 64 },
                ),
            ]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_part_shared.evaluate_step(&step_partial_shared),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (c) 未解析内存写与损坏 commit 行必须记录 unparsed_spike_commits 并立即停止后续重放（不沿用过期内存）；
        let mut s_nop = Solver::<B64>::new(&context);
        let res_nop = ResidentPath {
            coverage: Default::default(),
            clause_id: "ADDI_NOP".into(),
            signature: 116,
            checkpoint: checkpoint(&mut s_nop),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let eval_nop = OfflineReplayEvaluator::new_with_tracking(&[res_nop], None, true);
        let log_bad_mem = concat!(
            "core   0: 3 0x0000000080000000 (0x00000023) mem 0x1000 0x+1\n",
            "core   0: 3 0x0000000080000004 (0x00000013)\n",
        );
        let mut r_bad_mem = SpikeRollingState::new(64, BTreeMap::from([(0x1000u64, 0x55u8)]));
        let mut diag_bad_mem = ReplayEvalDiagnostics::default();
        let obs_bad_mem = eval_nop
            .evaluate_commitlog_stream(std::io::Cursor::new(log_bad_mem), &mut r_bad_mem, 16, &mut diag_bad_mem)
            .unwrap();
        assert_eq!(diag_bad_mem.unparsed_spike_commits, 1);
        assert!(obs_bad_mem.is_empty(), "未解析内存写后不得继续重放后续步骤");

        let log_malformed =
            concat!("core   0: 3 0x0000000080000000 (0x+1) x1 0x5\n", "core   0: 3 0x0000000080000004 (0x00000013)\n",);
        let mut r_malformed = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag_malformed = ReplayEvalDiagnostics::default();
        let obs_malformed = eval_nop
            .evaluate_commitlog_stream(std::io::Cursor::new(log_malformed), &mut r_malformed, 16, &mut diag_malformed)
            .unwrap();
        assert_eq!(diag_malformed.unparsed_spike_commits, 1);
        assert!(obs_malformed.is_empty(), "损坏 commit 行必须记录诊断并终止后续重放");

        // 18. r33 回归：
        // (a) 正常 Spike `-l` 反汇编行与 commit 行交错：不得误判为损坏行而提前中止；
        let log_disasm_interleaved = concat!(
            "core   0: 0x0000000080000000 (0x00000013) nop\n",
            "core   0: 3 0x0000000080000000 (0x00000013)\n",
        );
        let mut r_disasm = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag_disasm = ReplayEvalDiagnostics::default();
        let obs_disasm = eval_nop
            .evaluate_commitlog_stream(
                std::io::Cursor::new(log_disasm_interleaved),
                &mut r_disasm,
                16,
                &mut diag_disasm,
            )
            .unwrap();
        assert_eq!(diag_disasm.unparsed_spike_commits, 0);
        assert_eq!(obs_disasm.len(), 1, "反汇编行后的合法提交行必须被正常求值");

        // (b) 缺失写值的存储提交（sw `0x0020a023 mem 0x1000`）不得被当成 MemRead，必须记录诊断并停止后续重放；
        let log_missing_store_val = concat!(
            "core   0: 3 0x0000000080000000 (0x0020a023) mem 0x1000\n",
            "core   0: 3 0x0000000080000004 (0x00000013)\n",
        );
        let mut r_store = SpikeRollingState::new(64, BTreeMap::from([(0x1000u64, 0x55u8)]));
        let mut diag_store = ReplayEvalDiagnostics::default();
        let obs_store = eval_nop
            .evaluate_commitlog_stream(std::io::Cursor::new(log_missing_store_val), &mut r_store, 16, &mut diag_store)
            .unwrap();
        assert_eq!(diag_store.unparsed_spike_commits, 1);
        assert!(obs_store.is_empty(), "缺失写值的存储提交后不得继续重放后续步骤");

        // (c) 非法特权级 `9` 必须判为损坏提交，不得静默映射为 Machine；
        assert_eq!(
            classify_spike_commit_line("core   0: 9 0x0000000080000000 (0x00000013)"),
            SpikeLineParse::MalformedCommitLine
        );

        // (d) `PartialBits` 寄存器的派生符号依赖数组读取（Select(M, 0x200)）必须拒绝，防止经滚动内存补全未知位；
        let mut s_arr_part = Solver::<B64>::new(&context);
        let m_arr = s_arr_part.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(64))), loc);
        let d_sel = s_arr_part.define_const(Exp::Select(Box::new(Exp::Var(m_arr)), Box::new(bits64(0x200, 64))), loc);
        let res_arr_part = ResidentPath {
            coverage: Default::default(),
            clause_id: "PARTIAL_ARRAY_DERIVED".into(),
            signature: 117,
            checkpoint: checkpoint(&mut s_arr_part),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mstatus".into(), Val::Symbolic(d_sel)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_arr_part = CompiledResidentPath::from_resident(&res_arr_part, None, true);
        let mem_with_hi = BTreeMap::from([(0x1005u64, 0x02u8)]);
        let step_arr_part = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([(
                "mstatus".into(),
                ConcreteInputVal::PartialBits { known_mask: 0x0000_0000_ffff_ffff, value: 0, width: 64 },
            )]),
            relocatable_regs: BTreeSet::new(),
            memory: &mem_with_hi,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_arr_part.evaluate_step(&step_arr_part),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (e) `DeclareConst(b, Bool)` 经 `DefineConst(enc, Extract(31, 0, Var(b)))` 包装为 `$encoding` 必须拒绝。
        let mut s_ext_bool = Solver::<B64>::new(&context);
        let b_sym = s_ext_bool.declare_const(Ty::Bool, loc);
        let enc_ext = Sym::from_u32(999_999);
        let res_ext_bool = ResidentPath {
            coverage: Default::default(),
            clause_id: "ENC_EXTRACT_BOOL".into(),
            signature: 118,
            checkpoint: checkpoint(&mut s_ext_bool),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Symbolic(enc_ext))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let mut c_ext_bool = CompiledResidentPath::from_resident(&res_ext_bool, None, true);
        c_ext_bool.defs.insert(enc_ext, Exp::Extract(31, 0, Box::new(Exp::Var(b_sym))));
        assert_eq!(c_ext_bool.evaluate_step(&step_x1_only), Ok(None));

        // 19. r34 回归：
        // (a) 标量存储整段缺失 mem 与成功 SC 缺失写值均计入 unparsed_commits；
        let sw_no_mem = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x0020a023)").unwrap();
        assert_eq!(sw_no_mem.unparsed_commits, 1);
        let sc_no_val =
            parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x1820a1af) x3 0x0 mem 0x1000").unwrap();
        assert_eq!(sc_no_val.unparsed_commits, 1);
        let sc_fail = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x1820a1af) x3 0x1").unwrap();
        assert_eq!(sc_fail.unparsed_commits, 0);
        assert_eq!(
            SpikeRollingState::new(64, BTreeMap::new()).prestate_for_line(&sc_fail).exclusive_write_succeeded,
            Some(false)
        );

        // (b) interrupt 入口行触发 trap CSR 失效与 trap_events 计数；
        assert!(is_spike_exception_line("core   0: interrupt trap_machine_timer_interrupt, epc 0x80000004"));
        let mut r_irq = SpikeRollingState::new(64, BTreeMap::new());
        r_irq.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x8)]);
        let mut diag_irq = ReplayEvalDiagnostics::default();
        let _ = eval_nop
            .evaluate_commitlog_stream(
                std::io::Cursor::new("core   0: interrupt trap_machine_timer_interrupt, epc 0x80000004\n"),
                &mut r_irq,
                8,
                &mut diag_irq,
            )
            .unwrap();
        assert_eq!(diag_irq.trap_events, 1);
        assert!(!r_irq.csrs.contains_key("mstatus"));

        // (c) 损坏十六进制特权级 `core 0: 0x9 0x80000000 (0x00500093) x1 0x5` 判为 MalformedCommitLine；
        assert_eq!(
            classify_spike_commit_line("core   0: 0x9 0x80000000 (0x00500093) x1 0x5"),
            SpikeLineParse::MalformedCommitLine
        );

        // (d) 未观测寄存器具体约束 `Val::Bits` 拒绝（与显式 Unknown 一致）；
        let res_unobs_bits = ResidentPath {
            coverage: Default::default(),
            clause_id: "UNOBS_CONCRETE_BITS".into(),
            signature: 119,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mstatus".into(), Val::Bits(B64::new(0x8, 64))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_unobs_bits = CompiledResidentPath::from_resident(&res_unobs_bits, None, true);
        assert_eq!(
            c_unobs_bits.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (e) PartialBits + Guarded 数组选择器拒绝；
        let g_arr = s_arr_part.define_const(
            Exp::Eq(Box::new(Exp::Extract(41, 41, Box::new(Exp::Var(d_sel)))), Box::new(bits64(1, 1))),
            loc,
        );
        let res_part_guard = ResidentPath {
            coverage: Default::default(),
            clause_id: "PARTIAL_GUARD_ARR".into(),
            signature: 120,
            checkpoint: checkpoint(&mut s_arr_part),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    (
                        "mstatus".into(),
                        Val::Guarded(g_arr, Box::new((Val::Bits(B64::new(1 << 41, 64)), Val::Bits(B64::new(0, 64))))),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_part_guard = CompiledResidentPath::from_resident(&res_part_guard, None, true);
        assert_eq!(
            c_part_guard.evaluate_step(&step_arr_part),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (f) `DeclareConst(b, Bool)` 绑定到 `x1` 位向量前态必须拒绝；
        let res_bool_reg = ResidentPath {
            coverage: Default::default(),
            clause_id: "BOOL_REG_PRE".into(),
            signature: 121,
            checkpoint: checkpoint(&mut s_ext_bool),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))), ("x1".into(), Val::Symbolic(b_sym))]
                    .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_bool_reg = CompiledResidentPath::from_resident(&res_bool_reg, None, true);
        assert_eq!(
            c_bool_reg.evaluate_step(&step_x1_only),
            Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"))
        );

        // 20. r35 回归：
        // (a) 派生 SC 结果 `DefineConst(sc_ok, Var(b))` 在 `exclusive_write_succeeded = Some(false)` 时拒绝；
        let mut s_sc_der = Solver::<B64>::new(&context);
        let sc_b = s_sc_der.declare_const(Ty::Bool, loc);
        let sc_ok_der = s_sc_der.define_const(Exp::Var(sc_b), loc);
        s_sc_der.assert(Exp::Var(sc_ok_der));
        let res_sc_der = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_DERIVED_FAIL".into(),
            signature: 122,
            checkpoint: checkpoint(&mut s_sc_der),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a1af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![isla_lib::smt::Event::WriteMem {
                    value: sc_ok_der,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    data: Val::Bits(B64::new(1, 32)),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::WriteOpts::exclusive(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sc_der = CompiledResidentPath::from_resident(&res_sc_der, None, true);
        let step_sc_der_fail = ConcreteStepInput {
            encoding: 0x1820_a1af,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: Some(false),
            exclusive_write_commit: None,
        };
        assert_eq!(c_sc_der.evaluate_step(&step_sc_der_fail), Ok(None));

        // (b) SC 缺失 rd 提交、SC 自相矛盾（x3=1 + mem write）、FSW/C.SB 缺失整段 mem write 均计入 unparsed_commits；
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af)").unwrap().unparsed_commits, 1);
        let sc_contra =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af) x3 0x1 mem 0x1000 0x00000001").unwrap();
        assert_eq!(sc_contra.unparsed_commits, 1);
        assert_eq!(
            SpikeRollingState::new(64, BTreeMap::new()).prestate_for_line(&sc_contra).exclusive_write_succeeded,
            None
        );
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a027)").unwrap().unparsed_commits, 1);
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x8800)").unwrap().unparsed_commits, 1);

        // (c) PartialBits 拒绝常量 DefineConst 补全未知高位；
        let mut s_pconst = Solver::<B64>::new(&context);
        let d_const_hi = s_pconst.define_const(bits64(1u64 << 41, 64), loc);
        let res_pconst = ResidentPath {
            coverage: Default::default(),
            clause_id: "PARTIAL_CONST_HI".into(),
            signature: 123,
            checkpoint: checkpoint(&mut s_pconst),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mstatus".into(), Val::Symbolic(d_const_hi)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_pconst = CompiledResidentPath::from_resident(&res_pconst, None, true);
        assert_eq!(
            c_pconst.evaluate_step(&step_arr_part),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (d) 多个未观测寄存器共享同一自由符号（mepc == mcause）必须拒绝；
        let res_two_unobs = ResidentPath {
            coverage: Default::default(),
            clause_id: "TWO_UNOBS_SHARED".into(),
            signature: 124,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mepc".into(), Val::Symbolic(sh_s)),
                    ("mcause".into(), Val::Symbolic(sh_s)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_two_unobs = CompiledResidentPath::from_resident(&res_two_unobs, None, true);
        let step_empty_regs = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_two_unobs.evaluate_step(&step_empty_regs),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (e) 普通枚举前态映射失败必须返回 unknown_enum_prestate（禁止断言反向绑定）；
        let res_bad_enum = ResidentPath {
            coverage: Default::default(),
            clause_id: "BAD_ENUM_PRE".into(),
            signature: 125,
            checkpoint: checkpoint(&mut s_shared),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("cur_privilege".into(), Val::Symbolic(sh_s)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_bad_enum = CompiledResidentPath::from_resident(&res_bad_enum, None, true);
        let step_priv = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([("cur_privilege".into(), ConcreteInputVal::EnumName("Machine".into()))]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_bad_enum.evaluate_step(&step_priv), Err(ConcreteEvalResult::Unsupported("unknown_enum_prestate")));

        // 21. r36 回归：
        // (a) 派生 SC 别名 `DefineConst(sc_ok, Var(b))` 成功时命中、失败时拒绝；
        let step_sc_der_ok = ConcreteStepInput {
            encoding: 0x1820_a1af,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: Some(true),
            exclusive_write_commit: None,
        };
        assert_eq!(c_sc_der.evaluate_step(&step_sc_der_ok), Ok(Some(DagClassKey::new("SC_DERIVED_FAIL", 122, ""))));

        // (b) 重复矛盾 SC rd 提交、截短标量存储（SW 仅 1B）、损坏 SC 不点亮当前步骤；
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af) x3 0x1 x3 0x0 mem 0x1000 0x00000001")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a023) mem 0x1000 0x01").unwrap().unparsed_commits,
            1
        );
        let eval_sc_bad = OfflineReplayEvaluator::new_with_tracking(&[res_sc_der], None, true);
        let mut r_sc_bad = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag_sc_bad = ReplayEvalDiagnostics::default();
        let obs_sc_bad = eval_sc_bad
            .evaluate_commitlog_stream(
                std::io::Cursor::new("core   0: 3 0x80000000 (0x1820a1af)\n"),
                &mut r_sc_bad,
                8,
                &mut diag_sc_bad,
            )
            .unwrap();
        assert_eq!(diag_sc_bad.unparsed_spike_commits, 1);
        assert_eq!(diag_sc_bad.total_steps, 0, "损坏 SC 提交行必须在进入求值前即被拦截");
        assert!(obs_sc_bad.is_empty(), "损坏 SC 提交行不得点亮当前步骤守卫");

        // (c) 同一未知寄存器内部重复自由符号 `mepc = MixedBits([s, s])` 必须拒绝；
        let mut s_dup_seg = Solver::<B64>::new(&context);
        let seg_s = s_dup_seg.declare_const(Ty::BitVec(32), loc);
        let res_dup_seg = ResidentPath {
            coverage: Default::default(),
            clause_id: "DUP_SEG_UNKNOWN".into(),
            signature: 126,
            checkpoint: checkpoint(&mut s_dup_seg),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mepc".into(), Val::MixedBits(vec![BitsSegment::Symbolic(seg_s), BitsSegment::Symbolic(seg_s)])),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_dup_seg = CompiledResidentPath::from_resident(&res_dup_seg, None, true);
        assert_eq!(
            c_dup_seg.evaluate_step(&step_empty_regs),
            Err(ConcreteEvalResult::Unsupported("unknown_trap_invalidated_csr"))
        );

        // (d) PartialBits 拒绝非位向量（Bool）自由声明；
        let res_part_bool = ResidentPath {
            coverage: Default::default(),
            clause_id: "PARTIAL_BOOL_REG".into(),
            signature: 127,
            checkpoint: checkpoint(&mut s_ext_bool),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("mstatus".into(), Val::Symbolic(b_sym)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_part_bool = CompiledResidentPath::from_resident(&res_part_bool, None, true);
        assert_eq!(
            c_part_bool.evaluate_step(&step_arr_part),
            Err(ConcreteEvalResult::Unsupported("non_bv_reg_sym_decl"))
        );

        // 22. r37 回归：
        // (a) 成功 SC 不得命中无独占写事件的路径；派生 SC 失败路径 `Assert(Not(sc_ok))` 在失败时命中、成功时拒绝；
        let mut s_sc_empty = Solver::<B64>::new(&context);
        let res_sc_empty = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_NO_WRITE_EVENT".into(),
            signature: 128,
            checkpoint: checkpoint(&mut s_sc_empty),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a1af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sc_empty = CompiledResidentPath::from_resident(&res_sc_empty, None, true);
        assert_eq!(c_sc_empty.evaluate_step(&step_sc_der_ok), Ok(None));

        let mut s_sc_neg = Solver::<B64>::new(&context);
        let sc_b_neg = s_sc_neg.declare_const(Ty::Bool, loc);
        let sc_ok_neg = s_sc_neg.define_const(Exp::Var(sc_b_neg), loc);
        s_sc_neg.assert(Exp::Not(Box::new(Exp::Var(sc_ok_neg))));
        let res_sc_neg = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_DERIVED_NEG".into(),
            signature: 129,
            checkpoint: checkpoint(&mut s_sc_neg),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a1af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![isla_lib::smt::Event::WriteMem {
                    value: sc_ok_neg,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    data: Val::Bits(B64::new(1, 32)),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::WriteOpts::exclusive(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sc_neg = CompiledResidentPath::from_resident(&res_sc_neg, None, true);
        assert_eq!(c_sc_neg.evaluate_step(&step_sc_der_fail), Ok(Some(DagClassKey::new("SC_DERIVED_NEG", 129, ""))));
        assert_eq!(c_sc_neg.evaluate_step(&step_sc_der_ok), Ok(None));

        // (b) SC 别名链末端非 Bool（BitVec(1)）声明必须拒绝；
        let mut s_sc_bv1 = Solver::<B64>::new(&context);
        let bv1_sym = s_sc_bv1.declare_const(Ty::BitVec(1), loc);
        let sc_bv1 = s_sc_bv1.define_const(Exp::Var(bv1_sym), loc);
        let res_sc_bv1 = ResidentPath {
            coverage: Default::default(),
            clause_id: "SC_NON_BOOL_LEAF".into(),
            signature: 130,
            checkpoint: checkpoint(&mut s_sc_bv1),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a1af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![isla_lib::smt::Event::WriteMem {
                    value: sc_bv1,
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    data: Val::Bits(B64::new(1, 32)),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::WriteOpts::exclusive(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_sc_bv1 = CompiledResidentPath::from_resident(&res_sc_bv1, None, true);
        assert_eq!(
            c_sc_bv1.evaluate_step(&step_sc_der_ok),
            Err(ConcreteEvalResult::Unsupported("non_bool_exclusive_write_sym"))
        );

        // (c) RV64 C.SD 截短写（4B）、SC.W/AMOADD.W 截短写（1B）、ADDI 缺失或重复 rd 提交均被拦截；
        let csd_4b = parse_spike_commit_line("core   0: 3 0x80000000 (0xe000) mem 0x1000 0x00000001").unwrap();
        assert!(validate_commit_line_for_xlen(&csd_4b, 32));
        assert!(!validate_commit_line_for_xlen(&csd_4b, 64));
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af) x3 0x0 mem 0x1000 0x01")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a1af) x3 0x0 mem 0x1000 0x01")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x00500093)").unwrap().unparsed_commits, 1);
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00500093) x1 0x5 x1 0x0").unwrap().unparsed_commits,
            1
        );

        // (d) mip/sip 异步硬件挂起位始终视为 Unknown，中断后不沿用旧值 0；
        let mut r_mip = SpikeRollingState::new(64, BTreeMap::new());
        r_mip.apply_commits(&[SpikeCommit::Csr("mip".into(), 0)]);
        assert!(!r_mip.csrs.contains_key("mip"));
        assert_eq!(r_mip.prestate_for_line(&line).registers.get("mip"), Some(&ConcreteInputVal::Unknown));

        // 23. r38 回归：
        // (a) 压缩整数 C.LI 与 CSRRS 缺失 rd 提交、SW 超宽 8B 写与重复写均拒绝；合法 Zabha AMOADD.B 1B 写放行；
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x4085)").unwrap().unparsed_commits, 1);
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x300020f3)").unwrap().unparsed_commits, 1);
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a023) mem 0x1000 0x1122334455667788")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a023) mem 0x1000 0x00000001 mem 0x2000 0x00000002")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x002081af) x3 0x0 mem 0x1000 mem 0x1000 0x01")
                .unwrap()
                .unparsed_commits,
            0
        );

        // (b) 成功 SC 写入数据与路径写入矛盾（观测写 2 vs 路径写 1）必须拒绝；
        let step_sc_data_conflict = ConcreteStepInput {
            encoding: 0x1820_a1af,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: Some(true),
            exclusive_write_commit: Some((0x1000, 2, 4)),
        };
        assert_eq!(c_sc_der.evaluate_step(&step_sc_data_conflict), Ok(None));

        // (c) 虚拟化中断使能 CSR（mie/hie）共享视图失效；
        let mut r_hie = SpikeRollingState::new(64, BTreeMap::new());
        r_hie.apply_commits(&[SpikeCommit::Csr("mie".into(), 0), SpikeCommit::Csr("hie".into(), 0x4)]);
        assert_eq!(r_hie.prestate_for_line(&line).registers.get("mie"), Some(&ConcreteInputVal::Unknown));

        // (d) 自由 ReadMem 结果符号声明位宽不匹配（16 位声明 vs 1 字节读）返回 mismatched_mem_read_sym_decl；
        let mut s_rm_bad = Solver::<B64>::new(&context);
        let r16 = s_rm_bad.declare_const(Ty::BitVec(16), loc);
        let res_rm_bad = ResidentPath {
            coverage: Default::default(),
            clause_id: "READMEM_BAD_WIDTH".into(),
            signature: 131,
            checkpoint: checkpoint(&mut s_rm_bad),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![isla_lib::smt::Event::ReadMem {
                    value: Val::Symbolic(r16),
                    read_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1005, 64)),
                    bytes: 1,
                    tag_value: None,
                    opts: isla_lib::smt::ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_rm_bad = CompiledResidentPath::from_resident(&res_rm_bad, None, true);
        let step_rm_bad = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &mem_with_hi,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_rm_bad.evaluate_step(&step_rm_bad),
            Err(ConcreteEvalResult::Unsupported("mismatched_mem_read_sym_decl"))
        );

        // (e) 未知寄存器 Guarded(true, (s, d(g))) 死分支不阻断由已观测 x1 推导的守卫缩写 g；
        let mut s_dead_g = Solver::<B64>::new(&context);
        let x1_dg = s_dead_g.declare_const(Ty::BitVec(64), loc);
        let g_dg = s_dead_g.declare_const(Ty::Bool, loc);
        let s_dg = s_dead_g.declare_const(Ty::BitVec(64), loc);
        let t_dg = s_dead_g.define_const(Exp::Bool(true), loc);
        let d_dg = s_dead_g
            .define_const(Exp::Ite(Box::new(Exp::Var(g_dg)), Box::new(bits64(1, 64)), Box::new(bits64(0, 64))), loc);
        s_dead_g.assert(Exp::Eq(
            Box::new(Exp::Var(g_dg)),
            Box::new(Exp::Eq(Box::new(Exp::Var(x1_dg)), Box::new(bits64(1, 64)))),
        ));
        s_dead_g.assert(Exp::Var(g_dg));
        let res_dead_g = ResidentPath {
            coverage: Default::default(),
            clause_id: "GUARDED_DEAD_BRANCH".into(),
            signature: 132,
            checkpoint: checkpoint(&mut s_dead_g),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(x1_dg)),
                    ("mepc".into(), Val::Guarded(t_dg, Box::new((Val::Symbolic(s_dg), Val::Symbolic(d_dg))))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_dead_g = CompiledResidentPath::from_resident(&res_dead_g, None, true);
        let step_dead_g = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([
                ("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 }),
                ("mepc".into(), ConcreteInputVal::Unknown),
            ]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_dead_g.evaluate_step(&step_dead_g), Ok(Some(DagClassKey::new("GUARDED_DEAD_BRANCH", 132, ""))));

        // 24. r39 回归：
        // (a) XLEN 相关压缩指令缺失写回（RV64 C.LD/C.LDSP/C.ADDIW, RV32 C.JAL）、截短编码 `(0x0093)`、
        // 未知 AMO 宽度（AMOCAS.Q funct3=4）、CSR 写缺失（CSRRWI）、mvien 失效 sie；
        let cld_missing = parse_spike_commit_line("core   0: 3 0x80000000 (0x6000) mem 0x1000").unwrap();
        assert!(!validate_commit_line_for_xlen(&cld_missing, 64));
        let cldsp_missing = parse_spike_commit_line("core   0: 3 0x80000002 (0x6082) mem 0x1000").unwrap();
        assert!(!validate_commit_line_for_xlen(&cldsp_missing, 64));
        let caddiw_missing = parse_spike_commit_line("core   0: 3 0x80000004 (0x2085)").unwrap();
        assert!(!validate_commit_line_for_xlen(&caddiw_missing, 64));
        assert!(!validate_commit_line_for_xlen(&caddiw_missing, 32)); // RV32 C.JAL 同样要求 x1
        assert_eq!(classify_spike_commit_line("core   0: 3 0x80000000 (0x0093)"), SpikeLineParse::MalformedCommitLine);
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x2840c12f) x2 0x0 mem 0x1000 mem 0x1000 0x01")
                .unwrap()
                .unparsed_commits,
            1
        );
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000004 (0x3400d073)").unwrap().unparsed_commits, 1);
        let mut r_mvien = SpikeRollingState::new(64, BTreeMap::new());
        r_mvien.apply_commits(&[
            SpikeCommit::Csr("mvien".into(), 1 << 16),
            SpikeCommit::Csr("sie".into(), 1 << 16),
            SpikeCommit::Csr("mvien".into(), 0),
        ]);
        assert_eq!(r_mvien.prestate_for_line(&line).registers.get("sie"), Some(&ConcreteInputVal::Unknown));

        // (b) 复合常量守卫 `Not(Bool(false))` 剥离死分支 + 交换 Bvand 操作数对称求值 + 寄存器位宽不匹配拒绝；
        let t_not_false = s_dead_g.define_const(Exp::Not(Box::new(Exp::Bool(false))), loc);
        let res_dead_g2 = ResidentPath {
            coverage: Default::default(),
            clause_id: "GUARDED_COMPOUND_CONST".into(),
            signature: 133,
            checkpoint: checkpoint(&mut s_dead_g),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(x1_dg)),
                    ("mepc".into(), Val::Guarded(t_not_false, Box::new((Val::Symbolic(s_dg), Val::Symbolic(d_dg))))),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_dead_g2 = CompiledResidentPath::from_resident(&res_dead_g2, None, true);
        assert_eq!(
            c_dead_g2.evaluate_step(&step_dead_g),
            Ok(Some(DagClassKey::new("GUARDED_COMPOUND_CONST", 133, "")))
        );

        let arr_sym_sw = Sym::from_u32(991);
        let mem_sw = BTreeMap::from([(0x1001u64, 0x12u8)]);
        let arr_bits_sw = HashMap::from([(arr_sym_sw, 64u32)]);
        let mut eval_sw = ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_sw, &arr_bits_sw);
        let swapped_bvand = Exp::Extract(
            15,
            0,
            Box::new(Exp::Bvor(
                Box::new(Exp::Bvand(
                    Box::new(bits64(0xffff_ffff_ffff_ff00, 64)),
                    Box::new(Exp::Select(Box::new(Exp::Var(arr_sym_sw)), Box::new(bits64(0x200, 64)))),
                )),
                Box::new(bits64(0x34, 64)),
            )),
        );
        assert_eq!(eval_sw.eval_exp(&swapped_bvand), ConcreteEvalResult::Value(bits64(0x1234, 16)));

        let mut s_w8 = Solver::<B64>::new(&context);
        let x1_w8 = s_w8.declare_const(Ty::BitVec(8), loc);
        s_w8.assert(Exp::Eq(Box::new(Exp::Var(x1_w8)), Box::new(bits64(0, 8))));
        let res_w8 = ResidentPath {
            coverage: Default::default(),
            clause_id: "REG_WIDTH_MISMATCH".into(),
            signature: 134,
            checkpoint: checkpoint(&mut s_w8),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))), ("x1".into(), Val::Symbolic(x1_w8))]
                    .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_w8 = CompiledResidentPath::from_resident(&res_w8, None, true);
        let step_x1_0x100 = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 0x100, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_w8.evaluate_step(&step_x1_0x100), Ok(None));
    }

    #[test]
    fn r40_fixes_cover_encoding_len_csr_target_fp_dest_xlen_sc_amo_and_eval_guards() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Solver};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let config = isla_lib::smt::Config::new();
        let context = isla_lib::smt::Context::new(config);
        let loc = isla_lib::source_loc::SourceLoc::unknown();

        // P1-1: 32 位编码必须恰好 8 位十六进制，16 位编码必须恰好 4 位十六进制。
        assert!(parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x0500093) x1 0x5").is_none());
        assert!(parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x01)").is_none());
        assert!(parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x00500093) x1 0x5").is_some());
        assert!(parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x0001)").is_some());

        // P1-2: 必然写 CSR 指令须命中目标 CSR 编号（或其合法别名），无关 CSR 提交须阻断。
        let csr_mismatch =
            parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x3400d073) c833_mepc 0x1").unwrap();
        assert!(csr_mismatch.unparsed_commits > 0);
        let csr_match =
            parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x3400d073) c832_mscratch 0x1").unwrap();
        assert_eq!(csr_match.unparsed_commits, 0);
        let csr_alias = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x0010d073) c3_fcsr 0x1").unwrap();
        assert_eq!(csr_alias.unparsed_commits, 0);

        // P1-3: RV32 高半部中断挂起 CSR（siph/miph/hiph/hviph/vsiph）易失、受 mvienh 与异常入口失效。
        let mut r_rv32 = SpikeRollingState::new(32, BTreeMap::new());
        r_rv32.apply_commits(&[SpikeCommit::Csr("siph".into(), 0x1), SpikeCommit::Csr("miph".into(), 0x2)]);
        let dummy_line = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        let pre32 = r_rv32.prestate_for_line(&dummy_line);
        assert_eq!(pre32.registers.get("siph"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre32.registers.get("miph"), Some(&ConcreteInputVal::Unknown));
        let mut r_mvienh = SpikeRollingState::new(32, BTreeMap::new());
        r_mvienh.apply_commits(&[SpikeCommit::Csr("mvienh".into(), 0x4)]);
        assert_eq!(r_mvienh.prestate_for_line(&dummy_line).registers.get("siph"), Some(&ConcreteInputVal::Unknown));
        let mut r_trap32 = SpikeRollingState::new(32, BTreeMap::new());
        r_trap32.invalidate_trap_affected_csrs();
        assert_eq!(r_trap32.prestate_for_line(&dummy_line).registers.get("vsiph"), Some(&ConcreteInputVal::Unknown));

        // P1-4: 浮点指令缺失 f<rd>/x<rd> 提交被拒绝，补齐后通过。
        // FLD f0, 0(x1) = 0x0000b007
        let fld_missing = parse_spike_commit_line("core   0: 3 0x80000000 (0x0000b007) mem 0x1000").unwrap();
        assert!(fld_missing.unparsed_commits > 0);
        let fld_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0000b007) f0 0x3ff0000000000000 mem 0x1000").unwrap();
        assert_eq!(fld_ok.unparsed_commits, 0);
        // FMV.X.W x5, f1 = 0xe00082d3
        let fmv_missing = parse_spike_commit_line("core   0: 3 0x80000000 (0xe00082d3)").unwrap();
        assert!(fmv_missing.unparsed_commits > 0);
        let fmv_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0xe00082d3) x5 0x1234").unwrap();
        assert_eq!(fmv_ok.unparsed_commits, 0);
        // C.FLD f8, 0(x8) = 0x2000
        let cfld_missing = parse_spike_commit_line("core   0: 3 0x80000000 (0x2000) mem 0x1000").unwrap();
        assert!(cfld_missing.unparsed_commits > 0);
        // RV32 C.FLW f8, 0(x8) = 0x6000
        let cflw_missing = parse_spike_commit_line("core   0: 3 0x80000000 (0x6000) mem 0x1000").unwrap();
        assert_eq!(cflw_missing.unparsed_commits, 0);
        assert!(!validate_commit_line_for_xlen(&cflw_missing, 32));
        let cflw_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x6000) f8 0x3f800000 mem 0x1000").unwrap();
        assert!(validate_commit_line_for_xlen(&cflw_ok, 32));

        // P1-5: AMOCAS 保守拒绝；RV32 拒绝 SC.D。
        let amocas_line =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x2820a0af) x1 0x0 mem 0x1000 0x00000001").unwrap();
        assert!(amocas_line.unparsed_commits > 0);
        let scd_line =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x1820b0af) x1 0x0 mem 0x1000 0x0000000000000001")
                .unwrap();
        assert_eq!(scd_line.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&scd_line, 64));
        assert!(!validate_commit_line_for_xlen(&scd_line, 32));

        // P1-6: 普通 WriteMem 窄数据（bytes=4, data=8bit）必须返回 narrow_mem_write_data；双激活独占写返回 Ok(None)。
        let mut s_narrow_w = Solver::<B64>::new(&context);
        let res_narrow_w = ResidentPath {
            coverage: Default::default(),
            clause_id: "NARROW_WRITE".into(),
            signature: 140,
            checkpoint: checkpoint(&mut s_narrow_w),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![isla_lib::smt::Event::WriteMem {
                    value: s_narrow_w.define_const(Exp::Bool(true), loc),
                    write_kind: Val::Unit,
                    address: Val::Bits(B64::new(0x1000, 64)),
                    data: Val::Bits(B64::new(0xaa, 8)),
                    bytes: 4,
                    tag_value: None,
                    opts: isla_lib::smt::WriteOpts::default(),
                    region: "ram",
                }],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_narrow_w = CompiledResidentPath::from_resident(&res_narrow_w, None, true);
        let empty_mem = BTreeMap::new();
        let step_nop = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_narrow_w.evaluate_step(&step_nop), Err(ConcreteEvalResult::Unsupported("narrow_mem_write_data")));

        let mut s_dual_sc = Solver::<B64>::new(&context);
        let sc_v1 = s_dual_sc.declare_const(Ty::Bool, loc);
        let sc_v2 = s_dual_sc.declare_const(Ty::Bool, loc);
        let res_dual_sc = ResidentPath {
            coverage: Default::default(),
            clause_id: "DUAL_SC".into(),
            signature: 141,
            checkpoint: checkpoint(&mut s_dual_sc),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a0af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![
                    isla_lib::smt::Event::WriteMem {
                        value: sc_v1,
                        write_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1000, 64)),
                        data: Val::Bits(B64::new(1, 32)),
                        bytes: 4,
                        tag_value: None,
                        opts: isla_lib::smt::WriteOpts::exclusive(),
                        region: "ram",
                    },
                    isla_lib::smt::Event::WriteMem {
                        value: sc_v2,
                        write_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1000, 64)),
                        data: Val::Bits(B64::new(1, 32)),
                        bytes: 4,
                        tag_value: None,
                        opts: isla_lib::smt::WriteOpts::exclusive(),
                        region: "ram",
                    },
                ],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_dual_sc = CompiledResidentPath::from_resident(&res_dual_sc, None, true);
        let step_dual_sc = ConcreteStepInput {
            encoding: 0x1820_a0af,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: Some(true),
            exclusive_write_commit: Some((0x1000, 1, 4)),
        };
        assert_eq!(c_dual_sc.evaluate_step(&step_dual_sc), Ok(None));

        // P2-1: MixedBits 与 PartialBits 必须要求位宽精确相等。
        let mut s_mb_w = Solver::<B64>::new(&context);
        let low4 = s_mb_w.declare_const(Ty::BitVec(4), loc);
        let res_mb_w = ResidentPath {
            coverage: Default::default(),
            clause_id: "MB_WIDTH".into(),
            signature: 142,
            checkpoint: checkpoint(&mut s_mb_w),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    (
                        "x1".into(),
                        Val::MixedBits(vec![BitsSegment::Concrete(B64::new(0xa, 4)), BitsSegment::Symbolic(low4)]),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_mb_w = CompiledResidentPath::from_resident(&res_mb_w, None, true);
        let step_mb_64 = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 0x10a5, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_mb_w.evaluate_step(&step_mb_64), Ok(None));
        let step_mb_part64 = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([(
                "x1".into(),
                ConcreteInputVal::PartialBits { known_mask: 0xff, value: 0xa5, width: 64 },
            )]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_mb_w.evaluate_step(&step_mb_part64), Ok(None));

        // P2-2: 外层动态 Guarded 嵌套内层常量 Guarded(Not(false), (s, d(g))) 时，死分支 d(g) 不污染 forbidden_free_syms。
        let mut s_nested = Solver::<B64>::new(&context);
        let x1_n = s_nested.declare_const(Ty::BitVec(64), loc);
        let x2_n = s_nested.declare_const(Ty::BitVec(64), loc);
        let g_n = s_nested.declare_const(Ty::Bool, loc);
        let s_n = s_nested.declare_const(Ty::BitVec(64), loc);
        let u_n = s_nested.declare_const(Ty::BitVec(64), loc);
        let p_n = s_nested.define_const(Exp::Eq(Box::new(Exp::Var(x2_n)), Box::new(bits64(1, 64))), loc);
        let not_false = s_nested.define_const(Exp::Not(Box::new(Exp::Bool(false))), loc);
        let d_n = s_nested
            .define_const(Exp::Ite(Box::new(Exp::Var(g_n)), Box::new(bits64(1, 64)), Box::new(bits64(0, 64))), loc);
        s_nested.assert(Exp::Eq(
            Box::new(Exp::Var(g_n)),
            Box::new(Exp::Eq(Box::new(Exp::Var(x1_n)), Box::new(bits64(1, 64)))),
        ));
        s_nested.assert(Exp::Var(g_n));
        let res_nested = ResidentPath {
            coverage: Default::default(),
            clause_id: "NESTED_GUARDED_CONST".into(),
            signature: 143,
            checkpoint: checkpoint(&mut s_nested),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    ("x1".into(), Val::Symbolic(x1_n)),
                    ("x2".into(), Val::Symbolic(x2_n)),
                    (
                        "mstatus".into(),
                        Val::Guarded(
                            p_n,
                            Box::new((
                                Val::Guarded(not_false, Box::new((Val::Symbolic(s_n), Val::Symbolic(d_n)))),
                                Val::Symbolic(u_n),
                            )),
                        ),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_nested = CompiledResidentPath::from_resident(&res_nested, None, true);
        let step_nested = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([
                ("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 }),
                ("x2".into(), ConcreteInputVal::Bits { value: 1, width: 64 }),
                ("mstatus".into(), ConcreteInputVal::Unknown),
            ]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_nested.evaluate_step(&step_nested), Ok(Some(DagClassKey::new("NESTED_GUARDED_CONST", 143, ""))));

        // P2-3: Bvand 左侧为复合常量掩码 Bvnot(0xff:64) 时仍可短路按字节切片求值。
        let arr_sym = Sym::from_u32(992);
        let mem_sw = BTreeMap::from([(0x1001u64, 0x12u8)]);
        let arr_bits = HashMap::from([(arr_sym, 64u32)]);
        let defs_empty: HashMap<Sym, Exp<Sym>> = HashMap::new();
        let mut eval_cmp = ConcreteEvaluator::with_memory(&defs_empty, HashMap::new(), &mem_sw, &arr_bits);
        let cmp_mask_bvand = Exp::Extract(
            15,
            0,
            Box::new(Exp::Bvor(
                Box::new(Exp::Bvand(
                    Box::new(Exp::Bvnot(Box::new(bits64(0xff, 64)))),
                    Box::new(Exp::Select(Box::new(Exp::Var(arr_sym)), Box::new(bits64(0x200, 64)))),
                )),
                Box::new(bits64(0x34, 64)),
            )),
        );
        assert_eq!(eval_cmp.eval_exp(&cmp_mask_bvand), ConcreteEvalResult::Value(bits64(0x1234, 16)));
    }

    #[test]
    fn r41_fixes_cover_config_prestate_csr_name_composite_deep_mask_extra_commits_dual_sc_fail_and_array_width() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Solver};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let config = isla_lib::smt::Config::new();
        let context = isla_lib::smt::Context::new(config);
        let loc = isla_lib::source_loc::SourceLoc::unknown();
        let empty_mem = BTreeMap::new();

        // P1-1: 真实路径缓存中固定模型配置寄存器（如 pc_reset_address / mvendorid / marchid / mimpid / mhartid / plat_*）
        // 在 Spike 前态缺失时不阻断 ADDI 重放；而动态 CSR（如 mstatus）未观测时仍严格拒绝。
        let mut s_cfg = Solver::<B64>::new(&context);
        let x1_sym = s_cfg.declare_const(Ty::BitVec(64), loc);
        let res_cfg = ResidentPath {
            coverage: Default::default(),
            clause_id: "ADDI_WITH_CONFIG_DEFAULTS".into(),
            signature: 201,
            checkpoint: checkpoint(&mut s_cfg),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("x1".into(), Val::Symbolic(x1_sym)),
                    ("pc_reset_address".into(), Val::Bits(B64::new(0x8000_0000, 64))),
                    ("mvendorid".into(), Val::Bits(B64::new(0, 32))),
                    ("marchid".into(), Val::Bits(B64::new(0x2e, 64))),
                    ("mimpid".into(), Val::Bits(B64::new(0, 64))),
                    ("mhartid".into(), Val::Bits(B64::new(0, 64))),
                    ("plat_enable_dirty_update".into(), Val::Bool(false)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_cfg = CompiledResidentPath::from_resident(&res_cfg, None, true);
        let addi_line = parse_spike_commit_line("core   0: 3 0x0000000080000000 (0x00500093) x1 0x5").unwrap();
        assert_eq!(addi_line.unparsed_commits, 0);
        let roll_cfg = SpikeRollingState::new(64, BTreeMap::new());
        let step_cfg = roll_cfg.prestate_for_line(&addi_line);
        assert_eq!(c_cfg.evaluate_step(&step_cfg), Ok(Some(DagClassKey::new("ADDI_WITH_CONFIG_DEFAULTS", 201, ""))));

        // P1-2: CSR 编号与名称不一致（c768_mie，768 实为 mstatus）必须被拒绝，且不会污染后续前态。
        let bad_csr_name = parse_spike_commit_line("core   0: 3 0x80000000 (0x3000d073) c768_mie 0x1").unwrap();
        assert!(bad_csr_name.unparsed_commits > 0);
        let good_csr_name = parse_spike_commit_line("core   0: 3 0x80000000 (0x3000d073) c768_mstatus 0x1").unwrap();
        assert_eq!(good_csr_name.unparsed_commits, 0);

        // P1-3: 组合 CSR（fcsr/vcsr）仅提交单个子域（如 c1_fflags）不可冒充完整写入；双子域齐备时才放行。
        let partial_fcsr = parse_spike_commit_line("core   0: 3 0x80000000 (0x00309073) c1_fflags 0x0").unwrap();
        assert!(partial_fcsr.unparsed_commits > 0);
        let full_fcsr_subs =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00309073) c1_fflags 0x0 c2_frm 0x1").unwrap();
        assert_eq!(full_fcsr_subs.unparsed_commits, 0);
        let partial_vcsr = parse_spike_commit_line("core   0: 3 0x80000000 (0x00f09073) c9_vxsat 0x1").unwrap();
        assert!(partial_vcsr.unparsed_commits > 0);
        let full_vcsr_subs =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00f09073) c9_vxsat 0x1 c10_vxrm 0x2").unwrap();
        assert_eq!(full_vcsr_subs.unparsed_commits, 0);

        // P1-4: 256 层深复合掩码链 s[i] = Extract(7, 0, Bvand(ZeroExtend(8, s[i-1]), Bvnot(0:16))) 线性求值无栈溢出。
        let mut deep_defs: HashMap<Sym, Exp<Sym>> = HashMap::new();
        let s0 = Sym::from_u32(1);
        let m_const = Sym::from_u32(2);
        deep_defs.insert(m_const, Exp::Bvnot(Box::new(bits64(0, 16))));
        let mut prev = s0;
        for idx in 0..256u32 {
            let next = Sym::from_u32(10 + idx);
            deep_defs.insert(
                next,
                Exp::Extract(
                    7,
                    0,
                    Box::new(Exp::Bvand(
                        Box::new(Exp::ZeroExtend(8, Box::new(Exp::Var(prev)))),
                        Box::new(Exp::Var(m_const)),
                    )),
                ),
            );
            prev = next;
        }
        let mut deep_eval = ConcreteEvaluator::new(&deep_defs, HashMap::from([(s0, bits64(0x5a, 8))]));
        assert_eq!(deep_eval.eval_sym(prev), ConcreteEvalResult::Value(bits64(0x5a, 8)));

        // P1-5: 标量指令拒绝额外寄存器写回与不可能的内存写回。
        let extra_reg = parse_spike_commit_line("core   0: 3 0x80000000 (0x00500093) x1 0x5 x2 0x9").unwrap();
        assert!(extra_reg.unparsed_commits > 0);
        let extra_mem = parse_spike_commit_line("core   0: 3 0x80000000 (0x00500093) x1 0x5 mem 0x1000 0xff").unwrap();
        assert!(extra_mem.unparsed_commits > 0);
        let beq_extra_reg = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000063) x1 0x5").unwrap();
        assert!(beq_extra_reg.unparsed_commits > 0);

        // P2-1: 独占写失败（Some(false)）同样拒绝双激活独占写路径。
        let mut s_dual_fail = Solver::<B64>::new(&context);
        let sc_f1 = s_dual_fail.declare_const(Ty::Bool, loc);
        let sc_f2 = s_dual_fail.declare_const(Ty::Bool, loc);
        let res_dual_fail = ResidentPath {
            coverage: Default::default(),
            clause_id: "DUAL_SC_FAIL".into(),
            signature: 202,
            checkpoint: checkpoint(&mut s_dual_fail),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("$encoding".into(), Val::Bits(B64::new(0x1820_a0af, 32)))].into(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![
                    isla_lib::smt::Event::WriteMem {
                        value: sc_f1,
                        write_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1000, 64)),
                        data: Val::Bits(B64::new(1, 32)),
                        bytes: 4,
                        tag_value: None,
                        opts: isla_lib::smt::WriteOpts::exclusive(),
                        region: "ram",
                    },
                    isla_lib::smt::Event::WriteMem {
                        value: sc_f2,
                        write_kind: Val::Unit,
                        address: Val::Bits(B64::new(0x1000, 64)),
                        data: Val::Bits(B64::new(1, 32)),
                        bytes: 4,
                        tag_value: None,
                        opts: isla_lib::smt::WriteOpts::exclusive(),
                        region: "ram",
                    },
                ],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_dual_fail = CompiledResidentPath::from_resident(&res_dual_fail, None, true);
        let step_dual_fail = ConcreteStepInput {
            encoding: 0x1820_a0af,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: Some(false),
            exclusive_write_commit: None,
        };
        assert_eq!(c_dual_fail.evaluate_step(&step_dual_fail), Ok(None));

        // P2-2: exp_width 支持 Select(Store(A, ...)) 数组值位宽推导，MixedBits 含 Select 派生段可正常求值。
        let mut s_arr_w = Solver::<B64>::new(&context);
        let arr_a = s_arr_w.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(32))), loc);
        let sel_lo = s_arr_w.define_const(Exp::Select(Box::new(Exp::Var(arr_a)), Box::new(bits64(0x400, 64))), loc);
        let res_arr_w = ResidentPath {
            coverage: Default::default(),
            clause_id: "MIXED_SELECT_WIDTH".into(),
            signature: 203,
            checkpoint: checkpoint(&mut s_arr_w),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0000_0013, 32))),
                    (
                        "x1".into(),
                        Val::MixedBits(vec![
                            BitsSegment::Concrete(B64::new(0x1234_5678, 32)),
                            BitsSegment::Symbolic(sel_lo),
                        ]),
                    ),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_arr_w = CompiledResidentPath::from_resident(&res_arr_w, None, true);
        // arr_a 32 位步进：index 0x400 -> byte addr 0x1000..0x1004，小端值 0xdeadbeef。
        let mem_arr = BTreeMap::from([(0x1000u64, 0xefu8), (0x1001, 0xbe), (0x1002, 0xad), (0x1003, 0xde)]);
        let step_arr_ok = ConcreteStepInput {
            encoding: 0x0000_0013,
            width: 32,
            registers: BTreeMap::from([(
                "x1".into(),
                ConcreteInputVal::Bits { value: 0x1234_5678_dead_beef, width: 64 },
            )]),
            relocatable_regs: BTreeSet::new(),
            memory: &mem_arr,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_arr_w.evaluate_step(&step_arr_ok), Ok(Some(DagClassKey::new("MIXED_SELECT_WIDTH", 203, ""))));
    }

    #[test]
    fn r42_fixes_cover_untraced_reg_global_assert_projection_csr_guards_hsv_hints_rv32_xlen_and_enc_array() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Solver};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let config = isla_lib::smt::Config::new();
        let context = isla_lib::smt::Context::new(config);
        let loc = isla_lib::source_loc::SourceLoc::unknown();
        let empty_mem = BTreeMap::new();

        // P1-1 & P1-2: 构造含真实 SharedState + untraced_registers 的路径：
        // - `vtype`/`vl`/`mstatus` 受跟踪且未被 ADDI 读取，其全局初态断言独立连通分量可安全投影，ADDI 正常放行；
        // - 若将 `mstatus` 放入 `untraced_registers` 或 `pc_tracking_verified == false`（旧缓存），则不再视为未读取而严格拒绝。
        let enc_x1 = zencode::encode("x1");
        let enc_mstatus = zencode::encode("mstatus");
        let enc_vtype = zencode::encode("vtype");
        let enc_vl = zencode::encode("vl");
        let mut symtab = isla_lib::ir::Symtab::new();
        let id_x1 = symtab.intern(&enc_x1);
        let id_mstatus = symtab.intern(&enc_mstatus);
        let id_vtype = symtab.intern(&enc_vtype);
        let id_vl = symtab.intern(&enc_vl);
        let mut shared_traced = SharedState::<B64>::empty(symtab);
        let mut s_global = Solver::<B64>::new(&context);
        let x1_g = s_global.declare_const(Ty::BitVec(64), loc);
        let mstatus_g = s_global.declare_const(Ty::BitVec(64), loc);
        let vtype_g = s_global.declare_const(Ty::BitVec(64), loc);
        let vl_g = s_global.declare_const(Ty::BitVec(64), loc);
        // 模拟 configs/riscv64.toml 全局入口约束（vtype/vl/mstatus 之间耦合，但与 x1 / ADDI 完全无关）。
        s_global.assert(Exp::Eq(Box::new(Exp::Extract(62, 9, Box::new(Exp::Var(vtype_g)))), Box::new(bits64(0, 54))));
        s_global.assert(Exp::Bvule(Box::new(Exp::Var(vl_g)), Box::new(bits64(64, 64))));
        s_global
            .assert(Exp::Eq(Box::new(Exp::Extract(35, 32, Box::new(Exp::Var(mstatus_g)))), Box::new(bits64(0xa, 4))));
        s_global.add_event(isla_lib::smt::Event::ReadReg(id_x1, Vec::new(), Val::Symbolic(x1_g)));
        let res_global = ResidentPath {
            coverage: Default::default(),
            clause_id: "ADDI_GLOBAL_DOMAIN".into(),
            signature: 210,
            checkpoint: checkpoint(&mut s_global),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("x1".into(), Val::Symbolic(x1_g)),
                    ("mstatus".into(), Val::Symbolic(mstatus_g)),
                    ("vtype".into(), Val::Symbolic(vtype_g)),
                    ("vl".into(), Val::Symbolic(vl_g)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let addi_step = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 })]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        // 受跟踪 + 验证通过 -> 放行！
        let c_traced = CompiledResidentPath::from_resident(&res_global, Some(&shared_traced), true);
        assert!(c_traced.traced_unread_regs.contains("mstatus"));
        assert!(c_traced.traced_unread_regs.contains("vtype"));
        assert!(c_traced.traced_unread_regs.contains("vl"));
        assert!(!c_traced.traced_unread_regs.contains("x1"));
        assert_eq!(c_traced.evaluate_step(&addi_step), Ok(Some(DagClassKey::new("ADDI_GLOBAL_DOMAIN", 210, ""))));

        // 旧缓存（pc_tracking_verified == false）-> 不得跳过，返回 Unbound！
        let c_legacy = CompiledResidentPath::from_resident(&res_global, Some(&shared_traced), false);
        assert!(c_legacy.traced_unread_regs.is_empty());
        assert!(matches!(c_legacy.evaluate_step(&addi_step), Err(ConcreteEvalResult::Unbound(_))));

        // mstatus 列入 untraced_registers -> 不得判定为未读取，返回 Unbound！
        shared_traced.untraced_registers.insert(id_mstatus);
        let _ = (id_vtype, id_vl);
        let c_untraced = CompiledResidentPath::from_resident(&res_global, Some(&shared_traced), true);
        assert!(!c_untraced.traced_unread_regs.contains("mstatus"));
        assert!(matches!(c_untraced.evaluate_step(&addi_step), Err(ConcreteEvalResult::Unbound(_))));

        // P1-3: 未知/错位 CSR 名称不得覆盖 x1/x0/PC 或冒充标准动态/静态 CSR。
        for bad in [
            "core   0: 3 0x80000000 (0x7c009073) c1984_x1 0x2a",
            "core   0: 3 0x80000000 (0x7c009073) c1984_x0 0x1",
            "core   0: 3 0x80000000 (0x7c009073) c1984_PC 0x10",
            "core   0: 3 0x80000000 (0x7c009073) c1984_pmpcfg0 0x2a",
            "core   0: 3 0x80000000 (0x35009073) c848_siselect 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x35009073) c848_miselect 0x1").unwrap().unparsed_commits,
            0
        );

        // P1-4: 重复 CSR、父子视图冲突、非 CSR 指令凭空写 CSR 全部拒绝。
        for bad in [
            "core   0: 3 0x80000000 (0x30009073) c768_mstatus 0x0 c768_mstatus 0x8",
            "core   0: 3 0x80000000 (0x00309073) c3_fcsr 0x0 c2_frm 0x1",
            "core   0: 3 0x80000000 (0x00500093) x1 0x5 c832_mscratch 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }

        // P1-5: vsstatus 不得由 mstatus 替代。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x20009073) c768_mstatus 0x8").unwrap().unparsed_commits
                > 0
        );

        // P1-6: H 扩展 HSV.W (0x6a20c073) 合法 4B 写放行，缺写或仅读拒绝。
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x6a20c073) mem 0x1000 0x11223344")
                .unwrap()
                .unparsed_commits,
            0
        );
        assert!(parse_spike_commit_line("core   0: 3 0x80000000 (0x6a20c073)").unwrap().unparsed_commits > 0);
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x6a20c073) mem 0x1000").unwrap().unparsed_commits > 0
        );

        // P2-1: mhpmevent17(0x331)/mhpmevent18(0x332) 与 mcyclecfgh(0x721)/minstretcfgh(0x722) 合法通过。
        for good in [
            "core   0: 3 0x80000000 (0x33109073) c817_mhpmevent17 0x1",
            "core   0: 3 0x80000000 (0x33209073) c818_mhpmevent18 0x1",
            "core   0: 3 0x80000000 (0x72109073) c1825_mcyclecfgh 0x1",
            "core   0: 3 0x80000000 (0x72209073) c1826_minstretcfgh 0x1",
        ] {
            assert_eq!(parse_spike_commit_line(good).unwrap().unparsed_commits, 0, "应放行：{good}");
        }

        // P2-2: 压缩 HINT C.LI x0, 1 (0x4005) 携带额外 x2 写回被拒绝。
        assert!(parse_spike_commit_line("core   0: 3 0x80000000 (0x4005) x2 0x9").unwrap().unparsed_commits > 0);
        assert_eq!(parse_spike_commit_line("core   0: 3 0x80000000 (0x4005)").unwrap().unparsed_commits, 0);

        // P2-3: RV32 SC.W 携带越界未符号扩展值 0x100000000 被 XLEN 校验拒绝。
        let sc_rv32_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af) x3 0x100000000").unwrap();
        assert!(!validate_commit_line_for_xlen(&sc_rv32_bad, 32));
        let sc_rv32_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x1820a1af) x3 0x00000001").unwrap();
        assert!(validate_commit_line_for_xlen(&sc_rv32_ok, 32));

        // P2-4: $encoding MixedBits 含 Select(arr, idx) 派生位段时可正确推导位宽并复核。
        let mut s_enc_arr = Solver::<B64>::new(&context);
        let enc_arr = s_enc_arr.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(16))), loc);
        let enc_lo16 =
            s_enc_arr.define_const(Exp::Select(Box::new(Exp::Var(enc_arr)), Box::new(bits64(0x800, 64))), loc);
        let res_enc_arr = ResidentPath {
            coverage: Default::default(),
            clause_id: "ENC_ARR_SELECT".into(),
            signature: 211,
            checkpoint: checkpoint(&mut s_enc_arr),
            path: SamplePath {
                terminal: Default::default(),
                pre: [(
                    "$encoding".into(),
                    Val::MixedBits(vec![BitsSegment::Concrete(B64::new(0x0050, 16)), BitsSegment::Symbolic(enc_lo16)]),
                )]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_enc_arr = CompiledResidentPath::from_resident(&res_enc_arr, None, true);
        // 16-bit stride: index 0x800 -> byte addr 0x1000..0x1002, LE 0x0093
        let mem_enc = BTreeMap::from([(0x1000u64, 0x93u8), (0x1001, 0x00)]);
        let step_enc_ok = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &mem_enc,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(c_enc_arr.evaluate_step(&step_enc_ok), Ok(Some(DagClassKey::new("ENC_ARR_SELECT", 211, ""))));
    }

    #[test]
    fn r43_fixes_cover_array_assert_projection_csr_rules_indirect_csr_trap_unread_rv32_and_cbo_zero() {
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::smtlib::Ty;
        use isla_lib::smt::{checkpoint, Solver};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let config = isla_lib::smt::Config::new();
        let context = isla_lib::smt::Context::new(config);
        let loc = isla_lib::source_loc::SourceLoc::unknown();

        // P1-1: 涉及具体内存数组 Select(M, ...) 的断言不可被投影忽略（即使关联符号 u 来自未读取寄存器）。
        let enc_u = zencode::encode("mstatus");
        let enc_x1 = zencode::encode("x1");
        let mut symtab = isla_lib::ir::Symtab::new();
        let _id_u = symtab.intern(&enc_u);
        let id_x1 = symtab.intern(&enc_x1);
        let shared = SharedState::<B64>::empty(symtab);
        let mut s_arr_proj = Solver::<B64>::new(&context);
        let u_sym = s_arr_proj.declare_const(Ty::BitVec(8), loc);
        let m_arr = s_arr_proj.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), loc);
        s_arr_proj.assert(Exp::Bvule(Box::new(Exp::Var(u_sym)), Box::new(bits64(0, 8))));
        s_arr_proj.assert(Exp::Eq(
            Box::new(Exp::Bvadd(
                Box::new(Exp::Var(u_sym)),
                Box::new(Exp::Select(Box::new(Exp::Var(m_arr)), Box::new(bits64(0x1000, 64)))),
            )),
            Box::new(bits64(0, 8)),
        ));
        let res_arr_proj = ResidentPath {
            coverage: Default::default(),
            clause_id: "MEM_ARR_NO_PROJ".into(),
            signature: 220,
            checkpoint: checkpoint(&mut s_arr_proj),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("mstatus".into(), Val::Symbolic(u_sym)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_arr_proj = CompiledResidentPath::from_resident(&res_arr_proj, Some(&shared), true);
        let mem_one = BTreeMap::from([(0x1000u64, 1u8)]);
        let step_mem_one = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &mem_one,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert!(matches!(c_arr_proj.evaluate_step(&step_mem_one), Err(ConcreteEvalResult::Unbound(_))));

        // P2-1: 异常后显式 Unknown 的未读取寄存器（mstatus）若约束独立于内存/观测寄存器，仍可投影放行 ADDI。
        let mut s_trap_proj = Solver::<B64>::new(&context);
        let x1_tp = s_trap_proj.declare_const(Ty::BitVec(64), loc);
        let ms_tp = s_trap_proj.declare_const(Ty::BitVec(64), loc);
        s_trap_proj
            .assert(Exp::Eq(Box::new(Exp::Extract(35, 32, Box::new(Exp::Var(ms_tp)))), Box::new(bits64(0xa, 4))));
        s_trap_proj.add_event(isla_lib::smt::Event::ReadReg(id_x1, Vec::new(), Val::Symbolic(x1_tp)));
        let res_trap_proj = ResidentPath {
            coverage: Default::default(),
            clause_id: "POST_TRAP_UNREAD_PROJ".into(),
            signature: 221,
            checkpoint: checkpoint(&mut s_trap_proj),
            path: SamplePath {
                terminal: Default::default(),
                pre: [
                    ("$encoding".into(), Val::Bits(B64::new(0x0050_0093, 32))),
                    ("x1".into(), Val::Symbolic(x1_tp)),
                    ("mstatus".into(), Val::Symbolic(ms_tp)),
                ]
                .into(),
                post: Default::default(),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        };
        let c_trap_proj = CompiledResidentPath::from_resident(&res_trap_proj, Some(&shared), true);
        let empty_mem = BTreeMap::new();
        let step_post_trap = ConcreteStepInput {
            encoding: 0x0050_0093,
            width: 32,
            registers: BTreeMap::from([
                ("x1".into(), ConcreteInputVal::Bits { value: 1, width: 64 }),
                ("mstatus".into(), ConcreteInputVal::Unknown),
            ]),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        assert_eq!(
            c_trap_proj.evaluate_step(&step_post_trap),
            Ok(Some(DagClassKey::new("POST_TRAP_UNREAD_PROJ", 221, "")))
        );

        // P1-2: 只读 CSRRS 写回、CSRRW 额外无关 CSR、HSV.W 夹带 CSR、RV64 C.LD/C.SD 夹带 CSR 全部拒绝。
        for bad in [
            "core   0: 3 0x80000000 (0x340020f3) x1 0x0 c832_mscratch 0x1",
            "core   0: 3 0x80000000 (0x34009073) c832_mscratch 0x0 c833_mepc 0x42",
            "core   0: 3 0x80000000 (0x6a20c073) mem 0x1000 0x11223344 c832_mscratch 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        let cld_csr =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x6000) x8 0x0 mem 0x1000 c1_fflags 0x1").unwrap();
        assert!(!validate_commit_line_for_xlen(&cld_csr, 64));
        let csd_csr =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xe000) mem 0x1000 0x1122334455667788 c768_mstatus 0x8")
                .unwrap();
        assert!(!validate_commit_line_for_xlen(&csd_csr, 64));

        // P1-3 & P2-6: 拒绝未知 CSR 冒充 vr0/reservation_addr，拒绝 pmpaddr00 / pmpaddr+0 非规范后缀。
        for bad in [
            "core   0: 3 0x80000000 (0x7c009073) c1984_vr0 0x2a",
            "core   0: 3 0x80000000 (0x7c009073) c1984_reservation_addr 0x42",
            "core   0: 3 0x80000000 (0x3b009073) c944_pmpaddr00 0x1",
            "core   0: 3 0x80000000 (0x3b009073) c944_pmpaddr+0 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }

        // P1-4: miselect 切换后立即失效 mireg。
        let mut r_ind = SpikeRollingState::new(64, BTreeMap::new());
        r_ind.apply_commits(&[
            SpikeCommit::Csr("miselect".into(), 0x30),
            SpikeCommit::Csr("mireg".into(), 0x55),
            SpikeCommit::Csr("miselect".into(), 0x31),
        ]);
        let nop_line = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        assert_eq!(r_ind.prestate_for_line(&nop_line).registers.get("mireg"), Some(&ConcreteInputVal::Unknown));

        // P2-2: 无 Zilsd 的 RV32 拒绝 SD/LD/ADDIW/HSV.D。
        let r_rv32_no_zilsd = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gc");
        for rv64_only in [
            "core   0: 3 0x80000000 (0x0020b023) mem 0x1000 0x0000000000000001",
            "core   0: 3 0x80000000 (0x0000b103) x2 0x1 mem 0x1000",
            "core   0: 3 0x80000000 (0x0010809b) x1 0x2",
            "core   0: 3 0x80000000 (0x6e20c073) mem 0x1000 0x0000000000000001",
        ] {
            let parsed = parse_spike_commit_line(rv64_only).unwrap();
            assert!(!r_rv32_no_zilsd.validate_commit_line(&parsed), "RV32 应拒绝：{rv64_only}");
        }

        // P2-3: 内存写地址溢出回绕（0xffffffffffffffff 写 4B）被拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a023) mem 0xffffffffffffffff 0x12345678")
                .unwrap()
                .unparsed_commits
                > 0
        );

        // P2-4: RV64 下 mcountinhibit 位宽为 32 位。
        let mut r_mci = SpikeRollingState::new(64, BTreeMap::new());
        r_mci.apply_commits(&[SpikeCommit::Csr("mcountinhibit".into(), 0x5)]);
        assert_eq!(
            r_mci.prestate_for_line(&nop_line).registers.get("mcountinhibit"),
            Some(&ConcreteInputVal::Bits { value: 0x5, width: 32 })
        );

        // P2-5: CBO.ZERO (0x0040a00f) 合法 64B 零写放行，缺失写或非零写拒绝。
        let cbo_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x0000000000000000 mem 0x1008 0x0000000000000000 mem 0x1010 0x0000000000000000 mem 0x1018 0x0000000000000000 mem 0x1020 0x0000000000000000 mem 0x1028 0x0000000000000000 mem 0x1030 0x0000000000000000 mem 0x1038 0x0000000000000000",
        )
        .unwrap();
        assert_eq!(cbo_ok.unparsed_commits, 0);
        assert!(parse_spike_commit_line("core   0: 3 0x80000000 (0x0040a00f)").unwrap().unparsed_commits > 0);
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x0000000000000001")
                .unwrap()
                .unparsed_commits
                > 0
        );
    }

    #[test]
    fn r44_fixes_cover_system_funct3_0_directional_csr_aliases_custom_csr_namespace_vsetvl_cbo_zero_hlv_and_ro_csr() {
        // P1-1: SYSTEM funct3 == 0（WFI/SFENCE.VMA）拒绝任意 CSR 提交；MRET 放行合法 mstatus 更新并拒绝无关 mscratch。
        for bad in [
            "core   0: 3 0x80000000 (0x10500073) c832_mscratch 0x1", // WFI + mscratch
            "core   0: 3 0x80000000 (0x12000073) c832_mscratch 0x1", // SFENCE.VMA + mscratch
            "core   0: 3 0x80000000 (0x30200073) c832_mscratch 0x1", // MRET + mscratch
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x80").unwrap().unparsed_commits,
            0
        );

        // P1-2: CSR 别名有向性——写 fflags 不得改写 frm，写 vstart 不得改写 vcsr；写 fcsr 允许拆分为 fflags+frm。
        for bad in [
            "core   0: 3 0x80000000 (0x00109073) c1_fflags 0x0 c2_frm 0x3",
            "core   0: 3 0x80000000 (0x00809073) c8_vstart 0x1 c15_vcsr 0x7",
            "core   0: 3 0x80000000 (0x00909073) c9_vxsat 0x1 c10_vxrm 0x2",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00309073) c1_fflags 0x1 c2_frm 0x2")
                .unwrap()
                .unparsed_commits,
            0
        );

        // P1-3: 未知 CSR 不得冒充 mireg2..6 / tdata1_0，且合法未知自定义 CSR 隔离在独立命名空间不污染架构前态。
        for bad in [
            "core   0: 3 0x80000004 (0x7c009073) c1984_mireg2 0x42",
            "core   0: 3 0x80000004 (0x7c009073) c1984_tdata1_0 0x42",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        let custom_line = parse_spike_commit_line("core   0: 3 0x80000004 (0x7c009073) c1984_vendor_aux 0x99").unwrap();
        assert_eq!(custom_line.unparsed_commits, 0);
        let mut r_custom = SpikeRollingState::new(64, BTreeMap::new());
        r_custom.apply_commits(&custom_line.commits);
        let nop_line = parse_spike_commit_line("core   0: 3 0x80000008 (0x00000013)").unwrap();
        assert!(!r_custom.prestate_for_line(&nop_line).registers.contains_key("vendor_aux"));

        // P1-4: VSETVLI (0x0000f157, rd=x2) 要求写 x2 且拒绝内存写/无关 CSR，放行合法 vl/vtype 提交。
        for bad in [
            "core   0: 3 0x80000000 (0x0000f157)",
            "core   0: 3 0x80000000 (0x0000f157) mem 0x1008 0x01 c832_mscratch 0x9",
            "core   0: 3 0x80000000 (0x0000f157) x2 0x4 c832_mscratch 0x9",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0000f157) x2 0x4 c3104_vl 0x4 c3105_vtype 0x0")
                .unwrap()
                .unparsed_commits,
            0
        );

        // P2-1: CBO.ZERO 拒绝重叠、空洞及未对齐清零区间。
        for bad in [
            "core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x0000000000000000 mem 0x1000 0x0000000000000000",
            "core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x00 mem 0x1010 0x00",
            "core   0: 3 0x80000000 (0x0040a00f) mem 0x1008 0x0000000000000000 mem 0x1010 0x0000000000000000",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }

        // P2-2: RV32 拒绝 HLV.D (0x6c00c173) 和 HLV.WU (0x6810c173)，保留合法 RV32 HLV.W (0x6800c173) 和 HLVX.WU (0x6830c173)。
        for bad in [
            "core   0: 3 0x80000000 (0x6c00c173) x2 0x1 mem 0x1000",
            "core   0: 3 0x80000000 (0x6810c173) x2 0x1 mem 0x1000",
        ] {
            let parsed = parse_spike_commit_line(bad).unwrap();
            assert!(!validate_commit_line_for_xlen(&parsed, 32), "RV32 应拒绝：{bad}");
        }
        for ok in [
            "core   0: 3 0x80000000 (0x6800c173) x2 0x1 mem 0x1000",
            "core   0: 3 0x80000000 (0x6830c173) x2 0x1 mem 0x1000",
        ] {
            let parsed = parse_spike_commit_line(ok).unwrap();
            assert!(validate_commit_line_for_xlen(&parsed, 32), "RV32 应放行：{ok}");
        }

        // P2-3: 显式写只读 CSR（csr[11:10] == 0b11，如 CSRRW vl）一律拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc2009073) c3104_vl 0x40").unwrap().unparsed_commits > 0
        );
    }

    #[test]
    fn r45_fixes_cover_sibling_parent_csr_vsetvl_consistency_mret_xlen_vadd_fp_store_and_cbo_read() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: 写 fflags 时提交父视图 fcsr 不得篡改已知兄弟位域 frm（frm=1 vs fcsr=0x60 -> frm=3）。
        let mut r_fcsr = SpikeRollingState::new(64, BTreeMap::new());
        let l1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x0020d073) c2_frm 0x1").unwrap();
        assert_eq!(l1.unparsed_commits, 0);
        assert!(r_fcsr.validate_commit_line(&l1));
        r_fcsr.apply_line_commits(&l1);
        let l2_bad = parse_spike_commit_line("core   0: 3 0x80000004 (0x00105073) c3_fcsr 0x60").unwrap();
        assert!(!r_fcsr.validate_commit_line(&l2_bad));
        let l2_bad_uimm = parse_spike_commit_line("core   0: 3 0x80000004 (0x00105073) c3_fcsr 0x21").unwrap();
        assert!(!r_fcsr.validate_commit_line(&l2_bad_uimm));
        let l2_ok = parse_spike_commit_line("core   0: 3 0x80000004 (0x00105073) c3_fcsr 0x20").unwrap();
        assert!(r_fcsr.validate_commit_line(&l2_ok));

        // P1-2: VSETIVLI 拒绝 rd != vl 与 vstart != 0；缺失 vtype 时显式失效。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc0017157) x2 0x2 c3104_vl 0x5 c8_vstart 0x7")
                .unwrap()
                .unparsed_commits
                > 0
        );
        let mut r_v = SpikeRollingState::new(64, BTreeMap::new());
        r_v.apply_commits(&[SpikeCommit::Csr("vtype".into(), 0x12), SpikeCommit::Csr("vstart".into(), 0x3)]);
        let vset_min = parse_spike_commit_line("core   0: 3 0x80000000 (0x0000f157) x2 0x4").unwrap();
        assert_eq!(vset_min.unparsed_commits, 0);
        r_v.apply_line_commits(&vset_min);
        let pre_v = r_v.prestate_for_line(&nop);
        assert_eq!(pre_v.registers.get("vtype"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(pre_v.registers.get("vl"), Some(&ConcreteInputVal::Bits { value: 4, width: 64 }));
        assert_eq!(pre_v.registers.get("vstart"), Some(&ConcreteInputVal::Bits { value: 0, width: 64 }));

        // P1-3: RV64 MRET 拒绝 mstatush 与 hstatus；无状态提交的 MRET 失效 mstatus。
        let mret_mstatush = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c784_mstatush 0x80").unwrap();
        assert!(!validate_commit_line_for_xlen(&mret_mstatush, 64));
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c1536_hstatus 0x80").unwrap().unparsed_commits
                > 0
        );
        let mut r_mret = SpikeRollingState::new(64, BTreeMap::new());
        r_mret.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x1800)]);
        let mret_bare = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073)").unwrap();
        r_mret.apply_line_commits(&mret_bare);
        assert_eq!(r_mret.prestate_for_line(&nop).registers.get("mstatus"), Some(&ConcreteInputVal::Unknown));

        // P1-4: 普通向量算术指令 VADD.VV (0x022180d7) 保守拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x022180d7) x7 0x77 mem 0x1000 0x21 c832_mscratch 0x88")
                .unwrap()
                .unparsed_commits
                > 0
        );

        // P1-5: 浮点存储 FSW (0x00002027) 禁止写 fflags/fcsr。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00002027) mem 0x0 0x00000000 c1_fflags 0x10")
                .unwrap()
                .unparsed_commits
                > 0
        );

        // P2-1: CBO.ZERO 截短缺失写值（被误解为 MemRead）必须被拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x0000000000000000 mem 0x1008")
                .unwrap()
                .unparsed_commits
                > 0
        );

        // P2-2: 向量配置独立反例（仅多余内存写、rd==0 写 x2，覆盖 VSETVLI/VSETIVLI/VSETVL）。
        for bad in [
            "core   0: 3 0x80000000 (0x0000f157) x2 0x4 mem 0x1000 0x01",
            "core   0: 3 0x80000000 (0x0000f057) x2 0x4",
            "core   0: 3 0x80000000 (0xc0017057) x2 0x4",
            "core   0: 3 0x80000000 (0x8020f057) x2 0x4",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
    }

    #[test]
    fn r46_fixes_cover_stream_parity_vector_0x77_priv_invalidation_rv64_h_csr_fp_bitmask_and_cbo_64b() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        let empty_eval = OfflineReplayEvaluator::<B64> { paths: Vec::new() };

        // P1-1: 离线日志流入口 evaluate_commitlog_stream 与在线入口共用校验和失效逻辑。
        let log_sibling =
            "core   0: 3 0x80000000 (0x0020d073) c2_frm 0x1\ncore   0: 3 0x80000004 (0x00105073) c3_fcsr 0x60\n";
        let mut r_stream = SpikeRollingState::new(64, BTreeMap::new());
        let mut diag_stream = ReplayEvalDiagnostics::default();
        empty_eval
            .evaluate_commitlog_stream(std::io::Cursor::new(log_sibling), &mut r_stream, 10, &mut diag_stream)
            .unwrap();
        assert_eq!(diag_stream.unparsed_spike_commits, 1);
        assert_eq!(
            r_stream.prestate_for_line(&nop).registers.get("frm"),
            Some(&ConcreteInputVal::Bits { value: 1, width: 3 })
        );

        // P1-2: 拒绝 0x77 向量指令与纯向量存储 VSE8.V。
        for bad in [
            "core   0: 3 0x80000000 (0xa281a277) x7 0x77 c832_mscratch 0x88",
            "core   0: 3 0x80000004 (0x02008027) mem 0x1000 0x01",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }

        // P1-3: 特权返回按指令和 XLEN 精细失效（RV32 MRET 缺 mstatush、SRET 缺 hstatus、MNRET 缺 mnstatus）。
        let mut r32_mret = SpikeRollingState::new(32, BTreeMap::new());
        r32_mret.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x1), SpikeCommit::Csr("mstatush".into(), 0x2)]);
        let mret_lo_only = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x8").unwrap();
        r32_mret.apply_line_commits(&mret_lo_only);
        assert_eq!(r32_mret.prestate_for_line(&nop).registers.get("mstatush"), Some(&ConcreteInputVal::Unknown));
        assert_eq!(r32_mret.prestate_for_line(&nop).registers.get("mstatus"), Some(&ConcreteInputVal::Unknown));

        let mut r_sret = SpikeRollingState::new(64, BTreeMap::new());
        r_sret.apply_commits(&[SpikeCommit::Csr("hstatus".into(), 0x80)]);
        let sret_m = parse_spike_commit_line("core   0: 3 0x80000000 (0x10200073) c768_mstatus 0x8").unwrap();
        r_sret.apply_line_commits(&sret_m);
        assert_eq!(r_sret.prestate_for_line(&nop).registers.get("hstatus"), Some(&ConcreteInputVal::Unknown));

        let mut r_mnret = SpikeRollingState::new(64, BTreeMap::new());
        r_mnret.apply_commits(&[SpikeCommit::Csr("mnstatus".into(), 0x8)]);
        let mnret_m = parse_spike_commit_line("core   0: 3 0x80000000 (0x70200073) c768_mstatus 0x8").unwrap();
        r_mnret.apply_line_commits(&mnret_m);
        assert_eq!(r_mnret.prestate_for_line(&nop).registers.get("mnstatus"), Some(&ConcreteInputVal::Unknown));

        // P1-4: MRET 拒绝 sstatus；RV64 拒绝 mhpmevent3h 提交与只读访问 mstatush。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c256_sstatus 0x8").unwrap().unparsed_commits
                > 0
        );
        let rv64_hpmh = parse_spike_commit_line("core   0: 3 0x80000000 (0x72309073) c1827_mhpmevent3h 0x1").unwrap();
        assert!(!validate_commit_line_for_xlen(&rv64_hpmh, 64));
        let rv64_ro_mstatush = parse_spike_commit_line("core   0: 3 0x80000004 (0x310020f3) x1 0x80").unwrap();
        assert!(!validate_commit_line_for_xlen(&rv64_ro_mstatush, 64));

        // P1-5: 浮点运算 FADD.S 禁止经 fcsr 篡改已知 frm；FLW 禁止经 mstatus 篡改无关 MIE 位。
        let mut r_fp = SpikeRollingState::new(64, BTreeMap::new());
        r_fp.apply_commits(&[SpikeCommit::Csr("frm".into(), 1), SpikeCommit::Csr("mstatus".into(), 0x2008)]);
        let fadd_bad = parse_spike_commit_line("core   0: 3 0x80000004 (0x003170d3) f1 0x0 c3_fcsr 0x60").unwrap();
        assert!(!r_fp.validate_commit_line(&fadd_bad));
        let flw_bad = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x0000a087) f1 0x0 mem 0x1000 c768_mstatus 0x8000000000006000",
        )
        .unwrap();
        assert!(!r_fp.validate_commit_line(&flw_bad));
        let flw_ok = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x0000a087) f1 0x0 mem 0x1000 c768_mstatus 0x8000000000006008",
        )
        .unwrap();
        assert!(r_fp.validate_commit_line(&flw_ok));

        // P2-2: CBO.ZERO 截短为 8B 写被拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0040a00f) mem 0x1000 0x0000000000000000")
                .unwrap()
                .unparsed_commits
                > 0
        );

        // P2-3: 单一违规因素独立验证（仅 rd!=vl、仅 vstart!=0、VSETIVLI/VSETVL 仅多余内存写）。
        for bad in [
            "core   0: 3 0x80000000 (0xc0017157) x2 0x2 c3104_vl 0x1 c8_vstart 0x0",
            "core   0: 3 0x80000000 (0xc0017157) x2 0x2 c3104_vl 0x2 c8_vstart 0x7",
            "core   0: 3 0x80000000 (0xc0017157) x2 0x2 mem 0x1000 0x01",
            "core   0: 3 0x80000000 (0x8020f157) x2 0x2 mem 0x1000 0x01",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "应拒绝：{bad}");
        }
    }

    #[test]
    fn r47_fixes_cover_outcome_retire_csr_status_masks_fflags_rv64_csrs_missing_priv_vsetvl_csrrwi_and_utf8_parity() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        let empty_eval = OfflineReplayEvaluator::<B64> { paths: Vec::new() };

        // P1-1: SailException、Illegal_Instruction、Guarded、SymbolicCtor 终态结局校验。
        use isla_lib::executor::samples::SamplePath;
        use isla_lib::smt::{checkpoint, Config, Context, Solver};
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = isla_lib::ir::Symtab::new();
        let enc_retire = zencode::encode("Retire_Success");
        let enc_illegal = zencode::encode("Illegal_Instruction");
        let enc_trap = zencode::encode("Trap");
        let retire_name = symtab.intern(&enc_retire);
        let illegal_name = symtab.intern(&enc_illegal);
        let trap_name = symtab.intern(&enc_trap);
        let shared = SharedState::<B64>::empty(symtab);
        let smt_cfg = Config::new();
        let context = Context::new(smt_cfg);
        let loc = SourceLoc::unknown();
        let enc_addi = 0x0050_0093u32;
        let make_outcome_path =
            |clause: &str, sig: u64, terminal: Terminal, result: Val<B64>, solver: &mut Solver<B64>| ResidentPath {
                coverage: Default::default(),
                clause_id: clause.into(),
                signature: sig,
                path: SamplePath {
                    pre: BTreeMap::from([("$encoding".into(), Val::Bits(B64::new(enc_addi as u64, 32)))]),
                    post: BTreeMap::new(),
                    result,
                    terminal,
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                checkpoint: checkpoint(solver),
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            };
        let empty_mem = BTreeMap::new();
        let step_addi = ConcreteStepInput {
            encoding: enc_addi,
            width: 32,
            registers: BTreeMap::new(),
            relocatable_regs: BTreeSet::new(),
            memory: &empty_mem,
            exclusive_write_succeeded: None,
            exclusive_write_commit: None,
        };
        // (a) SailException 与静态 Illegal_Instruction / Trap 单独存在均拒绝；与 Retire_Success 并存时不产生歧义。
        let mut s_plain = Solver::<B64>::new(&context);
        let p_sail_exc = make_outcome_path(
            "ADDI",
            1,
            Terminal::SailException { throw_location: "test".into() },
            Val::Ctor(retire_name, Box::new(Val::Unit)),
            &mut s_plain,
        );
        let p_illegal =
            make_outcome_path("ADDI", 2, Terminal::Normal, Val::Ctor(illegal_name, Box::new(Val::Unit)), &mut s_plain);
        let p_trap =
            make_outcome_path("ADDI", 3, Terminal::Normal, Val::Ctor(trap_name, Box::new(Val::Unit)), &mut s_plain);
        let p_retire =
            make_outcome_path("ADDI", 4, Terminal::Normal, Val::Ctor(retire_name, Box::new(Val::Unit)), &mut s_plain);
        let eval_only_exc =
            OfflineReplayEvaluator::new(&[p_sail_exc.clone(), p_illegal.clone(), p_trap.clone()], Some(&shared));
        let mut d_exc = ReplayEvalDiagnostics::default();
        assert!(eval_only_exc.evaluate_single_step(&step_addi, &mut d_exc).is_none());
        let eval_mixed = OfflineReplayEvaluator::new(&[p_sail_exc, p_illegal, p_trap, p_retire], Some(&shared));
        let mut d_mix = ReplayEvalDiagnostics::default();
        let hit = eval_mixed.evaluate_single_step(&step_addi, &mut d_mix).expect("应唯一匹配 Retire_Success");
        assert_eq!(hit.path_signature(), 4);
        assert_eq!(d_mix.ambiguous_steps, 0);

        // (b) Val::Guarded 与 Val::SymbolicCtor 按具体求值后的激活构造子判定。
        let mut s_guarded = Solver::<B64>::new(&context);
        let cond_false = s_guarded.define_const(Exp::Bool(false), loc);
        let cond_true = s_guarded.define_const(Exp::Bool(true), loc);
        let p_guarded_bad = make_outcome_path(
            "ADDI",
            5,
            Terminal::Normal,
            Val::Guarded(
                cond_false,
                Box::new((Val::Ctor(retire_name, Box::new(Val::Unit)), Val::Ctor(illegal_name, Box::new(Val::Unit)))),
            ),
            &mut s_guarded,
        );
        let p_guarded_ok = make_outcome_path(
            "ADDI",
            6,
            Terminal::Normal,
            Val::Guarded(
                cond_true,
                Box::new((Val::Ctor(retire_name, Box::new(Val::Unit)), Val::Ctor(illegal_name, Box::new(Val::Unit)))),
            ),
            &mut s_guarded,
        );
        let eval_guarded = OfflineReplayEvaluator::new(&[p_guarded_bad, p_guarded_ok], Some(&shared));
        let mut d_g = ReplayEvalDiagnostics::default();
        assert_eq!(eval_guarded.evaluate_single_step(&step_addi, &mut d_g).unwrap().path_signature(), 6);

        let mut s_symctor = Solver::<B64>::new(&context);
        let tag_illegal = s_symctor.define_const(Exp::Bits64(B64::new(illegal_name.as_u32() as u64, 32)), loc);
        let tag_retire = s_symctor.define_const(Exp::Bits64(B64::new(retire_name.as_u32() as u64, 32)), loc);
        let mut choices = isla_lib::ir::StructFields::default();
        choices.insert(retire_name, Val::Unit);
        choices.insert(illegal_name, Val::Unit);
        let p_sc_bad = make_outcome_path(
            "ADDI",
            7,
            Terminal::Normal,
            Val::SymbolicCtor(tag_illegal, choices.clone()),
            &mut s_symctor,
        );
        let p_sc_ok =
            make_outcome_path("ADDI", 8, Terminal::Normal, Val::SymbolicCtor(tag_retire, choices), &mut s_symctor);
        let eval_sc = OfflineReplayEvaluator::new(&[p_sc_bad, p_sc_ok], Some(&shared));
        let mut d_sc = ReplayEvalDiagnostics::default();
        assert_eq!(eval_sc.evaluate_single_step(&step_addi, &mut d_sc).unwrap().path_signature(), 8);

        // P1-2: 显式 CSR 写不得经附带状态视图篡改无关位（fflags/vxrm/sstatus 经 mstatus 改 MIE；sie 经 mie 改 MIE）。
        let mut r_csr = SpikeRollingState::new(64, BTreeMap::new());
        r_csr.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x8000_000a_0000_6208),
            SpikeCommit::Csr("mie".into(), 0x888),
        ]);
        for bad in [
            "core   0: 3 0x80000000 (0x00105073) c1_fflags 0x0 c768_mstatus 0x8000000a00006200",
            "core   0: 3 0x80000000 (0x00a05073) c10_vxrm 0x0 c768_mstatus 0x8000000a00006600",
            "core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x8000000a00006200",
            "core   0: 3 0x80000000 (0x10405073) c772_mie 0x880",
        ] {
            let line = parse_spike_commit_line(bad).unwrap();
            assert!(!r_csr.validate_commit_line(&line), "显式 CSR 写无关位篡改应拒绝：{bad}");
        }

        // P1-3: 浮点/向量操作缺少状态提交时推进 FS/VS->Dirty+SD=1；显式提交禁止清除 FS/VS 或在 FS/VS=Off 时执行。
        let mut r_dirty = SpikeRollingState::new(64, BTreeMap::new());
        r_dirty.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_2208)]);
        let flw_no_mstatus = parse_spike_commit_line("core   0: 3 0x80000000 (0x0000a087) f1 0x5 mem 0x1000").unwrap();
        assert!(r_dirty.validate_commit_line(&flw_no_mstatus));
        r_dirty.apply_line_commits(&flw_no_mstatus);
        assert_eq!(
            r_dirty.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x8000_000a_0000_6208, width: 64 })
        );
        let flw_clear_fs =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x0000a087) f1 0x5 mem 0x1000 c768_mstatus 0xa00000208")
                .unwrap();
        assert!(!r_dirty.validate_commit_line(&flw_clear_fs));
        let vset_no_mstatus =
            parse_spike_commit_line("core   0: 3 0x80000008 (0xc0017157) x2 0x2 c3104_vl 0x2 c3105_vtype 0x0").unwrap();
        assert!(r_dirty.validate_commit_line(&vset_no_mstatus));
        r_dirty.apply_line_commits(&vset_no_mstatus);
        assert_eq!(
            r_dirty.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x8000_000a_0000_6608, width: 64 })
        );

        // P1-4: 浮点运算禁止清除已累积 fflags，但显式 CSRRWI 允许清零。
        let mut r_ff = SpikeRollingState::new(64, BTreeMap::new());
        r_ff.apply_commits(&[
            SpikeCommit::Csr("fflags".into(), 0x1),
            SpikeCommit::Csr("mstatus".into(), 0x8000_000a_0000_6008),
        ]);
        let fadd_clr_sub = parse_spike_commit_line("core   0: 3 0x80000000 (0x003170d3) f1 0x0 c1_fflags 0x0").unwrap();
        assert!(!r_ff.validate_commit_line(&fadd_clr_sub));
        let fadd_clr_parent =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x003170d3) f1 0x0 c3_fcsr 0x0").unwrap();
        assert!(!r_ff.validate_commit_line(&fadd_clr_parent));
        let csrrwi_clr = parse_spike_commit_line("core   0: 3 0x80000000 (0x00105073) c1_fflags 0x0").unwrap();
        assert!(r_ff.validate_commit_line(&csrrwi_clr));

        // P1-5: RV64 拒绝 htimedeltah/mstateen0h/hstateen0h/pmpcfg1，RV32 放行。
        for line_str in [
            "core   0: 3 0x80000000 (0x615020f3) x1 0x0",
            "core   0: 3 0x80000000 (0x31c020f3) x1 0x0",
            "core   0: 3 0x80000000 (0x61c020f3) x1 0x0",
            "core   0: 3 0x80000000 (0x3a1020f3) x1 0x0",
        ] {
            let parsed = parse_spike_commit_line(line_str).unwrap();
            assert!(!validate_commit_line_for_xlen(&parsed, 64), "RV64 应拒绝：{line_str}");
            assert!(validate_commit_line_for_xlen(&parsed, 32), "RV32 应放行：{line_str}");
        }

        // P1-6: 缺失特权级字段的提交行判为 MalformedCommitLine，真实反汇编行判为 NotCommitLine。
        assert!(matches!(
            classify_spike_commit_line("core   0: 0x80000000 (0x00500093) x1 0x5"),
            SpikeLineParse::MalformedCommitLine
        ));
        assert!(matches!(
            classify_spike_commit_line("core   0: 0x80000000 (0x00500093) addi ra, zero, 5"),
            SpikeLineParse::NotCommitLine
        ));

        // P2-1: VSETIVLI AVL=2 拒绝 vl>AVL 与 vill=1 且 vl!=0，放行 vill=1 且 vl=0。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc0017157) x2 0x5 c3104_vl 0x5 c3105_vtype 0x0")
                .unwrap()
                .unparsed_commits
                > 0
        );
        let r_vl = SpikeRollingState::new(64, BTreeMap::new());
        let vill_bad = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc0017157) x2 0x2 c3104_vl 0x2 c3105_vtype 0x8000000000000000",
        )
        .unwrap();
        assert!(!r_vl.validate_commit_line(&vill_bad));
        let vill_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc0017157) x2 0x0 c3104_vl 0x0 c3105_vtype 0x8000000000000000",
        )
        .unwrap();
        assert!(r_vl.validate_commit_line(&vill_ok));

        // P2-2: CSRRWI 直接提交子视图与父视图执行一致的 uimm 校验。
        let csrrwi_sub_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x00105073) c1_fflags 0x1").unwrap();
        let csrrwi_parent_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x00105073) c3_fcsr 0x1").unwrap();
        assert!(!r_vl.validate_commit_line(&csrrwi_sub_bad));
        assert!(!r_vl.validate_commit_line(&csrrwi_parent_bad));

        // P2-3: DRET 缺失 dcsr 时失效 dcsr；双入口在相同字节流（含非法 UTF-8）下行为严格一致。
        let mut r_dret = SpikeRollingState::new(64, BTreeMap::new());
        r_dret.apply_commits(&[SpikeCommit::Csr("dcsr".into(), 0x4000_0003)]);
        let dret_m = parse_spike_commit_line("core   0: 3 0x80000000 (0x7b200073) c768_mstatus 0x8").unwrap();
        r_dret.apply_line_commits(&dret_m);
        assert_eq!(r_dret.prestate_for_line(&nop).registers.get("dcsr"), Some(&ConcreteInputVal::Unknown));

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let tmp_dir = std::env::temp_dir().join(format!("isla-r47-parity-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&tmp_dir);
            std::fs::create_dir_all(&tmp_dir).unwrap();
            let valid_plus_fault =
                b"core   0: 3 0x80000000 (0x0020d073) c2_frm 0x1\ncore   0: 3 0x80000004 (0x00105073) c3_fcsr 0x60\n";
            let payload_valid = tmp_dir.join("valid.bin");
            std::fs::write(&payload_valid, valid_plus_fault).unwrap();
            let mock_spike = tmp_dir.join("mock_spike.sh");
            std::fs::write(&mock_spike, "#!/bin/sh\ncat \"$4\" >&2\n").unwrap();
            std::fs::set_permissions(&mock_spike, std::fs::Permissions::from_mode(0o755)).unwrap();

            let cfg = ReplayDagCovConfig {
                manifest_path: tmp_dir.join("m.txt"),
                output_path: tmp_dir.join("out.jsonl"),
                interval_secs: None,
                timeseries_output_path: None,
                spike_bin: mock_spike.clone(),
                spike_isa: "rv64gc".into(),
                spike_timeout: Duration::from_secs(5),
                max_steps_per_elf: 10,
                protected_paths: Vec::new(),
            };
            let mut r_off = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_off = ReplayEvalDiagnostics::default();
            let obs_off = empty_eval
                .evaluate_commitlog_stream(std::io::Cursor::new(valid_plus_fault), &mut r_off, 10, &mut d_off)
                .unwrap();
            let mut r_on = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_on = ReplayEvalDiagnostics::default();
            let obs_on = stream_spike_and_evaluate(&cfg, &payload_valid, &empty_eval, &mut r_on, &mut d_on).unwrap();
            assert_eq!(obs_off, obs_on);
            assert_eq!(d_off.unparsed_spike_commits, d_on.unparsed_spike_commits);
            assert_eq!(r_off.prestate_for_line(&nop).registers, r_on.prestate_for_line(&nop).registers);

            // 非法 UTF-8：双入口均返回 Err，不再用 lossy 替换静默放行。
            let bad_utf8 = b"core   0: 3 0x80000000 (0x00500093) \xff\xfe\n";
            let payload_bad = tmp_dir.join("bad_utf8.bin");
            std::fs::write(&payload_bad, bad_utf8).unwrap();
            let mut r_off_bad = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_off_bad = ReplayEvalDiagnostics::default();
            assert!(empty_eval
                .evaluate_commitlog_stream(std::io::Cursor::new(bad_utf8), &mut r_off_bad, 10, &mut d_off_bad)
                .is_err());
            let mut r_on_bad = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_on_bad = ReplayEvalDiagnostics::default();
            assert!(stream_spike_and_evaluate(&cfg, &payload_bad, &empty_eval, &mut r_on_bad, &mut d_on_bad).is_err());
            let _ = std::fs::remove_dir_all(&tmp_dir);
        }
    }

    #[test]
    fn r48_fixes_cover_paging_va_guard_cross_status_csr_ro_off_rv64_csrs_priv_utf8_exit_vsetvl_zero_spelp_executed_and_ignored_csr_writes(
    ) {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        let empty_eval = OfflineReplayEvaluator::<B64> { paths: Vec::new() };

        // P1-1: 分页模式（satp.MODE != 0）下 S/U 态或 M 态 MPRV=1 访存阻断，M 态 Bare (MPRV=0) 放行。
        let mut r_pg = SpikeRollingState::new(64, BTreeMap::new());
        r_pg.apply_commits(&[SpikeCommit::Csr("satp".into(), 0x8000_0000_0008_0000)]);
        let s_store = parse_spike_commit_line("core   0: 1 0x4000 (0x00112023) mem 0x4000 0x11223344").unwrap();
        assert!(!r_pg.validate_commit_line(&s_store), "Sv39 分页下 S 态访存不得混用 VA 与物理内存镜像");
        let m_store_bare =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00112023) mem 0x80001000 0x11223344").unwrap();
        assert!(r_pg.validate_commit_line(&m_store_bare), "M 态 MPRV=0 物理寻址应放行");
        r_pg.apply_commits(&[SpikeCommit::Csr("mstatus".into(), (1 << 17) | (1 << 11))]); // MPRV=1, MPP=S
        assert!(!r_pg.validate_commit_line(&m_store_bare), "M 态 MPRV=1 且 MPP=S 在 Sv39 下应阻断");

        // P1-2: 切换 mstatus / sstatus 提交视图仍保护共享无关位；同条提交 mstatus 与 sstatus 共享位矛盾亦拒绝。
        let mut r_cross = SpikeRollingState::new(64, BTreeMap::new());
        r_cross.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x2200)]); // FS=Initial, VS=Initial
        let flw_sstatus_clobber_vs = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x0000a087) f1 0x5 mem 0x1000 c256_sstatus 0x8000000000006000",
        )
        .unwrap();
        assert!(!r_cross.validate_commit_line(&flw_sstatus_clobber_vs), "经 sstatus 提交清除已知 mstatus.VS 应拒绝");
        let flw_sstatus_keep_vs = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x0000a087) f1 0x5 mem 0x1000 c256_sstatus 0x8000000000006200",
        )
        .unwrap();
        assert!(r_cross.validate_commit_line(&flw_sstatus_keep_vs));
        let conflict_ms_ss =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30005073) c768_mstatus 0x2200 c256_sstatus 0x2000")
                .unwrap();
        assert!(!r_cross.validate_commit_line(&conflict_ms_ss), "同条提交 mstatus 与 sstatus 共享位矛盾应拒绝");

        // P1-3: 只读 CSR 访问（CSRRS rs1=x0）同样校验已知 FS/VS=Off；普通 RV64I（非 Zfinx）即使 misa.F=D=0 仍受阻，
        // 仅真实 Zfinx 配置放行且不置脏 FS/SD。
        let mut r_off = SpikeRollingState::new(64, BTreeMap::new());
        r_off.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0)]);
        let ro_fflags = parse_spike_commit_line("core   0: 3 0x80000000 (0x001020f3) x1 0x1").unwrap();
        let ro_vl = parse_spike_commit_line("core   0: 3 0x80000004 (0xc20020f3) x1 0x4").unwrap();
        assert!(!r_off.validate_commit_line(&ro_fflags), "FS=Off 时只读 fflags 应拒绝");
        assert!(!r_off.validate_commit_line(&ro_vl), "VS=Off 时只读 vl 应拒绝");
        r_off.apply_commits(&[SpikeCommit::Csr("misa".into(), 1 << 8)]); // 普通 RV64I，非 Zfinx
        assert!(
            !r_off.validate_commit_line(&ro_fflags),
            "普通 RV64I（非 Zfinx）即使 misa.F=D=0 仍应拒绝 FS=Off 访问 fflags"
        );
        let mut r_zfinx = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zfinx");
        r_zfinx.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0)]);
        assert!(r_zfinx.validate_commit_line(&ro_fflags), "Zfinx 配置在 FS=Off 时允许只读 fflags");

        // P1-4: RV64 拒绝 spmpenh(0x193)、hviprio1h(0x656)、hviprio2h(0x657)，RV32 放行。
        for line_str in [
            "core   0: 3 0x80000000 (0x193020f3) x1 0x1",
            "core   0: 3 0x80000000 (0x656020f3) x1 0x1",
            "core   0: 3 0x80000000 (0x657020f3) x1 0x1",
            "core   0: 3 0x80000000 (0x6560d073) c1622_hviprio1h 0x1",
        ] {
            let parsed = parse_spike_commit_line(line_str).unwrap();
            assert!(!validate_commit_line_for_xlen(&parsed, 64), "RV64 应拒绝：{line_str}");
            assert!(validate_commit_line_for_xlen(&parsed, 32), "RV32 应放行：{line_str}");
        }

        // P1-5: 校验 CSR 最低特权级（U 态拒绝 M/S/H CSR，S/HS 态拒绝 M CSR 但允许 H CSR）。
        for bad in [
            "core   0: 0 0x80000000 (0x3400d073) c832_mscratch 0x1",
            "core   0: 1 0x80000000 (0x340020f3) x1 0x1",
            "core   0: 0 0x80000000 (0x140020f3) x1 0x1",
            "core   0: 0 0x80000000 (0x600020f3) x1 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "特权级不足应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 1 0x80000000 (0x600020f3) x1 0x1").unwrap().unparsed_commits,
            0,
            "HS 态(1) 访问 H 态 CSR(hstatus) 应放行"
        );

        // P2-2: VSETVLI rd=rs1=x0 保持原 vl，拒绝增大 vl。
        let mut r_vkeep = SpikeRollingState::new(64, BTreeMap::new());
        r_vkeep.apply_commits(&[SpikeCommit::Csr("vl".into(), 2)]);
        let vkeep_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00007057) c3104_vl 0x8 c3105_vtype 0x0").unwrap();
        assert!(!r_vkeep.validate_commit_line(&vkeep_bad), "rd=rs1=x0 不得将 vl 从 2 增大至 8");
        let vkeep_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00007057) c3104_vl 0x2 c3105_vtype 0x0").unwrap();
        assert!(r_vkeep.validate_commit_line(&vkeep_ok));

        // P2-3: sstatus 写经 mstatus 提交合法修改 SPELP (bit 23) 放行（使用寄存器源 CSRRW x0, sstatus, x1）。
        let mut r_spelp = SpikeRollingState::new(64, BTreeMap::new());
        r_spelp.apply_commits(&[SpikeCommit::XReg(1, 0x80_0000), SpikeCommit::Csr("mstatus".into(), 0x8)]);
        let sstatus_spelp =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10009073) c768_mstatus 0x800008").unwrap();
        assert!(r_spelp.validate_commit_line(&sstatus_spelp), "sstatus 修改 SPELP(bit 23) 应放行");

        // P2-4: Spike 合法 `Executed <N> times` 归为 NotCommitLine，前后正常提交均被处理。
        assert!(matches!(classify_spike_commit_line("core   0: Executed 12 times"), SpikeLineParse::NotCommitLine));
        assert!(matches!(
            classify_spike_commit_line("core   0: Executed 12 times x1 0x5"),
            SpikeLineParse::MalformedCommitLine
        ));
        let log_exec_times = "core   0: 3 0x80000000 (0x00500093) x1 0x5\ncore   0: Executed 12 times\ncore   0: 3 0x80000004 (0x00700113) x2 0x7\n";
        let mut r_et = SpikeRollingState::new(64, BTreeMap::new());
        let mut d_et = ReplayEvalDiagnostics::default();
        empty_eval.evaluate_commitlog_stream(std::io::Cursor::new(log_exec_times), &mut r_et, 10, &mut d_et).unwrap();
        assert_eq!(d_et.unparsed_spike_commits, 0);
        assert_eq!(r_et.xregs[1], 5);
        assert_eq!(r_et.xregs[2], 7);

        // P2-5: 硬件合法忽略的 CSR 写（已锁定 pmpaddr0、对齐受限清 misa.C）允许缺失目标提交；未锁定时仍严格拒绝。
        let mut r_ign = SpikeRollingState::new(64, BTreeMap::new());
        let write_pmpaddr0_no_commit = parse_spike_commit_line("core   0: 3 0x80000000 (0x3b00d073)").unwrap();
        assert_eq!(write_pmpaddr0_no_commit.unparsed_commits, 0);
        assert!(!r_ign.validate_commit_line(&write_pmpaddr0_no_commit), "未锁定 pmpaddr0 缺失提交应拒绝");
        r_ign.apply_commits(&[SpikeCommit::Csr("pmpcfg0".into(), 0x80)]); // entry 0 locked
        assert!(r_ign.validate_commit_line(&write_pmpaddr0_no_commit), "已锁定 pmpaddr0 被硬件忽略应放行");
        // misa.C 清零在 PC=0x80000002 (2B 对齐) 时被 Spike 忽略。
        r_ign.apply_commits(&[SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 2))]);
        let clear_misa_c_unaligned = parse_spike_commit_line("core   0: 3 0x80000002 (0x30127073)").unwrap(); // CSRRCI misa, 4
        assert!(r_ign.validate_commit_line(&clear_misa_c_unaligned), "PC=2B 对齐时清除 misa.C 被硬件忽略应放行");
        let clear_misa_c_aligned = parse_spike_commit_line("core   0: 3 0x80000000 (0x30127073)").unwrap();
        assert!(!r_ign.validate_commit_line(&clear_misa_c_aligned), "PC=4B 对齐时缺失 misa 提交应拒绝");

        // P2-1: 非法 UTF-8 行后紧跟合法提交时，双入口均立即返回 Err 且绝不消费后续提交。
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let tmp_dir = std::env::temp_dir().join(format!("isla-r48-utf8-stop-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&tmp_dir);
            std::fs::create_dir_all(&tmp_dir).unwrap();
            let bad_then_good =
                b"core   0: 3 0x80000000 (0x00500093) \xff\xfe\ncore   0: 3 0x80000004 (0x00500093) x1 0x5\n";
            let payload_path = tmp_dir.join("bad_then_good.bin");
            std::fs::write(&payload_path, bad_then_good).unwrap();
            let mock_spike = tmp_dir.join("mock_spike.sh");
            std::fs::write(&mock_spike, "#!/bin/sh\ncat \"$4\" >&2\n").unwrap();
            std::fs::set_permissions(&mock_spike, std::fs::Permissions::from_mode(0o755)).unwrap();
            let cfg = ReplayDagCovConfig {
                manifest_path: tmp_dir.join("m.txt"),
                output_path: tmp_dir.join("out.jsonl"),
                interval_secs: None,
                timeseries_output_path: None,
                spike_bin: mock_spike,
                spike_isa: "rv64gc".into(),
                spike_timeout: Duration::from_secs(5),
                max_steps_per_elf: 10,
                protected_paths: Vec::new(),
            };
            let mut r_off = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_off = ReplayEvalDiagnostics::default();
            assert!(empty_eval
                .evaluate_commitlog_stream(std::io::Cursor::new(bad_then_good), &mut r_off, 10, &mut d_off)
                .is_err());
            let mut r_on = SpikeRollingState::new(64, BTreeMap::new());
            let mut d_on = ReplayEvalDiagnostics::default();
            assert!(stream_spike_and_evaluate(&cfg, &payload_path, &empty_eval, &mut r_on, &mut d_on).is_err());
            assert_eq!(r_off.xregs[1], 0);
            assert_eq!(r_on.xregs[1], 0, "Unix 入口遇非法 UTF-8 后不得继续消费后续提交");
            assert_eq!(d_off.unparsed_spike_commits, d_on.unparsed_spike_commits);
            assert_eq!(r_off.prestate_for_line(&nop).registers, r_on.prestate_for_line(&nop).registers);
            let _ = std::fs::remove_dir_all(&tmp_dir);
        }
    }

    #[test]
    fn r49_fixes_cover_load_memread_pmm_zfinx_rv32_rlb_ignored_write_conflict_sdt_partial_mpp_vsetvl_keep_and_fsq_split(
    ) {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: 标量/压缩加载与 LR/AMO 缺失 MemRead 提交直接拒绝，防止绕过分页物理地址校验。
        for bad in [
            "core   0: 1 0x4000 (0x0000a103) x2 0x1", // LW 缺 mem
            "core   0: 1 0x4000 (0x0000a087) f1 0x1", // FLW 缺 mem
            "core   0: 1 0x4000 (0x4008) x10 0x1",    // C.LW 缺 mem
            "core   0: 1 0x4000 (0x1000a12f) x2 0x1", // LR.W 缺 mem
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "缺失 MemRead 应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 1 0x4000 (0x0000a103) x2 0x1 mem 0x4000").unwrap().unparsed_commits,
            0
        );

        // P1-2: RV64 指针掩码（mseccfg.PMM / menvcfg.PMM / senvcfg.PMM）开启时阻断访存，防止带标签 VA 污染物理内存镜像。
        let mut r_pmm = SpikeRollingState::new(64, BTreeMap::new());
        let m_sw =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00112023) mem 0xfe00000080001000 0x12345678").unwrap();
        assert!(r_pmm.validate_commit_line(&m_sw));
        r_pmm.apply_commits(&[SpikeCommit::Csr("mseccfg".into(), 2u64 << 32)]); // M-mode PMM=2
        assert!(!r_pmm.validate_commit_line(&m_sw), "mseccfg.PMM=2 时 M 态访存应阻断");
        let mut r_spmm = SpikeRollingState::new(64, BTreeMap::new());
        r_spmm.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 2u64 << 32)]); // S-mode PMM=2
        let s_sw =
            parse_spike_commit_line("core   0: 1 0x80000000 (0x00112023) mem 0xfe00000080001000 0x12345678").unwrap();
        assert!(!r_spmm.validate_commit_line(&s_sw), "menvcfg.PMM=2 时 S 态访存应阻断");

        // P1-3: Zfinx 从 spike_isa 判定，写 fflags 在 FS=Off 下放行且绝不置脏 mstatus.FS/SD。
        assert!(spike_isa_enables_zfinx("rv64i_zfinx"));
        assert!(spike_isa_enables_zfinx("rv32imac_zdinx"));
        assert!(!spike_isa_enables_zfinx("rv64gc"));
        let mut r_zfinx = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zfinx");
        r_zfinx.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0)]);
        let w_fflags = parse_spike_commit_line("core   0: 3 0x80000000 (0x0010d073) c1_fflags 0x1").unwrap();
        assert!(r_zfinx.validate_commit_line(&w_fflags));
        r_zfinx.apply_line_commits(&w_fflags);
        assert_eq!(
            r_zfinx.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 64 }),
            "Zfinx 写 fflags 不得置脏 mstatus.FS/SD"
        );

        // P1-4: RV32 仅写 mseccfg 低半部（存于 partial_csrs）时精确识别 RLB=1 与 RLB=0。
        let mut r32_rlb1 = SpikeRollingState::new(32, BTreeMap::new());
        r32_rlb1.apply_commits(&[SpikeCommit::Csr("mseccfg".into(), 0x4), SpikeCommit::Csr("pmpcfg0".into(), 0x80)]);
        let w_pmp_no_commit = parse_spike_commit_line("core   0: 3 0x80000000 (0x3b00d073)").unwrap();
        assert!(!r32_rlb1.validate_commit_line(&w_pmp_no_commit), "RV32 mseccfg.RLB=1 时锁定 pmpaddr0 不应忽略写入");
        let mut r32_rlb0 = SpikeRollingState::new(32, BTreeMap::new());
        r32_rlb0.apply_commits(&[SpikeCommit::Csr("mseccfg".into(), 0x0), SpikeCommit::Csr("pmpcfg0".into(), 0x80)]);
        assert!(r32_rlb0.validate_commit_line(&w_pmp_no_commit), "RV32 mseccfg.RLB=0 时锁定 pmpaddr0 应允许忽略写入");

        // P1-5: 硬件必然忽略写入（PC=2B 对齐清 misa.C、锁定 pmpaddr0）若日志却携带矛盾目标写回则拒绝。
        let mut r_ign_contra = SpikeRollingState::new(64, BTreeMap::new());
        r_ign_contra.apply_commits(&[
            SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 2)),
            SpikeCommit::Csr("pmpcfg0".into(), 0x80),
        ]);
        let misa_contra = parse_spike_commit_line("core   0: 3 0x80000002 (0x30127073) c769_misa 0x100").unwrap();
        assert!(!r_ign_contra.validate_commit_line(&misa_contra), "必然忽略的 misa.C 清零携带矛盾写回必须拒绝");
        let pmp_contra = parse_spike_commit_line("core   0: 3 0x80000000 (0x3b00d073) c944_pmpaddr0 0x1").unwrap();
        assert!(!r_ign_contra.validate_commit_line(&pmp_contra), "锁定 pmpaddr0 携带矛盾写回必须拒绝");

        // P2-1: RV32 sstatus_mask 包含 SDT (bit 24)：寄存器源 CSRRW 置位、立即数 0 CSRRWI 清零放行，拒绝矛盾置位与同条冲突。
        let mut r32_sdt = SpikeRollingState::new(32, BTreeMap::new());
        r32_sdt.apply_commits(&[SpikeCommit::XReg(1, 0x0100_0000), SpikeCommit::Csr("mstatus".into(), 0x8)]);
        let sdt_set_impossible =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x01000008").unwrap();
        assert!(!r32_sdt.validate_commit_line(&sdt_set_impossible), "CSRRWI uimm=0 不得置位 SDT");
        let sdt_set = parse_spike_commit_line("core   0: 3 0x80000000 (0x10009073) c768_mstatus 0x01000008").unwrap();
        assert!(r32_sdt.validate_commit_line(&sdt_set));
        r32_sdt.apply_line_commits(&sdt_set);
        let sdt_clr = parse_spike_commit_line("core   0: 3 0x80000004 (0x10005073) c768_mstatus 0x00000008").unwrap();
        assert!(r32_sdt.validate_commit_line(&sdt_clr));
        let sdt_conflict = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x30005073) c768_mstatus 0x01000008 c256_sstatus 0x00000008",
        )
        .unwrap();
        assert!(!r32_sdt.validate_commit_line(&sdt_conflict));

        // P2-2: RV32 仅观测低半部 mstatus=0x21800 (MPRV=1, MPP=M) 且 satp=Sv32 时，M 态访存仍可证明为物理地址。
        let mut r32_mpp = SpikeRollingState::new(32, BTreeMap::new());
        r32_mpp.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0002_1800),
            SpikeCommit::Csr("satp".into(), 0x8000_0001),
        ]);
        let rv32_sw = parse_spike_commit_line("core   0: 3 0x80000000 (0x00112023) mem 0x80001000 0x11223344").unwrap();
        assert!(r32_mpp.validate_commit_line(&rv32_sw), "RV32 部分已知 mstatus MPP=M 应放行物理访存");

        // P2-3: 真实 Spike 日志 `VSETVLI x0, x0, 0` 仅含 `c8_vstart 0x0` 时，保留已知 vl 与 vtype。
        let mut r_vkeep_real = SpikeRollingState::new(64, BTreeMap::new());
        r_vkeep_real.apply_commits(&[SpikeCommit::Csr("vl".into(), 2), SpikeCommit::Csr("vtype".into(), 0)]);
        let vset_real = parse_spike_commit_line("core   0: 3 0x80000000 (0x00007057) c8_vstart 0x0").unwrap();
        assert!(r_vkeep_real.validate_commit_line(&vset_real));
        r_vkeep_real.apply_line_commits(&vset_real);
        assert_eq!(
            r_vkeep_real.prestate_for_line(&nop).registers.get("vl"),
            Some(&ConcreteInputVal::Bits { value: 2, width: 64 })
        );
        assert_eq!(
            r_vkeep_real.prestate_for_line(&nop).registers.get("vtype"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 64 })
        );

        // P2-4: FSQ 放行两段连续无重叠 8B 写，拒绝缺段、重复地址与不连续地址。
        let fsq_split_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x00004027) mem 0x1000 0x0102030405060708 mem 0x1008 0x090a0b0c0d0e0f10",
        )
        .unwrap();
        assert_eq!(fsq_split_ok.unparsed_commits, 0, "FSQ 连续两段 8B 写应放行");
        for bad_fsq in [
            "core   0: 3 0x80000000 (0x00004027) mem 0x1000 0x0102030405060708",
            "core   0: 3 0x80000000 (0x00004027) mem 0x1000 0x0102030405060708 mem 0x1000 0x090a0b0c0d0e0f10",
            "core   0: 3 0x80000000 (0x00004027) mem 0x1000 0x0102030405060708 mem 0x1010 0x090a0b0c0d0e0f10",
        ] {
            assert!(parse_spike_commit_line(bad_fsq).unwrap().unparsed_commits > 0, "非法 FSQ 应拒绝：{bad_fsq}");
        }
    }

    #[test]
    fn r50_fixes_cover_zcb_load_amo_addr_zfinx_reg_and_isa_hupmm_vtype_check_trap_partial_mstatus_vsetvl_overlap_mip_mvip_and_h_side_effects(
    ) {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: Zcb 压缩加载 C.LBU(0x8000)/C.LHU(0x8400)/C.LH(0x8440) 缺失 MemRead 直接拒绝，防止绕过分页校验。
        for bad in [
            "core   0: 1 0x4000 (0x8000) x8 0x1",
            "core   0: 1 0x4000 (0x8400) x8 0x1",
            "core   0: 1 0x4000 (0x8440) x8 0x1",
        ] {
            assert!(parse_spike_commit_line(bad).unwrap().unparsed_commits > 0, "Zcb 加载缺失 mem 应拒绝：{bad}");
        }
        assert_eq!(
            parse_spike_commit_line("core   0: 1 0x4000 (0x8000) x8 0x1 mem 0x4000").unwrap().unparsed_commits,
            0
        );

        // P1-2: AMO 要求恰好一次读取、一次对应宽度写入且读写地址严格相等。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a1af) x3 0x0 mem 0x1000 mem 0x2000 0x00000001")
                .unwrap()
                .unparsed_commits
                > 0,
            "AMO 读写地址不一致必须拒绝"
        );
        assert!(
            parse_spike_commit_line(
                "core   0: 3 0x80000000 (0x0020a1af) x3 0x0 mem 0x1000 mem 0x1000 mem 0x1000 0x00000001"
            )
            .unwrap()
            .unparsed_commits
                > 0,
            "AMO 重复读取必须拒绝"
        );
        assert_eq!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a1af) x3 0x0 mem 0x1000 mem 0x1000 0x00000001")
                .unwrap()
                .unparsed_commits,
            0
        );

        // P1-3: Zfinx 支持无下划线 ISA 字符串（rv64izfinx）及通用寄存器目标写回（含 rd=x0 与 RV32 Zdinx 偶数对）。
        assert!(spike_isa_enables_zfinx("rv64izfinx"));
        assert!(spike_isa_enables_zfinx("rv32imaczdinx1p0"));
        assert!(!spike_isa_enables_zfinx("rv64ixmyzfinx"));
        let r_zfinx64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64izfinx");
        let fadd_zfinx = parse_spike_commit_line("core   0: 3 0x80000000 (0x003100d3) x1 0x000000003f800000").unwrap();
        assert_eq!(fadd_zfinx.unparsed_commits, 0);
        assert!(r_zfinx64.validate_commit_line(&fadd_zfinx), "rv64izfinx FADD.S 写 x1 应放行");
        let r_fd64 = SpikeRollingState::new(64, BTreeMap::new());
        assert!(!r_fd64.validate_commit_line(&fadd_zfinx), "非 Zfinx 下 FADD.S 写 x1 应拒绝");
        let fadd_zfinx_x0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x00310053)").unwrap();
        assert!(r_zfinx64.validate_commit_line(&fadd_zfinx_x0), "Zfinx rd=x0 无写回应放行");
        let r_zdinx32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac_zdinx");
        // FADD.D x2, x4, x6 (fmt=1, rd=2) 写偶数对 x2 + x3
        let fadd_d_pair =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x02620153) x2 0x00000000 x3 0x3ff00000").unwrap();
        assert!(r_zdinx32.validate_commit_line(&fadd_d_pair), "RV32 Zdinx 双精度写偶数对 x2/x3 应放行");

        // P1-4: 异常或 SRET 失效 hstatus 后，普通 U 态 Bare 加载（不依赖 HUPMM）正常放行。
        let mut r_umode = SpikeRollingState::new(64, BTreeMap::new());
        r_umode.invalidate_trap_affected_csrs();
        let u_lw = parse_spike_commit_line("core   0: 0 0x80000000 (0x0000a103) x2 0x1 mem 0x80001000").unwrap();
        assert!(r_umode.validate_commit_line(&u_lw), "普通 U 态 Bare 访存不应受失效的 hstatus.HUPMM 阻断");

        // P1-5 & P2-2: 非 vill 的 vtype 写回必须等于指令请求值；VSETVL rd==rs2 须使用执行前 rs2。
        let mut r_vt = SpikeRollingState::new(64, BTreeMap::new());
        r_vt.apply_commits(&[SpikeCommit::Csr("vl".into(), 2), SpikeCommit::Csr("vtype".into(), 0)]);
        let vtype_mismatch =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00007057) c3105_vtype 0x8 c8_vstart 0x0").unwrap();
        assert!(!r_vt.validate_commit_line(&vtype_mismatch), "非 vill vtype 写回与请求值 0 不符必须拒绝");
        // VSETVL x1, x2, x1 (0x801170d7): pre x1=0, x2=4, vtype=0 -> post x1=2 (覆盖 rs2=x1)，但应保持 vtype=0。
        r_vt.apply_commits(&[SpikeCommit::XReg(1, 0), SpikeCommit::XReg(2, 4)]);
        let vsetvl_overlap =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x801170d7) x1 0x2 c8_vstart 0x0").unwrap();
        assert!(r_vt.validate_commit_line(&vsetvl_overlap));
        r_vt.apply_line_commits(&vsetvl_overlap);
        assert_eq!(
            r_vt.prestate_for_line(&nop).registers.get("vtype"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 64 }),
            "VSETVL rd==rs2 须使用执行前 rs2 保留未变化的 vtype"
        );

        // P2-1: RV32 异常后重新观测低半部 mstatus=0x21800 (MPRV=1, MPP=M)，在 satp=Sv32 下仍可证明 M 态物理寻址。
        let mut r32_trap_mpp = SpikeRollingState::new(32, BTreeMap::new());
        r32_trap_mpp.invalidate_trap_affected_csrs();
        r32_trap_mpp.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0002_1800),
            SpikeCommit::Csr("satp".into(), 0x8000_0001),
        ]);
        let rv32_sw = parse_spike_commit_line("core   0: 3 0x80000000 (0x00112023) mem 0x80001000 0x11223344").unwrap();
        assert!(r32_trap_mpp.validate_commit_line(&rv32_sw), "RV32 异常后新观测的低半部 mstatus MPP=M 应放行物理访存");

        // P2-3: 合法 mip 写入伴随 mvip 提交放行，且 mvip 属于易失中断挂起位（始终 Unknown）。
        let mip_mvip =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x34409073) c836_mip 0x200 c777_mvip 0x200").unwrap();
        assert_eq!(mip_mvip.unparsed_commits, 0);
        let mut r_mvip = SpikeRollingState::new(64, BTreeMap::new());
        r_mvip.apply_line_commits(&mip_mvip);
        assert_eq!(r_mvip.prestate_for_line(&nop).registers.get("mvip"), Some(&ConcreteInputVal::Unknown));

        // P2-4: 清除 misa.H 伴随 hstatus/mstatus 提交放行（不清除 H 位则拒绝）；MRET 返回 VU 态伴随 vsstatus 放行。
        let mut r_misah = SpikeRollingState::new(64, BTreeMap::new());
        r_misah.apply_commits(&[SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 7))]);
        let misa_clear_h = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c1536_hstatus 0x200000000 c768_mstatus 0x0",
        )
        .unwrap();
        assert_eq!(misa_clear_h.unparsed_commits, 0);
        assert!(r_misah.validate_commit_line(&misa_clear_h), "清除 misa.H 伴随 H 相关 CSR 提交应放行");
        let misa_keep_h =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x180 c1536_hstatus 0x0").unwrap();
        assert!(!r_misah.validate_commit_line(&misa_keep_h), "未清除 misa.H 时附带 hstatus 提交应拒绝");
        let mret_vu =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x0 c512_vsstatus 0x0").unwrap();
        assert_eq!(mret_vu.unparsed_commits, 0, "MRET 返回 VU 态伴随 vsstatus 提交应放行");
    }

    #[test]
    fn r51_fixes_cover_sstatus_uxl_misa_h_full_and_op_check_sip_mvip_odd_hex_zfinx_underscore_vtype_reserved_mret_order_and_vsstatus_dirty(
    ) {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: CSRRWI sstatus 保留 RV64 只读 UXL=2 (0xa_0000_0000) 放行，篡改 UXL 拒绝。
        let mut r_uxl = SpikeRollingState::new(64, BTreeMap::new());
        r_uxl.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0100_0000)]);
        let sstatus_clr_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x0000000a00000000").unwrap();
        assert!(r_uxl.validate_commit_line(&sstatus_clr_ok), "CSRRWI sstatus 清零可写位且保留 UXL=2 应放行");
        let sstatus_uxl_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x0000000800000000").unwrap();
        assert!(!r_uxl.validate_commit_line(&sstatus_uxl_bad), "写 sstatus 篡改只读 UXL 应拒绝");

        // P1-2 & P1-3: 清除 misa.H 放行完整 Spike 副作用（含 mcyclecfg/minstretcfg/mhpmevent3/mnstatus），
        // 拒绝 CSRRSI 置位伪造清 H 及清 H 时篡改无关 mstatus.MPRV/MIE。
        let mut r_misah = SpikeRollingState::new(64, BTreeMap::new());
        r_misah.apply_commits(&[
            SpikeCommit::XReg(1, 0x100),
            SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 7)),
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 38) | 0x8),
        ]);
        let misa_h_full = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c768_mstatus 0x8 c801_mcyclecfg 0x0 c802_minstretcfg 0x0 c803_mhpmevent3 0x0 c1860_mnstatus 0x0 c1536_hstatus 0x200000000",
        )
        .unwrap();
        assert_eq!(misa_h_full.unparsed_commits, 0);
        assert!(r_misah.validate_commit_line(&misa_h_full), "清除 misa.H 完整副作用提交应放行");
        // CSRRSI misa, 1 (0x3010e073) 只能置位，绝不能清除 H 位。
        let misa_csrrsi_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010e073) c769_misa 0x100 c1536_hstatus 0x0").unwrap();
        assert!(!r_misah.validate_commit_line(&misa_csrrsi_bad), "CSRRSI 只能置位，伪造清除 misa.H 必须拒绝");
        // 清除 misa.H 时篡改 mstatus.MIE (0x8 -> 0x0) 必须拒绝。
        let misa_clobber_mie = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c768_mstatus 0x0 c1536_hstatus 0x0",
        )
        .unwrap();
        assert!(!r_misah.validate_commit_line(&misa_clobber_mie), "清除 misa.H 不得篡改无关 mstatus.MIE");

        // P1-4: 合法写入 sip 伴随 mvip + mip 代理提交放行。
        let sip_mvip =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x14409073) c777_mvip 0x0 c836_mip 0x0").unwrap();
        assert_eq!(sip_mvip.unparsed_commits, 0, "写 sip 伴随 mvip + mip 代理提交应放行");

        // P1-5: 奇数位十六进制内存写值（如 7 位截短 AMO.W）必须拒绝。
        assert!(
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0020a1af) x3 0x0 mem 0x1000 mem 0x1000 0x1234567")
                .unwrap()
                .unparsed_commits
                > 0,
            "奇数位十六进制 AMO.W 写值必须拒绝"
        );

        // P2-1: 单字母扩展间带下划线且首个多字母扩展前省略下划线的 ISA（如 rv64im_azfinx）正确识别 Zfinx。
        assert!(spike_isa_enables_zfinx("rv64im_azfinx"));
        assert!(!spike_isa_enables_zfinx("rv64im_a_xmyzfinx"));

        // P2-2: 非 vill 的 vtype 拒绝保留编码（vlmul=4 / 0xc040f0d7 或高位 >=9 非零）。
        let r_vt = SpikeRollingState::new(64, BTreeMap::new());
        let vtype_reserved_lmul =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc040f0d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x4").unwrap();
        assert!(!r_vt.validate_commit_line(&vtype_reserved_lmul), "保留编码 vlmul=4 不得以非 vill 写回");

        // P2-3: MRET 同时提交 vsstatus 与 mstatus（无论先后顺序）均完整保留两者前态。
        for line_str in [
            "core   0: 3 0x80000000 (0x30200073) c512_vsstatus 0x2000 c768_mstatus 0x6008",
            "core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x6008 c512_vsstatus 0x2000",
        ] {
            let mut r_ord = SpikeRollingState::new(64, BTreeMap::new());
            let parsed = parse_spike_commit_line(line_str).unwrap();
            r_ord.apply_line_commits(&parsed);
            let pre = r_ord.prestate_for_line(&nop);
            assert_eq!(pre.registers.get("vsstatus"), Some(&ConcreteInputVal::Bits { value: 0x2000, width: 64 }));
            assert_eq!(pre.registers.get("mstatus"), Some(&ConcreteInputVal::Bits { value: 0x6008, width: 64 }));
        }

        // P2-4: 真实虚拟化 VU 态（MRET MPV=1, MPP=0 进入）下 FLW / VSETIVLI 伴随 vsstatus 脏位提交放行，
        // 篡改 vsstatus 无关位或 M 态（非虚拟化）携带 vsstatus 脏位均拒绝。
        let mut r_vs = SpikeRollingState::new(64, BTreeMap::new());
        r_vs.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | 0x0000_000a_0000_2208),
            SpikeCommit::Csr("vsstatus".into(), 0x0000_0002_0000_2202),
        ]);
        let mret_to_vu = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x30200073) c512_vsstatus 0x0000000200002202 c768_mstatus 0x0000000a00002208",
        )
        .unwrap();
        r_vs.apply_line_commits(&mret_to_vu);
        assert_eq!(r_vs.virtualized, Some(true));
        let flw_vs_ok = parse_spike_commit_line(
            "core   0: 0 0x80000004 (0x0000a087) f1 0x5 mem 0x1000 c512_vsstatus 0x8000000200006202 c768_mstatus 0x8000000a00006208",
        )
        .unwrap();
        assert_eq!(flw_vs_ok.unparsed_commits, 0);
        assert!(r_vs.validate_commit_line(&flw_vs_ok), "虚拟化 VU 态 FLW 合法 vsstatus FS 脏位提交应放行");
        let flw_vs_bad = parse_spike_commit_line(
            "core   0: 0 0x80000004 (0x0000a087) f1 0x5 mem 0x1000 c512_vsstatus 0x8000000200006200",
        )
        .unwrap();
        assert!(!r_vs.validate_commit_line(&flw_vs_bad), "虚拟化 VU 态 FLW 篡改 vsstatus.SIE 位必须拒绝");
        let flw_vs_in_m_mode = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0x0000a087) f1 0x5 mem 0x1000 c512_vsstatus 0x8000000200006202 c768_mstatus 0x8000000a00006208",
        )
        .unwrap();
        assert!(!r_vs.validate_commit_line(&flw_vs_in_m_mode), "M 态（v=false）不得接受 vsstatus 脏位提交");
        let vset_vs_ok = parse_spike_commit_line(
            "core   0: 0 0x80000008 (0xc0017157) x2 0x2 c3104_vl 0x2 c3105_vtype 0x0 c512_vsstatus 0x8000000200002602",
        )
        .unwrap();
        assert_eq!(vset_vs_ok.unparsed_commits, 0);
        assert!(r_vs.validate_commit_line(&vset_vs_ok), "虚拟化 VU 态 VSETIVLI 合法 vsstatus VS 脏位提交应放行");
    }

    #[test]
    fn r52_fixes_cover_siph_proxy_misa_only_op_check_gva_mpv_clear_only_rv32_cfg_hi_virtual_priv_ube_sd_frac_lmul_and_first_misa_rd(
    ) {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: RV32 siph 代理提交（miph+mviph 或 mip+mvip）放行，仅有 mviph 缺少 miph/mip 拒绝。
        let siph_ok_hi =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x15409073) c852_miph 0x0 c793_mviph 0x0").unwrap();
        assert_eq!(siph_ok_hi.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&siph_ok_hi, 32));
        let siph_ok_lo =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x15409073) c836_mip 0x0 c777_mvip 0x0").unwrap();
        assert_eq!(siph_ok_lo.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&siph_ok_lo, 32));
        let siph_mviph_only = parse_spike_commit_line("core   0: 3 0x80000000 (0x15409073) c793_mviph 0x0").unwrap();
        assert!(siph_mviph_only.unparsed_commits > 0, "siph 仅提交 mviph 缺失 miph/mip 必须拒绝");

        // P1-2 & P1-3: 仅提交 misa 时 CSRRSI 仍拒绝清除 H；清 H 时禁止置位 GVA/MPV 或篡改 mie 非 HS 位。
        let mut r_mh = SpikeRollingState::new(64, BTreeMap::new());
        r_mh.apply_commits(&[
            SpikeCommit::XReg(1, 0x100),
            SpikeCommit::Csr("misa".into(), 0x180),
            SpikeCommit::Csr("mstatus".into(), 0x8),
            SpikeCommit::Csr("mie".into(), 0x1448), // HS bits + MSIE(bit 3)
        ]);
        let csrrsi_misa_only = parse_spike_commit_line("core   0: 3 0x80000000 (0x3010e073) c769_misa 0x100").unwrap();
        assert!(!r_mh.validate_commit_line(&csrrsi_misa_only), "仅提交 misa 时 CSRRSI 不得清除 H");
        let set_gva_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c768_mstatus 0x8000000008")
                .unwrap();
        assert!(!r_mh.validate_commit_line(&set_gva_bad), "清除 misa.H 不得将 MPV 从 0 置为 1");
        let mie_clobber_msie =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c772_mie 0x0").unwrap();
        assert!(!r_mh.validate_commit_line(&mie_clobber_msie), "清除 misa.H 不得清零 mie 非 HS 位(MSIE)");
        let mie_clear_hs_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c772_mie 0x8").unwrap();
        assert!(r_mh.validate_commit_line(&mie_clear_hs_ok), "清除 misa.H 仅清零 mie.MIP_HS_MASK 应放行");

        // P1-4: RV32 清除 misa.H 且仅提交低半部 mcyclecfg 时，主动清除 mcyclecfg/mcyclecfgh 的 VSINH/VUINH 高位。
        let mut r32_h = SpikeRollingState::new(32, BTreeMap::new());
        r32_h.apply_commits(&[
            SpikeCommit::XReg(1, 0x100),
            SpikeCommit::Csr("misa".into(), 0x180),
            SpikeCommit::Csr("mcyclecfgh".into(), 0x0c00_0000),
            SpikeCommit::Csr("mcyclecfg".into(), 0x0),
        ]);
        let rv32_clr_h =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x100 c801_mcyclecfg 0x0").unwrap();
        assert!(r32_h.validate_commit_line(&rv32_clr_h));
        r32_h.apply_line_commits(&rv32_clr_h);
        assert_eq!(
            r32_h.prestate_for_line(&nop).registers.get("mcyclecfgh"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 32 })
        );
        assert_eq!(
            r32_h.prestate_for_line(&nop).registers.get("mcyclecfg"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 64 })
        );

        // P1-5: 虚拟化特权级正确投影为 VirtualUser / VirtualSupervisor，且检查虚拟 vsstatus.FS=Off。
        let mut r_virt = SpikeRollingState::new(64, BTreeMap::new());
        r_virt.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 11) | 0x2000), // MPV=1, MPP=S(1), FS=Initial
            SpikeCommit::Csr("vsstatus".into(), 0x0),                                 // virtual FS=Off!
        ]);
        let mret_vs =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x2000 c512_vsstatus 0x0")
                .unwrap();
        r_virt.apply_line_commits(&mret_vs);
        let vs_nop = parse_spike_commit_line("core   0: 1 0x80000004 (0x00000013)").unwrap();
        assert_eq!(
            r_virt.prestate_for_line(&vs_nop).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("VirtualSupervisor".into()))
        );
        let vs_flw = parse_spike_commit_line("core   0: 1 0x80000008 (0x0000a087) f1 0x5 mem 0x1000").unwrap();
        assert!(!r_virt.validate_commit_line(&vs_flw), "VS 态下 vsstatus.FS=Off 必须拒绝浮点加载");

        // P2-1: sstatus 可写掩码排除 UBE(bit 6) 并校验派生 SD。
        let mut r_sd = SpikeRollingState::new(64, BTreeMap::new());
        r_sd.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0040)]); // UXL=2, UBE=1
        let sstatus_sd_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x8000000a00000040").unwrap();
        assert!(!r_sd.validate_commit_line(&sstatus_sd_bad), "FS=VS=XS=0 时 SD=1 必须拒绝");
        let sstatus_ube_keep_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x0000000a00000040").unwrap();
        assert!(r_sd.validate_commit_line(&sstatus_ube_keep_ok), "CSRRWI sstatus 保留只读 UBE 且 SD=0 应放行");

        // P2-2: 非 vill 的非法分数 LMUL 组合（vtype=0x1f: SEW=64, LMUL=1/2）必须拒绝。
        let r_lmul = SpikeRollingState::new(64, BTreeMap::new());
        let frac_lmul_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc1f0f0d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x1f")
                .unwrap();
        assert!(!r_lmul.validate_commit_line(&frac_lmul_bad), "SEW=64, LMUL=1/2 非法分数 LMUL 组合必须拒绝");

        // P2-3: 首次执行 CSRRC misa 且 rd!=x0 返回旧 misa.H=1 时，建立旧值证据并放行合法清除 H 副作用。
        let mut r_first = SpikeRollingState::new(64, BTreeMap::new());
        r_first.apply_commits(&[SpikeCommit::XReg(1, 0x80)]);
        // CSRRC x2, misa, x1 = 0x3010b173
        let first_clr_h = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x3010b173) x2 0x180 c769_misa 0x100 c1536_hstatus 0x200000000",
        )
        .unwrap();
        assert!(r_first.validate_commit_line(&first_clr_h), "首次 CSRRC rd!=x0 返回旧 misa.H=1 应放行合法清 H 副作用");
    }

    #[test]
    fn r53_fixes_sieh_vs_csr_misa_h_and_vector_checks() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: RV32 sieh (0x114) 同时记录 mie + sie 放行，且 hie/hip/vsie/vsip 代理映射放行。
        let sieh_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x11409073) c772_mie 0x0 c260_sie 0x0").unwrap();
        assert_eq!(sieh_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&sieh_ok, 32), "RV32 sieh 记录 mie+sie 必须放行");
        let hie_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x60409073) c772_mie 0x0").unwrap();
        assert_eq!(hie_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&hie_ok, 64), "hie 代理写入 mie 必须放行");
        let vsip_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x24409073) c836_mip 0x0").unwrap();
        assert_eq!(vsip_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&vsip_ok, 64), "vsip 代理写入 mip 必须放行");

        // P1-2: VS 态写 sstatus 提交 vsstatus 放行；HS 态写 sstatus 提交 vsstatus 拒绝；VS 态访问 HS 专属 hstatus 拒绝。
        let mut r_vs = SpikeRollingState::new(64, BTreeMap::new());
        r_vs.apply_commits(&[SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 11))]);
        let mret_to_vs = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x0").unwrap();
        r_vs.apply_line_commits(&mret_to_vs);
        let vs_sstatus_ok =
            parse_spike_commit_line("core   0: 1 0x80000004 (0x10009073) c512_vsstatus 0x200000002").unwrap();
        assert_eq!(vs_sstatus_ok.unparsed_commits, 0);
        assert!(r_vs.validate_commit_line(&vs_sstatus_ok), "VS 态写 sstatus 提交 vsstatus 必须放行");
        let vs_hstatus_bad = parse_spike_commit_line("core   0: 1 0x80000008 (0x60009073) c1536_hstatus 0x0").unwrap();
        assert!(!r_vs.validate_commit_line(&vs_hstatus_bad), "VS 态访问 HS 专属 hstatus 必须拒绝");

        let mut r_hs = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_hs.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 1u64 << 11)]); // MPP=S, MPV=0
        r_hs.apply_line_commits(&mret_to_vs);
        assert!(!r_hs.validate_commit_line(&vs_sstatus_ok), "HS 态写 sstatus 提交 vsstatus 必须拒绝");

        // P1-3: 仅提交 misa 清除 H 时同步清除 mideleg 强制位、mie HS 位与 mstatus.MPV/GVA，使后续 MRET 不误入虚拟化。
        let mut r_clrh = SpikeRollingState::new(64, BTreeMap::new());
        r_clrh.apply_commits(&[
            SpikeCommit::XReg(1, 0x100),
            SpikeCommit::Csr("misa".into(), 0x180),
            SpikeCommit::Csr("mideleg".into(), 0x1446),
            SpikeCommit::Csr("mie".into(), 0x1448),
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 38) | (1u64 << 11)), // MPV=1, GVA=1, MPP=S
        ]);
        let misa_only_clr = parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x100").unwrap();
        assert!(r_clrh.validate_commit_line(&misa_only_clr));
        r_clrh.apply_line_commits(&misa_only_clr);
        assert_eq!(
            r_clrh.prestate_for_line(&nop).registers.get("mideleg"),
            Some(&ConcreteInputVal::Bits { value: 0x2, width: 64 })
        );
        assert_eq!(
            r_clrh.prestate_for_line(&nop).registers.get("mie"),
            Some(&ConcreteInputVal::Bits { value: 0x8, width: 64 })
        );
        r_clrh.apply_line_commits(&mret_to_vs);
        let s_nop = parse_spike_commit_line("core   0: 1 0x80000004 (0x00000013)").unwrap();
        assert_eq!(
            r_clrh.prestate_for_line(&s_nop).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("Supervisor".into())),
            "清 H 后 MRET 不得误入虚拟化"
        );

        // P1-4: 未启用 H 的默认 rv64gc 在异常入口和 MRET/SRET 后始终保持 V=false，不丢失普通 S/U 特权级。
        let mut r_noh = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_noh.invalidate_trap_affected_csrs();
        r_noh.apply_line_commits(&mret_to_vs);
        assert_eq!(
            r_noh.prestate_for_line(&s_nop).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("Supervisor".into()))
        );
        let u_nop = parse_spike_commit_line("core   0: 0 0x80000008 (0x00000013)").unwrap();
        assert_eq!(
            r_noh.prestate_for_line(&u_nop).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("User".into()))
        );

        // P1-5: 首次 CSRRCI x2, misa, 4 在 2 字节对齐 PC 下合法忽略写入；且已知 misa 与 rd 返回值冲突时必须拒绝。
        let mut r_misa_first = SpikeRollingState::new(64, BTreeMap::new());
        let misa_ign_c = parse_spike_commit_line("core   0: 3 0x80000002 (0x30127173) x2 0x800000000014112d").unwrap();
        assert!(r_misa_first.validate_commit_line(&misa_ign_c), "首次 2 字节对齐清 C 合法忽略写必须放行");
        assert_eq!(
            r_misa_first.prestate_for_line(&misa_ign_c).registers.get("misa"),
            Some(&ConcreteInputVal::Bits { value: 0x8000_0000_0014_112d, width: 64 })
        );
        r_misa_first.apply_line_commits(&misa_ign_c);
        let misa_conflict =
            parse_spike_commit_line("core   0: 3 0x80000006 (0x30102173) x2 0x8000000000141129").unwrap();
        assert!(!r_misa_first.validate_commit_line(&misa_conflict), "滚动 misa 与 rd 返回值冲突必须拒绝");

        // P2-1: M 态非虚拟化浮点操作保留已知 vsstatus.FS=Off；VS 态浮点操作推进 vsstatus.FS=Dirty, SD=1。
        let mut r_vsfs = SpikeRollingState::new(64, BTreeMap::new());
        r_vsfs.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x2000), // FS=Initial
            SpikeCommit::Csr("vsstatus".into(), 0x0),   // FS=Off
        ]);
        let m_flw = parse_spike_commit_line("core   0: 3 0x80000000 (0x0000a087) f1 0x5 mem 0x1000").unwrap();
        r_vsfs.apply_line_commits(&m_flw);
        assert_eq!(
            r_vsfs.prestate_for_line(&nop).registers.get("vsstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x0, width: 64 }),
            "非虚拟化浮点操作不得失效已知 vsstatus"
        );

        // P2-2: 缺失 vtype 提交时，非法请求 vtype=0x1f (SEW=64, LMUL=1/2) 且 vl!=0 必须拒绝。
        let r_vec = SpikeRollingState::new(64, BTreeMap::new());
        let missing_vtype_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc1f0f0d7) x1 0x1 c3104_vl 0x1").unwrap();
        assert!(!r_vec.validate_commit_line(&missing_vtype_bad), "缺失 vtype 提交时非法分数 LMUL 且 vl!=0 必须拒绝");

        // P2-3: VSETVLI x0, x0, e16, m1 (0x00807057) 在旧 vtype=0 (e8,m1) 下改变 VLMAX，非 vill 提交必须拒绝。
        let mut r_keepvl = SpikeRollingState::new(64, BTreeMap::new());
        r_keepvl.apply_commits(&[SpikeCommit::Csr("vtype".into(), 0x0), SpikeCommit::Csr("vl".into(), 4)]);
        let keepvl_changed_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x00807057) c3105_vtype 0x8").unwrap();
        assert!(!r_keepvl.validate_commit_line(&keepvl_changed_bad), "rd=rs1=x0 改变 VLMAX 却未置 vill 必须拒绝");

        // P2-4: CSRRWI sstatus, 0 (0x10005073) 提交 SIE=1 必须拒绝。
        let mut r_sie = SpikeRollingState::new(64, BTreeMap::new());
        r_sie.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0000)]);
        let sstatus_sie_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10005073) c768_mstatus 0x0000000a00000002").unwrap();
        assert!(!r_sie.validate_commit_line(&sstatus_sie_bad), "CSRRWI sstatus, 0 提交 SIE=1 必须拒绝");
    }

    #[test]
    fn r54_fixes_misa_guard_fpr_reset_implicit_h_hvip_stimecmph_vsstatus_hstatus_vec_and_ret() {
        // P1-1: 普通整数指令 (ADDI x1, x0, 5) 和非 misa CSR 读取不得伪造前态中的 misa。
        let r_plain = SpikeRollingState::new(64, BTreeMap::new());
        let addi = parse_spike_commit_line("core   0: 3 0x80000000 (0x00500093) x1 0x5").unwrap();
        assert_eq!(
            r_plain.prestate_for_line(&addi).registers.get("misa"),
            None,
            "普通整数指令不得将 rd 写回伪造为 misa"
        );
        let csrr_mstatus = parse_spike_commit_line("core   0: 3 0x80000004 (0x300020f3) x1 0x2000").unwrap();
        assert_eq!(
            r_plain.prestate_for_line(&csrr_mstatus).registers.get("misa"),
            None,
            "非 misa CSR 读取不得伪造 misa"
        );

        // P1-2: 浮点寄存器复位为全 1，且仅启用 F 的 ISA 投影为 32 位。
        let r_fonly = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imafc");
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();
        assert_eq!(
            r_fonly.prestate_for_line(&nop).registers.get("f0"),
            Some(&ConcreteInputVal::Bits { value: 0xffff_ffff, width: 32 })
        );
        let r_d = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        assert_eq!(
            r_d.prestate_for_line(&nop).registers.get("f0"),
            Some(&ConcreteInputVal::Bits { value: u64::MAX, width: 64 })
        );

        // P1-3: 首次 rd=x0 写 misa（rv64gch 清除 H 保持 C=1，与 rv64gc 在 2 字节对齐 PC 忽略清 C）均放行。
        let mut r_h0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_h0.apply_commits(&[SpikeCommit::XReg(1, 0x80)]);
        let first_rd0_clrh =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c1536_hstatus 0x200000000")
                .unwrap();
        assert!(r_h0.validate_commit_line(&first_rd0_clrh), "rv64gch 首次 CSRRC x0,misa,x1 清 H 保持 C=1 必须放行");
        let r_c0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let first_rd0_ignc = parse_spike_commit_line("core   0: 3 0x80000002 (0x30127073)").unwrap();
        assert!(r_c0.validate_commit_line(&first_rd0_ignc), "rv64gc 首次 2 字节对齐 CSRRCI x0,misa,4 忽略写必须放行");

        // P1-4: 隐式启用 H 的多字母扩展（sha/shcounterenw 等）正确识别。
        assert!(spike_isa_enables_h("rv64gch"));
        assert!(spike_isa_enables_h("rv64gc_sha"));
        assert!(spike_isa_enables_h("rv64gc_zicsr_shgatpa"));
        assert!(!spike_isa_enables_h("rv64gc"));

        // P1-5: hvip 附带 mip 与 RV32 stimecmph 代理写 stimecmp 放行，且 RV32 stimecmph 写后失效高半部。
        let hvip_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x64501073) c836_mip 0x0 c1605_hvip 0x0").unwrap();
        assert_eq!(hvip_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&hvip_ok, 64));
        let stimecmph_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x15d09073) c333_stimecmp 0x1234").unwrap();
        assert_eq!(stimecmph_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&stimecmph_ok, 32));
        let mut r32_st = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r32_st.apply_commits(&[SpikeCommit::Csr("stimecmph".into(), 0xabcd)]);
        r32_st.apply_line_commits(&stimecmph_ok);
        assert_eq!(r32_st.prestate_for_line(&nop).registers.get("stimecmph"), Some(&ConcreteInputVal::Unknown));

        // P2-1: 未启用 H 时在 M 态也拒绝访问 HS 专属 CSR。
        let m_hstatus = parse_spike_commit_line("core   0: 3 0x80000000 (0x600020f3) x1 0x0").unwrap();
        assert!(!r_c0.validate_commit_line(&m_hstatus), "无 H 扩展时访问 hstatus 必须拒绝");

        // P2-2: VS 态 CSRRWI sstatus, 0 提交 vsstatus.SIE=1 必须拒绝。
        let mut r_vs = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_vs.apply_commits(&[SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 11))]);
        let mret = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x0").unwrap();
        r_vs.apply_line_commits(&mret);
        let vs_sie_bad =
            parse_spike_commit_line("core   0: 1 0x80000004 (0x10005073) c512_vsstatus 0x200000002").unwrap();
        assert!(!r_vs.validate_commit_line(&vs_sie_bad), "VS 态 CSRRWI sstatus, 0 提交 SIE=1 必须拒绝");

        // P2-3: 清 H 时未提交 hstatus 须保留只读 VSXL=2 (0x200000000)。
        let mut r_hs_clr = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_hs_clr.apply_commits(&[
            SpikeCommit::XReg(1, 0x80),
            SpikeCommit::Csr("hstatus".into(), 0x20000_0080u64), // VSXL=2, SPV=1
        ]);
        let clr_h_misa_only = parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104").unwrap();
        assert!(r_hs_clr.validate_commit_line(&clr_h_misa_only));
        r_hs_clr.apply_line_commits(&clr_h_misa_only);
        assert_eq!(
            r_hs_clr.prestate_for_line(&nop).registers.get("hstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x20000_0000, width: 64 }),
            "清 H 须保留 hstatus.VSXL=2"
        );

        // P2-4: 旧 vtype.vill=1 时 rd=rs1=x0 不得退出 vill；altfmt=1 在 rv64gcv 拒绝；Zve32x(ELEN=32) 拒绝 SEW=64。
        let mut r_vill = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv");
        r_vill
            .apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200), SpikeCommit::Csr("vtype".into(), 1u64 << 63)]);
        let keep_from_vill = parse_spike_commit_line("core   0: 3 0x80000000 (0x00007057) c3105_vtype 0x0").unwrap();
        assert!(!r_vill.validate_commit_line(&keep_from_vill), "旧 vtype.vill=1 时 rd=rs1=x0 不得退出 vill");
        let altfmt_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x1000f0d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x100")
                .unwrap();
        assert!(!r_vill.validate_commit_line(&altfmt_bad), "rv64gcv 未启用 altfmt 扩展时 vtype.altfmt=1 必须拒绝");
        let mut r_zve32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac_zve32x");
        r_zve32.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200)]);
        let sew64_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc180f0d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x18")
                .unwrap();
        assert!(!r_zve32.validate_commit_line(&sew64_bad), "Zve32x (ELEN=32) 下 SEW=64 必须拒绝");

        // P2-5: RV32 MNRET 允许 mstatush，MNRET/DRET 返回 VU 态允许 vsstatus。
        let mnret_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x70200073) c512_vsstatus 0x0 c768_mstatus 0x0 c784_mstatush 0x0 c1860_mnstatus 0x8",
        )
        .unwrap();
        assert_eq!(mnret_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&mnret_ok, 32));
        let dret_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x7b200073) c512_vsstatus 0x0 c768_mstatus 0x0").unwrap();
        assert_eq!(dret_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&dret_ok, 64));

        // 通用 RV32 高半部代理 CSR（mieh/miph/menvcfgh 等）写入底层 64 位基础 CSR 放行且不误用低半部。
        let mieh_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x31409073) c772_mie 0x0").unwrap();
        assert_eq!(mieh_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&mieh_ok, 32));
        let miph_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x35409073) c836_mip 0x0").unwrap();
        assert_eq!(miph_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&miph_ok, 32));
        let menvcfgh_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x31a09073) c778_menvcfg 0x0").unwrap();
        assert_eq!(menvcfgh_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&menvcfgh_ok, 32));
    }

    #[test]
    fn r55b_fixes_mdt_mie_nanbox_epc_unknown_v_const_csr_stateen_misa_hstatus_isa_and_scountinhibit() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: RV32 写 mstatush.MDT=1 (0x400) 同步清零 mstatus.MIE(bit 3)。
        let mut r_mdt = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r_mdt.apply_commits(&[SpikeCommit::Csr("mstatush".into(), 0x0), SpikeCommit::Csr("mstatus".into(), 0x8)]);
        r_mdt.apply_commits(&[SpikeCommit::Csr("mstatush".into(), 0x400)]);
        assert_eq!(
            r_mdt.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x0000_0400_0000_0000, width: 64 }),
            "RV32 置位 mstatush.MDT 后 mstatus.MIE 必须清零"
        );

        // P1-2: 动态关闭 misa.D 后单精度写入 f1 执行 NaN-boxing，恢复 D 后高 32 位为全 1。
        let mut r_nb = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_nb.apply_commits(&[SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 5) | (1 << 2))]); // I+F+C, D=0
        r_nb.apply_commits(&[SpikeCommit::FReg(1, 0x0)]);
        r_nb.apply_commits(&[SpikeCommit::Csr("misa".into(), (1 << 8) | (1 << 5) | (1 << 3) | (1 << 2))]); // D=1
        assert_eq!(
            r_nb.prestate_for_line(&nop).registers.get("f1"),
            Some(&ConcreteInputVal::Bits { value: 0xffff_ffff_0000_0000, width: 64 }),
            "D 关闭期间窄浮点写入必须 NaN-box 高 32 位"
        );

        // P1-3: misa.C 切换后失效未提交的 mepc 等 EPC 视图。
        let mut r_epc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_epc.apply_commits(&[
            SpikeCommit::XReg(1, 0x4),
            SpikeCommit::Csr("misa".into(), 0x104),
            SpikeCommit::Csr("mepc".into(), 0x8000_0000),
        ]);
        let clr_c = parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x100").unwrap();
        assert!(r_epc.validate_commit_line(&clr_c));
        r_epc.apply_line_commits(&clr_c);
        assert_eq!(r_epc.prestate_for_line(&nop).registers.get("mepc"), Some(&ConcreteInputVal::Unknown));

        // P1-4: 虚拟化状态未知时，RV32 stimecmph 代理写入底层 vstimecmp 正确失效 vstimecmph/vstimecmp。
        let mut r_uv = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imach");
        r_uv.apply_commits(&[SpikeCommit::Csr("vstimecmph".into(), 0x1234)]);
        r_uv.invalidate_trap_affected_csrs();
        let vs_stimecmph =
            parse_spike_commit_line("core   0: 1 0x80000000 (0x15d09073) c589_vstimecmp 0x5678").unwrap();
        assert_eq!(vs_stimecmph.unparsed_commits, 0);
        r_uv.apply_line_commits(&vs_stimecmph);
        assert_eq!(r_uv.prestate_for_line(&nop).registers.get("vstimecmph"), Some(&ConcreteInputVal::Unknown));

        // P2-1: 无 Zihpm 的默认 rv32imac 允许无提交的 CSRRW x0, mhpmcounter3h, x0；启用 Zihpm 时拒绝。
        let mhpm3h_empty = parse_spike_commit_line("core   0: 3 0x80000000 (0xb8301073)").unwrap();
        assert_eq!(mhpm3h_empty.unparsed_commits, 0);
        let r_nozihpm = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        assert!(r_nozihpm.validate_commit_line(&mhpm3h_empty), "无 Zihpm 时 mhpmcounter3h 无提交写应放行");
        let r_zihpm = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac_zihpm");
        assert!(!r_zihpm.validate_commit_line(&mhpm3h_empty), "启用 Zihpm 时 mhpmcounter3h 缺提交必须拒绝");

        // P2-2: RV32 mstateen0/mstateen0h 按 64 位分半合并。
        let mut r_st = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r_st.apply_commits(&[SpikeCommit::Csr("mstateen0h".into(), 0x8000_0000)]);
        assert_eq!(
            r_st.prestate_for_line(&nop).registers.get("mstateen0"),
            Some(&ConcreteInputVal::PartialBits {
                known_mask: 0xffff_ffff_0000_0000,
                value: 0x8000_0000_0000_0000,
                width: 64
            })
        );
        r_st.apply_commits(&[SpikeCommit::Csr("mstateen0".into(), 0x1)]);
        assert_eq!(
            r_st.prestate_for_line(&nop).registers.get("mstateen0"),
            Some(&ConcreteInputVal::Bits { value: 0x8000_0000_0000_0001, width: 64 })
        );

        // P2-3 & P2-4: 仅清 H 时不得顺带清 C；清 H 显式提交 hstatus 不得残留可写位 SPV=1。
        let mut r_mh = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_mh.apply_commits(&[SpikeCommit::XReg(1, 0x80), SpikeCommit::Csr("hstatus".into(), 0x20000_0080)]);
        let bad_c_drop = parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x100").unwrap();
        assert!(!r_mh.validate_commit_line(&bad_c_drop), "仅清 H 的 CSRRC 不得顺带清零 misa.C");
        let bad_hstatus_spv =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c1536_hstatus 0x200000080")
                .unwrap();
        assert!(!r_mh.validate_commit_line(&bad_hstatus_spv), "清 H 显式提交 hstatus 不得残留可写位 SPV=1");

        // P2-5: ISA 传递闭包推导 FLEN / ELEN。
        assert_eq!(spike_isa_flen("rv32i_zcf"), 32);
        assert_eq!(spike_isa_flen("rv64i_zvfbfmin"), 32);
        assert_eq!(spike_isa_elen("rv64i_zvfbfmin"), 32);
        assert_eq!(spike_isa_flen("rv64i_zvfofp8min"), 32);
        assert_eq!(spike_isa_elen("rv64i_zvfofp8min"), 32);

        // P2-6: scountinhibit(0x120) 联动提交 mcountinhibit(0x320) 放行，且更新 mcounteren 失效 scountinhibit。
        let sc_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12001073) c800_mcountinhibit 0x0 c288_scountinhibit 0x0",
        )
        .unwrap();
        assert_eq!(sc_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&sc_ok, 64));
        let mut r_sc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_sc.apply_commits(&[SpikeCommit::Csr("scountinhibit".into(), 0x5)]);
        r_sc.apply_commits(&[SpikeCommit::Csr("mcounteren".into(), 0x1)]);
        assert_eq!(r_sc.prestate_for_line(&nop).registers.get("scountinhibit"), Some(&ConcreteInputVal::Unknown));
    }

    #[test]
    fn r56_fixes_rv32_sret_mdt_dte_misa_ro_hstatus_zvt_scountinhibit_widths_and_cmop() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: RV32 M 态 SRET 清除 mstatus[42] 与 mstatush[10] (MDT)；S 态 SRET 保留 MDT。
        let mut r_sret_m = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r_sret_m.apply_commits(&[SpikeCommit::Csr("mstatush".into(), 0x400), SpikeCommit::Csr("mstatus".into(), 0x0)]);
        let sret_m = parse_spike_commit_line("core   0: 3 0x80000000 (0x10200073) c768_mstatus 0x20").unwrap();
        r_sret_m.apply_line_commits(&sret_m);
        assert_eq!(
            r_sret_m.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x20, width: 64 })
        );
        assert_eq!(
            r_sret_m.prestate_for_line(&nop).registers.get("mstatush"),
            Some(&ConcreteInputVal::Bits { value: 0x0, width: 32 })
        );
        let mut r_sret_s = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r_sret_s.apply_commits(&[SpikeCommit::Csr("mstatush".into(), 0x400), SpikeCommit::Csr("mstatus".into(), 0x0)]);
        let sret_s = parse_spike_commit_line("core   0: 1 0x80000000 (0x10200073) c768_mstatus 0x20").unwrap();
        r_sret_s.apply_line_commits(&sret_s);
        assert_eq!(
            r_sret_s.prestate_for_line(&nop).registers.get("mstatush"),
            Some(&ConcreteInputVal::Bits { value: 0x400, width: 32 })
        );

        // P1-2: menvcfg.DTE 关闭后失效 mstatus，后续 FLW 提交 SDT=0、FS=Dirty 放行；henvcfg.DTE 失效 vsstatus。
        let mut r_dte = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_ssdbltrp");
        r_dte.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("mstatus".into(), (1u64 << 24) | 0x2000), // SDT=1, FS=Initial
        ]);
        r_dte.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 0)]); // DTE=0
        let flw_after_dte = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x0000a087) f1 0x5 c768_mstatus 0x8000000000006000 mem 0x1000",
        )
        .unwrap();
        assert!(r_dte.validate_commit_line(&flw_after_dte), "清除 menvcfg.DTE 后 FLW 提交 SDT=0 必须放行");

        // P2-1: 应当变化却保持原值或不支持扩展被置位的 misa 写回必须拒绝。
        let r_gc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let c_stuck_1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x30127073) c769_misa 0x104").unwrap();
        assert!(!r_gc.validate_commit_line(&c_stuck_1), "4 字节对齐 CSRRCI 清 C 却保持 C=1 必须拒绝");
        let mut r_gch = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_gch.apply_commits(&[SpikeCommit::XReg(1, 0x80)]);
        let h_stuck_1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x184").unwrap();
        assert!(!r_gch.validate_commit_line(&h_stuck_1), "CSRRC 清 H 却保持 H=1 必须拒绝");
        let r_im = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64im");
        let c_unsupported_1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x30126073) c769_misa 0x104").unwrap();
        assert!(!r_im.validate_commit_line(&c_unsupported_1), "不支持 C 的 rv64im 置位 C=1 必须拒绝");

        // P2-2: 首次清 H 观测 hstatus 时，RV64 固定只读位必须为 0x200000000（拒绝 0x0 与 VSBE=1）。
        let hstatus_zero_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c1536_hstatus 0x0").unwrap();
        assert!(!r_gch.validate_commit_line(&hstatus_zero_bad), "RV64 清 H 清除只读 VSXL 必须拒绝");
        let hstatus_vsbe_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c1536_hstatus 0x200000020")
                .unwrap();
        assert!(!r_gch.validate_commit_line(&hstatus_vsbe_bad), "RV64 清 H 置位只读 VSBE 必须拒绝");

        // P2-3: Zvt 闭包（rv64i_zvtfmm -> FLEN=32, ELEN=32, VLEN=32 -> VLMAX=4）、独立 _h 标记及 mtype(0xc23) 清零校验。
        assert_eq!(spike_isa_flen("rv64i_zvtfmm"), 32);
        assert_eq!(spike_isa_elen("rv64i_zvtfmm"), 32);
        assert!(spike_isa_enables_h("rv64i_zicsr_h"));
        let vset_mtype = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x000070d7) x1 0x4 c3104_vl 0x4 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert_eq!(vset_mtype.unparsed_commits, 0);
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200)]); // VS=Initial
        assert!(r_zvt.validate_commit_line(&vset_mtype), "启用 Zvtbase 时 VSET 提交 vl=4, mtype=0 必须放行");
        assert!(!r_gc.validate_commit_line(&vset_mtype), "未启用 Zvtbase 时 VSET 提交 mtype 必须拒绝");

        // P2-4: scountinhibit 与 mcountinhibit 矛盾双提交必须拒绝。
        let sc_contradict = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12001073) c800_mcountinhibit 0x0 c288_scountinhibit 0x1",
        )
        .unwrap();
        assert!(!r_gc.validate_commit_line(&sc_contradict), "scountinhibit=1 与 mcountinhibit=0 矛盾必须拒绝");

        // P2-5: RV64 mcounteren/scounteren/sstateen0 为 32 位，RV32 medeleg/medelegh 按 64 位分半合并。
        let mut r64_w = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r64_w.apply_commits(&[
            SpikeCommit::Csr("mcounteren".into(), 0x7),
            SpikeCommit::Csr("scounteren".into(), 0x3),
            SpikeCommit::Csr("sstateen0".into(), 0x1),
        ]);
        let pre64 = r64_w.prestate_for_line(&nop);
        assert_eq!(pre64.registers.get("mcounteren"), Some(&ConcreteInputVal::Bits { value: 0x7, width: 32 }));
        assert_eq!(pre64.registers.get("scounteren"), Some(&ConcreteInputVal::Bits { value: 0x3, width: 32 }));
        assert_eq!(pre64.registers.get("sstateen0"), Some(&ConcreteInputVal::Bits { value: 0x1, width: 32 }));
        let mut r32_med = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imac");
        r32_med.apply_commits(&[SpikeCommit::Csr("medelegh".into(), 0x1)]);
        assert_eq!(
            r32_med.prestate_for_line(&nop).registers.get("medeleg"),
            Some(&ConcreteInputVal::PartialBits {
                known_mask: 0xffff_ffff_0000_0000,
                value: 0x0000_0001_0000_0000,
                width: 64
            })
        );
        r32_med.apply_commits(&[SpikeCommit::Csr("medeleg".into(), 0x2)]);
        assert_eq!(
            r32_med.prestate_for_line(&nop).registers.get("medeleg"),
            Some(&ConcreteInputVal::Bits { value: 0x0000_0001_0000_0002, width: 64 })
        );

        // P2-6: 合法 C.MOP.3 (0x6181) 无寄存器写回放行（需 Zcmop），伪造 x3 写回拒绝。
        let r_zcmop = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_zcmop");
        let cmop3_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x6181)").unwrap();
        assert_eq!(cmop3_ok.unparsed_commits, 0, "合法 C.MOP.3 无写回必须放行");
        assert!(r_zcmop.validate_commit_line(&cmop3_ok));
        let cmop3_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x6181) x3 0x1").unwrap();
        assert!(cmop3_bad.unparsed_commits > 0, "C.MOP.3 伪造写回 x3 必须拒绝");
    }

    #[test]
    fn r57_fixes_henvcfg_dte_hidden_sdt_stateen_pmpcfg_ms_cmop1_scountinhibit_vlmax_mtype_hcontext_and_medeleg() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: menvcfg.DTE 切换同步失效 henvcfg，防止恢复 DTE 后跳过 vsstatus 失效。
        let mut r_hdte = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_ssdbltrp");
        r_hdte.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("henvcfg".into(), 1u64 << 59),
        ]);
        r_hdte.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 0)]);
        r_hdte.apply_commits(&[SpikeCommit::Csr("henvcfg".into(), 0)]);
        r_hdte.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("vsstatus".into(), 1u64 << 24),
        ]);
        r_hdte.apply_commits(&[SpikeCommit::Csr("henvcfg".into(), 0)]);
        assert_eq!(r_hdte.prestate_for_line(&nop).registers.get("vsstatus"), Some(&ConcreteInputVal::Unknown));

        // P1-2: 关闭 DTE 隐藏 SDT=1 后，CSRRWI sstatus, 2 允许提交 SIE=0；底层 SDT 已知为 0 时仍拒绝 SIE=0。
        let mut r_hsdt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_ssdbltrp");
        r_hsdt.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("mstatus".into(), 1u64 << 24),
        ]);
        r_hsdt.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 0)]);
        let csrrwi_sstatus_2 = parse_spike_commit_line("core   0: 3 0x80000000 (0x10015073) c768_mstatus 0x0").unwrap();
        assert!(r_hsdt.validate_commit_line(&csrrwi_sstatus_2), "隐藏 SDT=1 时 CSRRWI sstatus, 2 合法清零 SIE 应放行");
        let r_nosdt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        assert!(
            !r_nosdt.validate_commit_line(&csrrwi_sstatus_2),
            "已知 SDT=0 时 CSRRWI sstatus, 2 提交 SIE=0 必须拒绝"
        );

        // P1-3: mstateen0 变化时失效 sstateen0 对应受影响位（bit 1）。
        let mut r_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_se.apply_commits(&[SpikeCommit::Csr("mstateen0".into(), 0x2), SpikeCommit::Csr("sstateen0".into(), 0x2)]);
        r_se.apply_commits(&[SpikeCommit::Csr("mstateen0".into(), 0x0)]);
        assert!(matches!(
            r_se.prestate_for_line(&nop).registers.get("sstateen0"),
            Some(ConcreteInputVal::PartialBits { known_mask, .. }) if (*known_mask & 0x2) == 0
        ));

        // P1-4: 默认 16 项 PMP 下，RV64 pmpcfg4 (0x3a4) 无提交写放行，已实现的 pmpcfg0 (0x3a0) 缺提交拒绝。
        let pmpcfg4_empty = parse_spike_commit_line("core   0: 3 0x80000000 (0x3a401073)").unwrap();
        assert_eq!(pmpcfg4_empty.unparsed_commits, 0);
        assert!(r_nosdt.validate_commit_line(&pmpcfg4_empty), "默认 16 PMP 下 pmpcfg4 无提交写应放行");
        let pmpcfg0_empty = parse_spike_commit_line("core   0: 3 0x80000000 (0x3a001073)").unwrap();
        assert!(!r_nosdt.validate_commit_line(&pmpcfg0_empty), "已实现的 pmpcfg0 缺提交必须拒绝");

        // P1-5: Zvtbase 启用时 sstatus.MS=Dirty (0x6000_0000) 合法置 SD=1。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]); // UXL=2, VS=Initial
        let ms_dirty_ok =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10009073) c768_mstatus 0x8000000a60000000").unwrap();
        assert!(r_zvt.validate_commit_line(&ms_dirty_ok), "启用 Zvtbase 时 sstatus.MS=3 置 SD=1 必须放行");
        assert!(!r_nosdt.validate_commit_line(&ms_dirty_ok), "未启用 Zvtbase 时写入 MS 必须拒绝");

        // P2-1: C.MOP.1 (0x6081) 伪造写回 x1 必须拒绝。
        let cmop1_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x6081) x1 0x1").unwrap();
        assert!(cmop1_bad.unparsed_commits > 0, "C.MOP.1 伪造写回 x1 必须拒绝");

        // P2-2: 写 scountinhibit(0x120) 时即使已知 mcounteren=0，mcountinhibit=1 与 scountinhibit=0 不等也必须拒绝。
        let mut r_sc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_sc.apply_commits(&[SpikeCommit::Csr("mcounteren".into(), 0)]);
        let sc_mismatch = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12001073) c800_mcountinhibit 0x1 c288_scountinhibit 0x0",
        )
        .unwrap();
        assert!(!r_sc.validate_commit_line(&sc_mismatch), "写 scountinhibit 双提交不等必须拒绝");

        // P2-3 & P2-4: rv64i_zvtfmm 下 rd!=0, rs1=0 请求 vl=1 (应为 VLMAX=4) 拒绝；无 Zvtbase 读取 mtype(0xc23) 拒绝。
        let vset_wrong_vl = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x000070d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(
            !r_zvt.validate_commit_line(&vset_wrong_vl),
            "rv64i_zvtfmm (VLEN=32) rd!=0,rs1=0 时 vl=1!=VLMAX(4) 必须拒绝"
        );
        let read_mtype = parse_spike_commit_line("core   0: 3 0x80000000 (0xc23020f3) x1 0x0").unwrap();
        assert!(!r_nosdt.validate_commit_line(&read_mtype), "无 Zvtbase 读取 mtype 必须拒绝");

        // P2-5: mcontext(0x7a8) 代理写入 hcontext(0x6a8) 放行。
        let mctx_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x7a801073) c1704_hcontext 0x0").unwrap();
        assert_eq!(mctx_ok.unparsed_commits, 0);
        assert!(validate_commit_line_for_xlen(&mctx_ok, 64));

        // P2-6: 清除 misa.H 时显式 medeleg 提交残留 HS 异常位(bit 20) 拒绝；RV32 仅提交低半部 mstatus 也同步清除 GVA/MPV。
        let mut r_mh = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_mh.apply_commits(&[SpikeCommit::XReg(1, 0x80)]);
        let medeleg_hs_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c770_medeleg 0x100000")
                .unwrap();
        assert!(!r_mh.validate_commit_line(&medeleg_hs_bad), "清 H 时 medeleg 残留 HS 异常位必须拒绝");
        let mut r32_h = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32imach");
        r32_h.apply_commits(&[
            SpikeCommit::XReg(1, 0x80),
            SpikeCommit::Csr("mstatush".into(), 0xc0),
            SpikeCommit::Csr("mstatus".into(), 0x8),
        ]);
        let rv32_clr_h_lo =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x3010b073) c769_misa 0x104 c768_mstatus 0x8").unwrap();
        assert!(r32_h.validate_commit_line(&rv32_clr_h_lo));
        r32_h.apply_line_commits(&rv32_clr_h_lo);
        assert_eq!(
            r32_h.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x8, width: 64 }),
            "RV32 清 H 仅提交低半部 mstatus 时也须清除高半部 GVA/MPV"
        );
    }

    #[test]
    fn r58_fixes_pmpaddr_mpmpdeleg_medeleg0_mset_envcfg_vsstatus_scountinhibit_avl_mtype_ms_and_hcontext() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: 默认 16 项 PMP 下，越界 pmpaddr16/63 合法记录 0 值提交，非零或无提交均拒绝。
        let r64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let pmpaddr16_zero = parse_spike_commit_line("core   0: 3 0x80000000 (0x3c001073) c960_pmpaddr16 0x0").unwrap();
        assert!(r64.validate_commit_line(&pmpaddr16_zero), "越界 pmpaddr16 记录 0 值提交必须放行");
        let pmpaddr16_empty = parse_spike_commit_line("core   0: 3 0x80000000 (0x3c001073)").unwrap();
        assert!(!r64.validate_commit_line(&pmpaddr16_empty), "越界 pmpaddr16 缺失提交必须拒绝");
        let pmpaddr63_nz = parse_spike_commit_line("core   0: 3 0x80000000 (0x3ef01073) c1007_pmpaddr63 0x1").unwrap();
        assert!(!r64.validate_commit_line(&pmpaddr63_nz), "越界 pmpaddr63 非零提交必须拒绝");

        // P1-2: mpmpdeleg 将 PMP 项数改为 8 后，pmpcfg2 合法无提交放行，且旧 pmpcfg0 前态失效。
        let mut r_pmp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smpmpdeleg");
        r_pmp.apply_commits(&[SpikeCommit::Csr("pmpcfg0".into(), 0x1f)]);
        let set_pmp8 = parse_spike_commit_line("core   0: 3 0x80000000 (0x31645073) c790_mpmpdeleg 0x8").unwrap();
        assert_eq!(set_pmp8.unparsed_commits, 0);
        assert!(r_pmp.validate_commit_line(&set_pmp8));
        r_pmp.apply_line_commits(&set_pmp8);
        assert_eq!(r_pmp.prestate_for_line(&nop).registers.get("pmpcfg0"), Some(&ConcreteInputVal::Unknown));
        let pmpcfg2_empty = parse_spike_commit_line("core   0: 3 0x80000004 (0x3a201073)").unwrap();
        assert!(r_pmp.validate_commit_line(&pmpcfg2_empty), "mpmpdeleg=8 后 pmpcfg2 无提交应放行");

        // P1-3: 同一次写 misa 恢复 C 并清除 H 时，允许并同步清零 medeleg[0]。
        let mut r_med0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_med0.apply_commits(&[
            SpikeCommit::XReg(1, 0x104),            // I+C, H=0
            SpikeCommit::Csr("misa".into(), 0x180), // I+H, C=0
            SpikeCommit::Csr("medeleg".into(), 0x1 | (1u64 << 20)),
        ]);
        let set_c_clr_h =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30109073) c769_misa 0x104 c770_medeleg 0x0").unwrap();
        assert!(r_med0.validate_commit_line(&set_c_clr_h), "清 H 同时恢复 C 允许清零 medeleg[0]");

        // P1-4: MSETMTYPEI (0x8940f057: req_mtype=1, req_vtype=0x10 SEW=32 -> vtype=0xd2, mstatus.VS=Dirty) 允许完整 Spike 提交。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200)]); // VS=Initial
        let msetmtypei_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c768_mstatus 0x8000000000000600 c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xd2 c3107_mtype 0x1",
        )
        .unwrap();
        assert_eq!(msetmtypei_ok.unparsed_commits, 0);
        assert!(r_zvt.validate_commit_line(&msetmtypei_ok), "MSETMTYPEI 完整合法提交必须放行");
        r_zvt.apply_line_commits(&msetmtypei_ok);
        assert!(r_zvt.validate_commit_line(&nop));

        // P2-1: menvcfg.SSE(bit 3) 变化仅失效 senvcfg/henvcfg 的 bit 3，保留 PMM。
        let mut r_env = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        r_env.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 0x8), SpikeCommit::Csr("senvcfg".into(), 0x8)]);
        r_env.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 0x0)]);
        assert!(matches!(
            r_env.prestate_for_line(&nop).registers.get("senvcfg"),
            Some(ConcreteInputVal::PartialBits { known_mask, .. }) if (*known_mask & 0x8) == 0 && (*known_mask & (0x3 << 32)) == (0x3 << 32)
        ));

        // P2-2: CSRRWI vsstatus, 2 即使此前 henvcfg.DTE 关闭也要求 SIE=1（拒绝 SIE=0）。
        let mut r_vs = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_ssdbltrp");
        r_vs.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("henvcfg".into(), 1u64 << 59),
            SpikeCommit::Csr("vsstatus".into(), 1u64 << 24),
        ]);
        r_vs.apply_commits(&[SpikeCommit::Csr("henvcfg".into(), 0)]);
        let csrrwi_vsstatus_2_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x20015073) c512_vsstatus 0x0").unwrap();
        assert!(!r_vs.validate_commit_line(&csrrwi_vsstatus_2_bad), "CSRRWI vsstatus, 2 提交 SIE=0 必须拒绝");

        // P2-3: 写 scountinhibit(0x120) 且已知 mcounteren=0 时，双提交均为 1 也必须拒绝。
        let mut r_sc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_sc.apply_commits(&[SpikeCommit::Csr("mcounteren".into(), 0)]);
        let sc_both_1 = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12001073) c800_mcountinhibit 0x1 c288_scountinhibit 0x1",
        )
        .unwrap();
        assert!(!r_sc.validate_commit_line(&sc_both_1), "mcounteren=0 时 scountinhibit=1 必须拒绝");

        // P2-4: rv64i_zvtfmm (VLMAX=4) 下 AVL=8 (0xc00470d7) 伪造 vl=1 拒绝，vl=4 放行。
        let vseti_bad_vl = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc00470d7) x1 0x1 c3104_vl 0x1 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&vseti_bad_vl), "AVL=8, VLMAX=4 时 vl=1 必须拒绝");
        let vseti_ok_vl = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc00470d7) x1 0x4 c3104_vl 0x4 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(r_zvt.validate_commit_line(&vseti_ok_vl), "AVL=8, VLMAX=4 时 vl=4 必须放行");

        // P2-5: 启用 Zvtbase 的复位态（mstatus.VS=Off）读取 mtype(0xc23) 拒绝。
        let r_zvt_reset = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        let read_mtype = parse_spike_commit_line("core   0: 3 0x80000000 (0xc23020f3) x1 0x0").unwrap();
        assert!(!r_zvt_reset.validate_commit_line(&read_mtype), "复位态 VS=Off 读取 mtype 必须拒绝");

        // P2-6: 未启用 Zvtbase 且无前态时，sstatus 写入 MS=1, SD=0 (0x2000_0000) 必须拒绝。
        let ms1_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x10009073) c768_mstatus 0x0000000a20000000").unwrap();
        assert!(!r64.validate_commit_line(&ms1_bad), "未启用 Zvtbase 时非零 MS=1 必须拒绝");

        // P2-7: mcontext 写入同时提交矛盾的 mcontext 与 hcontext 拒绝，反向 hcontext->mcontext 拒绝。
        let mctx_conflict =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x7a801073) c1960_mcontext 0x1 c1704_hcontext 0x2")
                .unwrap();
        assert!(!r64.validate_commit_line(&mctx_conflict), "mcontext/hcontext 矛盾双提交必须拒绝");
        let hctx_rev_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x6a801073) c1960_mcontext 0x1").unwrap();
        assert!(hctx_rev_bad.unparsed_commits > 0, "hcontext 反向代理提交 mcontext 必须拒绝");
    }

    #[test]
    fn r59_fixes_mset_subtypes_mpmpdeleg_lock_p_vxsat_sspmp_proxy_vill_reset_vs_inhibit_and_v_sse() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: MSETMTYPEI 拒绝 mtype 保留位(bit 2 = 0x4)，且 MSETTK 拒绝 vl 提交。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200)]);
        let mtype_reserved_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3107_mtype 0x5").unwrap();
        assert!(!r_zvt.validate_commit_line(&mtype_reserved_bad), "mtype 保留位(bit 2)置位必须拒绝");
        let msettk_vl_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8820f057) c8_vstart 0x0 c3104_vl 0x0").unwrap();
        assert!(msettk_vl_bad.unparsed_commits > 0, "MSETTK 不得提交 vl");

        // P1-2 & P2-1: 锁定 pmp8 时 CSRRWI x0, mpmpdeleg, 8 合法无提交；伪造成功提交拒绝；16->8->0->16 动态映射切换。
        let mut r_pmp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smpmpdeleg");
        r_pmp.apply_commits(&[SpikeCommit::Csr("pmpcfg2".into(), 0x80)]); // pmp8 locked
        let mpmp8_ignored = parse_spike_commit_line("core   0: 3 0x80000000 (0x31645073)").unwrap();
        assert!(r_pmp.validate_commit_line(&mpmp8_ignored), "pmp8 锁定时 mpmpdeleg=8 合法无提交必须放行");
        let mpmp8_forged = parse_spike_commit_line("core   0: 3 0x80000000 (0x31645073) c790_mpmpdeleg 0x8").unwrap();
        assert!(!r_pmp.validate_commit_line(&mpmp8_forged), "pmp8 锁定时伪造 mpmpdeleg=8 提交必须拒绝");
        // 未锁定时 16 -> 8 -> 0 -> 16
        let mut r_dyn = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smpmpdeleg");
        r_dyn.apply_line_commits(&mpmp8_forged);
        let pmpaddr8_unmapped =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x3b801073) c952_pmpaddr8 0x0").unwrap();
        assert!(!r_dyn.validate_commit_line(&pmpaddr8_unmapped), "缩减到 8 后 pmpaddr8 已卸载必须拒绝");
        let mpmp0 = parse_spike_commit_line("core   0: 3 0x80000008 (0x31605073) c790_mpmpdeleg 0x0").unwrap();
        assert!(r_dyn.validate_commit_line(&mpmp0));
        r_dyn.apply_line_commits(&mpmp0);
        let pmpcfg0_zero = parse_spike_commit_line("core   0: 3 0x8000000c (0x3a001073)").unwrap();
        assert!(!r_dyn.validate_commit_line(&pmpcfg0_zero), "mpmpdeleg=0 后访问 pmpcfg0 必须拒绝");
        let mpmp16 = parse_spike_commit_line("core   0: 3 0x80000010 (0x31685073) c790_mpmpdeleg 0x10").unwrap();
        assert!(r_dyn.validate_commit_line(&mpmp16));
        r_dyn.apply_line_commits(&mpmp16);
        assert!(r_dyn.validate_commit_line(&pmpaddr8_unmapped), "恢复到 16 后 pmpaddr8 必须恢复可访问");

        // P1-3: 仅启用 P 扩展 (rv64ip) 且 VS=Off 时合法读写 vxsat，且不置脏 VS。
        let mut r_p = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ip");
        r_p.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0)]);
        let vxsat_rd = parse_spike_commit_line("core   0: 3 0x80000000 (0x009020f3) x1 0x0").unwrap();
        let vxsat_wr = parse_spike_commit_line("core   0: 3 0x80000004 (0x0090d073) c9_vxsat 0x1").unwrap();
        assert!(r_p.validate_commit_line(&vxsat_rd), "rv64ip 下 VS=Off 读取 vxsat 必须放行");
        assert!(r_p.validate_commit_line(&vxsat_wr), "rv64ip 下 VS=Off 写入 vxsat 必须放行");
        r_p.apply_line_commits(&vxsat_wr);
        assert_eq!(
            r_p.prestate_for_line(&nop).registers.get("mstatus"),
            Some(&ConcreteInputVal::Bits { value: 0x0, width: 64 }),
            "rv64ip 写 vxsat 不得置脏 mstatus.VS"
        );

        // P1-4: Sspmp 下 miselect=0x101 写 mireg2 打印 c1_fflags 放行，且不污染真正 fflags。
        let mut r_sspmp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_sspmp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x101), SpikeCommit::Csr("fflags".into(), 0x0)]);
        let mireg2_spmp = parse_spike_commit_line("core   0: 3 0x80000000 (0x3520d073) c1_fflags 0x1").unwrap();
        assert_eq!(mireg2_spmp.unparsed_commits, 0);
        assert!(r_sspmp.validate_commit_line(&mireg2_spmp), "Sspmp 下 mireg2 代理 spmpcfg 提交必须放行");
        r_sspmp.apply_line_commits(&mireg2_spmp);
        assert_eq!(
            r_sspmp.prestate_for_line(&nop).registers.get("fflags"),
            Some(&ConcreteInputVal::Bits { value: 0x0, width: 5 }),
            "Sspmp mireg2 代理提交不得污染真正 fflags"
        );

        // P2-2: 合法 e8,m1 配置下伪造 vtype.vill=1 必须拒绝。
        let forged_vill = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc00470d7) x1 0x0 c3104_vl 0x0 c3105_vtype 0x8000000000000000 c3107_mtype 0x0 c8_vstart 0x0",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&forged_vill), "合法向量配置伪造 vill=1 必须拒绝");

        // P2-3: rv64gcv 复位态（VS=Off）读取 vl 必须拒绝。
        let r_v_reset = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv");
        let read_vl = parse_spike_commit_line("core   0: 3 0x80000000 (0xc20020f3) x1 0x0").unwrap();
        assert!(!r_v_reset.validate_commit_line(&read_vl), "rv64gcv 复位态 VS=Off 读取 vl 必须拒绝");

        // P2-4: scountinhibit 携带硬连 0 的 TIME(bit 1 = 0x2) 必须拒绝。
        let mut r_inh = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_inh.apply_commits(&[SpikeCommit::Csr("mcounteren".into(), 0x2)]);
        let sc_time_bad = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12015073) c800_mcountinhibit 0x2 c288_scountinhibit 0x2",
        )
        .unwrap();
        assert!(!r_inh.validate_commit_line(&sc_time_bad), "scountinhibit 置位硬连 0 的 TIME(bit 1) 必须拒绝");

        // P2-5: MRET 切换虚拟化状态后失效 senvcfg.SSE(bit 3) 同时保留 PMM。
        let mut r_vsse = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_zicfiss");
        r_vsse.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 0x8),
            SpikeCommit::Csr("henvcfg".into(), 0x0),
            SpikeCommit::Csr("senvcfg".into(), 0x8),
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 11)), // MPV=1, MPP=S
        ]);
        let mret_vs = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x0").unwrap();
        r_vsse.apply_line_commits(&mret_vs);
        assert!(matches!(
            r_vsse.prestate_for_line(&nop).registers.get("senvcfg"),
            Some(ConcreteInputVal::PartialBits { known_mask, .. }) if (*known_mask & 0x8) == 0 && (*known_mask & (0x3 << 32)) == (0x3 << 32)
        ));
    }

    #[test]
    fn r60_fixes_sspmp_closure_proxies_p_ext_vxsat_mset_rules_isa_ver_zicntr_trap_sse_and_reset_fs() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: sspmp 隐式启用 smpmpdeleg，允许合法写 mpmpdeleg 并继续重放 NOP。
        let mut r_ss = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        let mpmp8 = parse_spike_commit_line("core   0: 3 0x80000000 (0x31645073) c790_mpmpdeleg 0x8").unwrap();
        assert!(r_ss.validate_commit_line(&mpmp8), "sspmp 隐式启用 smpmpdeleg，合法 mpmpdeleg=8 必须放行");
        r_ss.apply_line_commits(&mpmp8);
        assert!(r_ss.validate_commit_line(&nop));

        // P1-2 & P1-3: Sspmp 偏移 0 (c0_unknown-csr)、S 态 sireg2、mireg 地址代理放行；混合 mireg2+c1_fflags 拒绝且不污染 fflags。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_sp.apply_commits(&[
            SpikeCommit::Csr("miselect".into(), 0x100),
            SpikeCommit::Csr("siselect".into(), 0x100),
            SpikeCommit::Csr("fflags".into(), 0x0),
        ]);
        let mireg2_off0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3520d073) c0_unknown-csr 0x1").unwrap();
        assert_eq!(mireg2_off0.unparsed_commits, 0);
        assert!(r_sp.validate_commit_line(&mireg2_off0), "Sspmp mireg2 偏移 0 (c0_unknown-csr) 必须放行");
        let sireg2_off0 = parse_spike_commit_line("core   0: 1 0x80000004 (0x1520d073) c0_unknown-csr 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&sireg2_off0), "Sspmp 非虚拟化 sireg2 偏移 0 必须放行");
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x101)]);
        let mixed_bad =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x3520d073) c850_mireg2 0x1 c1_fflags 0x1").unwrap();
        assert!(!r_sp.validate_commit_line(&mixed_bad), "Sspmp 代理与外层 mireg2 混合提交必须拒绝");
        assert_eq!(
            r_sp.prestate_for_line(&nop).registers.get("fflags"),
            Some(&ConcreteInputVal::Bits { value: 0, width: 5 })
        );

        // P1-4: P 扩展饱和运算 PSADDU.B (0xb42081bb) 在 rv64ip 与 rv32ip 允许提交 c9_vxsat 0x1，无 P 扩展拒绝。
        let psaddu_b = parse_spike_commit_line("core   0: 3 0x80000008 (0xb42081bb) x3 0xff c9_vxsat 0x1").unwrap();
        assert_eq!(psaddu_b.unparsed_commits, 0);
        let r_p64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ip");
        assert!(r_p64.validate_commit_line(&psaddu_b), "rv64ip 下 PSADDU.B 提交 vxsat=1 必须放行");
        let r_p32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32ip");
        assert!(r_p32.validate_commit_line(&psaddu_b), "rv32ip 下 PSADDU.B 提交 vxsat=1 必须放行");
        let r_nop = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        assert!(!r_nop.validate_commit_line(&psaddu_b), "无 P 扩展时 PSADDU.B 提交 vxsat 必须拒绝");

        // P2-1 & P2-2: MSETMTYPEI 拒绝错误 SEW (vtype=0xc0) 与额外 GPR 写回；widen=0 时拒绝 MSETTK。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x200), SpikeCommit::Csr("mtype".into(), 0x0)]);
        let mset_bad_sew = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xc0 c3107_mtype 0x1",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&mset_bad_sew), "MSETMTYPEI 错误 vtype=0xc0 必须拒绝");
        let mset_extra_gpr = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xd2 c3107_mtype 0x1 x7 0x42",
        )
        .unwrap();
        assert!(mset_extra_gpr.unparsed_commits > 0, "MSETMTYPEI 不得携带额外 GPR 写回");
        let msettk_widen0 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8820f057) c8_vstart 0x0 c3107_mtype 0x0").unwrap();
        assert!(!r_zvt.validate_commit_line(&msettk_widen0), "widen=0 时 MSETTK 必须拒绝");

        // P2-3: 单字母版本号 rv64im2p0 不得误判为 P 扩展。
        let r_im2p0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64im2p0");
        assert!(!r_im2p0.p_ext_enabled, "rv64im2p0 不得将版本号分隔符 p 误判为 P 扩展");
        let vxsat_rd = parse_spike_commit_line("core   0: 3 0x80000000 (0x009020f3) x1 0x0").unwrap();
        assert!(!r_im2p0.validate_commit_line(&vxsat_rd), "rv64im2p0 读取 vxsat 必须拒绝");

        // P2-4: 无 Zicntr 的 rv64gc 拒绝 mcountinhibit=0x1；启用 sstc(隐式 Zicntr) 放行。
        let mci_cy = parse_spike_commit_line("core   0: 3 0x80000000 (0x3200d073) c800_mcountinhibit 0x1").unwrap();
        assert!(!r_nop.validate_commit_line(&mci_cy), "无 Zicntr 时 mcountinhibit=0x1 必须拒绝");
        let r_sstc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sstc");
        assert!(r_sstc.validate_commit_line(&mci_cy), "sstc 隐式启用 Zicntr 时 mcountinhibit=0x1 必须放行");

        // P2-5: 连续陷阱（V: None -> None）仍须失效 senvcfg.SSE(bit 3) 并保留 PMM。
        let mut r_traps = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_zicfiss");
        r_traps.invalidate_trap_affected_csrs();
        r_traps.apply_commits(&[SpikeCommit::Csr("senvcfg".into(), 0x8)]);
        r_traps.invalidate_trap_affected_csrs();
        assert!(matches!(
            r_traps.prestate_for_line(&nop).registers.get("senvcfg"),
            Some(ConcreteInputVal::PartialBits { known_mask, .. }) if (*known_mask & 0x8) == 0 && (*known_mask & (0x3 << 32)) == (0x3 << 32)
        ));

        // P2-6: 显式配置 rv64gc 复位态（FS=Off）读取 fflags 必须拒绝。
        let rd_fflags = parse_spike_commit_line("core   0: 3 0x80000000 (0x001020f3) x1 0x0").unwrap();
        assert!(!r_nop.validate_commit_line(&rd_fflags), "rv64gc 复位态 FS=Off 读取 fflags 必须拒绝");
    }

    #[test]
    fn r61_fixes_sspmp_64_lock_trap_p_ext_table_pair_vs_mset_vill_scountinhibit_and_trailing_p() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1 & P2-1: Sspmp 地址代理使用固定上限 64（默认 n_pmp=16, miselect=0x100 -> c16_unknown-csr 放行）；
        // 复位态 miselect=0 未映射时写 mireg/伪造 c849_mireg 必须拒绝。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        let mireg_unmapped = parse_spike_commit_line("core   0: 3 0x80000000 (0x3510d073) c849_mireg 0x1").unwrap();
        assert!(!r_sp.validate_commit_line(&mireg_unmapped), "复位态 miselect=0 未映射 mireg 必须拒绝");
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::Csr("siselect".into(), 0x100)]);
        let mireg_c16 = parse_spike_commit_line("core   0: 3 0x80000004 (0x3510d073) c16_unknown-csr 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&mireg_c16), "默认 n_pmp=16 下 mireg(0x100) 映射到 spmpaddr16 必须放行");
        let sireg_c16 = parse_spike_commit_line("core   0: 1 0x80000008 (0x1510d073) c16_unknown-csr 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&sireg_c16), "默认 n_pmp=16 下 sireg(0x100) 映射到 spmpaddr16 必须放行");

        // P1-2: 越界 miselect=0x130 写 mireg2 合法无提交；锁定项再写合法无提交；mpmpdeleg=7 后 mireg2 写入同步更新 pmpcfg0。
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x130)]);
        let mireg2_oob = parse_spike_commit_line("core   0: 3 0x8000000c (0x3520d073)").unwrap();
        assert!(r_sp.validate_commit_line(&mireg2_oob), "n_pmp=16, off=48 (idx=64) 越界写 mireg2 合法无提交");
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x80)]);
        let mireg2_lock = parse_spike_commit_line("core   0: 3 0x80000010 (0x35209073) c0_unknown-csr 0x80").unwrap();
        assert!(r_sp.validate_commit_line(&mireg2_lock));
        r_sp.apply_line_commits(&mireg2_lock);
        let mireg2_locked_noop = parse_spike_commit_line("core   0: 3 0x80000014 (0x3520d073)").unwrap();
        assert!(r_sp.validate_commit_line(&mireg2_locked_noop), "锁定 spmpcfg 后再写合法无提交");
        let mpmp7 = parse_spike_commit_line("core   0: 3 0x80000018 (0x3163d073) c790_mpmpdeleg 0x7").unwrap();
        assert!(r_sp.validate_commit_line(&mpmp7));
        r_sp.apply_line_commits(&mpmp7);
        r_sp.apply_commits(&[SpikeCommit::Csr("pmpcfg0".into(), 0x0), SpikeCommit::Csr("miselect".into(), 0x100)]);
        let mireg2_cfg1 = parse_spike_commit_line("core   0: 3 0x8000001c (0x3520d073) c0_unknown-csr 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&mireg2_cfg1));
        r_sp.apply_line_commits(&mireg2_cfg1);
        assert_eq!(
            r_sp.prestate_for_line(&nop).registers.get("pmpcfg0"),
            Some(&ConcreteInputVal::Bits { value: 0x0100_0000_0000_0000, width: 64 }),
            "mpmpdeleg=7 下 mireg2(off=0)=1 必须同步更新 pmpcfg0 第 7 字节"
        );

        // P1-3: H 扩展下陷阱后通过已验证的 siselect 写回恢复 V=false，随后 sireg2 Sspmp 代理放行。
        let mut r_hsp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp");
        r_hsp.invalidate_trap_affected_csrs();
        let s_siselect = parse_spike_commit_line("core   0: 1 0x80000000 (0x15009073) c336_siselect 0x100").unwrap();
        assert!(r_hsp.validate_commit_line(&s_siselect));
        r_hsp.apply_line_commits(&s_siselect);
        let s_sireg2 = parse_spike_commit_line("core   0: 1 0x80000004 (0x1520d073) c0_unknown-csr 0x1").unwrap();
        assert!(r_hsp.validate_commit_line(&s_sireg2), "H 扩展陷阱后经 siselect 恢复 V=false，sireg2 代理必须放行");

        // P1-4, P1-5, P1-6, P2-2: 宏饱和 PSATI.H、RV32 双寄存器对 PSADDU.DB（RV64 拒）、RV32 非饱和 PADD.B、P+V 共存 VS 置脏。
        let psati_h = parse_spike_commit_line("core   0: 3 0x80000000 (0xe100c11b) x2 0x0 c9_vxsat 0x1").unwrap();
        let r_p64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ip");
        assert!(r_p64.validate_commit_line(&psati_h), "PSATI.H 宏饱和写 vxsat=1 必须放行");

        let psaddu_db = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0xb441631b) x6 0x000000ff x7 0x00000000 c9_vxsat 0x00000001",
        )
        .unwrap();
        assert_eq!(psaddu_db.unparsed_commits, 0, "RV32 PSADDU.DB 双寄存器对写回不得被解析层拒绝");
        let r_p32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32ip");
        assert!(r_p32.validate_commit_line(&psaddu_db), "rv32ip 下 PSADDU.DB 双寄存器对+vxsat=1 必须放行");
        assert!(!r_p64.validate_commit_line(&psaddu_db), "RV64 下 RV32 专属 PSADDU.DB 必须拒绝");

        let padd_b = parse_spike_commit_line("core   0: 3 0x80000008 (0x8441033b) x6 0x00000002").unwrap();
        assert!(r_p32.validate_commit_line(&padd_b), "rv32ip 下非饱和 PADD.B 必须放行");

        let mut r_pv = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ip_zve32x");
        r_pv.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let psaddu_b_pv = parse_spike_commit_line(
            "core   0: 3 0x8000000c (0xb42081bb) x3 0xff c9_vxsat 0x1 c768_mstatus 0x8000000a00000600",
        )
        .unwrap();
        assert_eq!(psaddu_b_pv.unparsed_commits, 0);
        assert!(r_pv.validate_commit_line(&psaddu_b_pv), "P 与向量共存时 vxsat 置脏 mstatus.VS 必须放行");

        // P1-7 & P2-3: MSETMTYPEI 不支持配置合法退休为 vill=1/mtype=0；复位态 MSETTK 拒绝；缺 mtype/vl 拒绝。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let mset_vill = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8840f057) c8_vstart 0x0 c768_mstatus 0x8000000a00000600 c3104_vl 0x0 c3105_vtype 0x8000000000000000 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(
            r_zvt.validate_commit_line(&mset_vill),
            "不受支持的 MSETMTYPEI(sew=8 无 zvt8e) 退休为 vill=1/mtype=0 必须放行"
        );
        let msettk_reset =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x8820f057) c8_vstart 0x0 c3107_mtype 0x0").unwrap();
        assert!(!r_zvt.validate_commit_line(&msettk_reset), "复位态 widen=0 时 MSETTK 必须拒绝");
        let mset_no_mtype =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xd2")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&mset_no_mtype), "缺失必需 mtype 提交的 MSETMTYPEI 必须拒绝");

        // P2-4: rv64gc_smcdeleg 复位态 menvcfg.CDE=0 时 M 态读 scountinhibit 必须拒绝；开启 CDE 后双提交放行、单提交拒绝。
        let mut r_scd = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr");
        let rd_sci = parse_spike_commit_line("core   0: 3 0x80000000 (0x120020f3) x1 0x0").unwrap();
        assert!(!r_scd.validate_commit_line(&rd_sci), "menvcfg.CDE=0 时 M 态读 scountinhibit 必须拒绝");
        r_scd.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 60),
            SpikeCommit::Csr("mcounteren".into(), 0x1),
        ]);
        assert!(r_scd.validate_commit_line(&rd_sci), "menvcfg.CDE=1 时 M 态读 scountinhibit 必须放行");
        let wr_sci_single =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x1200d073) c288_scountinhibit 0x1").unwrap();
        assert!(!r_scd.validate_commit_line(&wr_sci_single), "写 scountinhibit 缺少 mcountinhibit 双提交必须拒绝");
        let wr_sci_dual = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x1200d073) c800_mcountinhibit 0x1 c288_scountinhibit 0x1",
        )
        .unwrap();
        assert!(r_scd.validate_commit_line(&wr_sci_dual), "menvcfg.CDE=1 下合法双提交 scountinhibit 必须放行");

        // P2-5: 尾随 p 版本号 rv64im2p 不得误判为 P 扩展。
        let r_im2p = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64im2p");
        assert!(!r_im2p.p_ext_enabled, "rv64im2p 尾随 p 不得误判为 P 扩展");
    }

    #[test]
    fn r62_fixes_rlb_pretrap_siselect_ssccfg_spmp_val_aia_p_ext_rev_vs_off_mset_and_rv32_cde() {
        // P1-1: mseccfg.RLB=1 时，相邻 spmpcfg1=0x88 (L+TOR) 不阻止写 mireg(0x100) 地址代理。
        let mut r_rlb = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp_smepmp");
        r_rlb.apply_commits(&[
            SpikeCommit::Csr("mseccfg".into(), 0x4),
            SpikeCommit::Csr("miselect".into(), 0x101),
            SpikeCommit::XReg(1, 0x88),
        ]);
        let lock_spmp1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x35209073) c1_fflags 0x88").unwrap();
        assert!(r_rlb.validate_commit_line(&lock_spmp1));
        r_rlb.apply_line_commits(&lock_spmp1);
        r_rlb.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x100)]);
        let wr_spmp0_addr =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x35109073) c16_unknown-csr 0x100").unwrap();
        assert!(r_rlb.validate_commit_line(&wr_spmp0_addr), "RLB=1 时相邻 TOR 锁不阻止 Sspmp 地址代理写回");

        // P1-2: 陷阱前已设置 siselect=0x100，陷阱后首条指令直接写 sireg2 应唯一消解 V=false 并放行。
        let mut r_pretrap = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp");
        r_pretrap.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x100)]);
        r_pretrap.invalidate_trap_affected_csrs();
        let post_trap_sireg2 =
            parse_spike_commit_line("core   0: 1 0x80000028 (0x1520d073) c0_unknown-csr 0x1").unwrap();
        assert!(
            r_pretrap.validate_commit_line(&post_trap_sireg2),
            "陷阱前已设 siselect=0x100 时首条 sireg2 代理必须放行"
        );
        r_pretrap.apply_line_commits(&post_trap_sireg2);
        assert_eq!(r_pretrap.virtualized, Some(false), "唯一消解后须同步恢复 virtualized=Some(false)");

        // P1-3 & P2-2: 仅启用 Ssccfg 时 siselect=0x40 读 sireg 放行；RV64 Smaia miselect=0x31 拒绝；
        // Smcdeleg CDE=0 读 siselect=0x40 拒绝；保留槽位 0x41 拒绝。
        let mut r_ssccfg = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sscsrind_ssccfg_zicntr");
        r_ssccfg.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x40)]);
        let rd_sireg = parse_spike_commit_line("core   0: 3 0x80000000 (0x15102173) x2 0x7").unwrap();
        assert!(r_ssccfg.validate_commit_line(&rd_sireg), "仅启用 Ssccfg+Zicntr 时 siselect=0x40 读 sireg 必须放行");
        r_ssccfg.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x41)]);
        assert!(!r_ssccfg.validate_commit_line(&rd_sireg), "保留槽位 siselect=0x41 读 sireg 必须拒绝");

        let mut r_aia = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        r_aia.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x31)]);
        let rd_mireg = parse_spike_commit_line("core   0: 3 0x80000000 (0x35102173) x2 0x0").unwrap();
        assert!(!r_aia.validate_commit_line(&rd_mireg), "RV64 Smaia 奇数 IPRIO miselect=0x31 必须拒绝");

        let mut r_cde0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr");
        r_cde0.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x40)]);
        assert!(!r_cde0.validate_commit_line(&rd_sireg), "Smcdeleg 下 menvcfg.CDE=0 读 siselect=0x40 必须拒绝");

        // P2-1: CSRRWI mireg2, 1 伪造提交 0x80 必须拒绝。
        let mut r_spval = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_spval.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100)]);
        let bad_spmp_val = parse_spike_commit_line("core   0: 3 0x80000000 (0x3520d073) c0_unknown-csr 0x80").unwrap();
        assert!(!r_spval.validate_commit_line(&bad_spmp_val), "CSRRWI mireg2, 1 不得伪造提交 0x80");

        // P2-3 & P2-4: 无 P 扩展拒绝 PADD.B；rv32ip 拒绝 RV64 专属 REV (0x6bf05113)；P+V 共存 VS=Off 拒绝 vxsat 提交。
        let r_gc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let padd_b = parse_spike_commit_line("core   0: 3 0x80000000 (0x8441033b) x6 0x2").unwrap();
        assert!(!r_gc.validate_commit_line(&padd_b), "rv64gc 未启用 P 扩展时必须拒绝 PADD.B");
        let r_p32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32ip");
        let rev64 = parse_spike_commit_line("core   0: 3 0x80000004 (0x6bf05113) x2 0x0").unwrap();
        assert!(!r_p32.validate_commit_line(&rev64), "rv32ip 必须拒绝 SHAMT=63 的 RV64 REV");
        let r_pv_off = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ip_zve32x");
        let psaddu_off = parse_spike_commit_line("core   0: 3 0x80000008 (0xb42081bb) x3 0xff c9_vxsat 0x1").unwrap();
        assert!(!r_pv_off.validate_commit_line(&psaddu_off), "P+V 共存复位态 VS=Off 时 vxsat 提交必须拒绝");

        // P2-5 & P2-6: MSETMTYPEI 拒绝错误 LMUL(0xd0)、非零 TK(0x21)、复位态省略 vtype；MSETTN/MSETTK 拒绝矛盾写回。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let bad_lmul = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xd0 c3107_mtype 0x1",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_lmul), "MSETMTYPEI 错误 LMUL(0xd0) 必须拒绝");
        let bad_tk = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0xd2 c3107_mtype 0x21",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_tk), "MSETMTYPEI 非零 TK(0x21) 必须拒绝");
        let omit_vtype =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x1")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&omit_vtype), "复位态 MSETMTYPEI 省略 vtype 提交必须拒绝");
        let ok_mset = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c768_mstatus 0x8000000a00000600 c3104_vl 0x0 c3105_vtype 0xd2 c3107_mtype 0x1",
        )
        .unwrap();
        assert!(r_zvt.validate_commit_line(&ok_mset));
        r_zvt.apply_line_commits(&ok_mset);
        let bad_msettn = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0x8800f157) x2 0x3 c8_vstart 0x0 c3104_vl 0x4 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_msettn), "MSETTN rd!=vl 或 widen!=0 时额外清 mtype 必须拒绝");
        let bad_msettk =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x8820f157) x2 0x1 c8_vstart 0x0 c3107_mtype 0x0")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_msettk), "MSETTK 错误清除 widen 或 rd!=tk 必须拒绝");

        // P2-7: 复位态 mcounteren=0 时写 scountinhibit 不得提交非零；RV32 仅写 menvcfg 低半部 0 仍须拒绝读 scountinhibit。
        let mut r_sci64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr");
        r_sci64.apply_commits(&[SpikeCommit::Csr("menvcfg".into(), 1u64 << 60)]);
        let bad_sci_mce0 = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x1200d073) c800_mcountinhibit 0x1 c288_scountinhibit 0x1",
        )
        .unwrap();
        assert!(!r_sci64.validate_commit_line(&bad_sci_mce0), "mcounteren 复位 0 时 scountinhibit=1 必须拒绝");

        let mut r_sci32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gc_smcdeleg_zicntr");
        let wr_menvcfg_lo = parse_spike_commit_line("core   0: 3 0x80000000 (0x30a01073) c778_menvcfg 0x0").unwrap();
        r_sci32.apply_line_commits(&wr_menvcfg_lo);
        let rd_sci = parse_spike_commit_line("core   0: 3 0x80000004 (0x120020f3) x1 0x0").unwrap();
        assert!(
            !r_sci32.validate_commit_line(&rd_sci),
            "RV32 仅写 menvcfg 低半部后高半部 CDE 仍为复位 0，读 scountinhibit 必须拒绝"
        );
    }

    #[test]
    fn r63_fixes_spmp_0x39f_mpmpdeleg_proxy_imsic_ro_resolve_dual_ctx_stateen_mset_and_sci_operand() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1 & P2-1: SPMP 配置掩码 0x39f（bits 5..=6 保留 0）；完整 10 位 RMW 校验（SPMP_U=0x100）。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x60)]);
        let wr_rsv_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x35209073) c0_unknown-csr 0x0").unwrap();
        let wr_rsv_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x35209073) c0_unknown-csr 0x60").unwrap();
        assert!(r_sp.validate_commit_line(&wr_rsv_ok), "写保留位 0x60 合法屏蔽为 0x0 必须放行");
        assert!(!r_sp.validate_commit_line(&wr_rsv_bad), "写保留位 0x60 伪造提交 0x60 必须拒绝");
        r_sp.apply_commits(&[SpikeCommit::XReg(1, 0x100)]);
        let wr_u = parse_spike_commit_line("core   0: 3 0x80000004 (0x35209073) c0_unknown-csr 0x100").unwrap();
        assert!(r_sp.validate_commit_line(&wr_u));
        r_sp.apply_line_commits(&wr_u);
        let rmw_bad = parse_spike_commit_line("core   0: 3 0x80000008 (0x3520e073) c0_unknown-csr 0x1").unwrap();
        let rmw_ok = parse_spike_commit_line("core   0: 3 0x80000008 (0x3520e073) c0_unknown-csr 0x101").unwrap();
        assert!(!r_sp.validate_commit_line(&rmw_bad), "旧值 0x100 执行 CSRRSI 1 丢失 SPMP_U 必须拒绝");
        assert!(r_sp.validate_commit_line(&rmw_ok), "旧值 0x100 执行 CSRRSI 1 提交 0x101 必须放行");

        // P1-2: mpmpdeleg 重建地址对象后保留 spmpcfg_csr_t 自身值。
        let mut r_mp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_mp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100)]);
        let w1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3520d073) c0_unknown-csr 0x1").unwrap();
        assert!(r_mp.validate_commit_line(&w1));
        r_mp.apply_line_commits(&w1);
        let mpmp16 = parse_spike_commit_line("core   0: 3 0x80000004 (0x31685073) c790_mpmpdeleg 0x10").unwrap();
        assert!(r_mp.validate_commit_line(&mpmp16));
        r_mp.apply_line_commits(&mpmp16);
        let rmw2 = parse_spike_commit_line("core   0: 3 0x80000008 (0x35216073) c0_unknown-csr 0x3").unwrap();
        assert!(r_mp.validate_commit_line(&rmw2), "mpmpdeleg 重建后 spmpcfg 保留旧值 0x1，CSRRSI 2 提交 0x3 必须放行");

        // P1-3: IMSIC 保留槽位 0x73..=0x7f 读 0 放行，非零拒绝。
        let mut r_imsic = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        r_imsic.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x73)]);
        let rd_73_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x35102173) x2 0x0").unwrap();
        let rd_73_bad = parse_spike_commit_line("core   0: 3 0x80000000 (0x35102173) x2 0x1").unwrap();
        assert!(r_imsic.validate_commit_line(&rd_73_ok), "IMSIC 保留槽位 0x73 读回 0 必须放行");
        assert!(!r_imsic.validate_commit_line(&rd_73_bad), "IMSIC 保留槽位 0x73 读回非零必须拒绝");

        // P1-4: 陷阱后只读间接访问（siselect=0x100, vsiselect=0）在 prestate 与 apply 中恢复 V=false。
        let mut r_ro = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp");
        r_ro.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x100)]);
        r_ro.invalidate_trap_affected_csrs();
        let ro_sireg2 = parse_spike_commit_line("core   0: 1 0x80000050 (0x15202173) x2 0x0").unwrap();
        assert!(r_ro.validate_commit_line(&ro_sireg2));
        assert_eq!(
            r_ro.prestate_for_line(&ro_sireg2).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("Supervisor".into())),
            "陷阱后只读 sireg2 唯一消解后当前前态 cur_privilege 必须为 Supervisor"
        );
        r_ro.apply_line_commits(&ro_sireg2);
        assert_eq!(r_ro.virtualized, Some(false), "只读间接访问推进后须恢复 virtualized=Some(false)");
        assert_eq!(
            r_ro.prestate_for_line(&nop).registers.get("cur_privilege"),
            Some(&ConcreteInputVal::EnumName("Machine".into()))
        );

        // P1-5: S 与 VS 两侧均可行时（siselect=0x100, vsiselect=0x70, VGEIN=1），合法 S 侧 SPMP 地址代理放行并恢复 V=false。
        let mut r_dual = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp_smaia");
        r_dual.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x100), SpikeCommit::Csr("vsiselect".into(), 0x70)]);
        r_dual.invalidate_trap_affected_csrs();
        r_dual.apply_commits(&[SpikeCommit::Csr("hstatus".into(), 1u64 << 12)]); // VGEIN=1
        let dual_sireg = parse_spike_commit_line("core   0: 1 0x80000050 (0x1510d073) c16_unknown-csr 0x1").unwrap();
        assert!(r_dual.validate_commit_line(&dual_sireg), "双上下文可行时合法 SPMP 地址代理必须放行");
        r_dual.apply_line_commits(&dual_sireg);
        assert_eq!(r_dual.virtualized, Some(false));

        // P2-2, P2-3, P2-4: Ssccfg S 态 mcounteren=0 拒、M 态写只读 sireg 拒；无 Sscsrind 拒 siselect；sireg3/VGEIN=0 拒；Smstateen CSRIND=0 拒。
        let mut r_ssccfg = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sscsrind_ssccfg_zicntr");
        r_ssccfg.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x40)]);
        let s_rd_sireg = parse_spike_commit_line("core   0: 1 0x80000000 (0x15102173) x2 0x0").unwrap();
        assert!(!r_ssccfg.validate_commit_line(&s_rd_sireg), "Ssccfg S 态 mcounteren=0 读 sireg 必须拒绝");
        let m_wr_sireg = parse_spike_commit_line("core   0: 3 0x80000004 (0x1510d073) c337_sireg 0x1").unwrap();
        assert!(!r_ssccfg.validate_commit_line(&m_wr_sireg), "写只读计数器代理 sireg 必须拒绝");
        let r_nocsrind = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let wr_siselect = parse_spike_commit_line("core   0: 3 0x80000000 (0x1500d073) c336_siselect 0x1").unwrap();
        assert!(!r_nocsrind.validate_commit_line(&wr_siselect), "未启用 Sscsrind 时访问 siselect 必须拒绝");
        let rd_sireg3 = parse_spike_commit_line("core   0: 3 0x80000000 (0x15302173) x2 0x0").unwrap();
        assert!(!r_ssccfg.validate_commit_line(&rd_sireg3), "无代理的 sireg3 必须拒绝");
        let mut r_vgein0 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_vgein0.apply_commits(&[SpikeCommit::Csr("vsiselect".into(), 0x70)]);
        let rd_vsireg = parse_spike_commit_line("core   0: 3 0x80000000 (0x25102173) x2 0x0").unwrap();
        assert!(!r_vgein0.validate_commit_line(&rd_vsireg), "VGEIN=0 时访问 vsireg IMSIC 必须拒绝");
        let mut r_st = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp_smstateen");
        r_st.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x100)]);
        let s_rd_sireg2 = parse_spike_commit_line("core   0: 1 0x80000000 (0x15202173) x2 0x0").unwrap();
        assert!(!r_st.validate_commit_line(&s_rd_sireg2), "Smstateen mstateen0.CSRIND=0 时 S 态读 sireg2 必须拒绝");

        // P2-5 & P2-6: 连续相同 MSETMTYPEI 仍须提交 vtype；MSETTK/MSETTM/MSETTN 受 RS1 约束且 MSETTN 禁止 vtype。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let mset1 = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8940f057) c8_vstart 0x0 c768_mstatus 0x8000000a00000600 c3104_vl 0x0 c3105_vtype 0xd2 c3107_mtype 0x1",
        )
        .unwrap();
        assert!(r_zvt.validate_commit_line(&mset1));
        r_zvt.apply_line_commits(&mset1);
        let mset2_omit_vt =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x1")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&mset2_omit_vt), "连续相同 MSETMTYPEI 省略 vtype 提交必须拒绝");
        let msettk_x0_bad =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x88207157) x2 0x1 c8_vstart 0x0 c3107_mtype 0x21")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&msettk_x0_bad), "MSETTK rs1=x0 时伪造 tk=1 必须拒绝");
        let msettm_x0_bad =
            parse_spike_commit_line("core   0: 3 0x8000000c (0x88107157) x2 0x1 c8_vstart 0x0 c3107_mtype 0x401")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&msettm_x0_bad), "MSETTM rs1=x0 时伪造 tm=1 必须拒绝");
        let msettn_x0_bad =
            parse_spike_commit_line("core   0: 3 0x80000010 (0x88007157) x2 0x1 c8_vstart 0x0 c3104_vl 0x1").unwrap();
        assert!(!r_zvt.validate_commit_line(&msettn_x0_bad), "MSETTN rs1=x0 时伪造 vl=1 必须拒绝");

        // P2-7: scountinhibit CSRRWI 0 伪造提交两个 1 必须拒绝。
        let mut r_sci = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr");
        r_sci.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 60),
            SpikeCommit::Csr("mcounteren".into(), 0x1),
        ]);
        let bad_sci0 = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12005073) c800_mcountinhibit 0x1 c288_scountinhibit 0x1",
        )
        .unwrap();
        assert!(!r_sci.validate_commit_line(&bad_sci0), "CSRRWI scountinhibit, 0 伪造提交 1 必须拒绝");
    }

    #[test]
    fn r64_fixes_rv32_iph_spmp_raw_cfg_vgein_imsic_rsv_counter_ro_mvien_hstateen_mset_and_sci_rmw() {
        // P1-1: RV32 miph(0x354)/siph(0x154)/vsiph(0x254) 不得被间接 CSR 范围误拒。
        let r_iph32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smaia");
        for (enc, label) in [(0x35402173u32, "miph"), (0x15402173, "siph"), (0x25402173, "vsiph")] {
            let line = parse_spike_commit_line(&format!("core   0: 3 0x80000000 (0x{enc:08x}) x2 0x00000000")).unwrap();
            assert!(r_iph32.validate_commit_line(&line), "RV32 读 {label} 必须放行");
        }

        // P1-2: SPMP 原始 16 位写入 0x8000 经 pmpcfg0 拼接后不得误标第 2 项锁定。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        let mpmp1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3160d073) c790_mpmpdeleg 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&mpmp1));
        r_sp.apply_line_commits(&mpmp1);
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x8000)]);
        let wr_8000 = parse_spike_commit_line("core   0: 3 0x80000004 (0x35209073) c0_unknown-csr 0x0").unwrap();
        assert!(r_sp.validate_commit_line(&wr_8000));
        r_sp.apply_line_commits(&wr_8000);
        let wr_pmpcfg0 = parse_spike_commit_line("core   0: 3 0x80000008 (0x3a005073) c928_pmpcfg0 0x800000").unwrap();
        assert!(r_sp.validate_commit_line(&wr_pmpcfg0));
        r_sp.apply_line_commits(&wr_pmpcfg0);
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x101)]);
        let wr_off1 = parse_spike_commit_line("core   0: 3 0x8000000c (0x3520d073) c1_fflags 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&wr_off1), "pmpcfg0 拼接高字节不得误锁 spmpcfg1");

        // P1-3: 直接读 vsiselect(0x250) 排除 V=true 恢复 V=false；陷阱保留 VGEIN=0 使 sireg 唯一消解为 V=false。
        let mut r_vs = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp_smaia");
        r_vs.invalidate_trap_affected_csrs();
        let rd_vsiselect = parse_spike_commit_line("core   0: 1 0x80000000 (0x25002173) x2 0x0").unwrap();
        assert!(r_vs.validate_commit_line(&rd_vsiselect));
        r_vs.apply_line_commits(&rd_vsiselect);
        assert_eq!(r_vs.virtualized, Some(false), "直接读 vsiselect 必排除 V=true 并恢复 V=false");

        let mut r_vgein = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp_smaia");
        r_vgein
            .apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x100), SpikeCommit::Csr("vsiselect".into(), 0x70)]);
        r_vgein.invalidate_trap_affected_csrs();
        let rd_sireg_v0 = parse_spike_commit_line("core   0: 1 0x80000004 (0x15102173) x2 0x0").unwrap();
        assert!(r_vgein.validate_commit_line(&rd_sireg_v0));
        r_vgein.apply_line_commits(&rd_sireg_v0);
        assert_eq!(r_vgein.virtualized, Some(false), "陷阱保留 VGEIN=0 后，sireg 访问必唯一消解为 V=false");

        // P2-1: IMSIC 保留槽位 0x71 / 0x73 写入须提交唯一外层零值且 rd=0；空提交或非零提交拒绝。
        let mut r_imsic = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        for sel in [0x71u64, 0x73] {
            r_imsic.apply_commits(&[SpikeCommit::Csr("miselect".into(), sel)]);
            let ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x3510d173) x2 0x0 c849_mireg 0x0").unwrap();
            let bad_empty = parse_spike_commit_line("core   0: 3 0x80000000 (0x3510d173) x2 0x0").unwrap();
            let bad_nz = parse_spike_commit_line("core   0: 3 0x80000000 (0x3510d173) x2 0x0 c849_mireg 0x1").unwrap();
            let bad_rd = parse_spike_commit_line("core   0: 3 0x80000000 (0x3510d173) x2 0x1 c849_mireg 0x0").unwrap();
            assert!(r_imsic.validate_commit_line(&ok));
            assert!(!r_imsic.validate_commit_line(&bad_empty));
            assert!(!r_imsic.validate_commit_line(&bad_nz));
            assert!(!r_imsic.validate_commit_line(&bad_rd));
        }

        // P2-2 & P2-3: sireg2/sireg5 计数器配置代理拒绝写入；RV32 sireg5 放行 0x5e、拒绝 0x5f。
        let mut r_cnt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sscsrind_ssccfg_zicntr_smcntrpmf");
        r_cnt.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x40)]);
        let wr_sireg2_cnt = parse_spike_commit_line("core   0: 3 0x80000000 (0x1520d073) c338_sireg2 0x1").unwrap();
        assert!(!r_cnt.validate_commit_line(&wr_sireg2_cnt), "sireg2 计数器配置代理禁止写入");
        let mut r_cnt32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gc_sscsrind_ssccfg_zihpm_sscofpmf");
        r_cnt32.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x5e)]);
        let rd_sireg5 = parse_spike_commit_line("core   0: 3 0x80000000 (0x15602173) x2 0x0").unwrap();
        assert!(r_cnt32.validate_commit_line(&rd_sireg5), "RV32 sireg5 0x5e 读必须放行");
        r_cnt32.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x5f)]);
        assert!(!r_cnt32.validate_commit_line(&rd_sireg5), "RV32 sireg5 0x5f 未注册必须拒绝");

        // P2-4 & P2-5: mvien.SEIP=1 阻止 S 态非虚拟化 IMSIC；写 mstateen0 保留从未写入的 hstateen0=0 阻止 VS 访问 siselect。
        let mut r_mvien = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        r_mvien.apply_commits(&[SpikeCommit::Csr("siselect".into(), 0x70), SpikeCommit::Csr("mvien".into(), 0x200)]);
        let s_rd_imsic = parse_spike_commit_line("core   0: 1 0x80000000 (0x15102173) x2 0x0").unwrap();
        assert!(!r_mvien.validate_commit_line(&s_rd_imsic), "mvien.SEIP=1 时 S 态读非虚拟化 IMSIC 必须拒绝");

        let mut r_hst = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp_smstateen");
        let wr_mst =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30c09073) c780_mstateen0 0x1000000000000000").unwrap();
        r_hst.apply_line_commits(&wr_mst);
        r_hst.virtualized = Some(true);
        let vs_rd_sisel = parse_spike_commit_line("core   0: 1 0x80000004 (0x15002173) x2 0x0").unwrap();
        assert!(!r_hst.validate_commit_line(&vs_rd_sisel), "hstateen0 保持复位 0 时 VS 读 siselect 必须拒绝");

        // P2-6 & P2-7: MSETTN widen=0 精确 min(RS1, VLMAX)；连续非法 MSETMTYPEI 必提交 vtype；MSETMTYPE 寄存器形式校验 RS1/RS2。
        let mut r_zvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_zvt.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200),
            SpikeCommit::Csr("vtype".into(), 0x10),
            SpikeCommit::Csr("mtype".into(), 0x0),
            SpikeCommit::XReg(1, 3),
        ]);
        let msettn_w0_bad = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8800f157) x2 0x2 c8_vstart 0x0 c3104_vl 0x2 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&msettn_w0_bad), "widen=0 vtype=0x10(VLMAX=1) RS1=3 伪造 vl=2 必须拒绝");
        let msettn_w0_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x8800f157) x2 0x1 c8_vstart 0x0 c3104_vl 0x1 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(r_zvt.validate_commit_line(&msettn_w0_ok));

        r_zvt.apply_commits(&[SpikeCommit::Csr("vtype".into(), 1u64 << 63)]);
        let bad_ill_omit_vt =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x8840f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x0")
                .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_ill_omit_vt), "连续非法 MSETMTYPEI 省略 vtype 提交必须拒绝");
        let bad_mset_reg = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x84007057) c8_vstart 0x0 c3104_vl 0x1 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_zvt.validate_commit_line(&bad_mset_reg), "MSETMTYPE 寄存器形式不得接受非零 vl");

        // P2-8: scountinhibit CSRRSI / CSRRCI 精确核验旧值。
        let mut r_sci = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr");
        r_sci.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 60),
            SpikeCommit::Csr("mcounteren".into(), 0x5),
            SpikeCommit::Csr("mcountinhibit".into(), 0x1),
        ]);
        let sci_set_bad = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12026073) c800_mcountinhibit 0x4 c288_scountinhibit 0x4",
        )
        .unwrap();
        let sci_set_ok = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12026073) c800_mcountinhibit 0x5 c288_scountinhibit 0x5",
        )
        .unwrap();
        assert!(!r_sci.validate_commit_line(&sci_set_bad), "CSRRSI scountinhibit,4 旧值 1 伪造提交 4 必须拒绝");
        assert!(r_sci.validate_commit_line(&sci_set_ok), "CSRRSI scountinhibit,4 旧值 1 双提交 5 必须放行");
        r_sci.apply_line_commits(&sci_set_ok);
        let sci_clr_bad = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0x1200f073) c800_mcountinhibit 0x0 c288_scountinhibit 0x0",
        )
        .unwrap();
        let sci_clr_ok = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0x1200f073) c800_mcountinhibit 0x4 c288_scountinhibit 0x4",
        )
        .unwrap();
        assert!(!r_sci.validate_commit_line(&sci_clr_bad), "CSRRCI scountinhibit,1 旧值 5 伪造提交 0 必须拒绝");
        assert!(r_sci.validate_commit_line(&sci_clr_ok), "CSRRCI scountinhibit,1 旧值 5 双提交 4 必须放行");
    }

    #[test]
    fn r65b_fixes_spmp_16bit_or_imsic_inval_zilsd_zclsd_iph_topei_aia_masks_mstateen_vill_and_rd_old() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: SPMP 原始 16 位配置按位或拼接重建 pmpcfg0=0x810000。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        let mpmp1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3160d073) c790_mpmpdeleg 0x1").unwrap();
        r_sp.apply_line_commits(&mpmp1);
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x8000)]);
        let wr_8000 = parse_spike_commit_line("core   0: 3 0x80000004 (0x35209073) c0_unknown-csr 0x0").unwrap();
        r_sp.apply_line_commits(&wr_8000);
        let wr_pmpcfg0 = parse_spike_commit_line("core   0: 3 0x80000008 (0x3a005073) c928_pmpcfg0 0x800000").unwrap();
        r_sp.apply_line_commits(&wr_pmpcfg0);
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x101)]);
        let wr_off1 = parse_spike_commit_line("core   0: 3 0x8000000c (0x3520d073) c1_fflags 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&wr_off1));
        r_sp.apply_line_commits(&wr_off1);
        assert_eq!(
            r_sp.prestate_for_line(&nop).registers.get("pmpcfg0"),
            Some(&ConcreteInputVal::Bits { value: 0x81_0000, width: 64 }),
            "spmpcfg0=0x8000 与 spmpcfg1=1 按位或拼接后 pmpcfg0 必须为 0x810000"
        );

        // P1-2: 切换 hstatus.VGEIN 失效 vsireg；写 mtopei 领取中断失效 mireg。
        let mut r_imsic = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_imsic.apply_commits(&[
            SpikeCommit::Csr("hstatus".into(), 1u64 << 12),
            SpikeCommit::Csr("vsiselect".into(), 0x70),
            SpikeCommit::Csr("vsireg".into(), 0x1),
            SpikeCommit::Csr("mireg".into(), 0x2),
        ]);
        let sw_vgein = parse_spike_commit_line("core   0: 3 0x80000000 (0x60009073) c1536_hstatus 0x2000").unwrap();
        r_imsic.apply_line_commits(&sw_vgein);
        assert!(!r_imsic.csrs.contains_key("vsireg"), "切换 VGEIN 后必须失效 vsireg");
        let claim_mtopei =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x35c05173) x2 0x00010001 c860_mtopei 0x0").unwrap();
        assert!(r_imsic.validate_commit_line(&claim_mtopei));
        r_imsic.apply_line_commits(&claim_mtopei);
        assert!(!r_imsic.csrs.contains_key("mireg"), "领取 mtopei 后必须失效 mireg");

        // P1-3: RV32 Zilsd LD/SD 与 Zclsd C.SD 合法放行；无 Zilsd 时拒绝。
        let ld32 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0000b103) x2 0x00000001 x3 0x00000002 mem 0x80001000")
                .unwrap();
        let sd32 =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x0220b023) mem 0x80001000 0x0000000200000001").unwrap();
        let csd32 =
            parse_spike_commit_line("core   0: 3 0x80000008 (0xe808) mem 0x80001000 0x0000000200000001").unwrap();
        let r_zilsd = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32i_zclsd");
        assert!(r_zilsd.validate_commit_line(&ld32), "rv32i_zclsd 隐式启用 Zilsd，LD 寄存器对必须放行");
        assert!(r_zilsd.validate_commit_line(&sd32), "rv32i_zclsd SD 8B 写必须放行");
        assert!(r_zilsd.validate_commit_line(&csd32), "rv32i_zclsd C.SD 8B 写必须放行");
        let r_rv32i = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gc");
        assert!(!r_rv32i.validate_commit_line(&ld32), "无 Zilsd 时 RV32 LD 必须拒绝");
        assert!(!r_rv32i.validate_commit_line(&csd32), "无 Zclsd 时 RV32 8B C.SD 必须拒绝");

        // P2-1 & P2-2: rv32gch 无 Smaia 拒绝 miph；Smstateen AIA=0 拒绝 S 态 siph；mvien.SEIP=1 拒绝 stopei；VGEIN=0 拒绝 vstopei。
        let r_no_aia = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch");
        let rd_miph = parse_spike_commit_line("core   0: 3 0x80000000 (0x35402173) x2 0x0").unwrap();
        assert!(!r_no_aia.validate_commit_line(&rd_miph), "无 Smaia 时 RV32 读 miph 必须拒绝");
        let r_st_aia = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smaia_smstateen");
        let s_rd_siph = parse_spike_commit_line("core   0: 1 0x80000000 (0x15402173) x2 0x0").unwrap();
        assert!(!r_st_aia.validate_commit_line(&s_rd_siph), "mstateen0.AIA=0 时 S 态读 siph 必须拒绝");
        let mut r_topei = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_topei.apply_commits(&[SpikeCommit::Csr("mvien".into(), 0x200)]);
        let s_rd_stopei = parse_spike_commit_line("core   0: 1 0x80000000 (0x15c02173) x2 0x0").unwrap();
        assert!(!r_topei.validate_commit_line(&s_rd_stopei), "mvien.SEIP=1 时 S 态读 stopei 必须拒绝");
        let m_rd_vstopei = parse_spike_commit_line("core   0: 3 0x80000004 (0x25c02173) x2 0x0").unwrap();
        assert!(!r_topei.validate_commit_line(&m_rd_vstopei), "VGEIN=0 时 M 态读 vstopei 必须拒绝");

        // P2-3: IPRIO=0x30 读非零、EIDELIVERY=0x70 写 3、EIP0=0x80/EIE0=0xc0 bit0=1 均拒绝。
        let mut r_aia_val = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        for (sel, bad_line) in [
            (0x30u64, "core   0: 3 0x80000000 (0x35102173) x2 0x3"),
            (0x70u64, "core   0: 3 0x80000000 (0x3511d073) c849_mireg 0x3"),
            (0x80u64, "core   0: 3 0x80000000 (0x3511d073) c849_mireg 0x3"),
            (0xc0u64, "core   0: 3 0x80000000 (0x3511d073) c849_mireg 0x3"),
        ] {
            r_aia_val.apply_commits(&[SpikeCommit::Csr("miselect".into(), sel)]);
            let line = parse_spike_commit_line(bad_line).unwrap();
            assert!(!r_aia_val.validate_commit_line(&line), "AIA 槽位 0x{sel:x} 非法固定位必须拒绝");
        }

        // P2-4: 重复写入相同 mstateen0 保留已观测的 hstateen0=0，VS 读 siselect 仍被拒绝。
        let mut r_mst = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_sspmp_smstateen");
        let wr_m =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30c09073) c780_mstateen0 0x1000000000000000").unwrap();
        let wr_h0 = parse_spike_commit_line("core   0: 3 0x80000004 (0x60c05073) c1548_hstateen0 0x0").unwrap();
        r_mst.apply_line_commits(&wr_m);
        r_mst.apply_line_commits(&wr_h0);
        r_mst.apply_line_commits(&wr_m);
        r_mst.virtualized = Some(true);
        let vs_rd_sis = parse_spike_commit_line("core   0: 1 0x80000008 (0x15002173) x2 0x0").unwrap();
        assert!(!r_mst.validate_commit_line(&vs_rd_sis), "重复写相同 mstateen0 不得丢失 hstateen0.CSRIND=0 证据");

        // P2-5: VSETVL 保持 vill=1 时保留 vtype=vill；随后 MSETTN 伪造 vl=1 与 MSETMTYPEI 缺 vtype 均拒绝。
        let mut r_vill = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zvtfmm");
        r_vill.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200),
            SpikeCommit::XReg(1, 1u64 << 63),
        ]);
        let vsetvl_same_vill =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x80107157) x2 0x0 c8_vstart 0x0 c768_mstatus 0x8000000a00000600 c3104_vl 0x0 c3107_mtype 0x0")
                .unwrap();
        r_vill.apply_line_commits(&vsetvl_same_vill);
        r_vill.apply_commits(&[SpikeCommit::XReg(1, 4)]);
        let bad_msettn = parse_spike_commit_line(
            "core   0: 3 0x80000004 (0x8800f157) x2 0x1 c8_vstart 0x0 c3104_vl 0x1 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_vill.validate_commit_line(&bad_msettn), "vill=1 时 MSETTN 伪造 vl=1 必须拒绝");
        let bad_mset_no_vt =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x8940f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x1")
                .unwrap();
        assert!(!r_vill.validate_commit_line(&bad_mset_no_vt), "MSETMTYPEI 省略必提交的 vtype 必须拒绝");

        // P2-6: scountinhibit 与 spmpcfg 写入均核验 rd 返回旧值。
        let mut r_rd = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smcdeleg_zicntr_sspmp");
        r_rd.apply_commits(&[
            SpikeCommit::Csr("menvcfg".into(), 1u64 << 60),
            SpikeCommit::Csr("mcounteren".into(), 0x5),
            SpikeCommit::Csr("mcountinhibit".into(), 0x1),
            SpikeCommit::Csr("miselect".into(), 0x100),
        ]);
        let sci_bad_rd = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x12026173) x2 0x4 c800_mcountinhibit 0x5 c288_scountinhibit 0x5",
        )
        .unwrap();
        assert!(!r_rd.validate_commit_line(&sci_bad_rd), "scountinhibit CSRRSI 篡改 rd 旧值必须拒绝");
        let sp_w1 = parse_spike_commit_line("core   0: 3 0x80000004 (0x3520d073) c0_unknown-csr 0x1").unwrap();
        r_rd.apply_line_commits(&sp_w1);
        let sp_bad_rd =
            parse_spike_commit_line("core   0: 3 0x80000008 (0x35216173) x2 0x7 c0_unknown-csr 0x3").unwrap();
        assert!(!r_rd.validate_commit_line(&sp_bad_rd), "spmpcfg CSRRSI 篡改 rd 旧值必须拒绝");
    }

    #[test]
    fn r66_fixes_rv32_mstateen_spmp_oob_rd_imsic_topei_sstateen_v_zilsd_even_zca_vti_vgein_lmul_and_locked_rd() {
        let nop = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000013)").unwrap();

        // P1-1: RV32 mstateen0 低半部 1 -> 0 时正确失效 hstateen0/sstateen0 bit 0，不误视为复位 0。
        let mut r_m32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smstateen");
        let w_m1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x30c0d073) c780_mstateen0 0x1").unwrap();
        let w_h1 = parse_spike_commit_line("core   0: 3 0x80000004 (0x60c0d073) c1548_hstateen0 0x1").unwrap();
        let w_s1 = parse_spike_commit_line("core   0: 3 0x80000008 (0x10c0d073) c268_sstateen0 0x1").unwrap();
        let w_m0 = parse_spike_commit_line("core   0: 3 0x8000000c (0x30c05073) c780_mstateen0 0x0").unwrap();
        for l in [&w_m1, &w_h1, &w_s1, &w_m0] {
            assert!(r_m32.validate_commit_line(l));
            r_m32.apply_line_commits(l);
        }
        assert!(matches!(
            r_m32.prestate_for_line(&nop).registers.get("sstateen0"),
            Some(ConcreteInputVal::PartialBits { known_mask, .. }) if (*known_mask & 0x1) == 0
        ));

        // P1-2 & P2-6: mpmpdeleg 扩大使 spmpcfg[47] 越界后读回 0 放行；锁定项写入伪造 rd=0 拒绝。
        let mut r_sp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_sspmp");
        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x12f)]);
        let w47 = parse_spike_commit_line("core   0: 3 0x80000000 (0x3520d073) c47_unknown-csr 0x1").unwrap();
        assert!(r_sp.validate_commit_line(&w47));
        r_sp.apply_line_commits(&w47);
        r_sp.apply_commits(&[SpikeCommit::XReg(1, 17)]);
        let mpmp17 = parse_spike_commit_line("core   0: 3 0x80000004 (0x31609073) c790_mpmpdeleg 0x11").unwrap();
        assert!(r_sp.validate_commit_line(&mpmp17));
        r_sp.apply_line_commits(&mpmp17);
        let rd47_oob = parse_spike_commit_line("core   0: 3 0x80000008 (0x35202173) x2 0x0").unwrap();
        assert!(r_sp.validate_commit_line(&rd47_oob), "mpmpdeleg=17 后 spmpcfg[47] 越界读回 0 必须放行");

        r_sp.apply_commits(&[SpikeCommit::Csr("miselect".into(), 0x100), SpikeCommit::XReg(1, 0x80)]);
        let lock0 = parse_spike_commit_line("core   0: 3 0x8000000c (0x35209073) c0_unknown-csr 0x80").unwrap();
        assert!(r_sp.validate_commit_line(&lock0));
        r_sp.apply_line_commits(&lock0);
        let locked_bad_rd = parse_spike_commit_line("core   0: 3 0x80000010 (0x35209173) x2 0x0").unwrap();
        let locked_ok_rd = parse_spike_commit_line("core   0: 3 0x80000010 (0x35209173) x2 0x80").unwrap();
        assert!(!r_sp.validate_commit_line(&locked_bad_rd), "锁定项写入伪造 rd=0 必须拒绝");
        assert!(r_sp.validate_commit_line(&locked_ok_rd), "锁定项写入返回旧值 rd=0x80 必须放行");

        // P1-3: 写入 mireg(EIP0) 与 MMIO 写均须失效缓存的 mtopei（且 MMIO 写清空 self.memory 缓存）。
        let mut r_tp = SpikeRollingState::new_with_isa(64, BTreeMap::from([(0x2400_0000, 0xaa)]), "rv64gc_smaia");
        r_tp.apply_commits(&[SpikeCommit::Csr("mtopei".into(), 0), SpikeCommit::Csr("miselect".into(), 0x80)]);
        let wr_eip0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x35115073) c849_mireg 0x2").unwrap();
        assert_eq!(wr_eip0.unparsed_commits, 0);
        assert!(r_tp.validate_commit_line(&wr_eip0));
        r_tp.apply_line_commits(&wr_eip0);
        assert!(!r_tp.csrs.contains_key("mtopei"), "写入 EIP0 后必须失效缓存的 mtopei");
        r_tp.apply_commits(&[SpikeCommit::Csr("mtopei".into(), 0), SpikeCommit::Csr("mireg".into(), 0)]);
        let mmio_sw = parse_spike_commit_line("core   0: 3 0x80000004 (0x0020a023) mem 0x24000000 0x00000001").unwrap();
        assert_eq!(mmio_sw.unparsed_commits, 0);
        assert!(r_tp.validate_commit_line(&mmio_sw));
        r_tp.apply_line_commits(&mmio_sw);
        assert!(!r_tp.csrs.contains_key("mtopei"), "IMSIC MMIO 写入后必须失效缓存的 mtopei");
        assert!(!r_tp.csrs.contains_key("mireg"), "IMSIC MMIO 写入后必须失效缓存的 mireg");
        assert!(!r_tp.memory.contains_key(&0x2400_0000), "MMIO 写入后必须清除 self.memory 缓存");

        // P1-4: MRET 切换 V 后失效已写入的 sstateen0（先校验 MRET 提交自身合法）。
        let mut r_sv = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        r_sv.apply_commits(&[
            SpikeCommit::Csr("sstateen0".into(), 0x1),
            SpikeCommit::Csr("mstatus".into(), (1u64 << 39) | (1u64 << 11)), // MPV=1, MPP=S
        ]);
        let mret_to_vs = parse_spike_commit_line("core   0: 3 0x80000000 (0x30200073) c768_mstatus 0x80").unwrap();
        assert_eq!(mret_to_vs.unparsed_commits, 0);
        assert!(r_sv.validate_commit_line(&mret_to_vs), "合法 MRET 提交必须通过校验");
        r_sv.apply_line_commits(&mret_to_vs);
        assert!(!r_sv.csrs.contains_key("sstateen0"), "MRET 切换虚拟化态后必须失效 sstateen0");

        // P2-1 & P2-2: RV32 SD 奇数 rs2=x3 拒绝；清除 misa.C 后压缩双字 C.SD 拒绝。
        let mut r_z = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32ic_zclsd");
        let sd_odd =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x0030b023) mem 0x80001000 0x0000000000000001").unwrap();
        assert!(!r_z.validate_commit_line(&sd_odd), "RV32 Zilsd SD 奇数 rs2=x3 必须拒绝");
        r_z.apply_commits(&[SpikeCommit::Csr("misa".into(), 0x4000_0100)]); // C=0
        let csd = parse_spike_commit_line("core   0: 3 0x80000004 (0xe808) mem 0x80001000 0x0000000000000001").unwrap();
        assert!(!r_z.validate_commit_line(&csd), "misa.C=0 关闭 Zca 后 C.SD 必须拒绝");

        // P2-3 & P2-4: hvictl.VTI=1 拒绝 VS siph；VGEIN=32 超出 GEILEN=31 拒绝；*topei 拒绝不相等 IID/IPRIO。
        let mut r_vti = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smaia");
        r_vti.virtualized = Some(true);
        r_vti.apply_commits(&[SpikeCommit::Csr("hvictl".into(), 1u64 << 30)]);
        let vs_rd_siph = parse_spike_commit_line("core   0: 1 0x80000000 (0x15402173) x2 0x0").unwrap();
        assert!(!r_vti.validate_commit_line(&vs_rd_siph), "hvictl.VTI=1 时 VS 态读 siph 必须拒绝");

        let mut r_g32 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_g32.apply_commits(&[SpikeCommit::Csr("hstatus".into(), 32u64 << 12)]);
        let rd_vst = parse_spike_commit_line("core   0: 3 0x80000000 (0x25c02173) x2 0x0").unwrap();
        assert!(!r_g32.validate_commit_line(&rd_vst), "VGEIN=32 超出 GEILEN=31 读 vstopei 必须拒绝");
        let bad_topei = parse_spike_commit_line("core   0: 3 0x80000004 (0x35c02173) x2 0x2").unwrap();
        assert!(!r_g32.validate_commit_line(&bad_topei), "mtopei 返回 IID!=IPRIO (0x2) 必须拒绝");

        // P2-5: 旧 vtype 未知时，req_vt=0xd7 (分数 LMUL) + twiden=1 省略 vtype 必须拒绝。
        let mut r_lm = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv_zvtfmm");
        r_lm.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200),
            SpikeCommit::XReg(1, 1),    // twiden=1
            SpikeCommit::XReg(2, 0xd7), // vta=vma=1, sew=32, frac lmul=mf2
        ]);
        r_lm.invalidate_csr_entry("vtype");
        let mset_omit_vt =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8420f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x1")
                .unwrap();
        assert!(
            !r_lm.validate_commit_line(&mset_omit_vt),
            "分数 LMUL 经 MSETMTYPE 必变为整数 LMUL，旧 vtype 未知时省略 vtype 必须拒绝"
        );
    }

    #[test]
    fn r67b_fixes_zce_zcf_zcmp_zcd_vti_vgein_wlrl_topei_claim_mset_vill_and_smstateen_perm() {
        // P1-1: RV32 Zce + F 隐含 Zcf/Zca/Zcb/Zcmp/Zcmt，合法放行 C.FSW。
        let mut r_zce = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32if_zce");
        r_zce.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x2000)]); // FS=Initial
        let c_fsw = parse_spike_commit_line("core   0: 3 0x80000000 (0xe808) mem 0x80001000 0x00000001").unwrap();
        assert_eq!(c_fsw.unparsed_commits, 0);
        assert!(r_zce.validate_commit_line(&c_fsw), "rv32if_zce 下 C.FSW 必须放行");

        // P1-2: Zcmp (CM.PUSH / CM.POP / CM.MVSA01) 与 C.FSDSP 重叠编码在启用 Zcmp 时放行，未启用 Zcmp 时按 C.FSDSP 严格拒绝。
        let mut r_zcmp = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32i_zcmp");
        r_zcmp.apply_commits(&[
            SpikeCommit::XReg(1, 1),
            SpikeCommit::XReg(2, 0x8000_1000),
            SpikeCommit::XReg(8, 2),
            SpikeCommit::XReg(10, 1),
            SpikeCommit::XReg(11, 2),
        ]);
        let cm_push = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xb852) x2 0x80000ff0 mem 0x80000ffc 0x00000002 mem 0x80000ff8 0x00000001",
        )
        .unwrap();
        assert_eq!(cm_push.unparsed_commits, 0);
        assert!(r_zcmp.validate_commit_line(&cm_push), "rv32i_zcmp 下 CM.PUSH 必须放行");
        r_zcmp.apply_line_commits(&cm_push);
        let cm_pop = parse_spike_commit_line(
            "core   0: 3 0x80000002 (0xba52) x8 0x00000002 x1 0x00000001 x2 0x80001000 mem 0x80000ff8 mem 0x80000ffc",
        )
        .unwrap();
        assert_eq!(cm_pop.unparsed_commits, 0);
        assert!(r_zcmp.validate_commit_line(&cm_pop), "rv32i_zcmp 下 CM.POP 必须放行");
        let cm_mvsa01 = parse_spike_commit_line("core   0: 3 0x80000004 (0xac26) x8 0x00000001 x9 0x00000002").unwrap();
        assert_eq!(cm_mvsa01.unparsed_commits, 0);
        assert!(r_zcmp.validate_commit_line(&cm_mvsa01), "rv32i_zcmp 下 CM.MVSA01 必须放行");
        let mut r_nocmp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_nocmp.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x2000)]);
        assert!(!r_nocmp.validate_commit_line(&cm_mvsa01), "未启用 Zcmp 时 0xac26 按 C.FSDSP 校验必须拒绝");

        // P2-1: RV64 misa.C=0 拒绝 C.SD；misa.D=0 拒绝 C.FLD。
        let mut r_c64 = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        r_c64.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x2000),
            SpikeCommit::Csr("misa".into(), 0x8000_0000_0000_0128), // C=0, D=1
        ]);
        let c_sd64 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xe808) mem 0x80001000 0x0000000000000001").unwrap();
        assert_eq!(c_sd64.unparsed_commits, 0);
        assert!(!r_c64.validate_commit_line(&c_sd64), "RV64 misa.C=0 后 C.SD 必须拒绝");
        r_c64.apply_commits(&[SpikeCommit::Csr("misa".into(), 0x8000_0000_0000_0124)]); // C=1, D=0
        let c_fld =
            parse_spike_commit_line("core   0: 3 0x80000002 (0x2008) f10 0x0000000000000000 mem 0x80001000").unwrap();
        assert_eq!(c_fld.unparsed_commits, 0);
        assert!(!r_c64.validate_commit_line(&c_fld), "misa.D=0 关闭 Zcd 后 C.FLD 必须拒绝");

        // P2-2: hvictl.VTI=1 时 VS 态访问 sip(0x144)/sie(0x104)/sieh(0x114) 均拒绝。
        let mut r_vti = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smaia");
        r_vti.virtualized = Some(true);
        r_vti.apply_commits(&[SpikeCommit::Csr("hvictl".into(), 1u64 << 30)]);
        for (name, raw) in [
            ("sip", "core   0: 1 0x80000000 (0x14402173) x2 0x0"),
            ("sie", "core   0: 1 0x80000004 (0x10402173) x2 0x0"),
            ("sieh", "core   0: 1 0x80000008 (0x11402173) x2 0x0"),
        ] {
            let l = parse_spike_commit_line(raw).unwrap();
            assert_eq!(l.unparsed_commits, 0);
            assert!(!r_vti.validate_commit_line(&l), "hvictl.VTI=1 时 VS 态读 {name} 必须拒绝");
        }

        // P2-3: hstatus.VGEIN WLRL 写校验：旧值 1 时请求 32 必须保持 1，伪造 32 或 0 均拒绝。
        let mut r_vg = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_vg.apply_commits(&[
            SpikeCommit::Csr("hstatus".into(), (2u64 << 32) | (1u64 << 12)),
            SpikeCommit::XReg(1, 32u64 << 12),
        ]);
        let hs_bad32 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x60009073) c1536_hstatus 0x0000000200020000").unwrap();
        let hs_bad0 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x60009073) c1536_hstatus 0x0000000200000000").unwrap();
        let hs_ok1 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x60009073) c1536_hstatus 0x0000000200001000").unwrap();
        assert!(!r_vg.validate_commit_line(&hs_bad32), "hstatus.VGEIN 提交 32 超出 GEILEN=31 必须拒绝");
        assert!(!r_vg.validate_commit_line(&hs_bad0), "hstatus.VGEIN 请求 32 篡改为 0 必须拒绝");
        assert!(r_vg.validate_commit_line(&hs_ok1), "hstatus.VGEIN 请求 32 保持旧值 1 必须放行");

        // P2-4: *topei 认领写校验：旧 rd=0x10001 时新值不得重复 0x10001，放行更高 IID (0x20002) 或 0。
        let r_claim = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        let claim_same =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x35c05173) x2 0x00010001 c860_mtopei 0x00010001")
                .unwrap();
        let claim_next =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x35c05173) x2 0x00010001 c860_mtopei 0x00020002")
                .unwrap();
        assert!(!r_claim.validate_commit_line(&claim_same), "mtopei 认领后新 IID 不得等于已认领的旧 IID");
        assert!(r_claim.validate_commit_line(&claim_next), "mtopei 认领后切到更大 IID 必须放行");

        // P2-5: MSETMTYPE 首次 set_vl 非法且 req_vt != vill_bit (如 0x4) 时，旧 vtype 未知也必提交 vtype。
        let mut r_mv = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv_zvtfmm");
        r_mv.apply_commits(&[
            SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200),
            SpikeCommit::XReg(1, 0),
            SpikeCommit::XReg(2, 0x4), // reserved LMUL=4 -> first_legal=false, req_vt != vill_bit
        ]);
        r_mv.invalidate_csr_entry("vtype");
        let mset_no_vt =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x8420f057) c8_vstart 0x0 c3104_vl 0x0 c3107_mtype 0x0")
                .unwrap();
        assert!(!r_mv.validate_commit_line(&mset_no_vt), "MSETMTYPE req_vt=0x4 必写 vill，旧 vtype 未知省略必须拒绝");

        // P2-6: Smstateen 注册与父级 SE(bit 63) 门控校验。
        let r_no_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch");
        let rd_mstateen0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x30c02173) x2 0x0").unwrap();
        assert!(!r_no_se.validate_commit_line(&rd_mstateen0), "无 Smstateen 时读 mstateen0 必须拒绝");
        let r_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        let s_rd_sstateen0 = parse_spike_commit_line("core   0: 1 0x80000000 (0x10c02173) x2 0x0").unwrap();
        assert!(!r_se.validate_commit_line(&s_rd_sstateen0), "mstateen0.SE(bit63)=0 时 S 态读 sstateen0 必须拒绝");
        let mut r_se_vs = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        r_se_vs.apply_commits(&[SpikeCommit::Csr("mstateen0".into(), 1u64 << 63)]);
        assert!(r_se_vs.validate_commit_line(&s_rd_sstateen0), "mstateen0.SE=1 时 HS 态读 sstateen0 必须放行");
        r_se_vs.virtualized = Some(true);
        assert!(!r_se_vs.validate_commit_line(&s_rd_sstateen0), "hstateen0.SE=0 时 VS 态读 sstateen0 必须拒绝");
    }

    #[test]
    fn r68_fixes_zcmop_zalasr_zcmp_zcmt_commits_rv32e_zca_rd0_jvt_smstateen_aia_vgein_topei_and_vset_mtype() {
        // P1-1: Zcmop 隐含 Zca，rv64i_zcmop 合法放行 C.SD / C.LD。
        let r_zcmop = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zcmop");
        let csd = parse_spike_commit_line("core   0: 3 0x80000004 (0xe808) mem 0x80001000 0x0000000000000001").unwrap();
        assert_eq!(csd.unparsed_commits, 0);
        assert!(r_zcmop.validate_commit_line(&csd), "rv64i_zcmop 隐含 Zca，C.SD 必须放行");

        // P1-2: Zalasr 单向 LW.AQ / SW.RL 不误判为 AMO。
        let mut r_za = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_zalasr");
        r_za.apply_commits(&[SpikeCommit::XReg(8, 0x8000_1000), SpikeCommit::XReg(5, 0)]);
        let lw_aq = parse_spike_commit_line("core   0: 3 0x80000004 (0x340422af) x5 0x0000000000000000 mem 0x80001000")
            .unwrap();
        let sw_rl = parse_spike_commit_line("core   0: 3 0x80000008 (0x3a54202f) mem 0x80001000 0x00000000").unwrap();
        assert_eq!(lw_aq.unparsed_commits, 0);
        assert_eq!(sw_rl.unparsed_commits, 0);
        assert!(r_za.validate_commit_line(&lw_aq), "rv64gc_zalasr 下 LW.AQ 必须放行");
        assert!(r_za.validate_commit_line(&sw_rl), "rv64gc_zalasr 下 SW.RL 必须放行");

        // P1-3 & P2-1: Zcmp/Zcmt 写回精确校验 + RV32E rlist<=6 上界。
        let r_zce = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32i_zce");
        let empty_push = parse_spike_commit_line("core   0: 3 0x80000000 (0xb852)").unwrap();
        let empty_jalt = parse_spike_commit_line("core   0: 3 0x80000002 (0xa082)").unwrap();
        let forged_jt = parse_spike_commit_line("core   0: 3 0x80000004 (0xa002) mem 0x80001000 0x33").unwrap();
        let ok_jalt = parse_spike_commit_line("core   0: 3 0x80000006 (0xa082) x1 0x80000008").unwrap();
        assert!(!r_zce.validate_commit_line(&empty_push), "无写回的 CM.PUSH 必须拒绝");
        assert!(!r_zce.validate_commit_line(&empty_jalt), "缺 x1 的 CM.JALT 必须拒绝");
        assert!(!r_zce.validate_commit_line(&forged_jt), "带伪造内存写的 CM.JT 必须拒绝");
        assert!(r_zce.validate_commit_line(&ok_jalt), "合法写 x1 的 CM.JALT 必须放行");
        let r_rv32e = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32e_zcmp");
        let e_rlist7 = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xb872) x2 0x80000fe0 mem 0x80000ffc 0x0 mem 0x80000ff8 0x0 mem 0x80000ff4 0x0 mem 0x80000ff0 0x0",
        )
        .unwrap();
        assert!(!r_rv32e.validate_commit_line(&e_rlist7), "RV32E 下 rlist=7 必须拒绝");

        // P2-2 & P2-3: misa.C=0 拒绝 C.SW；RV64 C.LDSP/C.ADDIW rd=0 拒绝。
        let mut r_c = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let bad_ldsp0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x6002) x5 0x1 mem 0x80001000").unwrap();
        let bad_addiw0 = parse_spike_commit_line("core   0: 3 0x80000002 (0x2005) x5 0x1").unwrap();
        assert!(!r_c.validate_commit_line(&bad_ldsp0), "RV64 C.LDSP rd=0 必须拒绝");
        assert!(!r_c.validate_commit_line(&bad_addiw0), "RV64 C.ADDIW rd=0 必须拒绝");
        r_c.apply_commits(&[SpikeCommit::Csr("misa".into(), 0x8000_0000_0000_0128)]); // C=0
        let c_sw = parse_spike_commit_line("core   0: 3 0x80000004 (0xc008) mem 0x80001000 0x00000001").unwrap();
        assert!(!r_c.validate_commit_line(&c_sw), "misa.C=0 后普通 C.SW 必须拒绝");

        // P2-4: JVT(0x017) 与 CM.JT 共享 Zcmt + Smstateen.JVT 门控。
        let r_jvt_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zcmt_smstateen");
        let s_cm_jt = parse_spike_commit_line("core   0: 1 0x80000000 (0xa002)").unwrap();
        let s_rd_jvt = parse_spike_commit_line("core   0: 1 0x80000002 (0x017022f3) x5 0x0").unwrap();
        assert!(!r_jvt_se.validate_commit_line(&s_cm_jt), "mstateen0.JVT=0 时 S 态 CM.JT 必须拒绝");
        assert!(!r_jvt_se.validate_commit_line(&s_rd_jvt), "mstateen0.JVT=0 时 S 态读 jvt 必须拒绝");
        let r_no_zcmt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i");
        let m_rd_jvt = parse_spike_commit_line("core   0: 3 0x80000000 (0x017022f3) x5 0x0").unwrap();
        assert!(!r_no_zcmt.validate_commit_line(&m_rd_jvt), "无 Zcmt 时读 jvt 必须拒绝");

        // P2-5: Smstateen 写入意图 + sstateen1 恒为 0。
        let r_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        let bad_se_wr =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30c05073) c780_mstateen0 0x8000000000000000").unwrap();
        let bad_sstateen1 = parse_spike_commit_line("core   0: 3 0x80000004 (0x10d022f3) x5 0x1").unwrap();
        assert!(!r_se.validate_commit_line(&bad_se_wr), "CSRRWI mstateen0, 0 伪造 SE=1 必须拒绝");
        assert!(!r_se.validate_commit_line(&bad_sstateen1), "sstateen1 读回非零 1 必须拒绝");

        // P2-6: 无 Ssaia 拒绝 hvictl/hviph；mstateen0.AIA=0 拒绝 HS 读 hvictl/stopi。
        let r_no_aia = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch");
        let rd_hvictl = parse_spike_commit_line("core   0: 3 0x80000000 (0x609022f3) x5 0x0").unwrap();
        let rd_hviph = parse_spike_commit_line("core   0: 3 0x80000004 (0x655022f3) x5 0x0").unwrap();
        assert!(!r_no_aia.validate_commit_line(&rd_hvictl), "无 Ssaia 时读 hvictl 必须拒绝");
        assert!(!r_no_aia.validate_commit_line(&rd_hviph), "无 Ssaia 时读 hviph 必须拒绝");
        let r_aia_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia_smstateen");
        let hs_rd_hvictl = parse_spike_commit_line("core   0: 1 0x80000000 (0x609022f3) x5 0x0").unwrap();
        let hs_rd_stopi = parse_spike_commit_line("core   0: 1 0x80000004 (0xdb0022f3) x5 0x0").unwrap();
        assert!(!r_aia_se.validate_commit_line(&hs_rd_hvictl), "mstateen0.AIA=0 时 HS 读 hvictl 必须拒绝");
        assert!(!r_aia_se.validate_commit_line(&hs_rd_stopi), "mstateen0.AIA=0 时 HS 读 stopi 必须拒绝");

        // P2-7: 只读 hstatus 返回非法 VGEIN=32 必须拒绝。
        let r_vg = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        let bad_rd_hstatus =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x600022f3) x5 0x0000000200020000").unwrap();
        assert!(!r_vg.validate_commit_line(&bad_rd_hstatus), "只读 hstatus 返回 VGEIN=32 必须拒绝");

        // P2-8: 连续 rd=x0 认领 mtopei=0 后伪造 0x10001 必须拒绝。
        let mut r_tp = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_smaia");
        let tp0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x35c05073) c860_mtopei 0x0").unwrap();
        assert_eq!(tp0.unparsed_commits, 0);
        assert!(r_tp.validate_commit_line(&tp0));
        r_tp.apply_line_commits(&tp0);
        let tp_bad = parse_spike_commit_line("core   0: 3 0x80000004 (0x35c05073) c860_mtopei 0x00010001").unwrap();
        assert!(!r_tp.validate_commit_line(&tp_bad), "连续认领 mtopei 从 0 跳到 0x10001 必须拒绝");

        // P2-9: Zvtbase 下 VSET* 省略必提交的 mtype=0 必须拒绝。
        let mut r_zv = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv_zvtfmm");
        r_zv.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let vset_no_mtype = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xc00470d7) x1 0x8 c8_vstart 0x0 c3104_vl 0x8 c3105_vtype 0x0",
        )
        .unwrap();
        assert!(!r_zv.validate_commit_line(&vset_no_mtype), "Zvtbase 下 VSETIVLI 省略 mtype 提交必须拒绝");
    }

    #[test]
    fn r69_fixes_rv32_smstateen_stopi_vti_zalasr_store_jvt_zcmp_sp_zcb_zcmop_aia_hvictl_and_vset_reset() {
        // P1-1: RV32 连续置位 mstateen0（先 csrwi 1，再 csrsi 2）必须合法放行。
        let mut r_lo = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smstateen");
        let w1 = parse_spike_commit_line("core   0: 3 0x80000000 (0x30c0d073) c780_mstateen0 0x00000001").unwrap();
        assert_eq!(w1.unparsed_commits, 0);
        assert!(r_lo.validate_commit_line(&w1));
        r_lo.apply_line_commits(&w1);
        let w2 = parse_spike_commit_line("core   0: 3 0x80000004 (0x30c16073) c780_mstateen0 0x00000001").unwrap();
        assert_eq!(w2.unparsed_commits, 0);
        assert!(r_lo.validate_commit_line(&w2), "RV32 连续 csrsi mstateen0 保留已置位 1 必须放行");

        // P1-2: hvictl.VTI=1 时 VS 态合法读取 stopi(0xdb0) 必须放行。
        let mut r_vti = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        r_vti.virtualized = Some(true);
        r_vti.apply_commits(&[SpikeCommit::Csr("hvictl".into(), 1u64 << 30)]);
        let vs_stopi = parse_spike_commit_line("core   0: 1 0x80000038 (0xdb0022f3) x5 0x0000000000000001").unwrap();
        assert_eq!(vs_stopi.unparsed_commits, 0);
        assert!(r_vti.validate_commit_line(&vs_stopi), "hvictl.VTI=1 时 VS 态读 stopi 必须放行");

        // P1-3: Zalasr SW.RL 缺失/截短/重复写、LW.AQ 重复读均拒绝。
        let sw_missing = parse_spike_commit_line("core   0: 3 0x80000008 (0x3a54202f)").unwrap();
        let sw_short = parse_spike_commit_line("core   0: 3 0x80000008 (0x3a54202f) mem 0x80001000 0x00").unwrap();
        let sw_dup = parse_spike_commit_line(
            "core   0: 3 0x80000008 (0x3a54202f) mem 0x80001000 0x00000000 mem 0x80001004 0x00000000",
        )
        .unwrap();
        let lw_dup =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x340422af) x5 0x0 mem 0x80001000 mem 0x80001004")
                .unwrap();
        assert_ne!(sw_missing.unparsed_commits, 0, "SW.RL 缺失写提交必须拒绝");
        assert_ne!(sw_short.unparsed_commits, 0, "SW.RL 1B 截短写必须拒绝");
        assert_ne!(sw_dup.unparsed_commits, 0, "SW.RL 重复写必须拒绝");
        assert_ne!(lw_dup.unparsed_commits, 0, "LW.AQ 重复读必须拒绝");

        // P2-1 & P2-2: jvt 规范名注册 + 低 6 位恒零 + misa.C=0 拒绝显式读 jvt。
        let mut r_jvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64ic_zcmt");
        r_jvt.apply_commits(&[SpikeCommit::XReg(8, 0x8000_0040)]);
        let wr_jvt = parse_spike_commit_line("core   0: 3 0x80000008 (0x01741073) c23_jvt 0x0000000080000040").unwrap();
        assert_eq!(wr_jvt.unparsed_commits, 0);
        assert!(r_jvt.validate_commit_line(&wr_jvt));
        r_jvt.apply_line_commits(&wr_jvt);
        assert_eq!(r_jvt.csrs.get("jvt").copied(), Some(0x8000_0040), "jvt 必须存入标准键名");
        let bad_jvt_lo =
            parse_spike_commit_line("core   0: 3 0x8000000c (0x01741073) c23_jvt 0x000000000000001f").unwrap();
        assert!(!r_jvt.validate_commit_line(&bad_jvt_lo), "jvt 低 6 位非零必须拒绝");
        r_jvt.apply_commits(&[SpikeCommit::Csr("misa".into(), 0x8000_0000_0000_0100)]); // C=0
        let rd_jvt = parse_spike_commit_line("core   0: 3 0x80000010 (0x017022f3) x5 0x80").unwrap();
        assert!(!r_jvt.validate_commit_line(&rd_jvt), "misa.C=0 关闭 Zca 后读 jvt 必须拒绝");

        // P2-3, P2-4, P2-5: CM.PUSH SP/地址校验、CM.JALT x1=pc+2 且无数据读、RV32E CM.MVSA01 拒绝 s2(x18)。
        let mut r_cmp = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32i_zce");
        r_cmp.apply_commits(&[SpikeCommit::XReg(2, 0x8000_1000)]);
        let bad_push_sp = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0xb852) x2 0x80001000 mem 0x80000ffc 0x00000001 mem 0x80000ffc 0x00000002",
        )
        .unwrap();
        assert!(!r_cmp.validate_commit_line(&bad_push_sp), "CM.PUSH SP 未减且重复写同址必须拒绝");
        let bad_jalt_val = parse_spike_commit_line("core   0: 3 0x80000000 (0xa082) x1 0x0 mem 0x80000040").unwrap();
        assert!(!r_cmp.validate_commit_line(&bad_jalt_val), "CM.JALT x1!=pc+2 或带数据读必须拒绝");
        let r_e = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32e_zcmp");
        let bad_mv_s2 = parse_spike_commit_line("core   0: 3 0x80000000 (0xad22) x18 0x1 x8 0x2").unwrap();
        assert!(!r_e.validate_commit_line(&bad_mv_s2), "RV32E CM.MVSA01 访问 s2(x18) 必须拒绝");

        // P2-6 & P2-7: C.LWSP rd=0 拒绝；无 Zcb/Zcmop 拒绝 C.SB / C.MOP.3。
        let r_gc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let bad_lwsp0 = parse_spike_commit_line("core   0: 3 0x80000000 (0x4002) x5 0x44 mem 0x80001000").unwrap();
        let bad_csb = parse_spike_commit_line("core   0: 3 0x80000002 (0x8808) mem 0x80001000 0xab").unwrap();
        let bad_cmop3 = parse_spike_commit_line("core   0: 3 0x80000004 (0x6181)").unwrap();
        assert!(!r_gc.validate_commit_line(&bad_lwsp0), "C.LWSP rd=0 必须拒绝");
        assert!(!r_gc.validate_commit_line(&bad_csb), "无 Zcb 时 C.SB 必须拒绝");
        assert!(!r_gc.validate_commit_line(&bad_cmop3), "无 Zcmop 时 C.MOP.3 必须拒绝");

        // P2-8, P2-9, P2-10: CSRRCI 凭空置 SE=1 拒绝、保留位 3 拒绝、父级 0 时读子级非零拒绝、senvcfg/henvcfg/hedelegh/Zfinx FCSR 门控。
        let r_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        let bad_clear_se =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x30c0f073) c780_mstateen0 0x8000000000000000").unwrap();
        let bad_rsv3 = parse_spike_commit_line("core   0: 3 0x80000004 (0x30c45073) c780_mstateen0 0x8").unwrap();
        let bad_rd_h = parse_spike_commit_line("core   0: 3 0x80000008 (0x60c022f3) x5 0x8000000000000000").unwrap();
        let bad_s_senvcfg = parse_spike_commit_line("core   0: 1 0x8000000c (0x10a022f3) x5 0x0").unwrap();
        assert!(!r_se.validate_commit_line(&bad_clear_se), "CSRRCI 清位凭空置 mstateen0.SE=1 必须拒绝");
        assert!(!r_se.validate_commit_line(&bad_rsv3), "mstateen0 保留位 3 置位必须拒绝");
        assert!(!r_se.validate_commit_line(&bad_rd_h), "mstateen0=0 时读 hstateen0 返回 SE=1 必须拒绝");
        assert!(!r_se.validate_commit_line(&bad_s_senvcfg), "mstateen0.HENVCFG=0 时 S 态读 senvcfg 必须拒绝");

        // P2-11 & P2-12: 无 Smaia/Ssaia 拒绝 midelegh/hidelegh/hieh/hiph；hvien 非零与 hvictl 写 0 伪造 VTI=1 拒绝。
        let r_32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch");
        for raw in [
            "core   0: 3 0x80000000 (0x313022f3) x5 0x0",
            "core   0: 3 0x80000004 (0x613022f3) x5 0x0",
            "core   0: 3 0x80000008 (0x614022f3) x5 0x0",
            "core   0: 3 0x8000000c (0x654022f3) x5 0x0",
        ] {
            let l = parse_spike_commit_line(raw).unwrap();
            assert!(!r_32.validate_commit_line(&l), "RV32 无 AIA 时必须拒绝 {raw}");
        }
        let r_aia = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smaia");
        let bad_hvien = parse_spike_commit_line("core   0: 3 0x80000000 (0x608022f3) x5 0x1").unwrap();
        let bad_hvictl =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x60905073) c1545_hvictl 0x40000000").unwrap();
        assert!(!r_aia.validate_commit_line(&bad_hvien), "hvien 非零必须拒绝");
        assert!(!r_aia.validate_commit_line(&bad_hvictl), "CSRRWI hvictl, 0 伪造 VTI=1 必须拒绝");

        // P2-13: 复位 vill=1 时 VSETVLI x0, x0, e8, m1 伪造 vtype=0 必须拒绝。
        let mut r_vr = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv_zvtfmm");
        r_vr.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let bad_vreset = parse_spike_commit_line(
            "core   0: 3 0x80000000 (0x00007057) c8_vstart 0x0 c3104_vl 0x0 c3105_vtype 0x0 c3107_mtype 0x0",
        )
        .unwrap();
        assert!(!r_vr.validate_commit_line(&bad_vreset), "复位 vill=1 时 VSETVLI x0,x0 伪造 vtype=0 必须拒绝");
    }

    #[test]
    fn r70_fixes_tinfo_priv113_114_rv32_parent_inval_zicfiss_zcmop_srmcfg_zfinx_zcb_zca_rv32e_zcmp_vals_zalasr_vset_traps_and_debug(
    ) {
        // P1-1: tinfo(0x7a4) 静默忽略写回合法放行，伪造 c1956_tinfo 提交拒绝。
        let r_gc = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc");
        let tinfo_ok = parse_spike_commit_line("core   0: 3 0x80000000 (0x7a40d2f3) x5 0x0100807c").unwrap();
        let tinfo_bad =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x7a40d2f3) x5 0x0100807c c1956_tinfo 0x1").unwrap();
        assert_eq!(tinfo_ok.unparsed_commits, 0);
        assert!(r_gc.validate_commit_line(&tinfo_ok), "tinfo 静默忽略写回必须放行");
        assert!(!r_gc.validate_commit_line(&tinfo_bad), "tinfo 伪造 CSR 提交必须拒绝");

        // P1-2: PRIV113=bit 56, PRIV114=bit 55。
        let mut r_p32 = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smstateen");
        r_p32.apply_commits(&[SpikeCommit::XReg(1, 0x0100_0000)]); // bit 24 of mstateen0h -> bit 56 (PRIV113)
        let wr_p113 =
            parse_spike_commit_line("core   0: 3 0x80000000 (0x31c09073) c796_mstateen0h 0x01000000").unwrap();
        assert!(r_p32.validate_commit_line(&wr_p113), "RV32 写 mstateen0h PRIV113(bit 56) 必须放行");
        r_p32.apply_line_commits(&wr_p113);
        let hs_hedelegh = parse_spike_commit_line("core   0: 1 0x80000004 (0x612022f3) x5 0x0").unwrap();
        assert!(r_p32.validate_commit_line(&hs_hedelegh), "PRIV113(bit 56)=1 时 HS 读 hedelegh 必须放行");

        // P1-3: RV32 父级 mstateen0 关闭又恢复后，hstateen0 保留底层位 1，csrsi 2 提交 1 合法放行。
        let mut r_sw = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32gch_smstateen");
        for raw in [
            "core   0: 3 0x80000000 (0x30c0d073) c780_mstateen0 0x1",
            "core   0: 3 0x80000004 (0x60c0d073) c1548_hstateen0 0x1",
            "core   0: 3 0x80000008 (0x30c05073) c780_mstateen0 0x0",
            "core   0: 3 0x8000000c (0x30c0d073) c780_mstateen0 0x1",
        ] {
            let l = parse_spike_commit_line(raw).unwrap();
            assert!(r_sw.validate_commit_line(&l));
            r_sw.apply_line_commits(&l);
        }
        let h_csrsi = parse_spike_commit_line("core   0: 3 0x80000010 (0x60c16073) c1548_hstateen0 0x1").unwrap();
        assert!(r_sw.validate_commit_line(&h_csrsi), "RV32 恢复 mstateen0=1 后 csrsi hstateen0 提交 1 必须放行");

        // P1-4: Zicfiss + Zca 隐式启用 Zcmop，合法放行 C.MOP.3。
        let r_fiss = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_zicfiss");
        let cmop3 = parse_spike_commit_line("core   0: 3 0x80000000 (0x6181)").unwrap();
        assert!(r_fiss.validate_commit_line(&cmop3), "rv64gc_zicfiss 隐式启用 Zcmop，C.MOP.3 必须放行");

        // P1-5 & P2-3: srmcfg 规范名注册 + Ssqosid/PRIV114/掩码 0x0fff_0fff 校验。
        let mut r_srm = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gc_ssqosid");
        let wr_srm = parse_spike_commit_line("core   0: 3 0x80000000 (0x1810d073) c385_srmcfg 0x1").unwrap();
        assert!(r_srm.validate_commit_line(&wr_srm));
        r_srm.apply_line_commits(&wr_srm);
        assert_eq!(r_srm.csrs.get("srmcfg").copied(), Some(1), "srmcfg 必须存入标准键名");
        let bad_srm_mask =
            parse_spike_commit_line("core   0: 3 0x80000004 (0x18109073) c385_srmcfg 0xffffffffffffffff").unwrap();
        assert!(!r_srm.validate_commit_line(&bad_srm_mask), "srmcfg 超出 0x0fff_0fff 掩码必须拒绝");
        let rd_srm_no_ext = parse_spike_commit_line("core   0: 3 0x80000000 (0x181022f3) x5 0x0").unwrap();
        assert!(!r_gc.validate_commit_line(&rd_srm_no_ext), "无 Ssqosid 时读 srmcfg 必须拒绝");

        // P2-1: Zfinx FADD.S 受 Smstateen.FCSR 门控（移入首个 FP 分支后生效）。
        let r_zfinx = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zfinx_smstateen");
        let s_fadd = parse_spike_commit_line("core   0: 1 0x80000000 (0x000002d3) x5 0x0").unwrap();
        assert!(!r_zfinx.validate_commit_line(&s_fadd), "Zfinx mstateen0.FCSR=0 时 S 态 FADD.S 必须拒绝");

        // P2-2, P2-4, P2-6, P2-7, P2-8: mstateen0 精确写回、scontext 门控、hvictl 读旧值、jvt 禁 alias 与写意图。
        let r_se = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gch_smstateen");
        let bad_m_drop = parse_spike_commit_line("core   0: 3 0x80000000 (0x30c0d073) c780_mstateen0 0x0").unwrap();
        assert!(!r_se.validate_commit_line(&bad_m_drop), "csrwi mstateen0, 1 丢弃提交为 0 必须拒绝");
        let s_scontext = parse_spike_commit_line("core   0: 1 0x80000004 (0x5a8022f3) x5 0x0").unwrap();
        assert!(!r_se.validate_commit_line(&s_scontext), "mstateen0.HCONTEXT=0 时 S 态读 scontext 必须拒绝");
        let mut r_jvt = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zcmt");
        let jvt_alias = parse_spike_commit_line("core   0: 3 0x80000000 (0x017fd073) c23_unknown-csr 0x1f").unwrap();
        let jvt_forged = parse_spike_commit_line("core   0: 3 0x80000000 (0x017fd073) c23_jvt 0x40").unwrap();
        assert!(!r_jvt.validate_commit_line(&jvt_alias), "直接写 jvt 不得接受 c23_unknown-csr");
        assert!(!r_jvt.validate_commit_line(&jvt_forged), "csrwi jvt, 31 伪造提交 64 必须拒绝");
        r_jvt.apply_commits(&[SpikeCommit::Csr("jvt".into(), 0)]);
        let jvt_bad_rd = parse_spike_commit_line("core   0: 3 0x80000004 (0x017022f3) x5 0x40").unwrap();
        assert!(!r_jvt.validate_commit_line(&jvt_bad_rd), "jvt 旧值为 0 时读回 64 必须拒绝");

        // P2-9, P2-10, P2-11, P2-16, P2-17: Zcb C.MUL 缺 M 拒、C.ADDI4SPN imm=0 拒、RV32E x16 拒、ECALL/DRET/dcsr 拒。
        let r_zcb_nom = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64i_zcb");
        let cmul = parse_spike_commit_line("core   0: 3 0x80000000 (0x9c41) x8 0x0").unwrap();
        let bad_spn0 = parse_spike_commit_line("core   0: 3 0x80000002 (0x0004) x9 0x0").unwrap();
        assert!(!r_zcb_nom.validate_commit_line(&cmul), "无 M/Zmmul 时 C.MUL 必须拒绝");
        assert!(!r_zcb_nom.validate_commit_line(&bad_spn0), "C.ADDI4SPN nzuimm=0 必须拒绝");
        let r_e = SpikeRollingState::new_with_isa(32, BTreeMap::new(), "rv32e_zce");
        let bad_x16 = parse_spike_commit_line("core   0: 3 0x80000000 (0x00100813) x16 0x1").unwrap();
        assert!(!r_e.validate_commit_line(&bad_x16), "RV32E 写 x16 必须拒绝");
        let fake_ecall = parse_spike_commit_line("core   0: 3 0x80000000 (0x00000073)").unwrap();
        let fake_dret = parse_spike_commit_line("core   0: 3 0x80000004 (0x7b200073)").unwrap();
        let fake_dcsr = parse_spike_commit_line("core   0: 3 0x80000008 (0x7b0022f3) x5 0x0").unwrap();
        assert!(!r_gc.validate_commit_line(&fake_ecall), "ECALL 冒充正常退休必须拒绝");
        assert!(!r_gc.validate_commit_line(&fake_dret), "普通模式 DRET 必须拒绝");
        assert!(!r_gc.validate_commit_line(&fake_dcsr), "普通模式读 dcsr 必须拒绝");

        // P2-15: 复位 vill 时 VSETIVLI 请求 vtype=0 省略 vtype 必须拒绝。
        let mut r_v = SpikeRollingState::new_with_isa(64, BTreeMap::new(), "rv64gcv");
        r_v.apply_commits(&[SpikeCommit::Csr("mstatus".into(), 0x0000_000a_0000_0200)]);
        let vset_omit_vt =
            parse_spike_commit_line("core   0: 3 0x80000000 (0xc0007057) c8_vstart 0x0 c3104_vl 0x0").unwrap();
        assert!(!r_v.validate_commit_line(&vset_omit_vt), "请求 vtype!=旧 vtype 时省略 vtype 提交必须拒绝");
    }
}
