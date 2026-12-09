//! 只恢复实际访存路径上的 PTE 地址；期望结果直接取样本，不重做模型裁决。
use super::*;
use isla_lib::executor::samples::{MemoryCell, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[derive(Clone, Debug, Deserialize)]
pub struct RiscvReplayConfig {
    pub regions: Vec<Region>,
    pub harness: Harness,
    #[serde(default)]
    pub pmp: Pmp,
    pub isa: PagingIsa,
    pub csr_init: Value,
    pub isla: Value,
    #[serde(default = "misaligned_enabled")]
    pub misaligned_access: bool,
}

fn misaligned_enabled() -> bool {
    true
}

#[derive(Clone, Debug, Deserialize)]
#[serde(default)]
pub struct Pmp {
    pub entries: usize,
    pub address_bits: u8,
    pub grain: u8,
}

impl Default for Pmp {
    fn default() -> Self {
        // 未声明 profile 时采用 XiangShan 与 Sail 都能表达的最小共同集：
        // Sail 的 16 项配置、香山可用的低 46 位地址编码以及 4 KiB 粒度。
        Self { entries: 16, address_bits: 46, grain: 10 }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct PmpEntry {
    pub address: u64,
    pub cfg: u8,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Region {
    pub base: u64,
    pub size: u64,
    pub kind: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Harness {
    pub reserved: [u64; 2],
    pub payload_addr: Option<u64>,
    #[serde(alias = "xs_leaf_ppn_bits")]
    pub leaf_ppn_bits: Option<u32>,
    pub vlen_bits: Option<u32>,
}

impl Harness {
    pub(super) fn validate_payload_addr(&self) -> Result<(), String> {
        if let Some(address) = self.payload_addr {
            let [code_start, code_end] = self.reserved;
            if address <= code_start || address >= code_end {
                return Err(format!(
                    "platform.harness.payload_addr {address:#x} 必须位于代码窗口 ({code_start:#x}, {code_end:#x}) 内"
                ));
            }
            if address % 4 != 0 {
                return Err(format!("platform.harness.payload_addr {address:#x} 必须按 4 字节对齐"));
            }
        }
        Ok(())
    }

    pub(crate) fn leaf_ppn_bits(&self) -> u32 {
        let width = self.leaf_ppn_bits.unwrap_or(36);
        assert!((1..=44).contains(&width), "平台叶 PPN 位宽必须在 1..=44");
        width
    }
}

#[derive(Clone, Debug, Deserialize)]
pub struct PagingIsa {
    pub svrsw60t59b: bool,
    pub standard_paging: bool,
    pub nonleaf_reserved: Option<bool>,
    pub svnapot: Option<PagingExtension>,
    pub svpbmt: Option<PagingExtension>,
    #[serde(default)]
    pub svadu: bool,
}

#[derive(Clone, Debug, Deserialize)]
pub struct PagingExtension {
    pub platform: bool,
    pub model: bool,
}

pub(crate) fn pte_ppn(pte: &RiscvPte) -> u64 {
    // 重放需要保留标准 PTE 的全部 44 个 PPN 位，包括超出 DUT 地址宽度的位。
    (pte.bits >> 10) & ((1 << 44) - 1)
}

impl PagingIsa {
    pub(crate) fn pte_kind(&self, pte: &RiscvPte, level: usize, menvcfg: u64) -> (bool, bool) {
        let nonleaf = !(pte.has_read() || pte.has_write() || pte.has_execute());
        let n = pte.bits >> 63 != 0;
        let pbmt = (pte.bits >> 61) & 3;
        let napot = self.standard_paging && self.svnapot.as_ref().map_or(true, |ext| ext.model && ext.platform);
        let pbmte = self.svpbmt.as_ref().is_some_and(|ext| ext.model && ext.platform) && menvcfg & (1 << 62) != 0;
        let invalid = !pte.is_valid()
            || (pte.has_write() && !pte.has_read())
            || pte.bits & (0x1f << 54) != 0
            || (!self.svrsw60t59b && pte.bits & (3 << 59) != 0)
            || (nonleaf && ((self.nonleaf_reserved.unwrap_or(self.standard_paging) && pte.bits & 0xd0 != 0) || n))
            || (pbmt != 0 && (!pbmte || nonleaf || pbmt == 3))
            || (n && (!napot || level != 0 || pte_ppn(pte) & 15 != 8));
        (invalid, nonleaf)
    }
}

impl RiscvReplayConfig {
    pub(crate) fn contains(&self, kind: &str, address: u64) -> bool {
        self.regions.iter().any(|region| {
            region.kind == kind
                && region.base <= address
                && u128::from(address) + 8 <= u128::from(region.base) + u128::from(region.size)
        })
    }

    fn ram(&self, address: u64) -> bool {
        (address.saturating_add(8) <= self.harness.reserved[0] || address >= self.harness.reserved[1])
            && self.contains("ram", address)
    }

    pub(crate) fn ram_range(&self, address: u64, bytes: u64) -> bool {
        let Some(end) = address.checked_add(bytes) else {
            return false;
        };
        (end <= self.harness.reserved[0] || address >= self.harness.reserved[1])
            && self.regions.iter().any(|region| {
                region.kind == "ram"
                    && region.base <= address
                    && u128::from(end) <= u128::from(region.base) + u128::from(region.size)
            })
    }
}

fn pmp_entries(pre: &BTreeMap<String, Value>, platform: &RiscvReplayConfig) -> Result<Vec<PmpEntry>, String> {
    // 为什么限制在 0..=64：RV64 特权规范只定义了 pmpcfg0..14（偶数）与 pmpaddr0..63 共 64 项 CSR。
    // 如果不限制：回放汇编会生成不存在的 pmpaddr/pmpcfg CSR 编号，导致汇编失败或访问越界。
    if platform.pmp.entries > 64 {
        return Err(
            "平台 PMP 条目数必须在 0..=64（原因：RV64 规范最多定义 64 项 PMP CSR，超出会生成非法 CSR 编码或越界）"
                .into(),
        );
    }
    // 为什么限制在 1..=54：RV64 物理地址最宽 56 位，pmpaddr 存放右移 2 位后的地址，可写位宽至多 54 位。
    // 如果不限制：0 位会使全部地址被截断为 0，超过 54 位会导致 1u64 << address_bits 掩码越界或与硬件 WARL 截断口径不一致。
    if platform.pmp.address_bits == 0 || platform.pmp.address_bits > 54 {
        return Err("平台 PMP 地址可写位宽必须在 1..=54（原因：RV64 物理地址右移 2 位后至多 54 位，非法值会导致位宽掩码越界或与硬件 WARL 截断不一致）".into());
    }
    // 为什么限制在 0..=53：PMP 粒度 G 决定低 G 位只读（NAPOT 为低 G-1 位恒 1），必须小于 54 位地址空间。
    // 如果不限制：超过 53 会在计算 (64 - grain) 移位掩码时下溢或把整条 pmpaddr 全部抹平，导致 PMP 区间判定失真。
    if platform.pmp.grain > 53 {
        return Err("平台 PMP 粒度必须在 0..=53（原因：粒度 G 不能超过 54 位 pmpaddr 空间，超出会导致掩码移位异常或区间判定失真）".into());
    }
    match (pre.get("pmpcfg_n"), pre.get("pmpaddr_n")) {
        (None, None) => {
            let mut entries = vec![PmpEntry { address: 0, cfg: 0 }; platform.pmp.entries];
            // 历史夹具没有 PMP 前态；保留原有全地址 RWX 前导写入。
            if let Some(first) = entries.first_mut() {
                *first = PmpEntry { address: u64::MAX, cfg: 0x1f };
            }
            Ok(entries)
        }
        (cfg, address) => {
            let cfg = cfg
                .map(|cfg| cfg["vector"].as_array().map(Vec::as_slice).ok_or("样本 PMP 配置必须为向量"))
                .transpose()?
                .unwrap_or(&[]);
            let address = address
                .map(|address| address["vector"].as_array().map(Vec::as_slice).ok_or("样本 PMP 地址必须为向量"))
                .transpose()?
                .unwrap_or(&[]);
            // E2 曾把 Sail 默认的 64 项全地址 RWX 寄存器整体写入样本。
            // 它等价于旧生成器注入的首项全地址 RWX，而不是显式 PMP 前态。
            if platform.pmp.entries != 0
                && cfg.len() == 64
                && address.len() == 64
                && cfg.iter().zip(address).all(|(cfg, address)| {
                    bits(&cfg["struct"]["bits"], 8) == Ok(0x1f) && bits(address, 64) == Ok(u64::MAX)
                })
            {
                let mut entries = vec![PmpEntry { address: 0, cfg: 0 }; platform.pmp.entries];
                entries[0] = PmpEntry { address: u64::MAX, cfg: 0x1f };
                return Ok(entries);
            }
            let mut entries = vec![PmpEntry { address: 0, cfg: 0 }; platform.pmp.entries];
            for index in 0..cfg.len().max(address.len()) {
                if index >= platform.pmp.entries {
                    continue;
                }
                let cfg = cfg.get(index).map(|cfg| bits(&cfg["struct"]["bits"], 8)).transpose()?.unwrap_or(0) as u8;
                let address = address.get(index).map(|address| bits(address, 64)).transpose()?.unwrap_or(0);
                entries[index] = PmpEntry { address, cfg };
            }
            Ok(entries)
        }
    }
}

fn pmp_read_address(entry: PmpEntry, address_bits: u8, grain: u8) -> u64 {
    let address = entry.address & ((1u64 << address_bits) - 1);
    if entry.cfg & 0x10 != 0 && grain >= 2 {
        address | u64::MAX >> (64 - (grain - 1))
    } else if entry.cfg & 0x10 == 0 && grain >= 1 {
        address & !(u64::MAX >> (64 - grain))
    } else {
        address
    }
}

fn pmp_range(entries: &[PmpEntry], index: usize, address_bits: u8, grain: u8) -> Option<(u128, u128)> {
    let entry = entries[index];
    let address = pmp_read_address(entry, address_bits, grain);
    match (entry.cfg >> 3) & 3 {
        0 => None,
        1 => {
            let previous = if index == 0 { 0 } else { pmp_read_address(entries[index - 1], address_bits, grain) };
            let begin = u128::from(previous) * 4;
            let end = u128::from(address) * 4;
            (begin < end).then_some((begin, end))
        }
        2 => Some((u128::from(address) * 4, u128::from(address) * 4 + 4)),
        3 => {
            let mask = address ^ address.wrapping_add(1);
            let begin = u128::from(address & !mask) * 4;
            Some((begin, begin + (u128::from(mask) + 1) * 4))
        }
        _ => unreachable!(),
    }
}

fn pmp_allows_s_access(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    bytes: u64,
    permission: u8,
) -> bool {
    for address in (start..start.saturating_add(bytes)).step_by(bytes as usize) {
        let address = u128::from(address);
        for index in 0..entries.len() {
            if let Some((begin, end)) = pmp_range(entries, index, address_bits, grain) {
                if address < end && address + u128::from(bytes) > begin {
                    if address < begin || address + u128::from(bytes) > end || entries[index].cfg & permission == 0 {
                        return false;
                    }
                    break;
                }
            }
            if index + 1 == entries.len() {
                return false;
            }
        }
    }
    true
}

fn pmp_allows_s_instruction_fetch(entries: &[PmpEntry], address_bits: u8, grain: u8, start: u64, end: u64) -> bool {
    pmp_allows_s_access(entries, address_bits, grain, start, end - start, 4)
}

fn pmp_allows_m_harness_fetch(entries: &[PmpEntry], address_bits: u8, grain: u8, start: u64, end: u64) -> bool {
    let start = u128::from(start);
    let end = u128::from(end);
    for index in 0..entries.len() {
        if let Some((begin, range_end)) = pmp_range(entries, index, address_bits, grain) {
            if start < range_end && end > begin {
                let cfg = entries[index].cfg;
                if cfg & 0x80 != 0 && (start < begin || end > range_end || cfg & 5 != 5) {
                    return false;
                }
                // 只有已锁定(L=1)且允许 R+X 的完整覆盖条目才能在 trap_handler 执行 pmp_clear 后继续遮挡后续条目；
                // 未锁定(L=0)条目会在 pmp_clear 写 0 时失效，必须继续检查其后可能暴露出来的 L=1 条目，避免锁死测试桩代码页。
                if cfg & 0x80 != 0 && start >= begin && end <= range_end {
                    return true;
                }
            }
        }
    }
    true
}

pub(super) fn bit_text(value: &Value, width: usize) -> Result<&str, String> {
    let text = value["bits"].as_str().ok_or("缺少具体位串")?;
    if text.len() != width || !text.bytes().all(|b| b == b'0' || b == b'1') {
        return Err(format!("要求 {width} 位具体位串"));
    }
    Ok(text)
}

pub(crate) fn bits(value: &Value, width: usize) -> Result<u64, String> {
    Ok(u64::from_str_radix(bit_text(value, width)?, 2).unwrap())
}

fn integer(value: &Value) -> Result<u64, String> {
    match value.as_str() {
        Some(text) if text.starts_with("0x") => u64::from_str_radix(&text[2..], 16).map_err(|e| e.to_string()),
        Some(text) => text.parse().map_err(|e: std::num::ParseIntError| e.to_string()),
        None => value.as_u64().ok_or_else(|| "要求无符号整数或整数字符串".into()),
    }
}

pub(crate) fn memory(cells: &[MemoryCell]) -> Result<BTreeMap<u64, Option<u8>>, String> {
    let mut memory = BTreeMap::new();
    for cell in cells {
        if cell.bytes != 1 || memory.insert(cell.address, cell.value).is_some() {
            return Err("只接受无重复地址的 samples v1 字节内存".into());
        }
    }
    Ok(memory)
}

pub(crate) fn read_word(memory: &BTreeMap<u64, Option<u8>>, address: u64) -> Result<u64, String> {
    let mut bytes = [0; 8];
    for (offset, byte) in bytes.iter_mut().enumerate() {
        *byte = memory
            .get(&(address + offset as u64))
            .copied()
            .flatten()
            .ok_or_else(|| format!("缺少已知的内存字节：{:#x}", address + offset as u64))?;
    }
    Ok(u64::from_le_bytes(bytes))
}

fn fill_access_slots(
    filled: &mut BTreeMap<u64, Option<u8>>,
    expected_memory: &mut BTreeMap<u64, Option<u8>>,
    address: u64,
    width: u64,
) -> Result<(), String> {
    let end = address.checked_add(width).ok_or("目标访存地址范围溢出")?;
    for slot in ((address & !7)..end).step_by(8) {
        for offset in 0..8 {
            let byte_address = slot + offset;
            if !(address..end).contains(&byte_address) {
                filled.entry(byte_address).or_insert(Some(0x5a));
                expected_memory.entry(byte_address).or_insert(Some(0x5a));
            }
        }
    }
    Ok(())
}

fn fill_touched_slots(filled: &mut BTreeMap<u64, Option<u8>>, expected_memory: &mut BTreeMap<u64, Option<u8>>) {
    let slots = filled.keys().chain(expected_memory.keys()).map(|address| address & !7).collect::<BTreeSet<_>>();
    for slot in slots {
        for offset in 0..8 {
            let address = slot + offset;
            filled.entry(address).or_insert(Some(0x5a));
            expected_memory.entry(address).or_insert(Some(0x5a));
        }
    }
}

fn access_details(access: Access, width: u64, unsigned: bool) -> Result<(u32, &'static str), String> {
    match (access, width, unsigned) {
        (Access::Load, 1, false) => Ok((0, "lb")),
        (Access::Load, 1, true) => Ok((4, "lbu")),
        (Access::Load, 2, false) => Ok((1, "lh")),
        (Access::Load, 2, true) => Ok((5, "lhu")),
        (Access::Load, 4, false) => Ok((2, "lw")),
        (Access::Load, 4, true) => Ok((6, "lwu")),
        (Access::Load, 8, false) => Ok((3, "ld")),
        (Access::Store, 1, false) => Ok((0, "sb")),
        (Access::Store, 2, false) => Ok((1, "sh")),
        (Access::Store, 4, false) => Ok((2, "sw")),
        (Access::Store, 8, false) => Ok((3, "sd")),
        (Access::Load, _, _) => Err("LOAD 仅支持 lb/lbu/lh/lhu/lw/lwu/ld".into()),
        (Access::Store, _, _) => Err("STORE 仅支持 sb/sh/sw/sd，且不允许无符号标记".into()),
        (Access::Vector, _, _) => unreachable!("向量指令没有标量访存编码"),
    }
}

pub(crate) fn instruction(sample: &Sample) -> Result<Instruction, String> {
    let (access, width, unsigned, offset, base, register) = if let Some(ctor) = sample.pre_registers.get("$instruction")
    {
        let access = match ctor["ctor"].as_str() {
            Some("LOAD") => Access::Load,
            Some("STORE") => Access::Store,
            _ => return Err("仅支持 LOAD/STORE 构造子".into()),
        };
        let prefix = match access {
            Access::Load => "tuple#%bv12_%bv5_%bv5_%bool_%i64",
            Access::Store => "tuple#%bv12_%bv5_%bv5_%i64",
            Access::Vector => unreachable!("向量指令应走向量解析"),
        };
        let fields = ctor["value"]["struct"].as_object().ok_or("指令构造子必须含结构体")?;
        let field = |index| fields.get(&format!("{prefix}{index}")).ok_or("指令构造子缺少字段");
        let width_index = if access == Access::Load { 4 } else { 3 };
        if fields.len() != width_index + 1 {
            return Err("指令构造子字段数不正确".into());
        }
        let width_field = field(width_index)?;
        // Sail 的 i64 值在历史样本中序列化为 {"i64":...}，全符号路径的
        // 具体化样本则保留为同宽位向量；两者都是指令构造子的规范表示。
        let width = match width_field.get("i64") {
            Some(value) if !value.is_null() => integer(value)?,
            _ => bits(width_field, 64)?,
        };
        let unsigned = if access == Access::Load {
            field(3)?["bool"].as_bool().ok_or("LOAD 的 is_unsigned 必须为布尔值")?
        } else {
            false
        };
        access_details(access, width, unsigned)?;
        let immediate = bits(field(0)?, 12)? as i16;
        let first = bits(field(1)?, 5)? as u8;
        let second = bits(field(2)?, 5)? as u8;
        (
            access,
            width,
            unsigned,
            (immediate << 4) >> 4,
            if access == Access::Load { first } else { second },
            if access == Access::Load { second } else { first },
        )
    } else {
        // 展示字符串是无构造子的历史协议；构造子损坏时绝不改用此来源。
        let text = sample.isa_state.get("$instruction").ok_or("缺少被测指令")?;
        let (mnemonic, operands) = text.split_once(char::is_whitespace).ok_or("缺少指令操作数")?;
        let (register, address) = operands.trim_start().split_once(',').ok_or("缺少操作数分隔符")?;
        let (access, width, unsigned) = match mnemonic {
            "lb" => (Access::Load, 1, false),
            "lbu" => (Access::Load, 1, true),
            "lh" => (Access::Load, 2, false),
            "lhu" => (Access::Load, 2, true),
            "lw" => (Access::Load, 4, false),
            "lwu" => (Access::Load, 4, true),
            "ld" => (Access::Load, 8, false),
            "sb" => (Access::Store, 1, false),
            "sh" => (Access::Store, 2, false),
            "sw" => (Access::Store, 4, false),
            "sd" => (Access::Store, 8, false),
            _ => return Err("仅支持 lb/lbu/lh/lhu/lw/lwu/ld/sb/sh/sw/sd 指令".into()),
        };
        let parse_register = |text: &str| -> Result<u8, String> {
            let number: u8 = text
                .strip_prefix('x')
                .ok_or("寄存器必须为 xN")?
                .parse()
                .map_err(|e: std::num::ParseIntError| e.to_string())?;
            if number > 31 {
                return Err("寄存器编号超界".into());
            }
            Ok(number)
        };
        let register = parse_register(register)?;
        let (immediate, base) = address.trim_start().split_once('(').ok_or("缺少基址寄存器")?;
        let base = parse_register(base.strip_suffix(')').ok_or("缺少右括号")?)?;
        let (negative, magnitude) = match immediate.strip_prefix('-') {
            Some(text) => (true, text),
            None => (false, immediate.strip_prefix('+').unwrap_or(immediate)),
        };
        let magnitude = integer(&Value::String(magnitude.into()))?;
        let offset = if negative { -i128::from(magnitude) } else { i128::from(magnitude) };
        if !(-2048..=2047).contains(&offset) {
            return Err("标量访存立即数超界".into());
        }
        (access, width, unsigned, offset as i16, base, register)
    };
    let (funct3, mnemonic) = access_details(access, width, unsigned)?;
    let imm = u32::from(offset as u16) & 4095;
    let word = (u32::from(base) << 15)
        | (funct3 << 12)
        | match access {
            Access::Load => (imm << 20) | (u32::from(register) << 7) | 3,
            Access::Store => ((imm >> 5) << 25) | (u32::from(register) << 20) | ((imm & 31) << 7) | 0x23,
            Access::Vector => unreachable!("向量指令应走向量解析"),
        };
    Ok(Instruction {
        access,
        width,
        unsigned,
        offset,
        base,
        register,
        word,
        assembly: format!("{mnemonic} x{register}, {offset}(x{base})"),
    })
}

fn register_value(values: &BTreeMap<String, Value>, index: u8) -> Result<u64, String> {
    if index == 0 {
        Ok(0)
    } else {
        bits(values.get(&format!("x{index}")).ok_or("缺少指令操作数寄存器")?, 64)
    }
}

impl Instruction {
    pub(crate) fn effective_address(&self, pre: &BTreeMap<String, Value>) -> Result<u64, String> {
        Ok(register_value(pre, self.base)?.wrapping_add_signed(i64::from(self.offset)))
    }
}

pub(crate) fn is_canonical(va: u64, va_bits: usize) -> bool {
    va == (((va << (64 - va_bits)) as i64) >> (64 - va_bits)) as u64
}

pub(crate) fn pte_address(table: u64, va: u64, level: usize) -> u64 {
    table + ((va >> (12 + 9 * level)) & 511) * 8
}

pub fn memory_cause(result: &Value) -> Option<u64> {
    match result["ctor"].as_str()? {
        "Retire_Success" if result["value"] == serde_json::json!({"unit":true}) => Some(0),
        "Memory_Exception" => {
            let exception = &result["value"]["struct"]["tuple#%bv64_%union zExceptionType1"];
            if exception["value"] != serde_json::json!({"unit":true}) {
                return None;
            }
            match exception["ctor"].as_str()? {
                "E_Load_Addr_Align" => Some(4),
                "E_Load_Access_Fault" => Some(5),
                "E_SAMO_Addr_Align" => Some(6),
                "E_SAMO_Access_Fault" => Some(7),
                "E_Load_Page_Fault" => Some(13),
                "E_SAMO_Page_Fault" => Some(15),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn prepare(
    sample: &Sample,
    platform: &Arc<RiscvReplayConfig>,
    mode: EntryMode,
) -> Result<LoweredCase, LowerError> {
    if sample.schema_version != 1 || sample.truncated {
        return Err("要求返回完整执行结果的 samples v1 样本".into());
    }
    let [code_start, code_end] = platform.harness.reserved;
    if code_end.saturating_sub(code_start) < 8
        || code_start % 4 != 0
        || code_end % 4 != 0
        || !platform.contains("ram", code_start)
        || !platform.contains("ram", code_end - 8)
    {
        return Err("平台代码窗口必须按 4 字节对齐且位于 DRAM".into());
    }
    platform.harness.validate_payload_addr()?;
    let leaf_ppn_bits = platform.harness.leaf_ppn_bits();
    let instruction = match vector::instruction(sample)? {
        Some(instruction) => instruction,
        None => instruction(sample)?,
    };
    let pre = &sample.pre_registers;
    let pmp_entries = pmp_entries(pre, platform)?;
    let mut registers = BTreeMap::new();
    for index in 1..32 {
        let key = format!("x{index}");
        if let Some(value) = pre.get(&key) {
            registers.insert(key, bits(value, 64)?);
        }
    }
    let satp = bits(pre.get("satp").ok_or("缺少 satp")?, 64)?;
    let levels = match satp >> 60 {
        0 => 0,
        8 => 3,
        9 => 4,
        mode => return Err(format!("不支持的 satp 模式：{mode}").into()),
    };
    let status = bits(&pre.get("mstatus").ok_or("缺少 mstatus")?["struct"]["bits"], 64)?;
    let current_privilege =
        pre.get("cur_privilege").ok_or("缺少当前特权级")?["enum"].as_str().ok_or("特权级必须为枚举")?;
    let current_privilege_bits = match current_privilege {
        "User" => 0,
        "Supervisor" => 1,
        "Machine" => 3,
        _ => return Err("仅支持 U/S/M 前态".into()),
    };
    if mode == EntryMode::S && current_privilege != "Supervisor" {
        return Err("真 S 态入口要求 Supervisor 前态".into());
    }
    if mode == EntryMode::S && status & (1 << 17) != 0 {
        return Err("真 S 态入口不支持 MPRV=1：mret 会清除 MPRV，无法等价回放".into());
    }
    let menvcfg = bits(&pre.get("menvcfg").ok_or("缺少 menvcfg")?["struct"]["bits"], 64)?;
    let effective_privilege_bits = if status & (1 << 17) != 0 { (status >> 11) & 3 } else { current_privilege_bits };
    let effective_privilege = match effective_privilege_bits {
        0 => "User",
        1 => "Supervisor",
        3 => "Machine",
        _ => return Err("MPRV 前态的 MPP 必须为 U/S/M".into()),
    };
    match (platform.csr_init.get("menvcfg_mask"), platform.csr_init.get("menvcfg_value")) {
        (Some(mask), Some(value)) if !mask.is_null() && !value.is_null() => {
            if menvcfg & integer(mask)? != integer(value)? {
                return Err("menvcfg 不满足配置约束".into());
            }
        }
        (None, None) => {
            if let Some(value) = platform.csr_init.get("menvcfg").filter(|value| !value.is_null()) {
                if menvcfg != integer(value)? {
                    return Err("menvcfg 与平台配置不一致".into());
                }
            }
        }
        (Some(mask), Some(value)) if mask.is_null() && value.is_null() => {
            if let Some(value) = platform.csr_init.get("menvcfg").filter(|value| !value.is_null()) {
                if menvcfg != integer(value)? {
                    return Err("menvcfg 与平台配置不一致".into());
                }
            }
        }
        _ => return Err("menvcfg_mask 与 menvcfg_value 必须成对且均为非空值".into()),
    }
    let physical_access = levels == 0 || effective_privilege == "Machine";
    if !physical_access {
        let tlb = pre.get("tlb").ok_or("缺少 TLB")?["vector"].as_array().ok_or("TLB 必须为向量")?;
        if tlb.iter().any(|entry| *entry != serde_json::json!({"ctor":"None<RTLB_Entry>","value":{"unit":true}})) {
            return Err("要求空 TLB".into());
        }
    }
    let scenario = match platform.isla.get("scenario") {
        Some(scenario) if scenario.is_object() => scenario,
        Some(_) => return Err("平台场景约束必须为对象".into()),
        None => &Value::Null,
    };
    if let Some(allowed) = scenario.get("privilege_domain") {
        if !allowed.as_array().ok_or("privilege_domain 必须为数组")?.contains(&Value::String(current_privilege.into()))
        {
            return Err("特权级不满足场景约束".into());
        }
    } else if let Some(required) = scenario.get("privilege") {
        if current_privilege != required.as_str().expect("平台特权级必须为字符串") {
            return Err("特权级不满足场景约束".into());
        }
    }
    for constraints in [&platform.csr_init, scenario] {
        if let Some(mask) = constraints.get("mstatus_mask") {
            if status & integer(mask)? != integer(&constraints["mstatus_value"])? {
                return Err("mstatus 不满足配置约束".into());
            }
        } else if let Some(value) = constraints.get("mstatus") {
            if status != integer(value)? {
                return Err("mstatus 不满足配置约束".into());
            }
        }
    }
    for (key, value) in [("satp_modes", satp >> 60), ("instructions", u64::from(instruction.word))] {
        if let Some(values) = scenario.get(key) {
            // `null` 与省略等价；其他显式指令列表必须是具体编码白名单。
            if key == "instructions" && values.is_null() {
                continue;
            }
            if !values
                .as_array()
                .ok_or("场景列表必须为数组")?
                .iter()
                .map(integer)
                .collect::<Result<Vec<_>, _>>()?
                .contains(&value)
            {
                return Err(format!("{key} 不满足场景约束").into());
            }
        }
    }
    if let Some(access) = scenario.get("access") {
        if *access != serde_json::to_value(instruction.access).unwrap() {
            return Err("指令不满足场景访问约束".into());
        }
    }
    let isla_cause = match sample.terminal {
        Terminal::Normal => memory_cause(&sample.result),
        Terminal::SailException { .. } => None,
        _ => return Err("要求返回完整执行结果的 samples v1 样本".into()),
    };
    let cause = match isla_cause {
        Some(cause) => cause,
        None if matches!(sample.terminal, Terminal::SailException { .. }) => 0,
        None => return Err("不支持此样本结果".into()),
    };
    if instruction.access == Access::Vector {
        if mode != EntryMode::Mprv
            || current_privilege != "Machine"
            || satp != 0
            || status & (1 << 17) != 0
            || !pmp_entries.is_empty()
        {
            return Err("向量样本回放要求 M 态、satp=0、MPRV=0 和零项 PMP".into());
        }
        if cause != 0 || !sample.pre_memory.is_empty() || !sample.post_memory.is_empty() {
            return Err("向量算术样本必须正常退休且无访存".into());
        }
        if status & (0b11 << 9) == 0 {
            return Err("预期正常退休的向量样本要求 mstatus.VS 非 Off".into());
        }
        let vector = vector::prestate(pre, platform.harness.vlen_bits)?;
        return Ok(LoweredCase {
            registers,
            memory_writes: Vec::new(),
            instruction_bytes: instruction.word.to_le_bytes().to_vec(),
            isla_cause,
            expected: ExpectedOutcome { cause, tval: 0, rd: None },
            sys: IsaSystemState::Riscv(RiscvSystemState {
                satp,
                status: status & !(1 << 3),
                menvcfg,
                pmp_entries,
                instruction,
                vector: Some(vector),
                pte_addresses: Vec::new(),
                pte_levels: Vec::new(),
                replay: Arc::clone(platform),
            }),
        });
    }
    let va = instruction.effective_address(pre)?;
    if instruction.access == Access::Store {
        register_value(pre, instruction.register)?;
    }
    for key in ["va", "va_values"] {
        if let Some(value) = scenario.get(key) {
            let values = match value.as_array() {
                Some(values) => values.clone(),
                None => vec![value.clone()],
            };
            if !values.iter().map(integer).collect::<Result<Vec<_>, _>>()?.contains(&va) {
                return Err("VA 不满足场景约束".into());
            }
        }
    }
    if let Some(domain) = scenario.get("va_domain") {
        let domain = domain.as_object().ok_or("VA 地址域必须为对象")?;
        if domain.keys().any(|key| !["base", "size", "mask", "value"].contains(&key.as_str()))
            || domain.contains_key("base") != domain.contains_key("size")
            || domain.contains_key("mask") != domain.contains_key("value")
        {
            return Err("VA 地址域字段不符".into());
        }
        if let Some(base) = domain.get("base") {
            let base = integer(base)?;
            let end = u128::from(base) + u128::from(integer(&domain["size"])?);
            if end > 1u128 << 64 || end <= u128::from(base) || va < base || u128::from(va) >= end {
                return Err("VA 超出场景地址域".into());
            }
        }
        if let Some(mask) = domain.get("mask") {
            let mask = integer(mask)?;
            let value = integer(&domain["value"])?;
            if value & !mask != 0 || va & mask != value {
                return Err("VA 不满足场景掩码".into());
            }
        }
    }
    let relevant_medeleg = if cause == 0 || current_privilege == "Machine" {
        0
    } else {
        (1 << cause) | if mode == EntryMode::S { 1 << 9 } else { 0 }
    };
    if relevant_medeleg != 0 {
        if integer(&platform.csr_init["medeleg"])? & relevant_medeleg != 0 {
            return Err("机器态出口要求平台相关 medeleg 位为 0".into());
        }
        if let Some(actual) = pre.get("medeleg") {
            if bits(actual, 64)? & relevant_medeleg != 0 {
                return Err("样本 medeleg 与机器态出口冲突".into());
            }
        }
    }
    let crosses_page = (va & 0xfff) + instruction.width > 4096;
    let second_page_va = va.wrapping_add(4096 - (va & 0xfff));
    if cause == 0 && va % instruction.width != 0 && !platform.misaligned_access {
        return Err("平台未启用非对齐访存，无法回放成功的非对齐样本".into());
    }
    let exception_tval = if cause == 0 {
        0
    } else {
        let tval = bits(&sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"], 64)?;
        if !matches!((instruction.access, cause), (Access::Load, 4 | 5 | 13) | (Access::Store, 6 | 7 | 15)) {
            return Err("不支持此访存异常类型".into());
        }
        if (va % instruction.width == 0 && tval != va)
            || (va % instruction.width != 0 && tval.wrapping_sub(va) >= instruction.width)
        {
            return Err("样本异常地址与有效地址不一致".into());
        }
        tval
    };
    if instruction.access == Access::Load && cause != 0 {
        register_value(pre, instruction.register)?;
    }
    let expected = ExpectedOutcome {
        cause,
        tval: exception_tval,
        rd: if instruction.access == Access::Load {
            Some(register_value(&sample.post_registers, instruction.register)?)
        } else {
            None
        },
    };
    let memory = memory(&sample.pre_memory)?;
    let post = self::memory(&sample.post_memory)?;
    if let Some(address) = memory.keys().chain(post.keys()).find(|address| !platform.contains("ram", *address & !7)) {
        return Err(LowerError::OutsideCommonRam(*address));
    }
    if memory.keys().ne(post.keys())
        || post.values().any(Option::is_none)
        || memory.keys().any(|address| !platform.ram(address & !7))
    {
        return Err("前后内存地址集合必须一致并避开代码窗口，后态必须已知".into());
    }
    if instruction.access != Access::Store && memory.values().any(Option::is_none) {
        return Err("只有 STORE 的写后字节可以省略前态值".into());
    }
    let mut filled = memory
        .iter()
        .map(|(address, value)| {
            (
                *address,
                Some(match value {
                    Some(value) => *value,
                    None => post[address].unwrap() ^ 255,
                }),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let mut expected_memory = post;
    let mut pte_addresses = Vec::new();
    let mut pte_levels = Vec::new();
    if physical_access && cause == 0 {
        let access_end = va.checked_add(instruction.width).ok_or("目标访存地址范围溢出")?;
        if !platform.ram_range(va, instruction.width) {
            return Err(LowerError::OutsideCommonRam(va));
        }
        if (va..access_end).any(|address| !memory.contains_key(&address)) {
            return Err("成功物理访存的目标访存字节足迹不完整".into());
        }
        fill_access_slots(&mut filled, &mut expected_memory, va, instruction.width)?;
    }
    let va_bits = 12 + 9 * levels;
    let root = (satp & ((1 << 44) - 1)) << 12;
    let fault_in_first_page = cause != 0 && crosses_page && expected.tval.wrapping_sub(va) < 4096 - (va & 0xfff);
    let page_vas = if physical_access {
        vec![]
    } else if crosses_page {
        vec![va, second_page_va]
    } else {
        vec![va]
    };
    for (page_index, path_va) in page_vas.into_iter().enumerate() {
        if !is_canonical(path_va, va_bits) {
            if cause != 0 && (expected.tval == path_va || (page_index == 0 && fault_in_first_page)) {
                break;
            }
            continue;
        }
        let access_bytes = if crosses_page && page_index == 0 {
            4096 - (va & 0xfff)
        } else if crosses_page {
            instruction.width - (4096 - (va & 0xfff))
        } else {
            instruction.width
        };
        let mut table = root;
        for level in (0..levels).rev() {
            let address = pte_address(table, path_va, level);
            if matches!(cause, 4 | 6) && (0..8).all(|i| !memory.contains_key(&(address + i))) {
                break;
            }
            if platform.contains("device", address & !7) {
                return Err(LowerError::OutsideCommonRam(address));
            }
            if (0..8).all(|i| !memory.contains_key(&(address + i)))
                && platform.contains("hole", address)
                && matches!(cause, 5 | 7)
            {
                break;
            }
            if !pmp_allows_s_access(&pmp_entries, platform.pmp.address_bits, platform.pmp.grain, address, 8, 1)
                && matches!(cause, 5 | 7)
            {
                break;
            }
            let pte = RiscvPte { bits: read_word(&memory, address)? };
            if !pte_addresses.contains(&address) {
                pte_addresses.push(address);
                pte_levels.push(level);
            }
            let (invalid, nonleaf) = platform.isa.pte_kind(&pte, level, menvcfg);
            let ppn = pte_ppn(&pte);
            if !platform.isa.standard_paging && nonleaf && pte.bits & 0xd0 != 0 {
                return Err("旧平台不接受指针 U/A/D 非零".into());
            }
            if !platform.isa.standard_paging && pte.is_valid() && ppn >= 1 << leaf_ppn_bits && matches!(cause, 13 | 15)
            {
                return Err("旧平台高 PPN 与页异常优先级尚未签收".into());
            }
            if !invalid && !nonleaf && ppn & ((1 << (9 * level)) - 1) == 0 && matches!(cause, 0 | 4 | 5 | 6 | 7) {
                let page_shift = 12 + 9 * level;
                let pa = if pte.bits >> 63 != 0 && level == 0 && ppn & 0xf == 8 {
                    ((ppn & !0xf) << 12) | (path_va & 0xffff)
                } else {
                    (ppn << 12) | (path_va & ((1u64 << page_shift) - 1))
                };
                if platform.contains("device", pa & !7) {
                    return Err(LowerError::OutsideCommonRam(pa));
                }
                if cause == 0 {
                    fill_access_slots(&mut filled, &mut expected_memory, pa, access_bytes)?;
                }
            }
            if invalid || !nonleaf || level == 0 {
                break;
            }
            table = ppn << 12;
        }
        if cause != 0 && (expected.tval == path_va || (page_index == 0 && fault_in_first_page)) {
            break;
        }
    }
    fill_touched_slots(&mut filled, &mut expected_memory);
    let addresses = filled.keys().map(|address| address & !7).collect::<BTreeSet<_>>();
    let mut writes = addresses
        .into_iter()
        .map(|address| {
            Ok(MemoryWrite {
                address,
                value: read_word(&filled, address)?,
                expected_value: read_word(&expected_memory, address)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    if mode == EntryMode::S && levels != 0 {
        // 对代码窗口建立恒等取指映射。Sv48 可以复用样本的高层指针。
        let code_page = code_start & !((1 << 30) - 1);
        if code_end - 1 - code_page >= 1 << 30 || code_end > 1 << (va_bits - 1) {
            return Err("S 态取指代码窗口必须位于同一个低地址 1 GiB 页内".into());
        }
        let mut table = root;
        for level in (2..levels).rev() {
            let address = pte_address(table, code_start, level);
            if !pmp_allows_s_access(&pmp_entries, platform.pmp.address_bits, platform.pmp.grain, address, 8, 1) {
                return Err("S 态取指页表未被 PMP 允许读取".into());
            }
            if level == 2 {
                if writes.iter().any(|word| word.address == address) {
                    return Err("S 态取指映射与样本或诱饵重叠".into());
                }
                let value = RiscvPte::new(code_page >> 12, 0xcb).bits;
                if !platform.ram(address) {
                    return Err("S 态取指页表不在 DRAM".into());
                }
                writes.push(MemoryWrite { address, value, expected_value: value });
            } else if let Some(word) = writes.iter().find(|word| word.address == address) {
                let pte = RiscvPte { bits: word.value };
                let (invalid, nonleaf) = platform.isa.pte_kind(&pte, level, menvcfg);
                if invalid || !nonleaf {
                    return Err("S 态取指路径与样本高层 PTE 冲突".into());
                }
                table = pte_ppn(&pte) << 12;
            } else {
                let page = platform
                    .regions
                    .iter()
                    .filter(|region| region.kind == "ram")
                    .flat_map(|region| {
                        let start = region.base.max(code_end).saturating_add(4095) & !0xfff;
                        (start..region.base.saturating_add(region.size)).step_by(4096)
                    })
                    .find(|page| {
                        *page != table
                            && platform.ram(*page)
                            && platform.ram(*page + 4088)
                            && !writes.iter().any(|word| word.address & !0xfff == *page)
                    })
                    .ok_or("没有空闲的取指页表页")?;
                let value = RiscvPte::new(page >> 12, 1).bits;
                if !platform.ram(address) {
                    return Err("S 态取指页表不在 DRAM".into());
                }
                writes.push(MemoryWrite { address, value, expected_value: value });
                table = page;
            }
        }
        writes.sort_by_key(|word| word.address);
    }
    // 为什么检查测试桩窗口的 PMP 权限：
    // - S 态入口需要在测试桩代码窗口取指，而 M 态入口虽然默认忽略普通 PMP，但一旦某条 PMP
    //   置了锁定位 L=1，就会对 M 态同样生效；且测试桩在配置完 pmpcfg 后还要取指并从同窗口
    //   .rodata 读取 initial_registers，因此覆盖测试桩窗口的 L=1 条目必须同时允许 R 与 X。
    // 如果不限制会有什么问题：
    // - 用例在执行到 payload_ins 之前就会在测试桩里触发 mcause=1（取指访问异常）或
    //   mcause=5（读 initial_registers 访问异常），在差分测试里制造大量假失败（native_missing / fail_mepc_trap）。
    if mode == EntryMode::S
        && !pmp_allows_s_instruction_fetch(
            &pmp_entries,
            platform.pmp.address_bits,
            platform.pmp.grain,
            code_start,
            code_end,
        )
    {
        return Err("S 态取指代码窗口未被 PMP 允许执行（原因：S 态回放需从测试桩窗口取指，否则在进入 payload 前即触发取指访问异常）".into());
    }
    if !pmp_allows_m_harness_fetch(&pmp_entries, platform.pmp.address_bits, platform.pmp.grain, code_start, code_end) {
        return Err("锁定(L=1)的 PMP 条目禁止 M 态测试桩取指或读初值表（原因：L=1 对 M 态同样生效，缺少 R/X 会在进入 payload 前锁死测试桩并制造假差分失败）".into());
    }
    // Sail-RISC-V 未建模 Smdbltrp/Ssdbltrp（mstatus.MDT=bit42、SDT=bit24 为保留位），
    // 回放时清除这两个位，避免香山/NEMU 将正常异常劫持为双异常而跳过 mcause/mepc 写入。
    const MSTATUS_UNMODELED_DBLTRP: u64 = (1 << 42) | (1 << 24);
    let status = match mode {
        EntryMode::S => {
            (status & !((3 << 11) | (1 << 3) | (1 << 17) | MSTATUS_UNMODELED_DBLTRP)) | (current_privilege_bits << 11)
        }
        EntryMode::Mprv if current_privilege != "Machine" => {
            (status & !((3 << 11) | (1 << 3) | (1 << 17) | MSTATUS_UNMODELED_DBLTRP))
                | (current_privilege_bits << 11)
                | (1 << 17)
        }
        EntryMode::Mprv => status & !((1 << 3) | MSTATUS_UNMODELED_DBLTRP),
    };
    Ok(LoweredCase {
        registers,
        memory_writes: writes,
        instruction_bytes: instruction.word.to_le_bytes().to_vec(),
        isla_cause,
        expected,
        sys: IsaSystemState::Riscv(RiscvSystemState {
            satp,
            status,
            menvcfg,
            pmp_entries,
            instruction,
            vector: None,
            pte_addresses,
            pte_levels,
            replay: Arc::clone(platform),
        }),
    })
}
