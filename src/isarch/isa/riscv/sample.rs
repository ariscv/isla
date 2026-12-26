//! 只恢复实际访存路径上的 PTE 地址；期望结果直接取样本，不重做模型裁决。
use super::super::Installation;
use super::*;
use isla_lib::executor::samples::{MemoryCell, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

#[cfg(test)]
#[test]
fn virtual_instruction_maps_to_exception_22() {
    let result = serde_json::json!({"ctor":"Virtual_Instruction","value":{"unit":true}});
    assert_eq!(decode_trap(&result, 64).unwrap(), Some((22, None)));
}

#[cfg(test)]
#[test]
fn rv32_trap_and_address_wrap() {
    use serde_json::json;
    let result = json!({"ctor":"Memory_Exception", "value":{"struct":{
        "tuple#%bv32_%union zExceptionType0":{"bits":"11111111111111111111111111111100"},
        "tuple#%bv32_%union zExceptionType1":{"ctor":"E_Load_Access_Fault","value":{"unit":true}}
    }}});
    assert_eq!(decode_trap(&result, 32).unwrap(), Some((5, Some(0xffff_fffc))));
    assert!(decode_trap(&result, 64).is_err());
    let pre = BTreeMap::from([("x1".into(), json!({"bits":"11111111111111111111111111111100"}))]);
    let access = scalar_access(&[0x03, 0xa1, 0x40, 0], &pre, 32).unwrap().unwrap();
    assert_eq!((access.va, access.width, access.store), (0, 4, false));
}

#[cfg(test)]
#[test]
fn leaf_translation_keeps_superpage_and_napot_offsets() {
    let superpage = RiscvPte::new(0x82400, 0xc3);
    assert_eq!(leaf_physical_address(&superpage, 0x2001_23fc, 1), Some(0x8241_23fc));
    assert_eq!(leaf_physical_address(&RiscvPte::new(0x82401, 0xc3), 0x2001_23fc, 1), None);
    let napot = RiscvPte { bits: RiscvPte::new(0x80208, 0xc3).bits | (1 << 63) };
    assert_eq!(leaf_physical_address(&napot, 0x2000_3004, 0), Some(0x8020_3004));
}

#[derive(Clone, Debug)]
pub struct RiscvReplayConfig {
    pub xlen: usize,
    pub regions: Vec<Region>,
    pub harness: Harness,
    pub pmp: Option<Pmp>,
    pub paging: Option<PagingIsa>,
    pub csr_init: Value,
    /// 平台允许测试桩按样本切换的 misa 位，零表示不可写。
    pub writable_misa_mask: u64,
    /// 陷入 M 态时由平台额外置位的 mstatus 位。
    pub m_trap_mstatus_set_mask: u64,
    /// 进入载荷前需清除的平台状态位。
    pub mstatus_clear_mask: u64,
    /// 平台没有可写 menvcfg，零值由复位提供。
    pub menvcfg_reset_zero: bool,
    pub misaligned_access: bool,
    /// 平台是否支持 Zifencei（允许 fence.i 序列化前导）。
    pub zifencei: bool,
    pub zmmul: bool,
}

#[derive(Clone, Debug)]
pub struct Pmp {
    /// Sail 数组槽数，由 sys_pmp_count 决定。
    pub entries: usize,
    /// 参与模型权限判断的前缀，其余可写硬件槽只能安装关闭状态。
    pub usable_entries: usize,
    pub strict: bool,
    pub(crate) mailbox: Option<replay::Mailbox>,
    pub address_bits: u8,
    pub grain: u8,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct PmpEntry {
    pub address: u64,
    pub cfg: u8,
}

#[derive(Clone, Debug)]
pub struct Region {
    pub base: u64,
    pub size: u64,
    pub attributes: pma::PmaAttributes,
    pub backing: Option<pma::PmaBacking>,
    pub forbidden: bool,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Harness {
    pub reserved: [u64; 2],
    pub payload_addr: Option<u64>,
    pub leaf_ppn_bits: Option<u32>,
    pub vlen_bits: Option<u32>,
    #[serde(default)]
    pub medeleg_mask: Option<u64>,
    #[serde(default)]
    pub mideleg_mask: Option<u64>,
    #[serde(default)]
    pub mie_mask: Option<u64>,
    #[serde(default)]
    pub cbo_flush_initial_memory: bool,
}

impl Harness {
    pub(crate) const DEFAULT_MEDELEG_MASK: u64 = 0xb1ff;
    pub(crate) const DEFAULT_MIDELEG_MASK: u64 = 0x222;
    pub(crate) const DEFAULT_MIE_MASK: u64 = 0xaaa;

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

    pub(crate) fn medeleg_mask(&self) -> u64 {
        self.medeleg_mask.unwrap_or(Self::DEFAULT_MEDELEG_MASK)
    }

    pub(crate) fn mideleg_mask(&self) -> u64 {
        self.mideleg_mask.unwrap_or(Self::DEFAULT_MIDELEG_MASK)
    }

    pub(crate) fn mie_mask(&self) -> u64 {
        self.mie_mask.unwrap_or(Self::DEFAULT_MIE_MASK)
    }
}

#[derive(Clone, Debug, Deserialize)]
pub struct PagingIsa {
    #[serde(default)]
    pub asid_bits: u8,
    #[serde(default)]
    pub sv48: bool,
    pub svrsw60t59b: PagingExtension,
    pub standard_paging: bool,
    pub nonleaf_reserved: Option<bool>,
    pub svnapot: Option<PagingExtension>,
    pub svpbmt: Option<PagingExtension>,
    #[serde(default)]
    pub svadu: bool,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(from = "PagingSetting")]
pub struct PagingExtension {
    pub platform: bool,
    pub model: bool,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum PagingSetting {
    Both(bool),
    Separate { platform: bool, model: bool },
}

impl From<PagingSetting> for PagingExtension {
    fn from(setting: PagingSetting) -> Self {
        match setting {
            PagingSetting::Both(enabled) => Self { platform: enabled, model: enabled },
            PagingSetting::Separate { platform, model } => Self { platform, model },
        }
    }
}

pub(crate) fn pte_ppn(pte: &RiscvPte) -> u64 {
    // 重放需要保留标准 PTE 的全部 44 个 PPN 位，包括超出 DUT 地址宽度的位。
    (pte.bits >> 10) & ((1 << 44) - 1)
}

impl PagingIsa {
    pub(crate) fn pte_kind(&self, pte: &RiscvPte, level: usize, menvcfg: u64) -> (bool, bool) {
        let (invalid, nonleaf) = self.pte_encoding(pte, level, menvcfg);
        let unsupported_napot =
            pte.bits >> 63 != 0 && self.svnapot.as_ref().is_some_and(|ext| !ext.model || !ext.platform);
        let unsupported_rsw60t59b =
            pte.bits & (3 << 59) != 0 && (!self.svrsw60t59b.model || !self.svrsw60t59b.platform);
        (invalid || unsupported_napot || unsupported_rsw60t59b, nonleaf)
    }

    // 先检查编码本身，再区分模型和平台能否解释合法的 NAPOT / Svrsw60t59b 项。
    fn pte_encoding(&self, pte: &RiscvPte, level: usize, menvcfg: u64) -> (bool, bool) {
        let nonleaf = !(pte.has_read() || pte.has_write() || pte.has_execute());
        let n = pte.bits >> 63 != 0;
        let pbmt = (pte.bits >> 61) & 3;
        let pbmte = self.svpbmt.as_ref().is_some_and(|ext| ext.model && ext.platform) && menvcfg & (1 << 62) != 0;
        let invalid = !pte.is_valid()
            || (pte.has_write() && !pte.has_read())
            || pte.bits & (0x1f << 54) != 0
            || (!self.svrsw60t59b.model && !self.svrsw60t59b.platform && pte.bits & (3 << 59) != 0)
            || (nonleaf && ((self.nonleaf_reserved.unwrap_or(self.standard_paging) && pte.bits & 0xd0 != 0) || n))
            || (pbmt != 0 && (!pbmte || nonleaf || pbmt == 3))
            || (n && (!self.standard_paging || level != 0 || pte_ppn(pte) & 15 != 8));
        (invalid, nonleaf)
    }
}

impl Region {
    pub(crate) fn is_ram(&self) -> bool {
        !self.forbidden && self.attributes.readable && self.attributes.writable && self.attributes.cacheable
    }
}

impl Installation for RiscvReplayConfig {
    fn slot_bytes(&self) -> u64 {
        8
    }
    fn fill_byte(&self) -> u8 {
        0x5a
    }
    fn initial_write_byte(&self, post_byte: u8) -> u8 {
        post_byte ^ 0xff
    }
    fn slot_allowed(&self, address: u64, _written: bool) -> bool {
        let base = address & !(self.slot_bytes() - 1);
        self.ram(base)
    }
    fn payload_allowed(&self, pc: u64, payload_len: u64) -> bool {
        pc.checked_add(payload_len)
            .and_then(|end| end.checked_add(256))
            .is_some_and(|limit| limit < self.harness.reserved[1])
            && self.region(pc, payload_len).is_some_and(|r| r.is_ram() && r.attributes.executable)
    }
}

impl RiscvReplayConfig {
    pub(crate) fn region(&self, address: u64, size: u64) -> Option<&Region> {
        self.regions.iter().find(|region| {
            region.base <= address
                && u128::from(address) + u128::from(size) <= u128::from(region.base) + u128::from(region.size)
        })
    }

    pub(crate) fn ram(&self, address: u64) -> bool {
        self.ram_range(address, 8)
    }

    pub(crate) fn ram_range(&self, address: u64, bytes: u64) -> bool {
        let Some(end) = address.checked_add(bytes) else { return false };
        (end <= self.harness.reserved[0] || address >= self.harness.reserved[1])
            && self.region(address, bytes).is_some_and(Region::is_ram)
    }
}

pub(super) fn pmp_entries(
    pre: &BTreeMap<String, Value>,
    pmp: Option<&Pmp>,
    xlen: usize,
) -> Result<Vec<PmpEntry>, String> {
    let Some(pmp) = pmp.filter(|pmp| pmp.entries != 0) else { return Ok(Vec::new()) };
    if pmp.entries > 64 || !(1..=54).contains(&pmp.address_bits) || pmp.grain > 53 {
        return Err("PMP 项数、地址位宽或粒度超出架构范围".into());
    }
    match (pre.get("pmpcfg_n"), pre.get("pmpaddr_n")) {
        (None, None) => Ok(Vec::new()),
        (None, _) | (_, None) => Err("样本必须同时提供 PMP 地址与配置".into()),
        (Some(cfg), Some(address)) => {
            let cfg = cfg["vector"].as_array().map(Vec::as_slice).ok_or("样本 PMP 配置必须为向量")?;
            let address = address["vector"].as_array().map(Vec::as_slice).ok_or("样本 PMP 地址必须为向量")?;
            if cfg.len() != address.len() || cfg.len() < pmp.entries || cfg.len() > 64 {
                return Err("样本的 PMP 地址与配置条目不完整".into());
            }
            let mut entries = Vec::with_capacity(pmp.usable_entries);
            for (index, (addr, config)) in address.iter().zip(cfg).enumerate() {
                let address = bits(addr, xlen)?;
                let cfg = bits(&config["struct"]["bits"], 8)? as u8;
                if index >= pmp.entries || pmp.strict && index >= pmp.usable_entries {
                    if address != 0 || cfg != 0 {
                        return Err(format!("未实现的 PMP 条目 {index} 必须为零"));
                    }
                    continue;
                }
                entries.push(PmpEntry { address, cfg });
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

pub(crate) fn pmp_allows_s_access(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    bytes: u64,
    permission: u8,
) -> bool {
    if entries.is_empty() {
        return false;
    }
    for address in (start..start.saturating_add(bytes)).step_by(bytes as usize) {
        let address = u128::from(address);
        for index in 0..entries.len() {
            if let Some((begin, end)) = pmp_range(entries, index, address_bits, grain) {
                if address < end && address + u128::from(bytes) > begin {
                    if address < begin
                        || address + u128::from(bytes) > end
                        || entries[index].cfg & permission != permission
                    {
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

pub(crate) fn pmp_allows_s_instruction_fetch(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    end: u64,
) -> bool {
    pmp_allows_s_access(entries, address_bits, grain, start, end - start, 4)
}

pub(crate) fn pmp_allows_m_instruction_fetch(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    end: u64,
) -> bool {
    pmp_allows_machine(entries, address_bits, grain, start, end, 4)
}

pub(crate) fn pmp_allows_machine(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    end: u64,
    permission: u8,
) -> bool {
    let (start, end) = (u128::from(start), u128::from(end));
    entries
        .iter()
        .enumerate()
        .find_map(|(index, entry)| {
            let (begin, limit) = pmp_range(entries, index, address_bits, grain)?;
            (start < limit && end > begin).then(|| {
                start >= begin && end <= limit && (entry.cfg & 0x80 == 0 || entry.cfg & permission == permission)
            })
        })
        .unwrap_or(true)
}

pub(crate) fn pmp_allows_m_harness_access(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    end: u64,
    required_perm: u8,
) -> bool {
    let start = u128::from(start);
    let end = u128::from(end);
    for index in 0..entries.len() {
        if let Some((begin, range_end)) = pmp_range(entries, index, address_bits, grain) {
            if start < range_end && end > begin {
                let cfg = entries[index].cfg;
                if cfg & 0x80 != 0 && (start < begin || end > range_end || cfg & required_perm != required_perm) {
                    return false;
                }
                // 只有已锁定(L=1)且满足所需权限的完整覆盖条目才能在 trap_handler 执行 pmp_clear 后继续遮挡后续条目；
                // 未锁定(L=0)条目会在 pmp_clear 写 0 时失效，必须继续检查其后可能暴露出来的 L=1 条目。
                if cfg & 0x80 != 0 && start >= begin && end <= range_end {
                    return true;
                }
            }
        }
    }
    true
}

/// 检查 M 态测试桩后态取证读是否被已锁定(L=1) PMP 条目阻止：
/// L=1 条目只需具备读权限（R=1，即 `cfg & 1 != 0`），不要求 W 或 X；未锁定条目 M 态默认放行。
pub(crate) fn pmp_allows_m_harness_read(
    entries: &[PmpEntry],
    address_bits: u8,
    grain: u8,
    start: u64,
    end: u64,
) -> bool {
    pmp_allows_m_harness_access(entries, address_bits, grain, start, end, 1)
}

pub(crate) fn bit_text(value: &Value, width: usize) -> Result<&str, String> {
    let text = value["bits"].as_str().ok_or("缺少具体位串")?;
    if text.len() != width || !text.bytes().all(|b| b == b'0' || b == b'1') {
        return Err(format!("要求 {width} 位具体位串"));
    }
    Ok(text)
}

pub(crate) fn bits(value: &Value, width: usize) -> Result<u64, String> {
    Ok(u64::from_str_radix(bit_text(value, width)?, 2).unwrap())
}

pub(crate) fn integer(value: &Value) -> Result<u64, String> {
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

fn fill_touched_slots(
    platform: &dyn Installation,
    filled: &mut BTreeMap<u64, Option<u8>>,
    expected_memory: &mut BTreeMap<u64, Option<u8>>,
) {
    let slots = filled
        .keys()
        .chain(expected_memory.keys())
        .map(|address| address & !(platform.slot_bytes() - 1))
        .collect::<BTreeSet<_>>();
    for slot in slots {
        for offset in 0..platform.slot_bytes() {
            let address = slot + offset;
            filled.entry(address).or_insert(Some(platform.fill_byte()));
            expected_memory.entry(address).or_insert(Some(platform.fill_byte()));
        }
    }
}

/// 标量数据访存证据只用于页表遍历与差分规则。
#[derive(Clone, Copy, Debug)]
pub(crate) struct ScalarAccess {
    pub va: u64,
    pub width: u64,
    pub store: bool,
}

pub(crate) fn instruction_csr(bytes: &[u8]) -> Option<(u16, bool)> {
    let [a, b, c, d] = *bytes else { return None };
    let word = u32::from_le_bytes([a, b, c, d]);
    let op = (word >> 12) & 7;
    if word & 127 != 0x73 || op == 0 || op == 4 {
        return None;
    }
    Some(((word >> 20) as u16, op & 3 == 1 || (word >> 15) & 31 != 0))
}

pub(crate) fn register_index(name: &str, prefix: &str) -> Option<u32> {
    name.strip_prefix(prefix)?.parse().ok().filter(|index| *index < 32)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum EncodingError {
    Missing,
    InvalidFormat(String),
    LengthTagMismatch,
}

impl std::fmt::Display for EncodingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Missing => f.write_str("缺少认证机器码 $encoding"),
            Self::InvalidFormat(msg) => f.write_str(msg),
            Self::LengthTagMismatch => f.write_str("$encoding 的指令长度标记不一致"),
        }
    }
}

impl From<EncodingError> for CaseGenerationError {
    fn from(error: EncodingError) -> Self {
        Self::from(error.to_string())
    }
}

pub(crate) fn instruction_encoding(sample: &Sample) -> Result<Vec<u8>, EncodingError> {
    let value = sample.pre_registers.get("$encoding").ok_or(EncodingError::Missing)?;
    let width =
        value["bits"].as_str().ok_or_else(|| EncodingError::InvalidFormat("$encoding 必须为位串".into()))?.len();
    let word = match width {
        16 | 32 => bits(value, width).map_err(EncodingError::InvalidFormat)? as u32,
        _ => return Err(EncodingError::InvalidFormat("$encoding 必须恰好为 16 或 32 位".into())),
    };
    if (word & 3 != 3) != (width == 16) || word & 31 == 31 {
        return Err(EncodingError::LengthTagMismatch);
    }
    Ok(word.to_le_bytes()[..width / 8].to_vec())
}

fn decode_scalar_access(bytes: &[u8], xlen: usize) -> Option<(u32, i64, u64, bool)> {
    match bytes {
        [lo, hi] => {
            let word = u32::from(u16::from_le_bytes([*lo, *hi]));
            let f = word >> 13;
            let quad = word & 3;
            if !matches!(quad, 0 | 2) || !matches!(f, 1 | 2 | 3 | 5 | 6 | 7) {
                return None;
            }
            let store = f >= 5;
            let width = if f & 3 == 2 || xlen == 32 && f & 3 == 3 { 4 } else { 8 };
            let offset = match (quad, store, width) {
                (0, _, 4) => ((word >> 7) & 0x38) | ((word >> 4) & 4) | ((word << 1) & 0x40),
                (0, _, _) => ((word >> 7) & 0x38) | ((word << 1) & 0xc0),
                (2, false, 4) => ((word >> 7) & 0x20) | ((word >> 2) & 0x1c) | ((word << 4) & 0xc0),
                (2, false, _) => ((word >> 7) & 0x20) | ((word >> 2) & 0x18) | ((word << 4) & 0x1c0),
                (2, true, 4) => ((word >> 7) & 0x3c) | ((word >> 1) & 0xc0),
                (2, true, _) => ((word >> 7) & 0x38) | ((word >> 1) & 0x1c0),
                _ => unreachable!(),
            };
            Some((if quad == 0 { 8 + ((word >> 7) & 7) } else { 2 }, i64::from(offset), width, store))
        }
        [a, b, c, d] => {
            let word = u32::from_le_bytes([*a, *b, *c, *d]);
            let opcode = word & 127;
            let f = (word >> 12) & 7;
            let store = match (opcode, f) {
                (0x03, 0..=6) | (0x07, 1..=3) => false,
                (0x23, 0..=3) | (0x27, 1..=3) => true,
                (0x2f, 2..=4) => word >> 27 != 2,
                _ => return None,
            };
            let offset = match opcode {
                0x2f => 0,
                0x23 | 0x27 => (((word & 0xfe00_0000) | ((word & 0xf80) << 13)) as i32) >> 20,
                _ => (word as i32) >> 20,
            };
            Some(((word >> 15) & 31, i64::from(offset), 1 << if opcode == 0x2f { f } else { f & 3 }, store))
        }
        _ => unreachable!("机器码宽度已经验证"),
    }
}

fn instruction_written_gpr_mask(bytes: &[u8], xlen: usize) -> u32 {
    match bytes {
        [a, b, c, d] => {
            let word = u32::from_le_bytes([*a, *b, *c, *d]);
            let opcode = word & 127;
            // S-type / FP-store / B-type / FENCE / FP-load 不写整数目标寄存器 x1..x31
            if matches!(opcode, 0x07 | 0x0f | 0x23 | 0x27 | 0x63) {
                return 0;
            }
            let rd = (word >> 7) & 31;
            if rd == 0 {
                0
            } else {
                1u32 << rd
            }
        }
        [lo, hi] => {
            let word = u16::from_le_bytes([*lo, *hi]);
            let quad = word & 3;
            let f = word >> 13;
            match (quad, f) {
                // C.ADDI4SPN / C.LW / C.LD (quad 0, f=0/2/3): rd' = x8..x15
                (0, 0 | 2 | 3) => 1u32 << (8 + ((word >> 2) & 7)),
                // C.SW / C.SD / C.FLW / C.FLD / C.FSW / C.FSD
                (0, _) => 0,
                // RV32: C.JAL writes x1; RV64: C.ADDIW writes rd = bits[11:7]
                (1, 1) => {
                    if xlen == 32 {
                        1u32 << 1
                    } else {
                        let rd = (word >> 7) & 31;
                        if rd == 0 {
                            0
                        } else {
                            1u32 << rd
                        }
                    }
                }
                // C.ADDI / C.ADDIW / C.LI / C.ADDI16SP / C.LUI: rd = bits[11:7]
                (1, 0 | 2 | 3) => {
                    let rd = (word >> 7) & 31;
                    if rd == 0 {
                        0
                    } else {
                        1u32 << rd
                    }
                }
                // C.SRLI/C.SRAI/C.ANDI/C.SUB/C.XOR/C.OR/C.AND/C.SUBW/C.ADDW: rd' = bits[9:7] + 8
                (1, 4) => 1u32 << (8 + ((word >> 7) & 7)),
                // C.J / C.BEQZ / C.BNEZ
                (1, _) => 0,
                // C.SLLI / C.LWSP / C.LDSP: rd = bits[11:7]
                (2, 0 | 2 | 3) => {
                    let rd = (word >> 7) & 31;
                    if rd == 0 {
                        0
                    } else {
                        1u32 << rd
                    }
                }
                // C.MV / C.ADD / C.JALR
                (2, 4) => {
                    let bit12 = (word >> 12) & 1;
                    let rs2 = (word >> 2) & 31;
                    let rd = (word >> 7) & 31;
                    if rs2 == 0 {
                        // C.JR (bit12=0) / C.EBREAK (rd=0) 不写 GPR；C.JALR (bit12=1, rd!=0) 写 x1
                        if bit12 == 1 && rd != 0 {
                            1u32 << 1
                        } else {
                            0
                        }
                    } else if rd == 0 {
                        0
                    } else {
                        1u32 << rd
                    }
                }
                // C.SWSP / C.SDSP / FP
                (2, _) => 0,
                _ => !1u32,
            }
        }
        _ => !1u32,
    }
}

pub(crate) fn is_scalar_access(bytes: &[u8], xlen: usize) -> bool {
    decode_scalar_access(bytes, xlen).is_some()
}

pub(crate) fn scalar_access(
    bytes: &[u8],
    pre: &BTreeMap<String, Value>,
    xlen: usize,
) -> Result<Option<ScalarAccess>, String> {
    let Some((base, offset, width, store)) = decode_scalar_access(bytes, xlen) else {
        return Ok(None);
    };
    let value =
        if base == 0 { 0 } else { bits(pre.get(&format!("x{base}")).ok_or("缺少访存基址寄存器")?, xlen)? };
    Ok(Some(ScalarAccess { va: value.wrapping_add_signed(offset) & (u64::MAX >> (64 - xlen)), width, store }))
}

pub(crate) fn is_canonical(va: u64, va_bits: usize) -> bool {
    va == (((va << (64 - va_bits)) as i64) >> (64 - va_bits)) as u64
}

pub(crate) fn leaf_physical_address(pte: &RiscvPte, va: u64, level: usize) -> Option<u64> {
    let ppn = pte_ppn(pte);
    let low_ppn_bits = (1 << (9 * level)) - 1;
    if ppn & low_ppn_bits != 0 {
        return None;
    }
    let offset_mask = if pte.bits >> 63 != 0 { 0xffff } else { (low_ppn_bits << 12) | 0xfff };
    Some(((ppn << 12) & !offset_mask) | (va & offset_mask))
}

impl ScalarAccess {
    pub(super) fn page_segments(self, paged: bool) -> impl Iterator<Item = (u64, u64)> {
        let first = if paged { self.width.min(4096 - (self.va & 0xfff)) } else { self.width };
        std::iter::once((self.va, first))
            .chain((first < self.width).then(|| (self.va.wrapping_add(first), self.width - first)))
    }
}

pub(crate) fn effective_data_privilege(privilege: Privilege, status: u64) -> Privilege {
    if status & (1 << 17) == 0 {
        return privilege;
    }
    match (status >> 11) & 3 {
        0 => Privilege::User,
        1 => Privilege::Supervisor,
        3 => Privilege::Machine,
        _ => panic!("mstatus.MPP 为保留值"),
    }
}

pub(crate) fn advance_xret_state(
    bytes: &[u8],
    privilege: Privilege,
    status: u64,
    has_u: bool,
) -> Result<(Privilege, u64), &'static str> {
    const MPRV: u64 = 1 << 17;
    if bytes == [0x73, 0, 0x20, 0x30] {
        let next_priv = match (status >> 11) & 3 {
            0 => Privilege::User,
            1 => Privilege::Supervisor,
            3 => Privilege::Machine,
            _ => return Err("mstatus.MPP 为保留值"),
        };
        let cleared_mpp = if has_u { 0 } else { 3 << 11 };
        let mut next_status = (status & !((3 << 11) | (1 << 3))) | cleared_mpp | ((status >> 4) & (1 << 3)) | (1 << 7);
        if next_priv != Privilege::Machine {
            next_status &= !MPRV;
        }
        Ok((next_priv, next_status))
    } else if bytes == [0x73, 0, 0x20, 0x10] {
        let next_priv = if (status >> 8) & 1 != 0 { Privilege::Supervisor } else { Privilege::User };
        let next_status = (status & !((1 << 8) | (1 << 1) | MPRV)) | ((status >> 4) & (1 << 1)) | (1 << 5);
        Ok((next_priv, next_status))
    } else {
        Ok((privilege, status))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ChainPrivState {
    pub privilege: Privilege,
    pub status: u64,
    has_u: bool,
    xlen: usize,
    mstatus_tainted: bool,
    sstatus_tainted: bool,
}

impl ChainPrivState {
    pub(crate) fn new(privilege: Privilege, status: u64, has_u: bool, xlen: usize) -> Self {
        Self { privilege, status, has_u, xlen, mstatus_tainted: false, sstatus_tainted: false }
    }

    pub(crate) fn check_step(&self, bytes: &[u8]) -> Result<(), CaseGenerationError> {
        let is_mret = bytes == [0x73, 0, 0x20, 0x30];
        let is_sret = bytes == [0x73, 0, 0x20, 0x10];
        let is_m_scalar = self.privilege == Privilege::Machine && is_scalar_access(bytes, self.xlen);
        if (self.mstatus_tainted && (is_mret || is_sret || is_m_scalar)) || (self.sstatus_tainted && is_sret) {
            return Err(CaseGenerationError::UnobservableState("mstatus".into()));
        }
        Ok(())
    }

    pub(crate) fn advance(&mut self, bytes: &[u8], advance_xret: bool) -> Result<(), CaseGenerationError> {
        match instruction_csr(bytes) {
            Some((0x300, true)) => self.mstatus_tainted = true,
            Some((0x100, true)) => self.sstatus_tainted = true,
            _ => (),
        }
        if advance_xret {
            (self.privilege, self.status) = advance_xret_state(bytes, self.privilege, self.status, self.has_u)?;
        }
        Ok(())
    }
}

pub(crate) fn pte_address(table: u64, va: u64, level: usize) -> u64 {
    table + ((va >> (12 + 9 * level)) & 511) * 8
}

pub(crate) fn privilege(value: &Value) -> Result<Privilege, String> {
    serde_json::from_value(value["enum"].clone()).map_err(|error| format!("样本特权级无效：{error}"))
}

fn exception_code(value: &Value) -> Result<u64, String> {
    match value["ctor"].as_str() {
        Some("E_Breakpoint") if matches!(value["value"]["enum"].as_str(), Some("Brk_Software" | "Brk_Hardware")) => {
            return Ok(3)
        }
        Some(_) if value["value"] == serde_json::json!({"unit":true}) => (),
        _ => return Err("Sail 异常构造子或参数无效".into()),
    }
    Ok(match value["ctor"].as_str().unwrap() {
        "E_Fetch_Addr_Align" => 0,
        "E_Fetch_Access_Fault" => 1,
        "E_Illegal_Instr" => 2,
        "E_Load_Addr_Align" => 4,
        "E_Load_Access_Fault" => 5,
        "E_SAMO_Addr_Align" => 6,
        "E_SAMO_Access_Fault" => 7,
        "E_U_EnvCall" => 8,
        "E_S_EnvCall" => 9,
        "E_VS_EnvCall" => 10,
        "E_M_EnvCall" => 11,
        "E_Fetch_Page_Fault" => 12,
        "E_Load_Page_Fault" => 13,
        "E_Reserved_14" => 14,
        "E_SAMO_Page_Fault" => 15,
        "E_Reserved_16" => 16,
        "E_Reserved_17" => 17,
        "E_Software_Check" => 18,
        "E_Reserved_19" => 19,
        "E_Fetch_GPage_Fault" => 20,
        "E_Load_GPage_Fault" => 21,
        "E_Virtual_Instr" => 22,
        "E_SAMO_GPage_Fault" => 23,
        other => return Err(format!("无法回放 Sail 异常 {other}")),
    })
}

pub(super) fn decode_trap(result: &Value, xlen: usize) -> Result<Option<(u64, Option<u64>)>, String> {
    let value = &result["value"];
    Ok(Some(match result["ctor"].as_str() {
        Some("Illegal_Instruction") if value == &serde_json::json!({"unit":true}) => (2, None),
        Some("Virtual_Instruction") if value == &serde_json::json!({"unit":true}) => (22, None),
        Some("Memory_Exception") => {
            let fields = &value["struct"];
            (
                exception_code(&fields[format!("tuple#%bv{xlen}_%union zExceptionType1")])?,
                Some(bits(&fields[format!("tuple#%bv{xlen}_%union zExceptionType0")], xlen)?),
            )
        }
        Some("Trap") => {
            let fields = &value["struct"];
            let prefix = format!("tuple#%enum zPrivilege_%union zctl_result_%bv{xlen}");
            privilege(&fields[format!("{prefix}0")])?;
            let ctl = &fields[format!("{prefix}1")];
            if ctl["ctor"] != "CTL_TRAP" {
                return Err("Trap 回放要求 CTL_TRAP".into());
            }
            bits(&fields[format!("{prefix}2")], xlen)?;
            let trap = &ctl["value"]["struct"];
            let cause = exception_code(&trap["trap"])?;
            let info = &trap["excinfo"];
            let tval = match info["ctor"].as_str() {
                Some("Some<b>" | "Some<bits>") => Some(bits(&info["value"], xlen)?),
                Some("None<b>" | "None<bits>") if info["value"] == serde_json::json!({"unit":true}) => Some(0),
                _ => return Err("Sail CTL_TRAP 的 excinfo 无效".into()),
            };
            (cause, tval)
        }
        _ => return Ok(None),
    }))
}

pub(super) fn hardware_exception(ctor: &str) -> bool {
    matches!(
        ctor,
        "Ext_CSR_Check_Failure"
            | "Ext_ControlAddr_Check_Failure"
            | "Ext_DataAddr_Check_Failure"
            | "Ext_XRET_Priv_Failure"
    )
}

pub(super) fn expected_outcome(sample: &Sample, xlen: usize) -> Result<ExpectedOutcome, CaseGenerationError> {
    for name in ["PC", "nextPC"] {
        if sample.checks.nondeterministic_registers.contains(name) {
            return Err(CaseGenerationError::UnobservableState(name.into()));
        }
    }
    // TLB 是 Sail 的内部翻译状态，保留在路径与链式连接中，不属于硬件寄存器观测集合。
    let mut checks = sample.checks.clone();
    checks.written_registers.remove("tlb");
    checks.preserved_registers.remove("tlb");
    checks.nondeterministic_registers.remove("tlb");
    match &sample.terminal {
        Terminal::SailException { throw_location } => {
            return Ok(ExpectedOutcome::UnmodeledSailException { location: throw_location.clone() });
        }
        Terminal::Normal => (),
        Terminal::ExecutionError { .. } => return Err("执行错误的路径不可回放".into()),
    }
    if let Some((cause, tval)) = decode_trap(&sample.result, xlen)? {
        if sample.checks.nondeterministic_registers.contains("cur_privilege") {
            return Err(CaseGenerationError::UnobservableState("cur_privilege".into()));
        }
        let source_privilege = if sample.checks.written_registers.contains("cur_privilege") {
            privilege(sample.post_registers.get("cur_privilege").ok_or("缺少陷入来源特权级")?)?
        } else {
            privilege(
                sample
                    .pre_registers
                    .get("cur_privilege")
                    .or_else(|| sample.post_registers.get("cur_privilege"))
                    .ok_or("缺少陷入来源特权级")?,
            )?
        };
        let mut partial_checks = checks;
        // execute 返回的是陷入请求。陷入后的状态栈及入口寄存器由硬件更新。
        for name in ["mstatus", "mepc", "mcause", "mtval", "sepc", "scause", "stval", "cur_privilege", "nextPC"] {
            partial_checks.written_registers.remove(name);
            partial_checks.preserved_registers.remove(name);
        }
        return Ok(ExpectedOutcome::SyncTrap { cause, tval, source_privilege, partial_checks });
    }
    let ctor = sample.result["ctor"].as_str().ok_or("缺少 Sail 结局构造子")?;
    match ctor {
        "Retire_Success" if sample.result["value"] == serde_json::json!({"unit":true}) => {
            if sample.checks.nondeterministic_registers.contains("cur_privilege") {
                return Err(CaseGenerationError::UnobservableState("cur_privilege".into()));
            }
            Ok(ExpectedOutcome::Retired {
                next_pc: bits(sample.post_registers.get("nextPC").ok_or("缺少退休落点")?, xlen)?,
                post_privilege: privilege(sample.post_registers.get("cur_privilege").ok_or("缺少退休特权级")?)?,
                checks,
            })
        }
        "Enter_Wait" if sample.result["value"]["enum"].is_string() => Ok(ExpectedOutcome::WaitForEvent),
        name if hardware_exception(name) && sample.result["value"] == serde_json::json!({"unit":true}) => {
            Ok(ExpectedOutcome::UnmodeledSailException { location: ctor.into() })
        }
        _ => Err(format!("无效的 Sail 结局 {ctor}").into()),
    }
}

pub(crate) const CSR_REGISTERS: &[(&str, u16)] = &[
    ("sstatus", 0x100),
    ("sie", 0x104),
    ("stvec", 0x105),
    ("scounteren", 0x106),
    ("senvcfg", 0x10a),
    ("sepc", 0x141),
    ("scause", 0x142),
    ("stval", 0x143),
    ("siselect", 0x150),
    ("satp", 0x180),
    ("mstatus", 0x300),
    ("misa", 0x301),
    ("medeleg", 0x302),
    ("mideleg", 0x303),
    ("mie", 0x304),
    ("mtvec", 0x305),
    ("mcounteren", 0x306),
    ("menvcfg", 0x30a),
    ("mcountinhibit", 0x320),
    ("mepc", 0x341),
    ("mcause", 0x342),
    ("mtval", 0x343),
    ("miselect", 0x350),
    ("tselect", 0x7a0),
];

pub(crate) fn csr_value(value: &Value) -> Result<u64, String> {
    let value = value.get("struct").map_or(value, |value| &value["bits"]);
    let width = value["bits"].as_str().ok_or("CSR 缺少具体位串")?.len();
    if width == 0 || width > 64 {
        return Err("CSR 位宽超出范围".into());
    }
    bits(value, width)
}

/// 这些寄存器决定测试桩特权级、取指、陷入路由或快照访存，单个见证不足以保证安全。
pub(crate) fn check_harness_controls(names: &BTreeSet<String>) -> Result<(), CaseGenerationError> {
    for name in [
        "mstatus",
        "sstatus",
        "misa",
        "mie",
        "sie",
        "medeleg",
        "mideleg",
        "mtvec",
        "stvec",
        "mepc",
        "sepc",
        "mscratch",
        "sscratch",
        "satp",
        "menvcfg",
        "pmpcfg_n",
        "pmpaddr_n",
    ] {
        if names.contains(name) {
            return Err(CaseGenerationError::UnobservableState(name.into()));
        }
    }
    Ok(())
}

pub(super) fn generate_case(
    sample: &Sample,
    platform: &Arc<RiscvReplayConfig>,
    preflight: bool,
) -> Result<GeneratedCase, CaseGenerationError> {
    if sample.schema_version != 1 || sample.truncated {
        return Err("要求返回完整执行结果的 samples v1 样本".into());
    }
    if !sample.pre_tags.is_empty() || !sample.post_tags.is_empty() {
        return Err(CaseGenerationError::UnobservableState("内存标签".into()));
    }
    let pre = &sample.pre_registers;
    let instruction_bytes = instruction_encoding(sample)?;
    let xlen = platform.xlen;
    let required = |name: &str| pre.get(name).ok_or_else(|| format!("缺少入口寄存器 {name}"));
    let pc = bits(required("PC")?, xlen)?;
    if platform.harness.payload_addr.is_some_and(|address| pc != address)
        || bits(required("nextPC")?, xlen)? != pc.wrapping_add(instruction_bytes.len() as u64)
    {
        return Err("样本的 PC/nextPC 与载荷地址或宽度不一致".into());
    }
    platform.harness.validate_payload_addr()?;
    let [start, end] = platform.harness.reserved;
    if end <= start
        || start % 4 != 0
        || end % 4 != 0
        || !platform.region(start, end - start).is_some_and(|r| r.is_ram() && r.attributes.executable)
    {
        return Err("测试桩窗口必须位于可执行 RAM 中并按 4 字节对齐".into());
    }
    let expected = expected_outcome(sample, xlen)?;
    if expected.checks().is_none() {
        // 未建模异常等结局不会将检查集合传入测试桩。
        check_harness_controls(&sample.checks.nondeterministic_registers)?;
    }
    let privilege = privilege(required("cur_privilege")?)?;
    let reservation_valid = pre
        .get("reservation_valid")
        .map(|value| value.get("bool").and_then(Value::as_bool).ok_or("reservation_valid 必须为布尔值"))
        .transpose()?;
    let satp = pre.get("satp").map(|v| bits(v, xlen)).transpose()?.unwrap_or(0);
    let status = csr_value(required("mstatus")?)?;
    let menvcfg = pre.get("menvcfg").map(csr_value).transpose()?.unwrap_or(0);
    let pmp_entries = pmp_entries(pre, platform.pmp.as_ref(), xlen)?;
    replay::validate_state(platform, satp, status, &pmp_entries)?;
    for (name, actual) in [("mstatus", status), ("menvcfg", menvcfg)] {
        if let Some(mask) = platform.csr_init.get(format!("{name}_mask")) {
            if actual & integer(mask)? != integer(&platform.csr_init[format!("{name}_value")])? {
                return Err(format!("{name} 不满足配置约束").into());
            }
        } else if let Some(value) = platform.csr_init.get(name) {
            if actual != integer(value)? {
                return Err(format!("{name} 与配置不一致").into());
            }
        }
    }

    let mut registers = BTreeMap::new();
    let mut floating = BTreeMap::new();
    for index in 0..32 {
        let f = format!("f{index}");
        let x = format!("x{index}");
        if let Some(value) = pre.get(&f) {
            floating.insert(f, bits(value, 64)?);
        }
        if index != 0 {
            registers.insert(x.clone(), pre.get(&x).map(|value| bits(value, xlen)).transpose()?.unwrap_or(0));
        }
    }
    if let Some(value) = pre.get("fcsr") {
        floating.insert("fcsr".into(), csr_value(value)? & 0xff);
    }
    let mut csrs = BTreeMap::new();
    for &(name, _) in CSR_REGISTERS {
        if let Some(value) = pre.get(name) {
            csrs.insert(name.into(), csr_value(value)?);
        }
    }
    for slot in 0..4 {
        for prefix in ["tdata1", "tdata2"] {
            let name = format!("{prefix}_{slot}");
            if let Some(value) = pre.get(&name) {
                csrs.insert(name, csr_value(value)?);
            }
        }
    }

    let chained_suffix: Vec<Vec<u8>> = if let Some(shadow) = &sample.shadow {
        if shadow.is_chained() {
            if !cfg!(feature = "fuzz-shadow")
                || !shadow.prelude.is_empty()
                || !(1..=5).contains(&shadow.chained_suffix.len())
                || !shadow.main_certified
                || !shadow.chain_certified
                || (!preflight && !shadow.chain_is_certified())
                || super::fuzz_support::chain_start_pc(sample, xlen).is_none()
                || !shadow
                    .chained_suffix
                    .iter()
                    .all(|bytes| super::fuzz_support::shadow_encoding_allowed(sample, bytes, xlen, Some(platform)))
            {
                return Err("链式序列缺少独立证明、混入屏障或编码不合法".into());
            }
            shadow.chained_suffix.clone()
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };
    let all_chain_insns =
        || std::iter::once(instruction_bytes.as_slice()).chain(chained_suffix.iter().map(Vec::as_slice));
    let uses_vector = all_chain_insns().any(super::vector::uses_vector);
    let requires_vector_configuration = all_chain_insns().any(super::vector::requires_vector_configuration);
    if uses_vector && status & (3 << 9) == 0 && matches!(expected, ExpectedOutcome::Retired { .. }) {
        return Err("预期正常退休的向量样本要求 mstatus.VS 非 Off".into());
    }
    let vector = if requires_vector_configuration {
        let vector = vector::prestate(pre)?;
        let allow_vill = matches!(expected, ExpectedOutcome::SyncTrap { .. });
        if !(vector::has_valid_state(&vector) || allow_vill && vector::is_valid_vill_state(&vector)) {
            return Err(CaseGenerationError::UnobservableState("有效向量配置".into()));
        }
        Some(vector)
    } else {
        None
    };
    let scalar_access = scalar_access(&instruction_bytes, pre, xlen)?;
    let any_scalar_access = all_chain_insns().any(|bytes| is_scalar_access(bytes, xlen));
    let mut post = memory(&sample.post_memory)?;
    let mut before = memory(&sample.pre_memory)?;
    if before.keys().ne(post.keys()) || post.values().any(Option::is_none) {
        return Err("前后内存地址集合必须相同且后态字节必须已知".into());
    }
    let reads_atomic_memory = all_chain_insns().any(|b| matches!(b, [a, _, _, d] if a & 127 == 0x2f && d >> 3 != 3));
    for (address, byte) in &mut before {
        let written = sample.checks.written_memory.contains(address) || (*byte != post[address]);
        let allowed = platform.slot_allowed(*address, written);
        if !allowed {
            return Err(CaseGenerationError::OutsideCommonRam(*address));
        }
        if byte.is_none() {
            if reads_atomic_memory {
                return Err("原子读改写缺少已读取的内存前态".into());
            }
            if !sample.checks.written_memory.contains(address) {
                return Err("没有已提交写入证据的内存字节缺少前态".into());
            }
            *byte = Some(platform.initial_write_byte(post[address].unwrap()));
        }
    }
    let pages = if xlen == 32 {
        if satp != 0 {
            return Err(CaseGenerationError::UnobservableState("RV32 分页".into()));
        }
        Vec::new()
    } else {
        coverage::walked_ptes(sample, Some(platform), scalar_access)?
    };
    // 即使模型翻译后发生访问异常，另一侧也会因 N 位提前发生页异常；Svrsw60t59b 在叶/非叶 PTE 上均会导致两侧分歧。
    if let Some(paging) = platform.paging.as_ref() {
        if paging.svnapot.as_ref().is_some_and(|ext| ext.model != ext.platform)
            && pages.iter().any(|entry| {
                entry.value >> 63 != 0
                    && paging.pte_encoding(&RiscvPte { bits: entry.value }, entry.level, menvcfg) == (false, false)
            })
        {
            return Err(CaseGenerationError::UnobservableState("Svnapot".into()));
        }
        if paging.svrsw60t59b.model != paging.svrsw60t59b.platform
            && pages.iter().any(|entry| entry.value & (3 << 59) != 0)
        {
            return Err(CaseGenerationError::UnobservableState("Svrsw60t59b".into()));
        }
    }
    let mut seen = BTreeSet::new();
    let (pte_addresses, pte_levels): (Vec<u64>, Vec<usize>) =
        pages.iter().filter(|entry| seen.insert(entry.address)).map(|entry| (entry.address, entry.level)).unzip();
    let has_u = csrs.get("misa").is_none_or(|misa| misa & super::fuzz_support::misa_extension(b'U') != 0);
    let retired = matches!(expected, ExpectedOutcome::Retired { .. });
    let validate_static_access = |access: ScalarAccess,
                                  atomic: Option<u8>,
                                  eff_priv: Privilege,
                                  paged: bool,
                                  step_retired: bool|
     -> Result<(), CaseGenerationError> {
        let misaligned = access.va % access.width != 0;
        if step_retired {
            for (va, width) in access.page_segments(paged) {
                let pa = if paged {
                    let leaf = pages.iter().rev().find(|entry| {
                        let pte = RiscvPte { bits: entry.value };
                        let Some(paging) = platform.paging.as_ref() else { return false };
                        if paging.pte_kind(&pte, entry.level, menvcfg) != (false, false) {
                            return false;
                        }
                        let mask = !((1u64 << (12 + 9 * entry.level)) - 1);
                        (entry.page_va & mask) == (va & mask)
                    });
                    let translated = leaf.and_then(|leaf| {
                        let pte = RiscvPte { bits: leaf.value };
                        leaf_physical_address(&pte, va, leaf.level)
                    });
                    match translated {
                        Some(pa) => pa,
                        None => return Err("成功分页访存缺少有效叶 PTE".into()),
                    }
                } else {
                    va
                };
                let region = platform.region(pa, width);
                if !platform.ram_range(pa, width) {
                    return Err(CaseGenerationError::OutsideCommonRam(pa));
                }
                // 固定输入若预期成功，真实 PMP 必须允许数据访问。异常见证保留原来的拒绝结果。
                if let Some(p) = platform.pmp.as_ref().filter(|p| p.entries != 0) {
                    let perm = if access.store { 2 } else { 1 };
                    let allowed = if eff_priv == Privilege::Machine {
                        pmp_allows_machine(&pmp_entries, p.address_bits, p.grain, pa, pa + width, perm)
                    } else {
                        !pmp_entries.is_empty()
                            && pmp_allows_s_access(&pmp_entries, p.address_bits, p.grain, pa, width, perm)
                    };
                    if !allowed {
                        return Err("PMP 阻止应当成功的数据访问".into());
                    }
                }
                let attributes = &region.expect("共同 RAM 必须具备 PMA 区域").attributes;
                if misaligned
                    && (!platform.misaligned_access || attributes.misaligned_fault != pma::PmaMisalignedFault::NoFault)
                {
                    return Err(CaseGenerationError::UnobservableState("PMA 非对齐访存能力".into()));
                }
                if let Some(operation) = atomic {
                    if misaligned || !attributes.supports_amo(operation, access.width) {
                        return Err(CaseGenerationError::UnobservableState("PMA 原子能力".into()));
                    }
                }
                // 无激活保留集的独立 SC 不会向内存写入，仅需验证地址与原子 PMA/PMP 权限。
                let sc_without_reservation = atomic == Some(3)
                    && reservation_valid == Some(false)
                    && chained_suffix.is_empty()
                    && sample.checks.written_memory.is_empty();
                if !sc_without_reservation && (pa..pa + width).any(|address| !before.contains_key(&address)) {
                    return Err(format!("成功访存缺少内存足迹：{pa:#x}").into());
                }
            }
        }
        Ok(())
    };

    // 校验整条指令链的标量访存：主指令与未受 RAW 依赖的后缀指令按精确 VA 校验；
    // 受前序指令改写基址的后缀指令按物理数据足迹补齐非对齐、AMO 与足迹校验。
    let pte_byte_slots: BTreeSet<u64> = pte_addresses.iter().map(|addr| addr & !7).collect();
    let data_runs = || -> Vec<(u64, u64)> {
        let mut runs: Vec<(u64, u64)> = Vec::new();
        for &addr in before.keys() {
            if pte_byte_slots.contains(&(addr & !7)) {
                continue;
            }
            if let Some((_, end)) = runs.last_mut().filter(|(_, end)| *end == addr) {
                *end = addr + 1;
            } else {
                runs.push((addr, addr + 1));
            }
        }
        runs
    };
    let mut clobbered_gprs: u32 = 0;
    let mut step_state = ChainPrivState::new(privilege, status, has_u, xlen);
    let chain_len = 1 + chained_suffix.len();
    for (idx, insn) in all_chain_insns().enumerate() {
        let step_retired = retired || idx + 1 < chain_len;
        step_state.check_step(insn)?;
        let eff_priv = effective_data_privilege(step_state.privilege, step_state.status);
        let step_paged = satp >> 60 != 0 && eff_priv != Privilege::Machine;
        let atomic = match insn {
            [a, _, _, d] if a & 127 == 0x2f => Some(d >> 3),
            _ => None,
        };
        if let Some((base, offset, width, store)) = decode_scalar_access(insn, xlen) {
            if idx == 0 {
                validate_static_access(
                    scalar_access.expect("主指令已解析标量访存"),
                    atomic,
                    eff_priv,
                    step_paged,
                    step_retired,
                )?;
            } else if base == 0 || (clobbered_gprs & (1u32 << base)) == 0 {
                let value = if base == 0 {
                    0
                } else {
                    bits(pre.get(&format!("x{base}")).ok_or("缺少访存基址寄存器")?, xlen)?
                };
                let access =
                    ScalarAccess { va: value.wrapping_add_signed(offset) & (u64::MAX >> (64 - xlen)), width, store };
                validate_static_access(access, atomic, eff_priv, step_paged, step_retired)?;
            } else if step_retired {
                let runs = data_runs();
                if runs.is_empty() {
                    return Err("成功访存缺少内存足迹：链式后缀访存无物理内存足迹".into());
                }
                let mut matched_amo_region = false;
                for &(start, end) in &runs {
                    let run_len = end - start;
                    let check_len = run_len.min(width);
                    let Some(region) = platform.region(start, check_len) else {
                        return Err(CaseGenerationError::OutsideCommonRam(start));
                    };
                    let misaligned = start % width != 0;
                    if misaligned
                        && (!platform.misaligned_access
                            || region.attributes.misaligned_fault != pma::PmaMisalignedFault::NoFault)
                    {
                        return Err(CaseGenerationError::UnobservableState("PMA 非对齐访存能力".into()));
                    }
                    if let Some(operation) = atomic {
                        if !misaligned && run_len >= width && region.attributes.supports_amo(operation, width) {
                            matched_amo_region = true;
                        }
                    }
                }
                if atomic.is_some() && !matched_amo_region {
                    return Err(CaseGenerationError::UnobservableState("PMA 原子能力".into()));
                }
            }
        }
        clobbered_gprs |= instruction_written_gpr_mask(insn, xlen);
        step_state.advance(insn, idx + 1 < chain_len)?;
    }

    fill_touched_slots(platform.as_ref(), &mut before, &mut post);
    let addresses: BTreeSet<_> = before.keys().map(|address| address & !7).collect();
    let memory_writes: Vec<MemoryWrite> = addresses
        .into_iter()
        .map(|address| {
            Ok(MemoryWrite { address, value: read_word(&before, address)?, expected_value: read_word(&post, address)? })
        })
        .collect::<Result<_, String>>()?;
    let validate_shadow_seq = |seq: &[Vec<u8>]| -> Result<Vec<Vec<u8>>, CaseGenerationError> {
        for insn in seq {
            if !super::fuzz_support::shadow_encoding_allowed(sample, insn, xlen, Some(platform)) {
                return Err("阴影机器码非法或当前平台未启用所需扩展".into());
            }
        }
        Ok(seq.to_vec())
    };
    let validate_prelude_seq = |seq: &[Vec<u8>]| -> Result<Vec<Vec<u8>>, CaseGenerationError> {
        #[cfg(not(feature = "fuzz-prelude"))]
        if !seq.is_empty() {
            return Err("当前构建未启用 fuzz-prelude，拒绝携带外部前导的样本".into());
        }
        super::fuzz_support::validate_riscv_prelude_with_state(sample, seq, xlen, Some(platform), Some(status))
            .map_err(CaseGenerationError::from)?;
        Ok(seq.to_vec())
    };
    let payload_len = instruction_bytes.len() as u64 + chained_suffix.iter().map(|i| i.len() as u64).sum::<u64>();
    if !chained_suffix.is_empty() {
        let Some(payload_end) = pc.checked_add(payload_len) else {
            return Err(CaseGenerationError::UnobservableState("链式载荷地址溢出".into()));
        };
        if !platform.payload_allowed(pc, payload_len)
            || memory_writes.iter().any(|w| w.address < payload_end && w.address.saturating_add(8) > pc)
        {
            return Err(CaseGenerationError::UnobservableState("链式载荷安装地址窗口不可用或与访存冲突".into()));
        }
    }
    let next_seq_pc = pc.wrapping_add(payload_len);
    let redirects_or_traps = matches!(expected, ExpectedOutcome::SyncTrap { .. })
        || matches!(expected, ExpectedOutcome::Retired { next_pc, .. } if next_pc != next_seq_pc);
    let sequential_retired = matches!(expected, ExpectedOutcome::Retired { next_pc, .. } if next_pc == next_seq_pc);
    let (prelude, fallthrough_shadow, target_shadow) = if let Some(shadow) = &sample.shadow {
        let pre = if !shadow.prelude.is_empty() {
            let validated = validate_prelude_seq(&shadow.prelude)?;
            let total_bytes: u64 = validated.iter().map(|i| i.len() as u64).sum();
            let start = pc.checked_sub(total_bytes);
            if start.is_some_and(|s| {
                platform.harness.reserved[0].checked_add(0x700).is_some_and(|init_end| s >= init_end)
                    && pc < end
                    && s % 4 == 0
                    && pc % 4 == 0
                    && (1..=6).contains(&validated.len())
                    && platform.region(s, total_bytes).is_some_and(|r| r.is_ram() && r.attributes.executable)
                    && !memory_writes.iter().any(|w| w.address < pc && w.address.saturating_add(8) > s)
            }) {
                validated
            } else {
                return Err(CaseGenerationError::UnobservableState("前导安装地址窗口不可用".into()));
            }
        } else {
            Vec::new()
        };
        // 不可完整安装的候选不得以空窗口通过回放预检。
        if (!redirects_or_traps && !shadow.fallthrough.is_empty())
            || (!sequential_retired && !shadow.untaken_target.is_empty())
        {
            return Err(CaseGenerationError::UnobservableState("阴影与实际冲刷槽位不符".into()));
        }
        let ft = if !shadow.fallthrough.is_empty() {
            let validated = validate_shadow_seq(&shadow.fallthrough)?;
            let total_bytes: u64 = validated.iter().map(|i| i.len() as u64).sum();
            if pc.checked_add(payload_len + total_bytes + 256).is_some_and(|limit| limit < platform.harness.reserved[1])
            {
                validated
            } else {
                return Err(CaseGenerationError::UnobservableState("顺序落点阴影安装地址窗口不可用".into()));
            }
        } else {
            Vec::new()
        };
        let ut =
            if !shadow.untaken_target.is_empty() { validate_shadow_seq(&shadow.untaken_target)? } else { Vec::new() };
        (pre, ft, ut)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let display_comment = sample.isa_state.get("$instruction").cloned().unwrap_or_default();
    let case = GeneratedCase {
        instruction_bytes,
        chained_suffix,
        prelude,
        fallthrough_shadow,
        target_shadow,
        display_comment,
        memory_writes,
        expected,
        sys: IsaSystemState::Riscv(RiscvSystemState {
            pc,
            privilege,
            registers,
            floating,
            csrs,
            post_values: sample.post_registers.clone(),
            scalar_access,
            any_scalar_access,
            step_writes: sample.shadow.as_ref().map(|s| s.step_writes.clone()).unwrap_or_default(),
            satp,
            status,
            menvcfg,
            reservation_valid,
            pmp_entries,
            vector,
            pte_addresses,
            pte_levels,
            replay: Arc::clone(platform),
        }),
    };
    if !case.chained_suffix.is_empty()
        && (!sample.checks.written_memory.is_empty() || step_state.privilege != privilege)
        && !replay::proxy_allowed(&case)
    {
        replay::validate_payload(&case, privilege)?;
    }
    if !case.prelude.is_empty() {
        let start = pc.checked_sub(case.prelude_bytes().len() as u64).unwrap();
        if crate::isarch::fuzz::platform::runners::riscv::untaken_branch_target(&case)
            .is_some_and(|target| (start..pc).contains(&target))
        {
            return Err(CaseGenerationError::UnobservableState("前导覆盖未跳分支目标".into()));
        }
    }
    // 条件分支不走 MPRV 数据访存代理，两种入口共用同一取指映射和落点检查。
    if !case.target_shadow.is_empty()
        && crate::isarch::fuzz::platform::runners::riscv::untaken_shadow_write(&case, EntryMode::S)?.is_none()
    {
        return Err(CaseGenerationError::UnobservableState("未跳目标阴影安装地址窗口不可用".into()));
    }
    Ok(case)
}

#[cfg(test)]
#[test]
fn compressed_float_and_doubleword_offsets_follow_xlen() {
    for (word, offset32, offset64, store) in
        [(0x6040u16, 4, 128, false), (0xe040, 4, 128, true), (0x6012, 4, 256, false), (0xe202, 4, 256, true)]
    {
        for (xlen, va, width) in [(32, offset32, 4), (64, offset64, 8)] {
            let pre = BTreeMap::from_iter(
                ["x2", "x8"].map(|name| (name.into(), serde_json::json!({"bits":"0".repeat(xlen)}))),
            );
            let access = scalar_access(&word.to_le_bytes(), &pre, xlen).unwrap().unwrap();
            assert_eq!((access.va, access.width, access.store), (va, width, store));
        }
    }
}

#[cfg(test)]
#[test]
fn vector_case_generation_allows_vstart_gt_vl_and_vill_on_sync_trap() {
    use isla_lib::executor::samples::Sample;
    use serde_json::json;

    let platform = Arc::new(RiscvReplayConfig {
        xlen: 64,
        regions: vec![Region {
            base: 0x8000_0000,
            size: 0x10_0000,
            attributes: pma::PmaAttributes::permissive_for_excluded(),
            backing: Some(pma::PmaBacking::Memory),
            forbidden: false,
        }],
        harness: Harness {
            reserved: [0x8000_0000, 0x8001_0000],
            payload_addr: Some(0x8000_1000),
            leaf_ppn_bits: None,
            vlen_bits: Some(128),
            medeleg_mask: None,
            mideleg_mask: None,
            mie_mask: None,
            cbo_flush_initial_memory: false,
        },
        pmp: None,
        paging: None,
        csr_init: Value::Null,
        writable_misa_mask: 0,
        m_trap_mstatus_set_mask: 0,
        mstatus_clear_mask: 0,
        menvcfg_reset_zero: false,
        misaligned_access: true,
        zifencei: true,
        zmmul: false,
    });

    let base_sample = |vtype: u64, vl: u64, vstart: u64, trap: bool| -> Sample {
        let result = if trap {
            json!({"ctor": "Illegal_Instruction", "value": {"unit": true}})
        } else {
            json!({"ctor": "Retire_Success", "value": {"unit": true}})
        };
        serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "test",
            "path_signature": 0,
            "class_id": null,
            "truncated": false,
            "pre_registers": {
                "$encoding": {"bits": format!("{:032b}", 0x0220_81d7u32)},
                "PC": {"bits": format!("{:064b}", 0x8000_1000u64)},
                "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
                "satp": {"bits": "0".repeat(64)},
                "mstatus": {"struct": {"bits": {"bits": format!("{:064b}", 0x600u64)}}},
                "menvcfg": {"struct": {"bits": {"bits": "0".repeat(64)}}},
                "cur_privilege": {"enum": "Machine"},
                "pmpcfg_n": {"vector": []},
                "pmpaddr_n": {"vector": []},
                "vlenb": {"bits": format!("{:064b}", 16u64)},
                "vcsr": {"bits": "0".repeat(64)},
                "vstart": {"bits": format!("{vstart:064b}")},
                "vtype": {"struct": {"bits": {"bits": format!("{vtype:064b}")}}},
                "vl": {"bits": format!("{vl:064b}")},
                "vr1": {"bits": "0".repeat(128)},
                "vr2": {"bits": "0".repeat(128)},
                "vr3": {"bits": "0".repeat(128)}
            },
            "post_registers": {
                "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
                "cur_privilege": {"enum": "Machine"}
            },
            "checks": {"written_registers": []},
            "isa_state": {"$instruction": "vadd.vv v3, v2, v1"},
            "pre_memory": [],
            "post_memory": [],
            "result": result,
            "ret_val": ""
        }))
        .unwrap()
    };

    // vstart > vl (< vlen_bits) 在退休用例中可生成。
    let case = generate_case(&base_sample(0x18, 1, 5, false), &platform, false).unwrap();
    let vec_state = case.riscv().vector.as_ref().unwrap();
    assert_eq!((vec_state.vtype, vec_state.vl, vec_state.vstart), (0x18, 1, 5));

    // vstart >= vlen_bits 仍被拒绝。
    assert_eq!(
        generate_case(&base_sample(0x18, 1, 128, false), &platform, false).err(),
        Some(CaseGenerationError::UnobservableState("有效向量配置".into()))
    );

    // SyncTrap / Illegal_Instruction 允许标准 vill = 1 (vtype = 1 << 63, vl = 0)。
    let vill_case = generate_case(&base_sample(1u64 << 63, 0, 3, true), &platform, false).unwrap();
    let vill_state = vill_case.riscv().vector.as_ref().unwrap();
    assert_eq!((vill_state.vtype, vill_state.vl, vill_state.vstart), (1u64 << 63, 0, 3));

    // 退休用例仍拒绝 vill = 1；SyncTrap 也拒绝非零 vtype[62:0]、vl != 0 或 vstart >= vlen_bits。
    for (vtype, vl, vstart, trap) in [
        (1u64 << 63, 0, 0, false),
        ((1u64 << 63) | 1, 0, 0, true),
        (1u64 << 63, 1, 0, true),
        (1u64 << 63, 0, 128, true),
    ] {
        assert_eq!(
            generate_case(&base_sample(vtype, vl, vstart, trap), &platform, false).err(),
            Some(CaseGenerationError::UnobservableState("有效向量配置".into()))
        );
    }
}

#[cfg(test)]
#[test]
fn paged_access_fault_leaf_pte_to_mmio_and_rom_slot_rejection() {
    use crate::isarch::isa::FuzzIsa;
    use isla_lib::executor::samples::Sample;
    use serde_json::json;

    let ram_attrs = pma::PmaAttributes::permissive_for_excluded();
    let mut mmio_attrs = ram_attrs.clone();
    mmio_attrs.cacheable = false;
    mmio_attrs.executable = false;
    let mut rom_attrs = ram_attrs.clone();
    rom_attrs.writable = false;

    let platform = Arc::new(RiscvReplayConfig {
        xlen: 64,
        regions: vec![
            Region {
                base: 0x0001_0000,
                size: 0x0001_0000,
                attributes: rom_attrs,
                backing: Some(pma::PmaBacking::Memory),
                forbidden: false,
            },
            Region {
                base: 0x0200_0000,
                size: 0x000c_0000,
                attributes: mmio_attrs,
                backing: Some(pma::PmaBacking::Memory),
                forbidden: false,
            },
            Region {
                base: 0x8000_0000,
                size: 0x1000_0000,
                attributes: ram_attrs,
                backing: Some(pma::PmaBacking::Memory),
                forbidden: false,
            },
        ],
        harness: Harness {
            reserved: [0x8000_0000, 0x8001_0000],
            payload_addr: Some(0x8000_1000),
            leaf_ppn_bits: Some(44),
            vlen_bits: None,
            medeleg_mask: None,
            mideleg_mask: None,
            mie_mask: None,
            cbo_flush_initial_memory: false,
        },
        pmp: None,
        paging: Some(PagingIsa {
            sv48: false,
            asid_bits: 16,
            standard_paging: true,
            nonleaf_reserved: Some(true),
            svnapot: Some(PagingExtension { platform: false, model: false }),
            svpbmt: Some(PagingExtension { platform: false, model: false }),
            svrsw60t59b: PagingExtension { platform: false, model: false },
            svadu: false,
        }),
        csr_init: Value::Null,
        writable_misa_mask: 0,
        m_trap_mstatus_set_mask: 0,
        mstatus_clear_mask: 0,
        menvcfg_reset_zero: false,
        misaligned_access: true,
        zifencei: true,
        zmmul: false,
    });

    // 1. ROM 区域不可作为 _start `sd` 预置符号初值的槽，也不出现在 MemoryLayoutConstraint.read_only_ranges。
    assert!(!platform.slot_allowed(0x0001_0000, false));
    assert!(!platform.slot_allowed(0x0001_0000, true));
    assert!(platform.slot_allowed(0x8010_0000, false));
    assert!(platform.slot_allowed(0x8010_0000, true));
    let layout = super::Riscv64Isa::with_replay(platform.as_ref().clone()).memory_layout_constraint().unwrap();
    assert_eq!(layout.allowed_ram_ranges, vec![(0x8000_0000, 0x9000_0000)]);
    assert_eq!(layout.read_only_ranges, Vec::<(u64, u64)>::new());

    let mem_word = |address: u64, value: u64| -> Vec<serde_json::Value> {
        value
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, byte)| json!({"address": address + i as u64, "bytes": 1, "value": byte}))
            .collect()
    };

    // 退休读指向 ROM 的样本因无法用 `sd` 预置符号初值而被 OutsideCommonRam 拒绝。
    let rom_read_sample: Sample = serde_json::from_value(json!({
        "schema_version": 1,
        "sample_id": 10,
        "mode": "test",
        "path_signature": 0,
        "class_id": null,
        "truncated": false,
        "pre_registers": {
            "$encoding": {"bits": format!("{:032b}", 0x0000_b103u32)}, // ld x2, 0(x1)
            "PC": {"bits": format!("{:064b}", 0x8000_1000u64)},
            "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
            "x1": {"bits": format!("{:064b}", 0x0001_0000u64)},
            "satp": {"bits": "0".repeat(64)},
            "mstatus": {"struct": {"bits": {"bits": "0".repeat(64)}}},
            "menvcfg": {"struct": {"bits": {"bits": "0".repeat(64)}}},
            "cur_privilege": {"enum": "Machine"},
            "pmpcfg_n": {"vector": []},
            "pmpaddr_n": {"vector": []}
        },
        "post_registers": {
            "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
            "cur_privilege": {"enum": "Machine"},
            "x2": {"bits": "0".repeat(64)}
        },
        "checks": {"written_registers": ["x2"]},
        "isa_state": {"$instruction": "ld x2, 0(x1)"},
        "pre_memory": mem_word(0x0001_0000u64, 0u64),
        "post_memory": mem_word(0x0001_0000u64, 0u64),
        "result": {"ctor": "Retire_Success", "value": {"unit": true}},
        "ret_val": ""
    }))
    .unwrap();
    assert_eq!(
        generate_case(&rom_read_sample, &platform, false).err(),
        Some(CaseGenerationError::OutsideCommonRam(0x0001_0000))
    );

    // 2. Sv39 分页下 !retired 且 cause=5/7，叶 PTE 指向 MMIO/ROM 不再被 OutsideCommonRam 误杀。
    // L2(root)=0x8020_0000 映射到 1GiB 巨页 [0x0, 0x4000_0000)（PPN=0, V|R|W|A|D = 0xc7）。
    let root_pa = 0x8020_0000u64;
    let satp = (8u64 << 60) | (root_pa >> 12);
    let leaf_pte = 0x0000_0000_0000_00c7u64; // PPN=0, V=1,R=1,W=1,A=1,D=1
    let make_paged_fault_sample = |insn: u32, va: u64, fault_ctor: &str| -> Sample {
        serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 11,
            "mode": "test",
            "path_signature": 0,
            "class_id": null,
            "truncated": false,
            "pre_registers": {
                "$encoding": {"bits": format!("{insn:032b}")},
                "PC": {"bits": format!("{:064b}", 0x8000_1000u64)},
                "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
                "x1": {"bits": format!("{va:064b}")},
                "x2": {"bits": "0".repeat(64)},
                "satp": {"bits": format!("{satp:064b}")},
                "mstatus": {"struct": {"bits": {"bits": "0".repeat(64)}}},
                "menvcfg": {"struct": {"bits": {"bits": "0".repeat(64)}}},
                "cur_privilege": {"enum": "Supervisor"},
                "pmpcfg_n": {"vector": []},
                "pmpaddr_n": {"vector": []}
            },
            "post_registers": {
                "nextPC": {"bits": format!("{:064b}", 0x8000_1004u64)},
                "cur_privilege": {"enum": "Supervisor"}
            },
            "checks": {"written_registers": []},
            "isa_state": {"$instruction": "paged_mmio_fault"},
            "pre_memory": mem_word(root_pa, leaf_pte),
            "post_memory": mem_word(root_pa, leaf_pte),
            "result": {
                "ctor": "Memory_Exception",
                "value": {
                    "struct": {
                        "tuple#%bv64_%union zExceptionType0": {"bits": format!("{va:064b}")},
                        "tuple#%bv64_%union zExceptionType1": {"ctor": fault_ctor, "value": {"unit": true}}
                    }
                }
            },
            "ret_val": ""
        }))
        .unwrap()
    };

    for (insn, va, fault_ctor, expected_cause) in [
        (0x0000_b103u32, 0x0200_0000u64, "E_Load_Access_Fault", 5u64),
        (0x0020_b023u32, 0x0001_0000u64, "E_SAMO_Access_Fault", 7u64),
    ] {
        let sample = make_paged_fault_sample(insn, va, fault_ctor);
        let case = generate_case(&sample, &platform, false).unwrap();
        assert_eq!(case.expected.trap_cause(), Some(expected_cause));
        assert_eq!(case.riscv().pte_addresses, vec![root_pa]);
        assert_eq!(case.riscv().pte_levels, vec![2]);
    }

    #[cfg(feature = "fuzz-shadow")]
    {
        // 链式末步陷入：前序 nop 退休，末步 ld 指向 MMIO 触发 cause=5，正常放行。
        let mut chain_last_trap = make_paged_fault_sample(0x0000_0013u32, 0x0200_0000u64, "E_Load_Access_Fault");
        chain_last_trap.shadow = Some(isla_lib::executor::samples::ShadowSpec {
            topology: "chained_sequence".into(),
            chained_suffix: vec![0x0000_b103u32.to_le_bytes().to_vec()], // ld x2, 0(x1)
            main_certified: true,
            chain_certified: true,
            actual_certified: true,
            installed: true,
            ..Default::default()
        });
        let case = generate_case(&chain_last_trap, &platform, false).unwrap();
        assert_eq!(case.expected.trap_cause(), Some(5));
        assert_eq!(case.riscv().pte_addresses, vec![root_pa]);
        assert_eq!(case.riscv().pte_levels, vec![2]);

        // 链式前序已退休访存指向 MMIO、末步陷入：前序步仍必须执行静态访存校验并被 OutsideCommonRam 拦截。
        let mut chain_prefix_mmio = make_paged_fault_sample(0x0000_b103u32, 0x0200_0000u64, "E_Load_Access_Fault");
        chain_prefix_mmio.shadow = Some(isla_lib::executor::samples::ShadowSpec {
            topology: "chained_sequence".into(),
            chained_suffix: vec![0x0000_0013u32.to_le_bytes().to_vec()], // nop
            main_certified: true,
            chain_certified: true,
            actual_certified: true,
            installed: true,
            ..Default::default()
        });
        assert_eq!(
            generate_case(&chain_prefix_mmio, &platform, false).err(),
            Some(CaseGenerationError::OutsideCommonRam(0x0200_0000))
        );
    }
}
