//! 用于共享的 RISC-V 前态、指令编码与覆盖提取。
use super::{
    CaseGenerationError, ExpectedOutcome, FeedbackExtractor, GeneratedCase, IsaSystemState, MemoryWrite, Privilege,
    RegInit, SampleCodec, ValueCoverage,
};
use isla_lib::{
    bitvector::{b64::B64, BV},
    config::parse_u64_value,
    executor::samples::Sample,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{collections::BTreeMap, sync::Arc};

mod coverage;
mod cva6;
pub(crate) use cva6::Cva6Profile;
pub(crate) mod fuzz_support;
pub mod pma;
mod pte;
pub(crate) mod replay;
pub(crate) mod sample;
pub(crate) mod vector;
pub use pte::RiscvPte;
pub(in crate::isarch) use sample::PmpEntry;
pub use sample::{Harness, PagingExtension, PagingIsa, Pmp, Region, RiscvReplayConfig};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EntryMode {
    Mprv,
    S,
    Mret,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiscvVectorState {
    pub vcsr: u64,
    pub vlen_bits: u32,
    pub vstart: u64,
    pub vtype: u64,
    pub vl: u64,
    /// 显式装载的向量寄存器，编号 0..=31，每项装有 VLEN / 8 个小端字节。
    pub vregs: BTreeMap<u8, Vec<u8>>,
}

#[derive(Debug)]
pub struct RiscvSystemState {
    pub satp: u64,
    pub status: u64,
    pub menvcfg: u64,
    pub reservation_valid: Option<bool>,
    pub(crate) pmp_entries: Vec<PmpEntry>,
    pub pc: u64,
    pub privilege: Privilege,
    pub registers: RegInit,
    pub floating: RegInit,
    pub csrs: RegInit,
    pub post_values: BTreeMap<String, Value>,
    pub(crate) scalar_access: Option<sample::ScalarAccess>,
    /// 整条指令链（含 `chained_suffix`）中是否存在任意标量访存指令。
    pub any_scalar_access: bool,
    pub(crate) step_writes: Vec<BTreeMap<u64, u8>>,
    pub vector: Option<RiscvVectorState>,
    pub pte_addresses: Vec<u64>,
    pub pte_levels: Vec<usize>,
    pub replay: Arc<RiscvReplayConfig>,
}

pub type Riscv32Isa = RiscvIsa<32>;
pub type Riscv64Isa = RiscvIsa<64>;

#[derive(Default, Debug)]
pub struct RiscvIsa<const XLEN: usize> {
    replay: Option<Arc<RiscvReplayConfig>>,
}

impl<const XLEN: usize> RiscvIsa<XLEN> {
    pub const fn new() -> Self {
        Self { replay: None }
    }

    pub fn replay_config(architecture: &toml::Value, harness: &toml::Value) -> Result<RiscvReplayConfig, String> {
        #[derive(Deserialize)]
        struct RiscvHarness {
            reserved: [toml::Value; 2],
            payload_addr: Option<toml::Value>,
            m_trap_mstatus_set_mask: Option<toml::Value>,
            mstatus_clear_mask: Option<toml::Value>,
            medeleg_mask: Option<toml::Value>,
            mideleg_mask: Option<toml::Value>,
            mie_mask: Option<toml::Value>,
            #[serde(default)]
            menvcfg_reset_zero: bool,
            #[serde(default)]
            cbo_flush_initial_memory: bool,
            leaf_ppn_bits: Option<u32>,
            vlen_bits: Option<u32>,
            pmp_address_bits: Option<u8>,
            #[serde(default)]
            strict_pmp: bool,
            paging: Option<PagingIsa>,
            #[serde(default)]
            csr_init: Value,
            zifencei: Option<bool>,
        }
        let harness: RiscvHarness =
            harness.clone().try_into().map_err(|error| format!("[platform.harness]：{error}"))?;
        let [start, end] = &harness.reserved;
        let reserved = [
            parse_u64_value(start, "platform.harness.reserved[0]")?,
            parse_u64_value(end, "platform.harness.reserved[1]")?,
        ];
        let payload_addr = harness
            .payload_addr
            .as_ref()
            .map(|address| parse_u64_value(address, "platform.harness.payload_addr"))
            .transpose()?;
        let xlen_mask = u64::MAX >> (64 - XLEN);
        let parse_xlen_mask = |value: Option<&toml::Value>, name: &str| -> Result<Option<u64>, String> {
            let Some(value) = value else { return Ok(None) };
            let mask = parse_u64_value(value, name)?;
            if mask > xlen_mask {
                return Err(format!("{name} 超出 XLEN"));
            }
            Ok(Some(mask))
        };
        let m_trap_mstatus_set_mask =
            parse_xlen_mask(harness.m_trap_mstatus_set_mask.as_ref(), "platform.harness.m_trap_mstatus_set_mask")?
                .unwrap_or(0);
        let mstatus_clear_mask =
            parse_xlen_mask(harness.mstatus_clear_mask.as_ref(), "platform.harness.mstatus_clear_mask")?.unwrap_or(0);
        let medeleg_mask = parse_xlen_mask(harness.medeleg_mask.as_ref(), "platform.harness.medeleg_mask")?;
        let mideleg_mask = parse_xlen_mask(harness.mideleg_mask.as_ref(), "platform.harness.mideleg_mask")?;
        let mie_mask = parse_xlen_mask(harness.mie_mask.as_ref(), "platform.harness.mie_mask")?;
        let layout = Harness {
            reserved,
            payload_addr,
            leaf_ppn_bits: harness.leaf_ppn_bits,
            vlen_bits: harness.vlen_bits,
            medeleg_mask,
            mideleg_mask,
            mie_mask,
            cbo_flush_initial_memory: harness.cbo_flush_initial_memory,
        };
        layout.validate_payload_addr()?;
        if let Some(address) = payload_addr {
            let pc = architecture
                .get("registers")
                .and_then(|registers| registers.get("defaults"))
                .and_then(|defaults| defaults.get("PC"))
                .and_then(toml::Value::as_str)
                .and_then(|literal| B64::from_str(literal.trim()));
            if let Some(pc) = pc.filter(|pc| pc.len() as usize == XLEN && pc.lower_u64() != address) {
                return Err(format!(
                    "registers.defaults.PC {:#x} 与 platform.harness.payload_addr {address:#x} 不一致",
                    pc.lower_u64()
                ));
            }
        }
        let regions = pma::get_pma_regions(architecture)?.ok_or("RISC-V 回放需要 [[pma_regions]]")?;
        let regions = regions
            .into_iter()
            .map(|region| {
                let pma::PmaSize::Concrete(size) = region.size else {
                    return Err(format!("回放要求 PMA 区域 {} 的大小为具体值", region.name));
                };
                Ok(Region {
                    base: region.base,
                    size,
                    attributes: region.attributes,
                    backing: region.backing,
                    forbidden: region.forbidden,
                })
            })
            .collect::<Result<_, String>>()?;
        let primops = architecture.get("const_primops").ok_or("RISC-V 回放需要 [const_primops]")?;
        let integer = |name: &str| -> Result<u64, String> {
            let value = primops.get(name).ok_or_else(|| format!("const_primops 缺少 {name}"))?;
            match value.as_str().and_then(|value| value.split_once(':')) {
                Some((value, ty)) if ty.trim() == "%i64" => {
                    parse_u64_value(&toml::Value::String(value.trim().into()), name)
                }
                _ => parse_u64_value(value, name),
            }
        };
        let entries = integer("sys_pmp_count")?.try_into().map_err(|_| "sys_pmp_count 超出范围")?;
        let grain = integer("sys_pmp_grain")?.try_into().map_err(|_| "sys_pmp_grain 超出范围")?;
        let misaligned_access = primops
            .get("plat_enable_misaligned_access")
            .and_then(toml::Value::as_bool)
            .ok_or("plat_enable_misaligned_access 必须为布尔值")?;
        let writable_misa_mask = match primops.get("sys_enable_writable_misa") {
            None | Some(toml::Value::Boolean(false)) => 0,
            Some(toml::Value::Boolean(true)) => {
                let pins = architecture
                    .get("symbolic_registers")
                    .and_then(|registers| registers.get("misa"))
                    .and_then(|misa| misa.get("pin_mask"))
                    .ok_or("回放可写 misa 需要 symbolic_registers.misa.pin_mask 区分固定位")?;
                !parse_u64_value(pins, "symbolic_registers.misa.pin_mask")? & (u64::MAX >> (64 - XLEN))
            }
            Some(_) => return Err("sys_enable_writable_misa 必须为布尔值".into()),
        };
        let pmp = match harness.pmp_address_bits {
            Some(address_bits) => {
                let usable_entries =
                    integer("sys_pmp_usable_count")?.try_into().map_err(|_| "sys_pmp_usable_count 超出范围")?;
                if usable_entries > entries
                    || entries > 64
                    || !(1..=54).contains(&address_bits)
                    || address_bits as usize > XLEN
                    || grain >= address_bits
                {
                    return Err("PMP 有效条目数、槽位数、位宽或粒度超出范围".into());
                }
                let mailbox =
                    match architecture.get("platform").and_then(|p| p.get("runner")).and_then(toml::Value::as_str) {
                        Some("cva6") => Some(replay::Mailbox::Htif),
                        Some("chipyard") => Some(replay::Mailbox::Tsi {
                            putchar: architecture["platform"]
                                .get("runner_config")
                                .and_then(|r| r.get("tsi_putchar_evidence"))
                                .and_then(toml::Value::as_bool)
                                .unwrap_or(false),
                        }),
                        _ => None,
                    };
                Some(Pmp { entries, usable_entries, address_bits, grain, strict: harness.strict_pmp, mailbox })
            }
            None if entries == 0 => None,
            None => return Err("启用 PMP 的平台必须声明 pmp_address_bits".into()),
        };
        if XLEN == 32 && (reserved[1] > 1 << 32 || harness.paging.is_some()) {
            return Err("RV32 回放要求 32 位窗口和 Bare".into());
        }
        let zifencei = match (harness.zifencei, primops.get("sys_enable_zifencei")) {
            (Some(flag), _) => flag,
            (None, Some(toml::Value::Boolean(flag))) => *flag,
            (None, Some(_)) => return Err("sys_enable_zifencei 必须为布尔值".into()),
            (None, None) => true,
        };
        if harness.paging.as_ref().is_some_and(|p| p.asid_bits > 16) {
            return Err("satp.ASID 位宽超过 16".into());
        }
        Ok(RiscvReplayConfig {
            xlen: XLEN,
            regions,
            harness: layout,
            pmp,
            paging: harness.paging,
            csr_init: harness.csr_init,
            writable_misa_mask,
            m_trap_mstatus_set_mask,
            mstatus_clear_mask,
            menvcfg_reset_zero: harness.menvcfg_reset_zero,
            misaligned_access,
            zifencei,
            zmmul: match primops.get("sys_enable_zmmul") {
                Some(toml::Value::Boolean(flag)) => *flag,
                None => false,
                Some(_) => return Err("sys_enable_zmmul 必须为布尔值".into()),
            },
        })
    }

    pub fn with_replay(config: RiscvReplayConfig) -> Self {
        assert_eq!(config.xlen, XLEN);
        Self { replay: Some(Arc::new(config)) }
    }
}

impl<const XLEN: usize> SampleCodec for RiscvIsa<XLEN> {
    fn replay_fill_words(&self) -> &[u64] {
        &[0, 0x5a17_c0de_1234_5678]
    }

    fn replay_patch_counter(&self) -> &'static str {
        "fcsr_patched"
    }

    fn align_replay_registers(
        &self,
        pre_registers: &mut BTreeMap<String, serde_json::Value>,
        isa_state: &mut BTreeMap<String, String>,
        parent: &Sample,
    ) -> bool {
        let mut patched = false;
        for name in ["fcsr", "$encoding", "PC", "nextPC"] {
            if let Some(value) = parent.pre_registers.get(name) {
                let actual = pre_registers.entry(name.into()).or_insert_with(|| {
                    patched |= name == "fcsr";
                    value.clone()
                });
                assert_eq!(actual, value, "历史输入的 {name} 与父样本不同");
            }
            if let Some(value) = parent.isa_state.get(name) {
                let actual = isa_state.entry(name.into()).or_insert_with(|| {
                    patched |= name == "fcsr";
                    value.clone()
                });
                assert_eq!(actual, value, "历史展示值的 {name} 与父样本不同");
            }
        }
        patched
    }

    fn corpus_fixed_lists(&self) -> &[&str] {
        &["pma_regions"]
    }

    fn corpus_ignored_registers(&self) -> &[&str] {
        &["x0"]
    }

    fn generate_case(&self, sample: &Sample) -> Result<GeneratedCase, CaseGenerationError> {
        let config = self.replay.as_ref().expect("生成用例需要 RISC-V 回放配置");
        sample::generate_case(sample, config, false)
    }

    fn expected_outcome(&self, sample: &Sample) -> Result<ExpectedOutcome, CaseGenerationError> {
        sample::expected_outcome(sample, XLEN)
    }
}

impl<const XLEN: usize> FeedbackExtractor for RiscvIsa<XLEN> {
    fn extract_coverage(&self, sample: &Sample) -> ValueCoverage {
        coverage::extract(sample, self.replay.as_deref(), XLEN)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rv32_retirement_requires_32_bit_pc() {
        let mut sample: Sample =
            serde_json::from_str(include_str!("../../../tests/testcase_fixtures/sv39-load-0/sample.json")).unwrap();
        sample.post_registers.insert("cur_privilege".into(), serde_json::json!({"enum":"Machine"}));
        sample.post_registers.insert("nextPC".into(), serde_json::json!({"bits":"0".repeat(64)}));
        let isa = Riscv32Isa::new();
        assert!(isa.expected_outcome(&sample).is_err());
        sample.post_registers.insert("nextPC".into(), serde_json::json!({"bits":"10000000000000000001000000000100"}));
        assert!(matches!(isa.expected_outcome(&sample).unwrap(), ExpectedOutcome::Retired { next_pc: 0x80001004, .. }));
    }
}
