//! 用于共享的 RISC-V 前态、指令编码与覆盖提取。
use super::{
    ExpectedOutcome, FeedbackExtractor, IsaSystemState, LowerError, LoweredCase, MemoryWrite, SampleCodec,
    ValueCoverage,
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
pub mod pma;
mod pte;
pub(crate) mod sample;
mod vector;
pub use pte::RiscvPte;
pub use sample::memory_cause;
pub(in crate::isarch) use sample::PmpEntry;
pub use sample::{Harness, PagingExtension, PagingIsa, Pmp, Region, RiscvReplayConfig};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EntryMode {
    Mprv,
    S,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Access {
    Load,
    Store,
    Vector,
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub access: Access,
    #[serde(skip_serializing_if = "is_eight")]
    pub width: u64,
    #[serde(skip_serializing_if = "is_false")]
    pub unsigned: bool,
    pub offset: i16,
    pub base: u8,
    pub register: u8,
    pub word: u32,
    pub assembly: String,
}

fn is_eight(width: &u64) -> bool {
    *width == 8
}

fn is_false(value: &bool) -> bool {
    !*value
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RiscvVectorState {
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
    pub(crate) pmp_entries: Vec<PmpEntry>,
    pub instruction: Instruction,
    pub vector: Option<RiscvVectorState>,
    pub pte_addresses: Vec<u64>,
    pub pte_levels: Vec<usize>,
    pub replay: Arc<RiscvReplayConfig>,
}

#[derive(Default, Debug)]
pub struct Riscv64Isa {
    replay: Option<(Arc<RiscvReplayConfig>, EntryMode)>,
}

impl Riscv64Isa {
    pub const fn new() -> Self {
        Self { replay: None }
    }

    pub fn replay_config(
        architecture: &toml::Value,
        harness: &toml::Value,
    ) -> Result<(RiscvReplayConfig, EntryMode), String> {
        #[derive(Deserialize)]
        struct RiscvHarness {
            reserved: [toml::Value; 2],
            payload_addr: Option<toml::Value>,
            leaf_ppn_bits: u32,
            vlen_bits: Option<u32>,
            pmp_address_bits: u8,
            entry_mode: EntryMode,
            paging: PagingIsa,
            csr_init: Value,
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
        let layout = Harness {
            reserved,
            payload_addr,
            leaf_ppn_bits: Some(harness.leaf_ppn_bits),
            vlen_bits: harness.vlen_bits,
        };
        layout.validate_payload_addr()?;
        if let Some(address) = payload_addr {
            let pc = architecture
                .get("registers")
                .and_then(|registers| registers.get("defaults"))
                .and_then(|defaults| defaults.get("PC"))
                .and_then(toml::Value::as_str)
                .and_then(|literal| B64::from_str(literal.trim()));
            if let Some(pc) = pc.filter(|pc| pc.len() == 64 && pc.lower_u64() != address) {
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
                let kind = if region.attributes.readable && region.attributes.writable && region.attributes.cacheable {
                    "ram"
                } else if region.attributes.readable || region.attributes.writable || region.attributes.executable {
                    "device"
                } else {
                    "hole"
                };
                Ok(Region { base: region.base, size, kind: kind.into() })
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
        Ok((
            RiscvReplayConfig {
                regions,
                harness: layout,
                pmp: Pmp { entries, address_bits: harness.pmp_address_bits, grain },
                isa: harness.paging,
                csr_init: harness.csr_init,
                isla: Value::Null,
                misaligned_access,
            },
            harness.entry_mode,
        ))
    }

    pub fn with_replay(config: RiscvReplayConfig, mode: EntryMode) -> Self {
        Self { replay: Some((Arc::new(config), mode)) }
    }
}

impl SampleCodec for Riscv64Isa {
    fn corpus_fixed_lists(&self) -> &[&str] {
        &["pma_regions"]
    }

    fn corpus_ignored_registers(&self) -> &[&str] {
        &["x0"]
    }

    fn lower(&self, sample: &Sample) -> Result<LoweredCase, LowerError> {
        let (config, mode) = self.replay.as_ref().expect("降低测试样本需要 RISC-V 回放配置");
        sample::prepare(sample, config, *mode)
    }

    fn expected_cause(&self, result: &Value) -> Option<u64> {
        memory_cause(result)
    }
}

impl FeedbackExtractor for Riscv64Isa {
    fn extract_coverage(&self, sample: &Sample) -> ValueCoverage {
        coverage::extract(sample, self.replay.as_ref().map(|(config, _)| config.as_ref()))
    }
}
