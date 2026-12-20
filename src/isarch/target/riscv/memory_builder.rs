use std::collections::HashMap;
use std::ops::Range;
use std::sync::Arc;

use super::pma::PmaSize;
use super::{PageTableConfig, PageTableMode, PageTablePreset, ProtectedRange};
use super::{RiscvPte, RISCV};
use isla_lib::bitvector::BV;
use isla_lib::config::{ISAConfig, MemoryRegionType};
use isla_lib::memory::{Memory, Region};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PendingRegionKind {
    Concrete,
    Symbolic,
    ReadOnly,
    Excluded,
}

enum PendingRegion {
    Concrete { base: u64, size: u64 },
    Symbolic { base: u64, size: u64 },
    ReadOnly { base: u64, size: u64 },
    Excluded { base: u64, size: u64 },
}

pub struct MemoryBuilder<'a, B: BV> {
    target: &'a dyn RISCV<B>,
    regions: Vec<PendingRegion>,
    page_table_config: Option<PageTableConfig>,
    clint_enabled: bool,
    clint_base: u64,
    clint_size: u64,
}

impl<'a, B: BV> MemoryBuilder<'a, B> {
    pub fn new(target: &'a dyn RISCV<B>) -> Self {
        MemoryBuilder {
            target,
            regions: Vec::new(),
            page_table_config: None,
            clint_enabled: target.clint_enabled(),
            clint_base: 0x2000000,
            clint_size: 0xc0000,
        }
    }

    pub fn from_config(target: &'a dyn RISCV<B>, config: &ISAConfig<B>) -> Result<Self, String> {
        Self::from_memory_regions(target, config.memory_regions.as_deref())
    }

    pub fn from_memory_regions(
        target: &'a dyn RISCV<B>,
        memory_regions: Option<&[isla_lib::config::MemoryRegionConfig]>,
    ) -> Result<Self, String> {
        let mut builder = MemoryBuilder::new(target);
        let mut occupied: Vec<(Range<u64>, PendingRegionKind)> = Vec::new();
        if let Some(regions) = memory_regions {
            for region in regions {
                super::page_table_config::require_page_aligned(
                    region.base,
                    &format!("memory_regions.{}.base", region.name),
                )?;
                super::page_table_config::require_page_aligned(
                    region.size,
                    &format!("memory_regions.{}.size", region.name),
                )?;
                let kind = match region.region_type {
                    MemoryRegionType::Concrete => {
                        builder = builder.add_concrete_region(region.base, region.size);
                        PendingRegionKind::Concrete
                    }
                    MemoryRegionType::Symbolic => {
                        builder = builder.add_symbolic_region(region.base, region.size);
                        PendingRegionKind::Symbolic
                    }
                    MemoryRegionType::ReadOnly => {
                        builder = builder.add_read_only_region(region.base, region.size);
                        PendingRegionKind::ReadOnly
                    }
                    MemoryRegionType::Excluded => {
                        builder = builder.add_excluded_region(region.base, region.size);
                        PendingRegionKind::Excluded
                    }
                    // MemoryRegionType 标了 non_exhaustive，穷举需要兜底臂；所有
                    // 已知变体都已处理，走到这里说明 isla 与 isla-lib 版本不一致。
                    _ => panic!("MemoryRegionType 出现未覆盖的变体（isla 与 isla-lib 版本不一致）"),
                };
                let end = region.base.checked_add(region.size).ok_or_else(|| {
                    format!("memory_regions.{} [0x{:x}, +0x{:x}) 地址溢出", region.name, region.base, region.size)
                })?;
                occupied.push((region.base..end, kind));
            }
        }
        let mut register_derived = |label: &str, base: u64, size: u64, kind: PendingRegionKind| -> Result<(), String> {
            super::page_table_config::require_page_aligned(base, &format!("{label}.base"))?;
            super::page_table_config::require_page_aligned(size, &format!("{label}.size"))?;
            let end =
                base.checked_add(size).ok_or_else(|| format!("{label} [0x{:x}, +0x{:x}) 地址溢出", base, size))?;
            for (existing, existing_kind) in &occupied {
                if existing.start == base && existing.end == end && *existing_kind == kind {
                    return Ok(());
                }
                if existing.start < end && base < existing.end {
                    return Err(format!(
                        "{label} [0x{:x}, 0x{:x}) 与已有内存区域 [0x{:x}, 0x{:x}) 重叠",
                        base, end, existing.start, existing.end
                    ));
                }
            }
            match kind {
                PendingRegionKind::Excluded => {
                    builder.regions.push(PendingRegion::Excluded { base, size });
                }
                PendingRegionKind::ReadOnly => {
                    builder.regions.push(PendingRegion::ReadOnly { base, size });
                }
                PendingRegionKind::Concrete | PendingRegionKind::Symbolic => unreachable!(),
            }
            occupied.push((base..end, kind));
            Ok(())
        };
        if let Some(pma_regions) = target.pma_regions() {
            for region in pma_regions {
                let derived_kind = if region.forbidden {
                    Some(PendingRegionKind::Excluded)
                } else if region.attributes.readable && !region.attributes.writable {
                    Some(PendingRegionKind::ReadOnly)
                } else {
                    None
                };
                let Some(kind) = derived_kind else { continue };
                let size = match region.size {
                    PmaSize::Concrete(size) => size,
                    PmaSize::Symbolic { .. } => {
                        return Err(format!(
                            "pma_regions.{} 为 forbidden 或只读区域，不支持 symbolic size",
                            region.name
                        ));
                    }
                };
                register_derived(&format!("pma_regions.{}", region.name), region.base, size, kind)?;
            }
        }
        if let Some([res_start, res_end]) = target.harness_reserved() {
            if res_start < res_end {
                register_derived(
                    "platform.harness.reserved",
                    res_start,
                    res_end - res_start,
                    PendingRegionKind::Excluded,
                )?;
            }
        }
        builder.page_table_config = target.page_table_config().cloned();
        Ok(builder)
    }

    pub fn add_concrete_region(mut self, base: u64, size: u64) -> Self {
        self.regions.push(PendingRegion::Concrete { base, size });
        self
    }

    pub fn add_symbolic_region(mut self, base: u64, size: u64) -> Self {
        self.regions.push(PendingRegion::Symbolic { base, size });
        self
    }

    pub fn add_read_only_region(mut self, base: u64, size: u64) -> Self {
        self.regions.push(PendingRegion::ReadOnly { base, size });
        self
    }

    pub fn add_excluded_region(mut self, base: u64, size: u64) -> Self {
        self.regions.push(PendingRegion::Excluded { base, size });
        self
    }

    pub fn set_clint_enabled(mut self, enabled: bool) -> Self {
        self.clint_enabled = enabled;
        self
    }

    pub fn set_clint_params(mut self, base: u64, size: u64) -> Self {
        self.clint_base = base;
        self.clint_size = size;
        self
    }

    pub fn with_identity_mapping(mut self, page_table_base: u64) -> Result<Self, String> {
        self.page_table_config = Some(PageTableConfig {
            mode: PageTableMode::SV39,
            preset: PageTablePreset::Identity,
            base: page_table_base,
            page_size: 4096,
            offset: None,
            protected_ranges: None,
        });
        Ok(self)
    }

    pub fn with_offset_mapping(mut self, page_table_base: u64, offset: u64) -> Result<Self, String> {
        self.page_table_config = Some(PageTableConfig {
            mode: PageTableMode::SV39,
            preset: PageTablePreset::Offset,
            base: page_table_base,
            page_size: 4096,
            offset: Some(offset as i64),
            protected_ranges: None,
        });
        Ok(self)
    }

    pub fn with_protected_mapping(
        mut self,
        page_table_base: u64,
        protected_ranges: Vec<ProtectedRange>,
    ) -> Result<Self, String> {
        self.page_table_config = Some(PageTableConfig {
            mode: PageTableMode::SV39,
            preset: PageTablePreset::ProtectedLinear,
            base: page_table_base,
            page_size: 4096,
            offset: None,
            protected_ranges: Some(protected_ranges),
        });
        Ok(self)
    }

    pub fn with_symbolic_mapping(mut self, page_table_base: u64) -> Result<Self, String> {
        self.page_table_config = Some(PageTableConfig {
            mode: PageTableMode::SV39,
            preset: PageTablePreset::SymbolicMapping,
            base: page_table_base,
            page_size: 4096,
            offset: None,
            protected_ranges: None,
        });
        Ok(self)
    }

    pub fn page_table_config(mut self, config: PageTableConfig) -> Self {
        self.page_table_config = Some(config);
        self
    }

    pub fn clint(mut self, enabled: bool) -> Self {
        self.clint_enabled = enabled;
        self
    }

    pub fn clint_with_params(mut self, enabled: bool, base: u64, size: u64) -> Self {
        self.clint_enabled = enabled;
        self.clint_base = base;
        self.clint_size = size;
        self
    }

    pub fn build(self) -> Result<Memory<B>, String> {
        let mut ranges: Vec<(&str, Range<u64>)> = Vec::new();

        for region in &self.regions {
            let (label, base, size) = match region {
                PendingRegion::Concrete { base, size } => ("concrete", *base, *size),
                PendingRegion::Symbolic { base, size } => ("symbolic", *base, *size),
                PendingRegion::ReadOnly { base, size } => ("read_only", *base, *size),
                PendingRegion::Excluded { base, size } => ("excluded", *base, *size),
            };
            let end = base
                .checked_add(size)
                .ok_or_else(|| format!("{} region at 0x{:x} with size 0x{:x} overflows", label, base, size))?;
            ranges.push((label, base..end));
        }

        if self.clint_enabled {
            if self.clint_size == 0 {
                return Err("CLINT size must be greater than 0".to_string());
            }
            let clint_end =
                self.clint_base.checked_add(self.clint_size).ok_or_else(|| "CLINT address range overflows")?;
            ranges.push(("clint", self.clint_base..clint_end));
        }

        if let Some(ref config) = self.page_table_config {
            self.validate_page_table_config(config)?;
            let pt_end = config
                .base
                .checked_add(self.page_table_size(config))
                .ok_or_else(|| "page table address range overflows".to_string())?;
            ranges.push(("page table", config.base..pt_end));
        }

        let mut sorted: Vec<(&str, Range<u64>)> = ranges;
        sorted.sort_by_key(|(_, r)| r.start);

        for pair in sorted.windows(2) {
            let (prev_label, prev_range) = &pair[0];
            let (curr_label, curr_range) = &pair[1];
            if prev_range.end > curr_range.start {
                return Err(format!(
                    "overlapping regions: {} [0x{:x}, 0x{:x}) and {} [0x{:x}, 0x{:x})",
                    prev_label, prev_range.start, prev_range.end, curr_label, curr_range.start, curr_range.end
                ));
            }
        }

        let mut memory = Memory::new();

        for region in &self.regions {
            match region {
                PendingRegion::Concrete { base, size } => {
                    memory.add_zero_region(*base..base + size);
                }
                PendingRegion::Symbolic { base, size } => {
                    memory.add_symbolic_region(*base..base + size);
                }
                PendingRegion::ReadOnly { base, size } => {
                    memory.add_symbolic_code_region(*base..base + size);
                }
                PendingRegion::Excluded { base, size } => {
                    memory.add_excluded_region(*base..base + size);
                }
            }
        }

        if self.clint_enabled {
            memory.add_zero_region(self.clint_base..self.clint_base + self.clint_size);
        }

        if let Some(ref config) = self.page_table_config {
            match config.preset {
                PageTablePreset::Identity => self.populate_identity_mapping(config, &mut memory)?,
                PageTablePreset::Offset => self.populate_offset_mapping(config, &mut memory)?,
                PageTablePreset::ProtectedLinear => self.populate_protected_mapping(config, &mut memory)?,
                PageTablePreset::SymbolicMapping => self.populate_symbolic_mapping(config, &mut memory)?,
            }
        }

        Ok(memory)
    }

    fn populate_identity_mapping(&self, config: &PageTableConfig, memory: &mut Memory<B>) -> Result<(), String> {
        self.validate_page_table_config(config)?;
        match config.mode {
            PageTableMode::SV39 => self
                .populate_sv39_tables(config, |vpn1| Ok(self.default_leaf_pte(vpn1 << 21)))
                .map(|region| memory.add_region(region)),
            PageTableMode::SV48 => self
                .populate_sv48_tables(config, |vpn1| Ok(self.default_leaf_pte(vpn1 << 21)))
                .map(|region| memory.add_region(region)),
        }
    }

    fn populate_offset_mapping(&self, config: &PageTableConfig, memory: &mut Memory<B>) -> Result<(), String> {
        self.validate_page_table_config(config)?;
        let offset = config.offset.ok_or_else(|| "offset mapping requires offset field".to_string())?;
        if offset % (1 << 21) != 0 {
            return Err(format!("offset 0x{:x} must be 2MiB aligned for megapage mapping", offset));
        }
        match config.mode {
            PageTableMode::SV39 => self
                .populate_sv39_tables(config, |vpn1| {
                    let pa = (vpn1 << 21).wrapping_add(offset as u64);
                    Ok(self.default_leaf_pte(pa))
                })
                .map(|region| memory.add_region(region)),
            PageTableMode::SV48 => self
                .populate_sv48_tables(config, |vpn1| {
                    let pa = (vpn1 << 21).wrapping_add(offset as u64);
                    Ok(self.default_leaf_pte(pa))
                })
                .map(|region| memory.add_region(region)),
        }
    }

    fn populate_protected_mapping(&self, config: &PageTableConfig, memory: &mut Memory<B>) -> Result<(), String> {
        self.validate_page_table_config(config)?;
        match config.mode {
            PageTableMode::SV39 => self
                .populate_sv39_tables(config, |vpn1| {
                    let va = vpn1 << 21;
                    let flags = self.flags_for_va(config, va)?;
                    Ok(RiscvPte::new(self.target.ppn_from_pa(va), flags))
                })
                .map(|region| memory.add_region(region)),
            PageTableMode::SV48 => self
                .populate_sv48_tables(config, |vpn1| {
                    let va = vpn1 << 21;
                    let flags = self.flags_for_va(config, va)?;
                    Ok(RiscvPte::new(self.target.ppn_from_pa(va), flags))
                })
                .map(|region| memory.add_region(region)),
        }
    }

    fn populate_symbolic_mapping(&self, config: &PageTableConfig, memory: &mut Memory<B>) -> Result<(), String> {
        self.validate_page_table_config(config)?;
        let pt_size = match config.mode {
            PageTableMode::SV39 => self.sv39_table_size(),
            PageTableMode::SV48 => self.sv48_table_size(),
        };
        memory.add_symbolic_region(config.base..config.base + pt_size);
        Ok(())
    }

    /// SV39 two-level page table: L2(root) -> L1(megapage leaves, 2MiB each).
    /// Only L2 entry[0] is valid (non-leaf pointing to L1 table).
    /// L1 has 512 leaf PTEs covering virtual addresses 0..1GiB.
    fn populate_sv39_tables<F>(&self, config: &PageTableConfig, mut pte_for_vpn1: F) -> Result<Region<B>, String>
    where
        F: FnMut(u64) -> Result<RiscvPte, String>,
    {
        let l1_base = config
            .base
            .checked_add(self.target.page_table_size())
            .ok_or_else(|| "SV39 L1 table address overflows".to_string())?;

        let mut pte_bytes = HashMap::new();

        // L2 (root) table: entry[0] = non-leaf pointer to L1, rest invalid (zero)
        let l2_pte = RiscvPte::new(self.target.ppn_from_pa(l1_base), self.target.pte_v());
        for (i, &byte) in l2_pte.to_bytes().iter().enumerate() {
            pte_bytes.insert(config.base + i as u64, byte);
        }

        // L1 table: 512 leaf PTEs, each mapping a 2MiB megapage
        for vpn1 in 0..self.target.ptes_per_level() {
            let bytes = pte_for_vpn1(vpn1)?.to_bytes();
            let addr = l1_base + vpn1 * self.target.pte_size();
            for (i, &byte) in bytes.iter().enumerate() {
                pte_bytes.insert(addr + i as u64, byte);
            }
        }

        Ok(Region::Concrete(config.base..config.base + self.sv39_table_size(), Arc::new(pte_bytes)))
    }

    /// SV48 three-level page table: L3(root) -> L2 -> L1(megapage leaves, 2MiB each).
    /// L3 entry[0] -> L2 table, L2 entry[0] -> L1 table.
    /// L1 has 512 leaf PTEs covering virtual addresses 0..1GiB.
    fn populate_sv48_tables<F>(&self, config: &PageTableConfig, mut pte_for_vpn1: F) -> Result<Region<B>, String>
    where
        F: FnMut(u64) -> Result<RiscvPte, String>,
    {
        let l2_base = config
            .base
            .checked_add(self.target.page_table_size())
            .ok_or_else(|| "SV48 L2 table address overflows".to_string())?;
        let l1_base = l2_base
            .checked_add(self.target.page_table_size())
            .ok_or_else(|| "SV48 L1 table address overflows".to_string())?;

        let mut pte_bytes = HashMap::new();

        // L3 (root) table: entry[0] = non-leaf pointer to L2, rest invalid (zero)
        let l3_pte = RiscvPte::new(self.target.ppn_from_pa(l2_base), self.target.pte_v());
        for (i, &byte) in l3_pte.to_bytes().iter().enumerate() {
            pte_bytes.insert(config.base + i as u64, byte);
        }

        // L2 table: entry[0] = non-leaf pointer to L1, rest invalid (zero)
        let l2_pte = RiscvPte::new(self.target.ppn_from_pa(l1_base), self.target.pte_v());
        for (i, &byte) in l2_pte.to_bytes().iter().enumerate() {
            pte_bytes.insert(l2_base + i as u64, byte);
        }

        // L1 table: 512 leaf PTEs, each mapping a 2MiB megapage
        for vpn1 in 0..self.target.ptes_per_level() {
            let bytes = pte_for_vpn1(vpn1)?.to_bytes();
            let addr = l1_base + vpn1 * self.target.pte_size();
            for (i, &byte) in bytes.iter().enumerate() {
                pte_bytes.insert(addr + i as u64, byte);
            }
        }

        Ok(Region::Concrete(config.base..config.base + self.sv48_table_size(), Arc::new(pte_bytes)))
    }

    fn flags_for_va(&self, config: &PageTableConfig, va: u64) -> Result<u64, String> {
        if let Some(ref ranges) = config.protected_ranges {
            for range in ranges {
                let end = range.base.checked_add(range.size).ok_or_else(|| {
                    format!("protected range at 0x{:x} with size 0x{:x} overflows", range.base, range.size)
                })?;
                let page_end = va + self.l1_megapage_size();
                if va < end && page_end > range.base {
                    return self.parse_pte_flags(&range.flags);
                }
            }
        }

        Ok(self.default_leaf_flags())
    }

    fn parse_pte_flags(&self, flags: &str) -> Result<u64, String> {
        let mut pte_flags = self.target.pte_v() | self.target.pte_a() | self.target.pte_d();
        for flag in flags.chars() {
            match flag {
                'r' => pte_flags |= self.target.pte_r(),
                'w' => pte_flags |= self.target.pte_w(),
                'x' => pte_flags |= self.target.pte_x(),
                'u' => pte_flags |= self.target.pte_u(),
                _ => return Err(format!("unknown protected range PTE flag '{}'", flag)),
            }
        }
        if pte_flags & self.target.pte_w() != 0 && pte_flags & self.target.pte_r() == 0 {
            return Err("PTE flags 'w' requires 'r' (W=1,R=0 is reserved in RISC-V)".to_string());
        }
        Ok(pte_flags)
    }

    fn default_leaf_pte(&self, pa: u64) -> RiscvPte {
        RiscvPte::new(self.target.ppn_from_pa(pa), self.default_leaf_flags())
    }

    fn default_leaf_flags(&self) -> u64 {
        self.target.pte_v()
            | self.target.pte_r()
            | self.target.pte_w()
            | self.target.pte_x()
            | self.target.pte_u()
            | self.target.pte_a()
            | self.target.pte_d()
    }

    fn validate_page_table_config(&self, config: &PageTableConfig) -> Result<(), String> {
        if config.base % 4096 != 0 {
            return Err(format!("page_table_config.base 0x{:x} must be 4KiB aligned", config.base));
        }
        Ok(())
    }

    fn page_table_size(&self, config: &PageTableConfig) -> u64 {
        match config.mode {
            PageTableMode::SV39 => self.sv39_table_size(),
            PageTableMode::SV48 => self.sv48_table_size(),
        }
    }

    fn sv39_table_size(&self) -> u64 {
        2 * self.target.page_table_size()
    }

    fn sv48_table_size(&self) -> u64 {
        3 * self.target.page_table_size()
    }

    fn l1_megapage_size(&self) -> u64 {
        self.target.ptes_per_level() * self.target.page_size()
    }
}

/// solve-state 内存装配的可选兜底：`add_default_ram=true` 且配置未声明任何
/// `Region::Symbolic` 区域时补一个默认符号 RAM 区域。
///
/// 零配置的语义是**彻底全符号化**：数组内存模型（`memory_model::SeqMemory`）下地址与数组内容全部自由，可满足性不依赖区域
/// （写侧空 OR 链折叠成 `false` 的 bug 已修复），因此默认**不再**隐式补区域。
/// `ISLA_RISCV_DEFAULT_SYM_RAM=1`（`default_sym_ram_enabled`）显式要求时才补，
/// 范围与 riscv64_difftest_mem.toml 的 sym_ram 对齐（0x80000000 起 256MB），
/// 供 difftest 重放在未配置 `[[memory_regions]]` 时把访存地址圈进常规 RAM。
/// 已配置符号区域时保持不变；默认范围与既有区域重叠属于配置错误，直接
/// panic 提示显式声明 `[[memory_regions]]`。
pub fn ensure_solve_state_memory<B: BV>(mut memory: Memory<B>, add_default_ram: bool) -> Memory<B> {
    if !add_default_ram {
        return memory;
    }
    if memory.regions().iter().any(|region| matches!(region, Region::Symbolic(_))) {
        return memory;
    }
    const DEFAULT_SYMBOLIC_RAM_BASE: u64 = 0x8000_0000;
    const DEFAULT_SYMBOLIC_RAM_SIZE: u64 = 0x1000_0000;
    let default_range = DEFAULT_SYMBOLIC_RAM_BASE..DEFAULT_SYMBOLIC_RAM_BASE + DEFAULT_SYMBOLIC_RAM_SIZE;
    let overlaps = memory.regions().iter().any(|region| {
        region.region_range().start < default_range.end && default_range.start < region.region_range().end
    });
    if overlaps {
        panic!(
            "solve-state 默认符号 RAM 区域 [0x{:x}, 0x{:x}) 与配置的内存区域重叠，请在配置中显式声明 [[memory_regions]] 的 symbolic 区域",
            default_range.start, default_range.end
        );
    }
    memory.add_symbolic_region(default_range);
    memory
}

/// 环境变量 `ISLA_RISCV_DEFAULT_SYM_RAM` 是否要求 solve-state 补默认符号 RAM。
///
/// 默认关闭（尊重零配置 = 彻底全符号化的设计语义）；`1`/`true`/`on`（大小写
/// 不敏感）开启，供 difftest 重放等需要固定 RAM 竞技场的场景显式声明。
pub fn default_sym_ram_enabled() -> bool {
    let value = match std::env::var("ISLA_RISCV_DEFAULT_SYM_RAM") {
        Ok(value) => value,
        Err(std::env::VarError::NotPresent) => return false,
        Err(err) => panic!("读取环境变量 ISLA_RISCV_DEFAULT_SYM_RAM 失败: {}", err),
    };
    match value.to_ascii_lowercase().as_str() {
        "1" | "true" | "on" => true,
        "0" | "false" | "off" => false,
        other => panic!("ISLA_RISCV_DEFAULT_SYM_RAM 仅支持 1/true/on 或 0/false/off，实际为 '{}'", other),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::target::RV64;
    use isla_lib::bitvector::b64::B64;

    use isla_lib::memory::Region;

    fn has_concrete_region(memory: &Memory<B64>, base: u64, size: u64) -> bool {
        memory.regions().iter().any(
            |region| matches!(region, Region::Concrete(range, _) if range.start == base && range.end == base + size),
        )
    }

    fn has_symbolic_region(memory: &Memory<B64>, base: u64, size: u64) -> bool {
        memory
            .regions()
            .iter()
            .any(|region| matches!(region, Region::Symbolic(range) if range.start == base && range.end == base + size))
    }

    fn has_excluded_region(memory: &Memory<B64>, base: u64, size: u64) -> bool {
        memory
            .regions()
            .iter()
            .any(|region| matches!(region, Region::Excluded(range) if range.start == base && range.end == base + size))
    }

    /// 判死区域构造：`add_excluded_region` 产出 `Region::Excluded`，与
    /// concrete/symbolic 区域并存。
    #[test]
    fn excluded_region_builds_and_coexists() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64)
            .add_concrete_region(0x8000_0000, 0x1000)
            .add_symbolic_region(0x9000_0000, 0x2000)
            .add_excluded_region(0x0200_0000, 0x0200_0000)
            .set_clint_enabled(false)
            .build()
            .unwrap();

        assert_eq!(memory.regions().len(), 3);
        assert!(has_concrete_region(&memory, 0x8000_0000, 0x1000));
        assert!(has_symbolic_region(&memory, 0x9000_0000, 0x2000));
        assert!(has_excluded_region(&memory, 0x0200_0000, 0x0200_0000), "应构造出 MMIO 判死区域");
        assert_eq!(memory.region_name_at(0x0300_0000), "excluded", "判死区域命名应可用于事件标注");
    }

    /// 判死区域与其他区域重叠属于配置错误，构建直接失败（与既有重叠校验一致）。
    #[test]
    fn excluded_region_overlap_rejected() {
        let rv64: RV64<B64> = RV64::default();
        let result = MemoryBuilder::<B64>::new(&rv64)
            .add_symbolic_region(0x1000, 0x2000)
            .add_excluded_region(0x2000, 0x1000)
            .set_clint_enabled(false)
            .build();
        assert!(result.is_err(), "判死区域与 symbolic 区域重叠应构建失败");
    }

    /// 默认 CLINT 与判死段重叠同样拒绝——演示配置需显式 clint_enabled=false
    /// 或收缩判死段边界（见 configs/riscv64_difftest_mem_excluded.toml）。
    #[test]
    fn excluded_region_overlap_clint_rejected() {
        let rv64: RV64<B64> = RV64::default();
        // CLINT 默认 [0x2000000,0x20c0000) 落在判死段 [0x02000000,0x04000000) 内
        let result = MemoryBuilder::<B64>::new(&rv64).add_excluded_region(0x0200_0000, 0x0200_0000).build();
        assert!(result.is_err(), "判死段包住默认 CLINT 应构建失败");
    }

    #[test]
    fn new_builder_defaults() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> = MemoryBuilder::new(&rv64);
        let memory = builder.build().unwrap();

        assert_eq!(memory.regions().len(), 1);
        assert!(has_concrete_region(&memory, 0x2000000, 0xc0000));
    }

    /// 零配置（默认 difftest 配置只有 CLINT concrete 区域）不再
    /// 隐式补默认符号 RAM——数组模型下地址与数组内容全部符号化，可满足性不
    /// 依赖区域。早期实现曾默认补 RAM 救活访存路径，当时的写侧空 OR 链折叠
    /// bug（空 Symbolic 区域集被折成 `false` 判死写路径）已在 memory_model
    /// 的 `region_address_constraint` 修复，因此默认关闭改为显式开关。
    #[test]
    fn ensure_solve_state_memory_默认不补ram尊重零配置() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64).build().unwrap();
        assert!(!memory.regions().iter().any(|r| matches!(r, Region::Symbolic(_))), "默认配置内存应无符号区域");

        let memory = ensure_solve_state_memory(memory, false);
        assert!(
            !memory.regions().iter().any(|r| matches!(r, Region::Symbolic(_))),
            "默认（开关关闭）不应隐式补符号 RAM"
        );
        assert!(has_concrete_region(&memory, 0x2000000, 0xc0000), "原有 CLINT concrete 区域保留");
    }

    /// 开关打开且未配置符号区域时补与 riscv64_difftest_mem.toml 的 sym_ram
    /// 对齐的默认 RAM（difftest 重放兜底，经 ISLA_RISCV_DEFAULT_SYM_RAM=1 开启）。
    #[test]
    fn ensure_solve_state_memory_开关打开时补默认ram() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64).build().unwrap();

        let memory = ensure_solve_state_memory(memory, true);
        assert!(has_symbolic_region(&memory, 0x8000_0000, 0x1000_0000), "开关打开时应补默认符号 RAM");
        assert!(has_concrete_region(&memory, 0x2000000, 0xc0000), "原有 CLINT concrete 区域保留");
    }

    /// 配置已声明符号区域（如 riscv64_difftest_mem.toml 的 sym_ram）时装配应保持不变
    /// （无论开关状态，都不重复追加）。
    #[test]
    fn ensure_solve_state_memory_已有符号区域时不变() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64).add_symbolic_region(0x9000_0000, 0x2000).build().unwrap();

        let memory = ensure_solve_state_memory(memory, true);
        assert_eq!(memory.regions().len(), 2, "不应重复追加区域");
        assert!(has_symbolic_region(&memory, 0x9000_0000, 0x2000));
    }

    #[test]
    fn builder_chaining() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> = MemoryBuilder::new(&rv64)
            .add_concrete_region(0x8000_0000, 0x1000)
            .add_symbolic_region(0x9000_0000, 0x2000)
            .set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert_eq!(memory.regions().len(), 2);
        assert!(has_concrete_region(&memory, 0x8000_0000, 0x1000));
        assert!(has_symbolic_region(&memory, 0x9000_0000, 0x2000));
    }

    #[test]
    fn identity_mapping_creates_config() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> =
            MemoryBuilder::new(&rv64).with_identity_mapping(0x1_0000).unwrap().set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert_eq!(memory.regions().len(), 1);
        assert!(has_concrete_region(&memory, 0x1_0000, 2 * rv64.page_table_size()));
    }

    #[test]
    fn offset_mapping_config() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> =
            MemoryBuilder::new(&rv64).with_offset_mapping(0x1_0000, 0x1000_0000).unwrap().set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert_eq!(memory.regions().len(), 1);
        assert!(has_concrete_region(&memory, 0x1_0000, 2 * rv64.page_table_size()));
    }

    #[test]
    fn symbolic_mapping_config() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> =
            MemoryBuilder::new(&rv64).with_symbolic_mapping(0x1_0000).unwrap().set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert_eq!(memory.regions().len(), 1);
        assert!(has_symbolic_region(&memory, 0x1_0000, 2 * rv64.page_table_size()));
    }

    #[test]
    fn overlapping_regions_rejected() {
        let rv64: RV64<B64> = RV64::default();
        let result = MemoryBuilder::<B64>::new(&rv64)
            .add_concrete_region(0x1000, 0x2000)
            .add_concrete_region(0x2000, 0x1000)
            .set_clint_enabled(false)
            .build();

        assert!(result.is_err());
    }

    #[test]
    fn adjacent_regions_allowed() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64)
            .add_concrete_region(0x1000, 0x1000)
            .add_concrete_region(0x2000, 0x1000)
            .set_clint_enabled(false)
            .build()
            .unwrap();

        assert!(has_concrete_region(&memory, 0x1000, 0x1000));
        assert!(has_concrete_region(&memory, 0x2000, 0x1000));
    }

    #[test]
    fn protected_mapping_with_ranges() {
        let protected = vec![ProtectedRange { base: 0x8000_0000, size: 0x1000, flags: "rwx".to_string() }];
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> = MemoryBuilder::new(&rv64)
            .with_protected_mapping(0x1_0000, protected.clone())
            .unwrap()
            .set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert_eq!(protected.len(), 1);
        assert!(has_concrete_region(&memory, 0x1_0000, 2 * rv64.page_table_size()));
    }

    #[test]
    fn clint_disabled() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64).set_clint_enabled(false).build().unwrap();

        assert!(memory.regions().is_empty());
    }

    #[test]
    fn clint_custom_params() {
        let rv64: RV64<B64> = RV64::default();
        let memory = MemoryBuilder::<B64>::new(&rv64).clint_with_params(true, 0x3000_0000, 0x10000).build().unwrap();

        assert_eq!(memory.regions().len(), 1);
        assert!(has_concrete_region(&memory, 0x3000_0000, 0x10000));
    }

    #[test]
    fn pte_flags_in_page_table() {
        let rv64: RV64<B64> = RV64::default();
        let pte = RiscvPte::new(
            rv64.ppn_from_pa(0x8000_0000),
            rv64.pte_v() | rv64.pte_r() | rv64.pte_w() | rv64.pte_x() | rv64.pte_a() | rv64.pte_d() | rv64.pte_u(),
        );

        assert!(pte.is_valid());
        assert!(pte.has_read());
        assert!(pte.has_write());
        assert!(pte.has_execute());
    }

    #[test]
    fn sv39_table_size_is_two_pages() {
        let rv64: RV64<B64> = RV64::default();
        let config = PageTableConfig {
            mode: PageTableMode::SV39,
            preset: PageTablePreset::Identity,
            base: 0x1_0000,
            page_size: 4096,
            offset: None,
            protected_ranges: None,
        };

        let builder = MemoryBuilder::<B64>::new(&rv64);
        assert_eq!(builder.page_table_size(&config), 2 * rv64.page_table_size());
        assert_eq!(2 * rv64.page_table_size(), 8192);
    }

    #[test]
    fn sv48_table_size_is_three_pages() {
        let rv64: RV64<B64> = RV64::default();
        let config = PageTableConfig {
            mode: PageTableMode::SV48,
            preset: PageTablePreset::Identity,
            base: 0x1_0000,
            page_size: 4096,
            offset: None,
            protected_ranges: None,
        };

        let builder = MemoryBuilder::<B64>::new(&rv64);
        assert_eq!(builder.page_table_size(&config), 3 * rv64.page_table_size());
        assert_eq!(3 * rv64.page_table_size(), 12288);
    }

    #[test]
    fn build_identity_mapping_includes_page_table() {
        let rv64: RV64<B64> = RV64::default();
        let builder: MemoryBuilder<B64> =
            MemoryBuilder::new(&rv64).with_identity_mapping(0x1_0000).unwrap().set_clint_enabled(false);
        let memory = builder.build().unwrap();

        assert!(has_concrete_region(&memory, 0x1_0000, 2 * rv64.page_table_size()));
        assert_eq!(memory.region_name_at(0x1_0000), "concrete");
    }

    fn has_symbolic_code_region(memory: &Memory<B64>, base: u64, size: u64) -> bool {
        memory.regions().iter().any(
            |region| matches!(region, Region::SymbolicCode(range) if range.start == base && range.end == base + size),
        )
    }

    #[test]
    fn pma_code_and_forbidden_single_source_memory_and_layout() {
        use crate::isarch::isa::{
            riscv::{
                pma::{PmaAtomicSupport, PmaBacking, PmaMisalignedFault, PmaReservability},
                Riscv64Isa,
            },
            FuzzIsa,
        };
        use crate::isarch::target::riscv::{install_seq_memory, RiscvPlatformConfig};
        use isla_lib::{
            error::ExecError,
            ir::Val,
            smt::{
                smtlib::{bits64, Exp, Ty},
                Config, Context, ReadOpts, SmtResult, Solver, WriteOpts,
            },
            source_loc::SourceLoc,
        };

        let toml_text = r#"
clint_enabled = false

[const_primops]
sys_pmp_count = "0 : %i64"
sys_pmp_grain = "0 : %i64"
plat_enable_misaligned_access = true

[platform.harness]
reserved = ["0x80000000", "0x80100000"]
payload_addr = "0x80001000"

[[pma_regions]]
name = "denied_mmio"
base = "0x10000000"
size = "0x00100000"
attr = "mmio"
backing = "denied"

[[pma_regions]]
name = "forbidden_hole"
base = "0x20000000"
size = "0x00100000"
attr = "forbidden"

[[pma_regions]]
name = "excluded_alias"
base = "0x30000000"
size = "0x00100000"
attr = "excluded"

[[pma_regions]]
name = "code_rom"
base = "0x40000000"
size = "0x00100000"
attr = "code"

[[pma_regions]]
name = "dram"
base = "0x80000000"
size = "0x10000000"
attr = "ram"
"#;
        let merged: toml::Value = toml_text.parse().unwrap();
        let platform = RiscvPlatformConfig::from_merged_toml(&merged).unwrap();
        let pma_regions = platform.pma_regions.as_ref().unwrap();
        assert_eq!(pma_regions.len(), 5);

        let by_name = |name: &str| pma_regions.iter().find(|r| r.name == name).unwrap();
        let code = by_name("code_rom");
        assert!(!code.forbidden);
        assert_eq!(
            (
                code.attributes.readable,
                code.attributes.writable,
                code.attributes.executable,
                code.attributes.cacheable,
                code.attributes.coherent,
                code.attributes.read_idempotent,
                code.attributes.write_idempotent,
                code.attributes.supports_cbo_zzero,
                code.attributes.misaligned_fault,
                code.attributes.reservability,
                code.attributes.atomic_support,
                code.attributes.include_in_device_tree,
            ),
            (
                true,
                false,
                true,
                true,
                true,
                true,
                false,
                false,
                PmaMisalignedFault::NoFault,
                PmaReservability::None,
                PmaAtomicSupport::None,
                true,
            )
        );
        for name in ["forbidden_hole", "excluded_alias"] {
            let r = by_name(name);
            assert!(r.forbidden, "{name} 必须标记 forbidden");
            // zpma_regions 侧放行到 SeqMemory 的 Region::Excluded 直接判死 UNSAT，不抢先产生 Access Fault。
            assert_eq!(
                (
                    r.attributes.readable,
                    r.attributes.writable,
                    r.attributes.executable,
                    r.attributes.misaligned_fault,
                    r.attributes.atomic_support,
                ),
                (true, true, true, PmaMisalignedFault::NoFault, PmaAtomicSupport::CasQ)
            );
        }
        let denied = by_name("denied_mmio");
        assert!(denied.forbidden);
        assert_eq!(denied.backing, Some(PmaBacking::Denied));
        assert!(!denied.attributes.cacheable);

        // 1. MemoryBuilder 自动从 [[pma_regions]] + [platform.harness].reserved 派生内存模型。
        let mut rv64: RV64<B64> = RV64::default();
        rv64.platform = platform;
        let mut memory = MemoryBuilder::<B64>::from_memory_regions(&rv64, None).unwrap().build().unwrap();
        assert_eq!(memory.regions().len(), 5);
        assert!(has_excluded_region(&memory, 0x1000_0000, 0x0010_0000));
        assert!(has_excluded_region(&memory, 0x2000_0000, 0x0010_0000));
        assert!(has_excluded_region(&memory, 0x3000_0000, 0x0010_0000));
        assert!(has_symbolic_code_region(&memory, 0x4000_0000, 0x0010_0000));
        assert!(has_excluded_region(&memory, 0x8000_0000, 0x0010_0000));

        // 2. 用真实 Z3 求解验证：code 区允许读/取指、拦截写；forbidden/denied 区读写全部 UNSAT（直接排除，0 路径）。
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        install_seq_memory(&mut memory, 64, &mut solver);

        assert!(memory
            .read(Val::Unit, Val::Bits(B64::new(0x4000_0100, 64)), Val::I128(4), &mut solver, false, ReadOpts::ifetch())
            .is_ok());
        assert!(memory
            .read(
                Val::Unit,
                Val::Bits(B64::new(0x4000_0100, 64)),
                Val::I128(4),
                &mut solver,
                false,
                ReadOpts::default()
            )
            .is_ok());
        assert!(matches!(
            memory.write(
                Val::Unit,
                Val::Bits(B64::new(0x4000_0100, 64)),
                Val::Bits(B64::new(0x1234_5678, 64)),
                &mut solver,
                None,
                WriteOpts::default()
            ),
            Err(ExecError::BadWrite("read-only code memory region"))
        ));
        assert!(matches!(
            memory.write(
                Val::Unit,
                Val::Bits(B64::new(0x8000_1000, 64)),
                Val::Bits(B64::new(0x1234_5678, 64)),
                &mut solver,
                None,
                WriteOpts::default()
            ),
            Err(ExecError::BadWrite(_))
        ));
        // 符号写指向 code 区必须被拦截（SMT UNSAT -> BadWrite）。
        let mut code_write_solver = Solver::<B64>::new(&ctx);
        let mut mem_cw = MemoryBuilder::<B64>::from_memory_regions(&rv64, None).unwrap().build().unwrap();
        install_seq_memory(&mut mem_cw, 64, &mut code_write_solver);
        let cw_addr = code_write_solver.declare_const(Ty::BitVec(64), loc);
        code_write_solver.assert(Exp::Eq(Box::new(Exp::Var(cw_addr)), Box::new(bits64(0x4000_0200, 64))));
        assert!(matches!(
            mem_cw.write(
                Val::Unit,
                Val::Symbolic(cw_addr),
                Val::Bits(B64::new(0x11, 64)),
                &mut code_write_solver,
                None,
                WriteOpts::default()
            ),
            Err(ExecError::BadWrite(_))
        ));
        assert_eq!(code_write_solver.check_sat(loc), SmtResult::Unsat);

        // forbidden 与 backing="denied" 区：具体读/写与符号读/写全部 UNSAT（不是 Access Fault）。
        for addr in [0x1000_0000u64, 0x2000_0000, 0x3000_0000] {
            let mut s_read = Solver::<B64>::new(&ctx);
            let mut mem_r = MemoryBuilder::<B64>::from_memory_regions(&rv64, None).unwrap().build().unwrap();
            install_seq_memory(&mut mem_r, 64, &mut s_read);
            assert!(matches!(
                mem_r.read(
                    Val::Unit,
                    Val::Bits(B64::new(addr, 64)),
                    Val::I128(4),
                    &mut s_read,
                    false,
                    ReadOpts::default()
                ),
                Err(ExecError::BadRead(_))
            ));
            let sym_r = s_read.declare_const(Ty::BitVec(64), loc);
            s_read.assert(Exp::Eq(Box::new(Exp::Var(sym_r)), Box::new(bits64(addr, 64))));
            let sym_read_res =
                mem_r.read(Val::Unit, Val::Symbolic(sym_r), Val::I128(4), &mut s_read, false, ReadOpts::default());
            assert!(matches!(sym_read_res, Err(ExecError::BadRead(_))), "符号读 forbidden/denied {addr:#x} 必须被判死");
            assert_eq!(s_read.check_sat(loc), SmtResult::Unsat, "符号读 forbidden/denied {addr:#x} 必须 UNSAT");

            let mut s_write = Solver::<B64>::new(&ctx);
            let mut mem_w = MemoryBuilder::<B64>::from_memory_regions(&rv64, None).unwrap().build().unwrap();
            install_seq_memory(&mut mem_w, 64, &mut s_write);
            let sym_w = s_write.declare_const(Ty::BitVec(64), loc);
            s_write.assert(Exp::Eq(Box::new(Exp::Var(sym_w)), Box::new(bits64(addr, 64))));
            let sym_write_res = mem_w.write(
                Val::Unit,
                Val::Symbolic(sym_w),
                Val::Bits(B64::new(0x22, 64)),
                &mut s_write,
                None,
                WriteOpts::default(),
            );
            assert!(
                matches!(sym_write_res, Err(ExecError::BadWrite(_))),
                "符号写 forbidden/denied {addr:#x} 必须被判死"
            );
            assert_eq!(s_write.check_sat(loc), SmtResult::Unsat, "符号写 forbidden/denied {addr:#x} 必须 UNSAT");
        }

        // 3. Fuzz 侧 MemoryLayoutConstraint 与 MemoryBuilder 保持单一事实来源一致。
        let harness = merged.get("platform").unwrap().get("harness").unwrap();
        let replay = Riscv64Isa::replay_config(&merged, harness).unwrap();
        let layout = Riscv64Isa::with_replay(replay).memory_layout_constraint().unwrap();
        assert_eq!(layout.allowed_ram_ranges, vec![(0x8000_0000, 0x9000_0000)]);
        assert_eq!(layout.read_only_ranges, vec![(0x4000_0000, 0x4010_0000)]);
        assert_eq!(
            layout.excluded_ranges,
            vec![
                (0x3000_0000, 0x3010_0000),
                (0x2000_0000, 0x2010_0000),
                (0x1000_0000, 0x1010_0000),
                (0x8000_0000, 0x8010_0000),
            ]
        );
    }

    #[test]
    fn from_memory_regions_rejects_overlap_symbolic_size_and_unaligned_derived_regions() {
        use crate::isarch::target::riscv::RiscvPlatformConfig;
        use isla_lib::config::MemoryRegionConfig;

        // 1. forbidden 区域使用 symbolic size 必须返回 Err。
        let sym_forbidden: toml::Value = r#"
clint_enabled = false
[[pma_regions]]
name = "sym_forb"
base = "0x20000000"
size = "symbolic"
attr = "forbidden"
"#
        .parse()
        .unwrap();
        let mut rv64 = RV64::<B64>::default();
        rv64.platform = RiscvPlatformConfig::from_merged_toml(&sym_forbidden).unwrap();
        let err = MemoryBuilder::<B64>::from_memory_regions(&rv64, None).err().unwrap();
        assert!(err.contains("symbolic size"), "{err}");

        // 2. 非 4K 对齐派生区域必须返回 Err。
        let unaligned: toml::Value = r#"
clint_enabled = false
[[pma_regions]]
name = "bad_code"
base = "0x40000100"
size = "0x1000"
attr = "code"
"#
        .parse()
        .unwrap();
        rv64.platform = RiscvPlatformConfig::from_merged_toml(&unaligned).unwrap();
        assert!(MemoryBuilder::<B64>::from_memory_regions(&rv64, None).is_err());

        // 3. 派生 Excluded 与显式 Symbolic 重叠必须返回 Err（严禁静默跳过）。
        let overlap_pma: toml::Value = r#"
clint_enabled = false
[[pma_regions]]
name = "forb"
base = "0x20000000"
size = "0x2000"
attr = "forbidden"
"#
        .parse()
        .unwrap();
        rv64.platform = RiscvPlatformConfig::from_merged_toml(&overlap_pma).unwrap();
        let explicit_sym = [MemoryRegionConfig {
            name: "ram".into(),
            base: 0x2000_0000,
            size: 0x2000,
            region_type: MemoryRegionType::Symbolic,
        }];
        let err = MemoryBuilder::<B64>::from_memory_regions(&rv64, Some(&explicit_sym)).err().unwrap();
        assert!(err.contains("重叠"), "{err}");

        // 4. 完全相同起止且同类型（均为 Excluded）允许去重不报错。
        let explicit_excl = [MemoryRegionConfig {
            name: "forb".into(),
            base: 0x2000_0000,
            size: 0x2000,
            region_type: MemoryRegionType::Excluded,
        }];
        let mem = MemoryBuilder::<B64>::from_memory_regions(&rv64, Some(&explicit_excl)).unwrap().build().unwrap();
        assert_eq!(mem.regions().len(), 1);
        assert!(has_excluded_region(&mem, 0x2000_0000, 0x2000));
    }
}
