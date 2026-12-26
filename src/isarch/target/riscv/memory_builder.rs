use std::ops::Range;

use super::pma::PmaSize;
use super::RISCV;
use isla_lib::bitvector::BV;
use isla_lib::config::{ISAConfig, MemoryRegionType};
use isla_lib::memory::{Memory, Region};

fn require_page_aligned(value: u64, context: &str) -> Result<(), String> {
    if value % 4096 != 0 {
        Err(format!("{context} must be page-aligned"))
    } else {
        Ok(())
    }
}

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
    regions: Vec<PendingRegion>,
    clint_enabled: bool,
    clint_base: u64,
    clint_size: u64,
    _marker: std::marker::PhantomData<&'a B>,
}

impl<'a, B: BV> MemoryBuilder<'a, B> {
    pub fn new(target: &'a dyn RISCV<B>) -> Self {
        MemoryBuilder {
            regions: Vec::new(),
            clint_enabled: target.clint_enabled(),
            clint_base: 0x2000000,
            clint_size: 0xc0000,
            _marker: std::marker::PhantomData,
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
                require_page_aligned(region.base, &format!("memory_regions.{}.base", region.name))?;
                require_page_aligned(region.size, &format!("memory_regions.{}.size", region.name))?;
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
            require_page_aligned(base, &format!("{label}.base"))?;
            require_page_aligned(size, &format!("{label}.size"))?;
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

        Ok(memory)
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
        let pte = crate::isarch::target::RiscvPte::new(
            rv64.ppn_from_pa(0x8000_0000),
            rv64.pte_v() | rv64.pte_r() | rv64.pte_w() | rv64.pte_x() | rv64.pte_a() | rv64.pte_d() | rv64.pte_u(),
        );

        assert!(pte.is_valid());
        assert!(pte.has_read());
        assert!(pte.has_write());
        assert!(pte.has_execute());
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
            Err(ExecError::Dead)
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
            Err(ExecError::Dead)
        ));
        // 符号写指向 code 区必须被拦截（SMT UNSAT -> ExecError::Dead）。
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
            Err(ExecError::Dead)
        ));
        assert_eq!(code_write_solver.check_sat(loc), SmtResult::Unsat);

        // forbidden 与 backing="denied" 区：具体读/写与符号读/写全部 UNSAT（判死，不是 Access Fault）。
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
                Err(ExecError::Dead)
            ));
            let sym_r = s_read.declare_const(Ty::BitVec(64), loc);
            s_read.assert(Exp::Eq(Box::new(Exp::Var(sym_r)), Box::new(bits64(addr, 64))));
            let sym_read_res =
                mem_r.read(Val::Unit, Val::Symbolic(sym_r), Val::I128(4), &mut s_read, false, ReadOpts::default());
            assert!(matches!(sym_read_res, Err(ExecError::Dead)), "符号读 forbidden/denied {addr:#x} 必须被判死");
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
            assert!(matches!(sym_write_res, Err(ExecError::Dead)), "符号写 forbidden/denied {addr:#x} 必须被判死");
            assert_eq!(s_write.check_sat(loc), SmtResult::Unsat, "符号写 forbidden/denied {addr:#x} 必须 UNSAT");
        }

        // 3. Fuzz 侧 MemoryLayoutConstraint 与 MemoryBuilder 保持单一事实来源一致。
        let harness = merged.get("platform").unwrap().get("harness").unwrap();
        let replay = Riscv64Isa::replay_config(&merged, harness).unwrap();
        let layout = Riscv64Isa::with_replay(replay).memory_layout_constraint().unwrap();
        assert_eq!(layout.allowed_ram_ranges, vec![(0x8000_0000, 0x9000_0000)]);
        assert_eq!(layout.read_only_ranges, Vec::<(u64, u64)>::new());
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
