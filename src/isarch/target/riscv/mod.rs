//! RISC-V target 的配置、模型初始化与已有 RV32／RV64 实现。
use super::*;
use isla_lib::log;
mod clause;
pub mod cva6;
pub(in crate::isarch) mod execution;
mod input_plan;
mod memory_builder;
mod memory_model;
mod page_table_config;
pub use memory_builder::MemoryBuilder;
pub use memory_model::{array_model_enabled, install_seq_memory};
pub use page_table_config::{PageTableConfig, PageTableMode, PageTablePreset, ProtectedRange};
mod platform;
pub mod pma;
mod pmp;
pub mod vector_primops;
pub(crate) use input_plan::{instruction_width_matches, INSTRUCTION_CODECS};
pub use platform::{configure_disabled_extensions, configure_excluded_accesses, RiscvPlatformConfig};
pub use pmp::{PmpConfig, PmpMode};

pub(super) fn reject_platform_config(merged: &toml::Value, target_name: &str) -> Result<(), String> {
    if merged.get("pma_regions").is_some() {
        return Err(format!("{} 不接受 RISC-V target 配置", target_name));
    }
    Ok(())
}

/// 旧版缓存清单只写 PMA 区域名，读取时补齐目标键。
pub(in crate::isarch) fn legacy_cache_bindings(
    manifest: &mut serde_json::Map<String, serde_json::Value>,
) -> Vec<(String, u32)> {
    let regions: Vec<(String, u32)> =
        serde_json::from_value(manifest.remove("pma_sizes").expect("旧缓存清单缺少区域绑定"))
            .expect("旧缓存区域绑定损坏");
    regions.into_iter().map(|(region, sym)| (format!("pma_regions.{region}.size"), sym)).collect()
}

fn is_vector_register_name(reg_name: &str) -> bool {
    reg_name.strip_prefix("vr").is_some_and(|suffix| !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()))
}

fn integer_let_from_lets<B: BV>(lets: &Bindings<B>, symtab: &Symtab, let_name: &str) -> i128 {
    let name =
        symtab.get(&zencode::encode(let_name)).unwrap_or_else(|| panic!("防御性编程：IR 中缺少 let {}", let_name));
    let value = lets.get(&name).unwrap_or_else(|| panic!("防御性编程：let {} 未初始化", let_name));
    match value {
        UVal::Init(Val::I64(value)) => *value as i128,
        UVal::Init(Val::I128(value)) => *value,
        UVal::Init(value) => panic!("防御性编程：let {} 不是整数值: {:?}", let_name, value),
        UVal::Uninit(ty) => panic!("防御性编程：let {} 仍未求值，类型 {:?}", let_name, ty),
    }
}

fn vector_register_width<B: BV>(name: &str, lets: &Bindings<B>, symtab: &Symtab) -> Option<u32> {
    is_vector_register_name(name)
        .then(|| u32::try_from(integer_let_from_lets(lets, symtab, "vlen")).expect("let vlen 必须是有效的位向量宽度"))
}

pub use super::super::isa::riscv::RiscvPte;

pub(in crate::isarch) fn encode_napot(base: u64, size: u64) -> u64 {
    (base >> 2) | ((size >> 3) - 1)
}

fn encode_pmpcfg_byte(mode: PmpMode, permissions: &str, locked: bool) -> u8 {
    let mode_bits = match mode {
        PmpMode::Tor => 0b01,
        PmpMode::Na4 => 0b10,
        PmpMode::Napot => 0b11,
    };

    let mut cfg = 0u8;
    if permissions.contains('r') {
        cfg |= 1 << 0;
    }
    if permissions.contains('w') {
        cfg |= 1 << 1;
    }
    if permissions.contains('x') {
        cfg |= 1 << 2;
    }
    cfg |= mode_bits << 3;
    if locked {
        cfg |= 1 << 7;
    }
    cfg
}

fn insert_register<B: BV>(
    symtab: &Symtab,
    default_registers: &mut HashMap<Name, Val<B>>,
    register_name: &str,
    value: Val<B>,
) -> Result<(), String> {
    if let Some(name) = symtab.get(&zencode::encode(register_name)) {
        default_registers.insert(name, value);
        Ok(())
    } else {
        Err(format!("Could not find register {} when applying PMP configuration", register_name))
    }
}

fn insert_symbolic_register<'ir, B: BV>(
    symtab: &Symtab,
    default_registers: &mut RegisterBindings<'ir, B>,
    shared_state: &SharedState<'ir, B>,
    register_name: &str,
    value: Val<B>,
) {
    if let Some(name) = symtab.get(&zencode::encode(register_name)) {
        default_registers.assign(name, value, shared_state);
    }
}

/// P3：是否保留 encdec 守卫外的编码变体（默认过滤）。故意测试保留编码
/// 的场景（非法编码的译码/trap 行为）设 `ISLA_RISCV_ALLOW_RESERVED_ENCODINGS=1`。
fn parse_allow_reserved_encodings(raw: Option<&str>) -> bool {
    match raw {
        None => false,
        Some("1") => true,
        Some("0") => false,
        Some(other) => panic!("ISLA_RISCV_ALLOW_RESERVED_ENCODINGS 仅支持 0 或 1，实际为 '{}'", other),
    }
}

fn allow_reserved_encodings() -> bool {
    match std::env::var("ISLA_RISCV_ALLOW_RESERVED_ENCODINGS") {
        Ok(value) => parse_allow_reserved_encodings(Some(&value)),
        Err(std::env::VarError::NotPresent) => parse_allow_reserved_encodings(None),
        Err(err) => panic!("读取环境变量 ISLA_RISCV_ALLOW_RESERVED_ENCODINGS 失败: {}", err),
    }
}

fn dump_unsat_path<B: BV>(solver: &mut Solver<B>, clause: &str, thread: usize) {
    if let Ok(dir) = std::env::var("ISLA_RISCV_DUMP_UNSAT_DIR") {
        std::fs::create_dir_all(&dir).unwrap_or_else(|error| panic!("创建 Unsat dump 目录 {} 失败: {}", dir, error));
        let path = format!("{}/unsat_{}_t{}.smt2", dir, clause, thread);
        solver.dump_solver(&path);
        log!(log::SYM_EXEC, &format!("已导出 Unsat 路径求解器: {}", path));
    }
}

fn validate_initial_state(entries: &[InitialRegisterConfig]) -> Result<(), String> {
    if entries.iter().any(|entry| entry.name == "x0") {
        return Err("initial_state.x0 不支持覆盖恒零寄存器".into());
    }
    Ok(())
}

#[cfg(test)]
mod encoding_slice_tests;
#[cfg(test)]
mod initial_constraints_tests;
#[cfg(test)]
mod value_hint_tests;

fn riscv_manifest_memory_regions(
    platform: &RiscvPlatformConfig,
) -> Vec<crate::isarch::path_cache::ManifestMemoryRegion> {
    let mut regions = Vec::new();
    if let Some(pma_regions) = &platform.pma_regions {
        for region in pma_regions {
            let (size, symbolic_size_bounds) = match region.size {
                pma::PmaSize::Concrete(s) => (s, None),
                pma::PmaSize::Symbolic { min, max } => (0, Some((min, max))),
            };
            let kind = if region.forbidden {
                "excluded"
            } else if region.attributes.readable && !region.attributes.writable {
                "read_only"
            } else {
                "pma"
            };
            regions.push(crate::isarch::path_cache::ManifestMemoryRegion {
                source: "pma".to_string(),
                name: region.name.clone(),
                base: region.base,
                size,
                symbolic_size_bounds,
                kind: kind.to_string(),
                readable: region.attributes.readable,
                writable: region.attributes.writable,
                executable: region.attributes.executable,
                cacheable: region.attributes.cacheable,
                forbidden: region.forbidden,
            });
        }
    }
    if let Some([start, end]) = platform.harness_reserved {
        if start < end {
            regions.push(crate::isarch::path_cache::ManifestMemoryRegion {
                source: "reserved".to_string(),
                name: "harness_reserved".to_string(),
                base: start,
                size: end - start,
                symbolic_size_bounds: None,
                kind: "excluded".to_string(),
                readable: false,
                writable: false,
                executable: false,
                cacheable: false,
                forbidden: true,
            });
        }
    }
    regions
}

pub trait RISCV<B: BV>: Target<B> {
    fn pmp_symbolic(&self) -> bool;
    fn clint_enabled(&self) -> bool {
        true
    }
    fn page_table_config(&self) -> Option<&PageTableConfig> {
        None
    }
    fn pma_regions(&self) -> Option<&[pma::PmaRegionConfig]> {
        None
    }
    fn harness_reserved(&self) -> Option<[u64; 2]> {
        None
    }
    fn ppn_from_pa(&self, pa: u64) -> u64 {
        pa >> 12
    }

    fn pa_from_ppn(&self, ppn: u64) -> u64 {
        ppn << 12
    }

    // 页表常量使用既有默认值，各实现可按需覆盖。
    fn page_size(&self) -> u64 {
        4096
    }
    fn page_shift(&self) -> u64 {
        12
    }
    fn pte_size(&self) -> u64 {
        8
    }
    fn ptes_per_level(&self) -> u64 {
        512
    }
    fn page_table_size(&self) -> u64 {
        self.ptes_per_level() * self.pte_size()
    }
    fn pte_v(&self) -> u64 {
        1
    }
    fn pte_r(&self) -> u64 {
        2
    }
    fn pte_w(&self) -> u64 {
        4
    }
    fn pte_x(&self) -> u64 {
        8
    }
    fn pte_u(&self) -> u64 {
        16
    }
    fn pte_a(&self) -> u64 {
        64
    }
    fn pte_d(&self) -> u64 {
        128
    }
    fn vpn_bits(&self) -> u64 {
        9
    }
    fn sv39_levels(&self) -> u64 {
        3
    }
    fn sv48_levels(&self) -> u64 {
        4
    }

    fn apply_pmp_rules_to_config(
        &self,
        pmp_config: &PmpConfig,
        symtab: &Symtab,
        default_registers: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        let mut pmpcfg_values = HashMap::<u32, u64>::new();

        for rule in &pmp_config.rules {
            let pmpaddr_value = match rule.mode {
                PmpMode::Tor | PmpMode::Na4 => rule.base >> 2,
                PmpMode::Napot => encode_napot(rule.base, rule.size.expect("NAPOT PMP rules require size")),
            };
            insert_register(
                symtab,
                default_registers,
                &format!("pmpaddr{}", rule.index),
                Val::I64(pmpaddr_value as i64),
            )?;

            let cfg_register = (rule.index / 8) * 2;
            let byte_offset = rule.index % 8;
            let cfg_byte = u64::from(encode_pmpcfg_byte(rule.mode, &rule.permissions, rule.locked));
            let entry = pmpcfg_values.entry(cfg_register).or_insert_with(|| {
                symtab
                    .get(&zencode::encode(&format!("pmpcfg{}", cfg_register)))
                    .and_then(|name| match default_registers.get(&name) {
                        Some(Val::I64(value)) => Some(*value as u64),
                        Some(Val::I128(value)) => Some(*value as u64),
                        _ => None,
                    })
                    .unwrap_or(0)
            });
            *entry &= !(0xff << (byte_offset * 8));
            *entry |= cfg_byte << (byte_offset * 8);
        }

        for (cfg_register, value) in pmpcfg_values {
            insert_register(symtab, default_registers, &format!("pmpcfg{}", cfg_register), Val::I64(value as i64))?;
        }

        Ok(())
    }

    //不要删掉这个注释！！！留着以后改pmp的时候用
    /* if target.pmp_symbolic() {
        target.apply_symbolic_pmp_to_registers(&shared_state.symtab, &mut symbolic_regs, shared_state, &mut solver)?;
    } */

    fn apply_symbolic_pmp_to_registers<'ir>(
        &self,
        symtab: &Symtab,
        default_registers: &mut RegisterBindings<'ir, B>,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        for index in 0..64 {
            let sym = solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown());
            insert_symbolic_register(
                symtab,
                default_registers,
                shared_state,
                &format!("pmpaddr{}", index),
                Val::Symbolic(sym),
            );
        }

        for index in 0..16 {
            let sym = solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown());
            insert_symbolic_register(
                symtab,
                default_registers,
                shared_state,
                &format!("pmpcfg{}", index),
                Val::Symbolic(sym),
            );
        }

        Ok(())
    }
}

/// 具体回放与运行器读取同一份平台设置。无测试桩的平台只保留指令语义。
fn replay_platform<const XLEN: usize>(
    merged: &toml::Value,
) -> Result<(crate::isarch::isa::riscv::RiscvIsa<XLEN>, crate::isarch::isa::riscv::EntryMode), String> {
    use crate::isarch::isa::riscv::{EntryMode, RiscvIsa};
    let Some(platform) = merged.get("platform").filter(|p| p.get("isa").is_some()) else {
        return Ok((RiscvIsa::new(), EntryMode::Mprv));
    };
    let harness = platform.get("harness").ok_or("平台缺少测试桩配置")?;
    let mode = match platform.get("runner_config").and_then(|c| c.get("entry_mode")).and_then(toml::Value::as_str) {
        Some("s") => EntryMode::S,
        Some("mret") => EntryMode::Mret,
        Some("mprv") | None => EntryMode::Mprv,
        Some(value) => return Err(format!("未知入口模式 {value}")),
    };
    Ok((RiscvIsa::with_replay(RiscvIsa::<XLEN>::replay_config(merged, harness)?), mode))
}

pub struct RV32<B: BV> {
    pub isa: crate::isarch::isa::riscv::Riscv32Isa,
    pub entry_mode: crate::isarch::isa::riscv::EntryMode,
    pub pmp_symbolic: bool,
    pub platform: RiscvPlatformConfig,
    pub model_bindings: Vec<(String, Sym)>,
    pub symbolic_csrs: Vec<SymbolicRegisterConfig>,
    pub pre_state: PreStateCtx<B>,
    pub initial_state: Vec<InitialRegisterConfig>,
}

impl<B: BV> Default for RV32<B> {
    fn default() -> Self {
        RV32 {
            isa: crate::isarch::isa::riscv::Riscv32Isa::new(),
            entry_mode: crate::isarch::isa::riscv::EntryMode::Mprv,
            pmp_symbolic: false,
            platform: RiscvPlatformConfig::default(),
            model_bindings: Vec::new(),
            symbolic_csrs: Vec::new(),
            pre_state: PreStateCtx::new(),
            initial_state: Vec::new(),
        }
    }
}

impl<B: BV> RV32<B> {
    pub fn configure_replay(&mut self, merged: &toml::Value) -> Result<(), String> {
        (self.isa, self.entry_mode) = replay_platform(merged)?;
        Ok(())
    }
}

impl<B: BV> Target<B> for RV32<B> {
    fn sample_isa(&self) -> Option<&dyn crate::isarch::isa::Isa> {
        Some(&self.isa)
    }

    fn bind_replay(
        &self,
        paths: &[&isla_lib::executor::samples::SamplePath<B>],
        context: crate::isarch::samples::ReplayContext,
        shared: &SharedState<B>,
        solver: &mut Solver<B>,
    ) -> Result<crate::isarch::samples::ReplayPlan, ExecError> {
        self.isa.bind_replay(paths, context, self.entry_mode, shared, solver)
    }

    fn instruction_union(&self) -> &'static str {
        "zinstruction"
    }

    fn assembly_function(&self) -> &'static str {
        "zassembly_forwards"
    }

    fn register_bit_width(&self, name: &str, lets: &Bindings<B>, symtab: &Symtab) -> Option<u32> {
        vector_register_width(name, lets, symtab)
    }

    fn instruction_codecs(&self) -> &'static [InstructionCodec] {
        INSTRUCTION_CODECS
    }

    fn encoding_slice_layout(&self, clause: &str) -> Option<EncodingLayout> {
        input_plan::clause_layout(clause)
    }
    fn extension_clauses(&self, extension: &str) -> Vec<String> {
        clause::extension_clauses(extension)
    }

    fn dump_unsat_path(&self, solver: &mut Solver<B>, clause: &str, thread: usize) {
        dump_unsat_path(solver, clause, thread);
    }

    fn allow_reserved_encodings(&self) -> bool {
        allow_reserved_encodings()
    }

    fn validate_fixed_instruction(&self, instruction: FixedInstruction) -> Result<(), String> {
        match instruction.width {
            16 | 32 if instruction_width_matches(instruction) => Ok(()),
            16 | 32 => Err("--instruction-bits 的编码长度与低两位不符".into()),
            _ => Err("--instruction-bits 只接受四位或八位十六进制编码".into()),
        }
    }

    fn validate_slice_encoding(&self, instruction: FixedInstruction) -> Result<(), String> {
        input_plan::validate_slice_encoding(instruction)
    }
    fn value_hint_registers(&self, dimension: ValueHintTarget) -> Option<ValueHintRegisters> {
        Some(input_plan::value_hint_registers(dimension))
    }
    fn value_hint_regions(&self) -> Vec<(u64, u64)> {
        input_plan::pma_hint_regions(self.platform.pma_regions.as_deref())
    }
    fn platform_memory_layout_regions(&self) -> Vec<crate::isarch::path_cache::ManifestMemoryRegion> {
        riscv_manifest_memory_regions(&self.platform)
    }

    fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
        execution::entry(symtab)
    }

    fn execution_continuation<'a>(&self, result: &'a Val<B>, symtab: &Symtab) -> Option<(Name, &'a Val<B>)> {
        execution::continuation(result, symtab)
    }

    fn witness_preference(&self, instruction: &str, symtab: &Symtab) -> Result<Option<smtlib::Exp<Sym>>, ExecError> {
        execution::witness_preference(&self.pre_state, instruction, symtab)
    }

    fn is_illegal_instruction(&self, result: &Val<B>, symtab: &Symtab) -> bool {
        execution::is_illegal_instruction(result, symtab)
    }

    fn validate_initial_state(&self, entries: &[InitialRegisterConfig]) -> Result<(), String> {
        validate_initial_state(entries)
    }

    fn initial_state(&self) -> &[InitialRegisterConfig] {
        &self.initial_state
    }

    fn arch_name(&self) -> &'static str {
        "riscv"
    }
    fn xlen_name(&self) -> &'static str {
        "rv32"
    }
    fn xlen(&self) -> &'static str {
        "32"
    }
    fn configure_model(
        &mut self,
        merged: &toml::Value,
        symtab: &Symtab,
        type_info: &IRTypeInfo,
        defaults: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        self.configure_replay(merged)?;
        self.platform = RiscvPlatformConfig::from_merged_toml(merged)?;
        self.pmp_symbolic = self.platform.pmp.as_ref().is_some_and(|pmp| pmp.symbolic);
        self.model_bindings.clear();
        self.platform.configure_model(self, symtab, type_info, defaults)
    }
    fn memory_address_width(&self) -> u32 {
        memory_model::ADDRESS_WIDTH
    }

    fn memory_byte_order(&self) -> MemoryByteOrder {
        memory_model::BYTE_ORDER
    }

    fn install_memory_callbacks(&self, memory: Option<Memory<B>>, solver: &mut Solver<B>) -> Option<Memory<B>> {
        memory_model::initialize(memory, solver)
    }

    fn initialize_execution<'ir>(
        &mut self,
        regs: &mut RegisterBindings<'ir, B>,
        shared: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        // 每个 clause／hint 批使用新 solver，旧批绑定不能带入本批。
        self.model_bindings = self
            .platform
            .initialize_execution(regs, shared, solver)
            .map_err(|error| ExecError::Type(error, SourceLoc::command_line()))?;
        Ok(())
    }
    fn model_bindings(&self) -> &[(String, Sym)] {
        &self.model_bindings
    }
    fn restore_model_bindings(&mut self, bindings: &[(String, Sym)]) -> Result<(), String> {
        assert!(self.model_bindings.is_empty(), "恢复前模型绑定必须为空");
        self.platform.validate_bindings(bindings)?;
        self.model_bindings.extend_from_slice(bindings);
        Ok(())
    }
    fn symbolic_csrs(&self) -> &[SymbolicRegisterConfig] {
        &self.symbolic_csrs
    }
    fn reg_list(&self) -> Vec<String> {
        let mut regs: Vec<String> = (1..32).map(|r| format!("x{}", r)).collect();
        regs.extend((0..32).map(|r| format!("f{}", r)));
        regs.extend((0..32).map(|r| format!("vr{}", r)));
        regs.extend(["PC".into(), "nextPC".into()]);
        regs.push("cur_privilege".to_string());
        regs.push("mstatus".to_string());
        regs.push("fcsr".to_string());
        regs.push("vl".to_string());
        regs.push("vstart".to_string());
        regs.push("vtype".to_string());
        regs.push("vcsr".to_string());
        regs.push("reservation_valid".to_string());
        regs.push("reservation_addr".to_string());
        regs
    }
    fn instruction_entry_registers(&self) -> Option<super::InstructionEntryRegisters> {
        Some(super::InstructionEntryRegisters {
            pc: "PC",
            next_pc: "nextPC",
            reset_address: "pc_reset_address",
            payload_addr: self.platform.payload_addr,
        })
    }
    fn must_output_register(&self, reg_name: &str) -> bool {
        matches!(reg_name, "reservation_valid" | "reservation_addr")
    }
    fn pre_state(&self) -> &PreStateCtx<B> {
        &self.pre_state
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B> {
        &mut self.pre_state
    }
}

impl<B: BV> RISCV<B> for RV32<B> {
    fn clint_enabled(&self) -> bool {
        self.platform.clint_enabled.unwrap_or(true)
    }

    fn page_table_config(&self) -> Option<&PageTableConfig> {
        self.platform.page_table.as_ref()
    }
    fn pma_regions(&self) -> Option<&[pma::PmaRegionConfig]> {
        self.platform.pma_regions.as_deref()
    }
    fn harness_reserved(&self) -> Option<[u64; 2]> {
        self.platform.harness_reserved
    }
    fn pmp_symbolic(&self) -> bool {
        self.pmp_symbolic
    }
}

pub struct RV64<B: BV> {
    pub isa: crate::isarch::isa::riscv::Riscv64Isa,
    pub entry_mode: crate::isarch::isa::riscv::EntryMode,
    pub pmp_symbolic: bool,
    pub platform: RiscvPlatformConfig,
    pub model_bindings: Vec<(String, Sym)>,
    pub symbolic_csrs: Vec<SymbolicRegisterConfig>,
    pub pre_state: PreStateCtx<B>,
    pub initial_state: Vec<InitialRegisterConfig>,
}

impl<B: BV> Default for RV64<B> {
    fn default() -> Self {
        RV64 {
            isa: crate::isarch::isa::riscv::Riscv64Isa::new(),
            entry_mode: crate::isarch::isa::riscv::EntryMode::Mprv,
            pmp_symbolic: false,
            platform: RiscvPlatformConfig::default(),
            model_bindings: Vec::new(),
            symbolic_csrs: Vec::new(),
            pre_state: PreStateCtx::new(),
            initial_state: Vec::new(),
        }
    }
}

impl<B: BV> Target<B> for RV64<B> {
    fn sample_isa(&self) -> Option<&dyn crate::isarch::isa::Isa> {
        Some(&self.isa)
    }

    fn bind_replay(
        &self,
        paths: &[&isla_lib::executor::samples::SamplePath<B>],
        context: crate::isarch::samples::ReplayContext,
        shared: &SharedState<B>,
        solver: &mut Solver<B>,
    ) -> Result<crate::isarch::samples::ReplayPlan, ExecError> {
        self.isa.bind_replay(paths, context, self.entry_mode, shared, solver)
    }

    fn instruction_union(&self) -> &'static str {
        "zinstruction"
    }

    fn assembly_function(&self) -> &'static str {
        "zassembly_forwards"
    }

    fn register_bit_width(&self, name: &str, lets: &Bindings<B>, symtab: &Symtab) -> Option<u32> {
        vector_register_width(name, lets, symtab)
    }

    fn instruction_codecs(&self) -> &'static [InstructionCodec] {
        INSTRUCTION_CODECS
    }

    fn encoding_slice_layout(&self, clause: &str) -> Option<EncodingLayout> {
        input_plan::clause_layout(clause)
    }
    fn extension_clauses(&self, extension: &str) -> Vec<String> {
        clause::extension_clauses(extension)
    }

    fn dump_unsat_path(&self, solver: &mut Solver<B>, clause: &str, thread: usize) {
        dump_unsat_path(solver, clause, thread);
    }

    fn allow_reserved_encodings(&self) -> bool {
        allow_reserved_encodings()
    }

    fn validate_fixed_instruction(&self, instruction: FixedInstruction) -> Result<(), String> {
        match instruction.width {
            16 | 32 if instruction_width_matches(instruction) => Ok(()),
            16 | 32 => Err("--instruction-bits 的编码长度与低两位不符".into()),
            _ => Err("--instruction-bits 只接受四位或八位十六进制编码".into()),
        }
    }

    fn validate_slice_encoding(&self, instruction: FixedInstruction) -> Result<(), String> {
        input_plan::validate_slice_encoding(instruction)
    }
    fn value_hint_registers(&self, dimension: ValueHintTarget) -> Option<ValueHintRegisters> {
        Some(input_plan::value_hint_registers(dimension))
    }
    fn value_hint_regions(&self) -> Vec<(u64, u64)> {
        input_plan::pma_hint_regions(self.platform.pma_regions.as_deref())
    }
    fn platform_memory_layout_regions(&self) -> Vec<crate::isarch::path_cache::ManifestMemoryRegion> {
        riscv_manifest_memory_regions(&self.platform)
    }

    fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
        execution::entry(symtab)
    }

    fn execution_continuation<'a>(&self, result: &'a Val<B>, symtab: &Symtab) -> Option<(Name, &'a Val<B>)> {
        execution::continuation(result, symtab)
    }

    fn witness_preference(&self, instruction: &str, symtab: &Symtab) -> Result<Option<smtlib::Exp<Sym>>, ExecError> {
        execution::witness_preference(&self.pre_state, instruction, symtab)
    }

    fn is_illegal_instruction(&self, result: &Val<B>, symtab: &Symtab) -> bool {
        execution::is_illegal_instruction(result, symtab)
    }

    fn validate_initial_state(&self, entries: &[InitialRegisterConfig]) -> Result<(), String> {
        validate_initial_state(entries)
    }

    fn initial_state(&self) -> &[InitialRegisterConfig] {
        &self.initial_state
    }

    fn arch_name(&self) -> &'static str {
        "riscv"
    }
    fn xlen_name(&self) -> &'static str {
        "rv64"
    }
    fn xlen(&self) -> &'static str {
        "64"
    }
    fn configure_model(
        &mut self,
        merged: &toml::Value,
        symtab: &Symtab,
        type_info: &IRTypeInfo,
        defaults: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        (self.isa, self.entry_mode) = replay_platform(merged)?;
        self.platform = RiscvPlatformConfig::from_merged_toml(merged)?;
        self.pmp_symbolic = self.platform.pmp.as_ref().is_some_and(|pmp| pmp.symbolic);
        self.model_bindings.clear();
        self.platform.configure_model(self, symtab, type_info, defaults)
    }
    fn memory_address_width(&self) -> u32 {
        memory_model::ADDRESS_WIDTH
    }

    fn memory_byte_order(&self) -> MemoryByteOrder {
        memory_model::BYTE_ORDER
    }

    fn install_memory_callbacks(&self, memory: Option<Memory<B>>, solver: &mut Solver<B>) -> Option<Memory<B>> {
        memory_model::initialize(memory, solver)
    }

    fn initialize_execution<'ir>(
        &mut self,
        regs: &mut RegisterBindings<'ir, B>,
        shared: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        // 每个 clause／hint 批使用新 solver，旧批绑定不能带入本批。
        self.model_bindings = self
            .platform
            .initialize_execution(regs, shared, solver)
            .map_err(|error| ExecError::Type(error, SourceLoc::command_line()))?;
        Ok(())
    }
    fn model_bindings(&self) -> &[(String, Sym)] {
        &self.model_bindings
    }
    fn restore_model_bindings(&mut self, bindings: &[(String, Sym)]) -> Result<(), String> {
        assert!(self.model_bindings.is_empty(), "恢复前模型绑定必须为空");
        self.platform.validate_bindings(bindings)?;
        self.model_bindings.extend_from_slice(bindings);
        Ok(())
    }
    fn symbolic_csrs(&self) -> &[SymbolicRegisterConfig] {
        &self.symbolic_csrs
    }
    fn reg_list(&self) -> Vec<String> {
        let mut regs: Vec<String> = (1..32).map(|r| format!("x{}", r)).collect();
        regs.extend((0..32).map(|r| format!("f{}", r)));
        regs.extend((0..32).map(|r| format!("vr{}", r)));
        regs.extend(["PC".into(), "nextPC".into()]);
        regs.push("cur_privilege".to_string());
        regs.push("mstatus".to_string());
        regs.push("fcsr".to_string());
        regs.push("vl".to_string());
        regs.push("vstart".to_string());
        regs.push("vtype".to_string());
        regs.push("vcsr".to_string());
        regs.push("reservation_valid".to_string());
        regs.push("reservation_addr".to_string());
        regs
    }
    fn instruction_entry_registers(&self) -> Option<super::InstructionEntryRegisters> {
        Some(super::InstructionEntryRegisters {
            pc: "PC",
            next_pc: "nextPC",
            reset_address: "pc_reset_address",
            payload_addr: self.platform.payload_addr,
        })
    }
    fn must_output_register(&self, reg_name: &str) -> bool {
        // V 上下文寄存器沿用原必输出集合；f0-f31/vr0-vr31 也须保留（见 trait
        // 默认实现的注释），复用 is_vector_register_name 的 vr 判定形态。
        if matches!(reg_name, "vl" | "vstart" | "vtype" | "vcsr" | "reservation_valid" | "reservation_addr") {
            return true;
        }
        let digits = reg_name.strip_prefix("vr").or_else(|| reg_name.strip_prefix('f')).unwrap_or("");
        !digits.is_empty()
            && digits.len() <= 2
            && digits.bytes().all(|byte| byte.is_ascii_digit())
            && digits.parse::<u32>().map(|index| index < 32).unwrap_or(false)
    }
    fn pre_state(&self) -> &PreStateCtx<B> {
        &self.pre_state
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B> {
        &mut self.pre_state
    }
}

impl<B: BV> RISCV<B> for RV64<B> {
    fn clint_enabled(&self) -> bool {
        self.platform.clint_enabled.unwrap_or(true)
    }

    fn page_table_config(&self) -> Option<&PageTableConfig> {
        self.platform.page_table.as_ref()
    }
    fn pma_regions(&self) -> Option<&[pma::PmaRegionConfig]> {
        self.platform.pma_regions.as_deref()
    }
    fn harness_reserved(&self) -> Option<[u64; 2]> {
        self.platform.harness_reserved
    }
    fn pmp_symbolic(&self) -> bool {
        self.pmp_symbolic
    }
}

impl<B: BV> RV64<B> {
    pub fn sv39_vpn_indices(&self, va: u64) -> [u64; 3] {
        [(va >> 12) & 0x1FF, (va >> 21) & 0x1FF, (va >> 30) & 0x1FF]
    }

    pub fn sv48_vpn_indices(&self, va: u64) -> [u64; 4] {
        [(va >> 12) & 0x1FF, (va >> 21) & 0x1FF, (va >> 30) & 0x1FF, (va >> 39) & 0x1FF]
    }
}

#[cfg(test)]
mod reservation_tests;

#[cfg(test)]
mod reserved_encodings_tests {
    use super::parse_allow_reserved_encodings;
    #[test]
    fn parse_allow_reserved_encodings_三态解析() {
        assert!(!parse_allow_reserved_encodings(None));
        assert!(!parse_allow_reserved_encodings(Some("0")));
        assert!(parse_allow_reserved_encodings(Some("1")));
    }

    #[test]
    #[should_panic(expected = "仅支持 0 或 1")]
    fn parse_allow_reserved_encodings_非法值硬失败() {
        parse_allow_reserved_encodings(Some("yes"));
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use serde_json::{json, Map};

    #[test]
    fn 旧清单的区域绑定还原为目标模型键() {
        let mut manifest = Map::from_iter([("pma_sizes".into(), json!([["ram.first", 19]]))]);
        let decoded = legacy_cache_bindings(&mut manifest);
        assert_eq!(decoded, vec![("pma_regions.ram.first.size".to_string(), 19)]);
        let mut target = RV64::<B64>::default();
        target.platform = RiscvPlatformConfig::from_merged_toml(
            &"[[pma_regions]]\nname='ram.first'\nbase=0\nsize='symbolic'\nattr='ram'".parse().unwrap(),
        )
        .unwrap();
        let bindings = decoded.into_iter().map(|(key, id)| (key, Sym::from_u32(id))).collect::<Vec<_>>();
        target.restore_model_bindings(&bindings).unwrap();
        assert_eq!(target.model_bindings(), &[("pma_regions.ram.first.size".to_string(), Sym::from_u32(19))]);
    }
}
