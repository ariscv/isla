//! RISC-V 平台配置及 PMA 的模型生命周期。
use super::pma::{self, PmaRegionConfig, PmaSize};
use super::{page_table_config, pmp, PageTableConfig, PmpConfig, RISCV};
use isla_lib::bitvector::BV;
use isla_lib::ir::{IRTypeInfo, Name, SharedState, Symtab, Val};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{Solver, Sym};
use std::collections::HashMap;

#[derive(Debug, Clone, Default)]
pub struct RiscvPlatformConfig {
    pub pma_regions: Option<Vec<PmaRegionConfig>>,
    pub(super) pmp: Option<PmpConfig>,
    pub(super) clint_enabled: Option<bool>,
    pub(super) page_table: Option<PageTableConfig>,
    pub(super) payload_addr: Option<u64>,
}

impl RiscvPlatformConfig {
    pub fn from_merged_toml(merged: &toml::Value) -> Result<Self, String> {
        // 为什么限制为 1..=4096 的二次幂：
        // - Sail 模型用位掩码对齐 LR/SC 保留集地址，且保留集不能跨越 4 KiB 物理页边界；
        //   通过 [const_primops] 覆写常量会绕过 Sail 编译期的类型范围检查。
        // 如果不限制会有什么问题：
        // - 非二次幂或超出页大小的取值会破坏保留集对齐掩码语义，或令模型内部 range assume
        //   在符号执行期静默判死为 UNSAT，导致 LR/SC 路径丢失。
        if let Some(value) = merged.get("const_primops").and_then(|primops| primops.get("sys_reservation_set_size")) {
            let size = value
                .as_str()
                .and_then(|text| text.trim().strip_suffix(": %i64"))
                .and_then(|text| text.trim().parse::<u64>().ok())
                .filter(|size| size.is_power_of_two() && *size <= 4096)
                .ok_or(
                    "sys_reservation_set_size 须为 1..4096 的二次幂，写作 '<大小> : %i64'（原因：LR/SC 保留集按二次幂掩码做页内对齐，非法值会绕过 Sail 静态范围检查并导致保留集匹配错乱或路径静默 UNSAT）",
                )?;
            assert!(size > 0, "二次幂集合大小必须非零");
        }
        Ok(Self {
            pma_regions: pma::get_pma_regions(merged)?,
            pmp: pmp::get_pmp_config(merged)?,
            clint_enabled: pmp::get_clint_enabled(merged)?,
            page_table: page_table_config::get_page_table_config(merged)?,
            payload_addr: merged
                .get("platform")
                .and_then(|platform| platform.get("harness"))
                .and_then(|harness| harness.get("payload_addr"))
                .map(|address| isla_lib::config::parse_u64_value(address, "platform.harness.payload_addr"))
                .transpose()?,
        })
    }

    pub(super) fn configure_model<B: BV>(
        &self,
        target: &dyn RISCV<B>,
        symtab: &Symtab,
        type_info: &IRTypeInfo,
        defaults: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        if let Some(pmp) = self.pmp.as_ref().filter(|pmp| !pmp.symbolic) {
            target.apply_pmp_rules_to_config(pmp, symtab, defaults)?;
        }
        if let Some(regions) = &self.pma_regions {
            if !regions.iter().any(|region| matches!(region.size, PmaSize::Symbolic { .. })) {
                pma::apply_pma_regions_to_config(regions, symtab, type_info, defaults)?;
            }
        }
        Ok(())
    }

    pub(super) fn initialize_execution<'ir, B: BV>(
        &self,
        regs: &mut RegisterBindings<'ir, B>,
        shared: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
    ) -> Result<Vec<(String, Sym)>, String> {
        if let Some(regions) = &self.pma_regions {
            if regions.iter().any(|region| matches!(region.size, PmaSize::Symbolic { .. })) {
                return pma::apply_symbolic_pma_regions_to_registers(
                    regions,
                    &shared.symtab,
                    &shared.type_info,
                    regs,
                    shared,
                    solver,
                );
            }
        }
        Ok(Vec::new())
    }

    pub(super) fn validate_bindings(&self, bindings: &[(String, Sym)]) -> Result<(), String> {
        let mut expected = HashMap::<String, usize>::new();
        for region in self.pma_regions.iter().flatten().filter(|region| matches!(region.size, PmaSize::Symbolic { .. }))
        {
            *expected.entry(format!("pma_regions.{}.size", region.name)).or_default() += 1;
        }
        for (name, _) in bindings {
            let count = expected.get_mut(name).ok_or_else(|| format!("未知的 RISC-V 模型绑定 {}", name))?;
            if *count == 0 {
                return Err(format!("重复的 RISC-V 模型绑定 {}", name));
            }
            *count -= 1;
        }
        if expected.values().any(|count| *count != 0) {
            return Err("RISC-V 模型绑定缺少已配置的符号 size".to_string());
        }
        Ok(())
    }
}
