//! RISC-V 平台配置及 PMA 的模型生命周期。
use super::pma::{self, PmaRegionConfig, PmaSize};
use super::{page_table_config, pmp, PageTableConfig, PmpConfig, RISCV};
use isla_lib::bitvector::BV;
use isla_lib::ir::{
    label_instrs, unlabel_instrs, Def, Exp, IRTypeInfo, Instr,
    LabeledInstr::{Labeled, Unlabeled},
    Loc, Name, Op, SharedState, Symtab, Val, RETURN,
};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Default)]
pub struct RiscvPlatformConfig {
    pub pma_regions: Option<Vec<PmaRegionConfig>>,
    pub(super) pmp: Option<PmpConfig>,
    pub(super) clint_enabled: Option<bool>,
    pub(super) page_table: Option<PageTableConfig>,
    pub(super) payload_addr: Option<u64>,
    pub(super) harness_reserved: Option<[u64; 2]>,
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
        let harness_reserved = match merged
            .get("platform")
            .and_then(|platform| platform.get("harness"))
            .and_then(|harness| harness.get("reserved"))
        {
            None => None,
            Some(toml::Value::Array(bounds)) if bounds.len() == 2 => {
                let start = isla_lib::config::parse_u64_value(&bounds[0], "platform.harness.reserved[0]")?;
                let end = isla_lib::config::parse_u64_value(&bounds[1], "platform.harness.reserved[1]")?;
                Some([start, end])
            }
            Some(_) => return Err("platform.harness.reserved 应为长度为 2 的地址数组".to_string()),
        };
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
            harness_reserved,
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

/// 在 IR `hartSupports` 函数入口按扩展枚举覆写布尔返回值（用于关闭或切换 IR 编译期已折叠为常量的扩展）。
pub(super) fn override_hart_supports<B: BV>(
    symtab: &Symtab,
    arch: &mut [Def<Name, B>],
    overrides: &[(bool, &[&str])],
) -> Result<(), String> {
    if overrides.iter().all(|(_, names)| names.is_empty()) {
        return Ok(());
    }
    let hart = symtab.get("zhartSupports").ok_or("RISC-V 模型缺少 hartSupports")?;
    let (arg, body) = arch
        .iter_mut()
        .find_map(|def| match def {
            Def::Fn(name, args, body) if *name == hart && args.len() == 1 => Some((args[0], body)),
            _ => None,
        })
        .ok_or("RISC-V 模型缺少单参数 hartSupports 函数体")?;
    let mut instructions = label_instrs(std::mem::take(body));
    let mut prefix = Vec::new();
    let info = SourceLoc::command_line();
    for &(enabled, names) in overrides {
        if names.is_empty() {
            continue;
        }
        let mut tests = Vec::with_capacity(names.len());
        for name in names {
            let member = symtab
                .get(&zencode::encode(&format!("Ext_{name}")))
                .ok_or_else(|| format!("RISC-V 模型缺少 Ext_{name}"))?;
            tests.push(Exp::Call(Op::Eq, vec![Exp::Id(arg), Exp::Id(member)]));
        }
        let matches = tests.into_iter().reduce(|a, b| Exp::Call(Op::Or, vec![a, b])).unwrap();
        let label = instructions.len();
        prefix.push(Unlabeled(Instr::Jump(matches, label, info)));
        instructions.push(Labeled(label, Instr::Copy(Loc::Id(RETURN), Exp::Bool(enabled), info)));
        instructions.push(Unlabeled(Instr::End));
    }
    prefix.extend(instructions);
    *body = unlabel_instrs(prefix);
    Ok(())
}

/// 按 `[platform.harness].disabled_extensions` 在 `hartSupports` 入口关闭未实现扩展。
pub fn configure_disabled_extensions<B: BV>(
    merged: &toml::Value,
    symtab: &Symtab,
    arch: &mut [Def<Name, B>],
) -> Result<(), String> {
    let Some(value) = merged.get("platform").and_then(|p| p.get("harness")).and_then(|h| h.get("disabled_extensions"))
    else {
        return Ok(());
    };
    let entries = value.as_array().ok_or("[platform.harness].disabled_extensions 必须为扩展名字符串数组")?;
    let mut seen = HashSet::with_capacity(entries.len());
    let mut names = Vec::with_capacity(entries.len());
    for entry in entries {
        let name = entry
            .as_str()
            .filter(|name| !name.is_empty())
            .ok_or("[platform.harness].disabled_extensions 成员必须为非空扩展名字符串")?;
        if !seen.insert(name) {
            return Err(format!("[platform.harness].disabled_extensions 存在重复扩展 {name}"));
        }
        names.push(name);
    }
    override_hart_supports(symtab, arch, &[(false, &names)])
}
