//! RISC-V 平台配置及 PMA 的模型生命周期。
use super::pma::{self, PmaRegionConfig, PmaSize};
use super::{page_table_config, pmp, PageTableConfig, PmpConfig, RISCV};
use isla_lib::bitvector::BV;
use isla_lib::config::{ISAConfig, MemoryRegionType};
use isla_lib::ir::{
    label_instrs, unlabel_instrs, Def, Exp, IRTypeInfo, Instr, LabeledInstr,
    LabeledInstr::{Labeled, Unlabeled},
    Loc, Name, Op, SharedState, Symtab, Ty, Val, RETURN, SAIL_ASSERT,
};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use std::collections::{HashMap, HashSet};

/// 把所有会被 `MemoryBuilder` 解释为 `Region::Excluded` 的来源规约为不重叠半开区间。
///
/// 配置解析已经拒绝单个区域的地址溢出和 PMA 的重叠；这里仍以 `checked_add` 复查，
/// 避免将配置期不变量变成 IR 中静默回绕的访问守卫。
fn excluded_ranges(
    memory_regions: Option<&[isla_lib::config::MemoryRegionConfig]>,
    platform: &RiscvPlatformConfig,
) -> Result<Vec<(u64, u64)>, String> {
    let mut ranges = Vec::new();
    if let Some(memory_regions) = memory_regions {
        for region in memory_regions {
            if region.region_type == MemoryRegionType::Excluded {
                let end = region.base.checked_add(region.size).ok_or_else(|| {
                    format!("memory_regions.{} [0x{:x}, +0x{:x}) 地址溢出", region.name, region.base, region.size)
                })?;
                ranges.push((region.base, end));
            }
        }
    }
    for region in platform.pma_regions.iter().flatten().filter(|region| region.forbidden) {
        let PmaSize::Concrete(size) = region.size else {
            return Err(format!("pma_regions.{} 为 forbidden 区域，不支持 symbolic size", region.name));
        };
        let end = region
            .base
            .checked_add(size)
            .ok_or_else(|| format!("pma_regions.{} [0x{:x}, +0x{:x}) 地址溢出", region.name, region.base, size))?;
        ranges.push((region.base, end));
    }
    if let Some([start, end]) = platform.harness_reserved {
        if start < end {
            ranges.push((start, end));
        }
    }
    ranges.retain(|(start, end)| start < end);
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        if let Some((_, previous_end)) = merged.last_mut().filter(|(_, previous_end)| start <= *previous_end) {
            *previous_end = (*previous_end).max(end);
        } else {
            merged.push((start, end));
        }
    }
    Ok(merged)
}

fn address_expression(
    type_info: &IRTypeInfo,
    address: Name,
    ty: &Ty<Name>,
    function: &str,
) -> Result<Exp<Name>, String> {
    let (address, width) = match ty {
        Ty::Bits(width) => (Exp::Id(address), *width),
        Ty::Struct(struct_name) => {
            let fields = type_info
                .structs
                .get(struct_name)
                .ok_or_else(|| format!("RISC-V 函数 {function} 的物理地址 struct 缺少类型信息"))?;
            let candidates: Vec<_> = fields
                .iter()
                .filter_map(|(field, ty)| match ty {
                    Ty::Bits(width) => Some((*field, *width)),
                    _ => None,
                })
                .collect();
            match candidates.as_slice() {
                [(field, width)] => (Exp::Field(Box::new(Exp::Id(address)), *field), *width),
                _ => return Err(format!("RISC-V 函数 {function} 的物理地址 struct 必须恰有一个 %bv1..%bv64 字段")),
            }
        }
        _ => {
            return Err(format!("RISC-V 函数 {function} 的物理地址参数必须是 %bv1..%bv64 或含唯一位向量字段的 %struct"))
        }
    };
    match width {
        1..=63 => Ok(Exp::Call(Op::ZeroExtend(64 - width), vec![address])),
        64 => Ok(address),
        _ => Err(format!("RISC-V 函数 {function} 的物理地址位宽必须在 1..=64")),
    }
}

fn width_to_bits<B: BV>(
    symtab: &mut Symtab,
    prefix: &mut Vec<LabeledInstr<B>>,
    width: Name,
    width_ty: &Ty<Name>,
    source: SourceLoc,
    function: &str,
) -> Result<Exp<Name>, String> {
    match width_ty {
        Ty::Bits(64) => Ok(Exp::Id(width)),
        Ty::I64 | Ty::I128 => {
            let to_bits = symtab.get("zto_bits").ok_or("RISC-V 模型缺少 zto_bits，无法构造排除区间守卫")?;
            let width = if matches!(width_ty, Ty::I64) {
                let i64_to_i = symtab.get("zz5i64zDzKz5i").ok_or("RISC-V 模型缺少 %i64->%i，无法构造排除区间守卫")?;
                let integer = symtab.gensym();
                prefix.push(Unlabeled(Instr::Decl(integer, Ty::I128, source)));
                prefix.push(Unlabeled(Instr::Call(Loc::Id(integer), false, i64_to_i, vec![Exp::Id(width)], source)));
                integer
            } else {
                width
            };
            let bits = symtab.gensym();
            prefix.push(Unlabeled(Instr::Decl(bits, Ty::Bits(64), source)));
            prefix.push(Unlabeled(Instr::Call(
                Loc::Id(bits),
                false,
                to_bits,
                vec![Exp::I128(64), Exp::Id(width)],
                source,
            )));
            Ok(Exp::Id(bits))
        }
        _ => Err(format!("RISC-V 函数 {function} 的访问宽度参数必须是 %bv64、%i64 或 %i")),
    }
}

/// 构造“任意实际访问字节都不落在 excluded 区间”的断言条件。
/// `start - address < width` 使用 64 位模距离，因而同时覆盖起点落入区间、
/// 访问跨到区间起点和地址回绕。此前提依赖 Sail 物理访问宽度为
/// `1 <= width <= 4096`，即正且小于 `2^64`。
fn unsigned_compare<B: BV>(
    symtab: &mut Symtab,
    prefix: &mut Vec<LabeledInstr<B>>,
    operation: isla_lib::primop::Binary<B>,
    left: Exp<Name>,
    right: Exp<Name>,
    source: SourceLoc,
) -> Exp<Name> {
    let result = symtab.gensym();
    prefix.push(Unlabeled(Instr::Decl(result, Ty::Bool, source)));
    prefix.push(Unlabeled(Instr::PrimopBinary(Loc::Id(result), operation, left, right, source)));
    Exp::Id(result)
}

fn disjoint_excluded<B: BV>(
    symtab: &mut Symtab,
    prefix: &mut Vec<LabeledInstr<B>>,
    address: Exp<Name>,
    width: Exp<Name>,
    ranges: &[(u64, u64)],
    source: SourceLoc,
) -> Exp<Name> {
    ranges.iter().fold(Exp::Bool(true), |allowed, &(start, end)| {
        let start = Exp::Bits(isla_lib::bitvector::b64::B64::new(start, 64));
        let end = Exp::Bits(isla_lib::bitvector::b64::B64::new(end, 64));
        let in_range = Exp::Call(
            Op::And,
            vec![
                unsigned_compare(symtab, prefix, isla_lib::primop::gteq_bits_u, address.clone(), start.clone(), source),
                unsigned_compare(symtab, prefix, isla_lib::primop::lt_bits_u, address.clone(), end, source),
            ],
        );
        let reaches_start = unsigned_compare(
            symtab,
            prefix,
            isla_lib::primop::lt_bits_u,
            Exp::Call(Op::Bvsub, vec![start, address.clone()]),
            width.clone(),
            source,
        );
        Exp::Call(Op::And, vec![allowed, Exp::Call(Op::Not, vec![Exp::Call(Op::Or, vec![in_range, reaches_start])])])
    })
}

fn function_signature<B: BV>(arch: &[Def<Name, B>], function: Name) -> Option<Vec<Ty<Name>>> {
    arch.iter().find_map(|definition| match definition {
        Def::Val(name, arguments, _) if *name == function => Some(arguments.clone()),
        _ => None,
    })
}

fn inject_excluded_guard<B: BV>(
    symtab: &mut Symtab,
    arch: &mut [Def<Name, B>],
    type_info: &IRTypeInfo,
    function_name: &str,
    address_index: usize,
    width_index: usize,
    ranges: &[(u64, u64)],
) -> Result<(), String> {
    let function =
        symtab.get(function_name).ok_or_else(|| format!("RISC-V 模型缺少关键物理访存函数 {function_name}"))?;
    let signature =
        function_signature(arch, function).ok_or_else(|| format!("RISC-V 模型缺少函数 {function_name} 的类型声明"))?;
    let (address_ty, width_ty) = signature
        .get(address_index)
        .zip(signature.get(width_index))
        .ok_or_else(|| format!("RISC-V 函数 {function_name} 缺少物理地址或访问宽度参数"))?;
    let (_, arguments, body) = arch
        .iter_mut()
        .find_map(|definition| match definition {
            Def::Fn(name, arguments, body) if *name == function => Some((name, arguments, body)),
            _ => None,
        })
        .ok_or_else(|| format!("RISC-V 模型缺少关键物理访存函数体 {function_name}"))?;
    let (address, width) = arguments
        .get(address_index)
        .zip(arguments.get(width_index))
        .ok_or_else(|| format!("RISC-V 函数 {function_name} 缺少物理地址或访问宽度形参"))?;
    let source = SourceLoc::command_line();
    let mut prefix = Vec::new();
    let address = address_expression(type_info, *address, address_ty, function_name)?;
    let width = width_to_bits(symtab, &mut prefix, *width, width_ty, source, function_name)?;
    let condition = disjoint_excluded(symtab, &mut prefix, address, width, ranges, source);
    let assertion_result = symtab.gensym();
    prefix.push(Unlabeled(Instr::Decl(assertion_result, Ty::Unit, source)));
    prefix.push(Unlabeled(Instr::Call(
        Loc::Id(assertion_result),
        false,
        SAIL_ASSERT,
        vec![condition, Exp::String("RISC-V excluded 物理访问".to_string())],
        source,
    )));
    prefix.extend(label_instrs(std::mem::take(body)));
    *body = unlabel_instrs(prefix);
    Ok(())
}

/// 在 RISC-V 物理访存入口前插入 excluded 访问断言。
///
/// 只在 target 配置期改写 Sail IR；通用执行器不识别任何 RISC-V 函数或设备名。
pub fn configure_excluded_accesses<B: BV>(
    merged: &toml::Value,
    config: &ISAConfig<B>,
    symtab: &mut Symtab,
    arch: &mut [Def<Name, B>],
) -> Result<(), String> {
    let platform = RiscvPlatformConfig::from_merged_toml(merged)?;
    let ranges = excluded_ranges(config.memory_regions.as_deref(), &platform)?;
    if ranges.is_empty() {
        return Ok(());
    }
    let type_info = IRTypeInfo::new(arch);
    let required = [("zphys_access_check", 2, 3), ("zmem_write_ea", 0, 1)];
    for (name, address, width) in required {
        inject_excluded_guard(symtab, arch, &type_info, name, address, width, &ranges)?;
    }
    let read = if symtab.get("zmem_read_priv_meta_with_access_check").is_some() {
        ("zmem_read_priv_meta_with_access_check", 2, 3)
    } else {
        ("zmem_read_priv_meta", 2, 3)
    };
    let write = if symtab.get("zmem_write_value_priv_meta_with_access_check").is_some() {
        ("zmem_write_value_priv_meta_with_access_check", 0, 1)
    } else {
        ("zmem_write_value_priv_meta", 0, 1)
    };
    inject_excluded_guard(symtab, arch, &type_info, read.0, read.1, read.2, &ranges)?;
    inject_excluded_guard(symtab, arch, &type_info, write.0, write.1, write.2, &ranges)?;

    // 上述四层覆盖 zphys_access_check、mem_write_ea，以及读写入口各一个。
    // 这些入口在本模型中形成唯一调用链，之后才可能到 pmaCheck/pmpCheck、
    // MMIO/CLINT 分派或 read_ram/write_ram；下游不重复加守卫，避免一个访存
    // 多次分裂同一符号条件。
    Ok(())
}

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

#[cfg(test)]
mod excluded_access_tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::config::{ISAConfig, MemoryRegionConfig};

    const BASE_CONFIG: &str = r#"
        pc = "PC"

        [[toolchain]]
        name = "default"
        assembler = "as"
        objdump = "objdump"
        nm = "nm"
        linker = "ld"

        [mmu]
        page_table_base = "0"
        page_size = "4096"
        s2_page_table_base = "0"
        s2_page_size = "4096"

        [threads]
        base = "0"
        top = "4096"
        stride = "4096"

        [symbolic_addrs]
        base = "4096"
        top = "8192"
        stride = "16"
    "#;

    fn guard_function(
        symtab: &mut Symtab,
        name: &'static str,
        argument_count: usize,
        address_index: usize,
        width_index: usize,
        address_ty: Ty<Name>,
    ) -> Vec<Def<Name, B64>> {
        let function = symtab.intern(name);
        let arguments: Vec<_> = (0..argument_count).map(|_| symtab.gensym()).collect();
        let mut signature = vec![Ty::Bool; argument_count];
        signature[address_index] = address_ty;
        signature[width_index] = Ty::I64;
        vec![Def::Val(function, signature, Ty::Unit), Def::Fn(function, arguments, vec![Instr::End])]
    }

    fn old_entry_arch_with_address_type(symtab: &mut Symtab, address_ty: Ty<Name>) -> Vec<Def<Name, B64>> {
        let to_bits = symtab.intern("zto_bits");
        let i64_to_i = symtab.intern("zz5i64zDzKz5i");
        let mut arch =
            vec![Def::Val(to_bits, vec![Ty::I128, Ty::I128], Ty::AnyBits), Def::Val(i64_to_i, vec![Ty::I64], Ty::I128)];
        arch.extend(guard_function(symtab, "zphys_access_check", 5, 2, 3, address_ty.clone()));
        arch.extend(guard_function(symtab, "zmem_read_priv_meta", 8, 2, 3, address_ty.clone()));
        arch.extend(guard_function(symtab, "zmem_write_value_priv_meta", 9, 0, 1, address_ty.clone()));
        arch.extend(guard_function(symtab, "zmem_write_ea", 5, 0, 1, address_ty.clone()));
        arch.extend(guard_function(symtab, "zpmaCheck", 4, 0, 1, address_ty.clone()));
        arch.extend(guard_function(symtab, "zpmpCheck", 4, 0, 1, address_ty));
        arch
    }

    fn old_entry_arch(symtab: &mut Symtab) -> Vec<Def<Name, B64>> {
        old_entry_arch_with_address_type(symtab, Ty::Bits(64))
    }

    fn contains_zero_extend(expression: &Exp<Name>, extension: u32, operand: &Exp<Name>) -> bool {
        match expression {
            Exp::Call(Op::ZeroExtend(actual_extension), arguments) => {
                let matches_operand = match (arguments.as_slice(), operand) {
                    ([Exp::Id(actual)], Exp::Id(expected)) => actual == expected,
                    ([Exp::Field(actual_base, actual_field)], Exp::Field(expected_base, expected_field)) => {
                        actual_field == expected_field
                            && matches!(
                                (&**actual_base, &**expected_base),
                                (Exp::Id(actual), Exp::Id(expected)) if actual == expected
                            )
                    }
                    _ => false,
                };
                (*actual_extension == extension && matches_operand)
                    || arguments.iter().any(|argument| contains_zero_extend(argument, extension, operand))
            }
            Exp::Call(_, arguments) => {
                arguments.iter().any(|argument| contains_zero_extend(argument, extension, operand))
            }
            Exp::Struct(_, fields) => fields.iter().any(|(_, value)| contains_zero_extend(value, extension, operand)),
            Exp::Kind(_, value) | Exp::Unwrap(_, value) | Exp::Field(value, _) => {
                contains_zero_extend(value, extension, operand)
            }
            Exp::Id(_)
            | Exp::Ref(_)
            | Exp::Bool(_)
            | Exp::Bits(_)
            | Exp::String(_)
            | Exp::Unit
            | Exp::I64(_)
            | Exp::I128(_)
            | Exp::Undefined(_) => false,
        }
    }

    fn test_config(symtab: &mut Symtab, arch: &[Def<Name, B64>], body: &str) -> ISAConfig<B64> {
        symtab.intern("zPC");
        let type_info = IRTypeInfo::new(arch);
        ISAConfig::parse(&format!("{BASE_CONFIG}\n{body}"), None, symtab, &type_info).unwrap()
    }

    #[test]
    fn excluded_ranges_合并三种来源的相邻区间() {
        let config: toml::Value = r#"
            [[pma_regions]]
            name = "forbidden"
            base = 0x2000
            size = 0x1000
            attr = "forbidden"

            [platform.harness]
            reserved = [0x3000, 0x4000]
        "#
        .parse()
        .unwrap();
        let platform = RiscvPlatformConfig::from_merged_toml(&config).unwrap();
        let memory = [
            MemoryRegionConfig {
                name: "excluded".to_string(),
                base: 0x1000,
                size: 0x1000,
                region_type: MemoryRegionType::Excluded,
            },
            MemoryRegionConfig {
                name: "empty".to_string(),
                base: 0x4000,
                size: 0,
                region_type: MemoryRegionType::Excluded,
            },
        ];
        assert_eq!(excluded_ranges(Some(&memory), &platform).unwrap(), vec![(0x1000, 0x4000)]);
    }

    #[test]
    fn excluded_guard_入口插入断言和无符号边界比较() {
        let mut symtab = Symtab::new();
        let function = symtab.intern("zphysical");
        let address = symtab.intern("zaddress");
        let width = symtab.intern("zwidth");
        let mut arch: Vec<Def<Name, B64>> = vec![
            Def::Val(function, vec![Ty::Bits(64), Ty::I64], Ty::Unit),
            Def::Fn(function, vec![address, width], vec![Instr::End]),
        ];
        let type_info = IRTypeInfo::new(&arch);
        inject_excluded_guard(&mut symtab, &mut arch, &type_info, "zphysical", 0, 1, &[(0x1000, 0x2000)]).unwrap_err();

        let to_bits = symtab.intern("zto_bits");
        let i64_to_i = symtab.intern("zz5i64zDzKz5i");
        arch.splice(
            0..0,
            [Def::Val(to_bits, vec![Ty::I128, Ty::I128], Ty::AnyBits), Def::Val(i64_to_i, vec![Ty::I64], Ty::I128)],
        );
        inject_excluded_guard(&mut symtab, &mut arch, &type_info, "zphysical", 0, 1, &[(0x1000, 0x2000)]).unwrap();
        let Def::Fn(_, _, body) = arch.last().unwrap() else { panic!("测试函数必须保留") };
        assert!(body
            .iter()
            .any(|instruction| matches!(instruction, Instr::Call(_, _, function, _, _) if *function == SAIL_ASSERT)));
        assert_eq!(
            body.iter().filter(|instruction| matches!(instruction, Instr::PrimopBinary(_, _, _, _, _))).count(),
            3
        );
        assert!(body.iter().any(|instruction| matches!(instruction, Instr::PrimopBinary(_, _, left, _, _) if matches!(left, Exp::Call(Op::Bvsub, _)))));
    }

    #[test]
    fn excluded_guard_缺类型声明硬失败() {
        let mut symtab = Symtab::new();
        symtab.intern("zmissing");
        let mut arch: Vec<Def<Name, B64>> = Vec::new();
        let type_info = IRTypeInfo::new(&arch);
        let error = inject_excluded_guard(&mut symtab, &mut arch, &type_info, "zmissing", 0, 1, &[(0x1000, 0x2000)])
            .unwrap_err();
        assert_eq!(error, "RISC-V 模型缺少函数 zmissing 的类型声明");
    }

    #[test]
    fn excluded_guard_缺关键函数体硬失败() {
        let mut symtab = Symtab::new();
        let function = symtab.intern("zmissing_body");
        let mut arch: Vec<Def<Name, B64>> = vec![Def::Val(function, vec![Ty::Bits(64), Ty::I64], Ty::Unit)];
        let type_info = IRTypeInfo::new(&arch);
        let error =
            inject_excluded_guard(&mut symtab, &mut arch, &type_info, "zmissing_body", 0, 1, &[(0x1000, 0x2000)])
                .unwrap_err();
        assert_eq!(error, "RISC-V 模型缺少关键物理访存函数体 zmissing_body");
    }

    #[test]
    fn excluded_guard_旧入口名称全部注入且空集合零改写() {
        let mut symtab = Symtab::new();
        let mut arch = old_entry_arch(&mut symtab);
        let merged: toml::Value =
            "[[memory_regions]]\nname = 'excluded'\nbase = 4096\nsize = 4096\nregion_type = 'excluded'"
                .parse()
                .unwrap();
        let config = test_config(
            &mut symtab,
            &arch,
            "[[memory_regions]]\nname = 'excluded'\nbase = 4096\nsize = 4096\nregion_type = 'excluded'",
        );
        configure_excluded_accesses(&merged, &config, &mut symtab, &mut arch).unwrap();
        let injected = arch
            .iter()
            .filter_map(|definition| match definition {
                Def::Fn(_, _, body) => Some(body),
                _ => None,
            })
            .filter(|body| {
                body.iter().any(
                    |instruction| matches!(instruction, Instr::Call(_, _, function, _, _) if *function == SAIL_ASSERT),
                )
            })
            .count();
        assert_eq!(injected, 4);
        for name in ["zphys_access_check", "zmem_read_priv_meta", "zmem_write_value_priv_meta", "zmem_write_ea"] {
            let function = symtab.get(name).unwrap();
            assert!(arch.iter().any(|definition| matches!(definition, Def::Fn(candidate, _, body) if *candidate == function && body.iter().any(|instruction| matches!(instruction, Instr::Call(_, _, called, _, _) if *called == SAIL_ASSERT)))));
        }
        for name in ["zpmaCheck", "zpmpCheck"] {
            let function = symtab.get(name).unwrap();
            assert!(arch.iter().any(|definition| matches!(definition, Def::Fn(candidate, _, body) if *candidate == function && !body.iter().any(|instruction| matches!(instruction, Instr::Call(_, _, called, _, _) if *called == SAIL_ASSERT)))));
        }

        let mut empty_symtab = Symtab::new();
        let mut empty_arch = Vec::new();
        let empty_merged: toml::Value = "".parse().unwrap();
        let empty_config = test_config(&mut empty_symtab, &empty_arch, "");
        configure_excluded_accesses(&empty_merged, &empty_config, &mut empty_symtab, &mut empty_arch).unwrap();
        assert!(empty_arch.is_empty());
    }

    #[test]
    fn excluded_guard_rv32物理地址零扩展到64位() {
        let mut bare_symtab = Symtab::new();
        let mut bare_arch = old_entry_arch_with_address_type(&mut bare_symtab, Ty::Bits(34));
        let merged: toml::Value =
            "[[memory_regions]]\nname = 'excluded'\nbase = 4096\nsize = 4096\nregion_type = 'excluded'"
                .parse()
                .unwrap();
        let bare_config = test_config(
            &mut bare_symtab,
            &bare_arch,
            "[[memory_regions]]\nname = 'excluded'\nbase = 4096\nsize = 4096\nregion_type = 'excluded'",
        );
        configure_excluded_accesses(&merged, &bare_config, &mut bare_symtab, &mut bare_arch).unwrap();
        let bare_function = bare_symtab.get("zphys_access_check").unwrap();
        let bare_address = bare_arch
            .iter()
            .find_map(|definition| match definition {
                Def::Fn(function, arguments, _) if *function == bare_function => Some(arguments[2]),
                _ => None,
            })
            .unwrap();
        assert!(bare_arch.iter().any(|definition| matches!(definition, Def::Fn(_, _, body) if body.iter().any(|instruction| matches!(instruction, Instr::PrimopBinary(_, _, left, right, _) if contains_zero_extend(left, 30, &Exp::Id(bare_address)) || contains_zero_extend(right, 30, &Exp::Id(bare_address)))))));

        let mut struct_symtab = Symtab::new();
        let struct_name = struct_symtab.intern("zphysaddr34");
        let field = struct_symtab.intern("zbits34");
        let mut struct_arch = vec![Def::Struct(struct_name, vec![(field, Ty::Bits(34))])];
        struct_arch.extend(old_entry_arch_with_address_type(&mut struct_symtab, Ty::Struct(struct_name)));
        let struct_config = test_config(
            &mut struct_symtab,
            &struct_arch,
            "[[memory_regions]]\nname = 'excluded'\nbase = 4096\nsize = 4096\nregion_type = 'excluded'",
        );
        configure_excluded_accesses(&merged, &struct_config, &mut struct_symtab, &mut struct_arch).unwrap();
        let struct_function = struct_symtab.get("zphys_access_check").unwrap();
        let struct_address = struct_arch
            .iter()
            .find_map(|definition| match definition {
                Def::Fn(function, arguments, _) if *function == struct_function => Some(arguments[2]),
                _ => None,
            })
            .unwrap();
        let field_expression = Exp::Field(Box::new(Exp::Id(struct_address)), field);
        assert!(struct_arch.iter().any(|definition| matches!(definition, Def::Fn(_, _, body) if body.iter().any(|instruction| matches!(instruction, Instr::PrimopBinary(_, _, left, right, _) if contains_zero_extend(left, 30, &field_expression) || contains_zero_extend(right, 30, &field_expression))))));
    }
}
