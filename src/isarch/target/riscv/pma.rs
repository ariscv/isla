use isla_lib::bitvector::BV;
use isla_lib::ir::{IRTypeInfo, Name, SharedState, StructFields, Symtab, Ty, Val};
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{smtlib, EnumId, EnumMember, Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use std::collections::HashMap;

pub use crate::isarch::isa::riscv::pma::*;

/// 枚举成员的 IR 名（z 前缀）到 Val::Enum 的转换：symtab 查成员名，enum_members
/// 拿 (序号, 所在枚举)，构造与 IR 枚举身份一致的 EnumMember。
fn pma_enum_member<B: BV>(
    symtab: &Symtab,
    type_info: &IRTypeInfo,
    member_ir_name: &str,
    expected_enum: Name,
    context: &str,
) -> Result<Val<B>, String> {
    let member_name = symtab
        .get(&zencode::encode(member_ir_name))
        .ok_or_else(|| format!("IR 缺少枚举成员 {}（{}）", member_ir_name, context))?;
    let (member, _, enum_name) = type_info
        .enum_members
        .get(&member_name)
        .ok_or_else(|| format!("type_info 缺少枚举成员 {}（{}）", member_ir_name, context))?;
    if *enum_name != expected_enum {
        return Err(format!("IR 枚举成员 {} 与 {} 字段的枚举类型不匹配", member_ir_name, context));
    }
    Ok(Val::Enum(EnumMember { enum_id: EnumId::from_name(*enum_name), member: *member }))
}

/// 按 zPMA record 的字段定义，把配置属性构造成 Val::Struct。字段名从
/// type_info 取（decode 回原始名后匹配配置），IR 新增字段没有对应配置时
/// 硬报错，避免静默产出缺字段的错误地图。
fn pma_attributes_value<B: BV>(
    attributes: &PmaAttributes,
    pma_struct_name: Name,
    symtab: &Symtab,
    type_info: &IRTypeInfo,
) -> Result<Val<B>, String> {
    let struct_def = type_info
        .structs
        .get(&pma_struct_name)
        .ok_or_else(|| format!("type_info 缺少 struct {}（PMA 属性 record）", symtab.to_str(pma_struct_name)))?;

    if struct_def.len() != 11 {
        return Err("IR PMA 属性 record 缺少字段或包含未知字段".to_string());
    }
    let mut fields = StructFields::with_capacity(struct_def.len());
    for (field_name, field_ty) in struct_def {
        let field = zencode::decode(symtab.to_str(*field_name));
        let value = match (field.as_str(), field_ty) {
            ("cacheable", Ty::Bool) => Val::Bool(attributes.cacheable),
            ("coherent", Ty::Bool) => Val::Bool(attributes.coherent),
            ("executable", Ty::Bool) => Val::Bool(attributes.executable),
            ("read_idempotent", Ty::Bool) => Val::Bool(attributes.read_idempotent),
            ("readable", Ty::Bool) => Val::Bool(attributes.readable),
            ("supports_cbo_zero", Ty::Bool) => Val::Bool(attributes.supports_cbo_zzero),
            ("writable", Ty::Bool) => Val::Bool(attributes.writable),
            ("write_idempotent", Ty::Bool) => Val::Bool(attributes.write_idempotent),
            ("misaligned_fault", Ty::Enum(enum_name)) => match attributes.misaligned_fault {
                PmaMisalignedFault::NoFault => {
                    pma_enum_member(symtab, type_info, "NoFault", *enum_name, "misaligned_fault")?
                }
                PmaMisalignedFault::AccessFault => {
                    pma_enum_member(symtab, type_info, "AccessFault", *enum_name, "misaligned_fault")?
                }
                PmaMisalignedFault::AlignmentFault => {
                    pma_enum_member(symtab, type_info, "AlignmentFault", *enum_name, "misaligned_fault")?
                }
            },
            ("atomic_support", Ty::Enum(enum_name)) => {
                let member = match attributes.atomic_support {
                    PmaAtomicSupport::None => "AMONone",
                    PmaAtomicSupport::Swap => "AMOSwap",
                    PmaAtomicSupport::Logical => "AMOLogical",
                    PmaAtomicSupport::Arithmetic => "AMOArithmetic",
                    PmaAtomicSupport::CasW => "AMOCASW",
                    PmaAtomicSupport::CasD => "AMOCASD",
                    PmaAtomicSupport::CasQ => "AMOCASQ",
                };
                pma_enum_member(symtab, type_info, member, *enum_name, "atomic_support")?
            }
            ("reservability", Ty::Enum(enum_name)) => match attributes.reservability {
                PmaReservability::None => pma_enum_member(symtab, type_info, "RsrvNone", *enum_name, "reservability")?,
                PmaReservability::NonEventual => {
                    pma_enum_member(symtab, type_info, "RsrvNonEventual", *enum_name, "reservability")?
                }
                PmaReservability::Eventual => {
                    pma_enum_member(symtab, type_info, "RsrvEventual", *enum_name, "reservability")?
                }
            },
            _ => return Err(format!("zPMA 字段 {}（类型 {:?}）无法从 [[pma_regions]] 配置映射", field, field_ty)),
        };
        fields.insert(*field_name, value);
    }
    Ok(Val::Struct(fields))
}

/// 把配置的 [[pma_regions]] 构造成 zpma_regions 寄存器的值：
/// `Val::List(vec![Val::Struct(zPMA_Region {...})])`。字段名/类型全部从
/// symtab + type_info 查（结构同 generate_default_value 的按 Ty 递归构造，
/// 但取配置值）；配置列表的次序（解析时已按 base 降序）原样保留。
/// zsizze 字段值由调用方逐 region 提供（size_values，与 regions 一一对应）：
/// 具体路径给 Val::Bits，符号路径给声明好的 Val::Symbolic。
fn pma_regions_list_value<B: BV>(
    regions: &[PmaRegionConfig],
    size_values: &[Val<B>],
    symtab: &Symtab,
    type_info: &IRTypeInfo,
) -> Result<Val<B>, String> {
    if regions.len() != size_values.len() {
        panic!("防御性编程：size_values 长度 {} 与 regions 长度 {} 不一致", size_values.len(), regions.len());
    }
    let region_struct_name = symtab
        .get(&zencode::encode("PMA_Region"))
        .ok_or_else(|| "symtab 缺少 struct PMA_Region：当前 IR 不含 zpma_regions 模型".to_string())?;
    let struct_def = type_info
        .structs
        .get(&region_struct_name)
        .ok_or_else(|| "type_info 缺少 struct PMA_Region 定义".to_string())?;

    if struct_def.len() != 4 {
        return Err("IR PMA_Region record 缺少字段或包含未知字段".to_string());
    }
    struct PmaEntry<B> {
        base: u64,
        size_value: Val<B>,
        concrete_size: Option<u64>,
        forbidden: bool,
        attributes: PmaAttributes,
    }
    let mut entries: Vec<PmaEntry<B>> = Vec::with_capacity(regions.len());
    for (region, size_value) in regions.iter().zip(size_values) {
        let concrete_size = match region.size {
            PmaSize::Concrete(size) => Some(size),
            PmaSize::Symbolic { .. } => None,
        };
        // 连续相邻的具体大小 forbidden 区域共享完全相同的全放行属性，合并为单条 zpma_regions 条目，
        // 减少 Sail 遍历 PMA 列表时的无效分支拆裂，同时保持 zpmaCheck 语义 100% 等价。
        if region.forbidden {
            if let (Some(cur_size), Some(prev)) = (concrete_size, entries.last_mut()) {
                if prev.forbidden {
                    if let Some(prev_size) = prev.concrete_size {
                        let merged_base = if region.base.checked_add(cur_size) == Some(prev.base) {
                            Some(region.base)
                        } else if prev.base.checked_add(prev_size) == Some(region.base) {
                            Some(prev.base)
                        } else {
                            None
                        };
                        if let (Some(base), Some(total_size)) = (merged_base, prev_size.checked_add(cur_size)) {
                            prev.base = base;
                            prev.concrete_size = Some(total_size);
                            prev.size_value = Val::Bits(B::new(total_size, 64));
                            continue;
                        }
                    }
                }
            }
        }
        // forbidden（含 attr="forbidden"/"excluded" 与 backing="denied"）不是硬件 PMA 权限策略：
        // target 配置期的物理访问守卫会在进入 zpmaCheck 之前将其排除。这里保留全放行属性，
        // 使 PMA 地图不再额外制造 Access/Alignment Fault，与该单一 excluded 语义一致。
        let attributes =
            if region.forbidden { PmaAttributes::permissive_for_excluded() } else { region.attributes.clone() };
        entries.push(PmaEntry {
            base: region.base,
            size_value: size_value.clone(),
            concrete_size,
            forbidden: region.forbidden,
            attributes,
        });
    }
    let mut items = Vec::with_capacity(entries.len());
    for entry in &entries {
        let mut fields = StructFields::with_capacity(struct_def.len());
        for (field_name, field_ty) in struct_def {
            let field = zencode::decode(symtab.to_str(*field_name));
            let value = match (field.as_str(), field_ty) {
                ("attributes", Ty::Struct(pma_struct_name)) => {
                    pma_attributes_value(&entry.attributes, *pma_struct_name, symtab, type_info)?
                }
                ("base", Ty::Bits(64)) => Val::Bits(B::new(entry.base, 64)),
                ("size", Ty::Bits(64)) => entry.size_value.clone(),
                ("include_in_device_tree", Ty::Bool) => Val::Bool(entry.attributes.include_in_device_tree),
                _ => {
                    return Err(format!(
                        "zPMA_Region 字段 {}（类型 {:?}）无法从 [[pma_regions]] 配置映射",
                        field, field_ty
                    ))
                }
            };
            fields.insert(*field_name, value);
        }
        items.push(Val::Struct(fields));
    }
    Ok(Val::List(items))
}

/// [[pma_regions]] 配置注入。把配置地图构造成 list-of-records 值写入
/// default_registers 的 zpma_regions 键——solve-state 启动时
/// initialize_architecture/initialize_register 用它替代 IR 固化默认地图，模型
/// 的 zpmaCheck/zmatching_pma 逻辑零改动。未配置时调用方不调本函数，沿用 IR
/// 固化默认。只接受全具体 size（符号边界走执行期注入
/// apply_symbolic_pma_regions_to_registers）。
pub fn apply_pma_regions_to_config<B: BV>(
    regions: &[PmaRegionConfig],
    symtab: &Symtab,
    type_info: &IRTypeInfo,
    default_registers: &mut HashMap<Name, Val<B>>,
) -> Result<(), String> {
    let size_values: Vec<Val<B>> = regions
        .iter()
        .map(|region| match region.size {
            PmaSize::Concrete(size) => Val::Bits(B::new(size, 64)),
            PmaSize::Symbolic { .. } => {
                panic!("防御性编程：具体注入路径不得收到 symbolic size（region {}）", region.name)
            }
        })
        .collect();
    let list = pma_regions_list_value(regions, &size_values, symtab, type_info)?;
    // IR 寄存器名 zpma_regions 即 zencode("pma_regions")。
    let name = symtab
        .get(&zencode::encode("pma_regions"))
        .ok_or_else(|| "Could not find register pma_regions when applying PMA configuration".to_string())?;
    default_registers.insert(name, list);
    Ok(())
}

/// 含符号边界的 [[pma_regions]] 执行期注入。符号 zsizze 必须活在
/// 本次求解的 solver 里（config 期没有 solver 上下文），因此不走
/// default_registers，而是在 solve-state 启动、checkpoint 之前把整张地图
/// （具体/符号字段混合）直接赋给执行帧的 zpma_regions 寄存器（镜像符号 PMP
/// 的 apply_symbolic_pmp_to_registers 装配方式）。符号 size 的取值域
/// [min, max]（闭区间）以 bvule 断言附加在主 solver 上，checkpoint 之后所有
/// 路径共享同一组符号声明与域约束。返回 (完整输出键, Sym) 记录，供
/// solve_pre_state 从最终模型输出边界值。
pub fn apply_symbolic_pma_regions_to_registers<'ir, B: BV>(
    regions: &[PmaRegionConfig],
    symtab: &Symtab,
    type_info: &IRTypeInfo,
    regs: &mut RegisterBindings<'ir, B>,
    shared_state: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Vec<(String, Sym)>, String> {
    let mut records = Vec::new();
    let mut size_values: Vec<Val<B>> = Vec::with_capacity(regions.len());
    for region in regions {
        match region.size {
            PmaSize::Concrete(size) => size_values.push(Val::Bits(B::new(size, 64))),
            PmaSize::Symbolic { min, max } => {
                let sym = solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown());
                // 闭区间 [min, max]：min <= size 且 size <= max
                solver.assert(smtlib::Exp::And(
                    Box::new(smtlib::Exp::Bvule(Box::new(smtlib::bits64(min, 64)), Box::new(smtlib::Exp::Var(sym)))),
                    Box::new(smtlib::Exp::Bvule(Box::new(smtlib::Exp::Var(sym)), Box::new(smtlib::bits64(max, 64)))),
                ));
                records.push((format!("pma_regions.{}.size", region.name), sym));
                size_values.push(Val::Symbolic(sym));
            }
        }
    }
    let list = pma_regions_list_value(regions, &size_values, symtab, type_info)?;
    let Some(name) = symtab.get(&zencode::encode("pma_regions")) else {
        return Err("Could not find register pma_regions when applying PMA configuration".to_string());
    };
    regs.assign(name, list, shared_state);
    Ok(records)
}

#[cfg(test)]
mod tests;
