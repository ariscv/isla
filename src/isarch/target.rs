mod arm;
pub use arm::ARM;
pub mod riscv;
pub use riscv::{RiscvPte, RISCV, RV32, RV64};

use super::encoding_slices::EncodingLayout;
use super::exec::FixedInstruction;
use super::value_hints::ValueHintRegisters;
use std::collections::{BTreeMap, HashMap, HashSet};

use isla_lib::bitvector::BV;
use isla_lib::config::{InitialRegisterConfig, SymbolicRegisterConfig, ValueHintTarget};
use isla_lib::error::ExecError;
use isla_lib::fmtval::FmtVal;
use isla_lib::ir::{Bindings, IRTypeInfo, Name, SharedState, Symtab, Ty, UVal, Val};
use isla_lib::memory::{Memory, MemoryByteOrder};
use isla_lib::primop_util::{smt_value, symbolic};
use isla_lib::register::RegisterBindings;
#[cfg(test)]
use isla_lib::smt::EnumId;
use isla_lib::smt::Model;
use isla_lib::smt::{smtlib, EnumMember, Solver, Sym};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;

#[derive(Debug, Clone)]
pub struct PreStateCtx<B: BV> {
    map: HashMap<Name, Val<B>>,
}

impl<B: BV> Default for PreStateCtx<B> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B: BV> PreStateCtx<B> {
    pub fn new() -> Self {
        PreStateCtx { map: HashMap::new() }
    }

    pub fn get(&self, name: &Name) -> Option<&Val<B>> {
        self.map.get(name)
    }

    pub fn get_from_str(&self, name_str: &str, symtab: &Symtab) -> Option<&Val<B>> {
        let name_zstr = zencode::encode(name_str);
        let name = symtab.get(&name_zstr)?;
        self.map.get(&name)
    }

    pub fn insert(&mut self, name: Name, value: Val<B>) -> Option<Val<B>> {
        self.map.insert(name, value)
    }

    pub fn insert_from_str(&mut self, name_str: &str, value: Val<B>, symtab: &Symtab) -> Option<Val<B>> {
        let name_zstr = zencode::encode(name_str);
        let name = symtab.get(&name_zstr)?;
        self.map.insert(name, value)
    }

    pub fn iter(&self) -> std::collections::hash_map::Iter<'_, Name, Val<B>> {
        self.map.iter()
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }
}

fn symbolic_register_type<'a, B: BV>(
    csr: &SymbolicRegisterConfig,
    shared_state: &'a SharedState<B>,
) -> (Name, &'a Ty<Name>) {
    let symtab = &shared_state.symtab;
    let name = symtab
        .get(&zencode::encode(csr.register_name()))
        .unwrap_or_else(|| panic!("防御性编程：符号化 CSR {} 不在当前 IR symtab", csr.name));
    let ty =
        shared_state.registers.get(&name).unwrap_or_else(|| panic!("防御性编程：符号化 CSR {} 不是寄存器", csr.name));
    (name, ty)
}

/// 现场前态和缓存前态共用点分字段路径与单字段包装规则。
pub(super) fn register_value<'a, B: BV>(
    csr: &SymbolicRegisterConfig,
    symtab: &Symtab,
    mut value: &'a Val<B>,
) -> Option<&'a Val<B>> {
    if csr.name.contains('.') {
        for field in csr.name.split('.').skip(1) {
            let Val::Struct(fields) = value else { return None };
            value = fields.get(&symtab.get(&zencode::encode(field))?)?;
        }
    } else if let Val::Struct(fields) = value {
        if fields.len() == 1 {
            value = fields.values().next().unwrap();
        }
    }
    Some(value)
}

/// 将同一见证的所有空闲位作为一个可撤销的偏好，缺省时不构造断言。
pub(super) fn idle_register_preference<'a, B: BV + 'a>(
    csrs: &[SymbolicRegisterConfig],
    symtab: &Symtab,
    solver: &Solver<B>,
    pre: impl Fn(&str) -> Option<&'a Val<B>>,
) -> Option<smtlib::Exp<Sym>> {
    use smtlib::Exp::*;
    let mut preference = None;
    for csr in csrs.iter().filter(|csr| csr.idle_mask.bits() != 0) {
        // 缓存可能没有记录未使用的寄存器。缺少前态时无法联合验证，不能只施加余下的偏好。
        let root = pre(csr.register_name())?;
        let bits =
            register_value(csr, symtab, root).unwrap_or_else(|| panic!("空闲偏好 {} 的前态字段与 IR 不一致", csr.name));
        let info = SourceLoc::unknown();
        let width = match bits {
            Val::Symbolic(sym) => solver.length(*sym).expect("空闲偏好只支持位向量前态"),
            Val::Bits(bits) => bits.len(),
            Val::MixedBits(segments) => isla_lib::primop_util::segments_length(segments, solver, info).unwrap(),
            _ => panic!("空闲偏好 {} 的前态不是位向量", csr.name),
        };
        let (mask, value) = csr.idle_expressions(width);
        let input = smt_value(bits, info).unwrap();
        let eq = Eq(Box::new(Bvand(Box::new(input), Box::new(mask))), Box::new(value));
        preference = Some(match preference {
            None => eq,
            Some(previous) => And(Box::new(previous), Box::new(eq)),
        });
    }
    preference
}

/// 同一指令宽度下配对的 IR 编码与译码入口。
#[derive(Clone, Copy)]
pub struct InstructionCodec {
    pub width: u32,
    pub encoder: &'static str,
    pub decoder: &'static str,
}

pub struct InstructionEntryRegisters {
    pub pc: &'static str,
    pub next_pc: &'static str,
    pub reset_address: &'static str,
    pub payload_addr: Option<u64>,
}

pub trait Target<B: BV>
where
    Self: Sync,
{
    fn arch_name(&self) -> &'static str;

    fn sample_isa(&self) -> Option<&dyn super::isa::Isa> {
        None
    }
    /// 仅绑定具体回放的约束，驻留路径保持原始语义。
    fn bind_replay(
        &self,
        _: &[&isla_lib::executor::samples::SamplePath<B>],
        _: super::samples::ReplayContext,
        _: &SharedState<B>,
        _: &mut Solver<B>,
    ) -> Result<super::samples::ReplayPlan, ExecError> {
        Ok(Default::default())
    }
    fn xlen_name(&self) -> &'static str;
    fn xlen(&self) -> &'static str;

    fn arch_pretty_name(&self) -> &'static str {
        self.xlen_name()
    }

    fn reg_list(&self) -> Vec<String>;

    /// 单指令入口的 PC、nextPC 与可选的回放载荷地址。
    fn instruction_entry_registers(&self) -> Option<InstructionEntryRegisters> {
        None
    }

    /// 指令联合类型和汇编转换函数在 IR 中的编码名称。
    fn instruction_union(&self) -> &'static str {
        ""
    }

    fn assembly_function(&self) -> &'static str {
        ""
    }

    /// 为 IR 中未定宽的位向量寄存器提供宽度。
    fn register_bit_width(&self, _: &str, _: &Bindings<B>, _: &Symtab) -> Option<u32> {
        None
    }

    /// 按编码优先级列出目标的入口。
    fn instruction_codecs(&self) -> &'static [InstructionCodec] {
        &[]
    }

    /// 按归一化的 clause 名查询编码分片布局。
    fn encoding_slice_layout(&self, _: &str) -> Option<EncodingLayout> {
        None
    }

    fn extension_clauses(&self, _: &str) -> Vec<String> {
        Vec::new()
    }

    fn dump_unsat_path(&self, _: &mut Solver<B>, _: &str, _: usize) {}

    fn allow_reserved_encodings(&self) -> bool {
        false
    }

    fn validate_fixed_instruction(&self, instruction: FixedInstruction) -> Result<(), String> {
        if self.instruction_codecs().iter().any(|codec| codec.width == instruction.width) {
            Ok(())
        } else {
            Err(format!("目标没有 {} 位固定编码的译码入口", instruction.width))
        }
    }

    fn validate_slice_encoding(&self, _: FixedInstruction) -> Result<(), String> {
        Ok(())
    }

    fn value_hint_registers(&self, _: ValueHintTarget) -> Option<ValueHintRegisters> {
        None
    }

    /// 目标平台提供的具体区域边界，作为值域提示的优先锚点。
    fn value_hint_regions(&self) -> Vec<(u64, u64)> {
        Vec::new()
    }

    /// 目标平台自身的内存/PMA 区域摘要，用于写入 DAG 缓存 `manifest.json` 做一致性校验。
    fn platform_memory_layout_regions(&self) -> Vec<super::path_cache::ManifestMemoryRegion> {
        Vec::new()
    }

    fn validate_initial_state(&self, entries: &[InitialRegisterConfig]) -> Result<(), String> {
        let _ = entries;
        Ok(())
    }

    /// 模型用于执行一条指令的入口函数。
    fn execution_function(&self, symtab: &Symtab) -> Option<Name> {
        let _ = symtab;
        None
    }

    /// 返回续接调用及其指令参数。缺少续接表示当前返回值已经终结。
    fn execution_continuation<'a>(&self, result: &'a Val<B>, symtab: &Symtab) -> Option<(Name, &'a Val<B>)> {
        let _ = (result, symtab);
        None
    }

    fn is_illegal_instruction(&self, result: &Val<B>, symtab: &Symtab) -> bool {
        let _ = (result, symtab);
        false
    }

    /// 仅在仍满足原路径约束时采用的终态见证偏好。
    fn witness_preference(&self, instruction: &str, symtab: &Symtab) -> Result<Option<smtlib::Exp<Sym>>, ExecError> {
        let _ = (instruction, symtab);
        Ok(None)
    }

    /// 解析已选 target 的配置并准备模型默认值。
    fn configure_model(
        &mut self,
        merged: &toml::Value,
        symtab: &Symtab,
        type_info: &IRTypeInfo,
        defaults: &mut HashMap<Name, Val<B>>,
    ) -> Result<(), String> {
        let _ = (merged, symtab, type_info, defaults);
        Ok(())
    }

    /// 目标模型的内存地址位宽、访存载荷字节序和执行期回调。
    fn memory_address_width(&self) -> u32 {
        64
    }

    fn memory_byte_order(&self) -> MemoryByteOrder {
        MemoryByteOrder::Little
    }

    fn initialize_memory(&self, memory: Option<Memory<B>>, solver: &mut Solver<B>) -> Option<Memory<B>> {
        let memory = memory.map(|mut memory| {
            memory.set_address_layout(self.memory_address_width(), self.memory_byte_order());
            memory
        });
        self.install_memory_callbacks(memory, solver)
    }

    fn install_memory_callbacks(&self, memory: Option<Memory<B>>, _: &mut Solver<B>) -> Option<Memory<B>> {
        memory
    }

    /// setup_pre_state 之后、首次可满足性检查与 checkpoint 之前初始化模型。
    fn initialize_execution<'ir>(
        &mut self,
        regs: &mut RegisterBindings<'ir, B>,
        shared: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        let _ = (regs, shared, solver);
        Ok(())
    }

    /// 最终求解模型的标量输出，键直接用于 isa-state。
    fn model_bindings(&self) -> &[(String, Sym)] {
        &[]
    }

    fn restore_model_bindings(&mut self, bindings: &[(String, Sym)]) -> Result<(), String> {
        if bindings.is_empty() {
            Ok(())
        } else {
            Err("该 target 不支持模型标量绑定".to_string())
        }
    }

    /// `[symbolic_registers]` 声明的 CSR 符号化条目。配置期无 solver，
    /// 注入推迟到 solve-state 启动（apply_symbolic_csrs_to_registers）。
    fn symbolic_csrs(&self) -> &[SymbolicRegisterConfig] {
        &[]
    }

    /// 现场注入和缓存读取都按当前 IR 及目标配置解析位宽，不依赖路径是否记录了前态。
    fn symbolic_register_bits(
        &self,
        csr: &SymbolicRegisterConfig,
        ty: &Ty<Name>,
        shared_state: &SharedState<B>,
        lets: &Bindings<B>,
    ) -> Result<(Vec<Name>, u32), ExecError> {
        let symtab = &shared_state.symtab;
        let mut field_path = Vec::new();
        let mut field_ty = ty;
        let explicit_path = csr.name.contains('.');
        for field_text in csr.name.split('.').skip(1) {
            let Ty::Struct(id) = field_ty else {
                return Err(ExecError::Type(
                    format!("symbolic_registers.{}：{} 的上级须为结构体", csr.name, field_text),
                    SourceLoc::unknown(),
                ));
            };
            let fields = shared_state.type_info.structs.get(id).expect("结构体缺少 IR 类型定义");
            let field = symtab
                .get(&zencode::encode(field_text))
                .filter(|field| fields.contains_key(field))
                .ok_or_else(|| {
                    ExecError::Type(
                        format!("symbolic_registers.{}：IR 中没有字段 {}", csr.name, field_text),
                        SourceLoc::unknown(),
                    )
                })?;
            field_path.push(field);
            field_ty = &fields[&field];
        }
        if !explicit_path {
            if let Ty::Struct(id) = field_ty {
                let fields = shared_state.type_info.structs.get(id).expect("结构体缺少 IR 类型定义");
                assert_eq!(fields.len(), 1, "符号化寄存器 {} 隐式路径只支持单 bits 字段", csr.name);
                let (&field, ty) = fields.iter().next().unwrap();
                field_path.push(field);
                field_ty = ty;
            }
        }
        let width = match field_ty {
            Ty::Bits(width) => *width,
            Ty::Bit => 1,
            Ty::AnyBits => {
                self.register_bit_width(&csr.name, lets, symtab).expect("目标须为符号化寄存器提供未定宽位向量的宽度")
            }
            other => panic!("符号化寄存器 {} 的 IR 字段类型 {:?} 不是位向量", csr.name, other),
        };
        assert!(width > 0, "符号化寄存器 {} 必须为正位宽", csr.name);
        csr.check_idle_width(width);
        Ok((field_path, width))
    }

    fn validate_cached_idle_masks(&self, shared_state: &SharedState<B>, lets: &Bindings<B>) -> Result<(), ExecError> {
        for csr in self.symbolic_csrs().iter().filter(|csr| csr.idle_mask.bits() != 0) {
            let (_, ty) = symbolic_register_type(csr, shared_state);
            self.symbolic_register_bits(csr, ty, shared_state, lets)?;
        }
        Ok(())
    }

    /// CSR 符号化注入（setup_pre_state 之后、checkpoint 之前）。对每个
    /// 声明的 CSR 按其 IR 类型声明 solver 符号常量、附加位级钉死断言
    /// `(sym & pin_mask) == pin_value`、位组非零域断言（组内按位或 != 0）与
    /// 派生位等价断言（target 位 ⇔ OR(每组组内全 1)，双向），
    /// 然后覆盖执行帧寄存器并同步 pre_state 记录（沿用 setup_pre_state 的
    /// "执行与输出同一变量"约定）。顶层位向量和单字段包装沿用原配置，
    /// 多字段结构通过点分路径选择位向量字段。平铺形状示例：`Ty::Bits(w)` 或单 `bits(w)` 字段的 struct（mstatus
    /// `struct zMstatus { zbits: %bv64 }` 即后者）；`allowed` 支持枚举成员集合。
    /// 枚举约束复用初态符号，类型或成员配置错误直接报错，其余内部形状错误硬 panic。
    fn apply_symbolic_csrs_to_registers<'ir>(
        &mut self,
        regs: &mut RegisterBindings<'ir, B>,
        shared_state: &SharedState<'ir, B>,
        lets: &Bindings<B>,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        let csrs: Vec<SymbolicRegisterConfig> = self.symbolic_csrs().to_vec();
        for csr in &csrs {
            let symtab = &shared_state.symtab;
            let (name, ty) = symbolic_register_type(csr, shared_state);
            if let Some(allowed) = &csr.allowed {
                let Ty::Enum(enum_name) = ty else {
                    return Err(ExecError::Type(
                        format!("symbolic_registers.{}.allowed 只支持枚举寄存器", csr.name),
                        SourceLoc::unknown(),
                    ));
                };
                let members = shared_state.type_info.enums.get(enum_name).expect("枚举寄存器缺少类型定义");
                let mut choices = Vec::new();
                for member in allowed {
                    let member_name = symtab
                        .get(&zencode::encode(member))
                        .filter(|name| members.contains(name))
                        .ok_or_else(|| {
                            ExecError::Type(
                                format!("symbolic_registers.{}.allowed：{} 不是该寄存器的枚举成员", csr.name, member),
                                SourceLoc::unknown(),
                            )
                        })?;
                    choices.push(EnumMember::from_name(member_name, shared_state));
                }
                // 复用初态符号；不在 reg_list 中的声明沿用 symbolic 抽象创建。
                let value = match self.pre_state().get(&name) {
                    Some(Val::Symbolic(sym)) => Val::Symbolic(*sym),
                    Some(other) => {
                        return Err(ExecError::Type(
                            format!("符号化寄存器 {} 与具体初态 {:?} 冲突", csr.name, other),
                            SourceLoc::unknown(),
                        ))
                    }
                    None => symbolic(ty, shared_state, solver, SourceLoc::unknown())?,
                };
                let exp = smt_value(&value, SourceLoc::unknown())?;
                solver.assert(
                    choices
                        .into_iter()
                        .map(|member| smtlib::Exp::Eq(Box::new(exp.clone()), Box::new(smtlib::Exp::Enum(member))))
                        .reduce(|lhs, rhs| smtlib::Exp::Or(Box::new(lhs), Box::new(rhs)))
                        .expect("配置解析已拒绝空枚举允许集合"),
                );
                regs.assign(name, value.clone(), shared_state);
                self.pre_state_mut().insert(name, value);
                continue;
            }
            let explicit_path = csr.name.contains('.');
            let (field_path, width) = self.symbolic_register_bits(csr, ty, shared_state, lets)?;
            assert!(
                csr.pin_mask.bits() <= u64::from(width),
                "符号化寄存器 {} 的 pin_mask 0x{:x} 含超出 {} 位宽的钉死位",
                csr.name,
                csr.pin_mask,
                width
            );

            // 复用初态字段的符号，保留配置约束及同一结构内已注入的其他字段。
            let existing = self.pre_state().get(&name);
            let existing_bits = field_path.iter().fold(existing, |value, field| {
                value.map(|value| {
                    let Val::Struct(fields) = value else { panic!("初态值与 IR 结构类型应一致") };
                    &fields[field]
                })
            });
            let sym = match existing_bits {
                Some(Val::Symbolic(sym)) => {
                    assert_eq!(solver.length(*sym), Some(width), "CSR 与初态符号位宽必须一致");
                    *sym
                }
                // 显式字段可覆盖 IR 初始化留下的具体值，包括先前注入的兄弟字段旁的值。
                Some(_) if explicit_path => solver.declare_const(smtlib::Ty::BitVec(width), SourceLoc::unknown()),
                Some(other) => {
                    return Err(ExecError::Type(
                        format!("符号化寄存器 {} 与具体初态 {:?} 冲突", csr.name, other),
                        SourceLoc::unknown(),
                    ));
                }
                None => solver.declare_const(smtlib::Ty::BitVec(width), SourceLoc::unknown()),
            };
            if csr.pin_mask.bits() != 0 {
                let (mask, value) = csr.pin_expressions(width);
                solver.assert(smtlib::Exp::Eq(
                    Box::new(smtlib::Exp::Bvand(Box::new(smtlib::Exp::Var(sym)), Box::new(mask))),
                    Box::new(value),
                ));
            }
            for group in &csr.nonzero_groups {
                for &bit in group {
                    if bit >= width {
                        panic!("防御性编程：符号化 CSR {} 的 nonzero 组位 {} 超出 {} 位宽", csr.name, bit, width);
                    }
                }
                let or_exp = group
                    .iter()
                    .map(|&bit| smtlib::Exp::Extract(bit, bit, Box::new(smtlib::Exp::Var(sym))))
                    .reduce(|lhs, rhs| smtlib::Exp::Bvor(Box::new(lhs), Box::new(rhs)))
                    .expect("防御性编程：配置解析已拒绝空 nonzero 组");
                solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Eq(
                    Box::new(or_exp),
                    Box::new(smtlib::bits64(0, 1)),
                ))));
            }
            // 派生位等价约束（双向，非单向蕴含）：
            //   target 位 == OR(每组组内 AND 全 1)
            // 任一组全 1 则 target 必 1，target 为 1 则必有某组全 1。用于只读
            // 镜像位（mstatus.SD ⇔ FS=11 ∨ VS=11 ∨ XS=11）：钉 0 与位组自由
            // 取值矛盾，等价约束保持模型值架构自洽（重放侧 WARL 同一投影）。
            if let Some(derive) = &csr.derive_bit {
                if derive.bit >= width {
                    panic!("防御性编程：符号化 CSR {} 的派生位 {} 超出 {} 位宽", csr.name, derive.bit, width);
                }
                for group in &derive.groups {
                    for &bit in group {
                        if bit >= width {
                            panic!("防御性编程：符号化 CSR {} 的派生组位 {} 超出 {} 位宽", csr.name, bit, width);
                        }
                    }
                }
                let target_exp = smtlib::Exp::Extract(derive.bit, derive.bit, Box::new(smtlib::Exp::Var(sym)));
                let or_exp = derive
                    .groups
                    .iter()
                    .map(|group| {
                        group
                            .iter()
                            .map(|&bit| smtlib::Exp::Extract(bit, bit, Box::new(smtlib::Exp::Var(sym))))
                            .reduce(|lhs, rhs| smtlib::Exp::Bvand(Box::new(lhs), Box::new(rhs)))
                            .expect("防御性编程：配置解析已拒绝空派生组")
                    })
                    .reduce(|lhs, rhs| smtlib::Exp::Bvor(Box::new(lhs), Box::new(rhs)))
                    .expect("防御性编程：配置解析已拒绝空派生 groups");
                solver.assert(smtlib::Exp::Eq(Box::new(target_exp), Box::new(or_exp)));
            }
            let value = if field_path.is_empty() {
                Val::Symbolic(sym)
            } else if !explicit_path && existing.is_none() {
                Val::Struct([(field_path[0], Val::Symbolic(sym))].into_iter().collect())
            } else {
                let mut root = match existing.or_else(|| regs.get_last_if_initialized(name)) {
                    Some(value) => value.clone(),
                    None => symbolic(ty, shared_state, solver, SourceLoc::unknown())?,
                };
                let mut value = &mut root;
                for field in field_path {
                    let Val::Struct(fields) = value else { panic!("初态值与 IR 结构类型应一致") };
                    value = fields.get_mut(&field).expect("初态结构缺少 IR 字段");
                }
                *value = Val::Symbolic(sym);
                root
            };
            regs.assign(name, value.clone(), shared_state);
            self.pre_state_mut().insert(name, value);
        }
        Ok(())
    }

    /// 物化阶段的 encdec/assembly 门按具体 CSR 值评估（try_get_assembly_*
    /// 用独立 solver 执行 zencdec/zassembly，符号 CSR 必须先按当前路径模型
    /// 具体化，否则门会一直读到 defaults 的旧具体值或让守卫在门外 fork）。
    /// 克隆寄存器表并把每个符号 CSR 替换为其模型值。
    fn concretize_symbolic_csrs<'ir>(
        &self,
        regs: &RegisterBindings<'ir, B>,
        model: &mut Model<'_, B>,
        shared_state: &SharedState<'ir, B>,
    ) -> Result<RegisterBindings<'ir, B>, ExecError> {
        let mut cloned = regs.clone();
        for csr in self.symbolic_csrs() {
            let symtab = &shared_state.symtab;
            let name = symtab
                .get(&zencode::encode(csr.register_name()))
                .unwrap_or_else(|| panic!("防御性编程：符号化 CSR {} 不在当前 IR symtab", csr.name));
            let value = self
                .pre_state()
                .get(&name)
                .unwrap_or_else(|| panic!("防御性编程：符号化 CSR {} 缺少注入期 pre_state 记录", csr.name));
            let concrete = model.get_val(value)?;
            cloned.assign(name, concrete, shared_state);
        }
        Ok(cloned)
    }

    /// 必输出寄存器判定：即使当前路径未约束（模型取 Arbitrary），也必须以
    /// complete model 补齐具体值写入 isa-state 的寄存器。默认无必输出寄存器。
    ///
    /// 原 `vector_context_registers`（RV64 覆写 vl/vstart/vtype/vcsr）的扩展
    /// f0-f31/向量寄存器 与 V 上下文同因——访存路径只把寄存器值织进 DefineConst 链、不产生断言，最终
    /// 模型不解释即被 arbitrary 过滤丢弃；而 JSON 的 post-memory 写数据又经
    /// complete model 补全输出具体值，重放侧没有 isa-state 初值可编程
    /// FPR/VPR，只能用 emu 自身复位值，post 期望不可比。寄存器值必须与 post
    /// 数据同源输出。
    fn must_output_register(&self, _: &str) -> bool {
        false
    }

    fn initial_state(&self) -> &[InitialRegisterConfig] {
        &[]
    }

    fn setup_pre_state<'ir>(
        &mut self,
        regs: &mut RegisterBindings<'ir, B>,
        lets: &Bindings<'ir, B>,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        fixed_prestate: &HashMap<Name, Val<B>>,
    ) -> Result<(), ExecError> {
        // reg_list 是本次求解关注的寄存器集合；这里对集合中的每个寄存器建立独立的 pre-state 符号值。
        let mut reg_names = self.reg_list();
        let initial_state = self.initial_state().to_vec();
        for entry in &initial_state {
            let name = shared_state.symtab.get(&zencode::encode(&entry.name)).ok_or_else(|| {
                ExecError::Type(format!("initial_state.{} 不存在于 IR", entry.name), SourceLoc::unknown())
            })?;
            let mut ty = shared_state.registers.get(&name).ok_or_else(|| {
                ExecError::Type(format!("initial_state.{} 不是寄存器", entry.name), SourceLoc::unknown())
            })?;
            // 用户配置的类型错误必须在符号化和修改寄存器之前报告；Poison 断言仍用于内部不变量。
            while let Ty::Struct(id) = ty {
                let fields = shared_state.type_info.structs.get(id).expect("防御性编程：寄存器结构缺少类型定义");
                if fields.len() != 1 {
                    return Err(ExecError::Type(
                        format!("initial_state.{} 需要单字段位向量结构", entry.name),
                        SourceLoc::unknown(),
                    ));
                }
                ty = fields.values().next().unwrap();
            }
            match ty {
                Ty::Bits(width) if *width > 0 => (),
                Ty::Bit | Ty::I64 | Ty::I128 => (),
                Ty::AnyBits if self.register_bit_width(&entry.name, lets, &shared_state.symtab).is_some() => (),
                _ => {
                    return Err(ExecError::Type(
                        format!("initial_state.{} 仅支持非零宽度位向量寄存器", entry.name),
                        SourceLoc::unknown(),
                    ))
                }
            }
            if !reg_names.contains(&entry.name) {
                reg_names.push(entry.name.clone());
            }
        }
        // pre_state 保存这些符号值，供执行路径结束后的 solve_pre_state 从模型中取回。
        let symtab = &shared_state.symtab;
        let mut assigned = HashSet::new();
        let entry_registers = self.instruction_entry_registers();
        for reg_name_str in reg_names.into_iter() {
            let is_pc = entry_registers.as_ref().is_some_and(|entry| reg_name_str == entry.pc);
            let is_next_pc = entry_registers.as_ref().is_some_and(|entry| reg_name_str == entry.next_pc);
            if (is_pc || is_next_pc) && !initial_state.iter().any(|entry| entry.name == reg_name_str) {
                continue;
            }
            // 某些目标配置可能列出了当前 IR 中不存在的寄存器；这种寄存器不参与本次执行。
            let Some(name) = symtab.get(&zencode::encode(&reg_name_str)) else { continue };
            // shared_state.registers 是寄存器类型表。名称存在但不在类型表中说明 IR 内部不变量被破坏。
            let ty =
                shared_state.registers.get(&name).unwrap_or_else(|| panic!("防御性编程：{} 不是寄存器", reg_name_str));
            let recorded = if let Some(value) = fixed_prestate.get(&name) {
                value.clone()
            } else if is_pc {
                regs.get_last_if_initialized(name).expect("应用入口 PC 初态约束前必须初始化 PC").clone()
            } else {
                let resolved;
                let ty = if matches!(ty, Ty::AnyBits) {
                    let width = self
                        .register_bit_width(&reg_name_str, lets, symtab)
                        .filter(|&width| width > 0)
                        .unwrap_or_else(|| panic!("目标须为寄存器 {} 提供正位宽", reg_name_str));
                    resolved = Ty::Bits(width);
                    &resolved
                } else {
                    ty
                };
                symbolic(ty, shared_state, solver, SourceLoc::unknown()).unwrap_or_else(|err| {
                    panic!("防御性编程：寄存器 {} 无法符号化，类型 {:?}: {:?}", reg_name_str, ty, err)
                })
            };
            // Poison 表示该类型不能表达为求解器值；这是不可恢复的内部错误。
            if matches!(recorded, Val::Poison) {
                panic!("防御性编程：寄存器 {} 的类型 {:?} 无法表示为符号值", reg_name_str, ty);
            }
            // 同一个符号值既覆盖执行帧中的寄存器，也记录到 pre_state，保证执行和输出使用同一变量。
            regs.assign(name, recorded.clone(), shared_state);
            self.pre_state_mut().insert(name, recorded);
            assigned.insert(name);
        }

        for (&name, value) in fixed_prestate {
            if assigned.insert(name) {
                regs.assign(name, value.clone(), shared_state);
                self.pre_state_mut().insert(name, value.clone());
            }
        }

        for entry in &initial_state {
            let mut value = self.pre_state().get_from_str(&entry.name, symtab).unwrap();
            while let Val::Struct(fields) = value {
                if fields.len() != 1 {
                    return Err(ExecError::Type(
                        format!("initial_state.{} 需要单字段位向量结构", entry.name),
                        SourceLoc::unknown(),
                    ));
                }
                value = fields.values().next().unwrap();
            }
            let width = match value {
                Val::Symbolic(sym) => solver.length(*sym),
                Val::Bits(bits) => Some(bits.len()),
                _ => None,
            }
            .ok_or_else(|| {
                ExecError::Type(format!("initial_state.{} 仅支持位向量寄存器", entry.name), SourceLoc::unknown())
            })?;
            if width == 0 {
                return Err(ExecError::Type(
                    format!("initial_state.{} 不支持零位宽", entry.name),
                    SourceLoc::unknown(),
                ));
            }
            let exp = smt_value(value, SourceLoc::unknown())?;
            for (range, concrete) in &entry.fields {
                let (high, low) = range.unwrap_or((width - 1, 0));
                if high >= width {
                    return Err(ExecError::Type(
                        format!("initial_state.{} 字段超出 {} 位寄存器", entry.name, width),
                        SourceLoc::unknown(),
                    ));
                }
                if let Some(n) = concrete {
                    let field_width = high - low + 1;
                    if field_width < 64 && n >> field_width != 0 {
                        return Err(ExecError::Type(
                            format!("initial_state.{} 具体值超出寄存器宽度", entry.name),
                            SourceLoc::unknown(),
                        ));
                    }
                    solver.assert_eq(
                        smtlib::Exp::Extract(high, low, Box::new(exp.clone())),
                        smtlib::bits64(*n, field_width),
                    );
                }
            }
        }

        // 保留目标的通用注入钩子；配置约束在后续全部初态注入完成后施加。
        self.constrain_pre_state(lets, shared_state, solver)
    }

    // 默认没有额外约束；需要限制 pre-state 合法取值的架构自行覆写。
    fn constrain_pre_state<'ir>(
        &mut self,
        _: &Bindings<'ir, B>,
        _: &SharedState<'ir, B>,
        _: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        Ok(())
    }

    fn domain_manifest(&self, shared_state: &SharedState<B>) -> BTreeMap<String, String> {
        BTreeMap::from([
            ("status".to_string(), "configured".to_string()),
            ("constraint-source".to_string(), "ISA configuration".to_string()),
            ("initial-constraint-count".to_string(), shared_state.initial_constraints.len().to_string()),
            ("symbolic-register-count".to_string(), self.symbolic_csrs().len().to_string()),
        ])
    }

    fn solve_pre_state<'state>(
        &self,
        model: &mut Model<'_, B>,
        shared_state: &SharedState<'state, B>,
    ) -> Result<BTreeMap<String, String>, ExecError> {
        let pre_state = self.pre_state();
        let symtab = &shared_state.symtab;
        let mut result = BTreeMap::new();
        let mut arbitrary_must_output_registers = Vec::new();
        for (name, val) in pre_state.iter() {
            let reg_name = zencode::decode(symtab.to_str(*name));
            // 将 pre_state 中的符号表达式用最终 SMT model 求值并转换为 ISA 状态字符串。
            match FmtVal::from_val(val, model) {
                Ok(fmt_val) => {
                    // 过滤未约束的符号变量（与历史提交 4639bd7 的 isa-state 打印过滤一致）：
                    // is_arbitrary 为真表示该 pre-state 符号在最终 model 中没有被任何约束定值
                    //（complete_model=false 下，z3 对从未出现在断言中的声明常量返回 Arbitrary）。
                    // 这类寄存器对当前指令路径没有实际约束，跳过不输出，避免 isa-state 被全 0
                    // 的 arbitrary 值淹没，只保留真正被符号执行约束过的 pre-state。
                    // 例外（must_output_register）：V 上下文与 f/v 寄存器堆即使
                    // 未约束也必须输出——重放侧需要用与 post-memory 同源的模型值编程
                    // FPR/VPR 初值，缺失会让 emu 退回自身复位值、post 期望不可比。
                    if fmt_val.is_arbitrary() {
                        if self.must_output_register(&reg_name) {
                            arbitrary_must_output_registers.push((*name, val));
                        }
                        continue;
                    }
                    // 当前路径约束过的寄存器直接写入结果。
                    result.insert(reg_name, fmt_val.to_str(shared_state));
                }
                Err(e) => {
                    // 状态字段失败时不能返回一个看似成功的部分 witness。
                    return Err(e);
                }
            }
        }

        if !arbitrary_must_output_registers.is_empty() {
            // 必输出寄存器即使未影响当前路径也必须输出，因此开启 complete model 补齐其具体值。
            model.set_complete_model(true);
            for (name, val) in arbitrary_must_output_registers {
                let reg_name = zencode::decode(symtab.to_str(name));
                let fmt_val = FmtVal::from_val(val, model)?;
                if fmt_val.is_arbitrary() {
                    panic!("防御性编程：complete model 未能具化必输出寄存器 {}", reg_name);
                }
                result.insert(reg_name, fmt_val.to_str(shared_state));
            }
        }

        // target 注入期记录的标量绑定从最终模型取具体值；
        // 与上方过滤规则一致，路径未触及（Arbitrary）的符号不输出。
        for (name, sym) in self.model_bindings() {
            match model.get_var(*sym) {
                Ok(model_val) => {
                    if let Some(fmt_val) = FmtVal::from_model_val(&model_val) {
                        if !fmt_val.is_arbitrary() {
                            result.insert(name.clone(), fmt_val.to_str(shared_state));
                        }
                    }
                }
                Err(error) => {
                    if matches!(error, ExecError::Smt(_)) {
                        return Err(error);
                    }
                }
            }
        }

        Ok(result)
    }

    fn solve_pre_state_complete<'state>(
        &self,
        model: &mut Model<'_, B>,
        shared_state: &SharedState<'state, B>,
    ) -> Result<BTreeMap<String, String>, ExecError> {
        model.set_complete_model(true);
        let mut result = BTreeMap::new();
        for (name, value) in self.pre_state().iter() {
            let register_name = zencode::decode(shared_state.symtab.to_str(*name));
            let formatted = FmtVal::from_val(value, model)?;
            if formatted.is_arbitrary() {
                panic!("防御性编程：complete model 未能具化 pre-state 寄存器 {}", register_name);
            }
            result.insert(register_name, formatted.to_str(shared_state));
        }
        Ok(result)
    }

    fn solve_post_state<'state>(
        &self,
        regs: &RegisterBindings<'state, B>,
        model: &mut Model<'_, B>,
        shared_state: &SharedState<'state, B>,
    ) -> Result<BTreeMap<String, String>, ExecError> {
        model.set_complete_model(true);
        let mut result = BTreeMap::new();
        for (name, _) in self.pre_state().iter() {
            let register_name = zencode::decode(shared_state.symtab.to_str(*name));
            let value = regs
                .get_last_if_initialized(*name)
                .unwrap_or_else(|| panic!("防御性编程：post-state 缺少已初始化的目标寄存器 {}", register_name));
            let formatted = FmtVal::from_val(value, model)?;
            if formatted.is_arbitrary() {
                panic!("防御性编程：complete model 未能具化 post-state 寄存器 {}", register_name);
            }
            result.insert(register_name, formatted.to_str(shared_state));
        }
        Ok(result)
    }

    fn pre_state(&self) -> &PreStateCtx<B>;
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B>;
}

/// CLI 固定 pre-state 输入的严格结构校验。只接受具体值，且递归核对字段、枚举
/// 身份和向量长度；不能使用 Val::plausible 的浅检查替代。
pub fn validate_fixed_prestate_value<B: BV>(
    reg_name: &str,
    reg_id: Name,
    value: &Val<B>,
    ty: &Ty<Name>,
    shared_state: &SharedState<B>,
    declared_width: Option<u32>,
    regs: &RegisterBindings<B>,
) -> Result<(), String> {
    fn validate<B: BV>(
        value: &Val<B>,
        ty: &Ty<Name>,
        shared_state: &SharedState<B>,
        anybits_width: Option<u32>,
    ) -> Result<(), String> {
        let valid = match (value, ty) {
            (Val::I64(_), Ty::I64)
            | (Val::I128(_), Ty::I128)
            | (Val::Bool(_), Ty::Bool)
            | (Val::Unit, Ty::Unit)
            | (Val::String(_), Ty::String) => true,
            (Val::Bits(bits), Ty::Bits(width)) => bits.len() == *width,
            (Val::Bits(bits), Ty::Bit) => bits.len() == 1,
            (Val::Bits(bits), Ty::AnyBits) => anybits_width == Some(bits.len()),
            (Val::MixedBits(segments), Ty::Bits(_) | Ty::AnyBits) => {
                let total: Option<u32> = segments.iter().try_fold(0u32, |length, segment| match segment {
                    isla_lib::ir::BitsSegment::Concrete(bits) => length.checked_add(bits.len()),
                    isla_lib::ir::BitsSegment::Symbolic(_) => None,
                });
                let width = match ty {
                    Ty::Bits(width) => Some(*width),
                    _ => anybits_width,
                };
                total.is_some() && total == width
            }
            (Val::Enum(member), Ty::Enum(enum_id)) => {
                member.enum_id.to_name() == *enum_id
                    && shared_state.type_info.enums.get(enum_id).is_some_and(|members| member.member < members.len())
            }
            (Val::Struct(fields), Ty::Struct(struct_id)) => {
                let field_types = shared_state
                    .type_info
                    .structs
                    .get(struct_id)
                    .ok_or_else(|| format!("IR 缺少结构体 {:?} 定义", struct_id))?;
                if fields.len() != field_types.len() {
                    return Err(format!("结构体字段数不匹配: 期望 {}，实际 {}", field_types.len(), fields.len()));
                }
                for (name, field_ty) in field_types {
                    let field = fields.get(name).ok_or_else(|| format!("结构体缺少字段 {:?}", name))?;
                    validate(field, field_ty, shared_state, None)?;
                }
                true
            }
            (Val::Vector(values), Ty::FixedVector(length, element_ty)) => {
                if values.len() != *length as usize {
                    return Err(format!("定长向量长度不匹配: 期望 {}，实际 {}", length, values.len()));
                }
                for element in values {
                    validate(element, element_ty, shared_state, None)?;
                }
                true
            }
            (Val::Vector(values), Ty::Vector(element_ty)) | (Val::List(values), Ty::List(element_ty)) => {
                for element in values {
                    validate(element, element_ty, shared_state, None)?;
                }
                true
            }
            (Val::Ctor(ctor, payload), Ty::Union(union_id)) => {
                let constructors = shared_state
                    .type_info
                    .unions
                    .get(union_id)
                    .ok_or_else(|| format!("IR 缺少 union {:?} 定义", union_id))?;
                let payload_ty = constructors
                    .iter()
                    .find_map(|(name, ty)| if name == ctor { Some(ty) } else { None })
                    .ok_or_else(|| format!("union {:?} 不含构造子 {:?}", union_id, ctor))?;
                validate(payload, payload_ty, shared_state, None)?;
                true
            }
            _ => false,
        };
        if valid {
            Ok(())
        } else {
            Err(format!("固定值 {:?} 与寄存器类型 {:?} 不匹配", value, ty))
        }
    }

    let anybits_width = if matches!(ty, Ty::AnyBits) {
        declared_width.or_else(|| match regs.get_last_if_initialized(reg_id) {
            Some(Val::Bits(bits)) => Some(bits.len()),
            _ => None,
        })
    } else {
        None
    };
    validate(value, ty, shared_state, anybits_width).map_err(|error| format!("{}: {}", reg_name, error))
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::{Config, Context, SmtResult};

    fn rv64() -> RV64<B64> {
        RV64::default()
    }
    fn rv32() -> RV32<B64> {
        RV32::default()
    }

    #[test]
    fn pte_new_and_extract() {
        let pte = RiscvPte::new(0x1234, 0xF);
        assert_eq!(pte.ppn(), 0x1234);
        assert_eq!(pte.flags(), 0xF);
        assert!(pte.is_valid());
        assert!(pte.has_read());
        assert!(pte.has_write());
        assert!(pte.has_execute());
    }

    #[test]
    fn pte_flag_masks() {
        let pte = RiscvPte::new(0xFFFF_FFFF_FFFF, 0xFF);
        assert_eq!(pte.ppn(), 0xFFF_FFFF_FFF);
        assert_eq!(pte.flags(), 0xFF);
    }

    #[test]
    fn pte_not_valid() {
        let pte = RiscvPte::new(0, 0);
        assert!(!pte.is_valid());
        assert!(!pte.has_read());
        assert!(!pte.has_write());
        assert!(!pte.has_execute());
    }

    #[test]
    fn pte_individual_flags() {
        let r = rv64();
        let pte_v = RiscvPte::new(0, r.pte_v());
        assert!(pte_v.is_valid());
        assert!(!pte_v.has_read());

        let pte_r = RiscvPte::new(0, r.pte_r());
        assert!(!pte_r.is_valid());
        assert!(pte_r.has_read());

        let pte_w = RiscvPte::new(0, r.pte_w());
        assert!(pte_w.has_write());

        let pte_x = RiscvPte::new(0, r.pte_x());
        assert!(pte_x.has_execute());
    }

    #[test]
    fn pte_to_bytes_little_endian() {
        let pte = RiscvPte::new(0, 0x01);
        let bytes = pte.to_bytes();
        assert_eq!(bytes[0], 0x01);
        assert_eq!(bytes[1..], [0u8; 7]);
    }

    #[test]
    fn pte_roundtrip() {
        let r = rv64();
        let ppn = 0xABCD;
        let flags = r.pte_v() | r.pte_r() | r.pte_w() | r.pte_a() | r.pte_d();
        let pte = RiscvPte::new(ppn, flags);
        let reconstructed = RiscvPte::new(pte.ppn(), pte.flags());
        assert_eq!(pte.bits, reconstructed.bits);
    }

    #[test]
    fn sv39_vpn_indices_zero() {
        assert_eq!(rv64().sv39_vpn_indices(0), [0, 0, 0]);
    }

    #[test]
    fn sv39_vpn_indices_known() {
        let indices = rv64().sv39_vpn_indices(0x0400_0000);
        assert_eq!(indices[0], 0);
        assert_eq!(indices[1], 32);
        assert_eq!(indices[2], 0);
    }

    #[test]
    fn sv39_vpn_indices_max() {
        let va = (0x1FFu64 << 12) | (0x1FF << 21) | (0x1FF << 30);
        let indices = rv64().sv39_vpn_indices(va);
        assert_eq!(indices, [511, 511, 511]);
    }

    #[test]
    fn sv48_vpn_indices_zero() {
        assert_eq!(rv64().sv48_vpn_indices(0), [0, 0, 0, 0]);
    }

    #[test]
    fn sv48_vpn_indices_four_levels() {
        let va = (0x1u64 << 12) | (0x2u64 << 21) | (0x3u64 << 30) | (0x4u64 << 39);
        let indices = rv64().sv48_vpn_indices(va);
        assert_eq!(indices, [1, 2, 3, 4]);
    }

    #[test]
    fn ppn_pa_roundtrip() {
        let pa = 0x8000_1000u64;
        let rv64 = rv64();
        let ppn = rv64.ppn_from_pa(pa);
        assert_eq!(ppn, 0x8000_1);
        assert_eq!(rv64.pa_from_ppn(ppn), pa);
    }

    #[test]
    fn ppn_from_pa_strips_offset() {
        assert_eq!(rv64().ppn_from_pa(0x8000_1234), 0x8000_1);
    }

    #[test]
    fn pa_from_ppn_aligned() {
        let rv64 = rv64();
        let pa = rv64.pa_from_ppn(0x1234);
        assert_eq!(pa % rv64.page_size(), 0);
    }

    fn expected_riscv_registers() -> Vec<String> {
        let mut expected: Vec<_> = (1..32).map(|n| format!("x{n}")).collect();
        expected.extend((0..32).map(|n| format!("f{n}")));
        expected.extend((0..32).map(|n| format!("vr{n}")));
        expected.extend(["PC".into(), "nextPC".into()]);
        expected.extend(
            [
                "cur_privilege",
                "mstatus",
                "fcsr",
                "vl",
                "vstart",
                "vtype",
                "vcsr",
                "reservation_valid",
                "reservation_addr",
            ]
            .map(str::to_owned),
        );
        expected
    }

    #[test]
    fn rv64_target_trait() {
        let target = rv64();
        assert_eq!(target.arch_name(), "riscv");
        assert_eq!(target.xlen(), "64");
        assert_eq!(target.xlen_name(), "rv64");
        for register_name in ["vl", "vstart", "vtype", "vcsr"] {
            assert!(target.must_output_register(register_name));
        }
        // f/v 寄存器堆同样必输出
        for index in [0, 9, 31] {
            assert!(target.must_output_register(&format!("f{index}")));
            assert!(target.must_output_register(&format!("vr{index}")));
        }
        // 边界负例：x 寄存器、越界编号、非寄存器名不在此列
        for register_name in ["x1", "f32", "f100", "fx", "fr", "fcsr", "vlx"] {
            assert!(!target.must_output_register(register_name), "{} 不应是必输出寄存器", register_name);
        }
        assert_eq!(target.reg_list(), expected_riscv_registers(), "RV64 前态所用的完整寄存器清单及顺序");
    }

    #[test]
    fn riscv_state_registers_include_fcsr() {
        assert_eq!(rv64().reg_list().get(99).map(String::as_str), Some("fcsr"), "RV64 清单中的 fcsr 位置");
        assert_eq!(rv32().reg_list().get(99).map(String::as_str), Some("fcsr"), "RV32 清单中的 fcsr 位置");
    }

    #[test]
    fn struct_setup_and_symbolic_post_write_preserve_pre_state() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr_text = zencode::encode("fcsr");
        let fcsr_ty_text = zencode::encode("Fcsr");
        let bits_text = zencode::encode("bits");
        let fcsr_name = symtab.intern(&fcsr_text);
        let fcsr_ty_name = symtab.intern(&fcsr_ty_text);
        let bits_name = symtab.intern(&bits_text);
        let mut shared_state = SharedState::empty(symtab);
        shared_state.registers.insert(fcsr_name, Ty::Struct(fcsr_ty_name));
        shared_state.type_info.structs.insert(fcsr_ty_name, BTreeMap::from([(bits_name, Ty::Bits(32))]));
        let mut regs = RegisterBindings::new();
        let mut original_fields = isla_lib::ir::StructFields::new();
        original_fields.insert(bits_name, Val::Bits(B64::new(0, 32)));
        regs.insert(fcsr_name, false, UVal::Init(Val::Struct(original_fields)));
        let mut target = rv64();

        target.setup_pre_state(&mut regs, &Bindings::default(), &shared_state, &mut solver, &HashMap::new()).unwrap();
        let before = target.pre_state().get(&fcsr_name).unwrap();
        let pre_bits = match before {
            Val::Struct(fields) => match fields.get(&bits_name).unwrap() {
                Val::Symbolic(symbol) => *symbol,
                value => panic!("防御性编程：Fcsr.bits 未符号化: {:?}", value),
            },
            value => panic!("防御性编程：fcsr 未保留 Sail struct: {:?}", value),
        };
        // 表达写回：原有 flags 与新 flags 取并，再写入同一目标寄存器。
        let post_bits = solver.define_const(
            smtlib::Exp::Bvor(Box::new(smtlib::Exp::Var(pre_bits)), Box::new(smtlib::bits64(0x01, 32))),
            SourceLoc::unknown(),
        );
        let mut post_fields = isla_lib::ir::StructFields::new();
        post_fields.insert(bits_name, Val::Symbolic(post_bits));
        regs.assign(fcsr_name, Val::Struct(post_fields), &shared_state);
        solver.assert_eq(smtlib::Exp::Var(pre_bits), smtlib::bits64(0x20, 32));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);

        let pre = FmtVal::from_val(target.pre_state().get(&fcsr_name).unwrap(), &mut model).unwrap();
        let post = FmtVal::from_val(regs.get_last_if_initialized(fcsr_name).unwrap(), &mut model).unwrap();
        assert_eq!(pre.to_str(&shared_state), "32'h0000_0020");
        assert_eq!(post.to_str(&shared_state), "32'h0000_0021");
    }

    #[test]
    fn fcsr_rounding_mode_and_flags_are_not_fixed_by_setup() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for fcsr_bits in [0x00_u64, 0x9f_u64] {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let mut symtab = Symtab::new();
            let fcsr_name_text = zencode::encode("fcsr");
            let fcsr_name = symtab.intern(&fcsr_name_text);
            let mut shared_state = SharedState::empty(symtab);
            shared_state.registers.insert(fcsr_name, Ty::Bits(32));
            let mut regs = RegisterBindings::new();
            regs.insert(fcsr_name, false, UVal::Init(Val::Bits(B64::new(0, 32))));
            let mut target = rv64();

            target
                .setup_pre_state(&mut regs, &Bindings::default(), &shared_state, &mut solver, &HashMap::new())
                .unwrap();

            let fcsr = match target.pre_state().get(&fcsr_name).unwrap() {
                Val::Symbolic(symbol) => *symbol,
                value => panic!("防御性编程：fcsr 未保持符号性: {:?}", value),
            };
            solver.assert_eq(smtlib::Exp::Var(fcsr), smtlib::bits64(fcsr_bits, 32));
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        }
    }

    #[test]
    fn rv32_target_trait() {
        let target = rv32();
        assert_eq!(target.arch_name(), "riscv");
        assert_eq!(target.xlen(), "32");
        assert_eq!(target.xlen_name(), "rv32");
        assert!(!target.must_output_register("vl"));
        assert!(!target.must_output_register("f0"));
        assert_eq!(target.reg_list(), expected_riscv_registers(), "RV32 完整寄存器清单及顺序");
    }

    #[test]
    fn complete_pre_state_keeps_arbitrary_fcsr_and_mstatus() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let mut target = rv64();
        let register_names: Vec<String> = ["fcsr", "mstatus"].iter().map(|name| zencode::encode(name)).collect();
        for register_name in &register_names {
            let name = symtab.intern(register_name);
            let value = Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown()));
            target.pre_state.insert(name, value);
        }
        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);

        let legacy = target.solve_pre_state(&mut model, &shared_state).unwrap();
        assert!(!legacy.contains_key("fcsr"));
        assert!(!legacy.contains_key("mstatus"));
        let complete = target.solve_pre_state_complete(&mut model, &shared_state).unwrap();
        assert!(complete.contains_key("fcsr"));
        assert!(complete.contains_key("mstatus"));
    }

    #[test]
    fn complete_pre_and_post_state_share_one_model() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr_name = zencode::encode("fcsr");
        let name = symtab.intern(&fcsr_name);
        let before = Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown()));
        let mut target = rv64();
        target.pre_state.insert(name, before.clone());
        let mut regs = RegisterBindings::new();
        regs.insert(name, false, UVal::Init(before));
        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);
        let pre = target.solve_pre_state_complete(&mut model, &shared_state).unwrap();
        let unchanged = target.solve_post_state(&regs, &mut model, &shared_state).unwrap();
        assert_eq!(pre["fcsr"], unchanged["fcsr"]);

        regs.assign(name, Val::Bits(B64::new(0x1f, 64)), &shared_state);
        let changed = target.solve_post_state(&regs, &mut model, &shared_state).unwrap();
        assert_ne!(pre["fcsr"], changed["fcsr"]);
    }

    #[test]
    fn complete_state_formats_sail_bitfield_structs() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr_name_text = zencode::encode("fcsr");
        let mstatus_name_text = zencode::encode("mstatus");
        let bits_name_text = zencode::encode("bits");
        let fcsr_name = symtab.intern(&fcsr_name_text);
        let mstatus_name = symtab.intern(&mstatus_name_text);
        let bits_name = symtab.intern(&bits_name_text);
        let mut target = rv64();
        let mut regs = RegisterBindings::new();
        for (name, width) in [(fcsr_name, 32), (mstatus_name, 64)] {
            let bits = Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(width), SourceLoc::unknown()));
            let mut fields = isla_lib::ir::StructFields::new();
            fields.insert(bits_name, bits);
            let value = Val::Struct(fields);
            target.pre_state.insert(name, value.clone());
            regs.insert(name, false, UVal::Init(value));
        }
        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);

        let pre = target.solve_pre_state_complete(&mut model, &shared_state).unwrap();
        let post = target.solve_post_state(&regs, &mut model, &shared_state).unwrap();
        assert_eq!(pre, post);
        assert!(pre.contains_key("fcsr"));
        assert!(pre.contains_key("mstatus"));
    }

    #[test]
    #[should_panic(expected = "post-state 缺少已初始化的目标寄存器 fcsr")]
    fn post_state_requires_initialized_target_register() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr_name_text = zencode::encode("fcsr");
        let fcsr_name = symtab.intern(&fcsr_name_text);
        let mut target = rv64();
        target.pre_state.insert(fcsr_name, Val::Bits(B64::new(0, 32)));
        let shared_state = SharedState::empty(symtab);
        let regs = RegisterBindings::new();
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);
        target.solve_post_state(&regs, &mut model, &shared_state).unwrap();
    }

    #[test]
    fn complete_state_rejects_unformattable_register() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr_name_text = zencode::encode("fcsr");
        let fcsr_name = symtab.intern(&fcsr_name_text);
        let mut target = rv64();
        target.pre_state.insert(fcsr_name, Val::List(vec![Val::Unit]));
        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);
        assert!(target.solve_pre_state_complete(&mut model, &shared_state).is_err());
    }

    #[test]
    fn setup_pre_state_overrides_initialized_non_anybits_register() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let mstatus_text = zencode::encode("mstatus");
        let mstatus_name = symtab.intern(&mstatus_text);
        let mut shared_state = SharedState::empty(symtab);
        shared_state.registers.insert(mstatus_name, Ty::Bits(64));
        let mut regs = RegisterBindings::new();
        regs.insert(mstatus_name, false, UVal::Init(Val::Bits(B64::new(0x600, 64))));
        let lets = Bindings::default();
        // 这里只验证通用 Target 符号化；RV64 的完整特权域另有双寄存器 fixture。
        let mut target = rv32();

        target.setup_pre_state(&mut regs, &lets, &shared_state, &mut solver, &HashMap::new()).unwrap();

        let pre_state_symbol = match target.pre_state().get(&mstatus_name).unwrap() {
            Val::Symbolic(symbol) => *symbol,
            value => panic!("防御性编程：已初始化的 mstatus 未被主动符号化: {:?}", value),
        };
        let register_symbol = match regs.get_last_if_initialized(mstatus_name).unwrap() {
            Val::Symbolic(symbol) => *symbol,
            value => panic!("防御性编程：mstatus 寄存器未被符号值覆盖: {:?}", value),
        };
        assert_eq!(register_symbol, pre_state_symbol);
        assert_eq!(solver.length(pre_state_symbol), Some(64));
    }

    #[test]
    fn setup_pre_state固定值覆盖寄存器且同步输出() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let x1_text = zencode::encode("x1");
        let satp_text = zencode::encode("satp");
        let name = symtab.intern(&x1_text);
        let satp_name = symtab.intern(&satp_text);
        let mut shared_state = SharedState::empty(symtab);
        shared_state.registers.insert(name, Ty::Bits(64));
        shared_state.registers.insert(satp_name, Ty::Bits(64));
        let mut regs = RegisterBindings::new();
        let ty = Ty::Bits(64);
        regs.insert(name, false, UVal::Uninit(&ty));
        regs.insert(satp_name, false, UVal::Uninit(&ty));
        let fixed = Val::Bits(B64::new(0x8000_1000, 64));
        let satp_fixed = Val::Bits(B64::new(0, 64));
        let overrides = HashMap::from([(name, fixed.clone()), (satp_name, satp_fixed.clone())]);
        let mut target = rv64();

        target.setup_pre_state(&mut regs, &Bindings::default(), &shared_state, &mut solver, &overrides).unwrap();
        assert_eq!(target.pre_state().get(&name), Some(&fixed));
        assert_eq!(regs.get_last_if_initialized(name), Some(&fixed));
        assert_eq!(target.pre_state().get(&satp_name), Some(&satp_fixed));
        assert_eq!(regs.get_last_if_initialized(satp_name), Some(&satp_fixed));
    }

    fn rv64_setup_pre_state_smt_result(vtype_value: u64, vl_value: u64) -> SmtResult {
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let vtype_text = zencode::encode("vtype");
        let vl_text = zencode::encode("vl");
        let vlen_text = zencode::encode("vlen");
        let elen_text = zencode::encode("elen");
        let vtype_name = symtab.intern(&vtype_text);
        let vl_name = symtab.intern(&vl_text);
        let vlen_name = symtab.intern(&vlen_text);
        let elen_name = symtab.intern(&elen_text);
        let mut shared_state = SharedState::empty(symtab);
        shared_state.registers.insert(vtype_name, Ty::Bits(64));
        shared_state.registers.insert(vl_name, Ty::Bits(64));
        let vtype_ty = Ty::Bits(64);
        let vl_ty = Ty::Bits(64);
        let mut regs = RegisterBindings::new();
        regs.insert(vtype_name, false, UVal::Uninit(&vtype_ty));
        regs.insert(vl_name, false, UVal::Uninit(&vl_ty));
        let mut lets = Bindings::default();
        lets.insert(vlen_name, UVal::Init(Val::I64(128)));
        lets.insert(elen_name, UVal::Init(Val::I64(64)));
        let mut target = rv64();

        target.setup_pre_state(&mut regs, &lets, &shared_state, &mut solver, &HashMap::new()).unwrap();
        let config: toml::Value = include_str!("../../configs/riscv64_difftest.toml").parse().unwrap();
        let text = config["constraints"]["initial"][3].as_str().unwrap().replace("vtype.bits", "vtype");
        let constraint = isla_lib::smt_parser::ExpParser::new().parse(&text).unwrap();
        regs.apply_constraints(&[constraint], &Bindings::default(), &shared_state, &mut solver, SourceLoc::unknown())
            .unwrap();

        let vtype = match target.pre_state().get(&vtype_name).unwrap() {
            Val::Symbolic(sym) => *sym,
            value => panic!("防御性编程：vtype 未被符号化: {:?}", value),
        };
        let vl = match target.pre_state().get(&vl_name).unwrap() {
            Val::Symbolic(sym) => *sym,
            value => panic!("防御性编程：vl 未被符号化: {:?}", value),
        };
        solver.assert_eq(smtlib::Exp::Var(vtype), smtlib::bits64(vtype_value, 64));
        solver.assert_eq(smtlib::Exp::Var(vl), smtlib::bits64(vl_value, 64));
        solver.check_sat(SourceLoc::unknown())
    }

    #[test]
    fn vector_context_smt_constraint_accepts_only_legal_vtype_and_vl_pairs() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        assert_eq!(rv64_setup_pre_state_smt_result(0, 16), SmtResult::Sat);
        assert_eq!(rv64_setup_pre_state_smt_result(0, 17), SmtResult::Unsat);
        assert_eq!(rv64_setup_pre_state_smt_result(0x17, 2), SmtResult::Sat);
        assert_eq!(rv64_setup_pre_state_smt_result(0x17, 3), SmtResult::Unsat);
        assert_eq!(rv64_setup_pre_state_smt_result(0x1f, 1), SmtResult::Unsat);
        assert_eq!(rv64_setup_pre_state_smt_result(0b10_0000, 0), SmtResult::Unsat);
        assert_eq!(rv64_setup_pre_state_smt_result(1_u64 << 63, 0), SmtResult::Sat);
        assert_eq!(rv64_setup_pre_state_smt_result(1_u64 << 63, 1), SmtResult::Unsat);
    }

    #[test]
    fn solve_pre_state_serializes_all_arbitrary_vector_context_registers() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let vector_context_registers = ["vl", "vstart", "vtype", "vcsr"];
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let mut target = rv64();
        let encoded_register_names: Vec<String> =
            vector_context_registers.iter().map(|register_name| zencode::encode(register_name)).collect();

        for encoded_register_name in &encoded_register_names {
            let register = symtab.intern(encoded_register_name);
            let value = Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown()));
            target.pre_state.insert(register, value);
        }

        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);
        let state = target.solve_pre_state(&mut model, &shared_state).unwrap();

        assert_eq!(state.len(), vector_context_registers.len());
        for register_name in vector_context_registers {
            assert!(state.contains_key(register_name), "{} 必须被写入 isa-state", register_name);
        }
    }

    #[test]
    fn solve_pre_state_serializes_arbitrary_fpr_and_vpr_registers() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        // f/v 寄存器在 pre_state
        // 有符号，但访存路径只把它们的值织进 DefineConst 链、不产生断言，最终
        // 模型不解释 → arbitrary 过滤把它们从 isa-state 丢弃 → 重放无法编程
        // FPR/VPR，emu 用自身复位值与 JSON post（经 complete model 补全的值）
        // 不可比。f0-f31 / 向量寄存器 必须与 V 上下文寄存器同机制必输出。
        let float_registers: Vec<String> = (0..32).map(|index| format!("f{index}")).collect();
        let vector_registers: Vec<String> = (0..32).map(|index| format!("vr{index}")).collect();
        let expected_registers: Vec<String> =
            float_registers.iter().cloned().chain(vector_registers.iter().cloned()).collect();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let mut target = rv64();

        let encoded_register_names: Vec<String> =
            expected_registers.iter().map(|register_name| zencode::encode(register_name)).collect();
        for (register_name, encoded_register_name) in expected_registers.iter().zip(encoded_register_names.iter()) {
            let register = symtab.intern(encoded_register_name);
            let width = if register_name.starts_with("f") { 64 } else { 128 };
            let value = Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(width), SourceLoc::unknown()));
            target.pre_state.insert(register, value);
        }

        let shared_state = SharedState::empty(symtab);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);
        let state = target.solve_pre_state(&mut model, &shared_state).unwrap();

        for register_name in &expected_registers {
            assert!(state.contains_key(register_name), "{} 必须被写入 isa-state", register_name);
            let expected_prefix = if register_name.starts_with('f') { "64'h" } else { "128'h" };
            assert!(
                state[register_name].starts_with(expected_prefix),
                "{} 必须是具体位向量值，实际 {}",
                register_name,
                state[register_name]
            );
        }
    }

    #[test]
    fn rv64_constants() {
        let r = rv64();
        assert_eq!(r.page_size(), 4096);
        assert_eq!(r.page_shift(), 12);
        assert_eq!(r.ptes_per_level(), 512);
        assert_eq!(r.page_table_size(), 512 * 8);
        assert_eq!(1u64 << r.page_shift(), r.page_size());
        assert_eq!(r.pte_v(), 1);
        assert_eq!(r.pte_r(), 2);
        assert_eq!(r.pte_w(), 4);
        assert_eq!(r.pte_x(), 8);
    }

    /// mstatus 形状（struct zMstatus { zbits: bits(64) }）的最小夹具——
    /// symtab/type_info/registers 建出与 rv64d.ir 同形的平铺 CSR。
    struct SymbolicCsrFixture {
        shared_state: SharedState<'static, B64>,
        mstatus_name: Name,
        satp_name: Name,
    }

    fn intern_static(text: &str) -> &'static str {
        Box::leak(text.to_string().into_boxed_str())
    }

    fn symbolic_csr_fixture() -> SymbolicCsrFixture {
        let mut symtab = Symtab::new();
        let mstatus_name = symtab.intern(intern_static(&zencode::encode("mstatus")));
        let satp_name = symtab.intern(intern_static(&zencode::encode("satp")));
        let zbits_field = symtab.intern(intern_static(&zencode::encode("bits")));
        let mstatus_struct = symtab.intern(intern_static("zMstatus"));

        let mut structs = HashMap::new();
        let mut mstatus_fields = BTreeMap::new();
        mstatus_fields.insert(zbits_field, Ty::Bits(64));
        structs.insert(mstatus_struct, mstatus_fields);
        let type_info = IRTypeInfo {
            structs,
            enums: HashMap::new(),
            enum_members: HashMap::new(),
            unions: HashMap::new(),
            union_ctors: HashSet::new(),
        };

        let arch: &'static [isla_lib::ir::Def<Name, B64>] = Box::leak(Vec::new().into_boxed_slice());
        let mut shared_state = SharedState::new(
            symtab,
            arch,
            type_info,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        shared_state.registers.insert(mstatus_name, Ty::Struct(mstatus_struct));
        shared_state.registers.insert(satp_name, Ty::Bits(64));
        SymbolicCsrFixture { shared_state, mstatus_name, satp_name }
    }

    fn symbolic_csr(
        name: &str,
        pin_mask: u64,
        pin_value: u64,
        groups: Vec<Vec<u32>>,
        derive: Option<isla_lib::config::DerivedBitConfig>,
    ) -> SymbolicRegisterConfig {
        SymbolicRegisterConfig {
            name: name.to_string(),
            pin_mask: pin_mask.into(),
            pin_value: pin_value.into(),
            idle_mask: Default::default(),
            idle_value: Default::default(),
            nonzero_groups: groups,
            derive_bit: derive,
            allowed: None,
        }
    }

    #[test]
    #[should_panic(expected = "idle_mask 0x10000000000000000 含超出 64 位宽")]
    fn idle_cached_field_checks_width_without_prestate() {
        use crate::isarch::{
            exec,
            path_cache::Encoding,
            samples::{SampleOptions, SampleSession},
        };
        let fixture = symbolic_csr_fixture();
        let mut target = rv64();
        let mut csr = symbolic_csr("mstatus.bits", 0, 0, vec![], None);
        csr.idle_mask = (1u128 << 64).into();
        target.symbolic_csrs = vec![csr];
        assert_eq!(target.pre_state().len(), 0);
        let mut options = SampleOptions::default();
        options.path_cache.read = Some("未读取的缓存".into());
        options.path_cache.encoding = Some(Encoding::Json);
        let samples = SampleSession::new(&options, None).unwrap();
        exec::run_symbolic_execute_with_target(
            &mut target,
            "test",
            &fixture.shared_state,
            &RegisterBindings::new(),
            &Bindings::default(),
            None,
            1,
            None,
            None,
            &isla_lib::executor::ExecutionOptions::default(),
            None,
            &exec::FixedSolveInputs::default(),
            None,
            None,
            None,
            &samples,
        )
        .unwrap();
    }

    #[test]
    #[should_panic(expected = "idle_mask 0x100 含超出 8 位宽")]
    fn idle_cached_concrete_rejects_overflow() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::for_model());
        let solver = Solver::<B64>::new(&context);
        let mut csr = symbolic_csr("r", 0, 0, vec![], None);
        csr.idle_mask = 0x100u64.into();
        let pre = Val::Bits(B64::new(0, 8));
        idle_register_preference(&[csr], &Symtab::new(), &solver, |_| Some(&pre));
    }

    #[test]
    fn idle_cached_concrete_field_participates_in_joint_preference() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let field = symtab.intern("zdata");
        let csrs = ["r", "s.data"].map(|name| {
            let mut csr = symbolic_csr(name, 0, 0, vec![], None);
            csr.idle_mask = 15u64.into();
            csr.idle_value = 9u64.into();
            csr
        });
        let context = Context::new(Config::for_model());
        let loc = SourceLoc::unknown();
        for (bits, preferred, alternative) in [(0xa5, false, SmtResult::Sat), (0xa9, true, SmtResult::Unsat)] {
            let mut solver = Solver::<B64>::new(&context);
            let r = solver.declare_bitvector(8, loc);
            let pre = BTreeMap::from([
                ("r", Val::Symbolic(r)),
                ("s", Val::Struct([(field, Val::Bits(B64::new(bits, 8)))].into_iter().collect())),
            ]);
            assert_eq!(
                idle_register_preference(&csrs, &symtab, &solver, |reg| {
                    if reg == "r" {
                        pre.get(reg)
                    } else {
                        None
                    }
                }),
                None
            );
            let idle = idle_register_preference(&csrs, &symtab, &solver, |reg| pre.get(reg));
            assert_eq!(solver.try_witness_preference(idle).unwrap(), preferred);
            assert_eq!(solver.transaction_depth(), 0);
            let other = smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(r)), Box::new(smtlib::bits64(5, 8)));
            assert_eq!(solver.check_sat_with(&other, loc), alternative);
        }
    }

    #[test]
    fn idle_sample_respects_fields_without_restricting_later_queries() {
        use isla_lib::executor::samples::SamplePath;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        let field = shared.symtab.intern("zdata");
        let context = Context::new(Config::for_model());
        let mut solver = Solver::new(&context);
        let r = solver.declare_bitvector(8, SourceLoc::unknown());
        let path = SamplePath {
            pre: BTreeMap::from([("r".into(), Val::Struct([(field, Val::Symbolic(r))].into_iter().collect()))]),
            post: Default::default(),
            register_write_guards: Default::default(),
            memory: vec![],
            memory_guards: Default::default(),
            result: Val::Symbolic(r),
            terminal: Default::default(),
        };
        for name in ["r", "r.data"] {
            let mut target = rv64();
            let mut csr = symbolic_csr(name, 0, 0, vec![], None);
            csr.idle_mask = 15u64.into();
            csr.idle_value = 9u64.into();
            target.symbolic_csrs = vec![csr];
            for seed in [None, Some(23)] {
                let sample = crate::isarch::samples::concretize_path_sample(
                    &path,
                    &mut solver,
                    &shared,
                    &target,
                    "fork",
                    1,
                    seed,
                    &Default::default(),
                )
                .unwrap()
                .unwrap();
                assert!(sample.result["bits"].as_str().unwrap().ends_with("1001"));
                assert_eq!(sample.pre_registers["r"]["struct"]["data"], sample.result);
                assert_eq!(solver.transaction_depth(), 0);
                assert_eq!(
                    solver.check_sat_with(
                        &smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(r)), Box::new(smtlib::bits64(5, 8))),
                        SourceLoc::unknown()
                    ),
                    SmtResult::Sat
                );
            }
        }
    }

    fn idle_witness(mask: u64, value: u64, path_bits: u32, required: u64) -> (bool, u64) {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let name = symtab.intern("zr");
        let mut shared = SharedState::empty(symtab);
        shared.registers.insert(name, Ty::Bits(8));
        let context = Context::new(Config::for_sample(true));
        let mut solver = Solver::<B64>::new_for_randomized_witness(&context, 17);
        let mut regs = RegisterBindings::new();
        regs.insert(name, false, UVal::Uninit(&Ty::Bits(8)));
        let mut target = rv64();
        let mut csr = symbolic_csr("r", 0, 0, vec![], None);
        csr.idle_mask = mask.into();
        csr.idle_value = value.into();
        target.symbolic_csrs = vec![csr];
        target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &Bindings::default(), &mut solver).unwrap();
        let Val::Symbolic(r) = target.pre_state().get(&name).unwrap() else { unreachable!() };
        if path_bits > 0 {
            solver.assert_eq(
                smtlib::Exp::Extract(path_bits - 1, 0, Box::new(smtlib::Exp::Var(*r))),
                smtlib::bits64(required, path_bits),
            );
        }
        let events = solver.trace().to_vec().len();
        let stats = isla_lib::smt::path_smt_stats();
        let preference = idle_register_preference(target.symbolic_csrs(), &shared.symtab, &solver, |reg| {
            target.pre_state().get_from_str(reg, &shared.symtab)
        });
        let preferred = solver.try_witness_preference(preference).unwrap();
        assert_eq!(solver.transaction_depth(), 0);
        if mask == 0 {
            assert_eq!(isla_lib::smt::path_smt_stats(), stats);
            assert!(!solver.has_stashed_model());
        }
        if !preferred {
            assert_eq!(solver.trace().to_vec().len(), events);
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        }
        solver.fill_unassigned_witness(17).unwrap();
        let Val::Bits(bits) = Model::new(&solver).get_val(&Val::Symbolic(*r)).unwrap() else { unreachable!() };
        (preferred, bits.lower_u64())
    }

    #[test]
    fn idle_unconstrained_register() {
        let (preferred, value) = idle_witness(0x0f, 0, 0, 0);
        assert!(preferred);
        assert_eq!(value & 0x0f, 0);
        assert_eq!(idle_witness(0x0f, 0x1a7, 8, 0xb7), (true, 0xb7));
    }

    #[test]
    fn idle_conflict_preserves_path() {
        let (preferred, value) = idle_witness(0x0f, 0, 4, 5);
        assert!(!preferred);
        assert_eq!(value & 0x0f, 5);
    }

    #[test]
    fn idle_partial_conflict_preserves_path() {
        let (preferred, value) = idle_witness(0x0f, 0, 2, 1);
        assert!(!preferred);
        assert_eq!(value & 3, 1);
    }

    #[test]
    fn idle_disabled_skips_query_and_assertion() {
        assert!(!idle_witness(0, 0, 0, 0).0);
    }

    #[test]
    #[should_panic(expected = "idle_mask 0x100 含超出 8 位宽")]
    fn idle_mask_rejects_overflow() {
        idle_witness(0x100, 0, 0, 0);
    }

    /// 纯符号 x1 复用初态变量，所有地址位及未对齐地址均可取。
    #[test]
    fn symbolic_x1_all_bits_reuse_pre_state() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let name = symtab.intern(intern_static(&zencode::encode("x1")));
        let mut shared_state = SharedState::empty(symtab);
        shared_state.registers.insert(name, Ty::Bits(64));
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut regs = RegisterBindings::new();
        let ty = Ty::Bits(64);
        regs.insert(name, false, UVal::Uninit(&ty));
        let mut target = rv64();
        target.setup_pre_state(&mut regs, &Bindings::default(), &shared_state, &mut solver, &HashMap::new()).unwrap();
        let sym = match target.pre_state().get(&name).unwrap() {
            Val::Symbolic(sym) => *sym,
            value => panic!("x1 初态应为符号值，实际 {:?}", value),
        };
        target.symbolic_csrs = vec![symbolic_csr("x1", 0, 0, vec![], None)];
        target.apply_symbolic_csrs_to_registers(&mut regs, &shared_state, &Bindings::default(), &mut solver).unwrap();
        assert_eq!(target.pre_state().get(&name), Some(&Val::Symbolic(sym)));
        assert_eq!(regs.get_last_if_initialized(name), Some(&Val::Symbolic(sym)));
        for concrete_x1 in [0, 1, 7, 8, 0x2000_0000, u64::MAX] {
            assert_eq!(
                solver.check_sat_with(
                    &smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(sym)), Box::new(smtlib::bits64(concrete_x1, 64))),
                    SourceLoc::unknown(),
                ),
                SmtResult::Sat,
                "x1 应允许具体值 {:#x}",
                concrete_x1
            );
        }
        for bit in 0..64 {
            assert_eq!(
                solver.check_sat_with(
                    &smtlib::Exp::Eq(
                        Box::new(smtlib::Exp::Var(sym)),
                        Box::new(smtlib::bits64(0x2000_0000 ^ (1 << bit), 64))
                    ),
                    SourceLoc::unknown(),
                ),
                SmtResult::Sat,
                "地址位 {} 必须允许独立变化",
                bit
            );
        }
    }

    /// mstatus.SD 派生形状：SD(63) ⇔ FS[14:13]=11 ∨ VS[10:9]=11 ∨ XS[16:15]=11。
    fn sd_derive() -> isla_lib::config::DerivedBitConfig {
        isla_lib::config::DerivedBitConfig { bit: 63, groups: vec![vec![14, 13], vec![10, 9], vec![16, 15]] }
    }

    /// FS/VS/XS 三个位组是否全非 11（Dirty）——派生等价测试的"干净态"判定。
    fn all_groups_clean(value: u64) -> bool {
        ![(13, 14), (9, 10), (15, 16)]
            .iter()
            .any(|&(lo, hi)| value >> lo & ((1 << (hi - lo + 1)) - 1) == (1 << (hi - lo + 1)) - 1)
    }

    fn mstatus_symbolic_val(target: &RV64<B64>, name: &Name) -> Sym {
        match target.pre_state().get(name).expect("mstatus 应有 pre_state 记录") {
            Val::Struct(fields) => match fields.values().next().expect("单字段 struct") {
                Val::Symbolic(sym) => *sym,
                other => panic!("mstatus.bits 应是 Symbolic，实际 {:?}", other),
            },
            other => panic!("mstatus 应包装为 Struct，实际 {:?}", other),
        }
    }

    /// 注入：struct 包装形状正确、执行帧与 pre_state 同一符号、satp 平铺形状
    /// 直接 Symbolic；pin 与 nonzero 断言都真实进入 solver（违反即 Unsat）。
    #[test]
    fn symbolic_csrs_injection_shapes_and_constraints() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let fixture = symbolic_csr_fixture();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut regs = RegisterBindings::new();
        let mstatus_ty = Ty::Struct(Name::from_u32(u32::MAX));
        regs.insert(fixture.mstatus_name, false, UVal::Uninit(&mstatus_ty));
        regs.insert(fixture.satp_name, false, UVal::Uninit(&Ty::Bits(64)));
        let mut target = rv64();
        target.symbolic_csrs = vec![
            symbolic_csr("mstatus", 0x8000_0030_0000_0000, 0, vec![vec![13, 14]], None),
            symbolic_csr("satp", 0, 0, vec![], None),
        ];

        target
            .apply_symbolic_csrs_to_registers(&mut regs, &fixture.shared_state, &Bindings::default(), &mut solver)
            .unwrap();

        let mstatus_sym = mstatus_symbolic_val(&target, &fixture.mstatus_name);
        // 执行帧与 pre_state 共用同一符号
        match regs.get_last_if_initialized(fixture.mstatus_name).unwrap() {
            Val::Struct(fields) => match fields.values().next().unwrap() {
                Val::Symbolic(sym) => assert_eq!(*sym, mstatus_sym),
                other => panic!("执行帧 mstatus.bits 应是 Symbolic，实际 {:?}", other),
            },
            other => panic!("执行帧 mstatus 应是 Struct，实际 {:?}", other),
        }
        let satp_sym = match target.pre_state().get(&fixture.satp_name).unwrap() {
            Val::Symbolic(sym) => *sym,
            other => panic!("satp 平铺形状应直接 Symbolic，实际 {:?}", other),
        };
        assert_ne!(mstatus_sym, satp_sym, "两个 CSR 的符号常量必须独立");

        // pin 断言：SD(63)|MBE(37)|SBE(36) 钉 0，置任一位即 Unsat
        for violating_bit in [63, 37, 36] {
            let c2 = Context::new(Config::new());
            let mut s2 = Solver::<B64>::new(&c2);
            let sym = s2.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown());
            let mask = 0x8000_0030_0000_0000u64;
            s2.assert(smtlib::Exp::Eq(
                Box::new(smtlib::Exp::Bvand(Box::new(smtlib::Exp::Var(sym)), Box::new(smtlib::bits64(mask, 64)))),
                Box::new(smtlib::bits64(0, 64)),
            ));
            s2.assert_eq(smtlib::Exp::Var(sym), smtlib::bits64(1 << violating_bit, 64));
            assert_eq!(s2.check_sat(SourceLoc::unknown()), SmtResult::Unsat, "钉死位 {} 不应可置 1", violating_bit);
        }

        // nonzero 断言：FS(13,14) 组非零，FS=00 即 Unsat
        let c3 = Context::new(Config::new());
        let mut s3 = Solver::<B64>::new(&c3);
        let sym = s3.declare_const(smtlib::Ty::BitVec(64), SourceLoc::unknown());
        s3.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Eq(
            Box::new(smtlib::Exp::Bvor(
                Box::new(smtlib::Exp::Extract(14, 14, Box::new(smtlib::Exp::Var(sym)))),
                Box::new(smtlib::Exp::Extract(13, 13, Box::new(smtlib::Exp::Var(sym)))),
            )),
            Box::new(smtlib::bits64(0, 1)),
        ))));
        s3.assert_eq(smtlib::Exp::Var(sym), smtlib::bits64(0, 64));
        assert_eq!(s3.check_sat(SourceLoc::unknown()), SmtResult::Unsat, "FS=00 应被 nonzero 组断言排除");

        // 注入后的主 solver 仍 Sat（合法域非空）
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    }

    /// SD 派生等价（双向）。构造与 csr_sym 配置同形的注入（pin 掉
    /// MBE/SBE/UXL/SXL、FS≠0 域、SD 派生），验证四个方向：
    /// ① FS=11 且组外位非 11 → SD 必须 1（等值 Sat + 模型位核对）；
    /// ② FS=11 ∧ SD=0 → Unsat（正向蕴含）；
    /// ③ FS/VS/XS 全非 11 ∧ SD=1 → Unsat（反向蕴含：SD=1 推某组=11）；
    /// ④ 全组干净 ∧ SD=0 → Sat（合法域非空）。
    #[test]
    fn symbolic_csrs_derive_bit_equivalence_is_bidirectional() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let pin_mask = 0x0000_183C_0000_0000u64;
        let pin_value = 0x0000_1008_0000_0000u64;
        let fixture = symbolic_csr_fixture();
        // Solver 借用局部 Context，不能跨闭包返回，改回调式：装配 + 可选整值
        // 强制 + 断言回调在 Context 存活期内执行。
        let inject = |forced: Option<u64>, check: &dyn Fn(&mut Solver<B64>, Sym)| {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let mut regs = RegisterBindings::new();
            let mstatus_ty = Ty::Struct(Name::from_u32(u32::MAX));
            regs.insert(fixture.mstatus_name, false, UVal::Uninit(&mstatus_ty));
            let mut target = rv64();
            target.symbolic_csrs =
                vec![symbolic_csr("mstatus", pin_mask, pin_value, vec![vec![13, 14]], Some(sd_derive()))];
            target
                .apply_symbolic_csrs_to_registers(&mut regs, &fixture.shared_state, &Bindings::default(), &mut solver)
                .unwrap();
            let sym = mstatus_symbolic_val(&target, &fixture.mstatus_name);
            if let Some(value) = forced {
                solver.assert_eq(smtlib::Exp::Var(sym), smtlib::bits64(value, 64));
            }
            check(&mut solver, sym);
        };

        // FS=11（Dirty）、VS/XS 非 11、SD=1、钉死位=11 的合法值
        let fs_dirty_sd1 = 1 << 63 | 0x6000 | pin_value;
        assert_eq!(fs_dirty_sd1 >> 13 & 0b11, 0b11, "前置：FS=11");

        // ① 正向：FS=11 的合法值应 Sat，且模型 SD 位 = 1
        inject(Some(fs_dirty_sd1), &|solver, sym| {
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat, "FS=11 且 SD=1 应满足派生等价");
            let mut model = Model::new(solver);
            match model.get_var(sym).unwrap() {
                isla_lib::smt::ModelVal::Exp(smtlib::Exp::Bits64(bv)) => {
                    assert_eq!(bv.lower_u64() >> 63 & 1, 1, "FS=11 时模型 SD 必 1");
                }
                other => panic!("模型值应为 64 位位向量，实际 {:?}", other),
            }
        });

        // ② 正向违反：FS=11 ∧ SD=0 → Unsat
        inject(Some(fs_dirty_sd1 & !(1 << 63)), &|solver, _sym| {
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat, "FS=11 时 SD=0 应 Unsat");
        });

        // ③ 反向违反：全组干净（FS/VS/XS 均 ≠11）∧ SD=1 → Unsat
        let clean_sd1 = 1 << 63 | (1 << 13) | pin_value; // FS=01（非 0 域）其余组非 11
        assert!(all_groups_clean(clean_sd1), "前置：三组均非 11");
        inject(Some(clean_sd1), &|solver, _sym| {
            assert_eq!(
                solver.check_sat(SourceLoc::unknown()),
                SmtResult::Unsat,
                "全组非 11 时 SD=1 应 Unsat（反向蕴含）"
            );
        });

        // ④ 全组干净 ∧ SD=0 → Sat
        let clean_sd0 = (1 << 13) | pin_value;
        inject(Some(clean_sd0), &|solver, _sym| {
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat, "全组非 11 且 SD=0 应满足派生等价");
        });

        // ⑤ 仅约束 SD=1（不固定具体值）：模型必须自选某组 = 11
        inject(None, &|solver, sym| {
            solver.assert_eq(smtlib::Exp::Extract(63, 63, Box::new(smtlib::Exp::Var(sym))), smtlib::bits64(1, 1));
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
            let mut model = Model::new(solver);
            match model.get_var(sym).unwrap() {
                isla_lib::smt::ModelVal::Exp(smtlib::Exp::Bits64(bv)) => {
                    let value = bv.lower_u64();
                    assert!(!all_groups_clean(value), "SD=1 的模型必须有某位组全 1：{:#x}", value);
                }
                other => panic!("模型值应为 64 位位向量，实际 {:?}", other),
            }
        });
    }

    /// 派生位/组位超出实际寄存器位宽是配置与 IR 的矛盾，注入期硬 panic。
    #[test]
    fn symbolic_csrs_derive_bit_rejects_out_of_width_bits() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let fixture = symbolic_csr_fixture();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut symtab = Symtab::new();
            let narrow_name = symtab.intern(intern_static(&zencode::encode("narrow_csr")));
            let mut structs = HashMap::new();
            let zbits_field = symtab.intern(intern_static(&zencode::encode("bits")));
            let struct_id = symtab.intern(intern_static("zNarrow"));
            let mut fields = BTreeMap::new();
            fields.insert(zbits_field, Ty::Bits(32));
            structs.insert(struct_id, fields);
            let type_info = IRTypeInfo {
                structs,
                enums: HashMap::new(),
                enum_members: HashMap::new(),
                unions: HashMap::new(),
                union_ctors: HashSet::new(),
            };
            let arch: &'static [isla_lib::ir::Def<Name, B64>] = Box::leak(Vec::new().into_boxed_slice());
            let mut shared_state = SharedState::new(
                symtab,
                arch,
                type_info,
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            shared_state.registers.insert(narrow_name, Ty::Bits(32));
            let mut target = rv64();
            // 派生位 40 在 32 位寄存器外
            target.symbolic_csrs = vec![symbolic_csr(
                "narrow_csr",
                0,
                0,
                vec![],
                Some(isla_lib::config::DerivedBitConfig { bit: 40, groups: vec![vec![1, 0]] }),
            )];
            let mut regs = RegisterBindings::new();
            regs.insert(narrow_name, false, UVal::Uninit(&Ty::Bits(32)));
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            target
                .apply_symbolic_csrs_to_registers(&mut regs, &shared_state, &Bindings::default(), &mut solver)
                .unwrap();
        }));
        let panic = result.expect_err("派生位超出位宽应 panic");
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .expect("panic 应携带文字");
        assert!(message.contains("派生位 40 超出 32 位宽"), "错误应来自派生位检查: {message}");
        let _ = fixture;
    }

    /// 具象化：concretize_symbolic_csrs 按模型把符号 CSR 换成具体值，供 encdec
    /// 门使用；未注入记录（空 pre_state）是调用序错误，硬 panic。
    #[test]
    fn symbolic_csrs_concretize_for_gate() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let fixture = symbolic_csr_fixture();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut regs = RegisterBindings::new();
        let mstatus_ty = Ty::Struct(Name::from_u32(u32::MAX));
        regs.insert(fixture.mstatus_name, false, UVal::Uninit(&mstatus_ty));
        let mut target = rv64();
        target.symbolic_csrs = vec![symbolic_csr("mstatus", 0x8000_0030_0000_0000, 0, vec![vec![13, 14]], None)];
        target
            .apply_symbolic_csrs_to_registers(&mut regs, &fixture.shared_state, &Bindings::default(), &mut solver)
            .unwrap();
        let sym = mstatus_symbolic_val(&target, &fixture.mstatus_name);

        // 钉一个合法模型值：FS=01（Initial），钉死位全 0
        let model_value = 1_u64 << 13;
        solver.assert_eq(smtlib::Exp::Var(sym), smtlib::bits64(model_value, 64));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut model = Model::new(&solver);

        let gate_regs = target.concretize_symbolic_csrs(&regs, &mut model, &fixture.shared_state).unwrap();
        match gate_regs.get_last_if_initialized(fixture.mstatus_name).unwrap() {
            Val::Struct(fields) => match fields.values().next().unwrap() {
                Val::Bits(bv) => assert_eq!(bv.lower_u64(), model_value, "门的 mstatus 应是模型值"),
                other => panic!("具象化后 mstatus.bits 应是 Bits，实际 {:?}", other),
            },
            other => panic!("具象化后 mstatus 应保持 Struct 形状，实际 {:?}", other),
        }
        // 原表不被污染（门只读克隆）
        assert!(matches!(regs.get_last_if_initialized(fixture.mstatus_name).unwrap(), Val::Struct(_)));
    }

    /// 不支持形状（两字段 struct）与超宽 pin_mask 均硬 panic（防御式）。
    #[test]
    fn symbolic_csrs_rejects_unsupported_shapes() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let wide_name = symtab.intern(intern_static(&zencode::encode("wide_csr")));
        let two_field_name = symtab.intern(intern_static(&zencode::encode("two_field_csr")));
        let struct_id = symtab.intern(intern_static("zTwoField"));
        let f0 = symtab.intern(intern_static(&zencode::encode("a")));
        let f1 = symtab.intern(intern_static(&zencode::encode("b")));
        let mut structs = HashMap::new();
        let mut fields = BTreeMap::new();
        fields.insert(f0, Ty::Bits(32));
        fields.insert(f1, Ty::Bits(32));
        structs.insert(struct_id, fields);
        let type_info = IRTypeInfo {
            structs,
            enums: HashMap::new(),
            enum_members: HashMap::new(),
            unions: HashMap::new(),
            union_ctors: HashSet::new(),
        };
        let arch: &'static [isla_lib::ir::Def<Name, B64>] = Box::leak(Vec::new().into_boxed_slice());
        let mut shared_state = SharedState::new(
            symtab,
            arch,
            type_info,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        shared_state.registers.insert(wide_name, Ty::Bits(32));
        shared_state.registers.insert(two_field_name, Ty::Struct(struct_id));

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut target = rv64();
            target.symbolic_csrs = vec![symbolic_csr("wide_csr", 1 << 40, 0, vec![], None)];
            let mut regs = RegisterBindings::new();
            regs.insert(wide_name, false, UVal::Uninit(&Ty::Bits(32)));
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            target
                .apply_symbolic_csrs_to_registers(&mut regs, &shared_state, &Bindings::default(), &mut solver)
                .unwrap();
        }));
        let panic = result.expect_err("pin_mask 超宽应 panic");
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .expect("panic 应携带文字");
        assert!(message.contains("pin_mask") && message.contains("超出 32 位宽"), "错误应来自掩码位宽检查: {message}");

        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut target = rv64();
            target.symbolic_csrs = vec![symbolic_csr("two_field_csr", 0, 0, vec![], None)];
            let mut regs = RegisterBindings::new();
            let two_field_ty: &'static Ty<Name> = Box::leak(Box::new(Ty::Struct(struct_id)));
            regs.insert(two_field_name, false, UVal::Uninit(two_field_ty));
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            target
                .apply_symbolic_csrs_to_registers(&mut regs, &shared_state, &Bindings::default(), &mut solver)
                .unwrap();
        }));
        let panic = result.expect_err("两字段 struct 应 panic");
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .expect("panic 应携带文字");
        assert!(message.contains("只支持单 bits 字段"), "错误应来自结构形状检查: {message}");
    }

    /// 端到端输出：注入后 pre_state 的符号 CSR 在模型下求解，solve_pre_state
    /// 输出含具体模型值（FS≠0 可见），与符号 PMA size 的侧通道输出互补
    /// （CSR 走 pre_state 主通道，无需额外记录）。
    #[test]
    fn solve_pre_state_outputs_symbolic_csr_model_value() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let fixture = symbolic_csr_fixture();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut target = rv64();
        target.symbolic_csrs = vec![symbolic_csr("mstatus", 0x8000_0030_0000_0000, 0, vec![vec![13, 14]], None)];
        let mut regs = RegisterBindings::new();
        let mstatus_ty = Ty::Struct(Name::from_u32(u32::MAX));
        regs.insert(fixture.mstatus_name, false, UVal::Uninit(&mstatus_ty));
        target
            .apply_symbolic_csrs_to_registers(&mut regs, &fixture.shared_state, &Bindings::default(), &mut solver)
            .unwrap();
        let sym = mstatus_symbolic_val(&target, &fixture.mstatus_name);
        solver.assert_eq(smtlib::Exp::Var(sym), smtlib::bits64(1 << 14, 64));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);

        let mut model = Model::new(&solver);
        let state = target.solve_pre_state(&mut model, &fixture.shared_state).unwrap();
        let mstatus = state.get("mstatus").expect("mstatus 模型值应输出");
        assert!(mstatus.contains("4000"), "FS=10 应体现在输出中：{}", mstatus);
    }
}

#[cfg(test)]
mod initial_state_tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::{Config, Context, SmtResult};

    #[test]
    fn only_riscv_rejects_the_zero_register_in_initial_state() {
        let entries = [InitialRegisterConfig { name: "x0".into(), fields: vec![(None, Some(11))] }];
        assert_eq!(
            RV32::<B64>::default().validate_initial_state(&entries),
            Err("initial_state.x0 不支持覆盖恒零寄存器".into())
        );
        assert_eq!(
            RV64::<B64>::default().validate_initial_state(&entries),
            Err("initial_state.x0 不支持覆盖恒零寄存器".into())
        );
        let arm = ARM::<B64> { pre_state: PreStateCtx::new() };
        assert_eq!(arm.validate_initial_state(&entries), Ok(()));
    }

    #[test]
    fn initial_state_and_symbolic_csr_share_the_same_fcsr_value() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut symtab = Symtab::new();
        let fcsr = symtab.intern("zfcsr");
        let mut shared = SharedState::empty(symtab);
        shared.registers.insert(fcsr, Ty::Bits(32));
        let mut regs = RegisterBindings::new();
        regs.insert(fcsr, false, UVal::Init(Val::Bits(B64::new(0, 32))));
        let mut target = RV64::<B64>::default();
        target.initial_state =
            vec![InitialRegisterConfig { name: "fcsr".into(), fields: vec![(Some((7, 7)), Some(1))] }];
        target.symbolic_csrs = vec![SymbolicRegisterConfig {
            name: "fcsr".into(),
            pin_mask: 1u64.into(),
            pin_value: 1u64.into(),
            idle_mask: Default::default(),
            idle_value: Default::default(),
            nonzero_groups: Vec::new(),
            derive_bit: None,
            allowed: None,
        }];
        target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new()).unwrap();
        target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &Bindings::default(), &mut solver).unwrap();
        let current = target.pre_state().get(&fcsr).unwrap();
        let exp = smt_value(current, SourceLoc::unknown()).unwrap();
        solver.assert_eq(smtlib::Exp::Extract(7, 7, Box::new(exp.clone())), smtlib::bits64(0, 1));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat);
        let mut solver = Solver::<B64>::new(&context);
        let mut target = RV64::<B64>::default();
        target.initial_state =
            vec![InitialRegisterConfig { name: "fcsr".into(), fields: vec![(Some((7, 7)), Some(1))] }];
        let mut fixed = HashMap::new();
        fixed.insert(fcsr, Val::Bits(B64::new(0x80, 32)));
        target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &fixed).unwrap();
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    }

    #[test]
    fn initial_state_pins_only_selected_bits() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for fs in 0..4 {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let mut symtab = Symtab::new();
            let name = symtab.intern("zmstatus");
            let wrapper = symtab.intern("zMstatus");
            let bits = symtab.intern("zbits");
            let mut shared = SharedState::empty(symtab);
            shared.registers.insert(name, Ty::Struct(wrapper));
            shared.type_info.structs.insert(wrapper, BTreeMap::from([(bits, Ty::Bits(64))]));
            let mut target = RV64::<B64>::default();
            target.initial_state = vec![InitialRegisterConfig {
                name: "mstatus".into(),
                fields: vec![(Some((10, 9)), Some(3)), (Some((14, 13)), None), (Some((12, 11)), None)],
            }];
            let mut regs = RegisterBindings::new();
            regs.insert(name, false, UVal::Init(Val::Poison));
            target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new()).unwrap();
            let Val::Struct(fields) = target.pre_state.get(&name).unwrap() else { panic!() };
            let exp = smt_value(fields.get(&bits).unwrap(), SourceLoc::unknown()).unwrap();
            solver.assert_eq(smtlib::Exp::Extract(14, 13, Box::new(exp.clone())), smtlib::bits64(fs, 2));
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
            solver.assert_eq(smtlib::Exp::Extract(10, 9, Box::new(exp)), smtlib::bits64(0, 2));
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat);
        }
    }
    #[test]
    fn rv32_initial_state_whole_register_partial_bits_and_range() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for (range, value, candidate, expected) in [
            (None, 0xdeadbeef, 0xdeadbeef, Some(SmtResult::Sat)),
            (None, 0xdeadbeef, 0xdeadbeee, Some(SmtResult::Unsat)),
            (Some((31, 28)), 0xa, 0xa0000000, Some(SmtResult::Sat)),
            (Some((31, 28)), 0xa, 0xafffffff, Some(SmtResult::Sat)),
            (Some((31, 28)), 0xa, 0xb0000000, Some(SmtResult::Unsat)),
            (Some((32, 31)), 0, 0, None),
            (None, 1u64 << 32, 0, None),
        ] {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let mut symtab = Symtab::new();
            let name = symtab.intern("zx1");
            let mut shared = SharedState::empty(symtab);
            shared.registers.insert(name, Ty::Bits(32));
            let mut regs = RegisterBindings::new();
            regs.insert(name, false, UVal::Init(Val::Bits(B64::new(0, 32))));
            let mut target = RV32::<B64>::default();
            target.initial_state =
                vec![InitialRegisterConfig { name: "x1".into(), fields: vec![(range, Some(value))] }];
            let result = target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new());
            if let Some(expected) = expected {
                result.unwrap();
                let expr = smt_value(regs.get_last_if_initialized(name).unwrap(), SourceLoc::unknown()).unwrap();
                solver.assert_eq(expr, smtlib::bits64(candidate, 32));
                assert_eq!(solver.check_sat(SourceLoc::unknown()), expected);
            } else {
                assert!(
                    matches!(result,Err(ExecError::Type(message, _)) if message.contains("initial_state.x1") && message.contains("超出"))
                );
            }
        }
    }

    #[test]
    fn initial_state_whole_register_and_validation() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for (width, range, concrete, valid) in [
            (8, None, Some(42), true),
            (64, None, Some(u64::MAX), true),
            (8, None, Some(256), false),
            (8, Some((8, 7)), None, false),
            (8, Some((7, 5)), Some(7), true),
            (8, None, None, true),
        ] {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let mut symtab = Symtab::new();
            let name = symtab.intern("zfcsr");
            let mut shared = SharedState::empty(symtab);
            shared.registers.insert(name, Ty::Bits(width));
            let mut regs = RegisterBindings::new();
            regs.insert(name, false, UVal::Init(Val::Bits(B64::new(0, width))));
            let mut target = RV64::<B64>::default();
            target.initial_state = vec![InitialRegisterConfig { name: "fcsr".into(), fields: vec![(range, concrete)] }];
            let result = target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new());
            assert_eq!(result.is_ok(), valid);
            if !valid {
                continue;
            }
            let Val::Symbolic(symbol) = target.pre_state.get(&name).unwrap() else { panic!() };
            assert!(matches!(regs.get_last_if_initialized(name), Some(Val::Symbolic(read)) if read == symbol));
            assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
            let (high, low) = range.unwrap_or((width - 1, 0));
            let check = smtlib::Exp::Extract(high, low, Box::new(smtlib::Exp::Var(*symbol)));
            if let Some(n) = concrete {
                solver.assert_eq(check, smtlib::bits64(n ^ 1, high - low + 1));
                assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat);
            } else {
                solver.assert_eq(check, smtlib::bits64(255, width));
                assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
            }
        }
    }

    #[test]
    fn initial_state_rejects_missing_register() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let shared = SharedState::empty(Symtab::new());
        let mut target = RV64::<B64>::default();
        target.initial_state = vec![InitialRegisterConfig { name: "missing".into(), fields: vec![(None, None)] }];
        assert!(target
            .setup_pre_state(&mut RegisterBindings::new(), &Bindings::default(), &shared, &mut solver, &HashMap::new())
            .is_err());
    }
    #[test]
    fn initial_state_rejects_unsupported_types_before_symbolization() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for ty in
            [Ty::List(Box::new(Ty::Bits(64))), Ty::AnyBits, Ty::Bool, Ty::Bits(0), Ty::Struct(Name::from_u32(999))]
        {
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let mut symtab = Symtab::new();
            let name = symtab.intern("ztest_register");
            let wrapper = symtab.intern("zWrapper");
            let a = symtab.intern("za");
            let b = symtab.intern("zb");
            let mut shared = SharedState::empty(symtab);
            let ty = if matches!(ty, Ty::Struct(_)) { Ty::Struct(wrapper) } else { ty };
            shared.type_info.structs.insert(wrapper, BTreeMap::from([(a, Ty::Bits(32)), (b, Ty::Bits(32))]));
            shared.registers.insert(name, ty);
            let mut target = RV64::<B64>::default();
            target.initial_state =
                vec![InitialRegisterConfig { name: "test_register".into(), fields: vec![(None, None)] }];
            let mut regs = RegisterBindings::new();
            let error = target
                .setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new())
                .unwrap_err();
            assert!(
                matches!(error, ExecError::Type(ref message, _) if message.contains("initial_state.test_register"))
            );
            assert_eq!(target.pre_state.len(), 0);
            assert!(regs.get_last_if_initialized(name).is_none());
        }
    }
}

#[cfg(test)]
mod symbolic_enum_tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::{Config, Context, SmtResult};

    #[test]
    fn symbolic_enum_allowed_reuses_prestate_and_excludes_other_members() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for selected in 0..5 {
            let mut symtab = Symtab::new();
            let register = symtab.intern("zcur_privilege");
            let enum_name = symtab.intern("zPrivilege");
            let members = vec![
                symtab.intern("zUser"),
                symtab.intern("zSupervisor"),
                symtab.intern("zMachine"),
                symtab.intern("zVirtualUser"),
                symtab.intern("zVirtualSupervisor"),
            ];
            let mut shared = SharedState::empty(symtab);
            shared.registers.insert(register, Ty::Enum(enum_name));
            for (index, member) in members.iter().enumerate() {
                shared.type_info.enum_members.insert(*member, (index, members.len(), enum_name));
            }
            shared.type_info.enums.insert(enum_name, members);
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let mut target = RV64::<B64>::default();
            target.symbolic_csrs = vec![SymbolicRegisterConfig {
                name: "cur_privilege".into(),
                pin_mask: 0u64.into(),
                pin_value: 0u64.into(),
                idle_mask: Default::default(),
                idle_value: Default::default(),
                nonzero_groups: vec![],
                derive_bit: None,
                allowed: Some(vec!["User".into(), "Supervisor".into()]),
            }];
            let mut regs = RegisterBindings::new();
            regs.insert(register, false, UVal::Uninit(shared.registers.get(&register).unwrap()));
            target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new()).unwrap();
            let before = target.pre_state().get(&register).unwrap().clone();
            target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &Bindings::default(), &mut solver).unwrap();
            assert_eq!(target.pre_state().get(&register), Some(&before));
            assert_eq!(regs.get_last_if_initialized(register), Some(&before));
            let enum_id = EnumId::from_name(enum_name);
            solver.assert_eq(
                smt_value(&before, SourceLoc::unknown()).unwrap(),
                smtlib::Exp::Enum(EnumMember { enum_id, member: selected }),
            );
            assert_eq!(
                solver.check_sat(SourceLoc::unknown()),
                if selected < 2 { SmtResult::Sat } else { SmtResult::Unsat }
            );
            if selected < 2 {
                let mut model = Model::new(&solver);
                let state = target.solve_pre_state(&mut model, &shared).unwrap();
                assert_eq!(state["cur_privilege"], if selected == 0 { "User" } else { "Supervisor" });
                let gate = target.concretize_symbolic_csrs(&regs, &mut model, &shared).unwrap();
                assert_eq!(
                    gate.get_last_if_initialized(register),
                    Some(&Val::Enum(EnumMember { enum_id, member: selected }))
                );
            }
        }
    }

    #[test]
    fn symbolic_enum_rejects_wrong_type_unknown_and_foreign_members() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        for (enum_register, member) in [(true, "Unknown"), (true, "Foreign"), (false, "User")] {
            let mut symtab = Symtab::new();
            let register = symtab.intern("zcur_privilege");
            let enum_name = symtab.intern("zPrivilege");
            let user = symtab.intern("zUser");
            let other_enum = symtab.intern("zOther");
            let foreign = symtab.intern("zForeign");
            let mut shared = SharedState::empty(symtab);
            shared.registers.insert(register, if enum_register { Ty::Enum(enum_name) } else { Ty::Bits(64) });
            shared.type_info.enums.insert(enum_name, vec![user]);
            shared.type_info.enums.insert(other_enum, vec![foreign]);
            shared.type_info.enum_members.insert(user, (0, 1, enum_name));
            shared.type_info.enum_members.insert(foreign, (0, 1, other_enum));
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let mut target = RV64::<B64>::default();
            target.symbolic_csrs = vec![SymbolicRegisterConfig {
                name: "cur_privilege".into(),
                pin_mask: 0u64.into(),
                pin_value: 0u64.into(),
                idle_mask: Default::default(),
                idle_value: Default::default(),
                nonzero_groups: vec![],
                derive_bit: None,
                allowed: Some(vec![member.into()]),
            }];
            let error = target
                .apply_symbolic_csrs_to_registers(
                    &mut RegisterBindings::new(),
                    &shared,
                    &Bindings::default(),
                    &mut solver,
                )
                .unwrap_err();
            assert!(
                matches!(error, ExecError::Type(ref message, _) if message.contains("symbolic_registers.cur_privilege.allowed"))
            );
        }
    }

    #[test]
    fn symbolic_enum_outside_reg_list_is_included() {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let register = symtab.intern("zextra_mode");
        let enum_name = symtab.intern("zMode");
        let member = symtab.intern("zEnabled");
        let mut shared = SharedState::empty(symtab);
        shared.registers.insert(register, Ty::Enum(enum_name));
        shared.type_info.enums.insert(enum_name, vec![member]);
        shared.type_info.enum_members.insert(member, (0, 1, enum_name));
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut target = RV64::<B64>::default();
        target.symbolic_csrs = vec![SymbolicRegisterConfig {
            name: "extra_mode".into(),
            pin_mask: 0u64.into(),
            pin_value: 0u64.into(),
            idle_mask: Default::default(),
            idle_value: Default::default(),
            nonzero_groups: vec![],
            derive_bit: None,
            allowed: Some(vec!["Enabled".into()]),
        }];
        let mut regs = RegisterBindings::new();
        regs.insert(register, false, UVal::Uninit(shared.registers.get(&register).unwrap()));
        target.setup_pre_state(&mut regs, &Bindings::default(), &shared, &mut solver, &HashMap::new()).unwrap();
        target.apply_symbolic_csrs_to_registers(&mut regs, &shared, &Bindings::default(), &mut solver).unwrap();
        assert_eq!(
            target.pre_state().get(&register),
            Some(&Val::Symbolic(Sym::from_u32(1))),
            "额外枚举寄存器的前态符号值"
        );
        assert_eq!(target.pre_state().get(&register), regs.get_last_if_initialized(register));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    }
}
