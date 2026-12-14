// BSD 2-Clause License
//
// Copyright (c) 2019, 2020 Alasdair Armstrong
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright
// notice, this list of conditions and the following disclaimer in the
// documentation and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

//! This module defines a function to initialize a Sail architecture
//! specification. The function [initialize_architecture] takes a
//! mutable reference to some parsed IR with it's symbols interned
//! into a [Symtab], and produces a [SharedState] struct, along with
//! [Bindings] environments for both the registers and the global let
//! bindings.
//!
//! The general flow to load and initialize a Sail specification is as
//! follows:
//!
//! * Load the architecture `.ir` file, containing the compiled _Jib_
//!   IR produced by Sail.
//!
//! * Then create a symbol table and intern the IR symbols producing
//!   new IR with identifiers of type [Name].
//!
//! * Next load the ISA configuration file to generate an
//!   [ISAConfig]. This configuration can refer to symbols in the
//!   architecture which is why we need to produce the symbol table
//!   before loading this.
//!
//! * Finally use the [initialize_architecture] function in this
//!   module to set up everything ready for symbolic execution.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

use crate::bitvector::BV;
use crate::config::ISAConfig;
use crate::executor::{start_initializer, LocalFrame, TaskId, TaskState};
use crate::ir::*;
use crate::log;
use crate::primop;
use crate::register::RegisterBindings;
use crate::smt::{Context, EnumMember, Solver};
use crate::source_loc::SourceLoc;
use crate::zencode;

// SMT 中的整数和同宽位向量共用一种表示。按声明递归恢复整数，不能直接导出模型位串。
fn concretize_let<B: BV>(
    value: &mut Val<B>,
    ty: &Ty<Name>,
    types: Typedefs,
    solver: &mut Solver<B>,
) -> Result<(), crate::error::ExecError> {
    let info = SourceLoc::unknown();
    match (&mut *value, ty) {
        (Val::Struct(fields), Ty::Struct(name)) => {
            for (field, child) in fields {
                concretize_let(child, &types.structs[name][field], types, solver)?;
            }
        }
        (Val::Vector(items), Ty::Vector(inner) | Ty::FixedVector(_, inner)) | (Val::List(items), Ty::List(inner)) => {
            for item in items {
                concretize_let(item, inner, types, solver)?;
            }
        }
        (Val::Ctor(tag, payload), Ty::Union(name)) => {
            let (_, inner) = types.unions[name].iter().find(|(id, _)| id == tag).unwrap();
            concretize_let(payload, inner, types, solver)?;
        }
        (Val::SymbolicCtor(tag, fields), Ty::Union(_)) => {
            if let Some(id) = primop::proven_symbolic_i128(*tag, solver, info)? {
                let name = Name::from_u32(id as u32);
                *value = Val::Ctor(name, Box::new(fields.remove(&name).unwrap()));
                concretize_let(value, ty, types, solver)?;
            }
        }
        (Val::Guarded(guard, pair), _) => {
            if let Val::Bool(selected) = primop::concretize_unique_scalar(Val::Symbolic(*guard), solver, info)? {
                *value = if selected { pair.0.clone() } else { pair.1.clone() };
                concretize_let(value, ty, types, solver)?;
            }
        }
        (Val::Symbolic(sym), Ty::I64 | Ty::I128) => {
            if let Some(n) = primop::proven_symbolic_i128(*sym, solver, info)? {
                *value = if *ty == Ty::I64 { Val::I64(n.try_into().unwrap()) } else { Val::I128(n) };
            }
        }
        (scalar, _) if scalar.is_symbolic() => {
            *scalar = primop::concretize_unique_scalar(scalar.clone(), solver, info)?;
        }
        _ => (),
    }
    Ok(())
}

fn initialize_letbinding<'ir, B: BV>(
    context: &OnceCell<Context>,
    bindings: &'ir [(Name, Ty<Name>)],
    setup: &'ir [Instr<Name, B>],
    shared_state: &SharedState<'ir, B>,
    const_primops: &HashMap<String, (Reset<B>, crate::primop::Effect)>,
    registers: &Mutex<RegisterBindings<'ir, B>>,
    letbindings: &Mutex<Bindings<'ir, B>>,
) -> Result<(), String> {
    let vars: Vec<_> = bindings.iter().map(|(id, ty)| (*id, ty)).collect();
    let configured_resets: HashMap<_, _> = bindings
        .iter()
        .filter_map(|(id, _)| {
            let symbol = zencode::decode(shared_state.symtab.to_str(*id));
            const_primops.get(&symbol).map(|(reset, _)| (*id, reset.clone()))
        })
        .collect();
    // 直接声明的 undefined 没有要跨求解器保存的约束或别名。沿用首次读取时声明的语义。
    if let ([(id, ty)], [Instr::Copy(Loc::Id(dst), Exp::Undefined(src), _), Instr::End]) = (bindings, setup) {
        if id == dst && ty == src && configured_resets.is_empty() {
            letbindings.lock().unwrap().insert(*id, UVal::Uninit(ty));
            return Ok(());
        }
    }
    let task_state = TaskState::new();
    let task = {
        let regs = registers.lock().unwrap();
        let lets = letbindings.lock().unwrap();
        LocalFrame::new(TOP_LEVEL_LET, &vars, &Ty::Unit, None, setup)
            .add_regs(&regs)
            .add_lets(&lets)
            .task(TaskId::fresh(), &task_state)
    };

    let exports = Mutex::new(Ok(Bindings::default()));
    start_initializer(
        task,
        context,
        shared_state,
        &exports,
        &move |_tid, _task_id, result, shared_state, mut solver, exports| match result {
            Ok((_, frame)) => {
                let mut output = exports.lock().unwrap();
                let Ok(state) = &mut *output else { return };
                for (id, ty) in bindings.iter() {
                    let mut binding = if let Some(reset) = configured_resets.get(id) {
                        let value =
                            reset(frame.memory(), shared_state.typedefs(), &mut solver).unwrap_or_else(|error| {
                                panic!(
                                    "配置的顶层 let {} 求值失败: {:?}",
                                    zencode::decode(shared_state.symtab.to_str(*id)),
                                    error
                                )
                            });
                        value.plausible(ty, shared_state).unwrap_or_else(|error| {
                            panic!(
                                "配置的顶层 let {} 类型不匹配: {}",
                                zencode::decode(shared_state.symtab.to_str(*id)),
                                error
                            )
                        });
                        UVal::Init(value)
                    } else if let Some(value) = frame.vars().get(id) {
                        value.clone()
                    } else {
                        let symbol = zencode::decode(shared_state.symtab.to_str(*id));
                        log!(log::VERBOSE, &format!("No value for symbol {}", symbol));
                        continue;
                    };
                    if let UVal::Init(value) = &mut binding {
                        let info = SourceLoc::unknown();
                        crate::primop_util::materialize_overlays(value, &mut solver, info)
                            .expect("顶层初始化值中的向量必须能展开");
                        let name = || zencode::decode(shared_state.symtab.to_str(*id));
                        let unique = if value.is_symbolic() {
                            let result = primop::sym_bits::concretize(value, &mut solver, info)
                                .and_then(|()| concretize_let(value, ty, shared_state.typedefs(), &mut solver));
                            if let Err(error) = result {
                                *output = Err(format!("顶层 let {} 具体化失败：{error}", name()));
                                return;
                            }
                            value.is_concrete()
                        } else {
                            true
                        };
                        if !unique || matches!(state.get(id), Some(UVal::Init(prev)) if prev != value) {
                            *output = Err(format!("顶层 let {} 无法确定唯一具体值", name()));
                            return;
                        }
                    }
                    state.insert(*id, binding);
                }
            }
            Err((err, _)) => log!(log::VERBOSE, &format!("Failed to evaluate letbinding: {:?}", err)),
        },
    );
    letbindings.lock().unwrap().extend(exports.into_inner().unwrap()?);
    Ok(())
}

fn initialize_register<'ir, B: BV>(
    context: &OnceCell<Context>,
    id: &Name,
    ty: &'ir Ty<Name>,
    setup: &'ir [Instr<Name, B>],
    shared_state: &SharedState<'ir, B>,
    initial_registers: &HashMap<Name, Val<B>>,
    relaxed_registers: &HashSet<Name>,
    use_model_init: bool,
    registers: &Mutex<RegisterBindings<'ir, B>>,
    letbindings: &Mutex<Bindings<'ir, B>>,
) {
    if let Some(value) = initial_registers.get(id) {
        // The value parser doesn't know what integer size to use, so correct it if necessary
        let value = match (value, ty) {
            (Val::I128(i), Ty::I64) => Val::I64(
                i64::try_from(*i)
                    .unwrap_or_else(|err| panic!("Bad initial value for {}: {}", shared_state.symtab.to_str(*id), err)),
            ),
            (v, _) => v.clone(),
        };
        value
            .plausible(ty, shared_state)
            .unwrap_or_else(|err_msg| panic!("Bad initial value for {}: {}", shared_state.symtab.to_str(*id), err_msg));
        let mut regs = registers.lock().unwrap();
        regs.insert(*id, relaxed_registers.contains(id), UVal::Init(value));
    } else {
        {
            let mut regs = registers.lock().unwrap();
            regs.insert(*id, relaxed_registers.contains(id), UVal::Uninit(ty));
        }

        if use_model_init && !setup.is_empty() {
            let task_state = TaskState::new();
            let task = {
                let lets = letbindings.lock().unwrap();
                let regs = registers.lock().unwrap();
                LocalFrame::new(REGISTER_INIT, &[], &Ty::Unit, None, setup)
                    .add_regs(&regs)
                    .add_lets(&lets)
                    .task(TaskId::fresh(), &task_state)
            };

            start_initializer(
                task,
                context,
                shared_state,
                &(),
                &move |_tid, _task_id, result, _shared_state, _solver, _| match result {
                    Ok((_, frame)) => {
                        if let Some(v) = frame.regs().get_last_if_initialized(*id) {
                            let mut regs = registers.lock().unwrap();
                            regs.insert(*id, relaxed_registers.contains(id), UVal::Init(v.clone()))
                        }
                    }
                    Err((err, _)) => log!(log::VERBOSE, &format!("Failed to evaluate register initialiser: {:?}", err)),
                },
            );
        }
    }
}

pub struct Initialized<'ir, B> {
    pub regs: RegisterBindings<'ir, B>,
    pub lets: Bindings<'ir, B>,
    pub shared_state: SharedState<'ir, B>,
}

fn eval_static_let_exp<B: BV>(exp: &Exp<Name>, resolve: &impl Fn(Name) -> Option<Val<B>>) -> Option<Val<B>> {
    Some(match exp {
        Exp::Id(id) => resolve(*id)?,
        Exp::Bool(value) => Val::Bool(*value),
        Exp::I64(value) => Val::I64(*value),
        Exp::I128(value) => Val::I128(*value),
        Exp::Bits(bits) => Val::Bits(B::new(bits.lower_u64(), bits.len())),
        Exp::Unit => Val::Unit,
        Exp::Call(op, args) => Val::Bool(match (op, args.as_slice()) {
            (Op::Not, [arg]) => match eval_static_let_exp(arg, resolve)? {
                Val::Bool(value) => !value,
                _ => return None,
            },
            (Op::And | Op::Or | Op::Eq | Op::Neq | Op::Lt | Op::Lteq | Op::Gt | Op::Gteq, [lhs, rhs]) => {
                // 两侧都须能静态求值，即使其中一侧已足以决定布尔结果。
                let (lhs, rhs) = (eval_static_let_exp(lhs, resolve)?, eval_static_let_exp(rhs, resolve)?);
                match (op, lhs, rhs) {
                    (Op::And, Val::Bool(lhs), Val::Bool(rhs)) => lhs && rhs,
                    (Op::Or, Val::Bool(lhs), Val::Bool(rhs)) => lhs || rhs,
                    (Op::Eq, lhs, rhs) => primop::concrete_scalar_eq(&lhs, &rhs)?,
                    (Op::Neq, lhs, rhs) => !primop::concrete_scalar_eq(&lhs, &rhs)?,
                    (Op::Lt, Val::I64(lhs), Val::I64(rhs)) => lhs < rhs,
                    (Op::Lteq, Val::I64(lhs), Val::I64(rhs)) => lhs <= rhs,
                    (Op::Gt, Val::I64(lhs), Val::I64(rhs)) => lhs > rhs,
                    (Op::Gteq, Val::I64(lhs), Val::I64(rhs)) => lhs >= rhs,
                    _ => return None,
                }
            }
            _ => return None,
        }),
        _ => return None,
    })
}

/// 在进入符号执行前静态校验只依赖不可变具体全局 `let` 的 `primop::assume` 约束。
///
/// 为什么有这个限制：
/// - Sail 模型的依赖类型（例如 `sys_pmp_count` 只能取 `{0, 16, 64}`）和函数前置条件在编译到
///   Jib IR 时会落成入口处的 `primop::assume(...)` 指令；通过 `[const_primops]` 覆写全局
///   `let` 时，TOML 配置层无法感知这些模型内部约束。
///
/// 如果不限制会有什么问题：
/// - 一旦非法配置值放行进入符号执行，每条执行到对应 `assume` 的分支都会在 SMT 层被直接
///   判死为 `UNSAT` 并静默丢弃（例如 `sys_pmp_count = 32` 会让整个 PMP 检查分支静默剪空），
///   表面上看起来跑得很快且不超时，实际上核心架构逻辑被完全跳过、产物严重残缺。
fn validate_static_let_assumes<B: BV>(
    arch: &[Def<Name, B>],
    lets: &Bindings<'_, B>,
    shared_state: &SharedState<'_, B>,
) -> Result<(), String> {
    let symtab = &shared_state.symtab;
    let decode = |name| zencode::decode(symtab.to_str(name));
    let mut written_lets = HashSet::new();
    for def in arch {
        let (body, own_bindings) = match def {
            Def::Fn(_, _, body) => (body, &[][..]),
            Def::Let(bindings, body) => (body, bindings.as_slice()),
            _ => continue,
        };
        for instr in body {
            let id = match instr {
                Instr::Init(id, ..) | Instr::Monomorphize(id, ..) => *id,
                Instr::Copy(loc, ..)
                | Instr::Call(loc, ..)
                | Instr::PrimopUnary(loc, ..)
                | Instr::PrimopBinary(loc, ..)
                | Instr::PrimopVariadic(loc, ..)
                | Instr::PrimopReset(loc, ..) => loc.id(),
                _ => continue,
            };
            if lets.contains_key(&id) && !own_bindings.iter().any(|(name, _)| *name == id) {
                written_lets.insert(id);
            }
        }
    }

    for def in arch {
        let body = match def {
            Def::Fn(_, _, body) | Def::Let(_, body) => body,
            _ => continue,
        };
        // 回跳也可能将入口前缀中的指令变成跳转目标。
        let first_target = body
            .iter()
            .filter_map(|instr| match instr {
                Instr::Jump(_, target, _) | Instr::Goto(target) => Some(*target),
                _ => None,
            })
            .min()
            .unwrap_or(body.len());
        let mut assumes = body
            .iter()
            .take(first_target)
            .take_while(|instr| {
                !matches!(instr, Instr::Jump(..) | Instr::Goto(_) | Instr::End | Instr::Exit(..) | Instr::Arbitrary)
            })
            .filter_map(|instr| match instr {
                Instr::PrimopUnary(_, f, exp, info)
                    if shared_state.primop_names.get(&std::ptr::from_ref(instr).addr()).map_or_else(
                        || std::ptr::fn_addr_eq(*f, primop::assume::<B> as primop::Unary<B>),
                        |name| name.as_ref() == "assume",
                    ) =>
                {
                    Some((exp, info))
                }
                _ => None,
            })
            .peekable();
        if assumes.peek().is_none() {
            continue;
        }

        let mut locals = HashSet::from([RETURN, HAVE_EXCEPTION, CURRENT_EXCEPTION, THROW_LOCATION, NULL]);
        match def {
            Def::Fn(_, args, _) => locals.extend(args.iter().copied()),
            Def::Let(bindings, _) => locals.extend(bindings.iter().map(|(name, _)| *name)),
            _ => unreachable!("只扫描函数体和顶层 let 初始化体"),
        }
        locals.extend(body.iter().filter_map(|instr| match instr {
            Instr::Decl(name, ..) | Instr::Init(name, ..) => Some(*name),
            _ => None,
        }));
        let resolve = |id| {
            if locals.contains(&id) || shared_state.registers.contains_key(&id) || written_lets.contains(&id) {
                return None;
            }
            match lets.get(&id) {
                Some(UVal::Init(
                    value @ (Val::Bool(_) | Val::I64(_) | Val::I128(_) | Val::Bits(_) | Val::Enum(_) | Val::Unit),
                )) => Some(value.clone()),
                Some(UVal::Init(value @ Val::MixedBits(_))) => {
                    match crate::primop_util::flatten_mixed_bits(value.clone()) {
                        value @ Val::Bits(_) => Some(value),
                        _ => None,
                    }
                }
                // IR 中枚举字面量也用 Id 表示，查类型表即可得到具体值。
                None if shared_state.type_info.enum_members.contains_key(&id) => {
                    Some(Val::Enum(EnumMember::from_name(id, shared_state)))
                }
                _ => None,
            }
        };
        for (exp, info) in assumes {
            let mut ids = HashSet::new();
            exp.collect_ids(&mut ids);
            ids.retain(|id| lets.contains_key(id));
            if ids.is_empty() || eval_static_let_exp(exp, &resolve) != Some(Val::Bool(false)) {
                continue;
            }

            let mut values: Vec<_> = ids
                .into_iter()
                .map(|id| {
                    let UVal::Init(value) = &lets[&id] else {
                        unreachable!("静态求值已检查 let 初始化状态")
                    };
                    let value = match value {
                        Val::I64(value) => value.to_string(),
                        Val::I128(value) => value.to_string(),
                        _ => value.to_string(shared_state),
                    };
                    format!("{} = {value}", decode(id))
                })
                .collect();
            values.sort_unstable();
            let values = values.join("，");
            let context = match def {
                Def::Fn(name, ..) => format!("IR 函数 {}", decode(*name)),
                Def::Let(bindings, _) => {
                    let names: Vec<_> = bindings.iter().map(|(name, _)| decode(*name)).collect();
                    format!("IR 顶层 let 初始化体（{}）", names.join("，"))
                }
                _ => unreachable!("只扫描函数体和顶层 let 初始化体"),
            };
            let location =
                if info.is_unknown() { "源码位置未知".into() } else { info.location_string(symtab.files()) };
            return Err(format!(
                "全局 let 配置值不满足 IR 类型/前置 assume 约束，已禁止进入执行（原因：模型 IR 在入口处假设该约束成立，若放行会导致符号执行中途静默判死 UNSAT、跳过对应架构逻辑）。{context}（{location}），全局 let 取值：{values}"
            ));
        }
    }
    Ok(())
}

/// Initialize an architecture for symbolic execution, producing an
/// `Initialized` struct containing a `SharedState` for symbolic
/// execution threads, and initial values for registers and global
/// letbindings.
///
/// # Arguments
///
/// * `arch` - The Sail Jib IR definitions for the architecture
/// * `symtab` - Sail symbol name information
/// * `isa_config` - The ISA configuration file (see the examples in the config/ subdirectory)
/// * `mode` - How assertions are treated in the model
/// * `use_model_register_init` - If true we will use the initial value
///   of registers from register bindings such as
///
///   ```sail
///   register R : T = value
///   ```
///
///   Often we don't want to do this as we are assuming we are
///   executing at some arbitrary point in time, and therefore don't
///   want to fix initial values.
pub fn initialize_architecture<'ir, B: BV>(
    arch: &'ir mut [Def<Name, B>],
    symtab: Symtab<'ir>,
    type_info: IRTypeInfo,
    isa_config: &ISAConfig<B>,
    mode: AssertionMode,
    use_model_register_init: bool,
) -> Initialized<'ir, B> {
    try_initialize_architecture(arch, symtab, type_info, isa_config, mode, use_model_register_init)
        .unwrap_or_else(|error| panic!("{error}"))
}

/// 初始化架构。全局 let 的静态 `assume` 约束为假时返回错误。
pub fn try_initialize_architecture<'ir, B: BV>(
    arch: &'ir mut [Def<Name, B>],
    symtab: Symtab<'ir>,
    type_info: IRTypeInfo,
    isa_config: &ISAConfig<B>,
    mode: AssertionMode,
    use_model_register_init: bool,
) -> Result<Initialized<'ir, B>, String> {
    if let Some(limits) = &isa_config.execution_limits {
        let options = crate::config::RegionOptions::from_config(limits);
        if options != crate::config::RegionOptions::default() {
            options.configure();
        }
    }
    let mut replaced = 0;
    for def in arch.iter_mut() {
        if let Def::Fn(name, args, body) = def {
            if let Some(replacement) = isa_config.function_replacements.get(name) {
                assert_eq!(*args, replacement.args, "替换体形参必须与原函数一致：{}", symtab.to_str(*name));
                body.clone_from(&replacement.body);
                replaced += 1;
            }
        }
    }
    assert_eq!(replaced, isa_config.function_replacements.len(), "配置引用的替换函数必须有原始函数体");
    insert_monomorphize(arch);
    let primop_names = insert_primops(arch, &symtab, mode, isa_config);

    let mut shared_state = SharedState::new(
        symtab,
        arch,
        type_info,
        isa_config.probes.clone(),
        isa_config.probe_functions.clone(),
        isa_config.trace_functions.clone(),
        isa_config.reset_registers.clone(),
        isa_config.reset_constraints.clone(),
        isa_config.function_assumptions.clone(),
    );

    shared_state.primop_names = primop_names;
    for (name, definition) in &isa_config.model_primops {
        let prior =
            shared_state.model_primops.insert(definition.implementation as usize, (name.as_str().into(), *definition));
        assert!(prior.is_none(), "模型原语 {name} 重复注册了同一个实现");
    }
    shared_state.initial_constraints = isa_config.initial_constraints.clone();
    shared_state.untraced_registers = isa_config.untraced_registers.clone();

    let lets = Mutex::new(HashMap::default());
    let regs = Mutex::new(RegisterBindings::new());
    let context = OnceCell::new();

    for def in arch.iter() {
        match def {
            Def::Let(bindings, setup) => initialize_letbinding(
                &context,
                bindings,
                setup,
                &shared_state,
                &isa_config.const_primops,
                &regs,
                &lets,
            )?,
            Def::Register(id, ty, setup) => initialize_register(
                &context,
                id,
                ty,
                setup,
                &shared_state,
                &isa_config.default_registers,
                &isa_config.relaxed_registers,
                use_model_register_init,
                &regs,
                &lets,
            ),
            _ => (),
        }
    }

    let lets = lets.into_inner().unwrap();
    validate_static_let_assumes(arch, &lets, &shared_state)?;
    Ok(Initialized { regs: regs.into_inner().unwrap(), lets, shared_state })
}

#[derive(Clone)]
pub struct InitArchWithConfig<'ir, B> {
    pub regs: &'ir RegisterBindings<'ir, B>,
    pub lets: &'ir Bindings<'ir, B>,
    pub shared_state: &'ir SharedState<'ir, B>,
    pub isa_config: &'ir ISAConfig<B>,
}

impl<'ir, B> InitArchWithConfig<'ir, B>
where
    B: BV,
{
    pub fn from_initialized(
        iarch: &'ir Initialized<'ir, B>,
        isa_config: &'ir ISAConfig<B>,
    ) -> InitArchWithConfig<'ir, B> {
        InitArchWithConfig { regs: &iarch.regs, lets: &iarch.lets, shared_state: &iarch.shared_state, isa_config }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::executor::{start_single, Run};
    use crate::source_loc::SourceLoc;
    use std::sync::Arc;

    fn initialize_demo_lanes(lanes: i64, params: &str, condition: &str, extra_ir: &str) -> Result<(), String> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let model = format!(
            r#"
            register zPC : %i64
            val zisla_type_assume = "assume" : (%bool) -> %unit
            let (zdemo_lanes: %i64) {{
                zdemo_lanes = 2;
                end;
            }}
            val zcheck_lanes : (%i64) -> %unit
            fn zcheck_lanes({params}) {{
                return = $zisla_type_assume({condition}) `0 12:4-12:20;
                end;
            }}
            {extra_ir}
            files "demo.sail"
            "#
        );
        let mut symtab = Symtab::new();
        let mut defs =
            crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(&model)).unwrap();
        let type_info = IRTypeInfo::new(&defs);
        let config = ISAConfig::<B64>::parse(
            &format!(
                r#"pc = "PC"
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
[const_primops]
demo_lanes = "{lanes} : %i64"
"#
            ),
            None,
            &symtab,
            &type_info,
        )
        .unwrap();
        try_initialize_architecture(&mut defs, symtab, type_info, &config, AssertionMode::Pessimistic, false)
            .map(|_| ())
    }

    #[test]
    fn static_let_assume_rejects_invalid_config() {
        let error = initialize_demo_lanes(4, "zarg", "@or(@eq(zdemo_lanes, 2), @eq(zdemo_lanes, 8))", "").unwrap_err();
        for expected in ["demo_lanes = 4", "check_lanes", "demo.sail 12:4", "已禁止进入执行", "静默判死 UNSAT"]
        {
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn static_let_assume_accepts_valid_config() {
        assert_eq!(initialize_demo_lanes(8, "zarg", "@or(@eq(zdemo_lanes, 2), @eq(zdemo_lanes, 8))", ""), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_literal_false() {
        assert_eq!(initialize_demo_lanes(4, "zarg", "false", ""), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_runtime_branch() {
        let extra_ir = r#"
            val zcheck_branch : (%bool) -> %unit
            fn zcheck_branch(zcond) {
                jump zcond goto 2;
                goto 3;
                return = $zisla_type_assume(false);
                return = ();
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(4, "zarg", "true", extra_ir), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_unreachable_branch() {
        let extra_ir = r#"
            val zcheck_unreachable : (%unit) -> %unit
            fn zcheck_unreachable(zarg) {
                jump false goto 2;
                goto 3;
                return = $zisla_type_assume(@eq(zdemo_lanes, 8));
                return = ();
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(4, "zarg", "true", extra_ir), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_jump_target_in_entry() {
        let extra_ir = r#"
            val zcheck_loop : (%bool) -> %unit
            fn zcheck_loop(zcond) {
                return = $zisla_type_assume(@eq(zdemo_lanes, 8));
                jump zcond goto 0;
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(4, "zarg", "true", extra_ir), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_written_global() {
        let extra_ir = r#"
            let (zglobal: %i64) { zglobal = 4; end; }
            val zwrite_then_check : (%unit) -> %unit
            fn zwrite_then_check(zarg) {
                zglobal = 8;
                return = $zisla_type_assume(@eq(zglobal, 8));
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(4, "zarg", "true", extra_ir), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_global_written_in_other_initializer() {
        let extra_ir = r#"
            val zeight : (%unit) -> %i64
            fn zeight(zarg) { return = 8; end; }
            let (zother: %unit) {
                zdemo_lanes = zeight(());
                zother = ();
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(4, "zarg", "@eq(zdemo_lanes, 8)", extra_ir), Ok(()));
    }

    #[test]
    fn static_let_assume_skips_runtime_values_and_unsupported_ops() {
        for dynamic in ["@eq(zarg, 2)", "@eq(zPC, 2)", "@eq(zsymbolic, 2)", "@eq(@iadd(zdemo_lanes, 1), 2)"] {
            assert_eq!(
                initialize_demo_lanes(
                    4,
                    "zarg",
                    &format!("@and(@eq(zdemo_lanes, 8), {dynamic})"),
                    "let (zsymbolic: %i64) { zsymbolic = undefined : %i64; end; }",
                ),
                Ok(())
            );
        }
        assert_eq!(initialize_demo_lanes(4, "zdemo_lanes", "@eq(zdemo_lanes, 8)", ""), Ok(()));
    }

    #[test]
    fn static_let_assume_checks_let_initializers_and_scalar_operators() {
        let extra_ir = r#"
            enum zMode { zOn, zOff }
            let (zmode: %enum zMode) { zmode = zOn; end; }
            let (zchecked: %unit) {
                zchecked = $zisla_type_assume(@and(@eq(zmode, zOn), @and(@not(@eq(0xff, 0x00)), @and(@neq(1 : %i128, 2 : %i128), @lteq(zdemo_lanes, 8)))));
                end;
            }
        "#;
        assert_eq!(initialize_demo_lanes(8, "zarg", "true", extra_ir), Ok(()));
        let error = initialize_demo_lanes(9, "zarg", "true", extra_ir).unwrap_err();
        for expected in ["demo_lanes = 9", "mode = |On|", "IR 顶层 let 初始化体（checked）"] {
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn const_primop_can_override_sail_function_calls() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        for (override_config, expected_return, expected_pc) in
            [("", 7, 1), ("[const_primops]\nwrite_pc = \"42 : %i64\"", 42, 0)]
        {
            let mut symtab = Symtab::new();
            let pc = symtab.intern("zPC");
            let callee = symtab.intern("zwrite_pc");
            let caller = symtab.intern("zcaller");
            let info = SourceLoc::unknown();
            let mut defs = [
                Def::Register(pc, Ty::I64, vec![]),
                Def::Val(callee, vec![], Ty::I64),
                Def::Fn(
                    callee,
                    vec![],
                    vec![
                        Instr::Copy(Loc::Id(pc), Exp::I64(1), info),
                        Instr::Copy(Loc::Id(RETURN), Exp::I64(7), info),
                        Instr::End,
                    ],
                ),
                Def::Val(caller, vec![], Ty::I64),
                Def::Fn(caller, vec![], vec![Instr::Call(Loc::Id(RETURN), false, callee, vec![], info), Instr::End]),
            ];
            let type_info = IRTypeInfo::new(&defs);
            let config = ISAConfig::<B64>::parse(
                &format!(
                    r#"pc = "PC"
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
[registers.defaults]
PC = "0 : %i64"
{override_config}
"#
                ),
                None,
                &symtab,
                &type_info,
            )
            .unwrap();
            let Initialized { regs, shared_state, .. } =
                initialize_architecture(&mut defs, symtab, type_info, &config, AssertionMode::Pessimistic, false);
            let (args, ty, body) = &shared_state.functions[&caller];
            let state = TaskState::new();
            let task = LocalFrame::new(caller, args, ty, None, body).add_regs(&regs).task(TaskId::fresh(), &state);
            let result = Mutex::new(None);
            start_single(task, &shared_state, &result, &|_, _, execution, _, _, result| {
                let Ok((Run::Finished(Val::I64(value)), frame)) = execution else {
                    panic!("调用应正常返回具体的 i64")
                };
                let Some(Val::I64(pc)) = frame.regs().get_last_if_initialized(pc) else {
                    panic!("调用后 PC 必须是具体的 i64")
                };
                *result.lock().unwrap() = Some((value, *pc));
            });
            assert_eq!(result.into_inner().unwrap(), Some((expected_return, expected_pc)));
        }
    }

    #[test]
    fn configured_function_replacement_uses_fixed_width_product() {
        let model = r#"
            register zPC : %i64
            val zmultiply : (%bool, %bv, %bv) -> %bv
            fn zmultiply(zlow, za, zb) {
                jump zlow goto 3;
                return = 0x0f;
                end;
                return = 0x02;
                end;
            }
        "#;
        let replacement = r#"
[function_replacements]
multiply = """
fn zmultiply(zlow, za, zb) {
    jump zlow goto 3;
    return = 0x0f;
    end;
    return = @bvmul(za, zb);
    end;
}
"""
"#;
        assert_eq!(
            run_configured_bits(model, replacement, "zmultiply", &[Val::Bool(true), bits(255), bits(2)]),
            bits(254)
        );
        assert_eq!(
            run_configured_bits(model, replacement, "zmultiply", &[Val::Bool(false), bits(255), bits(2)]),
            bits(15)
        );
    }

    fn bits(value: u64) -> Val<B64> {
        Val::Bits(B64::new(value, 8))
    }

    #[test]
    fn initializers_share_one_context_but_not_solver_state() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let model = r#"
            register zPC : %i64
            let (zbase: %bv8) { zbase = 0x23; end; }
            register zsaved : %bv8 { zsaved = zbase; }
            let (zstep: %bv8) { zstep = 0x07; end; }
            val zread : (%unit) -> %bv8
            fn zread(zarg) { return = @bvadd(zsaved, zstep); end; }
        "#;
        let before = crate::smt::TEST_CONTEXT_LIFETIMES.get();
        let solvers = crate::smt::REPLAY_SOLVERS.get();
        assert_eq!(run_configured_bits(model, "", "zread", &[Val::Unit]), bits(42));
        let after = crate::smt::TEST_CONTEXT_LIFETIMES.get();
        assert_eq!((after.0 - before.0, after.1 - before.1), (2, 2));
        assert_eq!(crate::smt::REPLAY_SOLVERS.get() - solvers, 4);
    }

    #[test]
    fn signed_extrema_initializers_export_only_concrete_values() {
        let model = r#"
            register zPC : %i64
            struct zbox { zfield: %i }
            val zassume = "assume" : (%bool) -> %unit
            val zmax = "max_int" : (%i, %i) -> %i
            let (zanswer: %i, zboxed: %struct zbox) {
                zx : %i;
                zu : %unit;
                zu = $zassume(@eq(zx, 42 : %i128));
                zanswer = $zmax(zx, 0 : %i128);
                zboxed = struct zbox { zfield = zanswer };
                end;
            }
            let (zreadback: %i) {
                jump @eq(zanswer, 7 : %i128) goto 3;
                zreadback = zboxed.zfield;
                end;
                zreadback = 7 : %i128;
                end;
            }
            val zread : (%unit) -> %i
            fn zread(zarg) { return = zreadback; end; }
        "#;
        let before = crate::smt::REPLAY_SOLVERS.get();
        assert_eq!(run_configured_bits(model, "", "zread", &[Val::Unit]), Val::I128(42));
        // 两个初始化器和一次读取各运行一次，不能为等于 7 的分支创建任务。
        assert_eq!(crate::smt::REPLAY_SOLVERS.get() - before, 3);
    }

    #[test]
    fn undefined_let_is_declared_in_the_reading_solver() {
        let model = r#"
            register zPC : %i64
            val zassume = "assume" : (%bool) -> %unit
            let (zfree: %i) { zfree = undefined : %i; end; }
            let (zanswer: %i) {
                zu : %unit;
                zu = $zassume(@eq(zfree, 42 : %i128));
                zanswer = zfree;
                end;
            }
            val zread : (%unit) -> %i
            fn zread(zarg) { return = zanswer; end; }
        "#;
        assert_eq!(run_configured_bits(model, "", "zread", &[Val::Unit]), Val::I128(42));
    }

    #[test]
    fn signed_extrema_initializers_reject_non_unique_results() {
        let error = initialize_demo_lanes(
            8,
            "zarg",
            "true",
            r#"
            val zmax = "max_int" : (%i, %i) -> %i
            let (zanswer: %i) {
                zx : %i;
                zanswer = $zmax(zx, 0 : %i128);
                end;
            }
        "#,
        )
        .unwrap_err();
        assert!(error.contains("answer") && error.contains("唯一"), "{error}");
    }

    fn run_configured_bits(model: &str, replacement: &str, function: &str, args: &[Val<B64>]) -> Val<B64> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let mut defs =
            crate::ir_parser::IrParser::new().parse(&mut symtab, crate::ir_lexer::new_ir_lexer(model)).unwrap();
        let function = symtab.lookup(function);
        let type_info = IRTypeInfo::new(&defs);
        let config = ISAConfig::<B64>::parse(
            &format!(
                r#"pc = "PC"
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
{replacement}
"#
            ),
            None,
            &symtab,
            &type_info,
        )
        .unwrap();
        let Initialized { shared_state, regs, lets } =
            initialize_architecture(&mut defs, symtab, type_info, &config, AssertionMode::Pessimistic, true);
        let (params, ty, body) = &shared_state.functions[&function];
        let state = TaskState::new();
        let task = LocalFrame::new(function, params, ty, Some(args), body)
            .add_regs(&regs)
            .add_lets(&lets)
            .task(TaskId::fresh(), &state);
        let result = Mutex::new(None);
        start_single(task, &shared_state, &result, &|_, _, execution, _, _, result| {
            let Ok((Run::Finished(value), _)) = execution else { panic!("替换函数应正常返回位向量") };
            *result.lock().unwrap() = Some(value);
        });
        result.into_inner().unwrap().unwrap()
    }

    #[test]
    fn const_primop_can_override_same_named_top_level_let() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let id = symtab.intern("zsys_pmp_count");
        let defs = vec![Def::Let(
            vec![(id, Ty::I64)],
            vec![Instr::Copy(Loc::Id(id), Exp::I64(16), SourceLoc::unknown()), Instr::End],
        )];
        let type_info = IRTypeInfo::new(&defs);
        let shared_state = SharedState::new(
            symtab,
            &defs,
            type_info,
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let mut const_primops = HashMap::new();
        let reset: Reset<B64> = Arc::new(|_, _, _| Ok(Val::I64(0)));
        const_primops.insert("sys_pmp_count".to_string(), (reset, crate::primop::Effect::Pure));
        let registers = Mutex::new(RegisterBindings::new());
        let letbindings = Mutex::new(HashMap::default());
        let Def::Let(bindings, setup) = &defs[0] else { panic!("测试定义必须是顶层 let") };

        initialize_letbinding(
            &OnceCell::new(),
            bindings,
            setup,
            &shared_state,
            &const_primops,
            &registers,
            &letbindings,
        )
        .unwrap();

        let state = letbindings.into_inner().unwrap();
        match state.get(&id) {
            Some(UVal::Init(Val::I64(value))) => assert_eq!(*value, 0),
            value => panic!("顶层 let 未被配置覆盖: {:?}", value),
        }
    }
}
