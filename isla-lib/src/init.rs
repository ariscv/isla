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

use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

use crate::bitvector::BV;
use crate::config::ISAConfig;
use crate::executor::start_single;
use crate::executor::{LocalFrame, TaskId, TaskState};
use crate::ir::*;
use crate::log;
use crate::register::RegisterBindings;
use crate::zencode;

fn initialize_letbinding<'ir, B: BV>(
    bindings: &'ir [(Name, Ty<Name>)],
    setup: &'ir [Instr<Name, B>],
    shared_state: &SharedState<'ir, B>,
    const_primops: &HashMap<String, (Reset<B>, crate::primop::Effect)>,
    registers: &Mutex<RegisterBindings<'ir, B>>,
    letbindings: &Mutex<Bindings<'ir, B>>,
) {
    let vars: Vec<_> = bindings.iter().map(|(id, ty)| (*id, ty)).collect();
    let configured_resets: HashMap<_, _> = bindings
        .iter()
        .filter_map(|(id, _)| {
            let symbol = zencode::decode(shared_state.symtab.to_str(*id));
            const_primops.get(&symbol).map(|(reset, _)| (*id, reset.clone()))
        })
        .collect();
    let task_state = TaskState::new();
    let task = {
        let regs = registers.lock().unwrap();
        let lets = letbindings.lock().unwrap();
        LocalFrame::new(TOP_LEVEL_LET, &vars, &Ty::Unit, None, setup)
            .add_regs(&regs)
            .add_lets(&lets)
            .task(TaskId::fresh(), &task_state)
    };

    start_single(
        task,
        shared_state,
        &letbindings,
        &move |_tid, _task_id, result, shared_state, mut solver, letbindings| match result {
            Ok((_, frame)) => {
                let mut state = letbindings.lock().unwrap();
                for (id, ty) in bindings.iter() {
                    if let Some(reset) = configured_resets.get(id) {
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
                        state.insert(*id, UVal::Init(value));
                    } else if let Some(value) = frame.vars().get(id) {
                        let mut binding = value.clone();
                        if let UVal::Init(value) = &mut binding {
                            crate::primop_util::materialize_overlays(
                                value,
                                &mut solver,
                                crate::source_loc::SourceLoc::unknown(),
                            )
                            .expect("顶层初始化值中的向量必须能展开");
                        }
                        state.insert(*id, binding);
                    } else {
                        let symbol = zencode::decode(shared_state.symtab.to_str(*id));
                        log!(log::VERBOSE, &format!("No value for symbol {}", symbol))
                    }
                }
            }
            Err((err, _)) => log!(log::VERBOSE, &format!("Failed to evaluate letbinding: {:?}", err)),
        },
    );
}

fn initialize_register<'ir, B: BV>(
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

        if use_model_init {
            let task_state = TaskState::new();
            let task = {
                let lets = letbindings.lock().unwrap();
                let regs = registers.lock().unwrap();
                LocalFrame::new(REGISTER_INIT, &[], &Ty::Unit, None, setup)
                    .add_regs(&regs)
                    .add_lets(&lets)
                    .task(TaskId::fresh(), &task_state)
            };

            start_single(
                task,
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
    shared_state.initial_constraints = isa_config.initial_constraints.clone();
    shared_state.untraced_registers = isa_config.untraced_registers.clone();

    let lets = Mutex::new(HashMap::default());
    let regs = Mutex::new(RegisterBindings::new());

    for def in arch.iter() {
        match def {
            Def::Let(bindings, setup) => {
                initialize_letbinding(bindings, setup, &shared_state, &isa_config.const_primops, &regs, &lets)
            }
            Def::Register(id, ty, setup) => initialize_register(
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

    Initialized { regs: regs.into_inner().unwrap(), lets: lets.into_inner().unwrap(), shared_state }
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
    use crate::executor::Run;
    use crate::source_loc::SourceLoc;
    use std::sync::Arc;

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

    #[test]
    fn configured_function_replacement_builds_source_mask() {
        let model = r#"
            register zPC : %i64
            val zmask = "isla_init_mask" : (%i, %i, %i, %i, %bv) -> %bv
            val zsource : (%i, %i, %i, %i, %bv) -> %bv
            fn zsource(zn, zstart, zend, zreal, zvm) {
                return = 0x00;
                end;
            }
        "#;
        let replacement = r#"
[function_replacements]
source = """
fn zsource(zn, zstart, zend, zreal, zvm) {
    return = zmask(zn, zstart, zend, zreal, zvm);
    end;
}
"""
"#;
        for (start, end, real, mask, expected) in
            [(1, 4, 4, 0xff, 0x0e), (0, 3, 8, 0x55, 0x05), (3, 7, 8, 0x55, 0x50), (0, -1, 8, 0xff, 0x00)]
        {
            assert_eq!(
                run_configured_bits(
                    model,
                    replacement,
                    "zsource",
                    &[Val::I128(8), Val::I128(start), Val::I128(end), Val::I128(real), bits(mask)],
                ),
                bits(expected)
            );
        }
    }

    fn bits(value: u64) -> Val<B64> {
        Val::Bits(B64::new(value, 8))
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
        let Initialized { shared_state, .. } =
            initialize_architecture(&mut defs, symtab, type_info, &config, AssertionMode::Pessimistic, false);
        let (params, ty, body) = &shared_state.functions[&function];
        let state = TaskState::new();
        let task = LocalFrame::new(function, params, ty, Some(args), body).task(TaskId::fresh(), &state);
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

        initialize_letbinding(bindings, setup, &shared_state, &const_primops, &registers, &letbindings);

        let state = letbindings.into_inner().unwrap();
        match state.get(&id) {
            Some(UVal::Init(Val::I64(value))) => assert_eq!(*value, 0),
            value => panic!("顶层 let 未被配置覆盖: {:?}", value),
        }
    }
}
