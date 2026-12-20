// BSD 2-Clause License
//
// Copyright (c) 2019, 2020 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
// Copyright (c) 2020 Dhruv Makwana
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

//! This model implements a map type [RegisterBindings], from register
//! names to their values. For sequentially consistent registers like
//! GPRs (X1, X2, etc. in Arm), this is equivalent to a simple
//! key-value map from register names to their values. System
//! registers on the other hand, may require a slightly more relaxed
//! semantics depending on the model.
//!
//! For these registers, we keep track of three things:
//!
//! 1. The last written value
//! 2. The last read value
//! 3. The set of all written values
//!
//! Additionally, all registers may be in an unitialised state.
//!
//! The semantics is as follows:
//!
//! * When we _read_ from a register, return the last read value if
//!   one exists. Otherwise return a symbolic value representing
//!   non-deterministic choice between all previously written values,
//!   and set the last read value to be this value.  If the register
//!   is uninitialised when we read it, we initialise it to an
//!   symbolic unknown value of the correct type, setting both the
//!   last read value and the last written value to that unknown
//!   value.
//!
//! * When we _write_ to a register we simply store the value as the
//!   last written value. We also set the last read value to the last
//!   written value: this is so registers appear to behave as regular
//!   variables within a single instruction, i.e.
//!   ```sail
//!   R = 0x0;
//!   print_bits("R = ", R);
//!   R = 0x1;
//!   print_bits("R = ", R);
//!   ```
//!   will print `R = 0x0` then `R = 0x1`, rather than `R = 0x0` twice.
//!
//! There are two additional operations. We can _forget_ the last
//! read, which allows another previously written value to be read by
//! subsequent reads. We can also _synchronize_ the register which
//! removes all the previously written values except the last, and
//! clears the last read value, forcing subsequent reads to see the
//! last written value.

use ahash;
use std::collections::{hash_map, BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use crate::bitvector::BV;
use crate::error::ExecError;
use crate::executor::stats::region_cost as cost;
use crate::ir::*;
use crate::primop_util::{ite_choice, symbolic};
use crate::smt::{smtlib, smtlib::Exp, Solver, Sym};
use crate::source_loc::SourceLoc;
use crate::zencode;

#[derive(Clone, Debug)]
enum RelaxedVal<'ir, B> {
    Uninit(&'ir Ty<Name>),
    Init { last_write: Val<B>, last_read: Option<Val<B>>, old_writes: Vec<Val<B>> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Initialization {
    Value,
    Reserved,
    Guarded(Sym),
}

#[derive(Clone, Debug)]
pub struct Register<'ir, B> {
    relaxed: bool,
    value: RelaxedVal<'ir, B>,
    initialization: Initialization,
    revision: u64,
}

fn fresh_revision() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |revision| revision.checked_add(1)).expect("寄存器版本溢出")
}

impl<'ir, B: BV> RelaxedVal<'ir, B> {
    fn unwrap_last_write(&self) -> &Val<B> {
        if let RelaxedVal::Init { last_write, .. } = self {
            last_write
        } else {
            panic!("unwrap called on uninitialized relaxed value!")
        }
    }

    // Returns the value, which could be any value written,
    // initializing it if needed. Guarantees that repeated calls to
    // value in between calls to synchronize or forget_last_read will
    // return the same value.
    fn read<'a>(
        &'a mut self,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<&'a Val<B>, ExecError> {
        match self {
            RelaxedVal::Uninit(ty) => {
                let sym = symbolic(ty, shared_state, solver, info)?;
                *self = RelaxedVal::Init { last_write: sym.clone(), last_read: Some(sym), old_writes: Vec::new() };
                Ok(self.unwrap_last_write())
            }
            RelaxedVal::Init { last_read: Some(v), .. } => Ok(v),
            RelaxedVal::Init { last_read, last_write, old_writes } => {
                let value = ite_choice(last_write, old_writes, solver, info)?;
                *last_read = Some(value);
                Ok(last_read.as_ref().unwrap())
            }
        }
    }

    // Read the last written value
    fn read_last<'a>(
        &'a mut self,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<&'a Val<B>, ExecError> {
        match self {
            RelaxedVal::Uninit(ty) => {
                let sym = symbolic(ty, shared_state, solver, info)?;
                *self = RelaxedVal::Init { last_write: sym, last_read: None, old_writes: Vec::new() };
                Ok(self.unwrap_last_write())
            }
            RelaxedVal::Init { last_write, .. } => Ok(last_write),
        }
    }

    // When synchronization is performed on a relaxed value (e.g. by
    // an ISB in ARM), the last written value becomes the only value.
    fn synchronize(&mut self) {
        match self {
            RelaxedVal::Uninit(_) => (),
            RelaxedVal::Init { last_read, last_write: _, old_writes } => {
                *old_writes = Vec::new();
                *last_read = None
            }
        }
    }

    // Forget the last value read to the value, allowing read to
    // return any written value once again.
    fn forget_last_read(&mut self) {
        match self {
            RelaxedVal::Uninit(_) => (),
            RelaxedVal::Init { last_read, .. } => *last_read = None,
        }
    }

    fn write(&mut self, value: Val<B>) {
        match self {
            RelaxedVal::Uninit(_) => {
                *self = RelaxedVal::Init { last_write: value.clone(), last_read: Some(value), old_writes: Vec::new() };
            }
            RelaxedVal::Init { last_write, last_read, old_writes } => {
                old_writes.push(last_write.clone());
                *last_read = Some(value.clone());
                *last_write = value
            }
        }
    }

    fn write_last(&mut self, value: Val<B>) {
        match self {
            RelaxedVal::Uninit(_) => {
                *self = RelaxedVal::Init { last_write: value, last_read: None, old_writes: Vec::new() };
            }
            RelaxedVal::Init { last_write, .. } => *last_write = value,
        }
    }
}

impl<'ir, B: BV> Register<'ir, B> {
    fn memo_revision(&self) -> Option<u64> {
        (!self.relaxed && self.initialization == Initialization::Value && self.read_last_if_initialized().is_some())
            .then_some(self.revision)
    }

    pub(crate) fn remap_symbols(&mut self, remap: &crate::smt::SymRemap) {
        self.revision = fresh_revision();
        match &mut self.value {
            RelaxedVal::Uninit(_) => (),
            RelaxedVal::Init { last_write, last_read, old_writes } => {
                *last_write = last_write.remap_symbols(remap);
                *last_read = last_read.as_ref().map(|value| value.remap_symbols(remap));
                for value in old_writes {
                    *value = value.remap_symbols(remap);
                }
            }
        }
        if let Initialization::Guarded(symbol) = &mut self.initialization {
            *symbol = remap.get(*symbol);
        }
    }

    pub fn read<'a>(
        &'a mut self,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<&'a Val<B>, ExecError> {
        self.initialization = Initialization::Value;
        if self.relaxed {
            self.value.read(shared_state, solver, info)
        } else {
            self.value.read_last(shared_state, solver, info)
        }
    }

    pub fn collect_symbolic_variables(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        if let RelaxedVal::Init { last_write, last_read, old_writes } = &self.value {
            last_write.collect_symbolic_variables(vars);
            if let Some(last_read) = last_read {
                last_read.collect_symbolic_variables(vars)
            }
            for write in old_writes {
                write.collect_symbolic_variables(vars)
            }
        }
    }

    /// Read the last written value to the register if it is
    /// initialized. Returns None if the register is uninitialized.
    pub fn read_last_if_initialized(&self) -> Option<&Val<B>> {
        match &self.value {
            RelaxedVal::Init { last_write, .. } => Some(last_write),
            RelaxedVal::Uninit(_) => None,
        }
    }

    /// 取得读写语义上的初始化位。区域为另一臂预留的入口值仍可保持未初始化。
    pub fn initialization(&self) -> Val<B> {
        match self.initialization {
            Initialization::Value => Val::Bool(self.read_last_if_initialized().is_some()),
            Initialization::Reserved => Val::Bool(false),
            Initialization::Guarded(guard) => Val::Symbolic(guard),
        }
    }

    pub fn write(&mut self, value: Val<B>) {
        self.revision = fresh_revision();
        self.initialization = Initialization::Value;
        if self.relaxed {
            self.value.write(value)
        } else {
            self.value.write_last(value)
        }
    }

    pub fn synchronize(&mut self) -> bool {
        if self.relaxed {
            if let RelaxedVal::Init { old_writes, last_read, .. } = &self.value {
                if !old_writes.is_empty() || last_read.is_some() {
                    self.value.synchronize();
                    return true;
                }
            }
        }
        false
    }

    pub fn forget_last_read(&mut self) {
        if self.relaxed {
            self.value.forget_last_read()
        }
    }
    pub fn read_old_if_initialized(&self) -> Option<&Vec<Val<B>>> {
        match &self.value {
            RelaxedVal::Init { old_writes, .. } => Some(old_writes),
            RelaxedVal::Uninit(_) => None,
        }
    }
    /// 读取寄存器的初始值（如果已初始化）。
    /// 对于 relaxed 寄存器，返回历史写入记录中的第一个值（最早的写入）；
    /// 如果没有历史写入记录，则返回当前的 last_write 值。
    /// 如果寄存器未初始化，返回 None。
    pub fn read_init_value_if_initialized(&self) -> Option<&Val<B>> {
        // 如果未初始化则返回None
        self.read_old_if_initialized().and_then(|value_vec| {
            // 条件：历史写入记录为空 → 返回当前值（这是唯一的写入）
            // 条件：历史写入记录非空 → 返回最早的值（初始值）
            match value_vec.is_empty() {
                true => self.read_last_if_initialized(),
                false => Some(&value_vec[0]),
            }
        })
    }
}

#[derive(Clone)]
pub struct RegisterBindings<'ir, B> {
    // 帧只改局部变量时，各臂继续共享只读寄存器表。
    map: Arc<IndexedBindings<Register<'ir, B>>>,
}

/// An iterator over registers in a [RegisterBindings]
pub struct Iter<'a, 'ir, B> {
    iterator: hash_map::Iter<'a, Name, Register<'ir, B>>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Projection {
    Field(Name),
    Index(u32),
}

impl Projection {
    fn declared_type<'a>(self, parent: &'a Ty<Name>, types: &'a IRTypeInfo) -> Option<&'a Ty<Name>> {
        match (self, parent) {
            (Self::Field(field), Ty::Struct(name)) => types.structs[name].get(&field),
            (Self::Index(index), Ty::FixedVector(len, ty)) if index < *len => Some(ty),
            (Self::Index(_), Ty::Vector(ty)) => Some(ty),
            _ => None,
        }
    }
}

fn constraint_location(reference: &Loc<String>, symtab: &Symtab) -> Result<(Name, Vec<Projection>), ExecError> {
    let loc = symtab
        .get_loc(reference)
        .ok_or_else(|| ExecError::Unreachable(format!("初态约束引用不存在的位置 {reference}")))?;
    let mut projections = Vec::new();
    let mut root = &loc;
    loop {
        match root {
            Loc::Id(name) => {
                projections.reverse();
                return Ok((*name, projections));
            }
            Loc::Field(parent, field) => {
                projections.push(Projection::Field(*field));
                root = parent;
            }
            Loc::Index(parent, index) => {
                projections.push(Projection::Index(*index));
                root = parent;
            }
            Loc::Addr(_) => panic!("初态约束不能读取地址位置"),
        }
    }
}

#[derive(Default)]
struct InitialEqualities<'a> {
    constants: Vec<(&'a Loc<String>, Exp<Sym>)>,
    children: BTreeMap<Projection, Self>,
}

impl InitialEqualities<'_> {
    fn declared_sort(ty: &Ty<Name>) -> Option<smtlib::Ty> {
        match ty {
            Ty::Bool => Some(smtlib::Ty::Bool),
            Ty::Bit => Some(smtlib::Ty::BitVec(1)),
            Ty::Bits(width) => Some(smtlib::Ty::BitVec(*width)),
            Ty::I64 => Some(smtlib::Ty::BitVec(64)),
            Ty::I128 => Some(smtlib::Ty::BitVec(128)),
            _ => None,
        }
    }

    fn initialize<B: BV>(
        &self,
        ty: &Ty<Name>,
        shared: &SharedState<B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<Val<B>, ExecError> {
        if !self.constants.is_empty() {
            let (value, conflicting) = self.concrete_value(Self::declared_sort(ty), ty, info)?;
            if conflicting {
                solver.assert(Exp::Bool(false));
            }
            return Ok(value);
        }
        let mut initialize_child = |projection, ty| match self.children.get(&projection) {
            Some(equalities) => equalities.initialize(ty, shared, solver, info),
            None => symbolic(ty, shared, solver, info),
        };
        match ty {
            Ty::Struct(name) => {
                let fields = &shared.type_info.structs[name];
                for projection in self.children.keys() {
                    if !matches!(projection, Projection::Field(field) if fields.contains_key(field)) {
                        return Err(self.invalid_projection(info));
                    }
                }
                let fields = fields
                    .iter()
                    .map(|(&field, ty)| Ok((field, initialize_child(Projection::Field(field), ty)?)))
                    .collect::<Result<_, ExecError>>()?;
                Ok(Val::Struct(fields))
            }
            Ty::FixedVector(size, ty) => {
                for projection in self.children.keys() {
                    if !matches!(projection, Projection::Index(index) if index < size) {
                        return Err(self.invalid_projection(info));
                    }
                }
                let values =
                    (0..*size).map(|index| initialize_child(Projection::Index(index), ty)).collect::<Result<_, _>>()?;
                Ok(Val::Vector(values))
            }
            _ => Err(self.invalid_projection(info)),
        }
    }

    fn invalid_projection(&self, info: SourceLoc) -> ExecError {
        let mut equalities = self;
        while equalities.constants.is_empty() {
            equalities = equalities.children.values().next().expect("位置树必须包含至少一条等式");
        }
        let reference = equalities.constants[0].0;
        ExecError::Type(format!("初态约束引用无效字段或向量元素：{reference}"), info)
    }

    fn concrete_value<B: BV>(
        &self,
        sort: Option<smtlib::Ty>,
        ty: &Ty<Name>,
        info: SourceLoc,
    ) -> Result<(Val<B>, bool), ExecError> {
        let to_value = |constant: &Exp<Sym>| match constant {
            Exp::Bool(value) => Val::Bool(*value),
            Exp::Bits64(value) if *ty == Ty::I64 => Val::I64(value.lower_u64() as i64),
            Exp::Bits64(value) => Val::Bits(B::new(value.lower_u64(), value.len())),
            Exp::Bits(bits) if *ty == Ty::I64 => {
                let Val::Bits(value) = Val::<B>::from_bits_slice(bits) else { unreachable!() };
                Val::I64(value.lower_u64() as i64)
            }
            Exp::Bits(bits) if *ty == Ty::I128 => Val::I128(crate::primop_util::i128_from_bits(bits)),
            Exp::Bits(bits) => Val::from_bits_slice(bits),
            _ => unreachable!("初态等式必须使用位向量或布尔常量"),
        };
        if !self.children.is_empty() {
            return Err(self.invalid_projection(info));
        }
        for (reference, constant) in &self.constants {
            if constant.infer_with(&|_| None, &|_| None) != sort {
                return Err(ExecError::Type(format!("初态约束常量的类型或位宽与位置不符：{reference}"), info));
            }
        }
        let concrete_value = to_value(&self.constants[0].1);
        let conflicting = self.constants[1..].iter().any(|(_, constant)| concrete_value != to_value(constant));
        Ok((concrete_value, conflicting))
    }

    fn concretize<B: BV>(
        &self,
        value: &mut Val<B>,
        ty: &Ty<Name>,
        shared: &SharedState<B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<bool, ExecError> {
        if !self.constants.is_empty() {
            let expression = crate::primop_util::smt_value(value, info)?;
            let sort = expression.infer_with(&|symbol| solver.scalar_sort(symbol), &|_| None);
            let declared_sort = match (ty, &*value) {
                (Ty::AnyBits, Val::Bits(_) | Val::MixedBits(_) | Val::Symbolic(_))
                    if matches!(sort, Some(smtlib::Ty::BitVec(_))) =>
                {
                    sort.clone()
                }
                (Ty::Bit | Ty::Bits(_), Val::Bits(_) | Val::MixedBits(_))
                | (Ty::I64, Val::I64(_))
                | (Ty::I128, Val::I128(_))
                | (Ty::Bool, Val::Bool(_))
                | (_, Val::Symbolic(_)) => Self::declared_sort(ty),
                _ => None,
            };
            if declared_sort.is_none() || sort != declared_sort {
                let reference = self.constants[0].0;
                return Err(ExecError::Type(format!("初态约束的值类型或位宽与 IR 声明不符：{reference}"), info));
            }
            let (concrete_value, conflicting) = self.concrete_value(declared_sort, ty, info)?;
            if conflicting {
                solver.assert(Exp::Bool(false));
            }
            let constant = self.constants[0].1.clone();
            if value.is_symbolic() {
                // 已有符号可能也由目标初始化、其他寄存器或求解器断言持有。
                solver.assert_eq(expression, constant);
                *value = concrete_value;
                return Ok(true);
            }
            if !conflicting && *value != concrete_value {
                let equality = Exp::Eq(Box::new(expression), Box::new(constant));
                match solver.structural_bool(&equality) {
                    Some(true) => (),
                    Some(false) => solver.assert(Exp::Bool(false)),
                    None => solver.assert(equality),
                }
            }
            return Ok(false);
        }
        let mut changed = false;
        for (projection, equalities) in &self.children {
            let child_ty =
                projection.declared_type(ty, &shared.type_info).ok_or_else(|| equalities.invalid_projection(info))?;
            let child = match (projection, &mut *value) {
                (Projection::Field(field), Val::Struct(fields)) => fields.get_mut(field),
                (Projection::Index(index), Val::Vector(values)) => values.get_mut(*index as usize),
                _ => None,
            }
            .ok_or_else(|| equalities.invalid_projection(info))?;
            changed |= equalities.concretize(child, child_ty, shared, solver, info)?;
        }
        Ok(changed)
    }
}

impl<'ir, B: BV> RegisterBindings<'ir, B> {
    pub(crate) fn remap_symbols(&mut self, remap: &crate::smt::SymRemap) {
        for register in cost::make_mut(&mut self.map).values_mut() {
            register.remap_symbols(remap);
        }
    }

    pub(crate) fn update_values(&mut self, mut update: impl FnMut(Name, &mut Val<B>) -> bool) {
        for (&name, register) in cost::make_mut(&mut self.map).iter_mut() {
            if let RelaxedVal::Init { last_write, last_read, old_writes } = &mut register.value {
                let mut changed = update(name, last_write);
                for value in last_read.iter_mut().chain(old_writes.iter_mut()) {
                    changed |= update(name, value);
                }
                if changed {
                    register.revision = fresh_revision();
                }
            }
        }
    }

    pub(crate) fn symbols(&self) -> &BindingSymbols {
        self.map.index_values(
            self.map
                .values()
                .flat_map(|register| {
                    let RelaxedVal::Init { last_write, last_read, old_writes } = &register.value else { return None };
                    Some(std::iter::once(last_write).chain(last_read).chain(old_writes))
                })
                .flatten(),
        )
    }

    /// 给后续读取缓存普通向量槽，同时保留符号下标读取使用的写日志。
    pub(crate) fn prepare_read_event(&mut self, name: Name, solver: &mut Solver<B>, info: SourceLoc) {
        if !self.get_last_if_initialized(name).is_some_and(Val::contains_overlay_vector) {
            return;
        }
        let register = cost::make_mut(&mut self.map).get_mut(&name).unwrap();
        let RelaxedVal::Init { last_write, last_read, .. } = &mut register.value else { unreachable!() };
        let same_read = last_read.as_ref() == Some(last_write);
        crate::primop_util::prepare_register_event(last_write, solver, info).expect("汇合后的向量写日志必须能展开");
        if same_read {
            *last_read = Some(last_write.clone());
        }
    }

    pub(crate) fn materialize_post_state(&mut self, solver: &mut Solver<B>, info: SourceLoc) {
        let changed: Vec<_> = self
            .iter()
            .filter_map(|(name, reg)| {
                let RelaxedVal::Init { last_write, last_read, old_writes } = &reg.value else { return None };
                std::iter::once(last_write)
                    .chain(last_read)
                    .chain(old_writes)
                    .any(Val::contains_overlay_vector)
                    .then_some(*name)
            })
            .collect();
        for name in changed {
            let reg = cost::make_mut(&mut self.map).get_mut(&name).unwrap();
            if let RelaxedVal::Init { last_write, last_read, old_writes } = &mut reg.value {
                for value in std::iter::once(last_write).chain(last_read.iter_mut()).chain(old_writes) {
                    crate::primop_util::materialize_overlays(value, solver, info)
                        .expect("寄存器后态和历史写入必须能展开");
                }
            }
        }
    }

    pub fn new() -> Self {
        RegisterBindings { map: Arc::new(HashMap::default().into()) }
    }

    pub fn insert(&mut self, id: Name, relaxed: bool, v: UVal<'ir, B>) {
        match v {
            UVal::Uninit(ty) => {
                cost::make_mut(&mut self.map).insert(
                    id,
                    Register {
                        relaxed,
                        value: RelaxedVal::Uninit(ty),
                        initialization: Initialization::Value,
                        revision: fresh_revision(),
                    },
                );
            }
            UVal::Init(value) => {
                cost::make_mut(&mut self.map).insert(
                    id,
                    Register {
                        relaxed,
                        initialization: Initialization::Value,
                        revision: fresh_revision(),
                        value: RelaxedVal::Init { last_write: value, last_read: None, old_writes: Vec::new() },
                    },
                );
            }
        }
    }

    pub fn insert_register(&mut self, id: Name, v: Register<'ir, B>) {
        cost::make_mut(&mut self.map).insert(id, v);
    }

    pub fn get<'a>(
        &'a mut self,
        id: Name,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<Option<&'a Val<B>>, ExecError> {
        let Some(register) = self.map.get(&id) else { return Ok(None) };
        solver.record_memo_register(id, register.memo_revision());
        let initialized = register.read_last_if_initialized().is_some();
        if !register.relaxed && register.initialization == Initialization::Value && initialized {
            return Ok(self.get_last_if_initialized(id));
        }
        if !initialized {
            crate::executor::region_arm::record_register_initial(id);
        }
        let register = cost::make_mut(&mut self.map).get_mut(&id).unwrap();
        register.read(shared_state, solver, info).map(Some)
    }

    /// 无序区域只读取已写入的最新值。普通执行仍调用 get。
    pub(crate) fn get_latest<'a>(
        &'a mut self,
        id: Name,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<Option<&'a Val<B>>, ExecError> {
        let Some(register) = self.map.get(&id) else { return Ok(None) };
        solver.record_memo_register(id, register.memo_revision());
        let initialized = register.read_last_if_initialized().is_some();
        if register.initialization == Initialization::Value && initialized {
            return Ok(self.get_last_if_initialized(id));
        }
        if !initialized {
            crate::executor::region_arm::record_register_initial(id);
        }
        let register = cost::make_mut(&mut self.map).get_mut(&id).unwrap();
        register.initialization = Initialization::Value;
        register.value.read_last(shared_state, solver, info).map(Some)
    }

    pub(crate) fn merge_initial(
        &mut self,
        id: Name,
        shared: &SharedState<'ir, B>,
        terms: &mut dyn crate::primop_util::merge_terms::MergeTerms<B>,
        info: SourceLoc,
    ) -> Result<Val<B>, ExecError> {
        let initial = match &self.map[&id].value {
            RelaxedVal::Init { last_write, .. } => return Ok(last_write.clone()),
            RelaxedVal::Uninit(ty) => {
                crate::executor::region_arm::record_register_initial(id);
                crate::primop_util::symbolic_terms(ty, shared.typedefs(), terms, info)?
            }
        };
        self.assign(id, initial.clone(), shared);
        Ok(initial)
    }

    pub(crate) fn reserve_initial(&mut self, id: Name, value: Val<B>) {
        let register = cost::make_mut(&mut self.map).get_mut(&id).expect("区域入口必须有寄存器");
        assert!(register.read_last_if_initialized().is_none());
        register.write(value);
        register.initialization = Initialization::Reserved;
    }

    pub(crate) fn merge_initialization(
        &mut self,
        id: Name,
        condition: Sym,
        left: &Self,
        right: &Self,
        solver: &mut dyn crate::primop_util::merge_terms::MergeTerms<B>,
        info: SourceLoc,
    ) {
        let terms = [left, right].map(|bindings| match bindings.map[&id].initialization() {
            Val::Bool(value) => Exp::Bool(value),
            Val::Symbolic(guard) => Exp::Var(guard),
            _ => unreachable!("初始化位必须是布尔值"),
        });
        let [a, b] = terms;
        let value = if a == b { a } else { Exp::Ite(Box::new(Exp::Var(condition)), Box::new(a), Box::new(b)).eval() };
        let initialization = match value {
            Exp::Bool(true) => Initialization::Value,
            Exp::Bool(false) => Initialization::Reserved,
            Exp::Var(guard) => Initialization::Guarded(guard),
            value => Initialization::Guarded(solver.define_const(value, info)),
        };
        if self.map[&id].initialization != initialization {
            cost::make_mut(&mut self.map).get_mut(&id).unwrap().initialization = initialization;
        }
    }

    /// 外层可能继续用普通的 relaxed 读。历史逐项带合并守卫，缺项重复同臂的最新值。
    pub(crate) fn merge_relaxed(
        &mut self,
        id: Name,
        condition: Sym,
        left: &Self,
        right: &Self,
        solver: &mut dyn crate::primop_util::merge_terms::MergeTerms<B>,
        info: SourceLoc,
    ) -> Result<(), ExecError> {
        use crate::primop_util::{ite_choice_terms, merge_val_mode};
        let entry = self.map.get(&id).expect("区域基帧必须有寄存器");
        assert!(entry.relaxed && left.map[&id].relaxed && right.map[&id].relaxed);
        let [left, right] = [&left.map[&id].value, &right.map[&id].value].map(|value| match value {
            RelaxedVal::Uninit(_) => &entry.value,
            _ => value,
        });
        let RelaxedVal::Init { last_write: a, last_read: ra, old_writes: ha } = left else {
            panic!("汇合前必须补齐惰性入口值")
        };
        let RelaxedVal::Init { last_write: b, last_read: rb, old_writes: hb } = right else {
            panic!("汇合前必须补齐惰性入口值")
        };
        let last_write = merge_val_mode::<B, false>(condition, a, b, solver, info)?;
        let last_read = if ra.is_some() || rb.is_some() {
            let ra = match ra {
                Some(read) => read.clone(),
                None => ite_choice_terms(a, ha, solver, info)?,
            };
            let rb = match rb {
                Some(read) => read.clone(),
                None => ite_choice_terms(b, hb, solver, info)?,
            };
            Some(merge_val_mode::<B, false>(condition, &ra, &rb, solver, info)?)
        } else {
            None
        };
        let old_writes = (0..ha.len().max(hb.len()))
            .map(|index| {
                merge_val_mode::<B, false>(
                    condition,
                    ha.get(index).unwrap_or(a),
                    hb.get(index).unwrap_or(b),
                    solver,
                    info,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let register = cost::make_mut(&mut self.map).get_mut(&id).unwrap();
        register.revision = fresh_revision();
        register.value = RelaxedVal::Init { last_write, last_read, old_writes };
        Ok(())
    }

    /// 具体化顶层常量等式，再施加其余配置初态约束。
    pub fn apply_constraints(
        &mut self,
        constraints: &[crate::smt::smtlib::Exp<Loc<String>>],
        lets: &Bindings<'ir, B>,
        shared_state: &SharedState<'ir, B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<(), ExecError> {
        let mut equalities = BTreeMap::<Name, InitialEqualities<'_>>::new();
        let mut remaining = Vec::new();
        for constraint in constraints {
            let mut pending = vec![constraint];
            while let Some(term) = pending.pop() {
                let (reference, constant) = match term {
                    Exp::And(left, right) => {
                        pending.push(right);
                        pending.push(left);
                        continue;
                    }
                    Exp::Eq(left, right) => match (left.as_ref(), right.as_ref()) {
                        (Exp::Var(reference), constant) | (constant, Exp::Var(reference)) => (reference, constant),
                        _ => {
                            remaining.push(term);
                            continue;
                        }
                    },
                    _ => {
                        remaining.push(term);
                        continue;
                    }
                };
                let constant = match constant {
                    Exp::Bits64(bits) => Exp::Bits64(*bits),
                    Exp::Bits(bits) => Exp::Bits(bits.clone()),
                    Exp::Bool(value) => Exp::Bool(*value),
                    _ => {
                        remaining.push(term);
                        continue;
                    }
                };
                let (name, projections) = constraint_location(reference, &shared_state.symtab)?;
                if !self.contains_key(name) {
                    remaining.push(term);
                    continue;
                }
                let mut entry = equalities.entry(name).or_default();
                for projection in projections {
                    entry = entry.children.entry(projection).or_default();
                }
                entry.constants.push((reference, constant));
            }
        }

        let mut concretized = HashSet::new();
        for (name, equalities) in equalities {
            let register = cost::make_mut(&mut self.map).get_mut(&name).unwrap();
            if let RelaxedVal::Uninit(ty) = register.value {
                let initial = equalities.initialize(ty, shared_state, solver, info)?;
                register.write(initial);
                concretized.insert(name);
                continue;
            }
            register.read(shared_state, solver, info)?;
            let RelaxedVal::Init { last_write, last_read, .. } = &mut register.value else { unreachable!() };
            let same_read = last_read.as_ref() == Some(last_write);
            let selected = if !register.relaxed || same_read { last_write } else { last_read.as_mut().unwrap() };
            if !equalities.children.is_empty() && selected.contains_overlay_vector() {
                crate::primop_util::materialize_overlays(selected, solver, info)?;
            }
            let ty = &shared_state.registers[&name];
            if equalities.concretize(selected, ty, shared_state, solver, info)? {
                concretized.insert(name);
            }
            if same_read {
                *last_read = Some(selected.clone());
            }
        }

        for constraint in remaining {
            let mut uses_concrete_initial_value = false;
            let assertion = constraint.map_var(&mut |reference| {
                let (name, projections) = constraint_location(reference, &shared_state.symtab)?;
                let (mut value, is_let) = match self.get(name, shared_state, solver, info)? {
                    Some(value) => (value, false),
                    None => match lets.get(&name) {
                        Some(UVal::Init(value)) => (value, true),
                        _ => {
                            return Err(ExecError::Unreachable(format!(
                                "初态约束需要寄存器或已初始化的顶层 let：{reference}"
                            )))
                        }
                    },
                };
                let mut projected;
                if !projections.is_empty() && value.contains_overlay_vector() {
                    projected = value.clone();
                    crate::primop_util::materialize_overlays(&mut projected, solver, info)?;
                    value = &projected;
                }
                let invalid_projection =
                    || ExecError::Type(format!("初态约束引用无效字段或向量元素：{reference}"), info);
                let mut ty = shared_state.registers.get(&name).filter(|_| !is_let);
                for projection in projections {
                    if let Some(parent) = ty {
                        ty = Some(
                            projection
                                .declared_type(parent, &shared_state.type_info)
                                .ok_or_else(&invalid_projection)?,
                        );
                    }
                    value = match (projection, value) {
                        (Projection::Field(field), Val::Struct(members)) => members.get(&field),
                        (Projection::Index(index), Val::Vector(values)) => values.get(index as usize),
                        _ => None,
                    }
                    .ok_or_else(&invalid_projection)?;
                }
                if is_let && value.is_symbolic() {
                    return Err(ExecError::Type(format!("初态约束需要具体的顶层 let：{reference}"), info));
                }
                uses_concrete_initial_value |= concretized.contains(&name) && value.is_concrete();
                crate::primop_util::smt_value(value, info)
            })?;
            if uses_concrete_initial_value {
                match solver.structural_bool(&assertion) {
                    Some(true) => continue,
                    Some(false) => {
                        solver.assert(Exp::Bool(false));
                        continue;
                    }
                    None => (),
                }
            }
            solver.assert(assertion);
        }
        for constraint in constraints {
            solver.add_event(crate::smt::Event::Assume(constraint.clone()));
        }
        Ok(())
    }

    // A non-modifying way to inspect a register
    pub fn get_last_if_initialized(&self, id: Name) -> Option<&Val<B>> {
        if let Some(reg) = self.map.get(&id) {
            if let Some(val) = reg.read_last_if_initialized() {
                Some(val)
            } else {
                None
            }
        } else {
            None
        }
    }

    pub(crate) fn memo_revision(&self, id: Name) -> Option<u64> {
        self.map.get(&id).and_then(Register::memo_revision)
    }

    pub fn forget_last_reads(&mut self) {
        for reg in cost::make_mut(&mut self.map).values_mut() {
            reg.forget_last_read()
        }
    }

    /// 返回发生历史更新的寄存器，供区域在汇合时交付。
    pub fn synchronize(&mut self) -> Vec<Name> {
        cost::make_mut(&mut self.map)
            .iter_mut()
            .filter_map(|(&name, register)| register.synchronize().then_some(name))
            .collect()
    }

    pub fn synchronize_register(&mut self, id: Name) {
        if let Some(reg) = cost::make_mut(&mut self.map).get_mut(&id) {
            reg.synchronize();
        }
    }

    pub fn contains_key(&self, id: Name) -> bool {
        self.map.contains_key(&id)
    }

    pub fn is_relaxed(&self, id: Name) -> bool {
        self.map.get(&id).expect("register must exist").relaxed
    }

    pub fn has_old_writes(&self, id: Name) -> bool {
        matches!(self.map.get(&id).expect("register must exist").read_old_if_initialized(), Some(writes) if !writes.is_empty())
    }

    pub(crate) fn can_join_conditional_write(&self, id: Name) -> bool {
        !self.is_relaxed(id) && !self.has_old_writes(id)
    }

    pub fn assign(&mut self, id: Name, v: Val<B>, shared_state: &SharedState<'ir, B>) {
        if let Some(reg) = cost::make_mut(&mut self.map).get_mut(&id) {
            reg.write(v)
        } else {
            let symbol = zencode::decode(shared_state.symtab.to_str(id));
            panic!("No relaxed value {} ({:?})", symbol, id)
        }
    }

    pub fn iter<'a>(&'a self) -> Iter<'a, 'ir, B> {
        Iter { iterator: self.map.iter() }
    }
}

impl<B: BV> Default for RegisterBindings<'_, B> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, 'ir, B: BV> Iterator for Iter<'a, 'ir, B> {
    type Item = (&'a Name, &'a Register<'ir, B>);

    fn next(&mut self) -> Option<Self::Item> {
        self.iterator.next()
    }
}

impl<'a, 'ir, B: BV> IntoIterator for &'a RegisterBindings<'ir, B> {
    type Item = (&'a Name, &'a Register<'ir, B>);
    type IntoIter = Iter<'a, 'ir, B>;

    fn into_iter(self) -> Self::IntoIter {
        Iter { iterator: self.map.iter() }
    }
}

impl<B: BV> RegisterBindings<'_, B> {
    pub(crate) fn estimated_bytes(&self, seen: &mut HashSet<usize>) -> usize {
        use crate::executor::stats::memory_stats::{map_bytes, value_heap_bytes};
        if !seen.insert(Arc::as_ptr(&self.map) as usize) {
            return 0;
        }
        map_bytes::<Name, Register<B>>(self.map.capacity())
            + self.map.index_bytes()
            + self
                .map
                .values()
                .map(|reg| match &reg.value {
                    RelaxedVal::Uninit(_) => 0,
                    RelaxedVal::Init { last_write, last_read, old_writes } => {
                        value_heap_bytes(last_write)
                            + last_read.as_ref().map_or(0, value_heap_bytes)
                            + old_writes.capacity() * std::mem::size_of::<Val<B>>()
                            + old_writes.iter().map(value_heap_bytes).sum::<usize>()
                    }
                })
                .sum::<usize>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{smtlib, Config, Context, Event, SmtResult};

    fn constraints(rules: &[&str]) -> Vec<Exp<Loc<String>>> {
        rules.iter().map(|rule| crate::smt_parser::ExpParser::new().parse(rule).unwrap()).collect()
    }

    fn fixture() -> (SharedState<'static, B64>, [Name; 6]) {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let names = ["zr", "zrecord", "zarray", "zflag", "zfield", "zwidth"].map(|name| symtab.intern(name));
        let [r, record, array, flag, field, width] = names;
        let mut shared = SharedState::empty(symtab);
        shared.type_info.structs.insert(record, [(field, Ty::Bool)].into_iter().collect());
        shared.type_info.structs.insert(array, [(field, Ty::Bits(8))].into_iter().collect());
        shared.registers.extend([
            (r, Ty::Bits(8)),
            (record, Ty::Struct(record)),
            (array, Ty::FixedVector(2, Box::new(Ty::Struct(array)))),
            (flag, Ty::Bool),
            (width, Ty::Bits(68)),
        ]);
        (shared, names)
    }

    fn smt_defs<'a>(solver: &'a Solver<B64>) -> Vec<&'a smtlib::Def> {
        solver
            .trace()
            .to_vec()
            .into_iter()
            .filter_map(|event| match event {
                Event::Smt(def, ..) => Some(def),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn register_initial_equalities_concretize_before_other_constraints() {
        let (shared, [r, record, array, flag, field, width]) = fixture();
        let mut regs = RegisterBindings::new();
        for (&name, ty) in &shared.registers {
            regs.insert(name, name == record, UVal::Uninit(ty));
        }
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let info = SourceLoc::unknown();
        regs.apply_constraints(
            &constraints(&[
                "or (not flag) (= ((_ extract 7 4) array[1].field) #xa)",
                "and (= r #x34) (and (= #xab array[1].field) (= record.field true))",
                "= flag true",
                "= width #x90000000000000005",
            ]),
            &Bindings::default(),
            &shared,
            &mut solver,
            info,
        )
        .unwrap();
        assert_eq!(regs.get_last_if_initialized(r), Some(&Val::Bits(B64::new(0x34, 8))));
        let Val::Struct(fields) = regs.get(record, &shared, &mut solver, info).unwrap().unwrap() else { panic!() };
        assert_eq!(fields[&field], Val::Bool(true));
        assert!(!regs.has_old_writes(record));
        let Some(Val::Vector(slots)) = regs.get_last_if_initialized(array) else { panic!() };
        let Val::Struct(fixed) = &slots[1] else { panic!() };
        assert_eq!(fixed[&field], Val::Bits(B64::new(0xab, 8)));
        let Val::Struct(free) = &slots[0] else { panic!() };
        let Val::Symbolic(free) = free[&field] else { panic!() };
        assert_eq!(regs.get_last_if_initialized(flag), Some(&Val::Bool(true)));
        assert_eq!(
            regs.get_last_if_initialized(width),
            Some(&Val::MixedBits(vec![
                BitsSegment::Concrete(B64::new(0x9000_0000_0000_0000, 64)),
                BitsSegment::Concrete(B64::new(5, 4)),
            ])),
        );
        assert!(
            matches!(smt_defs(&solver).as_slice(), [smtlib::Def::DeclareConst(symbol, smtlib::Ty::BitVec(8))] if *symbol == free)
        );
        let mut smt = Vec::new();
        solver.write_smtlib(&mut smt).unwrap();
        let smt = String::from_utf8(smt).unwrap();
        assert!(!smt.contains("(declare-"));
        assert!(!smt.contains("(assert "));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
    }

    #[test]
    fn register_initial_equalities_preserve_conflicts() {
        let (shared, [r, ..]) = fixture();
        let info = SourceLoc::unknown();
        let context = Context::new(Config::new());
        for (initial, rules) in [
            (UVal::Uninit(&shared.registers[&r]), ["= r #x01", "= r #x02", "= r #x02"]),
            (UVal::Init(Val::Bits(B64::new(1, 8))), ["= r #x01", "= r #x02", "= r #x02"]),
            (UVal::Init(Val::Bits(B64::new(1, 8))), ["= r #x02", "= r #x02", "= r #x03"]),
        ] {
            let mut regs = RegisterBindings::new();
            regs.insert(r, false, initial);
            let mut solver = Solver::new(&context);
            regs.apply_constraints(&constraints(&rules), &Bindings::default(), &shared, &mut solver, info).unwrap();
            assert_eq!(regs.get_last_if_initialized(r), Some(&Val::Bits(B64::new(1, 8))));
            assert!(matches!(smt_defs(&solver).as_slice(), [smtlib::Def::Assert(Exp::Bool(false))]));
            assert_eq!(solver.check_candidate_sat(info), Some(SmtResult::Unsat));
        }
    }

    #[test]
    fn register_initial_equalities_reject_incompatible_locations() {
        let (shared, [r, _, array, flag, ..]) = fixture();
        let context = Context::new(Config::new());
        for rule in ["= r #x1", "= flag #b1", "= array[2].field #x00"] {
            let mut regs = RegisterBindings::new();
            for name in [r, array, flag] {
                regs.insert(name, false, UVal::Uninit(&shared.registers[&name]));
            }
            let mut solver = Solver::new(&context);
            let result = regs.apply_constraints(
                &constraints(&[rule]),
                &Bindings::default(),
                &shared,
                &mut solver,
                SourceLoc::unknown(),
            );
            assert!(matches!(result, Err(ExecError::Type(..))));
        }
    }

    #[test]
    fn register_initial_equalities_check_initialized_integer_field_types() {
        let (mut shared, [_, record, _, _, field, _]) = fixture();
        let context = Context::new(Config::new());
        for (declared, value, rule) in [
            (Ty::I128, Val::from_bits_slice(&[false; 68]), "= record.field #x00000000000000000"),
            (Ty::I64, Val::Bits(B64::new(0x2a, 8)), "= record.field #x2a"),
            (Ty::I64, Val::Bits(B64::new(0x2a, 64)), "= record.field #x000000000000002a"),
            (Ty::Bits(64), Val::I64(42), "= record.field #x000000000000002a"),
        ] {
            shared.type_info.structs.get_mut(&record).unwrap().insert(field, declared);
            let mut regs = RegisterBindings::new();
            regs.insert(record, false, UVal::Init(Val::Struct([(field, value)].into_iter().collect())));
            let mut solver = Solver::new(&context);
            let result = regs.apply_constraints(
                &constraints(&[rule]),
                &Bindings::default(),
                &shared,
                &mut solver,
                SourceLoc::unknown(),
            );
            assert!(matches!(
                result,
                Err(ExecError::Type(message, ..))
                    if message == "初态约束的值类型或位宽与 IR 声明不符：record.zfield"
            ));
        }
    }

    #[test]
    fn register_initial_equalities_check_initialized_vector_bounds() {
        let (mut shared, _) = fixture();
        let arr = shared.symtab.intern("zarr");
        let context = Context::new(Config::new());
        let first = Val::Bits(B64::new(0x11, 8));
        let second = Val::Bits(B64::new(0x2a, 8));
        for (declared, values) in [(1, vec![first.clone(), second]), (2, vec![first])] {
            shared.registers.insert(arr, Ty::FixedVector(declared, Box::new(Ty::Bits(8))));
            let mut regs = RegisterBindings::new();
            regs.insert(arr, false, UVal::Init(Val::Vector(values)));
            for rule in ["= arr[1] #x2a", "not (= arr[1] #x2a)"] {
                let mut solver = Solver::new(&context);
                let result = regs.apply_constraints(
                    &constraints(&[rule]),
                    &Bindings::default(),
                    &shared,
                    &mut solver,
                    SourceLoc::unknown(),
                );
                assert!(matches!(
                    result,
                    Err(ExecError::Type(message, ..))
                        if message == "初态约束引用无效字段或向量元素：arr[1]"
                ));
            }
        }
    }

    #[test]
    fn register_initial_equalities_record_assumptions_only_after_validation() {
        let (shared, [r, record, ..]) = fixture();
        let context = Context::new(Config::new());
        for rule in ["= r #x1", "not (= r.field true)"] {
            let mut regs = RegisterBindings::new();
            for name in [r, record] {
                regs.insert(name, false, UVal::Uninit(&shared.registers[&name]));
            }
            let mut solver = Solver::new(&context);
            let result = regs.apply_constraints(
                &constraints(&["= r #x2a", rule]),
                &Bindings::default(),
                &shared,
                &mut solver,
                SourceLoc::unknown(),
            );
            assert!(matches!(result, Err(ExecError::Type(..))));
            assert_eq!(solver.trace().to_vec().iter().filter(|event| matches!(event, Event::Assume(_))).count(), 0);
        }
    }

    #[test]
    fn register_initial_equalities_preserve_integer_values_and_export_format() {
        use crate::fmtval::FmtVal;
        use crate::smt::Model;

        let (mut shared, _) = fixture();
        let signed = shared.symtab.intern("zsigned");
        let wide = shared.symtab.intern("zwide_signed");
        shared.registers.extend([(signed, Ty::I64), (wide, Ty::I128)]);
        let mut regs = RegisterBindings::new();
        for name in [signed, wide] {
            regs.insert(name, false, UVal::Uninit(&shared.registers[&name]));
        }
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let info = SourceLoc::unknown();
        regs.apply_constraints(
            &constraints(&["= signed #xffffffffffffffff", "= wide_signed #x80000000000000000000000000000000"]),
            &Bindings::default(),
            &shared,
            &mut solver,
            info,
        )
        .unwrap();
        assert!(smt_defs(&solver).is_empty());
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        let mut model = Model::new(&solver);
        let value = regs.get_last_if_initialized(signed).unwrap();
        assert_eq!(*value, Val::I64(-1));
        assert_eq!(FmtVal::from_val(value, &mut model).unwrap().to_str(&shared), "64'hffff_ffff_ffff_ffff");
        let value = regs.get_last_if_initialized(wide).unwrap();
        assert_eq!(*value, Val::I128(i128::MIN));
        assert_eq!(
            FmtVal::from_val(value, &mut model).unwrap().to_str(&shared),
            "128'h8000_0000_0000_0000_0000_0000_0000_0000"
        );
    }

    #[test]
    fn register_initial_equalities_keep_prior_symbol_uses_consistent() {
        let (shared, [r, ..]) = fixture();
        let info = SourceLoc::unknown();
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let sym = solver.declare_bitvector(8, info);
        solver.assert_eq(Exp::Var(sym), smtlib::bits64(2, 8));
        let mut regs = RegisterBindings::new();
        regs.insert(r, true, UVal::Init(Val::Symbolic(sym)));
        regs.apply_constraints(&constraints(&["= r #x01"]), &Bindings::default(), &shared, &mut solver, info).unwrap();
        assert_eq!(regs.get_last_if_initialized(r), Some(&Val::Bits(B64::new(1, 8))));
        regs.forget_last_reads();
        assert_eq!(regs.get(r, &shared, &mut solver, info).unwrap(), Some(&Val::Bits(B64::new(1, 8))));
        assert_eq!(solver.check_sat(info), SmtResult::Unsat);
    }

    #[test]
    fn register_initial_equalities_leave_conditional_locations_and_lets_unchanged() {
        let (shared, [r, _, _, flag, ..]) = fixture();
        let mut regs = RegisterBindings::new();
        regs.insert(r, false, UVal::Uninit(&shared.registers[&r]));
        let mut lets = Bindings::default();
        lets.insert(flag, UVal::Init(Val::Bool(true)));
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let info = SourceLoc::unknown();
        regs.apply_constraints(
            &constraints(&[
                "or (= r #x01) (= flag true)",
                "not (= r #x03)",
                "ite flag (= r #x02) (= r #x04)",
                "= flag false",
            ]),
            &lets,
            &shared,
            &mut solver,
            info,
        )
        .unwrap();
        assert!(matches!(regs.get_last_if_initialized(r), Some(Val::Symbolic(_))));
        assert!(matches!(lets.get(&flag), Some(UVal::Init(Val::Bool(true)))));
        assert_eq!(solver.check_sat(info), SmtResult::Unsat);
    }
}
