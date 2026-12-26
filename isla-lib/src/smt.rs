// BSD 2-Clause License
//
// Copyright (c) 2019, 2020 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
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

//! This module defines an interface with the SMT solver, primarily
//! via the [Solver] type. It provides a safe abstraction over the
//! [z3_sys] crate. In addition, all the interaction with the SMT
//! solver is logged as a [Trace] in an SMTLIB-like format, expanded
//! with additional events marking e.g. memory events, the start and
//! end of processor cycles, etc (see the [Event] type). Points in
//! these traces can be snapshotted and shared between threads via the
//! [Checkpoint] type.
//!
//! Z3 timeout wrapper 集中在 `smt::z3_timeout`，本文件只保留调用点。

use ahash;
use libc::c_uint;
use serde::{Deserialize, Serialize};

#[cfg(feature = "smtperf")]
use petgraph::{
    graph::{Graph, NodeIndex},
    visit::Dfs,
    Directed,
};

use z3_sys::*;

mod decl_kind {
    include!(concat!(env!("OUT_DIR"), "/z3_decl_kinds.rs"));
}

use std::time::{Duration, Instant};

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet, VecDeque};
use std::convert::TryInto;
use std::error::Error as StdError;
use std::ffi::{CStr, CString};
use std::fmt;
use std::io::Write;
use std::mem;
use std::path::Path;
use std::ptr;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use crate::bitvector::BV;
use crate::error::{ExecError, SmtError, Z3QueryFailure, Z3Timeout};
use crate::executor::stats::region_progress::{WorkKind, WorkTimer};
use crate::ir::{Loc, Name, StructFields, Symtab, Val};
use crate::source_loc::SourceLoc;
use crate::timeout::SmtOperation;
use crate::zencode;
use crate::{bitvector::b64::B64, ir::SharedState};

/// A newtype wrapper for symbolic variables, which are `u32` under
/// the hood.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Sym {
    pub(crate) id: u32,
}

impl Sym {
    pub fn from_u32(id: u32) -> Self {
        Sym { id }
    }

    pub fn as_u32(self) -> u32 {
        self.id
    }
}

/// 跨 Context 导入符号时使用的确定性 alpha 重命名。
///
/// 区域臂共享入口前缀，独立检查点没有共享符号。
#[derive(Clone, Debug, Default)]
pub struct SymRemap {
    symbols: HashMap<Sym, Sym>,
    independent: bool,
}

impl SymRemap {
    pub fn from_pairs(pairs: impl IntoIterator<Item = (Sym, Sym)>) -> Self {
        let mut symbols = HashMap::new();
        let mut targets = HashSet::new();
        for (from, to) in pairs {
            assert!(symbols.insert(from, to).is_none(), "同一远端符号不得重复重命名");
            assert!(targets.insert(to), "两个远端符号不得映射到同一目标符号");
        }
        Self { symbols, independent: false }
    }

    pub fn for_region_arms<R: Ord, A: Ord>(first_target: Sym, mut arms: Vec<(R, A, Vec<Sym>)>) -> Self {
        arms.sort_by(|(region_a, arm_a, _), (region_b, arm_b, _)| (region_a, arm_a).cmp(&(region_b, arm_b)));
        let mut next = first_target.id;
        let mut pairs = Vec::new();
        for (_, _, symbols) in arms {
            let mut previous: Option<Sym> = None;
            for source in symbols {
                assert!(previous.is_none_or(|prior| prior.id < source.id), "逻辑臂内符号必须按创建次序严格递增");
                previous = Some(source);
                let target = Sym::from_u32(next);
                next = next.checked_add(1).expect("区域臂符号编号溢出");
                pairs.push((source, target));
            }
        }
        Self::from_pairs(pairs)
    }

    /// 仅供同一路径的值替换使用，允许多个合并值选择同一个原值。
    pub(crate) fn for_value_substitution(symbols: HashMap<Sym, Sym>) -> Self {
        Self { symbols, independent: false }
    }

    pub fn get(&self, symbol: Sym) -> Sym {
        match self.symbols.get(&symbol) {
            Some(&target) => target,
            None if self.independent => panic!("独立检查点引用未映射符号 {symbol}"),
            None => symbol,
        }
    }

    pub fn exp(&self, exp: &smtlib::Exp<Sym>) -> smtlib::Exp<Sym> {
        let mut mapped = exp.clone();
        mapped.modify(&mut |term| {
            if let smtlib::Exp::Var(symbol) | smtlib::Exp::App(symbol, _) = term {
                *symbol = self.get(*symbol);
            }
        });
        mapped
    }

    pub fn def(&self, definition: &smtlib::Def) -> smtlib::Def {
        use smtlib::Def;
        match definition {
            Def::DeclareConst(symbol, ty) => Def::DeclareConst(self.get(*symbol), ty.clone()),
            Def::DeclareFun(symbol, args, result) => Def::DeclareFun(self.get(*symbol), args.clone(), result.clone()),
            Def::DefineConst(symbol, exp) => Def::DefineConst(self.get(*symbol), self.exp(exp)),
            Def::DefineEnum(name, members) => Def::DefineEnum(*name, *members),
            Def::Assert(exp) => Def::Assert(self.exp(exp)),
        }
    }

    pub fn event<B: BV>(&self, event: &Event<B>) -> Event<B> {
        use Event::*;
        match event {
            Guarded(guard, event) => Guarded(self.exp(guard), Box::new(self.event(event))),
            Smt(definition, attributes, location) => Smt(self.def(definition), *attributes, *location),
            Fork(id, condition, branch, location) => Fork(*id, self.get(*condition), *branch, *location),
            Merge(id, paths, location) => Merge(*id, *paths, *location),
            Function { name, call } => Function { name: *name, call: *call },
            ScenarioJoinProbe { name, occurrence } => ScenarioJoinProbe { name: *name, occurrence: *occurrence },
            Abstract { name, primitive, args, return_value } => Abstract {
                name: *name,
                primitive: *primitive,
                args: args.iter().map(|value| value.remap_symbols(self)).collect(),
                return_value: return_value.remap_symbols(self),
            },
            ReadReg(name, accessors, value) => ReadReg(*name, accessors.clone(), value.remap_symbols(self)),
            WriteReg(name, accessors, value) => WriteReg(*name, accessors.clone(), value.remap_symbols(self)),
            AssumeReg(name, accessors, value) => AssumeReg(*name, accessors.clone(), value.remap_symbols(self)),
            ReadMem { value, read_kind, address, bytes, tag_value, opts, region } => ReadMem {
                value: value.remap_symbols(self),
                read_kind: read_kind.remap_symbols(self),
                address: address.remap_symbols(self),
                bytes: *bytes,
                tag_value: tag_value.as_ref().map(|value| value.remap_symbols(self)),
                opts: opts.clone(),
                region,
            },
            WriteMem { value, write_kind, address, data, bytes, tag_value, opts, region } => WriteMem {
                value: self.get(*value),
                write_kind: write_kind.remap_symbols(self),
                address: address.remap_symbols(self),
                data: data.remap_symbols(self),
                bytes: *bytes,
                tag_value: tag_value.as_ref().map(|value| value.remap_symbols(self)),
                opts: opts.clone(),
                region,
            },
            MarkReg { regs, mark } => MarkReg { regs: regs.clone(), mark: mark.clone() },
            AddressAnnounce { address } => AddressAnnounce { address: address.remap_symbols(self) },
            Branch { address } => Branch { address: address.remap_symbols(self) },
            Cycle => Cycle,
            Instr(value) => Instr(value.remap_symbols(self)),
            Assume(exp) => Assume(exp.clone()),
            AssumeFun { name, args, return_value } => AssumeFun {
                name: *name,
                args: args.iter().map(|value| value.remap_symbols(self)).collect(),
                return_value: return_value.remap_symbols(self),
            },
            UseFunAssumption { name, args, return_value } => UseFunAssumption {
                name: *name,
                args: args.iter().map(|value| value.remap_symbols(self)).collect(),
                return_value: return_value.remap_symbols(self),
            },
        }
    }
}

impl<B> From<Sym> for Result<Val<B>, ExecError> {
    fn from(sym: Sym) -> Self {
        Ok(Val::Symbolic(sym))
    }
}

impl fmt::Display for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.id)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct EnumId {
    id: Name,
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct EnumMember {
    pub enum_id: EnumId,
    pub member: usize,
}

impl EnumId {
    pub fn to_name(self) -> Name {
        self.id
    }

    /// Note that this function will not allocate a Z3 enumeration, so use with care
    pub fn from_name(id: Name) -> EnumId {
        EnumId { id }
    }

    pub fn first_member(self) -> EnumMember {
        EnumMember { enum_id: self, member: 0 }
    }
}

impl EnumMember {
    /// 从成员序号获取对应的符号表名称
    ///
    /// 返回枚举成员在符号表(symtab/type_info都可以，效果是一样的)中的 `Name`
    ///
    /// # 参数
    /// * `type_info` - 包含枚举类型信息的 `IRTypeInfo`
    ///
    /// # 返回
    /// * `Some(Name)` - 如果找到对应的枚举和成员
    /// * `None` - 如果枚举不存在或成员序号越界
    pub fn to_name<B>(&self, shared_state: &SharedState<B>) -> Name {
        shared_state
            .type_info
            .enums
            .get(&self.enum_id.to_name())
            .and_then(|members| members.get(self.member).copied())
            .unwrap_or_else(|| panic!("Can't find in typeinfo: {:?}", self))
    }

    /// 从符号表名称获取对应的枚举成员
    ///
    /// 返回 `EnumMember`，这是 `to_name` 的反向操作
    ///
    /// # 参数
    /// * `member_name` - 枚举成员在符号表中的 `Name`
    /// * `shared_state` - 包含类型信息的共享状态
    ///
    /// # 返回
    /// * `Some(EnumMember)` - 如果找到对应的枚举成员
    /// * `None` - 如果该名称不是任何枚举的成员
    pub fn from_name<B: BV>(member_name: Name, shared_state: &SharedState<B>) -> Self {
        shared_state
            .type_info
            .enum_members
            .get(&member_name)
            .map(|&(member, _, enum_name)| EnumMember { enum_id: EnumId::from_name(enum_name), member })
            .unwrap_or_else(|| {
                panic!("Can't find '{}' in typeinfo: {:?}", member_name.to_str(&shared_state), member_name)
            })
    }
}

impl fmt::Debug for EnumMember {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        // 尝试从全局 SharedState 获取 Symtab 来解析名称
        if let Some(shared_state) = crate::ir::get_global_shared_state::<u32>() {
            let name = self.to_name(shared_state);
            let name_str: &str = &format!("{}|{}", &self.member, shared_state.symtab.to_str(name));
            // let name_str = zencode::decode(name_str);
            f.debug_struct("EnumMember").field("enum_id", &self.enum_id).field("member", &name_str).finish()
        } else {
            // 如果没有设置全局 SharedState，只显示 enum_id 和 member
            f.debug_struct("EnumMember").field("enum_id", &self.enum_id).field("member", &self.member).finish()
        }
    }
}
mod dump;
mod error_snapshot;
pub(crate) use error_snapshot::event_allocation_bytes;
mod logical_arm;
mod prefix_range;
mod proof_profile;
mod transaction;
mod witness;
mod witness_shadow;
pub(crate) use logical_arm::{LogicalArm, SliceSuffix};
pub(crate) use transaction::EventGuard;
pub use transaction::SolverTransaction;
use transaction::{DeclarationUndoLog, DeclarationUndoOp, SolverSavepoint};
pub use witness::{sample_witness_seed, WitnessPreferenceOutcome, WitnessRandomization};
pub(crate) use witness_shadow::WitnessPool;
mod dependencies;
pub mod smtlib;
mod tactic;
pub use tactic::{Tactic, Z3Backend};
mod dedup;
mod deferred_assertions;
mod managed;
pub use managed::{ManagedContext, ScopeAction, ScopeBudget};
pub(crate) mod memory_reclaim;
pub(crate) use deferred_assertions::DeferredArmAssertions;
#[cfg(test)]
pub(crate) use deferred_assertions::{reset_test_mandatory_query_count, test_mandatory_query_count};
mod finite_domain;
pub(crate) use finite_domain::{FiniteDomain, OperandBounds, ScalarChoice, ScalarLayout, TraceGroundEvaluator};
mod arm_error_proof;
mod arm_error_replay;
pub(crate) use arm_error_replay::ArmErrorReplay;
#[cfg(has_bitwuzla)]
mod bitwuzla;
mod loop_observations;
pub mod no_smt;
mod query;
mod sat;
mod timeout_report;
pub(crate) use query::ArmErrorQueries;
#[cfg(feature = "smt-thread-interrupt")]
pub use timeout_report::configure_smt_timeout_dump;
#[cfg(all(feature = "tracetool", feature = "smt-thread-interrupt"))]
pub(crate) use timeout_report::set_smt_timeout_trace_path;
#[cfg(feature = "smt-thread-interrupt")]
pub(crate) use timeout_report::silent_smt_timeout_enabled;
pub use timeout_report::{SmtTimeoutAction, SmtTimeoutDumpConfig, SMT_TIMEOUT_PANIC_PREFIX};
mod z3_timeout;
pub use z3_timeout::{
    check_interruptible_query, current_interruptible_deadline, with_interruptible_query,
    with_interruptible_query_until, with_interruptible_timeout,
};
mod z3_version;
use dump::{timeout_dump_from_checkpoint, SmtDumpRequest, Z3SymbolNamer};
use smtlib::*;
use z3_timeout::{
    timeout_Z3_model_eval, timeout_Z3_solver_check, timeout_Z3_solver_check_assumptions,
    timeout_error as z3_timeout_error, Z3TimeoutError,
};
use z3_version::MIN_Z3_VERSION;

/// Snapshot of interaction with underlying solver that can be
/// efficiently cloned and shared between threads.
#[derive(Clone, Default)]
pub struct Checkpoint<B> {
    num: usize,
    next_var: u32,
    trace: Arc<Option<Trace<B>>>,
    cycles: i128,
    pub(crate) witnesses: WitnessPool,
}

impl<B> Checkpoint<B> {
    pub fn new() -> Self {
        Checkpoint { num: 0, next_var: 0, trace: Arc::new(None), cycles: 0, witnesses: WitnessPool::default() }
    }

    pub fn trace(&self) -> &Option<Trace<B>> {
        &self.trace
    }
}

impl<B: BV> Checkpoint<B> {
    /// 在保留既有共享前缀 trace 的前提下，O(1) 追加顶层 SMT 断言并清空旧见证缓存。
    pub fn with_extra_assertions(&self, asserts: Vec<Exp<Sym>>) -> Self {
        if asserts.is_empty() {
            return self.clone();
        }
        let memory_events = self.trace.as_ref().as_ref().map_or(0, |t| t.memory_events);
        let head = asserts
            .into_iter()
            .map(|exp| Event::Smt(Def::Assert(exp), DefAttrs::default(), SourceLoc::unknown()))
            .collect();
        Checkpoint {
            num: self.num + 1,
            next_var: self.next_var,
            trace: Arc::new(Some(
                Trace {
                    checkpoints: self.num,
                    head,
                    event_guards: Vec::new(),
                    sealed_head: None,
                    head_prefix: None,
                    projected: None,
                    tail: self.trace.clone(),
                    memory_events,
                }
                .seal(),
            )),
            cycles: self.cycles,
            witnesses: WitnessPool::default(),
        }
    }

    /// 辅助编码仅保留由指令字段和常量定义得到的原路径断言。
    pub fn with_instruction_assertions(&self, instruction: &Val<B>) -> Self {
        fn only_instruction_symbols(exp: &mut Exp<Sym>, pure_symbols: &HashSet<Sym>) -> bool {
            let mut pure = true;
            exp.modify(&mut |part| match part {
                Exp::Var(sym) if !pure_symbols.contains(sym) => pure = false,
                Exp::App(_, _) => pure = false,
                _ => (),
            });
            pure
        }

        let inputs = instruction.symbolic_variables();
        let mut pure_symbols = HashSet::new();
        let mut events = Vec::new();
        let mut event_guards = Vec::new();
        let mut memory_events = 0;
        if let Some(trace) = self.trace.as_ref().as_ref() {
            let events_with_guards: Vec<_> = trace.events_with_guard_nodes_rev().collect();
            for (event, guard) in events_with_guards.into_iter().rev() {
                let mut event = event.clone();
                let keep = match &mut event {
                    Event::Smt(Def::DeclareConst(sym, _), _, _) => {
                        if inputs.contains(sym) {
                            pure_symbols.insert(*sym);
                        }
                        true
                    }
                    Event::Smt(Def::DefineConst(sym, exp), _, _) => {
                        pure_symbols.remove(sym);
                        if only_instruction_symbols(exp, &pure_symbols) {
                            pure_symbols.insert(*sym);
                        }
                        true
                    }
                    Event::Smt(Def::Assert(exp), _, _) => only_instruction_symbols(exp, &pure_symbols),
                    _ => true,
                };
                if keep {
                    if let Some(guard) = guard {
                        event_guards.push((events.len(), guard.clone()));
                    }
                    memory_events += usize::from(event.is_memory_read_or_write());
                    events.push(event);
                }
            }
        }
        Checkpoint {
            num: 1,
            next_var: self.next_var,
            trace: Arc::new(Some(
                Trace {
                    checkpoints: 0,
                    head: events,
                    event_guards,
                    sealed_head: None,
                    head_prefix: None,
                    projected: None,
                    tail: Arc::new(None),
                    memory_events,
                }
                .seal(),
            )),
            cycles: 0,
            witnesses: WitnessPool::default(),
        }
    }

    /// 将新增约束及输出投影到共同基点的符号，供不同编码分支比较。
    /// 编码若引入新的自由符号，则没有可直接在基点重放的公式。
    pub fn project_smt_suffix(&self, base: &Self, output: Exp<Sym>) -> Option<(Exp<Sym>, Exp<Sym>)> {
        self.project_suffix(base, output, false)
    }

    /// 被前缀延后读取的字段必须来自可独立取值的基点符号。
    pub fn unconstrained_encoding_symbols(
        &self,
        mut inputs: std::collections::HashSet<Sym>,
    ) -> std::collections::HashSet<Sym> {
        let mut needed = HashSet::default();
        let mut aliased = HashSet::default();
        let mut free = std::collections::HashSet::new();
        if let Some(trace) = self.trace() {
            for (event, guard) in trace.events_with_guard_nodes_rev() {
                if let Some(guard) = guard {
                    guard.collect_variables(&mut needed);
                }
                match event {
                    Event::Smt(Def::Assert(exp), ..) => exp.collect_variables(&mut needed),
                    Event::Smt(Def::DefineConst(symbol, exp), ..) => {
                        inputs.remove(symbol);
                        // 入口可从其他绑定读取定义值。其依赖字段不能单独推迟，传递别名也必经过这里。
                        exp.collect_variables(&mut aliased);
                        if needed.remove(symbol) {
                            exp.collect_variables(&mut needed);
                        }
                    }
                    Event::Smt(Def::DeclareConst(symbol, Ty::Bool | Ty::Enum(_) | Ty::BitVec(_)), ..) => {
                        if inputs.remove(symbol) && !needed.contains(symbol) && !aliased.contains(symbol) {
                            free.insert(*symbol);
                        }
                    }
                    _ => (),
                }
                if inputs.is_empty() {
                    break;
                }
            }
        }
        free
    }

    /// 访存及周期事件影响后续事件编号与计时，编码前缀包含这类事件时不能投影。
    pub fn project_encoding_guard(&self, base: &Self) -> Option<Exp<Sym>> {
        if self.cycles != base.cycles {
            return None;
        }
        let (guard, _) = self.project_suffix(base, Exp::Bool(true), true)?;
        let mut required: std::collections::HashMap<_, usize> = std::collections::HashMap::new();
        for part in guard.subexpressions() {
            if let Exp::Enum(member) = part {
                let max = required.entry(member.enum_id.to_name()).or_default();
                *max = (*max).max(member.member);
            }
        }
        if !required.is_empty() {
            let trace = base.trace().as_ref()?;
            for event in trace.events_rev() {
                if let Event::Smt(Def::DefineEnum(name, size), ..) = event {
                    if required.get(name).is_some_and(|member| member < size) {
                        required.remove(name);
                    }
                    if required.is_empty() {
                        break;
                    }
                }
            }
        }
        required.is_empty().then_some(guard)
    }

    fn project_suffix(&self, base: &Self, output: Exp<Sym>, encoding: bool) -> Option<(Exp<Sym>, Exp<Sym>)> {
        assert!(self.num >= base.num, "候选检查点早于投影基点");
        let mut definitions = std::collections::HashMap::new();
        let mut assertions = Vec::new();
        let mut assigned = HashSet::<Sym, ahash::RandomState>::default();
        let mut cursor = &self.trace;
        for _ in base.num..self.num {
            let segment = cursor.as_ref().as_ref().expect("候选 checkpoint 缺少共同基点祖先");
            for event in segment.head_events() {
                // 投影不能改写基点符号，也不能跨越编码内的同编号重绑。
                if encoding
                    && event.defines().is_some_and(|symbol| symbol.as_u32() < base.next_var || !assigned.insert(symbol))
                {
                    return None;
                }
                match event {
                    Event::Smt(Def::DefineConst(sym, exp), ..) => {
                        definitions.insert(*sym, exp);
                    }
                    Event::Smt(Def::Assert(exp), ..) => assertions.push(exp),
                    _ if encoding && (event.is_memory_read_or_write() || event.is_cycle()) => return None,
                    _ => (),
                }
            }
            cursor = &segment.tail;
        }
        let guard = assertions.into_iter().rev().fold(Exp::Bool(true), |guard, assertion| {
            Exp::And(Box::new(assertion.clone_expand(&definitions)), Box::new(guard))
        });
        let output = output.clone_expand(&definitions);
        let is_projected = |exp: &Exp<Sym>| {
            let mut valid = true;
            exp.clone().modify(&mut |part| match part {
                Exp::Var(sym) | Exp::App(sym, _) if sym.as_u32() >= base.next_var => valid = false,
                _ => (),
            });
            valid
        };
        (is_projected(&guard) && is_projected(&output)).then_some((guard.eval(), output))
    }

    /// 共用执行产生的符号必须排在每个原编码检查点的符号之后。
    pub fn reserve_shared_suffix(&mut self, originals: &mut [Self]) {
        self.next_var = originals.iter().map(|point| point.next_var).max().unwrap().max(self.next_var);
        for point in originals {
            point.next_var = self.next_var;
        }
    }

    /// 把一条已验证的入口约束加到共享检查点，保留公共迹与符号声明。
    pub fn with_assertion(&self, assertion: Exp<Sym>, info: SourceLoc) -> Self {
        let mut trace = Trace::new();
        trace.checkpoints = self.num;
        trace.set_tail(self.trace.clone());
        trace.push_event(Event::Smt(Def::Assert(assertion), DefAttrs::default(), info));
        let mut point = trace.checkpoint(self.next_var);
        point.cycles = self.cycles;
        point.witnesses = self.witnesses.clone();
        point
    }

    /// 将辅助 checkpoint 从 base 开始新增的事件接到完整执行 checkpoint。
    pub fn with_suffix_from(&self, base: &Self, candidate: &Self) -> Self {
        candidate.append_suffix_to(base, std::slice::from_ref(self)).next().unwrap()
    }

    /// 从同一边界切出执行后缀，并将共享期间新增的位向量标记带回各原编码。
    pub(crate) fn append_suffix_to<'a>(
        &'a self,
        base: &'a Self,
        originals: &'a [Self],
    ) -> impl Iterator<Item = Self> + 'a {
        assert!(self.next_var >= base.next_var, "候选符号编号回退");
        assert!(self.num >= base.num, "候选 checkpoint 早于辅助基点");
        let mut suffix = Vec::with_capacity(self.num - base.num);
        let mut cursor = &self.trace;
        for _ in base.num..self.num {
            let segment = cursor.as_ref().as_ref().expect("候选 checkpoint 缺少辅助基点祖先");
            suffix.push(segment);
            cursor = &segment.tail;
        }
        // 写时复制保留段编号和事件顺序。只检查确实被复制的前缀段。
        let mut before = &base.trace;
        let mut bitvector_marks = Vec::new();
        while !Arc::ptr_eq(cursor, before) {
            let old = before.as_ref().as_ref().expect("候选与辅助基点必须共享迹祖先");
            let new = cursor.as_ref().as_ref().expect("候选与辅助基点必须具有相同前缀深度");
            for (old_event, new_event) in old.head_events().zip(new.head_events()) {
                if let (Event::Smt(_, old_attrs, _), Event::Smt(_, new_attrs, _)) = (old_event, new_event) {
                    if !old_attrs.is_sail_bitvector() && new_attrs.is_sail_bitvector() {
                        let symbol = new_event.defines().expect("位向量标记必须属于符号定义");
                        assert_eq!(old_event.defines(), Some(symbol), "改写属性须保留原符号定义");
                        bitvector_marks.push(symbol);
                    }
                }
            }
            before = &old.tail;
            cursor = &new.tail;
        }
        originals.iter().map(move |original| {
            assert_eq!(original.next_var, base.next_var, "执行与辅助基点的符号编号不一致");
            let mut trace = original.trace.clone();
            for &symbol in &bitvector_marks {
                Arc::make_mut(&mut trace).as_mut().expect("原检查点缺少符号定义").mark_bitvector(symbol);
            }
            let mut num = original.num;
            for segment in suffix.iter().rev() {
                // 已封存的段只复制链接，事件、守卫和投影继续共享。
                let mut segment = (*segment).clone();
                segment.checkpoints = num;
                segment.set_tail(trace);
                trace = Arc::new(Some(segment));
                num += 1;
            }
            Checkpoint { num, next_var: self.next_var, trace, cycles: self.cycles, witnesses: self.witnesses.clone() }
        })
    }
}

/// For the concurrency models, register accesses must be logged at a
/// subfield level granularity (e.g. for PSTATE in ARM ASL), which is
/// what the Accessor type is for.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub enum Accessor {
    Field(Name),
}

impl Accessor {
    pub fn to_string(&self, symtab: &Symtab) -> String {
        match self {
            Accessor::Field(name) => format!("(_ field |{}|)", zencode::decode(symtab.to_str(*name))),
        }
    }

    pub fn pretty(&self, buf: &mut dyn Write, symtab: &Symtab) -> Result<(), Box<dyn StdError>> {
        match self {
            Accessor::Field(name) => write!(buf, ".{}", zencode::decode(symtab.to_str(*name)))?,
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
pub struct ReadOpts {
    pub is_exclusive: bool,
    pub is_ifetch: bool,
}

impl ReadOpts {
    pub fn ifetch() -> Self {
        ReadOpts { is_exclusive: false, is_ifetch: true }
    }

    pub fn exclusive() -> Self {
        ReadOpts { is_exclusive: true, is_ifetch: false }
    }
}

#[derive(Clone, Debug, Default)]
pub struct WriteOpts {
    is_exclusive: bool,
}

impl WriteOpts {
    pub fn exclusive() -> Self {
        WriteOpts { is_exclusive: true }
    }

    pub fn is_exclusive(&self) -> bool {
        self.is_exclusive
    }
}

#[derive(Copy, Clone, Default)]
pub struct DefAttrs {
    attrs: u8,
}

impl fmt::Debug for DefAttrs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // DAG 导出沿用路径缓存可持久化的属性，不包括执行器内部的汇合来源。
        f.debug_struct("DefAttrs")
            .field("attrs", &(self.attrs & !(24 | Self::DEFERRED_PREFIX | Self::SAIL_ASSERTION)))
            .finish()
    }
}

impl DefAttrs {
    const DEFERRED_PREFIX: u8 = 64;
    const SAIL_ASSERTION: u8 = 128;

    fn is_sail_assertion(self) -> bool {
        self.attrs & Self::SAIL_ASSERTION != 0
    }

    /// An 'uninteresting' definition in the trace is one that is
    /// entirely determined by some other construct. For example, the
    /// `read_register_from_vector` construct constructs SMT to pick
    /// the required register value, but this SMT is always generated
    /// in the same way from information encoded in the `Abstract`
    /// trace element. This is used for presentation, as such elements
    /// can be hidden to give a more concise view of the trace.
    pub fn uninteresting() -> Self {
        DefAttrs { attrs: 1 }
    }

    /// 标记 Sail 位向量，区分同样编码为 BV128 的有符号整数。
    fn sail_bitvector(self) -> Self {
        DefAttrs { attrs: self.attrs | 2 }
    }

    fn is_sail_bitvector(self) -> bool {
        self.attrs & 2 != 0
    }

    fn join_choice(self) -> Self {
        Self { attrs: self.attrs | 8 }
    }

    fn is_join_choice(self) -> bool {
        self.attrs & 8 != 0
    }

    fn is_guard_abbreviation(self) -> bool {
        self.attrs & 16 != 0
    }

    fn is_value_abbreviation(self) -> bool {
        self.attrs & 32 != 0
    }

    fn is_abbreviation(self) -> bool {
        self.is_guard_abbreviation() || self.is_value_abbreviation()
    }

    /// 只供延后义务认证使用的定义。
    #[cfg(test)]
    fn deferred_obligation(self) -> Self {
        DefAttrs { attrs: self.attrs | 4 }
    }

    #[cfg(test)]
    pub(crate) fn is_deferred_obligation(self) -> bool {
        self.attrs & 4 != 0
    }

    fn deferred_prefix(self) -> Self {
        Self { attrs: self.attrs | Self::DEFERRED_PREFIX }
    }

    fn is_deferred_prefix(self) -> bool {
        self.attrs & Self::DEFERRED_PREFIX != 0
    }

    pub fn is_uninteresting(self) -> bool {
        self.attrs & 1 > 0
    }
}

fn abbreviation_parts(exp: &Exp<Sym>) -> (Sym, &Exp<Sym>) {
    if let Exp::Eq(left, right) = exp {
        if let Exp::Var(symbol) = **left {
            return (symbol, right);
        }
    }
    unreachable!("缩写必须用独立符号和等式表示")
}

enum EventInput<'a, 'ctx, B> {
    Recorded(&'a Event<B>),
    ArmEntry(arm_replay::ReplayEvent<'a, B>, &'a mut join_selection::EntrySelectorIndex<'ctx>),
}

#[derive(Clone, Debug)]
pub enum Event<B> {
    /// 文本执行迹在整理时随事件携带守卫，求解器主迹使用独立的守卫索引。
    Guarded(Exp<Sym>, Box<Event<B>>),
    Smt(Def, DefAttrs, SourceLoc),
    /// Fork ID, assertion, branch number, source location
    Fork(u64, Sym, u32, SourceLoc),
    /// Fork group ID, number of merged paths, source location
    Merge(u32, usize, SourceLoc),
    /// Used to delimit function calls and returns in the trace
    Function {
        name: Name,
        /// True for call, false for return
        call: bool,
    },
    Abstract {
        name: Name,
        primitive: bool,
        args: Vec<Val<B>>,
        return_value: Val<B>,
    },
    ReadReg(Name, Vec<Accessor>, Val<B>),
    WriteReg(Name, Vec<Accessor>, Val<B>),
    /// 一次 property 探针调用。后续分叉共享同一次调用的标识。
    ScenarioJoinProbe {
        name: Name,
        occurrence: usize,
    },
    AssumeReg(Name, Vec<Accessor>, Val<B>),
    ReadMem {
        value: Val<B>,
        read_kind: Val<B>,
        address: Val<B>,
        bytes: u32,
        tag_value: Option<Val<B>>,
        opts: ReadOpts,
        region: &'static str,
    },
    WriteMem {
        value: Sym,
        write_kind: Val<B>,
        address: Val<B>,
        data: Val<B>,
        bytes: u32,
        tag_value: Option<Val<B>>,
        opts: WriteOpts,
        region: &'static str,
    },
    MarkReg {
        regs: Vec<Name>,
        mark: String,
    },
    AddressAnnounce {
        address: Val<B>,
    },
    Branch {
        address: Val<B>,
    },
    Cycle,
    Instr(Val<B>),
    Assume(Exp<Loc<String>>),
    AssumeFun {
        name: Name,
        args: Vec<Val<B>>,
        return_value: Val<B>,
    },
    UseFunAssumption {
        name: Name,
        args: Vec<Val<B>>,
        return_value: Val<B>,
    },
}

/// 远端区域臂交付的一个事务后缀事件。读取投影序号不属于 `Event` 本身，
/// 因而必须与事件一同移交，不能在 A 侧按到达顺序重新猜测。
#[derive(Clone, Debug)]
pub(crate) struct ArmSuffixEvent<B> {
    pub(crate) guard: Option<Arc<EventGuard>>,
    pub(crate) event: Arc<Event<B>>,
    pub(crate) register_read_occurrence: Option<usize>,
    pub(crate) cycle: bool,
}

impl<B> Event<B> {
    pub fn is_memory_read_or_write(&self) -> bool {
        matches!(self, Event::ReadMem { .. } | Event::WriteMem { .. })
    }
}

impl<B: BV> Event<B> {
    fn defines_const(&self, sym: Sym) -> bool {
        matches!(self, Event::Smt(Def::DefineConst(v, _) | Def::DeclareConst(v, _), _, _) if *v == sym)
    }

    pub fn defines(&self) -> Option<Sym> {
        match self {
            Event::Smt(Def::DeclareConst(v, _), _, _) => Some(*v),
            Event::Smt(Def::DeclareFun(v, _, _), _, _) => Some(*v),
            Event::Smt(Def::DefineConst(v, _), _, _) => Some(*v),
            _ => None,
        }
    }

    pub fn collect_memory_symbolic_variables(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        match self {
            Event::ReadMem { value, read_kind, address, tag_value, .. } => {
                value.collect_symbolic_variables(vars);
                read_kind.collect_symbolic_variables(vars);
                address.collect_symbolic_variables(vars);
                if let Some(tag_value) = tag_value {
                    tag_value.collect_symbolic_variables(vars)
                }
            }
            Event::WriteMem { value, write_kind, address, data, tag_value, .. } => {
                vars.insert(*value);
                write_kind.collect_symbolic_variables(vars);
                address.collect_symbolic_variables(vars);
                data.collect_symbolic_variables(vars);
                if let Some(tag_value) = tag_value {
                    tag_value.collect_symbolic_variables(vars)
                }
            }
            _ => (),
        }
    }

    pub fn is_smt(&self) -> bool {
        matches!(self, Event::Smt(..))
    }

    pub fn is_function(&self) -> bool {
        matches!(self, Event::Function { .. })
    }

    pub fn is_reg(&self) -> bool {
        matches!(self, Event::ReadReg(..) | Event::WriteReg(..) | Event::MarkReg { .. })
    }

    pub fn is_write_reg(&self) -> bool {
        matches!(self, Event::WriteReg(..))
    }

    pub fn is_read_reg(&self) -> bool {
        matches!(self, Event::ReadReg(..))
    }

    pub fn is_read_reg_of(&self, name: Name) -> bool {
        if let Event::ReadReg(reg, _, _) = self {
            *reg == name
        } else {
            false
        }
    }

    pub fn is_write_reg_of(&self, name: Name) -> bool {
        if let Event::WriteReg(reg, _, _) = self {
            *reg == name
        } else {
            false
        }
    }

    pub fn reg_value(&self) -> Option<&Val<B>> {
        match self {
            Event::ReadReg(_, _, value) => Some(value),
            Event::WriteReg(_, _, value) => Some(value),
            _ => None,
        }
    }

    pub fn is_cycle(&self) -> bool {
        matches!(self, Event::Cycle)
    }

    pub fn is_instr(&self) -> bool {
        matches!(self, Event::Instr(_))
    }

    pub fn is_address_announce(&self) -> bool {
        matches!(self, Event::AddressAnnounce { .. })
    }

    pub fn is_branch(&self) -> bool {
        matches!(self, Event::Branch { .. })
    }
    pub fn is_fork(&self) -> bool {
        matches!(self, Event::Fork(_, _, _, _))
    }

    pub fn is_merge(&self) -> bool {
        matches!(self, Event::Merge(_, _, _))
    }

    pub fn is_named_abstract_event(&self, names: &HashSet<Name>) -> bool {
        matches!(self, Event::Abstract { name, .. } if names.contains(name))
    }

    pub fn is_memory_read(&self) -> bool {
        matches!(self, Event::ReadMem { .. })
    }

    pub fn is_memory_write(&self) -> bool {
        matches!(self, Event::WriteMem { .. })
    }

    fn has_trace_guard(&self) -> bool {
        !matches!(self, Event::Smt(..) | Event::Fork(..) | Event::Merge(..))
    }

    pub fn is_exclusive(&self) -> bool {
        match self {
            Event::ReadMem { opts, .. } => opts.is_exclusive,
            Event::WriteMem { opts, .. } => opts.is_exclusive,
            _ => false,
        }
    }

    pub fn is_ifetch(&self) -> bool {
        match self {
            Event::ReadMem { opts, .. } => opts.is_ifetch,
            _ => false,
        }
    }

    pub fn is_abstract(&self) -> bool {
        matches!(self, Event::Abstract { .. })
    }

    pub fn in_region(&self, region_name: &str) -> bool {
        match self {
            Event::ReadMem { region, .. } => *region == region_name,
            Event::WriteMem { region, .. } => *region == region_name,
            _ => false,
        }
    }
}

/// turn a (Read|Write)Reg event
/// into a human-readable string like
/// "ESR_EL1.ISS"
pub fn register_name_string<B>(ev: &Event<B>, symtab: &Symtab) -> Option<String> {
    let pair = match ev {
        Event::WriteReg(name, accessors, _) => Some((name, accessors)),
        Event::ReadReg(name, accessors, _) => Some((name, accessors)),
        _ => None,
    };

    match pair {
        Some((name, accessors)) => {
            let regnamestr = zencode::decode(symtab.to_str(*name));
            let fieldnames: Vec<String> =
                accessors.iter().map(|Accessor::Field(n)| zencode::decode(symtab.to_str(*n))).collect();
            let fieldstr = fieldnames.join(".");

            if !fieldnames.is_empty() {
                Some(format!("{}.{}", regnamestr, fieldstr))
            } else {
                Some(regnamestr)
            }
        }
        None => None,
    }
}

pub type EvPath<B> = Vec<Event<B>>;

/// Abstractly represents a sequence of events in such a way that
/// checkpoints can be created and shared.
#[derive(Clone, Debug)]
pub struct Trace<B> {
    checkpoints: usize,
    head: Vec<Event<B>>,
    // 按本段局部事件的位置排序，包含投影内事件的位置。
    event_guards: Vec<(usize, Arc<EventGuard>)>,
    // 封存时迁移局部事件和守卫，保留投影与共享前缀的原有边界。
    sealed_head: Option<Arc<TraceHead<B>>>,
    // 同一逻辑段可由根事务共享的已发布事件和本叶事件组成。
    head_prefix: Option<Arc<TraceHead<B>>>,
    projected: Option<Arc<error_snapshot::Segment<B>>>,
    tail: Arc<Option<Trace<B>>>,
    // 含共享前缀、投影、本地事件和整条尾链的访存事件总数。
    memory_events: usize,
}

impl<B> Drop for Trace<B> {
    fn drop(&mut self) {
        if self.tail.is_none() {
            return;
        }
        // 同一轮释放共用一个空尾。共享节点由最后释放引用的一方接着拆除。
        let empty_tail = Arc::new(None);
        let mut tail = mem::replace(&mut self.tail, empty_tail.clone());
        while let Some(Some(mut segment)) = Arc::into_inner(tail) {
            tail = mem::replace(&mut segment.tail, empty_tail.clone());
        }
    }
}

#[derive(Debug)]
pub(crate) struct TraceHead<B> {
    pub(crate) events: Vec<Event<B>>,
    pub(crate) event_guards: Vec<(usize, Arc<EventGuard>)>,
    memory_events: usize,
    memory_events_before_arm: usize,
    replay_cache: OnceLock<arm_replay::TraceHeadReplayCache>,
}

impl<B: Clone> Clone for TraceHead<B> {
    fn clone(&self) -> Self {
        Self {
            events: self.events.clone(),
            event_guards: self.event_guards.clone(),
            memory_events: self.memory_events,
            memory_events_before_arm: self.memory_events_before_arm,
            replay_cache: OnceLock::new(),
        }
    }
}

impl<B> Trace<B> {
    fn unsealed_head_memory_events(&self) -> usize {
        self.memory_events
            - self.tail.as_ref().as_ref().map_or(0, |tail| tail.memory_events)
            - self.head_prefix.as_ref().map_or(0, |prefix| prefix.memory_events)
            - self.projected.as_ref().map_or(0, |segment| segment.memory_events)
            - self.sealed_head.as_ref().map_or(0, |head| head.memory_events)
    }

    fn set_tail(&mut self, tail: Arc<Option<Trace<B>>>) {
        self.memory_events -= self.tail.as_ref().as_ref().map_or(0, |tail| tail.memory_events);
        self.memory_events += tail.as_ref().as_ref().map_or(0, |tail| tail.memory_events);
        self.tail = tail;
    }

    fn set_projected(&mut self, projected: Option<Arc<error_snapshot::Segment<B>>>) {
        self.memory_events -= self.projected.as_ref().map_or(0, |segment| segment.memory_events);
        self.memory_events += projected.as_ref().map_or(0, |segment| segment.memory_events);
        self.projected = projected;
    }

    fn push_event(&mut self, event: Event<B>) {
        self.memory_events += usize::from(event.is_memory_read_or_write());
        self.head.push(event);
    }

    fn head_slice(&self) -> &[Event<B>] {
        self.sealed_head.as_ref().map_or(&self.head, |head| &head.events)
    }

    fn local_events(&self) -> impl DoubleEndedIterator<Item = &Event<B>> {
        self.projected.iter().flat_map(|s| s.iter()).chain(self.head_slice())
    }

    fn local_len(&self) -> usize {
        self.projected.as_ref().map_or(0, |s| s.len) + self.head_slice().len()
    }

    fn head_events(&self) -> impl DoubleEndedIterator<Item = &Event<B>> {
        self.head_prefix.as_ref().into_iter().flat_map(|prefix| &prefix.events).chain(self.local_events())
    }

    fn head_event<'a>(
        &'a self,
        mut index: usize,
        projected_blocks: &std::cell::OnceCell<Vec<&'a error_snapshot::Segment<B>>>,
    ) -> &'a Event<B> {
        if let Some(prefix) = &self.head_prefix {
            if index < prefix.events.len() {
                return &prefix.events[index];
            }
            index -= prefix.events.len();
        }
        if let Some(s) = &self.projected {
            if index < s.len {
                return s.event(index, projected_blocks);
            }
            index -= s.len;
        }
        &self.head_slice()[index]
    }

    fn seal(mut self) -> Self {
        self.seal_head();
        self
    }

    fn seal_head(&mut self) {
        if !self.head.is_empty() || !self.event_guards.is_empty() {
            self.sealed_head = Some(Arc::new(TraceHead {
                memory_events: self.unsealed_head_memory_events(),
                events: mem::take(&mut self.head),
                event_guards: mem::take(&mut self.event_guards),
                memory_events_before_arm: 0,
                replay_cache: OnceLock::new(),
            }));
        }
    }
}

impl<B: BV> Trace<B> {
    fn mark_bitvector(&mut self, sym: Sym) {
        let mut trace = self;
        let defines_sym = |event: &Event<B>| event.defines_const(sym);
        loop {
            if let Some(index) = trace.head_slice().iter().rposition(defines_sym) {
                let head = match &mut trace.sealed_head {
                    Some(head) => &mut Arc::make_mut(head).events,
                    None => &mut trace.head,
                };
                let Event::Smt(_, attrs, _) = &mut head[index] else { unreachable!() };
                *attrs = attrs.sail_bitvector();
                break;
            }
            if trace.projected.iter().flat_map(|s| s.iter()).any(defines_sym) {
                // 回放后的属性改写只作用于这条迹；其余错误叶仍持有冻结段。
                let projected = trace.projected.take().unwrap();
                let mut head: Vec<_> = projected.iter().cloned().collect();
                let Event::Smt(_, attrs, _) = head.iter_mut().rev().find(|e| defines_sym(e)).unwrap() else {
                    unreachable!()
                };
                *attrs = attrs.sail_bitvector();
                let events = match &mut trace.sealed_head {
                    Some(head) => {
                        let head = Arc::make_mut(head);
                        head.replay_cache.take();
                        head.memory_events += projected.memory_events;
                        &mut head.events
                    }
                    None => &mut trace.head,
                };
                head.append(events);
                *events = head;
                trace.seal_head();
                break;
            }
            if let Some(prefix) = &mut trace.head_prefix {
                if let Some(index) = prefix.events.iter().rposition(defines_sym) {
                    let Event::Smt(_, attrs, _) = &mut Arc::make_mut(prefix).events[index] else { unreachable!() };
                    *attrs = attrs.sail_bitvector();
                    break;
                }
            }
            trace = Arc::make_mut(&mut trace.tail).as_mut().expect("已定义符号必须存在于轨迹中");
        }
    }

    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Trace {
            checkpoints: 0,
            head: Vec::new(),
            event_guards: Vec::new(),
            sealed_head: None,
            head_prefix: None,
            projected: None,
            tail: Arc::new(None),
            memory_events: 0,
        }
    }

    pub fn checkpoint(&mut self, next_var: u32) -> Checkpoint<B> {
        let tail = Arc::new(Some(
            Trace {
                checkpoints: self.checkpoints,
                head: mem::take(&mut self.head),
                event_guards: mem::take(&mut self.event_guards),
                sealed_head: self.sealed_head.take(),
                head_prefix: self.head_prefix.take(),
                projected: self.projected.take(),
                tail: self.tail.clone(),
                memory_events: self.memory_events,
            }
            .seal(),
        ));
        self.checkpoints += 1;
        self.tail = tail.clone();
        Checkpoint { num: self.checkpoints, trace: tail, next_var, cycles: 0, witnesses: WitnessPool::default() }
    }

    pub(crate) fn events_rev(&self) -> impl Iterator<Item = &Event<B>> {
        std::iter::successors(Some(self), |trace| trace.tail.as_ref().as_ref())
            .flat_map(|trace| trace.head_events().rev())
    }

    pub(super) fn memory_events_count(&self) -> usize {
        #[cfg(debug_assertions)]
        debug_assert_eq!(self.memory_events, self.events_rev().filter(|e| e.is_memory_read_or_write()).count());
        self.memory_events
    }

    fn record_event_guards<'a>(
        &mut self,
        offset: usize,
        events: impl Iterator<Item = (Option<&'a Arc<EventGuard>>, &'a Event<B>)>,
    ) where
        B: 'a,
    {
        self.event_guards.extend(events.enumerate().filter_map(|(index, (guard, event))| {
            if event.has_trace_guard() {
                guard.map(|guard| (offset + index, guard.clone()))
            } else {
                None
            }
        }));
    }

    /// 返回逆时间顺序的主迹及已记录的事件条件。
    pub fn events_with_guards_rev(&self) -> impl Iterator<Item = (&Event<B>, Option<&Exp<Sym>>)> {
        self.events_with_guard_nodes_rev().map(|(event, guard)| (event, guard.map(|guard| guard.expression())))
    }

    pub(crate) fn events_with_guard_nodes_rev(&self) -> impl Iterator<Item = (&Event<B>, Option<&Arc<EventGuard>>)> {
        fn guarded_rev<'a, B: 'a>(
            len: usize,
            events: impl DoubleEndedIterator<Item = &'a Event<B>> + 'a,
            guards: &'a [(usize, Arc<EventGuard>)],
        ) -> impl Iterator<Item = (&'a Event<B>, Option<&'a Arc<EventGuard>>)> {
            let mut guards = guards.iter().rev().peekable();
            (0..len).rev().zip(events.rev()).map(move |(index, event)| {
                let guard = if guards.peek().is_some_and(|(position, _)| *position == index) {
                    guards.next().map(|(_, guard)| guard)
                } else {
                    None
                };
                (event, guard)
            })
        }

        std::iter::successors(Some(self), |trace| trace.tail.as_ref().as_ref()).flat_map(|trace| {
            guarded_rev(trace.local_len(), trace.local_events(), trace.local_event_guards()).chain(
                trace
                    .head_prefix
                    .as_ref()
                    .into_iter()
                    .flat_map(|prefix| guarded_rev(prefix.events.len(), prefix.events.iter(), &prefix.event_guards)),
            )
        })
    }

    pub(crate) fn local_event_guards(&self) -> &[(usize, Arc<EventGuard>)] {
        self.sealed_head.as_ref().map_or(&self.event_guards, |head| &head.event_guards)
    }

    pub fn to_vec(&self) -> Vec<&Event<B>> {
        self.events_rev().collect()
    }

    /// 时间顺序的检查点段长度，包含空段和共享头部事件。
    pub fn segment_event_counts(&self) -> Vec<usize> {
        let mut counts = std::iter::successors(Some(self), |trace| trace.tail.as_ref().as_ref())
            .map(|trace| trace.local_len() + trace.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len()))
            .collect::<Vec<_>>();
        counts.reverse();
        counts
    }
}

static SCENARIO_JOIN_PROBES: OnceLock<HashSet<Name>> = OnceLock::new();
static SCENARIO_JOIN_PROBE_ID: AtomicUsize = AtomicUsize::new(0);

/// property 在启动 worker 前指定需要观测的 Sail 函数。
pub fn enable_scenario_join_probes(probes: HashSet<Name>) {
    assert!(SCENARIO_JOIN_PROBES.set(probes).is_ok(), "场景汇合探针只能设置一次");
}

pub use crate::config::path_merge::SolverOptions;

static SOLVER_OPTIONS: OnceLock<SolverOptions> = OnceLock::new();

impl SolverOptions {
    pub(crate) fn current() -> Self {
        let options = SOLVER_OPTIONS.get().copied().unwrap_or_default();
        #[cfg(test)]
        let options = test_queries::solver_options().unwrap_or(options);
        options
    }
}

/// CLI 在启动 worker 前设置；单测通过 Config 独立设置，避免全局交叉影响。
pub fn configure_solver_options(options: SolverOptions) {
    assert_eq!(*SOLVER_OPTIONS.get_or_init(|| options), options, "求解选项不能在运行中改变");
}

/// Z3 配置及执行选项；释放时清理 Z3 配置句柄。
pub struct Config {
    pub solver_options: SolverOptions,
    pub(crate) validation: bool,
    z3_cfg: Z3_config,
    native_params: Vec<(String, String)>,
    rlimit: Option<u32>,
    native_timeout: Option<Duration>,
    proof: bool,
    unsat_core: bool,
}

// Z3 的全局参数读取共用一个返回缓冲区。
static Z3_GLOBAL_CONFIG_LOCK: Mutex<()> = Mutex::new(());

/// 调用方须持有 Z3_GLOBAL_CONFIG_LOCK。
unsafe fn z3_global_bool(name: &CStr) -> bool {
    let mut value = ptr::null();
    assert!(Z3_global_param_get(name.as_ptr(), &mut value), "Z3 缺少全局参数 {name:?}");
    CStr::from_ptr(value) == c"true"
}

fn z3_global_uint(name: &CStr) -> u32 {
    let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
    let mut value = ptr::null();
    unsafe {
        assert!(Z3_global_param_get(name.as_ptr(), &mut value), "Z3 缺少全局参数 {name:?}");
        CStr::from_ptr(value).to_str().unwrap().parse().expect("Z3 全局参数必须是无符号整数")
    }
}

fn z3_global_timeout_ms() -> u32 {
    let milliseconds = z3_global_uint(c"timeout");
    // Z3 用 0 或 u32::MAX 表示无限时。
    if milliseconds == 0 {
        u32::MAX
    } else {
        milliseconds
    }
}

impl Config {
    pub fn new() -> Self {
        let solver_options = SolverOptions::current();
        let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
        unsafe {
            Config {
                z3_cfg: Z3_mk_config(),
                native_params: Vec::new(),
                solver_options,
                validation: false,
                rlimit: None,
                native_timeout: None,
                proof: z3_global_bool(c"proof"),
                unsat_core: z3_global_bool(c"unsat_core"),
            }
        }
    }
}

impl Drop for Config {
    fn drop(&mut self) {
        unsafe { Z3_del_config(self.z3_cfg) }
    }
}

impl Default for Config {
    fn default() -> Self {
        Self::new()
    }
}

impl Config {
    /// 随机见证与独立认证使用缺省求解选项，同时继承进程的内存策略。
    pub fn for_sample(require_independent_smt: bool) -> Self {
        let mut config = Self::new();
        if require_independent_smt {
            config.solver_options = SolverOptions { memory: config.solver_options.memory, ..SolverOptions::default() };
        }
        config
    }

    pub fn for_model() -> Self {
        let mut config = Self::new();
        config.set_param_value("model", "true");
        config
    }

    pub fn set_param_value(&mut self, id: &str, value: &str) {
        match id {
            _ if id.eq_ignore_ascii_case("rlimit") => {
                self.rlimit = value.parse::<u32>().ok().filter(|limit| *limit != 0)
            }
            _ if id.eq_ignore_ascii_case("timeout") => {
                self.native_timeout = value
                    .parse::<u32>()
                    .ok()
                    .filter(|limit| *limit != 0 && *limit != u32::MAX)
                    .map(|limit| Duration::from_millis(u64::from(limit)))
            }
            _ if id.eq_ignore_ascii_case("proof") => {
                if let Ok(enabled) = value.parse::<bool>() {
                    self.proof = enabled;
                }
            }
            _ if id.eq_ignore_ascii_case("unsat_core") || id.eq_ignore_ascii_case("unsat-core") => {
                // 与 Z3 上下文配置一致，启用不可满足核后不能在同一配置中关闭。
                self.unsat_core |= value == "true";
            }
            _ => (),
        }
        self.native_params.push((id.to_owned(), value.to_owned()));
        let id = CString::new(id).unwrap();
        let value = CString::new(value).unwrap();
        unsafe { Z3_set_param_value(self.z3_cfg, id.as_ptr(), value.as_ptr()) }
    }
}

fn fresh_random_seed() -> u32 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|duration| duration.subsec_nanos())
        .unwrap_or(1)
}

// 自定义全局改写参数可能限制单次化简。此时走原生路径。
static CUSTOM_Z3_GLOBAL_PARAMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn global_set_param_value(id: &str, value: &str) {
    let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
    CUSTOM_Z3_GLOBAL_PARAMS.store(true, std::sync::atomic::Ordering::Release);
    let id = CString::new(id).unwrap();
    let value = CString::new(value).unwrap();
    unsafe { Z3_global_param_set(id.as_ptr(), value.as_ptr()) }
}

/// Context is a wrapper around `Z3_context`.
pub struct Context {
    config: Rc<Config>,
    peak_bytes: Option<Cell<u64>>,
    z3_ctx: Z3_context,
    enum_cache: RefCell<HashMap<EnumSortKey, Enum>>,
    join_selectors: RefCell<HashMap<Z3_ast, usize>>,
    arm_entry_generation: Cell<usize>,
    structural_bools: RefCell<no_smt::StructuralBoolCache>,
    choice_folds: RefCell<rewrite::choice::ChoiceFolds>,
    small_simplifications: RefCell<rewrite::SmallSimplifications>,
    sat_decl_kind_check: std::cell::OnceCell<()>,
    lowered_terms: RefCell<rewrite::narrow::LoweredTerms>,
}

#[cfg(test)]
thread_local! {
    pub(crate) static TEST_CONTEXT_LIFETIMES: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

fn z3_version_supported(version: (c_uint, c_uint, c_uint, c_uint)) -> bool {
    version >= MIN_Z3_VERSION
}

unsafe fn z3_call_canceled(ctx: Z3_context, code: ErrorCode) -> bool {
    code == ErrorCode::Exception
        && CStr::from_ptr(Z3_get_error_msg(ctx, code)) == c"canceled"
        && (crate::executor::program_control::stopping() || z3_timeout::watchdog_canceled(ctx))
}

// 预期的取消交回原生调用边界，由它注销登记并清理 Context。
unsafe extern "C" fn z3_error_handler(ctx: Z3_context, code: ErrorCode) {
    if z3_call_canceled(ctx, code) {
        return;
    }
    let message = CStr::from_ptr(Z3_get_error_msg(ctx, code));
    println!("Error: {}", message.to_string_lossy());
    std::process::exit(1);
}

impl Context {
    pub fn new(config: Config) -> Self {
        Self::from_config(Rc::new(config))
    }

    fn from_config(config: Rc<Config>) -> Self {
        #[cfg(test)]
        TEST_CONTEXT_LIFETIMES.set((TEST_CONTEXT_LIFETIMES.get().0 + 1, TEST_CONTEXT_LIFETIMES.get().1));
        static VERSION_CHECK: std::sync::Once = std::sync::Once::new();
        VERSION_CHECK.call_once(|| {
            let (mut major, mut minor, mut build, mut revision) = (0, 0, 0, 0);
            unsafe { Z3_get_version(&mut major, &mut minor, &mut build, &mut revision) };
            let (min_major, min_minor, min_build, min_revision) = MIN_Z3_VERSION;
            assert!(z3_version_supported((major, minor, build, revision)),
                "运行时 Z3 版本 {major}.{minor}.{build}.{revision} 低于最低版本 {min_major}.{min_minor}.{min_build}.{min_revision}");
        });
        unsafe {
            // Z3 从原生配置复制上下文参数，多个独立 Context 可以沿用同一份配置。
            let z3_ctx = Z3_mk_context_rc(config.z3_cfg);
            Z3_set_error_handler(z3_ctx, Some(z3_error_handler));
            Context {
                config,
                peak_bytes: None,
                z3_ctx,
                enum_cache: RefCell::new(HashMap::new()),
                join_selectors: RefCell::default(),
                arm_entry_generation: Cell::new(0),
                structural_bools: RefCell::default(),
                choice_folds: RefCell::default(),
                small_simplifications: RefCell::default(),
                sat_decl_kind_check: std::cell::OnceCell::new(),
                lowered_terms: RefCell::default(),
            }
        }
    }

    fn has_unbounded_rewriting(&self) -> bool {
        self.config.rlimit.is_none()
            && self.config.native_timeout.is_none()
            && !CUSTOM_Z3_GLOBAL_PARAMS.load(std::sync::atomic::Ordering::Acquire)
    }

    fn error(&self) -> ExecError {
        unsafe {
            let code = Z3_get_error_code(self.z3_ctx);
            let msg = Z3_get_error_msg(self.z3_ctx, code);
            let str: String = CStr::from_ptr(msg).to_string_lossy().to_string();
            ExecError::Z3Error(str)
        }
    }
}

impl Drop for Context {
    fn drop(&mut self) {
        let native_bytes = memory_reclaim::estimated_bytes().max(self.peak_bytes.as_ref().map_or(0, Cell::get));
        for (_, enumeration) in self.enum_cache.get_mut().drain() {
            enumeration.dec_refs(self.z3_ctx);
        }
        self.structural_bools.get_mut().clear(self.z3_ctx);
        self.choice_folds.get_mut().clear(self.z3_ctx);
        self.small_simplifications.get_mut().clear(self.z3_ctx);
        self.lowered_terms.get_mut().clear(self.z3_ctx);
        unsafe { Z3_del_context(self.z3_ctx) }
        memory_reclaim::trim_process_heap(self.config.solver_options.memory, native_bytes, "smt::Context::drop");
        #[cfg(test)]
        TEST_CONTEXT_LIFETIMES.set((TEST_CONTEXT_LIFETIMES.get().0, TEST_CONTEXT_LIFETIMES.get().1 + 1));
    }
}

#[derive(PartialEq, Eq, Hash)]
enum EnumSortKey {
    Int(i32),
    String(String),
}

#[derive(Clone)]
struct Enum {
    sort: Z3_sort,
    consts: Vec<Z3_func_decl>,
    testers: Vec<Z3_func_decl>,
}

impl Enum {
    fn inc_refs(&self, ctx: Z3_context) {
        unsafe {
            for i in 0..self.consts.len() {
                Z3_inc_ref(ctx, Z3_func_decl_to_ast(ctx, self.consts[i]));
                Z3_inc_ref(ctx, Z3_func_decl_to_ast(ctx, self.testers[i]));
            }
            Z3_inc_ref(ctx, Z3_sort_to_ast(ctx, self.sort));
        }
    }

    fn dec_refs(&self, ctx: Z3_context) {
        unsafe {
            for i in 0..self.consts.len() {
                Z3_dec_ref(ctx, Z3_func_decl_to_ast(ctx, self.consts[i]));
                Z3_dec_ref(ctx, Z3_func_decl_to_ast(ctx, self.testers[i]));
            }
            Z3_dec_ref(ctx, Z3_sort_to_ast(ctx, self.sort));
        }
    }
}

struct Enums<'ctx> {
    enums: HashMap<Name, Enum, ahash::RandomState>,
    ctx: &'ctx Context,
}

impl<'ctx> Enums<'ctx> {
    fn new(ctx: &'ctx Context) -> Self {
        Enums { enums: HashMap::default(), ctx }
    }

    fn add_enum(&mut self, name: Name, members: &[Sym], symbol_namer: &Z3SymbolNamer) {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let size = members.len();
            assert!(size > 0, "枚举类型至少需要一个成员");

            let z3_name = symbol_namer.enum_sort(self.ctx, name);
            let cache_key = match Z3_get_symbol_kind(ctx, z3_name) {
                SymbolKind::Int => EnumSortKey::Int(Z3_get_symbol_int(ctx, z3_name)),
                SymbolKind::String => {
                    EnumSortKey::String(CStr::from_ptr(Z3_get_symbol_string(ctx, z3_name)).to_str().unwrap().to_owned())
                }
            };
            if let Some(enumeration) = self.ctx.enum_cache.borrow().get(&cache_key) {
                assert_eq!(enumeration.consts.len(), size, "枚举类型的成员数量冲突");
                let enumeration = enumeration.clone();
                enumeration.inc_refs(ctx);
                self.enums.insert(name, enumeration);
                return;
            }
            let members: Vec<Z3_symbol> = members
                .iter()
                .enumerate()
                .map(|(member, symbol)| symbol_namer.enum_member(self.ctx, name, member, *symbol))
                .collect();

            let mut consts = mem::ManuallyDrop::new(Vec::with_capacity(size));
            let mut testers = mem::ManuallyDrop::new(Vec::with_capacity(size));

            let sort = Z3_mk_enumeration_sort(
                ctx,
                z3_name,
                size as c_uint,
                members.as_ptr(),
                consts.as_mut_ptr(),
                testers.as_mut_ptr(),
            );

            let consts = Vec::from_raw_parts(consts.as_mut_ptr(), size, size);
            let testers = Vec::from_raw_parts(testers.as_mut_ptr(), size, size);

            let enumeration = Enum { sort, consts, testers };
            enumeration.inc_refs(ctx);
            self.ctx.enum_cache.borrow_mut().insert(cache_key, enumeration.clone());
            enumeration.inc_refs(ctx);
            self.enums.insert(name, enumeration);
        }
    }
}

impl Drop for Enums<'_> {
    fn drop(&mut self) {
        let ctx = self.ctx.z3_ctx;
        for (_, e) in self.enums.drain() {
            e.dec_refs(ctx);
        }
    }
}

struct Sort<'ctx> {
    z3_sort: Z3_sort,
    ctx: &'ctx Context,
}

impl<'ctx> Sort<'ctx> {
    fn float(ctx: &'ctx Context, ebits: u32, sbits: u32) -> Self {
        assert!(ebits > 1 && sbits > 2);

        unsafe {
            let z3_sort = Z3_mk_fpa_sort(ctx.z3_ctx, ebits, sbits);
            Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
            Sort { z3_sort, ctx }
        }
    }

    fn bitvec(ctx: &'ctx Context, sz: u32) -> Self {
        unsafe {
            let z3_sort = Z3_mk_bv_sort(ctx.z3_ctx, sz);
            Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
            Sort { z3_sort, ctx }
        }
    }

    fn new(ctx: &'ctx Context, enums: &Enums<'ctx>, ty: &Ty) -> Self {
        unsafe {
            match ty {
                Ty::Bool => {
                    let z3_sort = Z3_mk_bool_sort(ctx.z3_ctx);
                    Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
                    Sort { z3_sort, ctx }
                }
                Ty::BitVec(sz) => Self::bitvec(ctx, *sz),
                Ty::Enum(e) => {
                    let z3_sort = enums.enums[&e.id].sort;
                    Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
                    Sort { z3_sort, ctx }
                }
                Ty::Array(dom, codom) => {
                    let dom_s = Self::new(ctx, enums, dom);
                    let codom_s = Self::new(ctx, enums, codom);
                    let z3_sort = Z3_mk_array_sort(ctx.z3_ctx, dom_s.z3_sort, codom_s.z3_sort);
                    Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
                    Sort { z3_sort, ctx }
                }
                Ty::Float(ebits, sbits) => Self::float(ctx, *ebits, *sbits),
                Ty::RoundingMode => {
                    let z3_sort = Z3_mk_fpa_rounding_mode_sort(ctx.z3_ctx);
                    Z3_inc_ref(ctx.z3_ctx, Z3_sort_to_ast(ctx.z3_ctx, z3_sort));
                    Sort { z3_sort, ctx }
                }
            }
        }
    }
}

#[cfg(test)]
thread_local! {
    static TEST_SORT_DROPS: Cell<(Z3_sort, usize)> = const { Cell::new((ptr::null_mut(), 0)) };
}

impl Drop for Sort<'_> {
    fn drop(&mut self) {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            Z3_dec_ref(ctx, Z3_sort_to_ast(ctx, self.z3_sort));
            #[cfg(test)]
            {
                let (sort, count) = TEST_SORT_DROPS.get();
                if self.z3_sort == sort {
                    TEST_SORT_DROPS.set((sort, count + 1));
                }
            }
        }
    }
}

struct FuncDecl<'ctx> {
    z3_func_decl: Z3_func_decl,
    ctx: &'ctx Context,
}

impl<'ctx> FuncDecl<'ctx> {
    fn new(
        ctx: &'ctx Context,
        v: Sym,
        enums: &Enums<'ctx>,
        arg_tys: &[Ty],
        ty: &Ty,
        symbol_namer: &Z3SymbolNamer,
    ) -> Self {
        unsafe {
            let name = symbol_namer.symbol(ctx, v);
            let arg_sorts: Vec<Sort> = arg_tys.iter().map(|ty| Sort::new(ctx, enums, ty)).collect();
            let arg_z3_sorts: Vec<Z3_sort> = arg_sorts.iter().map(|s| s.z3_sort).collect();
            let args: u32 = arg_sorts.len() as u32;
            let z3_func_decl =
                Z3_mk_func_decl(ctx.z3_ctx, name, args, arg_z3_sorts.as_ptr(), Sort::new(ctx, enums, ty).z3_sort);
            Z3_inc_ref(ctx.z3_ctx, Z3_func_decl_to_ast(ctx.z3_ctx, z3_func_decl));
            FuncDecl { z3_func_decl, ctx }
        }
    }
}

impl Clone for FuncDecl<'_> {
    fn clone(&self) -> Self {
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, Z3_func_decl_to_ast(self.ctx.z3_ctx, self.z3_func_decl)) };
        Self { z3_func_decl: self.z3_func_decl, ctx: self.ctx }
    }
}

impl Drop for FuncDecl<'_> {
    fn drop(&mut self) {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            Z3_dec_ref(ctx, Z3_func_decl_to_ast(ctx, self.z3_func_decl))
        }
    }
}

struct Ast<'ctx> {
    z3_ast: Z3_ast,
    ctx: &'ctx Context,
}

impl Clone for Ast<'_> {
    fn clone(&self) -> Self {
        unsafe {
            let z3_ast = self.z3_ast;
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }
}

macro_rules! z3_nullary_op {
    ($i:ident, $ctx:ident) => {
        unsafe {
            let z3_ast = $i($ctx.z3_ctx);
            Z3_inc_ref($ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: $ctx }
        }
    };
}

macro_rules! z3_unary_op {
    ($i:ident, $arg:ident) => {
        unsafe {
            let z3_ast = $i($arg.ctx.z3_ctx, $arg.z3_ast);
            Z3_inc_ref($arg.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: $arg.ctx }
        }
    };
}

macro_rules! z3_binary_op {
    ($i:ident, $lhs:ident, $rhs:ident) => {
        unsafe {
            let z3_ast = $i($lhs.ctx.z3_ctx, $lhs.z3_ast, $rhs.z3_ast);
            Z3_inc_ref($lhs.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: $lhs.ctx }
        }
    };
}

macro_rules! z3_float_binary_op {
    ($i:ident, $rm:ident, $lhs:ident, $rhs:ident) => {
        unsafe {
            let z3_ast = $i($lhs.ctx.z3_ctx, $rm.z3_ast, $lhs.z3_ast, $rhs.z3_ast);
            Z3_inc_ref($lhs.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: $rm.ctx }
        }
    };
}

mod arithmetic;
mod arm_replay;
pub(crate) mod call_memo;
mod const_binding;
mod decl_table;
mod join_selection;
mod loop_exit;
pub(crate) use arm_replay::{ArmEntry, ArmReplay};
use const_binding::ConstBinding;
use decl_table::DeclTable;
pub(crate) use join_selection::BranchSelection;
pub(crate) use loop_exit::LoopExitSlice;
pub mod rewrite;
#[cfg(test)]
mod rewrite_tests;

/// 为非默认 tactic 构造化简参数。调用方持有一个原生引用。
unsafe fn bv_simplify_params(z3: Z3_context) -> Z3_params {
    let params = Z3_mk_params(z3);
    Z3_params_inc_ref(z3, params);
    for name in [b"push_ite_bv\0".as_slice(), b"bv_le_extra\0", b"bv_sort_ac\0"] {
        let symbol = Z3_mk_string_symbol(z3, name.as_ptr().cast());
        Z3_params_set_bool(z3, params, symbol, true);
    }
    params
}

thread_local! {
    pub(crate) static AST_SIMPLIFY_CALLS: Cell<usize> = const { Cell::new(0) };
}

impl<'ctx> Ast<'ctx> {
    /// 位向量排序的位宽；非位向量返回 None。
    pub(crate) fn bv_width(&self) -> Option<u32> {
        unsafe {
            let sort = Z3_get_sort(self.ctx.z3_ctx, self.z3_ast);
            (Z3_get_sort_kind(self.ctx.z3_ctx, sort) == SortKind::BV)
                .then(|| Z3_get_bv_sort_size(self.ctx.z3_ctx, sort))
        }
    }

    fn simplify(&mut self) -> bool {
        self.simplify_with_verified_fixpoint()
    }

    // false 表示当前探索已停止。只有完整结果才能替换输入。
    fn simplify_native(&mut self) -> bool {
        AST_SIMPLIFY_CALLS.set(AST_SIMPLIFY_CALLS.get() + 1);
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Simplify);
        let _ = &cost_scope;
        unsafe {
            let z3 = self.ctx.z3_ctx;
            let default = SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default);
            let result = if default {
                z3_timeout::program_call(z3, || Z3_simplify(z3, self.z3_ast))
            } else {
                let z3_params = bv_simplify_params(z3);
                let result = z3_timeout::program_call(z3, || Z3_simplify_ex(z3, self.z3_ast, z3_params));
                Z3_params_dec_ref(z3, z3_params);
                result
            };
            let Some(ast) = result else { return false };
            assert!(!ast.is_null(), "Z3 化简未完成：{:?}", self.ctx.error());
            Z3_inc_ref(z3, ast);
            Z3_dec_ref(z3, self.z3_ast);
            self.z3_ast = ast;
            true
        }
    }

    fn mk_constant(fd: &FuncDecl<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_app(fd.ctx.z3_ctx, fd.z3_func_decl, 0, ptr::null());
            Z3_inc_ref(fd.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: fd.ctx }
        }
    }

    fn mk_app(fd: &FuncDecl<'ctx>, args: impl Iterator<Item = Z3_ast>) -> Self {
        unsafe {
            let z3_args: Vec<Z3_ast> = args.collect();
            let len = z3_args.len() as u32;
            let z3_ast = Z3_mk_app(fd.ctx.z3_ctx, fd.z3_func_decl, len, z3_args.as_ptr());
            Z3_inc_ref(fd.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: fd.ctx }
        }
    }

    fn mk_enum_member(enums: &Enums<'ctx>, enum_id: EnumId, member: usize) -> Self {
        unsafe {
            let func_decl = enums.enums[&enum_id.id].consts[member];
            let z3_ast = Z3_mk_app(enums.ctx.z3_ctx, func_decl, 0, ptr::null());
            Z3_inc_ref(enums.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: enums.ctx }
        }
    }

    fn mk_bv_u64(ctx: &'ctx Context, sz: u32, bits: u64) -> Self {
        unsafe {
            let sort = Sort::bitvec(ctx, sz);
            let z3_ast = Z3_mk_unsigned_int64(ctx.z3_ctx, bits, sort.z3_sort);
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_bv(ctx: &'ctx Context, sz: u32, bits: &[bool]) -> Self {
        unsafe {
            let z3_ast = Z3_mk_bv_numeral(ctx.z3_ctx, sz, bits.as_ptr());
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_fpa_nan(ctx: &'ctx Context, ebits: u32, sbits: u32) -> Self {
        unsafe {
            let sort = Sort::float(ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_nan(ctx.z3_ctx, sort.z3_sort);
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_fpa_zero(ctx: &'ctx Context, ebits: u32, sbits: u32, negative: bool) -> Self {
        unsafe {
            let sort = Sort::float(ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_zero(ctx.z3_ctx, sort.z3_sort, negative);
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_fpa_inf(ctx: &'ctx Context, ebits: u32, sbits: u32, negative: bool) -> Self {
        unsafe {
            let sort = Sort::float(ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_inf(ctx.z3_ctx, sort.z3_sort, negative);
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_bool(ctx: &'ctx Context, b: bool) -> Self {
        unsafe {
            let z3_ast = if b { Z3_mk_true(ctx.z3_ctx) } else { Z3_mk_false(ctx.z3_ctx) };
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn mk_fpa_round_to_integral(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_round_to_integral, self, rhs)
    }

    fn mk_fpa_round_nearest_ties_to_even(ctx: &'ctx Context) -> Self {
        z3_nullary_op!(Z3_mk_fpa_round_nearest_ties_to_even, ctx)
    }

    fn mk_fpa_round_nearest_ties_to_away(ctx: &'ctx Context) -> Self {
        z3_nullary_op!(Z3_mk_fpa_round_nearest_ties_to_away, ctx)
    }

    fn mk_fpa_round_toward_positive(ctx: &'ctx Context) -> Self {
        z3_nullary_op!(Z3_mk_fpa_round_toward_positive, ctx)
    }

    fn mk_fpa_round_toward_negative(ctx: &'ctx Context) -> Self {
        z3_nullary_op!(Z3_mk_fpa_round_toward_negative, ctx)
    }

    fn mk_fpa_round_toward_zero(ctx: &'ctx Context) -> Self {
        z3_nullary_op!(Z3_mk_fpa_round_toward_zero, ctx)
    }

    fn mk_not(&self) -> Self {
        if self.rewrite_kind(decl_kind::NOT) {
            return self.rewrite_args().pop().unwrap();
        }
        z3_unary_op!(Z3_mk_not, self)
    }

    fn mk_eq(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_eq, self, rhs)
    }

    fn mk_and(&self, rhs: &Ast<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_and(self.ctx.z3_ctx, 2, &[self.z3_ast, rhs.z3_ast] as *const Z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_or(&self, rhs: &Ast<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_or(self.ctx.z3_ctx, 2, &[self.z3_ast, rhs.z3_ast] as *const Z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn extract(&self, hi: u32, lo: u32) -> Self {
        unsafe {
            let z3_ast = Z3_mk_extract(self.ctx.z3_ctx, hi, lo, self.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn zero_extend(&self, i: u32) -> Self {
        unsafe {
            let z3_ast = Z3_mk_zero_ext(self.ctx.z3_ctx, i, self.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn sign_extend(&self, i: u32) -> Self {
        unsafe {
            let z3_ast = Z3_mk_sign_ext(self.ctx.z3_ctx, i, self.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn ite(&self, true_exp: &Ast<'ctx>, false_exp: &Ast<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_ite(self.ctx.z3_ctx, self.z3_ast, true_exp.z3_ast, false_exp.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_bvnot(&self) -> Self {
        z3_unary_op!(Z3_mk_bvnot, self)
    }

    fn mk_bvand(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvand, self, rhs)
    }

    fn mk_bvor(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvor, self, rhs)
    }

    fn mk_bvxor(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvxor, self, rhs)
    }

    fn mk_bvnand(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvnand, self, rhs)
    }

    fn mk_bvnor(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvnor, self, rhs)
    }

    fn mk_bvxnor(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvxnor, self, rhs)
    }

    fn mk_bvneg(&self) -> Self {
        z3_unary_op!(Z3_mk_bvneg, self)
    }

    fn mk_bvadd(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvadd, self, rhs)
    }

    fn mk_bvsub(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvsub, self, rhs)
    }

    fn mk_bvult(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvult, self, rhs)
    }

    fn mk_bvslt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvslt, self, rhs)
    }

    fn mk_bvule(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvule, self, rhs)
    }

    fn mk_bvsle(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvsle, self, rhs)
    }

    fn mk_bvuge(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvuge, self, rhs)
    }

    fn mk_bvsge(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvsge, self, rhs)
    }

    fn mk_bvugt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvugt, self, rhs)
    }

    fn mk_bvsgt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvsgt, self, rhs)
    }

    fn mk_bvshl(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvshl, self, rhs)
    }

    fn mk_bvlshr(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvlshr, self, rhs)
    }

    fn mk_bvashr(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_bvashr, self, rhs)
    }

    fn mk_concat(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_concat, self, rhs)
    }

    fn mk_select(&self, index: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_select, self, index)
    }

    fn mk_fpa_abs(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_abs, self)
    }

    fn mk_fpa_neg(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_neg, self)
    }

    fn mk_fpa_add(&self, lhs: &Ast<'ctx>, rhs: &Ast<'ctx>) -> Self {
        z3_float_binary_op!(Z3_mk_fpa_add, self, lhs, rhs)
    }

    fn mk_fpa_div(&self, lhs: &Ast<'ctx>, rhs: &Ast<'ctx>) -> Self {
        z3_float_binary_op!(Z3_mk_fpa_div, self, lhs, rhs)
    }

    fn mk_fpa_eq(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_eq, self, rhs)
    }

    fn mk_fpa_fma(&self, t1: &Ast<'ctx>, t2: &Ast<'ctx>, t3: &Ast<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_fpa_fma(self.ctx.z3_ctx, self.z3_ast, t1.z3_ast, t2.z3_ast, t3.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_geq(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_geq, self, rhs)
    }

    fn mk_fpa_gt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_gt, self, rhs)
    }

    fn mk_fpa_leq(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_leq, self, rhs)
    }

    fn mk_fpa_lt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_lt, self, rhs)
    }

    fn mk_fpa_rem(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_rem, self, rhs)
    }

    fn mk_fpa_max(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_max, self, rhs)
    }

    fn mk_fpa_min(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_min, self, rhs)
    }

    fn mk_fpa_mul(&self, lhs: &Ast<'ctx>, rhs: &Ast<'ctx>) -> Self {
        z3_float_binary_op!(Z3_mk_fpa_mul, self, lhs, rhs)
    }

    fn mk_fpa_sqrt(&self, rhs: &Ast<'ctx>) -> Self {
        z3_binary_op!(Z3_mk_fpa_sqrt, self, rhs)
    }

    fn mk_fpa_sub(&self, lhs: &Ast<'ctx>, rhs: &Ast<'ctx>) -> Self {
        z3_float_binary_op!(Z3_mk_fpa_sub, self, lhs, rhs)
    }

    fn mk_fpa_is_normal(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_normal, self)
    }

    fn mk_fpa_is_subnormal(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_subnormal, self)
    }

    fn mk_fpa_is_zero(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_zero, self)
    }

    fn mk_fpa_is_infinite(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_infinite, self)
    }

    fn mk_fpa_is_nan_raw(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_nan, self)
    }

    fn mk_fpa_is_nan(&self) -> Self {
        unsafe {
            // 只匹配内建浮点除法，同名未解释函数不参与改写。
            let Some((app, decl_kind::FPA_DIV)) = rewrite::application(self.ctx.z3_ctx, self.z3_ast) else {
                return self.mk_fpa_is_nan_raw();
            };
            let left = self.rewrite_child(app, 1);
            let right = self.rewrite_child(app, 2);
            // 对所有精度和舍入模式，NaN 仅来自 NaN 输入、0/0 或无穷/无穷。
            let left_nan = left.mk_fpa_is_nan_raw();
            let right_nan = right.mk_fpa_is_nan_raw();
            let both_zero = left.mk_fpa_is_zero().mk_and(&right.mk_fpa_is_zero());
            let both_infinite = left.mk_fpa_is_infinite().mk_and(&right.mk_fpa_is_infinite());
            left_nan.mk_or(&right_nan).mk_or(&both_zero).mk_or(&both_infinite)
        }
    }

    fn mk_fpa_is_negative(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_negative, self)
    }

    fn mk_fpa_is_positive(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_is_positive, self)
    }

    fn mk_fpa_to_fp_bv(&self, ebits: u32, sbits: u32) -> Self {
        unsafe {
            let sort = Sort::float(self.ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_to_fp_bv(self.ctx.z3_ctx, self.z3_ast, sort.z3_sort);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_to_ieee_bv(&self) -> Self {
        z3_unary_op!(Z3_mk_fpa_to_ieee_bv, self)
    }

    fn mk_fpa_to_fp_float(&self, exp: &Ast<'ctx>, ebits: u32, sbits: u32) -> Self {
        unsafe {
            let sort = Sort::float(self.ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_to_fp_float(self.ctx.z3_ctx, self.z3_ast, exp.z3_ast, sort.z3_sort);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_to_fp_signed(&self, exp: &Ast<'ctx>, ebits: u32, sbits: u32) -> Self {
        unsafe {
            let sort = Sort::float(self.ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_to_fp_signed(self.ctx.z3_ctx, self.z3_ast, exp.z3_ast, sort.z3_sort);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_to_fp_unsigned(&self, exp: &Ast<'ctx>, ebits: u32, sbits: u32) -> Self {
        unsafe {
            let sort = Sort::float(self.ctx, ebits, sbits);
            let z3_ast = Z3_mk_fpa_to_fp_unsigned(self.ctx.z3_ctx, self.z3_ast, exp.z3_ast, sort.z3_sort);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_to_sbv(&self, exp: &Ast<'ctx>, sz: u32) -> Self {
        unsafe {
            let z3_ast = Z3_mk_fpa_to_sbv(self.ctx.z3_ctx, self.z3_ast, exp.z3_ast, sz);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_fpa_to_ubv(&self, exp: &Ast<'ctx>, sz: u32) -> Self {
        unsafe {
            let z3_ast = Z3_mk_fpa_to_ubv(self.ctx.z3_ctx, self.z3_ast, exp.z3_ast, sz);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_store(&self, index: &Ast<'ctx>, val: &Ast<'ctx>) -> Self {
        unsafe {
            let z3_ast = Z3_mk_store(self.ctx.z3_ctx, self.z3_ast, index.z3_ast, val.z3_ast);
            Z3_inc_ref(self.ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx: self.ctx }
        }
    }

    fn mk_distinct(ctx: &'ctx Context, args: impl Iterator<Item = Z3_ast>) -> Self {
        unsafe {
            let z3_args: Vec<Z3_ast> = args.collect();
            let len = z3_args.len() as u32;
            let z3_ast = Z3_mk_distinct(ctx.z3_ctx, len, z3_args.as_ptr());
            Z3_inc_ref(ctx.z3_ctx, z3_ast);
            Ast { z3_ast, ctx }
        }
    }

    fn get_bool_value(&self) -> Option<bool> {
        unsafe {
            match Z3_get_bool_value(self.ctx.z3_ctx, self.z3_ast) {
                Z3_L_TRUE => Some(true),
                Z3_L_FALSE => Some(false),
                _ => None,
            }
        }
    }

    fn get_numeral_u64(&self) -> Result<u64, ExecError> {
        let mut v: u64 = 0;
        unsafe {
            if Z3_get_numeral_uint64(self.ctx.z3_ctx, self.z3_ast, &mut v) {
                Ok(v)
            } else {
                Err(self.ctx.error())
            }
        }
    }
}

impl Drop for Ast<'_> {
    fn drop(&mut self) {
        unsafe { Z3_dec_ref(self.ctx.z3_ctx, self.z3_ast) }
    }
}

#[cfg(not(feature = "smtperf"))]
#[derive(Clone)]
struct PerformanceInfo {}

#[cfg(feature = "smtperf")]
#[derive(Clone)]
struct PerformanceInfo {
    vars: Graph<(Sym, SourceLoc), (), Directed>,
    var_nodes: HashMap<Sym, NodeIndex, ahash::RandomState>,
    time_per_location: HashMap<SourceLoc, Duration, ahash::RandomState>,
    start: Instant,
}

impl PerformanceInfo {
    #[cfg(not(feature = "smtperf"))]
    fn new() -> Self {
        PerformanceInfo {}
    }

    #[cfg(feature = "smtperf")]
    fn new() -> Self {
        PerformanceInfo {
            vars: Graph::new(),
            var_nodes: HashMap::default(),
            time_per_location: HashMap::default(),
            start: Instant::now(),
        }
    }

    #[cfg(not(feature = "smtperf"))]
    fn add_var_node(&mut self, _: Sym, _: SourceLoc) {}

    #[cfg(feature = "smtperf")]
    fn add_var_node(&mut self, v: Sym, info: SourceLoc) {
        let index = self.vars.add_node((v, info));
        self.var_nodes.insert(v, index);
    }

    #[cfg(not(feature = "smtperf"))]
    fn add_var_edge(&mut self, _: &Sym, _: &Sym) {}

    #[cfg(feature = "smtperf")]
    fn add_var_edge(&mut self, v1: &Sym, v2: &Sym) {
        let Some(source) = self.var_nodes.get(v1) else { return };
        let Some(target) = self.var_nodes.get(v2) else { return };
        self.vars.update_edge(*source, *target, ());
    }

    #[cfg(not(feature = "smtperf"))]
    fn start(&mut self) {}

    #[cfg(feature = "smtperf")]
    fn start(&mut self) {
        self.start = Instant::now()
    }

    #[cfg(not(feature = "smtperf"))]
    fn assign_cost(&mut self, _: &Exp<Sym>) {}

    #[cfg(feature = "smtperf")]
    fn assign_cost(&mut self, exp: &Exp<Sym>) {
        let elapsed = self.start.elapsed();

        let mut edges = Vec::new();

        // Petgraph DFS requires a single root, so we add a dummy node
        // with edges to all the variables in the root expression.
        let root = self.vars.add_node((Sym::from_u32(u32::MAX), SourceLoc::unknown()));
        for var in exp.variables().iter() {
            let Some(in_frame) = self.var_nodes.get(&var) else { continue };
            edges.push(self.vars.update_edge(root, *in_frame, ()));
        }

        let mut dfs = Dfs::new(&self.vars, root);
        while let Some(node) = dfs.next(&self.vars) {
            if node != root {
                let (_, info) = self.vars.node_weight(node).unwrap();
                *self.time_per_location.entry(*info).or_insert(Duration::ZERO) += elapsed
            }
        }

        // Remove the edges and dummy root we added
        for edge in edges {
            self.vars.remove_edge(edge);
        }
        self.vars.remove_node(root);
    }

    #[cfg(not(feature = "smtperf"))]
    fn report_performance<P: AsRef<Path>>(&self, _: Option<P>, _: &[&str]) {}

    #[cfg(feature = "smtperf")]
    fn report_performance<P: AsRef<Path>>(&self, dir: Option<P>, files: &[&str]) {
        let mut times: Vec<(SourceLoc, Duration)> = Vec::new();

        for (&info, &duration) in self.time_per_location.iter() {
            if !info.is_unknown() {
                times.push((info, duration))
            }
        }

        times.sort_by(|(_, d1), (_, d2)| d2.cmp(d1));

        let mut msg = String::new();

        for (n, (info, duration)) in times.iter().enumerate() {
            if n >= 10 {
                break;
            }

            msg += &info.message(
                dir.as_ref(),
                files,
                &format!("#{} time: {}ms", n + 1, duration.as_millis()),
                false,
                true,
            );
            msg += "\n"
        }

        eprint!("{}", msg)
    }
}

#[cfg(test)]
thread_local! {
    pub(crate) static REPLAY_SOLVERS: Cell<usize> = const { Cell::new(0) };
    pub(crate) static REPLAY_SMT_EVENTS: Cell<usize> = const { Cell::new(0) };
    static ASSERTION_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static TEST_AFTER_NATIVE_ASSERT: Cell<Option<fn()>> = const { Cell::new(None) };
    static ARM_ENTRY_ASSERT_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static ARM_ENTRY_CONST_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static ARM_ENTRY_EXP_TRANSLATIONS: Cell<usize> = const { Cell::new(0) };
    static ARM_ENTRY_UNTRANSLATED_DROPS: Cell<usize> = const { Cell::new(0) };
}

/// The Solver type handles all interaction with Z3. It mimics
/// interacting with Z3 via the subset of the SMTLIB 2.0 format we
/// care about.
///
/// For example:
/// ```
/// # use isla_lib::bitvector::b64::B64;
/// # use isla_lib::source_loc::SourceLoc;
/// # use isla_lib::smt::smtlib::Exp::*;
/// # use isla_lib::smt::smtlib::Def::*;
/// # use isla_lib::smt::smtlib::*;
/// # use isla_lib::smt::*;
/// # configure_tastic(Tactic::Qfaufbv);
/// # let x = Sym::from_u32(0);
/// let cfg = Config::new();
/// let ctx = Context::new(cfg);
/// let mut solver = Solver::<B64>::new(&ctx);
/// // (declare-const v0 Bool)
/// solver.add(DeclareConst(x, Ty::Bool));
/// // (assert v0)
/// solver.add(Assert(Var(x)));
/// // (check-sat)
/// assert!(solver.check_sat(SourceLoc::unknown()) == SmtResult::Sat)
/// ```
///
/// The other thing the Solver type does is maintain a trace of
/// interactions with Z3, which can be checkpointed and replayed by
/// another solver. This `Checkpoint` type is safe to be sent between
/// threads.
///
/// For example:
/// ```
/// # use isla_lib::bitvector::b64::B64;
/// # use isla_lib::source_loc::SourceLoc;
/// # use isla_lib::smt::smtlib::Exp::*;
/// # use isla_lib::smt::smtlib::Def::*;
/// # use isla_lib::smt::smtlib::*;
/// # use isla_lib::smt::*;
/// # configure_tastic(Tactic::Qfaufbv);
/// # let x = Sym::from_u32(0);
/// let point = {
///     let cfg = Config::new();
///     let ctx = Context::new(cfg);
///     let mut solver = Solver::<B64>::new(&ctx);
///     solver.add(DeclareConst(x, Ty::Bool));
///     solver.add(Assert(Var(x)));
///     solver.add(Assert(Not(Box::new(Var(x)))));
///     checkpoint(&mut solver)
/// };
/// let cfg = Config::new();
/// let ctx = Context::new(cfg);
/// let mut solver = Solver::from_checkpoint(&ctx, point);
/// assert!(solver.check_sat(SourceLoc::unknown()) == SmtResult::Unsat);
pub struct Solver<'ctx, B> {
    identity: std::cell::OnceCell<Arc<()>>,
    trace: Trace<B>,
    call_memo: call_memo::Memo<B>,
    next_var: u32,
    def_attrs: DefAttrs,
    cycles: i128,
    decls: DeclTable<'ctx>,
    sail_bitvectors: HashSet<Sym>,
    func_decls: HashMap<Sym, FuncDecl<'ctx>>,
    enums: Enums<'ctx>,
    z3_solver: Z3_solver,
    /// 原生求解器接收的原始断言。入口另有缓存，活动原生臂条件位于此列表的末尾。
    native_assertions: Vec<Ast<'ctx>>,
    seed: SolverSeed,
    incremental_checks: bool,
    #[cfg(has_bitwuzla)]
    bitwuzla_prefix: Option<bitwuzla::Prefix<'ctx>>,
    #[cfg(has_bitwuzla)]
    bitwuzla_boolean: Option<query::BooleanPrefix<'ctx>>,
    #[cfg(has_bitwuzla)]
    bitwuzla_trial: Option<bitwuzla::Prefix<'ctx>>,
    region_query: Option<query::RegionQuery<'ctx>>,
    floating_point_seen: Cell<bool>,
    ctx: &'ctx Context,
    symbol_namer: Z3SymbolNamer,
    performance_info: PerformanceInfo,
    /// 最后一次 check 以来新增的 `Def::Assert` 数量。用于判断 solver 里是否仍
    /// 持有"与当前断言集一致的 Sat 模型"（见 `take_stashed_model`）。
    asserts_since_check: usize,
    /// 最后一次 check（含 `check_sat_with` 的 assumption 查询）是否返回 Sat。
    last_check_sat: bool,
    /// 区分上一次布尔证明耗尽子时限与延迟区域内未发起求解的情形。
    bool_proof_expired: bool,
    knowledge: dedup::Knowledge,
    /// 按插入顺序保留主求解器已排除的范围反例。Ast 持有原生引用，
    /// 比较 AST 时沿用证明时的符号绑定。
    range_refutations: VecDeque<Ast<'ctx>>,
    /// 活动区域尚未在出口验证；内部查询只允许返回 Unknown。
    deferred_region_queries: bool,
    ordinary_region_resume_queries: bool,
    deferred_assertions: Option<deferred_assertions::DeferredAssertions<B>>,
    /// 最近一次返回 Sat 的 check 所产生的模型（已 inc_ref）。断言集此后未变时
    /// 与当前状态一致，可直接取用而不必重解。注意 Z3 在后续 Unsat check 后会
    /// 丢弃自己的"最后模型"，所以必须由本侧缓存；`Def::Assert` 使其失效。
    stashed_model: Option<Z3_model>,
    shadow_witnesses: witness_shadow::Bank<'ctx>,
    loop_exit_witness: Option<loop_exit::LoopExitWitness<'ctx>>,
    savepoints: Vec<SolverSavepoint<'ctx, B>>,
    declaration_undo: DeclarationUndoLog<'ctx>,
    // 错误叶认证和批量提交共用翻译缓冲。每条断言在当时的符号绑定下冻结。
    replay_assertions: Option<Vec<Ast<'ctx>>>,
    arm_entry_z3: arm_replay::ArmEntryZ3Sync<'ctx>,
    /// 臂入口重放的符号范围为 0..arm_entry_end。该范围之外的绑定保留片内的消费次序。
    arm_entry_end: u32,
    replay_mode: ReplayMode,
    arm_body_enums: Option<Vec<Name>>,
    transaction_events: Vec<Arc<Event<B>>>,
    transaction_footprint: Option<transaction::TransactionFootprint>,
    finite_prefix: Option<finite_domain::PrefixIndex<'ctx>>,
    logical_arms: logical_arm::LogicalArms,
    // 与缓冲事件一一对应；不改变 Event，避免波及全部迹消费方。
    transaction_event_guards: Vec<Option<Arc<EventGuard>>>,
    committed_transaction_events: transaction::CommittedEvents<B>,
    last_committed_transaction: Option<(SolverTransaction, usize)>,
    transaction_conditions: Vec<Exp<Sym>>,
    // 与条件栈对齐：None 已创建 native scope；Some 持有创建时绑定的延迟 guard。
    transaction_condition_scopes: Vec<Option<Ast<'ctx>>>,
    transaction_choice_guards: Vec<Option<Ast<'ctx>>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReplayMode {
    None,
    /// 历史轨迹用原始操作数恢复绑定，定义在恢复后按需化简。
    History,
    /// 完整检查点的断言在各自的绑定处翻译，恢复结束时一起提交。
    Checkpoint,
    /// 臂入口沿用原始操作数，并按入口规则处理断言。
    ArmEntry,
}

impl<B> Drop for Solver<'_, B> {
    fn drop(&mut self) {
        // 也覆盖 with_context 内由调用方构造的求解器。释放原生引用后可能已看不到压力。
        if let Some(peak) = &self.ctx.peak_bytes {
            peak.set(peak.get().max(memory_reclaim::estimated_bytes()));
        }
        unsafe {
            Z3_solver_dec_ref(self.ctx.z3_ctx, self.z3_solver);
            if let Some(model) = self.stashed_model.take() {
                Z3_model_dec_ref(self.ctx.z3_ctx, model);
            }
        }
    }
}

/// Interface for extracting information from Z3 models.
///
/// Model generation should be turned on in advance.  This is
/// currently Z3's default, but it's best to make sure:
///
/// ```
/// # use isla_lib::bitvector::b64::B64;
/// # use isla_lib::source_loc::SourceLoc;
/// # use isla_lib::smt::smtlib::Exp::*;
/// # use isla_lib::smt::smtlib::Def::*;
/// # use isla_lib::smt::smtlib::*;
/// # use isla_lib::smt::*;
/// # configure_tastic(Tactic::Qfaufbv);
/// # let x = Sym::from_u32(0);
/// let mut cfg = Config::new();
/// cfg.set_param_value("model", "true");
/// let ctx = Context::new(cfg);
/// let mut solver = Solver::<B64>::new(&ctx);
/// solver.add(DeclareConst(x, Ty::BitVec(4)));
/// solver.add(Assert(Bvsgt(Box::new(Var(x)), Box::new(Bits(vec![false,false,true,false])))));
/// assert!(solver.check_sat(SourceLoc::unknown()) == SmtResult::Sat);
/// let mut model = Model::new(&solver);
/// let var0 = model.get_var(x).unwrap().unwrap_exp();
/// ```
pub struct Model<'ctx, B> {
    z3_model: Z3_model,
    solver: &'ctx Solver<'ctx, B>,
    ctx: &'ctx Context,
    complete_model: bool,
    concrete_cache: HashMap<Sym, ModelVal>,
}

impl<B> Drop for Model<'_, B> {
    fn drop(&mut self) {
        unsafe {
            Z3_model_dec_ref(self.ctx.z3_ctx, self.z3_model);
        }
    }
}

// This implements Debug rather than Display because it displays the internal
// variable names (albeit with the same numbers that appear in the trace).
impl<B> fmt::Debug for Model<'_, B> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        unsafe {
            let z3_string = CStr::from_ptr(Z3_model_to_string(self.ctx.z3_ctx, self.z3_model));
            write!(f, "{}", z3_string.to_string_lossy())
        }
    }
}

#[derive(Clone, Debug)]
pub enum ModelVal {
    Arbitrary(Ty),
    Exp(Exp<Sym>),
}

impl ModelVal {
    pub fn unwrap_exp(self) -> Exp<Sym> {
        match self {
            ModelVal::Exp(e) => e,
            ModelVal::Arbitrary(_) => panic!("Attempting to unwrap arbitrary ModelVal"),
        }
    }

    pub fn is_arbitrary(&self) -> bool {
        matches!(self, ModelVal::Arbitrary(_))
    }
}

pub(crate) fn model_bits_to_bv<B: BV>(bits: &[bool]) -> Result<B, ExecError> {
    let width: u32 = bits.len().try_into().expect("模型位向量长度超出 u32");
    if width > B::MAX_WIDTH {
        return Err(ExecError::Type(
            format!("Cannot convert Bits with len={} to Val::Bits (exceeds MAX_WIDTH={})", width, B::MAX_WIDTH),
            SourceLoc::unknown(),
        ));
    }

    let mut bitvector = B::zeros(width);
    for (index, bit) in bits.iter().enumerate() {
        if *bit {
            bitvector = bitvector.set_slice(index.try_into().expect("模型位序超出 u32"), B::BIT_ONE);
        }
    }
    Ok(bitvector)
}

/// thread-interrupt wrapper 在 ModelEval 超时时构造最终 `SmtError::Z3Timeout`
/// 所需的调用边界信息。它不是另一套错误类型。
struct ModelEvalTimeoutContext {
    started: Instant,
    dump_request: SmtDumpRequest,
}

impl<'ctx, B: BV> Model<'ctx, B> {
    /// 借用当前断言集的缓存模型并持有独立引用，支持 Unsat 探测及保存点回滚后的取值。
    /// 调用前须有满足当前完整断言集的 Sat 见证，且尚未通过 take_stashed_model 取走缓存。
    /// 缺少模型是调用顺序错误，直接 panic，绝不向 Z3 索取可能已失效的最后模型。
    pub fn new(solver: &'ctx Solver<'ctx, B>) -> Self {
        unsafe {
            // 模型只能来自本侧缓存；Z3 的最后查询可能已被 Unsat 探测覆盖，
            // 保存点回滚也只恢复本侧引用。没有有效模型属于调用顺序错误。
            let z3_model = solver.stashed_model.expect("获取模型前必须完成 Sat 查询且未新增断言、未取走缓存");
            Z3_model_inc_ref(solver.ctx.z3_ctx, z3_model);
            Model { z3_model, solver, ctx: solver.ctx, complete_model: false, concrete_cache: HashMap::new() }
        }
    }

    pub fn set_complete_model(&mut self, b: bool) {
        if self.complete_model != b {
            self.concrete_cache.clear();
        }
        self.complete_model = b;
    }

    fn eval_with_timeout(
        &self,
        ast: Z3_ast,
        model_completion: bool,
        result: &mut Z3_ast,
        timeout_context: &ModelEvalTimeoutContext,
    ) -> Result<bool, ExecError> {
        let evaluated =
            timeout_Z3_model_eval(self.ctx.z3_ctx, self.z3_model, ast, model_completion, result, SourceLoc::unknown());
        match evaluated {
            Ok(Some(evaluated)) => Ok(evaluated),
            Ok(None) => Err(ExecError::Smt(SmtError::DeferredQuery {
                source_loc: SourceLoc::unknown(),
                purpose: "interruptible_timeout",
            })),
            Err(Z3TimeoutError::ProgramStopped) => Err(ExecError::ProgramStopped),
            Err(Z3TimeoutError::Interrupted(limit)) => {
                let wall = timeout_context.started.elapsed();
                let checkpoint = self.solver.checkpoint_snapshot();
                let source = SourceLoc::unknown();
                #[cfg(feature = "smt-thread-interrupt")]
                timeout_report::report_timeout(SmtOperation::ModelEval, source, limit, wall, || {
                    use std::fmt::Write as _;

                    let z3_ctx = self.ctx.z3_ctx;
                    let mut text = format!("; model_completion={model_completion}\n; model_eval_ast:\n");
                    let ast = unsafe { CStr::from_ptr(Z3_ast_to_string(z3_ctx, ast)) };
                    for line in ast.to_string_lossy().lines() {
                        writeln!(text, "; {line}").unwrap();
                    }
                    text.push_str("; model:\n");
                    let model = unsafe { CStr::from_ptr(Z3_model_to_string(z3_ctx, self.z3_model)) };
                    for line in model.to_string_lossy().lines() {
                        writeln!(text, "; {line}").unwrap();
                    }
                    let dump = timeout_dump_from_checkpoint(checkpoint.clone(), timeout_context.dump_request.clone());
                    text.push_str(&dump.materialize().expect("生成模型求值的 SMT-LIB2 文本失败"));
                    let stats = self.solver.diagnostic_solver_stats(self.solver.z3_solver);
                    (text, stats)
                });
                let dump = timeout_dump_from_checkpoint(checkpoint, timeout_context.dump_request.clone());
                Err(ExecError::Smt(z3_timeout_error(SmtOperation::ModelEval, source, wall, limit, dump)))
            }
        }
    }

    #[allow(clippy::needless_range_loop)]
    fn get_large_bv_with_timeout(
        &mut self,
        ast: Ast,
        size: u32,
        timeout_context: &ModelEvalTimeoutContext,
    ) -> Result<Vec<bool>, ExecError> {
        let mut i = 0;
        let size = size.try_into().unwrap();
        let mut result = vec![false; size];
        while i < size {
            let hi = std::cmp::min(size, i + 64);
            let hi32: u32 = hi.try_into().unwrap();
            let extract_ast = ast.extract(hi32 - 1, i.try_into().unwrap());
            let result_ast: Ast;

            unsafe {
                let mut result_z3_ast: Z3_ast = ptr::null_mut();
                let evaluated =
                    self.eval_with_timeout(extract_ast.z3_ast, true, &mut result_z3_ast, timeout_context)?;
                if !evaluated {
                    return Err(self.ctx.error());
                }
                Z3_inc_ref(self.ctx.z3_ctx, result_z3_ast);
                result_ast = Ast { z3_ast: result_z3_ast, ctx: self.ctx };
            }
            let v = result_ast.get_numeral_u64()?;
            for j in i..hi {
                result[j] = (v >> (j - i) & 1) == 1;
            }
            i += 64;
        }
        Ok(result)
    }

    pub fn get_var(&mut self, var: Sym) -> Result<ModelVal, ExecError> {
        if let Some(value) = self.concrete_cache.get(&var) {
            return Ok(value.clone());
        }
        let var_ast = match self.solver.constant_binding(var) {
            None => return Err(ExecError::Type(format!("Unbound variable {:?}", &var), SourceLoc::unknown())),
            Some(binding) => binding.ast(),
        };
        let value = self.get_ast(var_ast, SmtDumpRequest::GetValues { expressions: vec![Exp::Var(var)] })?;
        if matches!(&value, ModelVal::Exp(Exp::Bits(_) | Exp::Bits64(_) | Exp::Bool(_) | Exp::Enum(_))) {
            self.concrete_cache.insert(var, value.clone());
        }
        Ok(value)
    }

    /// 只读取输出多样化支持的 enum、bool 和 bitvector；其它合法 SMT sort 不参与取值选择。
    pub fn get_finite_domain_var(&mut self, var: Sym) -> Result<Option<ModelVal>, ExecError> {
        let Some(binding) = self.solver.constant_binding(var) else {
            return Err(ExecError::Type(format!("Unbound variable {:?}", &var), SourceLoc::unknown()));
        };
        let sort_kind = unsafe { Z3_get_sort_kind(self.ctx.z3_ctx, binding.sort()) };

        match sort_kind {
            SortKind::Bool | SortKind::BV | SortKind::Datatype => {
                self.get_ast(binding.ast(), SmtDumpRequest::GetValues { expressions: vec![Exp::Var(var)] }).map(Some)
            }
            SortKind::Array | SortKind::FloatingPoint | SortKind::RoundingMode => Ok(None),
            _ => panic!("不支持的符号常量 sort: {:?}", sort_kind),
        }
    }

    pub fn get_exp(&mut self, exp: &Exp<Sym>) -> Result<ModelVal, ExecError> {
        let ast = self.solver.translate_exp(exp);
        self.get_ast(ast, SmtDumpRequest::GetValues { expressions: vec![exp.clone()] })
    }

    /// 使用同一个求解模型具体化执行迹守卫，包括模型中自由的布尔值。
    pub fn concretize_guard(&mut self, guard: &Exp<Sym>) -> Result<bool, ExecError> {
        let complete = self.complete_model;
        self.complete_model = true;
        let result = self.get_exp(guard);
        self.complete_model = complete;
        match result? {
            ModelVal::Exp(Exp::Bool(active)) => Ok(active),
            value => panic!("事件守卫必须为具体布尔值：{value:?}"),
        }
    }

    pub(crate) fn select_guarded<'a>(
        &mut self,
        guard: Sym,
        values: &'a (Val<B>, Val<B>),
    ) -> Result<&'a Val<B>, ExecError> {
        let Val::Bool(selected) = self.get_val(&Val::Symbolic(guard))? else {
            panic!("备选值的守卫必须为布尔值")
        };
        Ok(if selected { &values.0 } else { &values.1 })
    }

    pub fn get_val(&mut self, var: &Val<B>) -> Result<Val<B>, ExecError> {
        use crate::ir::Val::*;
        // 物化必须为自由变量补全模型，不能把未约简的 ITE 当作任意值。
        let complete_model = self.complete_model;
        self.complete_model = true;
        let result = (|| match var {
            SymBits { data, len, cap } => {
                let ModelVal::Exp(Exp::Bits(length)) = &self.get_var(*len)? else {
                    panic!("符号长度必须是 128 位整数");
                };
                let length = crate::primop::i128_from_model_bits(&length).expect("长度必须能表示为整数");
                let length = usize::try_from(length).expect("长度必须非负");
                let bits = match self.get_var(*data)? {
                    ModelVal::Exp(Exp::Bits(ref mut bits)) => std::mem::take(bits),
                    ModelVal::Exp(Exp::Bits64(bits)) => bits.to_vec(),
                    _ => panic!("符号长度位向量的承载数据必须是位向量"),
                };
                assert_eq!(bits.len(), *cap as usize);
                assert!(length <= bits.len() && bits[length..].iter().all(|bit| !bit));
                Ok(Val::from_bits_slice(&bits[..length]))
            }
            Guarded(guard, values) => {
                let selected = self.select_guarded(*guard, values)?;
                self.get_val(selected)
            }
            Symbolic(sym) => {
                let model_val = self.get_var(*sym)?;
                match model_val {
                    ModelVal::Exp(Exp::Bits64(bv)) => Ok(Val::Bits(B::new(bv.lower_u64(), bv.len()))),
                    ModelVal::Exp(Exp::Bool(b)) => Ok(Val::Bool(b)),
                    ModelVal::Exp(Exp::Enum(m)) => Ok(Val::Enum(m)),
                    ModelVal::Exp(Exp::Bits(ref bv)) => Ok(Val::from_bits_slice(bv)),
                    ModelVal::Exp(exp) => {
                        // 对于其他复杂的表达式，返回错误
                        Err(ExecError::Type(
                            format!("Unsupported Exp type in get_val: {:?}", exp),
                            SourceLoc::unknown(),
                        ))
                    }
                    ModelVal::Arbitrary(ty) => match ty {
                        smtlib::Ty::BitVec(_) | smtlib::Ty::Bool => {
                            panic!("补全模型后仍无法物化标量：{sym:?}，{ty:?}")
                        }
                        smtlib::Ty::Enum(_) => Err(ExecError::Type(
                            format!("Cannot create default enum value for {:?}", ty),
                            SourceLoc::unknown(),
                        )),
                        _ => Err(ExecError::Type(
                            format!("Unsupported type in ModelVal::Arbitrary: {:?}", ty),
                            SourceLoc::unknown(),
                        )),
                    },
                }
            }
            I64(i) => Ok(I64(*i)),
            I128(i) => Ok(I128(*i)),
            Bool(b) => Ok(Bool(*b)),
            Bits(b) => Ok(Bits(*b)),
            FormattedString(fmt, sym, width, len) => {
                let bits = match self.get_var(*sym)? {
                    ModelVal::Exp(Exp::Bits(ref mut bits)) => std::mem::take(bits),
                    ModelVal::Exp(Exp::Bits64(bits)) => bits.to_vec(),
                    value => panic!("文本格式化预期位向量，收到 {value:?}"),
                };
                assert_eq!(bits.len(), *width as usize);
                let n = match len {
                    None => bits.len(),
                    Some(len) => {
                        let ModelVal::Exp(Exp::Bits(raw)) = &self.get_var(*len)? else {
                            unreachable!("长度为128位整数")
                        };
                        usize::try_from(crate::primop::i128_from_model_bits(&raw).unwrap()).unwrap()
                    }
                };
                Ok(String(crate::primop::text::render(*fmt, &bits[..n])))
            }
            StringConcat(parts) => {
                let (String(mut left), String(right)) = (self.get_val(&parts.0)?, self.get_val(&parts.1)?) else {
                    unreachable!("拼接的操作数必须是字符串");
                };
                left.push_str(&right);
                Ok(String(left))
            }
            String(s) => Ok(String(s.clone())),
            Unit => Ok(Unit),
            Enum(e) => Ok(Enum(*e)),
            Ref(n) => Ok(Ref(*n)),
            Poison => Ok(Poison),

            // 递归处理复合类型
            VectorPrefix { len, slots } => {
                let ModelVal::Exp(Exp::Bits(bits)) = &self.get_var(*len)? else {
                    panic!("向量长度必须为 128 位整数")
                };
                let n = crate::primop::i128_from_model_bits(&bits)
                    .and_then(|n| usize::try_from(n).ok())
                    .expect("向量长度必须在宿主索引范围内");
                Ok(Vector(slots[..n].iter().map(|v| self.get_val(v)).collect::<Result<_, _>>()?))
            }
            OverlayVector(vector) => {
                let mut slots: Vec<_> = vector.base.iter().collect();
                for write in &vector.writes {
                    if let Some(guard) = write.guard {
                        match self.get_val(&Symbolic(guard))? {
                            Bool(false) => continue,
                            Bool(true) => (),
                            _ => unreachable!("写日志的守卫必须是布尔值"),
                        }
                    }
                    let slot = match write.index {
                        crate::ir::VectorIndex::Concrete(i) => i,
                        crate::ir::VectorIndex::Symbolic(index) => {
                            let bits = match self.get_var(index)? {
                                ModelVal::Exp(Exp::Bits(ref mut bits)) => std::mem::take(bits),
                                ModelVal::Exp(Exp::Bits64(bits)) => bits.to_vec(),
                                _ => unreachable!("向量下标必须是位向量"),
                            };
                            usize::try_from(crate::primop::i128_from_model_bits(&bits).expect("下标超出整数范围"))
                                .expect("下标必须能表示为 usize")
                        }
                    };
                    slots[slot] = &write.value;
                }
                Ok(Vector(slots.into_iter().map(|v| self.get_val(v)).collect::<Result<_, _>>()?))
            }
            Vector(vals) => {
                let mut new_vals = Vec::with_capacity(vals.len());
                for val in vals {
                    new_vals.push(self.get_val(val)?);
                }
                Ok(Vector(new_vals))
            }

            List(vals) => {
                let mut new_vals = Vec::with_capacity(vals.len());
                for val in vals {
                    new_vals.push(self.get_val(val)?);
                }
                Ok(List(new_vals))
            }

            Struct(fields) => {
                let mut new_fields = StructFields::with_capacity(fields.len());
                for (name, val) in fields {
                    new_fields.insert(*name, self.get_val(val)?);
                }
                Ok(Struct(new_fields))
            }

            Ctor(name, val) => Ok(Ctor(*name, Box::new(self.get_val(val)?))),

            MixedBits(segments) => {
                let mut new_segments = Vec::with_capacity(segments.len());
                for segment in segments {
                    match self.get_val(&Val::from(segment))? {
                        Bits(bv) => new_segments.push(crate::ir::BitsSegment::Concrete(bv)),
                        MixedBits(mut concrete) => new_segments.append(&mut concrete),
                        value => {
                            return Err(ExecError::Type(
                                format!("Unsupported value for BitsSegment: {:?}", value),
                                SourceLoc::unknown(),
                            ));
                        }
                    }
                }
                Ok(MixedBits(new_segments))
            }

            SymbolicCtor(sym, fields) => {
                let tag = match self.get_var(*sym)? {
                    ModelVal::Exp(Exp::Bits64(bits)) => {
                        assert_eq!(bits.len(), 32, "构造子标签必须为 32 位 Name");
                        bits.lower_u64() as u32
                    }
                    ModelVal::Exp(Exp::Bits(ref bits)) => {
                        assert_eq!(bits.len(), 32, "构造子标签必须为 32 位 Name");
                        bits.iter().enumerate().fold(0u32, |tag, (i, bit)| tag | (u32::from(*bit) << i))
                    }
                    value => panic!("构造子标签必须物化为 Name 位向量：{value:?}"),
                };
                let name = crate::ir::Name::from_u32(tag);
                let payload = fields.get(&name).expect("模型选择的构造子必须属于候选集");
                Ok(Ctor(name, Box::new(self.get_val(payload)?)))
            }
        })();
        self.complete_model = complete_model;
        result
    }

    // Requiring the model to be mutable as I expect Z3 will alter the underlying data
    fn get_ast(&mut self, var_ast: Ast, dump_request: SmtDumpRequest) -> Result<ModelVal, ExecError> {
        let started = Instant::now();
        let timeout_context = ModelEvalTimeoutContext { started, dump_request };
        self.get_ast_with_timeout(var_ast, &timeout_context)
    }

    fn get_ast_with_timeout(
        &mut self,
        var_ast: Ast,
        timeout_context: &ModelEvalTimeoutContext,
    ) -> Result<ModelVal, ExecError> {
        unsafe {
            let z3_ctx = self.ctx.z3_ctx;
            let mut z3_ast: Z3_ast = ptr::null_mut();
            let evaluated =
                self.eval_with_timeout(var_ast.z3_ast, self.complete_model, &mut z3_ast, timeout_context)?;
            if !evaluated {
                return Err(self.ctx.error());
            }
            let ast = witness_shadow::owned_ast(self.ctx, z3_ast);
            let z3_sort = Z3_get_sort(z3_ctx, ast.z3_ast);
            Z3_inc_ref(z3_ctx, Z3_sort_to_ast(z3_ctx, z3_sort));
            let sort = Sort { z3_sort, ctx: self.ctx };
            let sort_kind = Z3_get_sort_kind(z3_ctx, sort.z3_sort);

            if sort_kind == SortKind::BV && Z3_is_numeral_ast(z3_ctx, z3_ast) {
                let size = Z3_get_bv_sort_size(z3_ctx, sort.z3_sort);
                if size > 64 {
                    let v = self.get_large_bv_with_timeout(ast, size, timeout_context)?;
                    Ok(ModelVal::Exp(Exp::Bits(v)))
                } else {
                    let result = ast.get_numeral_u64()?;
                    Ok(ModelVal::Exp(Exp::Bits64(B64::new(result, size))))
                }
            } else if sort_kind == SortKind::Bool {
                if let Some(b) = ast.get_bool_value() {
                    Ok(ModelVal::Exp(Exp::Bool(b)))
                } else {
                    // Model did not need to assign an interpretation to this variable
                    Ok(ModelVal::Arbitrary(Ty::Bool))
                }
            } else if sort_kind == SortKind::BV {
                let size = Z3_get_bv_sort_size(z3_ctx, sort.z3_sort);
                // Model did not need to assign an interpretation to this variable
                Ok(ModelVal::Arbitrary(Ty::BitVec(size)))
            } else if sort_kind == SortKind::Datatype {
                // Match enum constructors using the recognizer (tester) of
                // the MODEL VALUE'S OWN SORT — not from our registered enum.
                // This avoids all pointer-identity issues: the recognizer and
                // the value belong to the same sort object by construction.
                // We then map the constructor index back to our enum_id via
                // the deterministic Z3 sort symbol id.
                let n_ctors = Z3_get_datatype_sort_num_constructors(z3_ctx, sort.z3_sort);
                let mut ctor_idx: Option<usize> = None;

                for i in 0..n_ctors as usize {
                    let recognizer = Z3_get_datatype_sort_recognizer(z3_ctx, sort.z3_sort, i as c_uint);
                    let tester = witness_shadow::owned_ast(self.ctx, Z3_mk_app(z3_ctx, recognizer, 1, &z3_ast));
                    let mut eval_result: Z3_ast = ptr::null_mut();
                    if !self.eval_with_timeout(tester.z3_ast, true, &mut eval_result, timeout_context)? {
                        continue;
                    }
                    let result = witness_shadow::owned_ast(self.ctx, eval_result);
                    if result.get_bool_value() == Some(true) {
                        ctor_idx = Some(i as usize);
                        break;
                    }
                }

                match ctor_idx {
                    Some(idx) => {
                        // Map constructor index back to our EnumId via the
                        // deterministic Z3 sort symbol id.
                        let sort_name = Z3_get_sort_name(z3_ctx, sort.z3_sort);
                        if Z3_get_symbol_kind(z3_ctx, sort_name) != SymbolKind::Int {
                            let sort_str =
                                CStr::from_ptr(Z3_sort_to_string(z3_ctx, sort.z3_sort)).to_string_lossy().into_owned();
                            Err(ExecError::Type(
                                format!("get_ast: datatype sort has non-int symbol {}", sort_str),
                                SourceLoc::unknown(),
                            ))
                        } else {
                            let sort_id = Z3_get_symbol_int(z3_ctx, sort_name);
                            if sort_id < 0 {
                                Err(ExecError::Type(
                                    format!("get_ast: negative enum sort id {}", sort_id),
                                    SourceLoc::unknown(),
                                ))
                            } else {
                                let eid = Name::from_u32(sort_id as u32);
                                match self.solver.enums.enums.get(&eid) {
                                    Some(e) if idx < e.consts.len() => Ok(ModelVal::Exp(Exp::Enum(EnumMember {
                                        enum_id: EnumId { id: eid },
                                        member: idx,
                                    }))),
                                    Some(_) => Err(ExecError::Type(
                                        format!("get_ast: constructor {} out of range for enum {}", idx, eid),
                                        SourceLoc::unknown(),
                                    )),
                                    None => Err(ExecError::Type(
                                        format!("get_ast: no registered enum for sort id {}", sort_id),
                                        SourceLoc::unknown(),
                                    )),
                                }
                            }
                        }
                    }
                    None => {
                        let sort_str =
                            CStr::from_ptr(Z3_sort_to_string(z3_ctx, sort.z3_sort)).to_string_lossy().into_owned();
                        Err(ExecError::Type(
                            format!("get_ast: no recognizer matched for sort={}", sort_str),
                            SourceLoc::unknown(),
                        ))
                    }
                }
            } else {
                Err(ExecError::Type("get_ast: unsupported sort kind".to_string(), SourceLoc::unknown()))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtResult {
    Sat,
    Unsat,
    /// 可选证明或暂缓查询没有结论，调用方可以保留原符号表达式。
    Unproven(SmtError),
    Error(SmtError),
}

use SmtResult::*;

fn z3_query_error(
    source_loc: SourceLoc,
    wall: Duration,
    native_timeout: Option<Duration>,
    reason: String,
    rlimit_exhausted: bool,
) -> SmtError {
    let purpose = crate::executor::stats::region_progress::query_label();
    let mut query = Z3QueryFailure { source_loc, wall, limit: None, reason, purpose };
    match query.reason.trim() {
        "max. resource limit exceeded"
        | "(resource limits reached)"
        | "max. memory exceeded"
        | "out of memory"
        | "memout"
        | "max-conflicts-reached"
        | "max. scopes exceeded"
        | "max. steps exceeded"
        | "max. frames exceeded" => SmtError::Z3ResourceExhausted(query),
        "canceled" | "sat.canceled" if rlimit_exhausted => SmtError::Z3ResourceExhausted(query),
        "timeout" => {
            query.limit = native_timeout;
            SmtError::Z3Timeout(Z3Timeout::Native(query))
        }
        "interrupted" | "interrupted from keyboard" | "canceled" | "sat.canceled" => {
            SmtError::Z3Timeout(Z3Timeout::Native(query))
        }
        _ => SmtError::Z3Unknown(query),
    }
}

fn z3_reason_unknown(ctx: &Context, solver: Z3_solver) -> String {
    unsafe { CStr::from_ptr(Z3_solver_get_reason_unknown(ctx.z3_ctx, solver)).to_string_lossy().into_owned() }
}

#[cfg(test)]
pub(crate) mod test_queries {
    use super::{SolverOptions, SourceLoc};
    use std::cell::{Cell, RefCell};
    use std::collections::VecDeque;

    thread_local! {
        static OPTIONS: Cell<Option<SolverOptions>> = const { Cell::new(None) };
        static RESULTS: RefCell<VecDeque<Option<z3_sys::Z3_lbool>>> = const { RefCell::new(VecDeque::new()) };
        static OBSERVED_BRANCHES: RefCell<Option<ObservedBranches>> = const { RefCell::new(None) };
        static PURPOSES: RefCell<VecDeque<(&'static str, &'static str)>> = const { RefCell::new(VecDeque::new()) };
    }

    pub(super) fn solver_options() -> Option<SolverOptions> {
        OPTIONS.get()
    }

    pub(crate) fn with_solver_options<T>(options: SolverOptions, run: impl FnOnce() -> T) -> T {
        struct Reset(Option<SolverOptions>);
        impl Drop for Reset {
            fn drop(&mut self) {
                OPTIONS.set(self.0);
            }
        }
        let _reset = Reset(OPTIONS.replace(Some(options)));
        run()
    }

    pub(crate) fn with_results<T>(
        results: impl IntoIterator<Item = Option<z3_sys::Z3_lbool>>,
        run: impl FnOnce() -> T,
    ) -> T {
        RESULTS.with(|slot| {
            assert!(slot.borrow().is_empty());
            slot.borrow_mut().extend(results);
        });
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                RESULTS.with(|slot| slot.borrow_mut().clear());
            }
        }
        let _reset = Reset;
        let result = run();
        RESULTS.with(|slot| assert!(slot.borrow().is_empty(), "部分注入查询未被消费"));
        result
    }

    pub(crate) fn with_unknown_purposes<T>(purposes: &[&'static str], run: impl FnOnce() -> T) -> T {
        with_query_failures(purposes, "测试注入", run)
    }

    pub(crate) fn with_query_failures<T>(
        purposes: &[&'static str],
        reason: &'static str,
        run: impl FnOnce() -> T,
    ) -> T {
        PURPOSES.with(|slot| {
            assert!(slot.borrow().is_empty());
            slot.borrow_mut().extend(purposes.iter().map(|&purpose| (purpose, reason)));
        });
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                PURPOSES.with(|slot| slot.borrow_mut().clear());
            }
        }
        let _reset = Reset;
        let result = run();
        PURPOSES.with(|slot| assert!(slot.borrow().is_empty(), "部分注入查询未被消费：{:?}", slot.borrow()));
        result
    }

    #[derive(Default)]
    pub(crate) struct ObservedBranches {
        pub(crate) queried: Vec<SourceLoc>,
        pub(crate) rejected: Option<SourceLoc>,
        inject: Option<(usize, &'static str)>,
    }

    pub(crate) fn with_observed_branches<T>(inject: Option<usize>, run: impl FnOnce() -> T) -> (T, ObservedBranches) {
        with_observed_branch_failure(inject.map(|query| (query, "测试注入")), run)
    }

    pub(crate) fn with_observed_branch_failure<T>(
        inject: Option<(usize, &'static str)>,
        run: impl FnOnce() -> T,
    ) -> (T, ObservedBranches) {
        assert!(OBSERVED_BRANCHES.replace(Some(ObservedBranches { inject, ..Default::default() })).is_none());
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                OBSERVED_BRANCHES.take();
            }
        }
        let _reset = Reset;
        let result = run();
        (result, OBSERVED_BRANCHES.take().unwrap())
    }

    pub(super) fn take_unknown_reason(info: SourceLoc) -> Option<&'static str> {
        let label = crate::executor::stats::region_progress::query_label();
        if label == "branch_feasibility" && info != SourceLoc::unknown() {
            let reason = OBSERVED_BRANCHES.with_borrow_mut(|slot| {
                let observed = slot.as_mut()?;
                let sequence = observed.queried.len();
                observed.queried.push(info);
                let (_, reason) = observed.inject.filter(|(query, _)| *query == sequence)?;
                observed.rejected = Some(info);
                Some(reason)
            });
            if reason.is_some() {
                return reason;
            }
        }
        PURPOSES.with(|slot| {
            let mut list = slot.borrow_mut();
            if list.front().is_some_and(|(purpose, _)| *purpose == label) {
                list.pop_front().map(|(_, reason)| reason)
            } else {
                None
            }
        })
    }

    pub(super) fn next() -> Option<z3_sys::Z3_lbool> {
        RESULTS.with(|slot| slot.borrow_mut().pop_front().flatten())
    }
}

impl SmtResult {
    pub fn is_sat(&self) -> Result<bool, ExecError> {
        match self {
            Sat => Ok(true),
            Unsat => Ok(false),
            Unproven(error) => Err(ExecError::Unproven(error.clone())),
            Error(error) => Err(ExecError::Smt(error.clone())),
        }
    }

    pub fn is_unsat(&self) -> Result<bool, ExecError> {
        match self {
            Sat => Ok(false),
            Unsat => Ok(true),
            Unproven(error) => Err(ExecError::Unproven(error.clone())),
            Error(error) => Err(ExecError::Smt(error.clone())),
        }
    }

    /// Z3 返回 UNDEF，且没有超时、中断或资源耗尽原因时为真。
    pub fn is_unknown(&self) -> bool {
        matches!(self, Unproven(SmtError::Z3Unknown(_)) | Error(SmtError::Z3Unknown(_)))
    }
}

struct SmtConfig {
    backend: Z3Backend,
    tactic: Tactic,
    seed_param: &'static CStr,
}

static SMT_CONFIG: OnceLock<SmtConfig> = OnceLock::new();

/// 在启动执行任务前显式初始化 SMT。相同配置可以重复传入，但只探测一次。
/// Z3 参数支持取决于版本及 tactic，因此按实际加载的库查询能力，不硬编码版本分界。
/// 不支持随机种子或试图更改已确定的 tactic 时直接终止。
pub fn configure_tastic(tactic: Tactic) {
    configure_solver(tactic, Z3Backend::default());
}

pub fn configure_solver(tactic: Tactic, backend: Z3Backend) {
    assert!(backend != Z3Backend::Bitwuzla || Z3Backend::BITWUZLA_AVAILABLE, "当前构建未启用 Bitwuzla");
    let config = SMT_CONFIG.get_or_init(|| {
        let version = z3_version();
        let ctx = Context::new(Config::new());
        unsafe {
            assert!(
                (0..Z3_get_num_tactics(ctx.z3_ctx))
                    .any(|i| CStr::from_ptr(Z3_get_tactic_name(ctx.z3_ctx, i)) == tactic.as_c_str()),
                "Z3 {version} 不存在 tactic {tactic:?}",
            );
            let solver = new_z3_solver(ctx.z3_ctx, tactic.as_c_str(), None);
            let descrs = Z3_solver_get_param_descrs(ctx.z3_ctx, solver);
            Z3_param_descrs_inc_ref(ctx.z3_ctx, descrs);
            let seed_param = [b"seed\0".as_slice(), b"random_seed\0".as_slice()]
                .into_iter()
                .map(|name| CStr::from_bytes_with_nul(name).unwrap())
                .find(|name| {
                    let exists = (0..Z3_param_descrs_size(ctx.z3_ctx, descrs)).any(|i| {
                        let symbol = Z3_param_descrs_get_name(ctx.z3_ctx, descrs, i);
                        Z3_get_symbol_kind(ctx.z3_ctx, symbol) == SymbolKind::String
                            && CStr::from_ptr(Z3_get_symbol_string(ctx.z3_ctx, symbol)) == *name
                    });
                    if !exists {
                        return false;
                    }
                    let symbol = Z3_mk_string_symbol(ctx.z3_ctx, name.as_ptr());
                    Z3_param_descrs_get_kind(ctx.z3_ctx, descrs, symbol) == ParamKind::UInt
                });
            Z3_param_descrs_dec_ref(ctx.z3_ctx, descrs);
            Z3_solver_dec_ref(ctx.z3_ctx, solver);
            let seed_param = seed_param
                .unwrap_or_else(|| panic!("Z3 {version} 的 tactic {tactic:?} 不支持随机种子参数 seed / random_seed"));
            SmtConfig { tactic, backend, seed_param }
        }
    });
    assert_eq!(config.backend, backend, "SMT 已初始化，不能更改 SAT 后端");
    assert_eq!(config.tactic, tactic, "SMT 已初始化，不能更改 tactic");
}

// 初始化能力探测与实际求解必须使用相同的 tactic 创建方式。
unsafe fn new_z3_solver(ctx: Z3_context, tactic: &CStr, seed: Option<(&CStr, u32)>) -> Z3_solver {
    let solver = if tactic == Tactic::Default.as_c_str() {
        let solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        solver
    } else {
        let solver_tactic = Z3_mk_tactic(ctx, tactic.as_ptr());
        Z3_tactic_inc_ref(ctx, solver_tactic);
        let solver = Z3_mk_solver_from_tactic(ctx, solver_tactic);
        Z3_solver_inc_ref(ctx, solver);
        Z3_tactic_dec_ref(ctx, solver_tactic);
        solver
    };
    set_z3_solver_seed(ctx, solver, seed);
    solver
}

unsafe fn set_z3_solver_seed(ctx: Z3_context, solver: Z3_solver, seed: Option<(&CStr, u32)>) {
    if let Some((parameter, value)) = seed {
        let params = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, params);
        Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, parameter.as_ptr()), value);
        Z3_solver_set_params(ctx, solver, params);
        Z3_params_dec_ref(ctx, params);
    }
}

#[derive(Clone, Copy)]
enum SolverSeed {
    Unspecified,
    Automatic(u32),
    Explicit(u32),
}

impl SolverSeed {
    fn value(self) -> Option<u32> {
        match self {
            Self::Unspecified => None,
            Self::Automatic(seed) | Self::Explicit(seed) => Some(seed),
        }
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(crate) fn memory_config(&self) -> crate::config::PathMergeMemoryConfig {
        self.ctx.config.solver_options.memory
    }

    pub(crate) fn reclaim_transient_caches_for_sleep(&mut self) {
        self.region_query = None;
        self.shadow_witnesses = witness_shadow::Bank::new(self.ctx);
        self.loop_exit_witness = None;
        self.range_refutations.clear();
    }

    #[cfg(test)]
    pub(crate) fn populate_transient_caches_for_test(&mut self) {
        self.region_query = Some(query::RegionQuery::empty_for_test(self.ctx));
        self.shadow_witnesses = witness_shadow::Bank::new(self.ctx);
        self.shadow_witnesses.remember(self.stashed_model.expect("测试需要已认证的模型"));
        self.loop_exit_witness = Some(loop_exit::LoopExitWitness::empty_for_test(self.ctx));
        let ast = Ast::mk_bool(self.ctx, false);
        self.range_refutations.push_back(ast);
    }

    #[cfg(test)]
    pub(crate) fn transient_caches_for_test(&self) -> (bool, usize, bool, usize) {
        (
            self.region_query.is_some(),
            self.shadow_witnesses.len_for_test(),
            self.loop_exit_witness.is_some(),
            self.range_refutations.len(),
        )
    }

    /// 同线程辅助求解可共享AST管理器；各Solver的断言仍相互独立。
    pub fn context(&self) -> &'ctx Context {
        self.ctx
    }

    /// 实例标识随求解器移动，从检查点恢复的新实例拥有独立标识。
    pub(crate) fn identity(&self) -> &Arc<()> {
        self.identity.get_or_init(|| Arc::new(()))
    }

    pub fn new(ctx: &'ctx Context) -> Self {
        Self::new_with_symbol_namer(ctx, Z3SymbolNamer::Integer, None, false)
    }

    /// 为可复现的投影枚举显式设置种子；普通 Default 执行保留 Z3 默认参数。
    pub(crate) fn new_seeded(ctx: &'ctx Context, seed: u32) -> Self {
        Self::new_with_symbol_namer(ctx, Z3SymbolNamer::Integer, Some(seed), false)
    }

    fn new_with_symbol_namer(
        ctx: &'ctx Context,
        symbol_namer: Z3SymbolNamer,
        explicit_seed: Option<u32>,
        random_phase: bool,
    ) -> Self {
        #[cfg(test)]
        REPLAY_SOLVERS.set(REPLAY_SOLVERS.get() + 1);
        let config = SMT_CONFIG.get().expect("SMT 尚未初始化，请在程序启动时调用 smt::configure_tastic");
        unsafe {
            // Default 使用原生 solver，其余策略仍显式指定 tactic；均不按 logic 限制枚举支持。
            let seed = match explicit_seed {
                Some(seed) => SolverSeed::Explicit(seed),
                None if config.tactic != Tactic::Default => SolverSeed::Automatic(fresh_random_seed()),
                None => SolverSeed::Unspecified,
            };
            let z3_solver = if random_phase {
                witness::random_phase_solver(ctx, seed.value().unwrap())
            } else {
                new_z3_solver(
                    ctx.z3_ctx,
                    config.tactic.as_c_str(),
                    seed.value().map(|value| (config.seed_param, value)),
                )
            };

            Solver {
                identity: std::cell::OnceCell::new(),
                ctx,
                z3_solver,
                native_assertions: Vec::new(),
                seed,
                incremental_checks: false,
                #[cfg(has_bitwuzla)]
                bitwuzla_prefix: None,
                #[cfg(has_bitwuzla)]
                bitwuzla_boolean: None,
                #[cfg(has_bitwuzla)]
                bitwuzla_trial: None,
                region_query: None,
                floating_point_seen: Cell::new(false),
                next_var: 0,
                def_attrs: DefAttrs::default(),
                cycles: 0,
                trace: Trace::new(),
                call_memo: call_memo::Memo::default(),
                decls: DeclTable::default(),
                sail_bitvectors: HashSet::new(),
                func_decls: HashMap::new(),
                enums: Enums::new(ctx),
                symbol_namer,
                performance_info: PerformanceInfo::new(),
                asserts_since_check: 0,
                last_check_sat: false,
                bool_proof_expired: false,
                knowledge: dedup::Knowledge::default(),
                range_refutations: VecDeque::new(),
                deferred_region_queries: false,
                ordinary_region_resume_queries: false,
                deferred_assertions: None,
                stashed_model: None,
                shadow_witnesses: witness_shadow::Bank::new(ctx),
                loop_exit_witness: None,
                savepoints: Vec::new(),
                declaration_undo: DeclarationUndoLog::default(),
                replay_assertions: None,
                arm_entry_z3: arm_replay::ArmEntryZ3Sync::default(),
                arm_entry_end: 0,
                replay_mode: ReplayMode::None,
                arm_body_enums: None,
                transaction_events: Vec::new(),
                transaction_footprint: crate::executor::stats::region_progress::enabled()
                    .then(transaction::TransactionFootprint::default),
                finite_prefix: Some(finite_domain::PrefixIndex::new(ctx)),
                logical_arms: logical_arm::LogicalArms::default(),
                transaction_event_guards: Vec::new(),
                committed_transaction_events: transaction::CommittedEvents::default(),
                last_committed_transaction: None,
                transaction_conditions: Vec::new(),
                transaction_condition_scopes: Vec::new(),
                transaction_choice_guards: Vec::new(),
            }
        }
    }

    pub fn report_performance<P: AsRef<Path>>(&self, dir: Option<P>, files: &[&str]) {
        self.performance_info.report_performance(dir, files)
    }

    pub fn fresh(&mut self) -> Sym {
        let n = self.next_var;
        self.next_var += 1;
        Sym { id: n }
    }

    /// 活动父臂的快照保留全部 SMT 事件和活动条件。
    pub(crate) fn arm_entry_checkpoint(&mut self) -> Checkpoint<B> {
        match self.current_logical_arm() {
            Some(arm) => self.arm_error_snapshot(arm).0,
            None => checkpoint(self),
        }
    }

    pub(crate) fn arm_context_options(&self) -> (SolverOptions, bool) {
        (self.ctx.config.solver_options, self.ctx.config.validation)
    }

    pub(crate) fn next_join_symbol(&self) -> u32 {
        self.next_var
    }

    /// 计划完成后预留定义编号，发布各步时可与正常事务产生的编号交错。
    pub(crate) fn reserve_join_symbols(&mut self, start: u32, end: u32) {
        assert_eq!(self.next_var, start, "汇合计划期间不得修改求解器");
        assert!(end >= start);
        self.next_var = end;
    }

    pub(crate) fn add_planned_definition(&mut self, def: Def, bits: bool, info: SourceLoc) {
        let attrs = if bits { self.def_attrs.sail_bitvector() } else { self.def_attrs };
        self.with_def_attrs(attrs, |solver| solver.add_with_location(def, info));
    }

    pub(crate) fn add_join_definition(&mut self, def: Def, bits: bool, info: SourceLoc) {
        let attrs = if bits { self.def_attrs.sail_bitvector() } else { self.def_attrs };
        let attrs =
            if matches!(&def, Def::DefineConst(_, Exp::Ite(..) | Exp::Var(_))) { attrs.join_choice() } else { attrs };
        self.with_def_attrs(attrs, |solver| solver.add_with_location(def, info));
    }

    fn translate_exp(&self, exp: &Exp<Sym>) -> Ast<'ctx> {
        self.translate_exp_with_replay(exp, self.replay_mode != ReplayMode::None)
    }

    fn translate_exp_with_replay(&self, exp: &Exp<Sym>, replay: bool) -> Ast<'ctx> {
        self.translate_exp_with_rebindings(exp, replay, &[])
    }

    fn translate_exp_with_rebindings(
        &self,
        exp: &Exp<Sym>,
        replay: bool,
        rebindings: &[arm_replay::EntryRebinding<'ctx>],
    ) -> Ast<'ctx> {
        use arm_replay::EntryRebinding;

        enum Translated<'ctx> {
            Owned(Ast<'ctx>),
            Borrowed(&'ctx Context, Z3_ast),
        }

        impl<'ctx> Translated<'ctx> {
            fn raw(&self) -> Z3_ast {
                match self {
                    Self::Owned(ast) => ast.z3_ast,
                    Self::Borrowed(_, z3_ast) => *z3_ast,
                }
            }

            fn as_ast_ref(&self) -> mem::ManuallyDrop<Ast<'ctx>> {
                let ctx = match self {
                    Self::Owned(ast) => ast.ctx,
                    Self::Borrowed(ctx, _) => *ctx,
                };
                // 句柄由折叠结果或原绑定保活，构造器只借用此视图。
                mem::ManuallyDrop::new(Ast { ctx, z3_ast: self.raw() })
            }

            fn into_owned(self) -> Ast<'ctx> {
                match self {
                    Self::Owned(ast) => ast,
                    Self::Borrowed(ctx, z3_ast) => {
                        unsafe { Z3_inc_ref(ctx.z3_ctx, z3_ast) };
                        Ast { ctx, z3_ast }
                    }
                }
            }
        }

        #[cfg(test)]
        if self.arm_entry_z3.replaying {
            ARM_ENTRY_EXP_TRANSLATIONS.set(ARM_ENTRY_EXP_TRANSLATIONS.get() + 1);
        }
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Translate);
        let _ = &cost_scope;
        exp.try_fold(|exp, children| {
        crate::executor::stats::region_cost::count(crate::executor::stats::region_cost::Category::Translate, 1, 0);
        use Exp::*;
        if exp.is_floating_point_operation() {
            self.floating_point_seen.set(true);
        }
        let operands: &[Translated<'ctx>] = children.as_slice();
        let operand = |index: usize| operands[index].as_ast_ref();
        let same_width = |op: &str, lhs: &Exp<Sym>, rhs: &Exp<Sym>, apply: fn(&Ast<'ctx>, &Ast<'ctx>) -> Ast<'ctx>| {
            let (left, right) = (operand(0), operand(1));
            let (left_width, right_width) = (left.bv_width(), right.bv_width());
            assert!(left_width == right_width, "位向量操作数位宽不一致：{op} 的左操作数位宽 {left_width:?}，右操作数位宽 {right_width:?}；左 {lhs:?}；右 {rhs:?}");
            apply(&left, &right)
        };
        let ast = match exp {
            Var(v) => {
                if let Some(ast) = rebindings.iter().find_map(|binding| match binding {
                    EntryRebinding::Constant(symbol, ast) if v == symbol => Some(ast),
                    _ => None,
                }) {
                    return Ok(Translated::Borrowed(self.ctx, ast.z3_ast));
                }
                let binding = self.constant_binding(*v).expect("翻译表达式时必须存在常量绑定");
                if replay {
                    // 重放只读已初始化的绑定，原始句柄在整个折叠期间存活。
                    return Ok(Translated::Borrowed(self.ctx, binding.raw_z3_ast()));
                }
                if let Some(z3_ast) = binding.settled_z3_ast() {
                    return Ok(Translated::Borrowed(self.ctx, z3_ast));
                }
                // 首次化简可能替换绑定句柄，读取结果须持有独立引用。
                return Ok(Translated::Owned(binding.ast()));
            }
            Bits(bv) => Ast::mk_bv(self.ctx, bv.len().try_into().unwrap(), bv),
            Bits64(bv) => Ast::mk_bv_u64(self.ctx, bv.len(), bv.lower_u64()),
            Enum(e) => Ast::mk_enum_member(&self.enums, e.enum_id, e.member),
            Bool(b) => Ast::mk_bool(self.ctx, *b),
            Not(_) => Ast::mk_not(&operand(0)),
            Eq(_, _) => Ast::mk_eq(&operand(0), &operand(1)),
            Neq(_, _) => {
                let equality = operand(0).mk_eq(&operand(1));
                rewrite::apply(equality, rewrite::BvRewrite::default()).mk_not()
            }
            And(..) => Ast::mk_and(&operand(0), &operand(1)),
            Or(..) => Ast::mk_or(&operand(0), &operand(1)),
            Bvnot(_) => Ast::mk_bvnot(&operand(0)),
            Bvand(lhs, rhs) => same_width("bvand", lhs, rhs, Ast::mk_bvand),
            Bvor(lhs, rhs) => same_width("bvor", lhs, rhs, Ast::mk_bvor),
            Bvxor(lhs, rhs) => same_width("bvxor", lhs, rhs, Ast::mk_bvxor),
            Bvnand(lhs, rhs) => same_width("bvnand", lhs, rhs, Ast::mk_bvnand),
            Bvnor(lhs, rhs) => same_width("bvnor", lhs, rhs, Ast::mk_bvnor),
            Bvxnor(lhs, rhs) => same_width("bvxnor", lhs, rhs, Ast::mk_bvxnor),
            Bvneg(_) => Ast::mk_bvneg(&operand(0)),
            Bvadd(lhs, rhs) => same_width("bvadd", lhs, rhs, Ast::mk_bvadd),
            Bvsub(lhs, rhs) => same_width("bvsub", lhs, rhs, Ast::mk_bvsub),
            Bvmul(lhs, rhs) => same_width("bvmul", lhs, rhs, Ast::mk_bvmul),
            Bvudiv(lhs, rhs) => same_width("bvudiv", lhs, rhs, Ast::mk_bvudiv),
            Bvsdiv(lhs, rhs) => same_width("bvsdiv", lhs, rhs, Ast::mk_bvsdiv),
            Bvurem(lhs, rhs) => same_width("bvurem", lhs, rhs, Ast::mk_bvurem),
            Bvsrem(lhs, rhs) => same_width("bvsrem", lhs, rhs, Ast::mk_bvsrem),
            Bvsmod(lhs, rhs) => same_width("bvsmod", lhs, rhs, Ast::mk_bvsmod),
            Bvult(lhs, rhs) => same_width("bvult", lhs, rhs, Ast::mk_bvult),
            Bvslt(lhs, rhs) => same_width("bvslt", lhs, rhs, Ast::mk_bvslt),
            Bvule(lhs, rhs) => same_width("bvule", lhs, rhs, Ast::mk_bvule),
            Bvsle(lhs, rhs) => same_width("bvsle", lhs, rhs, Ast::mk_bvsle),
            Bvuge(lhs, rhs) => same_width("bvuge", lhs, rhs, Ast::mk_bvuge),
            Bvsge(lhs, rhs) => same_width("bvsge", lhs, rhs, Ast::mk_bvsge),
            Bvugt(lhs, rhs) => same_width("bvugt", lhs, rhs, Ast::mk_bvugt),
            Bvsgt(lhs, rhs) => same_width("bvsgt", lhs, rhs, Ast::mk_bvsgt),
            Extract(hi, lo, _) => operand(0).extract(*hi, *lo),
            ZeroExtend(i, _) => operand(0).zero_extend(*i),
            SignExtend(i, _) => operand(0).sign_extend(*i),
            Bvshl(lhs, rhs) => same_width("bvshl", lhs, rhs, Ast::mk_bvshl),
            Bvlshr(lhs, rhs) => same_width("bvlshr", lhs, rhs, Ast::mk_bvlshr),
            Bvashr(lhs, rhs) => same_width("bvashr", lhs, rhs, Ast::mk_bvashr),
            Concat(_, _) => Ast::mk_concat(&operand(0), &operand(1)),
            Ite(_, _, _) => operand(0).ite(&operand(1), &operand(2)),
            App(f, _) => {
                let fd = rebindings.iter().find_map(|binding| match binding {
                    EntryRebinding::Function(symbol, fd) if f == symbol => Some(fd),
                    _ => None,
                }).or_else(|| self.func_decls.get(f)).expect("翻译调用时必须存在函数声明");
                Ast::mk_app(fd, operands.iter().map(Translated::raw))
            }
            Select(_, _) => Ast::mk_select(&operand(0), &operand(1)),
            Store(_, _, _) => {
                Ast::mk_store(&operand(0), &operand(1), &operand(2))
            }
            Distinct(_) => Ast::mk_distinct(self.ctx, operands.iter().map(Translated::raw)),
            &FPConstant(c, ebits, sbits) => {
                use smtlib::FPConstant::*;
                match c {
                    NaN => Ast::mk_fpa_nan(self.ctx, ebits, sbits),
                    Inf { negative } => Ast::mk_fpa_inf(self.ctx, ebits, sbits, negative),
                    Zero { negative } => Ast::mk_fpa_zero(self.ctx, ebits, sbits, negative),
                }
            }
            FPRoundingMode(rm) => {
                use smtlib::FPRoundingMode::*;
                match rm {
                    RoundNearestTiesToEven => Ast::mk_fpa_round_nearest_ties_to_even(self.ctx),
                    RoundNearestTiesToAway => Ast::mk_fpa_round_nearest_ties_to_away(self.ctx),
                    RoundTowardPositive => Ast::mk_fpa_round_toward_positive(self.ctx),
                    RoundTowardNegative => Ast::mk_fpa_round_toward_negative(self.ctx),
                    RoundTowardZero => Ast::mk_fpa_round_toward_zero(self.ctx),
                }
            }
            FPUnary(op, _) => {
                use smtlib::FPUnary::*;
                match op {
                    Abs => Ast::mk_fpa_abs(&operand(0)),
                    Neg => Ast::mk_fpa_neg(&operand(0)),
                    IsNormal => Ast::mk_fpa_is_normal(&operand(0)),
                    IsSubnormal => Ast::mk_fpa_is_subnormal(&operand(0)),
                    IsZero => Ast::mk_fpa_is_zero(&operand(0)),
                    IsInfinite => Ast::mk_fpa_is_infinite(&operand(0)),
                    IsNaN => Ast::mk_fpa_is_nan(&operand(0)),
                    IsNegative => Ast::mk_fpa_is_negative(&operand(0)),
                    IsPositive => Ast::mk_fpa_is_positive(&operand(0)),
                    FromIEEE(ebits, sbits) => Ast::mk_fpa_to_fp_bv(&operand(0), *ebits, *sbits),
                    ToIEEE(..) => Ast::mk_fpa_to_ieee_bv(&operand(0)),
                }
            }
            FPRoundingUnary(op, _, _) => {
                use smtlib::FPRoundingUnary::*;
                match op {
                    Sqrt => Ast::mk_fpa_sqrt(&operand(0), &operand(1)),
                    RoundToIntegral => Ast::mk_fpa_round_to_integral(&operand(0), &operand(1)),
                    Convert(ebits, sbits) => {
                        Ast::mk_fpa_to_fp_float(&operand(0), &operand(1), *ebits, *sbits)
                    }
                    FromSigned(ebits, sbits) => {
                        Ast::mk_fpa_to_fp_signed(&operand(0), &operand(1), *ebits, *sbits)
                    }
                    FromUnsigned(ebits, sbits) => {
                        Ast::mk_fpa_to_fp_unsigned(&operand(0), &operand(1), *ebits, *sbits)
                    }
                    ToSigned(sz) => Ast::mk_fpa_to_sbv(&operand(0), &operand(1), *sz),
                    ToUnsigned(sz) => Ast::mk_fpa_to_ubv(&operand(0), &operand(1), *sz),
                }
            }
            FPBinary(op, _, _) => {
                use smtlib::FPBinary::*;
                match op {
                    Rem => Ast::mk_fpa_rem(&operand(0), &operand(1)),
                    Min => Ast::mk_fpa_min(&operand(0), &operand(1)),
                    Max => Ast::mk_fpa_max(&operand(0), &operand(1)),
                    Leq => Ast::mk_fpa_leq(&operand(0), &operand(1)),
                    Lt => Ast::mk_fpa_lt(&operand(0), &operand(1)),
                    Geq => Ast::mk_fpa_geq(&operand(0), &operand(1)),
                    Gt => Ast::mk_fpa_gt(&operand(0), &operand(1)),
                    Eq => Ast::mk_fpa_eq(&operand(0), &operand(1)),
                }
            }
            FPRoundingBinary(op, _, _, _) => {
                use smtlib::FPRoundingBinary::*;
                match op {
                    Add => Ast::mk_fpa_add(&operand(0), &operand(1), &operand(2)),
                    Sub => Ast::mk_fpa_sub(&operand(0), &operand(1), &operand(2)),
                    Mul => Ast::mk_fpa_mul(&operand(0), &operand(1), &operand(2)),
                    Div => Ast::mk_fpa_div(&operand(0), &operand(1), &operand(2)),
                }
            }
            FPfma(_, _, _, _) => Ast::mk_fpa_fma(
                &operand(0),
                &operand(1),
                &operand(2),
                &operand(3),
            ),
        };
        Ok::<_, std::convert::Infallible>(Translated::Owned(rewrite::apply(ast, rewrite::BvRewrite::default())))
        }).unwrap().into_owned()
    }

    /// 正常执行中，定义可持有操作数当前的 AST，将化简延后到结果首次被读取时。
    fn definition_ast(&self, exp: &Exp<Sym>) -> Ast<'ctx> {
        let rewrite_definition = || self.replay_mode == ReplayMode::None && self.ctx.has_unbounded_rewriting();
        if matches!(exp, Exp::Not(_) | Exp::And(..) | Exp::Or(..)) && rewrite_definition() {
            let operand = |exp: &Exp<Sym>| match exp {
                Exp::Var(sym) => Some(self.constant_binding(*sym).unwrap().current_ast()),
                Exp::Bool(value) => Some(Ast::mk_bool(self.ctx, *value)),
                _ => None,
            };
            // 布尔组合保留相同的操作数绑定。构造中间守卫时交给最终消费者统一化简。
            match exp {
                Exp::Not(inner) => {
                    if let Some(value) = operand(inner) {
                        return value.mk_not();
                    }
                }
                Exp::And(lhs, rhs) | Exp::Or(lhs, rhs) => {
                    if let (Some(lhs), Some(rhs)) = (operand(lhs), operand(rhs)) {
                        return if matches!(exp, Exp::And(..)) { lhs.mk_and(&rhs) } else { lhs.mk_or(&rhs) };
                    }
                }
                _ => unreachable!(),
            }
        }
        if let Exp::Ite(guard, left, right) = exp {
            if self.def_attrs.is_sail_bitvector() && rewrite_definition() {
                // 外层只保存位向量分支。首次读取整个数据值时再一起化简嵌套选择链。
                let data = |exp: &Exp<Sym>| {
                    if let Exp::Var(sym) = exp {
                        let current = self.constant_binding(*sym).unwrap().current_ast();
                        if current.rewrite_kind(decl_kind::ITE) {
                            return current;
                        }
                    }
                    self.translate_exp(exp)
                };
                let ast = self.translate_exp(guard).ite(&data(left), &data(right));
                return rewrite::apply(ast, rewrite::BvRewrite::default());
            }
        }
        if let Exp::Extract(hi, lo, operand) = exp {
            if let Exp::Var(sym) = operand.as_ref() {
                if rewrite_definition() {
                    let value = self.constant_binding(*sym).unwrap().current_ast();
                    if let Some(zero) = value.zero_extension_slice(*hi, *lo) {
                        return zero;
                    }
                }
            }
        }
        self.translate_exp(exp)
    }

    fn assertion_ast(&self, exp: &Exp<Sym>, buffered: bool) -> Ast<'ctx> {
        #[cfg(test)]
        ASSERTION_TRANSLATIONS.set(ASSERTION_TRANSLATIONS.get() + 1);
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::ReplayAssert,
        );
        let _ = &cost_scope;
        crate::executor::stats::region_cost::count(crate::executor::stats::region_cost::Category::ReplayAssert, 1, 0);
        // 只有直接交给原生求解器的断言只消费真值。缓冲断言还要供事务、
        // 结构查询和重放读取；有界上下文也保留原来的化简及失败行为。
        let arm_entry = self.replay_mode == ReplayMode::ArmEntry;
        let native = !arm_entry && self.ctx.has_unbounded_rewriting();
        let mut ast = match dedup::literal(exp).filter(|_| native) {
            Some((sym, positive)) => {
                let value = self.constant_binding(sym).unwrap().current_ast();
                if positive {
                    value
                } else {
                    value.mk_not()
                }
            }
            None if native && buffered => self.translate_exp_with_replay(exp, true),
            None => self.translate_exp(exp),
        };
        if !native && (!arm_entry || self.replay_assertions.is_none()) {
            ast.simplify();
        }
        ast
    }

    fn z3_assert(&mut self, exp: &Exp<Sym>) {
        let ast = self.assertion_ast(exp, false);
        self.publish_assertion(ast);
    }

    fn publish_assertion(&mut self, ast: Ast<'ctx>) {
        if let Some(assertions) = &mut self.replay_assertions {
            assertions.push(ast);
        } else if self.replay_mode == ReplayMode::Checkpoint {
            self.native_assertions.push(ast);
        } else {
            self.sync_arm_entry_z3();
            self.assert_native(ast);
        }
    }

    fn assert_native(&mut self, ast: Ast<'ctx>) {
        let lowered =
            unsafe { rewrite::narrow::lower_with_prefix(self.ctx, &[ast.z3_ast], self.native_assertion_asts()) };
        self.install_native(ast, lowered.as_ref().map(|terms| &terms[0]));
    }

    fn install_native(&mut self, ast: Ast<'ctx>, lowered: Option<&Ast<'ctx>>) {
        let assertion = lowered.unwrap_or(&ast).z3_ast;
        unsafe { Z3_solver_assert(self.ctx.z3_ctx, self.z3_solver, assertion) };
        self.native_assertions.push(ast);
        #[cfg(test)]
        if let Some(run) = TEST_AFTER_NATIVE_ASSERT.take() {
            run();
        }
    }

    // 主求解器即使停止改写也必须装入全部原式，不能留下只安装了一部分的检查点。
    fn install_native_assertions(&self, roots: &[Z3_ast], prefix: impl Iterator<Item = Z3_ast>) {
        unsafe {
            let lowered = rewrite::narrow::lower_with_prefix(self.ctx, roots, prefix);
            for (index, &original) in roots.iter().enumerate() {
                let assertion = lowered.as_ref().map_or(original, |terms| terms[index].z3_ast);
                Z3_solver_assert(self.ctx.z3_ctx, self.z3_solver, assertion);
            }
        }
    }

    pub fn get_enum(&mut self, id: Name, size: usize) -> EnumId {
        if let Some(enumeration) = self.enums.enums.get(&id) {
            assert_eq!(enumeration.consts.len(), size, "枚举类型的成员数量冲突");
        } else {
            self.add(Def::DefineEnum(id, size));
        }
        EnumId { id }
    }

    fn record_assertion(&mut self, exp: &Exp<Sym>, entry: Option<&arm_replay::EntryExpression>) {
        if self.def_attrs.is_guard_abbreviation() {
            let (symbol, guard) = abbreviation_parts(exp);
            // 只沿原守卫选 RAM 和汇合值，原生绑定仍为独立常量。
            let mut metadata = self.decls[&symbol].join.clone();
            if let Some(entry) = entry {
                let frozen = entry.self_references.then(|| self.frozen_choice_operand(symbol));
                metadata.defer_guard_relation(self.ctx, entry.exp.guard(), frozen);
            } else {
                metadata.set_guard_relation(self.choice_guard(guard));
            }
            self.bind_join_metadata(symbol, metadata);
        } else if self.def_attrs.is_value_abbreviation() {
            let (symbol, old) = abbreviation_parts(exp);
            let Exp::Var(old) = old else { unreachable!("值缩写必须保留原定义符号") };
            self.bind_join_metadata(symbol, self.decls[old].join.clone());
        }
        self.knowledge.constrain();
        self.asserts_since_check += 1;
        self.clear_stashed_model();
        if cfg!(feature = "smtperf") {
            let vars = exp.variables();
            for v1 in vars.iter() {
                for v2 in vars.iter() {
                    if v1 != v2 {
                        self.performance_info.add_var_edge(v1, v2)
                    }
                }
            }
        }
    }

    /// 重放时调用方须保证 def 借自 replay 的封存事件。
    unsafe fn add_internal(
        &mut self,
        def: &Def,
        info: SourceLoc,
        replay: Option<(arm_replay::ReplayEvent<'_, B>, &mut join_selection::EntrySelectorIndex<'ctx>)>,
    ) -> Option<arm_replay::ReplayDefinition> {
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::Definitions,
        );
        let _ = &cost_scope;
        match def {
            Def::Assert(exp) => {
                let value_abbreviation = self.def_attrs.is_value_abbreviation();
                let (entry, inputs) = replay.map_or((None, None), |(replay, _)| {
                    // exp 由当前重放事件的断言借出。
                    let (entry, inputs) =
                        unsafe { replay.expression(exp, value_abbreviation, &self.floating_point_seen) };
                    (Some(entry), inputs)
                });
                self.record_assertion(exp, entry.as_ref());
                // 活动保存点只缓冲断言，查询通过 assumptions 看到它们；
                // Z3 push/pop 只承载臂条件，回滚不会留下臂内约束。
                if let Some(entry) = entry {
                    self.defer_arm_entry_assertion(entry.exp);
                } else if self.savepoints.is_empty() {
                    self.z3_assert(exp)
                }
                return inputs;
            }
            Def::DeclareConst(v, ty) => {
                if query::floating_type(ty) {
                    self.floating_point_seen.set(true);
                }
                self.performance_info.add_var_node(*v, info);
                let fd = FuncDecl::new(self.ctx, *v, &self.enums, &[], ty, &self.symbol_namer);
                self.bind_constant(*v, ConstBinding::new(Ast::mk_constant(&fd), false, false));
                if self.def_attrs.is_sail_bitvector() {
                    self.tag_bitvector(*v);
                }
            }
            Def::DeclareFun(v, arg_tys, result_ty) => {
                if arg_tys.iter().any(query::floating_type) || query::floating_type(result_ty) {
                    self.floating_point_seen.set(true);
                }
                if cfg!(feature = "smtperf") {
                    self.performance_info.add_var_node(*v, info);
                }
                let fd = FuncDecl::new(self.ctx, *v, &self.enums, arg_tys, result_ty, &self.symbol_namer);
                if self.func_decls.contains_key(v) {
                    self.freeze_arm_entry_binding(*v, true);
                }
                let previous = self.func_decls.insert(*v, fd);
                if previous.is_some() {
                    self.clear_call_memo();
                    self.invalidate_deferred_prefix();
                    self.knowledge.constrain();
                    self.clear_stashed_model();
                }
                if self.tracks_declarations() {
                    let op = if let Some(previous) = previous {
                        self.declaration_undo.functions.push(previous);
                        DeclarationUndoOp::RestoreFunction(*v)
                    } else {
                        DeclarationUndoOp::RemoveFunction(*v)
                    };
                    self.declaration_undo.ops.push(op);
                }
            }
            Def::DefineConst(v, exp) => {
                if cfg!(feature = "smtperf") {
                    self.performance_info.add_var_node(*v, info);
                    for used in exp.variables().iter() {
                        self.performance_info.add_var_edge(v, used);
                        self.performance_info.add_var_edge(used, v)
                    }
                }
                // 翻译时冻结操作数的绑定，重放保留未折叠的原始表达式。
                let (binding, definition) = if let Some((replay, selector_index)) = replay {
                    // exp 由当前重放事件的定义借出。
                    let (entry, definition) = unsafe { replay.expression(exp, true, &self.floating_point_seen) };
                    let previous = entry.self_references && self.decls.contains_key(v);
                    let frozen = previous.then(|| self.frozen_choice_operand(*v));
                    let rebinding =
                        frozen.as_ref().map(|operand| arm_replay::EntryRebinding::Constant(*v, operand.native.clone()));
                    let metadata = self.defer_join_metadata(*v, &entry, frozen, selector_index);
                    let mut binding = ConstBinding::deferred(self.ctx, entry.exp, rebinding);
                    binding.join = metadata;
                    (binding, definition)
                } else {
                    let join = self.def_attrs.is_join_choice();
                    let relation = self.choice_relation(exp, join);
                    let ast = self.definition_ast(exp);
                    let keep_replay = self.replay_mode == ReplayMode::ArmEntry && self.replay_assertions.is_some();
                    let mut metadata = self.eager_join_metadata(exp, join, &ast);
                    metadata.set_guard_relation(relation);
                    // 活动事务的义务前缀共享上一锚点的原生合取。重放沿用普通定义绑定。
                    let raw_prefix = !self.savepoints.is_empty() && self.def_attrs.is_deferred_prefix();
                    let mut binding = ConstBinding::new(ast, !raw_prefix, keep_replay);
                    binding.join = metadata;
                    (binding, None)
                };
                self.bind_constant(*v, binding);
                if self.def_attrs.is_sail_bitvector() {
                    self.tag_bitvector(*v);
                }
                return definition;
            }
            Def::DefineEnum(name, size) => {
                assert!(*size > 0, "枚举类型至少需要一个成员");
                if let Some(enumeration) = self.enums.enums.get(name) {
                    assert_eq!(enumeration.consts.len(), *size, "枚举类型的成员数量冲突");
                } else {
                    // Keep enum sort names deterministic across checkpoint replay.
                    // Member constructor names do not need to be stable: get_ast
                    // matches constructors through recognizers from the model
                    // value's own sort.
                    let members: Vec<Sym> = (0..*size).map(|_| self.fresh()).collect();
                    self.enums.add_enum(*name, &members, &self.symbol_namer);
                    if self.replay_assertions.is_some() || self.arm_entry_z3.replaying {
                        self.declaration_undo.ops.push(DeclarationUndoOp::RemoveEnum(*name));
                    } else if let Some(enums) = &mut self.arm_body_enums {
                        enums.push(*name);
                    }
                }
            }
        }
        None
    }

    pub fn length(&self, v: Sym) -> Option<u32> {
        let sort = self.constant_binding(v)?.sort();
        let ctx = self.ctx.z3_ctx;
        unsafe { (Z3_get_sort_kind(ctx, sort) == SortKind::BV).then(|| Z3_get_bv_sort_size(ctx, sort)) }
    }

    pub fn is_bool(&self, v: Sym) -> bool {
        let sort = self.constant_binding(v).expect("布尔类型查询必须引用已声明符号").sort();
        unsafe { Z3_get_sort_kind(self.ctx.z3_ctx, sort) == SortKind::Bool }
    }

    pub(crate) fn enum_domain(&self, symbol: Sym) -> Option<Vec<Exp<Sym>>> {
        let Ty::Enum(enum_id) = self.scalar_sort(symbol)? else { return None };
        let count = self.enums.enums[&enum_id.to_name()].consts.len();
        Some((0..count).map(|member| Exp::Enum(EnumMember { enum_id, member })).collect())
    }

    /// 只读查询标量 sort，供原语准入和复合值结构检查复用。
    pub(crate) fn scalar_sort(&self, v: Sym) -> Option<Ty> {
        let sort = self.constant_binding(v)?.sort();
        self.sort_type(sort, false)
    }

    /// 汇合计划也需要查询内存数组的索引和元素类型。
    pub(crate) fn constant_sort(&self, v: Sym) -> Option<Ty> {
        let sort = self.constant_binding(v)?.sort();
        self.sort_type(sort, true)
    }

    fn sort_type(&self, sort: Z3_sort, include_arrays: bool) -> Option<Ty> {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            match Z3_get_sort_kind(ctx, sort) {
                SortKind::Bool => Some(Ty::Bool),
                SortKind::BV => Some(Ty::BitVec(Z3_get_bv_sort_size(ctx, sort))),
                SortKind::FloatingPoint => Some(Ty::Float(Z3_fpa_get_ebits(ctx, sort), Z3_fpa_get_sbits(ctx, sort))),
                SortKind::RoundingMode => Some(Ty::RoundingMode),
                SortKind::Datatype => self.enums.enums.iter().find_map(|(name, enumeration)| {
                    (enumeration.sort == sort).then_some(Ty::Enum(EnumId::from_name(*name)))
                }),
                SortKind::Array if include_arrays => Some(Ty::Array(
                    Box::new(self.sort_type(Z3_get_array_sort_domain(ctx, sort), true)?),
                    Box::new(self.sort_type(Z3_get_array_sort_range(ctx, sort), true)?),
                )),
                _ => None,
            }
        }
    }

    pub fn is_bitvector(&mut self, v: Sym) -> bool {
        self.constant_binding(v)
            .is_some_and(|binding| unsafe { Z3_get_sort_kind(self.ctx.z3_ctx, binding.sort()) == SortKind::BV })
    }

    pub fn with_def_attrs<F, A>(&mut self, attrs: DefAttrs, f: F) -> A
    where
        F: FnOnce(&mut Self) -> A,
    {
        let old_attrs = self.def_attrs;
        self.def_attrs = attrs;
        let x = f(self);
        self.def_attrs = old_attrs;
        x
    }

    pub fn set_def_attrs(&mut self, attrs: DefAttrs) {
        self.def_attrs = attrs
    }

    pub fn clear_def_attrs(&mut self) {
        self.def_attrs = DefAttrs::default()
    }

    pub fn add(&mut self, def: Def) {
        self.add_with_location(def, SourceLoc::unknown());
    }

    pub fn add_with_location(&mut self, def: Def, info: SourceLoc) {
        self.add_event(Event::Smt(def, self.def_attrs, info));
    }

    pub fn declare_const(&mut self, ty: Ty, info: SourceLoc) -> Sym {
        let sym = self.fresh();
        self.add_with_location(Def::DeclareConst(sym, ty), info);
        sym
    }

    pub fn define_const(&mut self, exp: Exp<Sym>, info: SourceLoc) -> Sym {
        let sym = self.fresh();
        self.add_with_location(Def::DefineConst(sym, exp), info);
        sym
    }

    pub(crate) fn guard_needs_abbreviation(&self, guard: &Exp<Sym>) -> bool {
        match guard {
            Exp::Bool(_) => false,
            Exp::Var(sym) => {
                let ast = self.constant_binding(*sym).unwrap().current_ast();
                ast.get_bool_value().is_none() && !ast.is_open_branch_atom()
            }
            _ => true,
        }
    }

    /// 用独立的原生布尔常量保存到达条件。DefineConst 会把原生表达式内联到每次引用。
    pub(crate) fn abbreviate_guard(&mut self, guard: Exp<Sym>, info: SourceLoc) -> Sym {
        let symbol = self.declare_const(Ty::Bool, info);
        let equality = Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(guard));
        self.add_event(Event::Smt(Def::Assert(equality), DefAttrs { attrs: 16 }, info));
        symbol
    }

    /// 冻结跨段携带的非原子标量。断言的右侧仍供投影和重放读取。
    pub(crate) fn abbreviate_value(&mut self, source: Sym, info: SourceLoc) -> Option<Sym> {
        // 入口重放保存的是原始表达式；片内新建的绑定沿用串行边界处的当前 AST。
        let binding = self.constant_binding(source).unwrap();
        let ast = if source.id < self.arm_entry_end { binding.ast() } else { binding.current_ast() };
        let z3 = self.ctx.z3_ctx;
        if unsafe { !Z3_is_app(z3, ast.z3_ast) || Z3_get_app_num_args(z3, Z3_to_app(z3, ast.z3_ast)) == 0 } {
            return None;
        }
        let ty = self.scalar_sort(source)?;
        let symbol = if self.is_sail_bitvector(source) {
            let Ty::BitVec(width) = ty else { unreachable!("位向量标记必须对应位向量类型") };
            self.declare_bitvector(width, info)
        } else {
            self.declare_const(ty, info)
        };
        let equality = Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(Exp::Var(source)));
        self.add_event(Event::Smt(Def::Assert(equality), DefAttrs { attrs: 32 }, info));
        Some(symbol)
    }

    pub fn declare_bitvector(&mut self, width: u32, info: SourceLoc) -> Sym {
        self.with_def_attrs(self.def_attrs.sail_bitvector(), |solver| solver.declare_const(Ty::BitVec(width), info))
    }

    pub fn define_bitvector(&mut self, exp: Exp<Sym>, info: SourceLoc) -> Sym {
        self.with_def_attrs(self.def_attrs.sail_bitvector(), |solver| solver.define_const(exp, info))
    }

    /// 与历史定义一样冻结原始操作数，首次读取新定义时再整体化简。
    pub(crate) fn with_raw_operands<T>(&mut self, define: impl FnOnce(&mut Self) -> T) -> T {
        let previous = self.replay_mode;
        if previous == ReplayMode::None {
            self.replay_mode = ReplayMode::History;
        }
        let result = define(self);
        self.replay_mode = previous;
        result
    }

    fn tracks_declarations(&self) -> bool {
        !self.savepoints.is_empty() || self.replay_assertions.is_some() || self.arm_entry_z3.replaying
    }

    fn bind_constant(&mut self, sym: Sym, binding: ConstBinding<'ctx>) {
        let Err(binding) = self.decls.try_insert(sym, binding) else {
            if self.tracks_declarations() {
                self.declaration_undo.ops.push(DeclarationUndoOp::RemoveConstant(sym));
            }
            return;
        };
        // 冻结时读取完整声明表，随后原位替换旧绑定。
        self.clear_call_memo();
        self.freeze_arm_entry_binding(sym, false);
        let previous = std::mem::replace(self.decls.get_mut(&sym).unwrap(), binding);
        // 改绑可能改变缓冲断言的含义，清除已有见证。
        self.invalidate_deferred_prefix();
        self.knowledge.constrain();
        self.clear_stashed_model();
        if self.tracks_declarations() {
            self.declaration_undo.constants.push(previous);
            self.declaration_undo.ops.push(DeclarationUndoOp::RestoreConstant(sym));
        }
    }

    fn bind_join_metadata(&mut self, symbol: Sym, metadata: join_selection::JoinMetadata<'ctx>) {
        let arm = self.arm_entry_z3.replaying || self.arm_body_enums.is_some();
        if arm {
            let latest = self
                .declaration_undo
                .ops
                .iter()
                .rev()
                .find(|op| !matches!(op, DeclarationUndoOp::ClearBitvector(sym) if *sym == symbol));
            if !matches!(latest, Some(DeclarationUndoOp::RemoveConstant(sym)) if *sym == symbol) {
                let references = |exp: &Exp<Sym>| matches!(exp, Exp::Var(sym) if *sym == symbol);
                self.freeze_join_metadata(symbol, references, false);
                self.freeze_own_join_metadata(symbol);
            }
        }
        let previous = std::mem::replace(&mut self.decls.get_mut(&symbol).unwrap().join, metadata);
        if arm && self.tracks_declarations() {
            self.declaration_undo.join_metadata.push(previous);
            self.declaration_undo.ops.push(DeclarationUndoOp::RestoreJoinMetadata(symbol));
        }
    }

    fn tag_bitvector(&mut self, sym: Sym) {
        if self.sail_bitvectors.insert(sym) && self.tracks_declarations() {
            self.declaration_undo.ops.push(DeclarationUndoOp::ClearBitvector(sym));
        }
    }

    /// 标记已有位向量，并同步定义属性，使检查点重放保留类别。
    pub fn mark_bitvector(&mut self, sym: Sym) {
        assert!(self.length(sym).is_some(), "只能标记已定义的位向量");
        if self.is_sail_bitvector(sym) {
            return;
        }
        let defines_sym = |event: &Event<B>| event.defines_const(sym);
        if let Some(savepoint) = self.savepoints.last_mut() {
            if let Some(offset) =
                self.transaction_events[savepoint.events_len..].iter().map(Arc::as_ref).rposition(defines_sym)
            {
                let index = savepoint.events_len + offset;
                self.invalidate_error_snapshot(index);
                let Event::Smt(_, attrs, _) = Arc::make_mut(&mut self.transaction_events[index]) else {
                    unreachable!()
                };
                *attrs = attrs.sail_bitvector();
                self.tag_bitvector(sym);
            } else {
                // 不支持改写本层之外的定义属性：这会修改父层或已发布的日志，
                // 无法通过本层缓冲回滚。因此保留 invalid，而非拒绝普通 Assert。
                savepoint.invalid = true;
            }
            return;
        }
        let committed = self.committed_transaction_events.range();
        if !committed.is_empty()
            && (self.trace.head[committed].iter().any(defines_sym)
                || self.trace.projected.iter().flat_map(|segment| segment.iter()).any(defines_sym))
        {
            self.detach_committed_events();
        }
        self.trace.mark_bitvector(sym);
        self.tag_bitvector(sym);
    }

    pub fn is_sail_bitvector(&self, sym: Sym) -> bool {
        self.sail_bitvectors.contains(&sym)
    }

    pub fn choice(&mut self, exp1: Exp<Sym>, exp2: Exp<Sym>, info: SourceLoc) -> Sym {
        use Exp::*;
        let b = self.declare_const(Ty::Bool, info);
        self.define_const(Ite(Box::new(Var(b)), Box::new(exp1), Box::new(exp2)), info)
    }

    pub fn assert_eq(&mut self, lhs: Exp<Sym>, rhs: Exp<Sym>) {
        self.add(Def::Assert(Exp::Eq(Box::new(lhs), Box::new(rhs))))
    }

    pub fn assert(&mut self, exp: Exp<Sym>) {
        self.add(Def::Assert(exp))
    }

    /// 翻译和改写不发布事件。中断时丢弃未提交的后缀，已提交的每条断言与执行迹同步。
    pub fn assert_batch(&mut self, assertions: Vec<Exp<Sym>>) -> Result<(), ExecError> {
        // 事务由最外层提交，错误叶翻译器由调用方消费。两者已有各自的缓冲。
        if !self.savepoints.is_empty() || self.replay_assertions.is_some() {
            for exp in assertions {
                check_interruptible_query()?;
                self.assert(exp);
            }
            return check_interruptible_query();
        }

        let mut batch = Vec::with_capacity(assertions.len());
        let mut roots = Vec::with_capacity(assertions.len());
        for exp in &assertions {
            check_interruptible_query()?;
            let ast = self.assertion_ast(exp, false);
            roots.push(ast.z3_ast);
            batch.push(ast);
        }
        check_interruptible_query()?;
        if roots.is_empty() {
            return Ok(());
        }
        if !self.sync_arm_entry_z3() {
            return Err(ExecError::ProgramStopped);
        }
        let lowered = unsafe { rewrite::narrow::lower_native_batch(self.ctx, &roots, self.native_assertion_asts()) };
        for (index, (exp, ast)) in assertions.into_iter().zip(batch).enumerate() {
            check_interruptible_query()?;
            self.install_native(ast, lowered.as_ref().map(|terms| &terms[index]));
            self.record_assertion(&exp, None);
            self.push_trace_event(Event::Smt(Def::Assert(exp), self.def_attrs, SourceLoc::unknown()), None);
        }
        check_interruptible_query()
    }

    pub(crate) fn assert_sail_condition(&mut self, exp: Exp<Sym>) {
        let mut attrs = self.def_attrs;
        if self.region_queries_deferred() {
            attrs.attrs |= DefAttrs::SAIL_ASSERTION;
        }
        self.add_event(Event::Smt(Def::Assert(exp), attrs, SourceLoc::unknown()));
    }

    pub fn cycle_count(&mut self) {
        self.cycles += 1;
        self.add_event(Event::Cycle);
        self.logical_arms.mark_cycle(&self.transaction_events);
    }

    pub fn get_cycle_count(&self) -> i128 {
        self.cycles
    }

    fn add_event_internal(&mut self, input: EventInput<'_, 'ctx, B>) -> Option<arm_replay::ReplayDefinition> {
        let (event, replay) = match input {
            EventInput::Recorded(event) => (event, None),
            EventInput::ArmEntry(replay, selectors) => (replay.event(), Some((replay, selectors))),
        };
        if let Event::Smt(def, attrs, info) = event {
            #[cfg(test)]
            REPLAY_SMT_EVENTS.set(REPLAY_SMT_EVENTS.get() + 1);
            // 重放时 event 直接取自 replay，且 def 借自同一事件。
            self.with_def_attrs(*attrs, |solver| unsafe { solver.add_internal(def, *info, replay) })
        } else {
            None
        }
    }

    pub(crate) fn replay_events(&mut self, events: &[Event<B>]) {
        self.replay_mode = ReplayMode::History;
        for event in events {
            self.add_event(event.clone());
        }
        self.replay_mode = ReplayMode::None;
    }

    /// 保存点内的全部事件共用缓冲出口；只有最外层提交才发布到迹。
    pub fn add_event(&mut self, event: Event<B>) {
        self.add_event_with_guard(event, None);
    }

    /// 事件自身的条件随保存点提交，与各层逻辑臂守卫合取。
    pub(crate) fn add_event_with_guard(&mut self, mut event: Event<B>, guard: Option<Exp<Sym>>) {
        assert!(guard.is_none() || event.has_trace_guard());
        // 所有携带执行值的事件在入迹前展开向量，定义与事件落在同一事务。
        let mut materialize = |value: &mut Val<B>| {
            crate::primop_util::materialize_overlays(value, self, SourceLoc::unknown())
                .expect("已验证的向量写日志必须能在事件出口展开");
        };
        match &mut event {
            Event::Guarded(..) => panic!("文本执行迹的守卫包装不能加入求解器"),
            Event::ReadReg(_, _, value)
            | Event::WriteReg(_, _, value)
            | Event::AssumeReg(_, _, value)
            | Event::Instr(value)
            | Event::Branch { address: value }
            | Event::AddressAnnounce { address: value } => materialize(value),
            Event::Abstract { args, return_value, .. }
            | Event::AssumeFun { args, return_value, .. }
            | Event::UseFunAssumption { args, return_value, .. } => {
                for value in args {
                    materialize(value);
                }
                materialize(return_value);
            }
            Event::ReadMem { value, read_kind, address, tag_value, .. }
            | Event::WriteMem { data: value, write_kind: read_kind, address, tag_value, .. } => {
                materialize(read_kind);
                materialize(address);
                materialize(value);
                if let Some(tag) = tag_value {
                    materialize(tag);
                }
            }
            Event::Smt(..)
            | Event::Fork(..)
            | Event::Merge(..)
            | Event::Cycle
            | Event::Function { .. }
            | Event::ScenarioJoinProbe { .. }
            | Event::MarkReg { .. }
            | Event::Assume(_) => (),
        }
        if !self.savepoints.is_empty() {
            self.add_buffered_event(Arc::new(event));
            if let Some(guard) = guard {
                *self.transaction_event_guards.last_mut().unwrap() = Some(EventGuard::new(guard));
            }
            return;
        }
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::EventBuffer,
        );
        let _ = &cost_scope;
        self.add_event_internal(EventInput::Recorded(&event));
        self.push_trace_event(event, guard);
    }

    fn push_trace_event(&mut self, event: Event<B>, guard: Option<Exp<Sym>>) {
        if let Some(prefix) = &mut self.finite_prefix {
            let trace = finite_domain::TraceEvents::new(&self.trace);
            prefix.push(self.trace.checkpoints, self.trace.head.len(), &event, &trace, &[], None);
        }
        if let Some(guard) = guard {
            self.trace.event_guards.push((self.trace.head.len(), EventGuard::new(guard)));
        }
        self.trace.push_event(event);
    }

    /// 在活动事务中重放并保存已经展开执行值的事件。片后缀和错误叶可共同持有它。
    fn add_buffered_event(&mut self, event: Arc<Event<B>>) {
        debug_assert!(!self.savepoints.is_empty());
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::EventBuffer,
        );
        let _ = &cost_scope;
        self.add_event_internal(EventInput::Recorded(&event));
        if !matches!(event.as_ref(), Event::Smt(..))
            || !self.transaction_invalid()
            || matches!(event.as_ref(), Event::Smt(Def::DefineEnum(..), ..))
        {
            if let Some(prefix) = &mut self.finite_prefix {
                let trace = finite_domain::TraceEvents::new(&self.trace);
                prefix.push(
                    finite_domain::BUFFERED,
                    self.transaction_events.len(),
                    &event,
                    &trace,
                    &self.transaction_events,
                    None,
                );
            }
            if let Some(footprint) = &mut self.transaction_footprint {
                footprint.push(&event);
            }
            self.logical_arms.record_event(&event);
            self.transaction_events.push(event);
            self.transaction_event_guards.push(None);
        } else if let Some(prefix) = &mut self.finite_prefix {
            // 即使失效保存点不记录 SMT 事件，add_event_internal 仍可能修改符号绑定。
            prefix.invalidate_candidates();
        }
    }

    pub(crate) fn observe_scenario_join_probe(&mut self, name: Name) {
        if SCENARIO_JOIN_PROBES.get().is_some_and(|probes| probes.contains(&name)) {
            let occurrence = SCENARIO_JOIN_PROBE_ID.fetch_add(1, Ordering::Relaxed);
            self.add_event(Event::ScenarioJoinProbe { name, occurrence });
        }
    }

    pub fn trace_call(&mut self, name: Name) {
        self.add_event(Event::Function { name, call: true })
    }

    pub fn trace_return(&mut self, name: Name) {
        self.add_event(Event::Function { name, call: false })
    }

    // pub fn reset(&mut self, mut vars: HashSet<Sym, ahash::RandomState>) {
    //     let start = std::time::Instant::now();
    //     unsafe {
    //         Z3_solver_reset(self.ctx.z3_ctx, self.z3_solver)
    //     }

    //     let mut edges = Vec::new();
    //     let root = self.vars.add_node(Sym::from_u32(u32::MAX));
    //     for var in vars.iter().cloned().chain(self.memory_vars.iter().cloned()) {
    //         let Some(in_frame) = self.var_nodes.get(&var) else { continue };
    //         edges.push(self.vars.update_edge(root, *in_frame, ()));
    //     }

    //     let mut dfs = Dfs::new(&self.vars, root);
    //     while let Some(node) = dfs.next(&self.vars) {
    //         vars.insert(*self.vars.node_weight(node).unwrap());
    //     }

    //     let mut current_head = &self.trace.head;
    //     let mut current_tail = self.trace.tail.as_ref();
    //     let mut total = 0;
    //     let mut removed = 0;
    //     let mut totalv = 0;
    //     let mut removedv = 0;
    //     loop {
    //         'outer: for def in current_head.iter().rev() {
    //             match def {
    //                 Event::Smt(Def::Assert(exp), _, _) => {
    //                     total += 1;
    //                     for var in exp.variables() {
    //                         if vars.contains(&var) {
    //                             let ast = self.translate_exp(exp);
    //                             unsafe {
    //                                 Z3_solver_assert(self.ctx.z3_ctx, self.z3_solver, ast.z3_ast);
    //                             }
    //                             continue 'outer
    //                         }
    //                     }
    //                     removed += 1;
    //                 }
    //                 Event::Smt(Def::DeclareConst(v, _), _, _) => {
    //                     totalv += 1;
    //                     if !vars.contains(v) {
    //                         self.func_decls.remove(v);
    //                         removedv += 1;
    //                     }
    //                 }
    //                 _ => (),
    //             }
    //         }
    //         match current_tail {
    //             Some(trace) => {
    //                 current_head = &trace.head;
    //                 current_tail = trace.tail.as_ref();
    //             }
    //             None => break,
    //         }
    //     };

    //     for edge in edges {
    //         self.vars.remove_edge(edge);
    //     }
    //     self.vars.remove_node(root);

    //     self.reset_duration = self.reset_duration + start.elapsed();
    //     log!(log::VERBOSE, format!("Spent {:?} resetting {} {}", self.reset_duration, removed as f32 / total as f32, removedv as f32 / totalv as f32));
    // }

    fn replay(&mut self, num: usize, trace: Arc<Option<Trace<B>>>, interruptible: bool) -> Result<(), SmtError> {
        // Some extra work would be required to replay on top of
        // another trace, so until we need to do that we'll check it's
        // empty:
        assert!(self.trace.checkpoints == 0 && self.trace.head.is_empty());
        let mut checkpoints = Vec::with_capacity(num);
        let mut next = &*trace;
        loop {
            match next {
                None => break,
                Some(tr) => {
                    if interruptible {
                        z3_timeout::check_build_budget()?;
                    }
                    checkpoints.push(tr);
                    next = &*tr.tail
                }
            }
        }
        assert!(checkpoints.len() == num);
        let trace_events = trace.as_ref().as_ref().map(finite_domain::TraceEvents::new);
        for (segment, trace) in checkpoints.into_iter().rev().enumerate() {
            for (offset, event) in trace.head_events().enumerate() {
                if interruptible {
                    z3_timeout::check_build_budget()?;
                }
                self.add_event_internal(EventInput::Recorded(event));
                if let Some(prefix) = &mut self.finite_prefix {
                    prefix.push(segment, offset, event, trace_events.as_ref().unwrap(), &[], None);
                }
            }
        }
        self.trace.checkpoints = num;
        self.trace.set_tail(trace);
        Ok(())
    }

    pub fn from_checkpoint(ctx: &'ctx Context, point: Checkpoint<B>) -> Self {
        Self::new(ctx).restore_checkpoint(point, ReplayMode::History, false).unwrap()
    }

    /// 可中断地按原始顺序重放变异历史，保留普通见证的求解器配置。
    pub fn try_from_checkpoint(ctx: &'ctx Context, point: Checkpoint<B>) -> Result<Self, ExecError> {
        check_interruptible_query()?;
        let solver = Self::new(ctx).restore_checkpoint(point, ReplayMode::History, true).map_err(ExecError::Smt)?;
        check_interruptible_query()?;
        Ok(solver)
    }

    /// 竞争认证只需判定给定输入，允许联合改写整个基础层。非中断版 `from_randomized_witness_checkpoint`
    /// 仍逐条提交，以免改变固定种子锁定测试中求解器选择的代表值。
    pub fn from_checkpoint_for_scan(ctx: &'ctx Context, point: Checkpoint<B>) -> Result<Self, SmtError> {
        z3_timeout::check_query()?;
        let solver = Self::new(ctx).restore_checkpoint(point, ReplayMode::Checkpoint, true)?;
        z3_timeout::check_query()?;
        Ok(solver)
    }

    /// 可中断地按单次批量基础层缩窄恢复检查点。外层软时限到期或整场停止时提前中止。
    pub fn try_from_checkpoint_for_scan(ctx: &'ctx Context, point: Checkpoint<B>) -> Result<Self, ExecError> {
        z3_timeout::check_build_budget().map_err(ExecError::Smt)?;
        let solver = Self::new(ctx).restore_checkpoint(point, ReplayMode::Checkpoint, true).map_err(ExecError::Smt)?;
        z3_timeout::check_build_budget().map_err(ExecError::Smt)?;
        Ok(solver)
    }

    /// 从检查点恢复并启用随机相位求解器，使同一条 SAT 路径在不同种子下可抽样出不同的具体模型。
    pub fn from_randomized_witness_checkpoint(ctx: &'ctx Context, point: Checkpoint<B>, seed: u64) -> Self {
        Self::new_for_randomized_witness(ctx, seed).restore_checkpoint(point, ReplayMode::History, false).unwrap()
    }

    /// 可中断的随机见证恢复，走单次批量基础层缩窄。中断时丢弃未完成的求解器。
    pub fn try_from_randomized_witness_checkpoint(
        ctx: &'ctx Context,
        point: Checkpoint<B>,
        seed: u64,
    ) -> Result<Self, ExecError> {
        z3_timeout::check_build_budget().map_err(ExecError::Smt)?;
        let solver = Self::new_for_randomized_witness(ctx, seed)
            .restore_checkpoint(point, ReplayMode::Checkpoint, true)
            .map_err(ExecError::Smt)?;
        z3_timeout::check_build_budget().map_err(ExecError::Smt)?;
        Ok(solver)
    }

    /// 场景观测核对定义形状，按执行时的消费次序构造未求解的断言集。
    pub fn from_observation_checkpoint(ctx: &'ctx Context, point: Checkpoint<B>) -> Self {
        Self::new(ctx).restore_checkpoint(point, ReplayMode::None, false).unwrap()
    }

    #[cfg(test)]
    pub(crate) fn from_arm_checkpoint(ctx: &'ctx Context, point: Checkpoint<B>) -> Self {
        Self::new(ctx).restore_arm_checkpoint(point, false).unwrap()
    }

    fn restore_arm_checkpoint(self, point: Checkpoint<B>, interruptible: bool) -> Result<Self, SmtError> {
        let mut solver = self.restore_checkpoint(point, ReplayMode::ArmEntry, interruptible)?;
        solver.arm_entry_end = solver.next_var;
        Ok(solver)
    }

    fn restore_checkpoint(
        mut self,
        Checkpoint { num, next_var, trace, cycles, witnesses }: Checkpoint<B>,
        replay_mode: ReplayMode,
        interruptible: bool,
    ) -> Result<Self, SmtError> {
        self.replay_mode = replay_mode;
        self.replay(num, trace, interruptible)?;
        self.replay_mode = ReplayMode::None;
        if replay_mode == ReplayMode::Checkpoint {
            // 全部根同属不可撤销的基础层。共享一次代入和位宽缩减，原始断言仍按迹顺序保留。
            let mut roots = Vec::with_capacity(self.native_assertions.len());
            for root in self.native_assertion_asts() {
                if interruptible {
                    z3_timeout::check_build_budget()?;
                }
                if let Some(error) = z3_timeout::expired_bool_proof() {
                    return Err(error);
                }
                roots.push(root);
            }
            // 扫描求解器尚未交给调用方，安装中断时连同已提交的部分一起丢弃。
            if !unsafe { rewrite::narrow::assert_all(self.ctx, self.z3_solver, &roots) } {
                if interruptible {
                    z3_timeout::check_build_budget()?;
                }
                z3_timeout::check_query()?;
                return Err(SmtError::ProgramStopped);
            }
        }
        self.next_var = next_var;
        self.cycles = cycles;
        if replay_mode != ReplayMode::None {
            self.remember_witness_pool(&witnesses);
        }
        Ok(self)
    }

    pub fn exploration_on_unknown(&self) -> Option<crate::config::PathFailureAction> {
        (!self.ctx.config.validation).then_some(self.ctx.config.solver_options.on_unknown)
    }

    pub fn check_sat_with(&mut self, exp: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        self.check_sat_with_strategy(exp, info, query::QueryPurpose::General)
    }

    /// 已处理的范围条件无需立即发出反例查询。
    pub(crate) fn range_check_handled(&mut self, condition: &Exp<Sym>, info: SourceLoc) -> bool {
        matches!(condition, Exp::Bool(true))
            || self.defer_safety_check(condition, "range_obligation", info)
            || self.no_smt_safety(condition, info)
    }

    /// 整数转换及向量边界证明复用完整查询与超时机制；default使用同Config/种子的新solver。
    /// 活动臂条件、已发布断言和缓冲断言全部保留，Sat也仍是原上下文的反例。
    pub(crate) fn check_sat_with_for_range(&mut self, exp: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        self.check_sat_with_strategy(exp, info, query::QueryPurpose::RangeProof)
    }

    pub(crate) fn bool_proof_expired(&self) -> bool {
        self.bool_proof_expired
    }

    /// 布尔恒值及推演可行性证明：复杂目标按成本选择完整快照，其余复用原查询。
    pub(crate) fn check_sat_with_for_bool(&mut self, exp: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        self.bool_proof_expired = false;
        if self.no_smt() {
            return Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "boolean_proof" });
        }
        self.check_sat_with_strategy(exp, info, query::QueryPurpose::BooleanProof)
    }

    fn check_sat_with_strategy(
        &mut self,
        exp: &Exp<Sym>,
        info: SourceLoc,
        purpose: query::QueryPurpose<'_>,
    ) -> SmtResult {
        self.check_sat_with_target(exp, info, purpose, None)
    }

    fn check_sat_with_target(
        &mut self,
        exp: &Exp<Sym>,
        info: SourceLoc,
        purpose: query::QueryPurpose<'_>,
        target: Option<Ast<'ctx>>,
    ) -> SmtResult {
        // 逻辑限时还覆盖原生检查之前的证明和返回后的收尾，超时导出时仍需保留用途。
        let _query_scope = crate::executor::stats::region_progress::QueryScope::fallback(purpose.label());
        self.run_logical_query(
            info,
            SmtOperation::CheckSatAssuming,
            || SmtDumpRequest::CheckSatWith(exp.clone()),
            None,
            |solver, started| {
                let mut budget = None;
                let result = solver.check_sat_with_target_inner(exp, info, purpose, target, started, || {
                    budget = z3_timeout::OptionalBoolProof::start(info);
                });
                if budget.is_none() {
                    return result;
                }
                if result == Error(SmtError::ProgramStopped) || crate::executor::program_control::stopping() {
                    return Error(SmtError::ProgramStopped);
                }
                let Some(error) = z3_timeout::expired_bool_proof() else { return result };
                // 外层逻辑查询仍会检查自己的截止时间。中断的前缀和未验真的见证不能复用。
                solver.bool_proof_expired = true;
                solver.last_check_sat = false;
                solver.asserts_since_check = 0;
                #[cfg(has_bitwuzla)]
                {
                    solver.bitwuzla_boolean = None;
                }
                Unproven(error)
            },
        )
    }

    fn check_sat_with_target_inner(
        &mut self,
        exp: &Exp<Sym>,
        info: SourceLoc,
        purpose: query::QueryPurpose<'_>,
        target: Option<Ast<'ctx>>,
        started: Instant,
        start_bool_proof: impl FnOnce(),
    ) -> SmtResult {
        if self.no_smt() {
            return Error(self.no_smt_cannot_continue("mandatory_query", info));
        }
        let boolean_proof = matches!(purpose, query::QueryPurpose::BooleanProof);
        let deferred_boolean = self.deferred_region_queries && boolean_proof;
        let deferred = || Unproven(SmtError::DeferredQuery { source_loc: info, purpose: purpose.label() });
        // 反证到期和没有有限上界都可能返回 None。到期后不能继续联合投影或发起原生检查。
        let finite_bool = |solver: &mut Self| {
            let truth = solver.finite_domain_bool(exp);
            if let Some(deadline) = z3_timeout::query_deadline().filter(|deadline| Instant::now() >= deadline.until) {
                if let Some(error) = deadline.deferred() {
                    return Err(Unproven(error));
                }
                return Err(solver.logical_timeout(
                    info,
                    SmtOperation::CheckSatAssuming,
                    deadline,
                    SmtDumpRequest::CheckSatWith(exp.clone()),
                ));
            }
            Ok(truth)
        };
        if self.deferred_region_queries && !self.ordinary_region_resume_queries && !deferred_boolean {
            self.note_deferred_mandatory_query(purpose.label(), info, true);
            return deferred();
        }
        // 有限域只能证明目标不可满足，目标恒真仍不能证明路径可满足。
        let finite_proof = |solver: &Self, truth: Option<bool>| {
            if truth.map_or_else(|| solver.finite_domain_predicate_impossible(exp), |truth| !truth) {
                Unsat
            } else {
                deferred()
            }
        };
        #[cfg(test)]
        if let Some(reason) = test_queries::take_unknown_reason(info) {
            return Error(z3_query_error(info, Duration::ZERO, None, reason.into(), false));
        }

        self.performance_info.start();

        let original_condition = match purpose {
            query::QueryPurpose::EntryBranchFeasibility(original) => original,
            _ => None,
        };
        // 已有见证满足当前全部已发布及缓冲断言。仅在同一见证把新增条件
        // 求值为 true 时复用 Sat；false 或非具体结果仍走完整求解，绝不据此判 Unsat。
        let cached_result = |solver: &mut Self| {
            let cached = solver.cached_bool_value(exp).and_then(|value| match (value, original_condition) {
                (Some(true), Some(original)) => solver.cached_bool_value(original),
                _ => Ok(value),
            });
            match cached {
                Ok(Some(true)) => {
                    solver.last_check_sat = true;
                    solver.asserts_since_check = 0;
                    solver.performance_info.assign_cost(exp);
                    Some(Sat)
                }
                Ok(_) => None,
                Err(ExecError::ProgramStopped) => Some(Error(SmtError::ProgramStopped)),
                Err(ExecError::Smt(error)) => Some(Error(error)),
                Err(error) => panic!("布尔条件模型求值失败: {error}"),
            }
        };
        if boolean_proof {
            if let Some(result) = cached_result(self) {
                return result;
            }
            // 只让已有见证的快速求值沿用外层时限。翻译、化简、见证修补和推导共用一次预算。
            start_bool_proof();
            if let Err(error) = z3_timeout::check_query() {
                return Error(error);
            }
        }

        // 先做无上下文的等价化简，恒假目标不必反复求解整个路径。
        // 恒真目标仍检查当前断言集，不能把不可满足的路径当作 Sat。
        let translation = WorkTimer::start(WorkKind::TargetTranslate);
        let group_target =
            matches!(purpose, query::QueryPurpose::ExitObligationGroup).then(|| target.as_ref().unwrap().clone());
        // 目标化简可能把旋转比较拆成高位等式和低位比较；同时保留化简前的目标供见证试值与扁平查询核验。
        let original_target = target.unwrap_or_else(|| self.translate_exp(exp));
        if deferred_boolean {
            // 惰性作用域保留进入臂时的原生表达式。重算条件与活动守卫互斥时直接判死。
            let mut guards = self.transaction_condition_scopes.iter().rev().flatten().peekable();
            if guards.peek().is_some() {
                let opposite = original_target.mk_not();
                if guards.any(|guard| unsafe { Z3_is_eq_ast(self.ctx.z3_ctx, guard.z3_ast, opposite.z3_ast) }) {
                    return Unsat;
                }
            }
            // 复杂目标的联合有限域投影可能展开大量输入组合。Bitwuzla 按已有快照条件
            // 选择复杂目标，再由 flat_query 判断完整前提的规模和可降低性。
            if SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
                || !purpose.requests_snapshot(self, &original_target)
            {
                return match finite_bool(self) {
                    Ok(truth) => finite_proof(self, truth),
                    Err(result) => result,
                };
            }
        }
        let mut ast = original_target.clone();
        if !ast.simplify() {
            return Error(z3_timeout::expired_bool_proof().unwrap_or(SmtError::ProgramStopped));
        }
        drop(translation);
        let prefix_arithmetic =
            matches!(purpose, query::QueryPurpose::BooleanProof | query::QueryPurpose::BranchFeasibility);
        let overlap = if prefix_arithmetic {
            prefix_range::OverlapTarget::new(&original_target).or_else(|| prefix_range::OverlapTarget::new(&ast))
        } else {
            None
        };
        let unsimplified_target = (original_target.z3_ast != ast.z3_ast).then_some(&original_target);
        // 投影恒真时仍须核验投影前的构造子条件。
        if let Some(value) = ast.get_bool_value().filter(|&value| !value || original_condition.is_none()) {
            let result = if value && deferred_boolean {
                deferred()
            } else if value {
                self.check_sat_for_exit(info, false, None, unsimplified_target)
            } else {
                self.last_check_sat = false;
                self.asserts_since_check = 0;
                Unsat
            };
            self.performance_info.assign_cost(exp);
            return result;
        }

        // 普通任务的已发布原生断言只会增长。事务的临时条件和工作线程
        // 重放的入口前提可以撤销，因此它们的证明不进入此表。
        let reusable_range = matches!(purpose, query::QueryPurpose::RangeProof)
            && self.savepoints.is_empty()
            && self.arm_body_enums.is_none();
        if reusable_range && self.range_refutations.iter().any(|entry| entry.z3_ast == ast.z3_ast) {
            self.record_check_result(&Unsat, self.z3_solver);
            self.performance_info.assign_cost(exp);
            return Unsat;
        }

        if !boolean_proof {
            if let Some(result) = cached_result(self) {
                return result;
            }
        }

        let pending = self.transaction_assertions();
        if let Err(error) = z3_timeout::check_query() {
            return Error(error);
        }
        let mut assumptions: Vec<_> = pending.iter().map(|ast| ast.z3_ast).collect();
        let current_targets = [ast.z3_ast, original_target.z3_ast];
        let current_targets = &current_targets[..1 + usize::from(unsimplified_target.is_some())];
        if (matches!(purpose, query::QueryPurpose::EntryBranchFeasibility(_))
            || (self.transaction_depth() > 0
                && matches!(purpose, query::QueryPurpose::BranchFeasibility | query::QueryPurpose::General)))
            && self.branch_prefix_refutes(current_targets, &assumptions)
        {
            self.record_check_result(&Unsat, self.z3_solver);
            self.performance_info.assign_cost(exp);
            return Unsat;
        }
        if matches!(purpose, query::QueryPurpose::PrefixGroupFeasibility)
            && self.with_witness_terms(&assumptions, |terms| {
                let premises: Vec<_> =
                    terms.iter().map(|&term| unsafe { witness_shadow::owned_ast(self.ctx, term) }).collect();
                arm_error_proof::proves_dead(&ast, &premises)
            })
        {
            self.record_check_result(&Unsat, self.z3_solver);
            self.performance_info.assign_cost(exp);
            return Unsat;
        }
        // 原条件作为必真项，化简后的投影仍是见证修补的目标。
        let unprojected = original_condition.map(|condition| self.translate_exp(condition));
        let unprojected = unprojected.as_ref().filter(|original| original.z3_ast != ast.z3_ast);
        if let Some(original) = unprojected {
            assumptions.push(original.z3_ast);
        }
        let witness_target =
            unsimplified_target.filter(|target| unprojected.is_none_or(|original| original.z3_ast != target.z3_ast));
        if let Some(original) = witness_target {
            assumptions.push(original.z3_ast);
        }
        assumptions.push(ast.z3_ast);
        if self.witness_fast_sat(
            &assumptions,
            matches!(
                purpose,
                query::QueryPurpose::EntryBranchFeasibility(_) | query::QueryPurpose::PrefixGroupFeasibility
            ),
            info,
            SmtOperation::CheckSatAssuming,
        ) {
            self.knowledge.literal = dedup::literal(exp);
            self.performance_info.assign_cost(exp);
            return Sat;
        }
        if witness_target.is_some() {
            assumptions.swap_remove(assumptions.len() - 2);
        }
        if matches!(purpose, query::QueryPurpose::EntryBranchFeasibility(None))
            && self.branch_boolean_literal_refuted(&ast, &assumptions[..pending.len()])
        {
            self.record_check_result(&Unsat, self.z3_solver);
            self.performance_info.assign_cost(exp);
            return Unsat;
        }
        let entry_branch = matches!(purpose, query::QueryPurpose::EntryBranchFeasibility(_));
        let compound_entry = entry_branch && {
            let guard = if original_target.rewrite_kind(decl_kind::NOT) {
                original_target.rewrite_args().pop().unwrap()
            } else {
                original_target.clone()
            };
            [decl_kind::AND, decl_kind::OR, decl_kind::ITE].into_iter().any(|kind| guard.rewrite_kind(kind))
        };
        if compound_entry
            || matches!(
                purpose,
                query::QueryPurpose::General
                    | query::QueryPurpose::BooleanProof
                    | query::QueryPurpose::BranchFeasibility
            )
        {
            if self.repair_boolean_target_witness(&ast, Some(&original_target), &assumptions) {
                self.knowledge.literal = dedup::literal(exp);
                self.performance_info.assign_cost(exp);
                return Sat;
            }
            if let Err(error) = z3_timeout::check_query() {
                return Error(error);
            }
        }
        // 入口只使用反证，维持后续投影求解的原假设集。
        let entry_split_bound =
            entry_branch && unsafe { prefix_range::negated_split_bound(self.ctx.z3_ctx, ast.z3_ast).is_some() };
        let derived = if entry_split_bound || prefix_arithmetic {
            let terms = self.native_assertion_asts().chain(assumptions.iter().copied());
            match finite_domain::singleton::boolean_proof_assumptions(self.ctx, terms, overlap.as_ref()) {
                finite_domain::singleton::SingletonOutcome::Assumptions(derived) => {
                    if entry_split_bound {
                        Vec::new()
                    } else {
                        derived
                    }
                }
                finite_domain::singleton::SingletonOutcome::Contradiction => {
                    if crate::executor::program_control::stopping() {
                        return Error(SmtError::ProgramStopped);
                    }
                    self.record_check_result(&Unsat, self.z3_solver);
                    self.performance_info.assign_cost(exp);
                    return Unsat;
                }
                finite_domain::singleton::SingletonOutcome::Stopped => {
                    return Error(z3_timeout::expired_bool_proof().unwrap_or(SmtError::ProgramStopped));
                }
            }
        } else {
            Vec::new()
        };
        let fresh_prefix_solver = purpose.uses_fresh_prefix_solver(self, &ast);
        if fresh_prefix_solver {
            if let Some(result) = self.refute_prefix_arithmetic(&ast, &assumptions[..pending.len()], info) {
                self.record_check_result(&result, self.z3_solver);
                self.performance_info.assign_cost(exp);
                return result;
            }
        }
        if matches!(purpose, query::QueryPurpose::EntryBranchFeasibility(_)) {
            if let Some(result) = self.check_delivered_branch(&ast, &assumptions, exp, info) {
                if result == Sat {
                    self.knowledge.literal = dedup::literal(exp);
                }
                self.performance_info.assign_cost(exp);
                return result;
            }
        }
        use witness_shadow::WitnessOutcome::{Expired, Hit, Missed};
        let witness = if matches!(
            purpose,
            query::QueryPurpose::EntryBranchFeasibility(_) | query::QueryPurpose::PrefixGroupFeasibility
        ) {
            self.repeated_field_witness(Some(&ast), &assumptions, started, info)
        } else {
            Missed
        };
        let result = match (witness, &purpose) {
            (Hit(result), _) => Some(result),
            (Missed, query::QueryPurpose::EntryBranchFeasibility(original)) => {
                self.entry_branch_witness(&ast, &assumptions[..pending.len()], *original, info)
            }
            (Missed | Expired, _) => None,
        };
        if let Some(result) = result {
            if result == Sat {
                self.knowledge.literal = dedup::literal(exp);
            }
            self.performance_info.assign_cost(exp);
            return result;
        }
        let targets = [original_target.z3_ast, unprojected.unwrap_or(&original_target).z3_ast];
        let targets = &targets[..1 + usize::from(unprojected.is_some())];
        if unprojected.is_some() {
            assumptions.swap_remove(assumptions.len() - 2);
        }

        let snapshot_requested = deferred_boolean || purpose.requests_snapshot(self, &ast);
        let flat_mode = purpose.flat_query_mode(self, snapshot_requested, &assumptions[..pending.len()]);
        // 单个比较对象的有限域可以直接反证。不要为大目标展开多输入联合投影。
        let boolean = matches!(flat_mode, Some(query::FlatQueryMode::BooleanProof));
        let finite = if boolean {
            match finite_bool(self) {
                Ok(truth) => truth,
                Err(result) => return result,
            }
        } else {
            None
        };
        if finite == Some(false) {
            self.record_check_result(&Unsat, self.z3_solver);
            self.performance_info.assign_cost(exp);
            return Unsat;
        }
        let flat_plan = if let Some(mode) = flat_mode {
            match self.prepare_flat_query(&assumptions, &derived, mode) {
                Ok(plan) => plan,
                Err(error) => return Error(error),
            }
        } else {
            None
        };
        // 整式构造期间就可能启动试探。大目标和大前缀同时命中时也只申请一份许可。
        let flat_prefix = flat_plan.is_some() && matches!(purpose, query::QueryPurpose::PrefixGroupFeasibility);
        let prefix_search = if fresh_prefix_solver || flat_prefix {
            let deadline = z3_timeout::query_deadline();
            match query::HEAVY_QUERIES.acquire_until(deadline.map(|deadline| deadline.until)) {
                Ok(Some(search)) => Some(search),
                Ok(None) => {
                    return self.logical_timeout(
                        info,
                        SmtOperation::CheckSatAssuming,
                        deadline.expect("有截止时间的准入等待才会超时"),
                        SmtDumpRequest::CheckSatWith(exp.clone()),
                    );
                }
                Err(error) => return Error(error),
            }
        } else {
            None
        };
        let flat_query = if let Some(plan) = flat_plan {
            match self.run_flat_query(&assumptions, pending.len(), unsimplified_target, info, plan) {
                Ok(Some(query::FlatQuery::ProvenUnsat)) => {
                    self.performance_info.assign_cost(exp);
                    return Unsat;
                }
                Ok(Some(query::FlatQuery::VerifiedSat)) => {
                    self.knowledge.literal = dedup::literal(exp);
                    self.performance_info.assign_cost(exp);
                    return Sat;
                }
                Ok(Some(query::FlatQuery::Complete(query))) => Some(query),
                Ok(None) => None,
                Err(error) => return Error(error),
            }
        } else {
            None
        };
        let flat = flat_query.is_some();
        // 延迟区域只提前执行可降低的整式，不在主求解器上发起增量检查。
        if deferred_boolean && !flat {
            return finite_proof(self, finite);
        }
        let sat_query = if !flat
            && matches!(
                purpose,
                query::QueryPurpose::EntryBranchFeasibility(_) | query::QueryPurpose::ExitObligationGroup
            ) {
            match self.sat_lowering_query(Some(&ast), &assumptions) {
                Ok(query) => query,
                Err(error) => return Error(error),
            }
        } else {
            None
        };
        let lowered = flat || sat_query.is_some();
        let query = if let Some(query) = flat_query.or(sat_query) {
            query
        } else {
            let built = if fresh_prefix_solver {
                if crate::executor::stats::region_progress::needs_footprint() {
                    self.profile_query_footprint(&assumptions, pending.len());
                }
                // 大型前缀认证的原生搜索状态随本次查询释放，Sat 模型照常缓存。
                self.independent_query(&assumptions)
            } else {
                self.query_solver(&assumptions, pending.len(), snapshot_requested)
            };
            match built {
                Ok(query) => query,
                Err(error) => return Error(error),
            }
        };
        let diagnostic_dump = self.diagnostic_query_dump(exp);
        // 已降低的完整查询只运行一次，诊断也不再补做同上下文对照或局部求解。
        let diagnostic_pair = !lowered && diagnostic_dump.as_ref().is_some_and(dump::wants_same_context_pair);
        let diagnostic_before = diagnostic_pair.then(|| self.diagnostic_solver_stats(query.z3_solver));
        let diagnostic_formula = diagnostic_pair.then(|| self.region_query_complete(&assumptions, None).0);
        let shadow = if lowered { None } else { self.shadow_probe(&assumptions) };
        let budget_profile = if matches!(&purpose, query::QueryPurpose::BooleanProof) && self.transaction_depth() > 0 {
            proof_profile::Token::begin(self.ctx, query.z3_solver)
        } else {
            None
        };
        let diagnostic_started = diagnostic_dump.as_ref().map(|_| Instant::now());
        let resource_budget = query.resource_budget();
        let depth0 = self.depth0_probe(&assumptions, info, SmtOperation::CheckSatAssuming);
        let selection = group_target
            .as_ref()
            .filter(|_| !query.assumptions(&assumptions).is_empty())
            .map(|group| query.select_obligation_group(group));
        if let Some(selection) = &selection {
            assumptions.pop().unwrap();
            assumptions.extend(selection.assumptions.iter().map(|term| term.z3_ast));
        }
        let native_assumptions = query.assumptions(&assumptions);
        let augmented;
        let native_assumptions = if flat || derived.is_empty() {
            native_assumptions
        } else {
            // 快照也只在本次检查接收推论，原生和可复用查询的断言都保持原样。
            augmented =
                native_assumptions.iter().copied().chain(derived.iter().map(|term| term.z3_ast)).collect::<Vec<_>>();
            &augmented
        };
        let lowered_assumptions =
            unsafe { rewrite::narrow::lower_with_prefix(self.ctx, native_assumptions, self.native_assertion_asts()) };
        let narrowed;
        let native_assumptions = if let Some(terms) = &lowered_assumptions {
            narrowed = terms.iter().map(|term| term.z3_ast).collect::<Vec<_>>();
            &narrowed
        } else {
            native_assumptions
        };
        let check_started = Instant::now();
        let native = if lowered {
            query.check_lowered(SmtOperation::CheckSatAssuming, native_assumptions, info)
        } else {
            self.check_assumptions_with_witness_locks(query.z3_solver, native_assumptions, targets, info, false)
        };
        let check_elapsed = check_started.elapsed();
        if let Some(depth0) = depth0 {
            depth0.finish(native.unwrap_or(Z3_L_UNDEF));
        }
        let z3_result = match native {
            Ok(result) => result,
            Err(Z3TimeoutError::ProgramStopped) => return Error(SmtError::ProgramStopped),
            Err(Z3TimeoutError::Interrupted(limit)) => {
                if let Some(profile) = budget_profile {
                    profile.finish(Z3_L_UNDEF);
                }
                if let Some(shadow) = shadow {
                    shadow.finish(Z3_L_UNDEF);
                }
                if let Some(error) = z3_timeout::expired_bool_proof() {
                    return Unproven(error);
                }
                // 超时中断不改断言集：既有缓存模型（若有）仍满足当前断言，保持有效。
                self.last_check_sat = false;
                self.asserts_since_check = 0;
                let dump =
                    timeout_dump_from_checkpoint(self.checkpoint_snapshot(), SmtDumpRequest::CheckSatWith(exp.clone()));
                return Error(z3_timeout_error(SmtOperation::CheckSatAssuming, info, started.elapsed(), limit, dump));
            }
        };
        let result = match z3_result {
            Z3_L_TRUE => Sat,
            Z3_L_FALSE => Unsat,
            Z3_L_UNDEF => Error(query.failure(info, check_elapsed, resource_budget)),
            _ => panic!("Z3 返回无效的求解结果：{z3_result}"),
        };
        if let Some(selection) =
            selection.as_ref().filter(|_| result != Sat && result != Error(SmtError::ProgramStopped))
        {
            query.deactivate_selectors(&selection.selectors);
        }
        if let Some(profile) = budget_profile {
            profile.finish(z3_result);
        }
        if let Some(shadow) = shadow {
            shadow.finish(z3_result);
        }
        if let Some(mut point) = diagnostic_dump {
            point["kind"] = serde_json::json!("query_replay_result");
            point["check_milliseconds"] =
                serde_json::json!(diagnostic_started.unwrap().elapsed().as_secs_f64() * 1000.0);
            point["result"] = serde_json::json!(if z3_result == Z3_L_TRUE {
                "sat"
            } else if z3_result == Z3_L_FALSE {
                "unsat"
            } else {
                "unknown"
            });
            if let Some(assertions) = diagnostic_formula {
                point["original_statistics_before"] = diagnostic_before.unwrap();
                point["original_statistics_after"] = self.diagnostic_solver_stats(query.z3_solver);
                point["original_uses_main_solver"] = serde_json::json!(query.z3_solver == self.z3_solver);
                point["fresh_same_context"] = self.diagnostic_fresh_query(&assertions, 1000);
            }
            eprintln!("{point}");
        }
        // 增量布尔查询必须核对完整前提和化简前的目标，验真通过后才能复用见证。
        let recorded = if boolean && flat && result == Sat {
            query.record_complete_sat(self, &assumptions, &derived, unsimplified_target)
        } else {
            query.record_result(self, &result)
        };
        if let Err(error) = recorded {
            return Error(error);
        }
        if result == Sat
            && self.transaction_depth() > 0
            && matches!(purpose, query::QueryPurpose::BranchFeasibility)
            && !self.allows_witness_search()
            && [decl_kind::AND, decl_kind::OR, decl_kind::NOT, decl_kind::ITE]
                .into_iter()
                .any(|kind| ast.rewrite_kind(kind))
        {
            // 其他求解策略仍保留推测复合分支的见证，供事务外的完整验真使用。
            if let Some(model) = self.stashed_model {
                self.shadow_witnesses.remember(model);
            }
        }
        if reusable_range && result == Unsat {
            // 保留同一路径近期复用的反例，限制跨长循环持有的 AST 数量。
            const MAX_RANGE_REFUTATIONS: usize = 32;
            if self.range_refutations.len() == MAX_RANGE_REFUTATIONS {
                drop(self.range_refutations.pop_front().unwrap());
            }
            self.range_refutations.push_back(ast);
        }
        if matches!(result, Sat) {
            self.knowledge.literal = dedup::literal(exp);
        }
        self.performance_info.assign_cost(exp);
        #[cfg(has_bitwuzla)]
        if boolean && flat {
            self.bitwuzla_boolean = query.boolean_prefix();
        }
        drop(query);
        drop(prefix_search);
        result
    }

    pub fn trace(&self) -> &Trace<B> {
        &self.trace
    }

    pub(crate) fn published_assertion_count(&self) -> usize {
        self.native_assertions.len()
    }

    pub fn check_sat(&mut self, info: SourceLoc) -> SmtResult {
        self.check_sat_for_exit(info, false, None, None)
    }

    fn check_sat_for_exit(
        &mut self,
        info: SourceLoc,
        partitioned_errors: bool,
        control: Option<Sym>,
        original_target: Option<&Ast<'ctx>>,
    ) -> SmtResult {
        self.run_logical_query(
            info,
            SmtOperation::CheckSat,
            || SmtDumpRequest::CheckSat,
            None,
            |solver, started| {
                solver.check_sat_for_exit_inner(info, partitioned_errors, control, original_target, started)
            },
        )
    }

    fn run_logical_query(
        &mut self,
        info: SourceLoc,
        operation: SmtOperation,
        request: impl FnOnce() -> SmtDumpRequest,
        explicit_limit: Option<Duration>,
        check: impl FnOnce(&mut Self, Instant) -> SmtResult,
    ) -> SmtResult {
        let started = Instant::now();
        let deadline = z3_timeout::query_deadline().or_else(|| {
            explicit_limit
                .or_else(configured_smt_operation_timeout)
                .map(|limit| z3_timeout::QueryDeadline::new(started, limit, info))
        });
        let Some(deadline) = deadline else { return check(self, started) };
        z3_timeout::with_query_deadline(deadline, || {
            if crate::executor::program_control::stopping() {
                return Error(SmtError::ProgramStopped);
            }
            if started < deadline.until {
                let result = check(self, deadline.started);
                if result == Error(SmtError::ProgramStopped) || crate::executor::program_control::stopping() {
                    return Error(SmtError::ProgramStopped);
                }
                if let Some(error) = z3_timeout::verification_error() {
                    self.last_check_sat = false;
                    self.asserts_since_check = 0;
                    return Error(error);
                }
                if Instant::now() < deadline.until || matches!(result, Error(SmtError::Z3Timeout(_))) {
                    return result;
                }
            }
            self.logical_timeout(info, operation, deadline, request())
        })
    }

    fn logical_timeout(
        &mut self,
        info: SourceLoc,
        operation: SmtOperation,
        deadline: z3_timeout::QueryDeadline,
        request: SmtDumpRequest,
    ) -> SmtResult {
        if crate::executor::program_control::stopping() {
            return Error(SmtError::ProgramStopped);
        }
        self.last_check_sat = false;
        self.asserts_since_check = 0;
        if let Some(error) = deadline.deferred() {
            return Unproven(error);
        }
        let wall = deadline.started.elapsed();
        z3_timeout::record_logical_timeout(wall);
        let checkpoint = self.checkpoint_snapshot();
        #[cfg(feature = "smt-thread-interrupt")]
        timeout_report::report_timeout(operation, info, deadline.limit, wall, || {
            let text = timeout_dump_from_checkpoint(checkpoint.clone(), request.clone())
                .materialize()
                .expect("生成超时查询的 SMT-LIB2 文本失败");
            (text.to_string(), self.diagnostic_solver_stats(self.z3_solver))
        });
        let dump = timeout_dump_from_checkpoint(checkpoint, request);
        Error(z3_timeout_error(operation, info, wall, deadline.limit, dump))
    }

    fn check_sat_for_exit_inner(
        &mut self,
        info: SourceLoc,
        partitioned_errors: bool,
        control: Option<Sym>,
        original_target: Option<&Ast<'ctx>>,
        started: Instant,
    ) -> SmtResult {
        if self.no_smt() {
            return Error(self.no_smt_cannot_continue("model_or_general_query", info));
        }
        if self.deferred_region_queries && !self.ordinary_region_resume_queries {
            self.note_deferred_mandatory_query("model_or_general", info, true);
            return Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "model_or_general" });
        }
        let query_scope = crate::executor::stats::region_progress::QueryScope::fallback("arm_close_or_general");
        if crate::executor::program_control::stopping() {
            return Error(SmtError::ProgramStopped);
        }
        // 模型缓存由新增断言、臂条件及提交/回滚统一维护，仍有效即有 Sat 见证。
        if self.has_stashed_model() {
            self.last_check_sat = true;
            self.asserts_since_check = 0;
            return Sat;
        }
        let pending = self.transaction_assertions();
        let assumptions: Vec<_> = pending.iter().map(|ast| ast.z3_ast).collect();
        if self.witness_fast_sat(&assumptions, false, info, SmtOperation::CheckSat) {
            return Sat;
        }
        if let Some(scope) = self.transaction_condition_scopes.last() {
            // 原生作用域也保留了进入臂时的 AST，正文改绑后仍使用当时的守卫。
            let guard =
                scope.clone().unwrap_or_else(|| self.native_assertions.last().expect("原生臂必须有守卫").clone());
            let repaired = self.repair_boolean_target_witness(&guard, None, &assumptions);
            if crate::executor::program_control::stopping() {
                return Error(SmtError::ProgramStopped);
            }
            if repaired {
                return Sat;
            }
        }
        if let Some(control) = control {
            if let Some(result) = self.region_exit_witness(control, &assumptions, info) {
                return result;
            }
        }
        if self.transaction_depth() == 0 {
            if let witness_shadow::WitnessOutcome::Hit(result) =
                self.repeated_field_witness(None, &assumptions, started, info)
            {
                return result;
            }
        }
        let target = original_target.map(|target| target.z3_ast);
        // 可选目标化简为恒真后仍须检查完整路径，并沿用布尔证明的原生搜索准入和截止时间。
        let purpose = if z3_timeout::optional_bool_deadline().is_some() {
            query::QueryPurpose::BooleanProof
        } else {
            query::QueryPurpose::General
        };
        let mode = purpose.flat_query_mode(self, true, &assumptions).expect("完整路径检查必须有扁平查询模式");
        let flat_query = match self.flat_query(&assumptions, pending.len(), &[], original_target, info, mode) {
            Ok(Some(query::FlatQuery::ProvenUnsat)) => return Unsat,
            Ok(Some(query::FlatQuery::VerifiedSat)) => return Sat,
            Ok(Some(query::FlatQuery::Complete(query))) => Some(query),
            Ok(None) => None,
            Err(error) => return Error(error),
        };
        let sat_query = if flat_query.is_none() && control.is_some() {
            match self.sat_lowering_query(None, &assumptions) {
                Ok(query) => query,
                Err(error) => return Error(error),
            }
        } else {
            None
        };
        let lowered = flat_query.is_some() || sat_query.is_some();
        // 已有错误叶来自具体控制片时，汇合后的正常域要同时覆盖这些互斥片。
        // 完整前提一次装入，避免增量假设使位向量首查失去预处理。
        let query = if let Some(query) = flat_query.or(sat_query) {
            query
        } else {
            let built = if partitioned_errors
                && !self.incremental_checks
                && SMT_CONFIG.get().unwrap().tactic == Tactic::Default
            {
                if crate::executor::stats::region_progress::needs_footprint() {
                    self.profile_query_footprint(&assumptions, pending.len());
                }
                self.independent_query(&assumptions)
            } else {
                self.query_solver(&assumptions, pending.len(), false)
            };
            match built {
                Ok(query) => query,
                Err(error) => return Error(error),
            }
        };
        let shadow = if lowered { None } else { self.shadow_probe(&assumptions) };
        let resource_budget = query.resource_budget();
        let depth0 = self.depth0_probe(&assumptions, info, SmtOperation::CheckSat);
        let check_started = Instant::now();
        let native = if lowered {
            query.check_lowered(SmtOperation::CheckSat, query.assumptions(&assumptions), info)
        } else {
            self.check_assumptions_with_witness_locks(
                query.z3_solver,
                query.assumptions(&assumptions),
                target.as_slice(),
                info,
                true,
            )
        };
        if let Some(depth0) = depth0 {
            depth0.finish(native.unwrap_or(Z3_L_UNDEF));
        }
        let z3_result = match native {
            Ok(result) => result,
            Err(Z3TimeoutError::ProgramStopped) => return Error(SmtError::ProgramStopped),
            Err(Z3TimeoutError::Interrupted(limit)) => {
                if let Some(shadow) = shadow {
                    shadow.finish(Z3_L_UNDEF);
                }
                if let Some(error) = z3_timeout::expired_bool_proof() {
                    return Unproven(error);
                }
                // 超时中断不改断言集：既有缓存模型（若有）仍满足当前断言，保持有效。
                self.last_check_sat = false;
                self.asserts_since_check = 0;
                let dump = timeout_dump_from_checkpoint(self.checkpoint_snapshot(), SmtDumpRequest::CheckSat);
                return Error(z3_timeout_error(SmtOperation::CheckSat, info, started.elapsed(), limit, dump));
            }
        };
        if let Some(shadow) = shadow {
            shadow.finish(z3_result);
        }
        let result = if z3_result == Z3_L_TRUE {
            Sat
        } else if z3_result == Z3_L_FALSE {
            Unsat
        } else {
            Error(query.failure(info, check_started.elapsed(), resource_budget))
        };
        if let Err(error) = query.record_result(self, &result) {
            return Error(error);
        }
        drop(query_scope);
        result
    }

    /// 记录一次 check 的结果：Sat 时缓存其模型（断言未变前可复用，见
    /// `take_stashed_model`）；同时重置断言计数。Unsat/Unknown 不会让既有
    /// 缓存失效——缓存模型满足的是当前断言集（自缓存以来没有新增
    /// `Def::Assert`），与这次探测的假设和结果无关。
    fn record_check_result(&mut self, result: &SmtResult, queried_solver: Z3_solver) {
        let ctx = self.ctx.z3_ctx;
        self.record_check_result_with(result, || unsafe { Z3_solver_get_model(ctx, queried_solver) }, |_| Ok(true))
            .unwrap();
    }

    fn record_check_result_with(
        &mut self,
        result: &SmtResult,
        get_model: impl FnOnce() -> Z3_model,
        prepare_model: impl FnOnce(Z3_model) -> Result<bool, SmtError>,
    ) -> Result<bool, SmtError> {
        let mut recorded = false;
        if matches!(result, Sat) {
            unsafe {
                let model = get_model();
                if !model.is_null() {
                    Z3_model_inc_ref(self.ctx.z3_ctx, model);
                    let mut temporary = witness_shadow::ModelCopy { ctx: self.ctx, model };
                    match prepare_model(model) {
                        Ok(true) => (),
                        rejected => {
                            // 核验失败的试片不记录检查结果。中断会作为本次检查的错误交付。
                            if rejected.is_err() {
                                self.last_check_sat = false;
                                self.asserts_since_check = 0;
                            }
                            return rejected;
                        }
                    }
                    self.clear_stashed_model();
                    self.stashed_model = Some(mem::replace(&mut temporary.model, ptr::null_mut()));
                    recorded = true;
                    // 事务回滚撤销模型的有效标记，随后仍可在完整前提上重新验真。
                    if self.transaction_depth() == 0 || self.allows_witness_search() || witness_shadow::enabled() {
                        self.shadow_witnesses.remember(model);
                    }
                }
            }
            self.knowledge.sat = true;
        }
        self.last_check_sat = matches!(result, Sat);
        self.asserts_since_check = 0;
        Ok(recorded)
    }

    fn clear_stashed_model(&mut self) {
        if let Some(model) = self.stashed_model.take() {
            unsafe { Z3_model_dec_ref(self.ctx.z3_ctx, model) }
        }
    }

    /// 最后一次 check 以来新增的 `Def::Assert` 数量（诊断/日志用）。
    pub fn asserts_since_check(&self) -> usize {
        self.asserts_since_check
    }

    /// 是否持有满足当前完整断言集的 Sat 见证；提交弱化约束时也可以保留。
    pub fn has_stashed_model(&self) -> bool {
        self.stashed_model.is_some()
    }

    /// 当前完整断言集的有效见证对布尔条件的取值；未解释变量不是假命题。
    pub(crate) fn cached_bool_value(&self, exp: &Exp<Sym>) -> Result<Option<bool>, ExecError> {
        if !self.has_stashed_model() {
            return Ok(None);
        }
        Ok(match Model::new(self).get_exp(exp)? {
            ModelVal::Exp(Exp::Bool(value)) => Some(value),
            _ => None,
        })
    }

    /// 最后一次 check 是否返回 Sat（诊断/日志用）。
    pub fn last_check_was_sat(&self) -> bool {
        self.last_check_sat
    }

    /// 取出缓存的"最近一次 Sat check"模型（所有权转移，取出后缓存为空）。
    ///
    /// 自那次 Sat check 后没有新增 `Def::Assert` 时，该模型满足当前全部
    /// 断言（`check_sat_with` 的 assumption 只会额外收紧），可直接用于取值
    /// 而不必重解。这是 `Z3_solver_get_model` 语义的强化版：后续 Unsat 探测
    /// （如 `__monomorphize` 的唯一性探测）会让 Z3 丢弃它自己的"最后模型"，
    /// 但不会使本缓存失效。
    pub fn take_stashed_model(&mut self) -> Option<Model<'_, B>> {
        // Z3_model 是裸指针（Copy），必须用 take() 真正移出，避免字段残留导致
        // 重复取出、双重 dec_ref。
        let model = self.stashed_model.take()?;
        Some(Model {
            z3_model: model,
            solver: &*self,
            ctx: self.ctx,
            complete_model: false,
            concrete_cache: HashMap::new(),
        })
    }

    /// 使用调用方的独立时限，例如具体化路径终值时的预算。
    ///
    /// 启用 `smt-thread-interrupt` 时到限会软中断 Z3，并应用已配置的超时处置策略。
    /// 未启用该特性时沿用普通求解。
    pub fn check_sat_deadline(&mut self, info: SourceLoc, deadline: Duration) -> SmtResult {
        let _query_scope = crate::executor::stats::region_progress::QueryScope::fallback("terminal_model");
        self.run_logical_query(
            info,
            SmtOperation::CheckSat,
            || SmtDumpRequest::CheckSat,
            cfg!(feature = "smt-thread-interrupt").then_some(deadline),
            |solver, started| solver.check_sat_deadline_inner(info, started),
        )
    }

    fn check_sat_deadline_inner(&mut self, info: SourceLoc, started: Instant) -> SmtResult {
        if self.no_smt() {
            return Error(self.no_smt_cannot_continue("model_query_deadline", info));
        }
        if self.deferred_region_queries && !self.ordinary_region_resume_queries {
            self.note_deferred_mandatory_query("model_or_general", info, true);
            return Unproven(SmtError::DeferredQuery { source_loc: info, purpose: "model_or_general" });
        }
        let pending = self.transaction_assertions();
        if crate::executor::program_control::stopping() {
            return Error(SmtError::ProgramStopped);
        }
        let assumptions: Vec<_> = pending.iter().map(|ast| ast.z3_ast).collect();
        if self.witness_fast_sat(&assumptions, false, info, SmtOperation::CheckSat) {
            return Sat;
        }
        let query = match self.query_solver(&assumptions, pending.len(), false) {
            Ok(query) => query,
            Err(error) => return Error(error),
        };
        let shadow = self.shadow_probe(&assumptions);
        let resource_budget = query.resource_budget();
        let depth0 = self.depth0_probe(&assumptions, info, SmtOperation::CheckSat);
        let check_started = Instant::now();
        let native = timeout_Z3_solver_check(self.ctx.z3_ctx, query.z3_solver, query.assumptions(&assumptions), info);
        if let Some(depth0) = depth0 {
            depth0.finish(native.unwrap_or(Z3_L_UNDEF));
        }
        let z3_result = match native {
            Ok(result) => result,
            Err(Z3TimeoutError::ProgramStopped) => return Error(SmtError::ProgramStopped),
            Err(Z3TimeoutError::Interrupted(limit)) => {
                if let Some(shadow) = shadow {
                    shadow.finish(Z3_L_UNDEF);
                }
                // 超时中断不改断言集：既有缓存模型（若有）仍满足当前断言，保持有效。
                self.last_check_sat = false;
                self.asserts_since_check = 0;
                let dump = timeout_dump_from_checkpoint(self.checkpoint_snapshot(), SmtDumpRequest::CheckSat);
                return Error(z3_timeout_error(SmtOperation::CheckSat, info, started.elapsed(), limit, dump));
            }
        };
        if let Some(shadow) = shadow {
            shadow.finish(z3_result);
        }
        let result = if z3_result == Z3_L_TRUE {
            Sat
        } else if z3_result == Z3_L_FALSE {
            Unsat
        } else {
            Error(query.failure(info, check_started.elapsed(), resource_budget))
        };
        self.record_check_result(&result, query.z3_solver);
        result
    }

    /// 输出当前求解器的声明与断言，供外部工具重放。
    pub fn write_smtlib(&self, mut output: impl Write) -> std::io::Result<()> {
        if z3_timeout::rewrite_stopped() || !self.sync_arm_entry_z3() {
            return Err(std::io::Error::from(std::io::ErrorKind::Interrupted));
        }
        let assertions: Vec<_> = self.native_assertion_asts().collect();
        let snapshot = self.query_from_assertions_in(self.ctx, &assertions).ok_or(std::io::ErrorKind::Interrupted)?;
        if z3_timeout::rewrite_stopped() {
            return Err(std::io::Error::from(std::io::ErrorKind::Interrupted));
        }
        unsafe {
            let text = Z3_solver_to_string(self.ctx.z3_ctx, snapshot.z3_solver);
            output.write_all(CStr::from_ptr(text).to_bytes())
        }
    }

    pub fn dump_solver(&mut self, filename: &str) {
        let file = std::fs::File::create(filename).expect("Failed to open solver dump file");
        self.write_smtlib(file).expect("Failed to write solver dump");
    }

    pub fn dump_solver_with(&mut self, filename: &str, exp: &Exp<Sym>) {
        let mut file = std::fs::File::create(filename).expect("Failed to open solver dump file");
        self.write_smtlib(&mut file).expect("Failed to write solver dump");
        writeln!(file, "{}", self.exp_to_str(exp)).expect("Failed to write exp");
    }

    pub fn exp_to_str(&mut self, exp: &Exp<Sym>) -> String {
        let ast = self.translate_exp(exp);
        let cs;
        unsafe {
            let s = Z3_ast_to_string(ast.ctx.z3_ctx, ast.z3_ast);
            cs = CStr::from_ptr(s);
        }
        cs.to_string_lossy().to_string()
    }
}

/// 清空当前线程的路径级 SMT 统计。
pub fn reset_path_smt_stats() {
    z3_timeout::reset_path_smt_stats()
}

/// 当前线程正在执行的这条路径迄今为止的 SMT 调用统计。
pub fn path_smt_stats() -> crate::timeout::SmtCallStats {
    z3_timeout::path_smt_stats()
}

pub use z3_timeout::{enable_native_check_count, native_check_count};

/// 恢复某条已调度路径的 SMT 统计快照。
pub fn restore_path_smt_stats(stats: crate::timeout::SmtCallStats) {
    z3_timeout::restore_path_smt_stats(stats)
}

/// 单次 SMT 调用的实际限时。启用线程中断且显式配置正值时才有限时。
pub fn configured_smt_operation_timeout() -> Option<std::time::Duration> {
    z3_timeout::configured_operation_timeout()
}

pub(crate) fn take_smtperf_report() -> Option<String> {
    #[cfg(feature = "smtperf")]
    {
        Some(z3_timeout::take_smtperf_report())
    }
    #[cfg(not(feature = "smtperf"))]
    None
}

pub fn checkpoint<B: BV>(solver: &mut Solver<B>) -> Checkpoint<B> {
    assert!(solver.savepoints.is_empty(), "普通任务检查点需要关闭全部保存点");
    solver.last_committed_transaction = None;
    solver.committed_transaction_events = transaction::CommittedEvents::default();
    let mut point = solver.trace.checkpoint(solver.next_var);
    point.cycles = solver.cycles;
    point.witnesses = solver.witness_pool();
    point
}

/// This function just calls Z3_finalize_memory(). It's useful because
/// by calling it before we exit, we can check whether we are leaking
/// memory while interacting with Z3 objects.
///
/// # Safety
///
/// Shoud only be called just before exiting.
pub unsafe fn finalize_solver() {
    Z3_finalize_memory()
}

pub fn z3_version() -> String {
    let cs;
    unsafe {
        let s = Z3_get_full_version();
        cs = CStr::from_ptr(s);
    }
    cs.to_string_lossy().to_string()
}

#[cfg(test)]
mod arithmetic_tests;
#[cfg(test)]
mod division_tests;
#[cfg(test)]
mod multiplication_tests;
#[cfg(test)]
mod query_tests;

#[cfg(test)]
mod tests {
    #[test]
    fn cache_roundtrip_preserves_two_slot_write_order() {
        use crate::executor::path_cache::{LinkedSegment, TracePlan, TraceReader};
        use smtlib::Exp::{Bool, Not, Var};
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let loc = SourceLoc::unknown();
        let input = solver.declare_const(Ty::Bool, loc);
        let left = Name::from_u32(10);
        let right = Name::from_u32(11);
        let write_slots = |solver: &mut Solver<B64>, value| {
            solver
                .add_event_with_guard(Event::WriteReg(left, vec![], Val::I64(value)), Some(Not(Box::new(Var(input)))));
            solver.add_event_with_guard(Event::WriteReg(right, vec![], Val::I64(value)), Some(Var(input)));
        };
        write_slots(&mut solver, 7);
        let prefix = Arc::new(TraceHead {
            memory_events: solver.trace.unsealed_head_memory_events(),
            events: mem::take(&mut solver.trace.head),
            event_guards: mem::take(&mut solver.trace.event_guards),
            memory_events_before_arm: 0,
            replay_cache: OnceLock::new(),
        });
        solver.trace.head_prefix = Some(prefix);
        let sibling = solver.trace.clone();
        write_slots(&mut solver, 9);
        let first = checkpoint(&mut solver);
        solver.trace = sibling;
        write_slots(&mut solver, 11);
        let second = checkpoint(&mut solver);

        let check = |point: Checkpoint<B64>, last| {
            for (value, register) in [(false, left), (true, right)] {
                let mut solver = Solver::from_checkpoint(&context, point.clone());
                solver.assert_eq(Var(input), Bool(value));
                assert_eq!(solver.check_sat(loc), Sat);
                let got = solver.trace().events_with_guards_rev().collect::<Vec<_>>();
                let sequence = got
                    .into_iter()
                    .rev()
                    .filter_map(|(event, guard)| match event {
                        Event::WriteReg(name, accessors, Val::I64(data)) => {
                            assert!(accessors.is_empty());
                            let guard = guard.expect("槽写必须保留守卫");
                            let mut model = Model::new(&solver);
                            match model.get_exp(guard).unwrap() {
                                ModelVal::Exp(Bool(true)) => Some((*name, *data)),
                                ModelVal::Exp(Bool(false)) => None,
                                result => panic!("下标守卫必须取具体布尔值：{result:?}"),
                            }
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(sequence, [(register, 7), (register, last)]);
            }
        };
        check(first.clone(), 9);
        check(second.clone(), 11);
        let mut plan = TracePlan::default();
        let first = plan.capture(&first);
        let second = plan.capture(&second);
        let segments: Vec<_> = plan.segments().collect();
        assert_eq!(segments.len(), 2);
        for decoded in [
            serde_json::from_slice::<Vec<LinkedSegment<B64>>>(&serde_json::to_vec(&segments).unwrap()).unwrap(),
            bincode::deserialize(&bincode::serialize(&segments).unwrap()).unwrap(),
        ] {
            let reader = TraceReader::from_linked(&decoded);
            let a = reader.restore(&first);
            let b = reader.restore(&second);
            assert!(Arc::ptr_eq(
                a.trace().as_ref().unwrap().head_prefix.as_ref().unwrap(),
                b.trace().as_ref().unwrap().head_prefix.as_ref().unwrap(),
            ));
            check(a, 9);
            check(b, 11);
        }
    }

    #[test]
    fn native_default_uses_plain_solver_and_models() {
        const CHILD: &str = "ISLA_NATIVE_DEFAULT_TEST_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "smt::tests::native_default_uses_plain_solver_and_models", "--nocapture"])
                .env(CHILD, "1")
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let found = unsafe {
            let descriptors = Z3_solver_get_param_descrs(context.z3_ctx, solver.z3_solver);
            Z3_param_descrs_inc_ref(context.z3_ctx, descriptors);
            let native = (0..Z3_param_descrs_size(context.z3_ctx, descriptors)).any(|i| {
                let name = Z3_param_descrs_get_name(context.z3_ctx, descriptors, i);
                Z3_get_symbol_kind(context.z3_ctx, name) == SymbolKind::String
                    && CStr::from_ptr(Z3_get_symbol_string(context.z3_ctx, name)).to_bytes() == b"solver2_timeout"
            });
            Z3_param_descrs_dec_ref(context.z3_ctx, descriptors);
            native
        };
        assert!(found, "Default必须是Z3原生solver，而不是同名tactic包装器");
        let info = SourceLoc::unknown();
        let enum_id = solver.get_enum(Name::from_u32(40000), 2);
        let tag = solver.declare_const(smtlib::Ty::Enum(enum_id), info);
        let byte = solver.declare_bitvector(8, info);
        let member = EnumMember { enum_id, member: 1 };
        solver.assert(smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(tag)), Box::new(smtlib::Exp::Enum(member))));
        solver.assert(smtlib::Exp::Eq(Box::new(smtlib::Exp::Var(byte)), Box::new(smtlib::bits64(0x5a, 8))));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(tag).unwrap().unwrap_exp(), smtlib::Exp::Enum(member));
        assert_eq!(model.get_var(byte).unwrap().unwrap_exp(), smtlib::bits64(0x5a, 8));
    }

    #[test]
    fn fp_div_nan_classification_avoids_arithmetic_and_matches_ieee() {
        configure_tastic(Tactic::Qfaufbv);
        for (exponent, significand) in [(3, 3), (5, 11), (8, 24), (11, 53)] {
            let context = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&context);
            let info = SourceLoc::unknown();
            let left = solver.declare_const(smtlib::Ty::Float(exponent, significand), info);
            let right = solver.declare_const(smtlib::Ty::Float(exponent, significand), info);
            let rounding = solver.declare_const(smtlib::Ty::RoundingMode, info);
            let quotient = solver.define_const(
                smtlib::Exp::FPRoundingBinary(
                    smtlib::FPRoundingBinary::Div,
                    Box::new(smtlib::Exp::Var(rounding)),
                    Box::new(smtlib::Exp::Var(left)),
                    Box::new(smtlib::Exp::Var(right)),
                ),
                info,
            );
            // 穿过DefineConst引用，覆盖真实原语调用产生的表达式形式。
            let value = solver.translate_exp(&smtlib::Exp::Var(quotient));
            let classified = solver
                .translate_exp(&smtlib::Exp::FPUnary(smtlib::FPUnary::IsNaN, Box::new(smtlib::Exp::Var(quotient))));
            let mut pending = vec![classified.z3_ast];
            let mut visited = HashSet::new();
            while let Some(ast) = pending.pop() {
                if !visited.insert(ast) {
                    continue;
                }
                unsafe {
                    if Z3_get_ast_kind(context.z3_ctx, ast) != AstKind::App {
                        continue;
                    }
                    let app = Z3_to_app(context.z3_ctx, ast);
                    let symbol = Z3_get_decl_name(context.z3_ctx, Z3_get_app_decl(context.z3_ctx, app));
                    if Z3_get_symbol_kind(context.z3_ctx, symbol) == SymbolKind::String {
                        assert_ne!(
                            CStr::from_ptr(Z3_get_symbol_string(context.z3_ctx, symbol)).to_bytes(),
                            b"fp.div",
                            "仅分类NaN的查询不应构造数值除法器"
                        );
                    }
                    pending.extend(
                        (0..Z3_get_app_num_args(context.z3_ctx, app)).map(|i| Z3_get_app_arg(context.z3_ctx, app, i)),
                    );
                }
            }
            // 小格式用原始Z3 API证明全部位型／RM；f64全域证明另存实测证据，单测覆盖IEEE边界。
            use smtlib::FPRoundingMode::*;
            if exponent == 11 {
                let bits = [
                    0,
                    0x8000000000000000,
                    1,
                    0x8000000000000001,
                    0x0010000000000000,
                    0x3ff0000000000000,
                    0xbff0000000000000,
                    0x7fefffffffffffff,
                    0x7ff0000000000000,
                    0xfff0000000000000,
                    0x7ff8000000000000,
                    0x7ff0000000000001,
                ];
                for mode in [
                    RoundNearestTiesToEven,
                    RoundNearestTiesToAway,
                    RoundTowardPositive,
                    RoundTowardNegative,
                    RoundTowardZero,
                ] {
                    for a in bits {
                        for b in bits {
                            let operand = |bits| {
                                smtlib::Exp::FPUnary(
                                    smtlib::FPUnary::FromIEEE(11, 53),
                                    Box::new(smtlib::bits64(bits, 64)),
                                )
                            };
                            let value = solver.translate_exp(&smtlib::Exp::FPRoundingBinary(
                                smtlib::FPRoundingBinary::Div,
                                Box::new(smtlib::Exp::FPRoundingMode(mode)),
                                Box::new(operand(a)),
                                Box::new(operand(b)),
                            ));
                            let reference = z3_unary_op!(Z3_mk_fpa_is_nan, value);
                            let mut agreement = value.mk_fpa_is_nan().mk_eq(&reference);
                            agreement.simplify();
                            assert!(unsafe {
                                Z3_is_eq_ast(context.z3_ctx, agreement.z3_ast, Ast::mk_bool(&context, true).z3_ast)
                            });
                        }
                    }
                }
                continue;
            }
            let modes = [None];
            for mode in modes {
                let value = match mode {
                    None => value.clone(),
                    Some(mode) => solver.translate_exp(&smtlib::Exp::FPRoundingBinary(
                        smtlib::FPRoundingBinary::Div,
                        Box::new(smtlib::Exp::FPRoundingMode(mode)),
                        Box::new(smtlib::Exp::Var(left)),
                        Box::new(smtlib::Exp::Var(right)),
                    )),
                };
                let reference = z3_unary_op!(Z3_mk_fpa_is_nan, value);
                let different = value.mk_fpa_is_nan().mk_eq(&reference).mk_not();
                unsafe {
                    let proof = new_z3_solver(context.z3_ctx, Tactic::Qffp.as_c_str(), None);
                    // 仅独立证明使用保护预算，不参与生产求解器配置。
                    let parameters = Z3_mk_params(context.z3_ctx);
                    Z3_params_inc_ref(context.z3_ctx, parameters);
                    let timeout = CString::new("timeout").unwrap();
                    Z3_params_set_uint(
                        context.z3_ctx,
                        parameters,
                        Z3_mk_string_symbol(context.z3_ctx, timeout.as_ptr()),
                        15000,
                    );
                    Z3_solver_set_params(context.z3_ctx, proof, parameters);
                    Z3_params_dec_ref(context.z3_ctx, parameters);
                    Z3_solver_assert(context.z3_ctx, proof, different.z3_ast);
                    assert_eq!(
                        Z3_solver_check(context.z3_ctx, proof),
                        Z3_L_FALSE,
                        "全部浮点位型必须等价：{exponent}/{significand}，{mode:?}"
                    );
                    Z3_solver_dec_ref(context.z3_ctx, proof);
                }
            }
        }
    }

    #[test]
    fn fp_nan_does_not_rewrite_same_named_uninterpreted_function() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        for concrete in [false, true] {
            let mut solver = Solver::<B64>::new(&context);
            let info = SourceLoc::unknown();
            let left = solver.declare_const(smtlib::Ty::Float(11, 53), info);
            let right = solver.declare_const(smtlib::Ty::Float(11, 53), info);
            let rounding = solver.declare_const(smtlib::Ty::RoundingMode, info);
            let args = if concrete {
                [
                    Ast::mk_fpa_round_toward_zero(&context),
                    Ast::mk_fpa_zero(&context, 11, 53, false),
                    Ast::mk_fpa_zero(&context, 11, 53, false),
                ]
            } else {
                [
                    solver.translate_exp(&smtlib::Exp::Var(rounding)),
                    solver.translate_exp(&smtlib::Exp::Var(left)),
                    solver.translate_exp(&smtlib::Exp::Var(right)),
                ]
            };
            unsafe {
                let ctx = context.z3_ctx;
                let name = CString::new("fp.div").unwrap();
                let domain = args.each_ref().map(|arg| Z3_get_sort(ctx, arg.z3_ast));
                let declaration =
                    Z3_mk_func_decl(ctx, Z3_mk_string_symbol(ctx, name.as_ptr()), 3, domain.as_ptr(), domain[1]);
                let declaration_ast = Z3_func_decl_to_ast(ctx, declaration);
                Z3_inc_ref(ctx, declaration_ast);
                let arguments = args.each_ref().map(|arg| arg.z3_ast);
                let application = Z3_mk_app(ctx, declaration, 3, arguments.as_ptr());
                Z3_inc_ref(ctx, application);
                let value = Ast { z3_ast: application, ctx: &context };
                Z3_dec_ref(ctx, declaration_ast);
                let expected = value.mk_fpa_is_nan_raw();
                assert!(
                    Z3_is_eq_ast(ctx, value.mk_fpa_is_nan().z3_ast, expected.z3_ast),
                    "同名同签名的未解释函数必须保持原有NaN判定"
                );
            }
        }
    }

    #[test]
    fn z3_version_comparison_covers_lower_equal_and_higher() {
        for version in [(4, 99, 99, 99), (5, 3, 9, 9), (5, 4, 0, 0), (5, 4, 0, 1), (6, 0, 0, 0)] {
            assert_eq!(z3_version_supported(version), version >= (5, 4, 0, 0));
        }
    }

    #[test]
    fn runtime_z3_version_accepts_installed_library() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<crate::bitvector::b64::B64>::new(&context);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    }

    #[test]
    fn simplified_boolean_query_keeps_context_and_avoids_false_solver_calls() {
        use smtlib::Exp::*;
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(smtlib::Ty::BitVec(64), info);
        let equal = Eq(Box::new(Var(x)), Box::new(Var(x)));
        reset_path_smt_stats();
        assert_eq!(solver.check_sat_with(&Not(Box::new(equal.clone())), info), SmtResult::Unsat);
        assert_eq!(path_smt_stats().calls, 0, "恒假目标无需重解全部路径约束");
        solver.assert(Bool(false));
        assert_eq!(solver.check_sat_with(&equal, info), SmtResult::Unsat, "目标恒真不能掩盖当前上下文不可满足");
        assert!(!solver.last_check_was_sat());
    }

    #[test]
    fn cached_sat_witness_avoids_rechecking_and_respects_transactions() {
        use smtlib::Exp::*;
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(smtlib::Ty::Bool, info);
        assert_eq!(solver.check_sat_with(&Var(x), info), SmtResult::Sat);
        reset_path_smt_stats();
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(path_smt_stats().calls, 0, "现有见证已满足全部断言");
        assert_eq!(solver.check_sat_with(&Var(x), info), SmtResult::Sat);
        assert_eq!(path_smt_stats().slowest.unwrap().operation, SmtOperation::ModelEval);
        assert_eq!(
            solver.check_sat_with(&Not(Box::new(Var(x))), info),
            SmtResult::Sat,
            "一个见证不满足条件不能说明条件不可满足"
        );
        let tx = solver.start_transaction_with_guard(Some(Var(x)));
        solver.assert(Not(Box::new(Var(x))));
        assert_eq!(solver.check_sat(info), SmtResult::Unsat, "缓冲断言必须使旧模型失效");
        solver.rollback_transaction(tx);
        reset_path_smt_stats();
        assert_eq!(solver.check_sat(info), SmtResult::Sat, "回滚恢复有效见证");
        assert_eq!(path_smt_stats().calls, 0);
        solver.assert(Var(x));
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(x))), info), SmtResult::Unsat);
    }

    #[test]
    fn cached_bool_model_eval_propagates_program_stop() {
        if !crate::run_in_test_process(concat!(module_path!(), "::cached_bool_model_eval_propagates_program_stop")) {
            return;
        }
        use crate::executor::program_control::{self, CheckScope, ProgramControl};

        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let condition = Exp::Var(solver.declare_const(smtlib::Ty::Bool, info));
        assert_eq!(solver.check_sat_with(&condition, info), SmtResult::Sat);
        assert_eq!(solver.cached_bool_value(&condition).unwrap(), Some(true));

        // 预热化简缓存，使停止发生在模型求值入口，而非此前的原生化简。
        let mut target = solver.translate_exp(&condition);
        assert!(target.simplify_small());
        assert!(target.simplify());
        let mut control = ProgramControl::install();
        control.set_timeout(Instant::now() - Duration::from_secs(1), Duration::from_millis(1));
        let _checks = CheckScope::enter(true);
        assert!(target.simplify());
        assert!(!program_control::interrupted());

        assert_eq!(solver.check_sat_with(&condition, info), SmtResult::Error(SmtError::ProgramStopped));
        assert!(program_control::interrupted());
    }

    #[test]
    fn count增量查询退出后恢复原求解器与模型缓存() {
        use crate::bitvector::b64::B64;
        use smtlib::Exp::*;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let guard = solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown());
        let fixed = solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown());
        solver.assert(Var(fixed));
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let original = solver.z3_solver;
        let before = solver.trace().to_vec().len();
        let tx = solver.start_transaction();
        let result: Result<(), ()> = solver.with_incremental_checks(|solver| {
            assert_ne!(solver.z3_solver, original);
            assert!(solver.check_sat_with(&Not(Box::new(Var(fixed))), SourceLoc::unknown()).is_unsat().unwrap());
            assert!(solver.check_sat_with(&Var(guard), SourceLoc::unknown()).is_sat().unwrap());
            let mut model = Model::new(solver);
            assert!(matches!(model.get_exp(&Var(guard)).unwrap().unwrap_exp(), Bool(true)));
            drop(model);
            assert!(solver.check_sat_with(&Not(Box::new(Var(guard))), SourceLoc::unknown()).is_sat().unwrap());
            Err(())
        });
        assert_eq!(result, Err(()));
        assert_eq!(solver.z3_solver, original);
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solver.with_incremental_checks(|solver| {
                assert!(solver.check_sat_with(&Var(guard), SourceLoc::unknown()).is_sat().unwrap());
                panic!("验证增量查询展开后的资源恢复");
            });
        }));
        assert!(panic.is_err());
        assert_eq!(solver.z3_solver, original);
        assert!(solver.has_stashed_model());
        solver.rollback_transaction(tx);
        assert!(solver.has_stashed_model());
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(solver.trace().to_vec().len(), before);
        assert!(solver.check_sat_with(&Var(guard), SourceLoc::unknown()).is_sat().unwrap());
        assert!(solver.check_sat_with(&Not(Box::new(Var(guard))), SourceLoc::unknown()).is_sat().unwrap());
    }

    #[cfg(feature = "smtperf")]
    #[test]
    fn transaction_performance_graph_leak() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        for _ in 0..32 {
            let tx = solver.start_transaction();
            solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.rollback_transaction(tx);
        }
        eprintln!(
            "回滚后：声明={}，性能图节点={}，性能图符号={}",
            solver.decls.len(),
            solver.performance_info.vars.node_count(),
            solver.performance_info.var_nodes.len()
        );
        assert_eq!(solver.performance_info.vars.node_count(), 0, "事务回滚必须释放推测分配的性能图节点");
    }

    #[cfg(feature = "smtperf")]
    #[test]
    fn transaction_preserves_existing_performance_graph() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let root = solver.declare_const(Ty::Bool, info);
        let old = solver.define_const(Not(Box::new(Var(root))), info);
        let nodes = solver.performance_info.var_nodes.clone();
        let edges = solver.performance_info.vars.edge_count();
        for _ in 0..32 {
            let tx = solver.start_transaction();
            let new = solver.define_const(And(Box::new(Var(root)), Box::new(Var(old))), info);
            solver.define_const(Not(Box::new(Var(new))), info);
            solver.rollback_transaction(tx);
            assert_eq!(solver.performance_info.var_nodes, nodes);
            assert_eq!(solver.performance_info.vars.node_count(), nodes.len());
            assert_eq!(solver.performance_info.vars.edge_count(), edges);
            for (sym, index) in &nodes {
                assert_eq!(solver.performance_info.vars[*index].0, *sym);
            }
        }
        let tx = solver.start_transaction();
        let committed = solver.define_const(Not(Box::new(Var(root))), info);
        solver.commit_transaction();
        assert!(solver.performance_info.var_nodes.contains_key(&committed));
    }

    use std::sync::Arc;
    use std::time::Duration;

    use crate::bitvector::b64::B64;
    use crate::timeout::{SmtDumpSource, SmtOperation, SmtTimeout, TimeoutSmtDump};

    use super::Def::*;
    use super::Exp::*;
    use super::*;

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_replay_appends_assertions_without_repeated_simplification_or_push() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let input = parent.declare_const(Ty::Bool, info);
        let selector = parent.declare_const(Ty::Bool, info);
        parent.assert(Or(Box::new(Var(input)), Box::new(Var(selector))));
        let prefix = parent.arm_entry_checkpoint();
        let branch = |side: bool| {
            let mut parent = Solver::from_checkpoint(&ctx, prefix.clone());
            parent.assert_eq(Var(selector), Bool(side));
            parent.arm_entry_checkpoint()
        };
        let left = branch(true);
        let right = branch(false);
        let mut replay = ArmReplay::new(&ctx);
        let scopes = |solver: &Solver<B64>| unsafe { Z3_solver_get_num_scopes(ctx.z3_ctx, solver.z3_solver) };
        let before = AST_SIMPLIFY_CALLS.get();
        let (solver, _) = replay.restore(prefix);
        assert_eq!(solver.transaction_assertions().len(), 0);
        assert_eq!(scopes(solver), 0);
        assert_eq!(solver.native_assertion_asts().count(), 1);
        let native = solver.z3_solver;
        let initial_simplifications = AST_SIMPLIFY_CALLS.get() - before;
        replay.finish();
        let before = AST_SIMPLIFY_CALLS.get();
        let (solver, _) = replay.restore(left);
        assert_eq!(solver.transaction_assertions().len(), 0);
        assert_eq!(scopes(solver), 0);
        assert_eq!(solver.native_assertion_asts().count(), 2);
        assert_eq!(solver.z3_solver, native, "追加入口断言时应复用原生求解器");
        let append_simplifications = AST_SIMPLIFY_CALLS.get() - before;
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(input))), info), Sat);
        replay.finish();
        let (solver, _) = replay.restore(right);
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(input))), info), Unsat);
        assert_eq!(solver.check_sat_with(&Var(input), info), Sat);
        replay.finish();

        assert_eq!(initial_simplifications + append_simplifications, 0, "入口只构造断言，交由求解器处理");
    }

    #[test]
    fn arm_replay_rewinds_sibling_assertions_rebindings_and_enums() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&context);
        let input = parent.declare_const(Ty::Bool, info);
        let rebound = parent.define_const(Var(input), info);
        let mut chain = input;
        for _ in 0..256 {
            chain = parent.define_const(Not(Box::new(Var(chain))), info);
        }
        let entry = checkpoint(&mut parent);

        let sibling = |left: bool| {
            let mut solver = Solver::from_checkpoint(&context, entry.clone());
            solver.add(DefineConst(rebound, Bool(left)));
            solver.assert(if left { Var(chain) } else { Not(Box::new(Var(chain))) });
            let enumeration = solver.get_enum(Name::from_u32(if left { 900 } else { 901 }), 2);
            let symbol = solver.declare_const(Ty::Enum(enumeration), info);
            solver.assert_eq(Var(symbol), Enum(enumeration.first_member()));
            solver.cycle_count();
            if left {
                solver.cycle_count();
            }
            solver.arm_entry_checkpoint()
        };
        let left = sibling(true);
        let right = sibling(false);
        let mut visits = Vec::new();
        let mut replay = ArmReplay::new(&context);
        for (point, side) in [(&left, true), (&right, false), (&left, true), (&left, true)] {
            let before = REPLAY_SMT_EVENTS.get();
            let (solver, _) = replay.restore(point.clone());
            visits.push(REPLAY_SMT_EVENTS.get() - before);
            assert_eq!(solver.get_cycle_count(), if side { 2 } else { 1 });
            assert_eq!(solver.next_join_symbol(), point.next_var);
            assert_eq!(solver.structural_bool(&Var(rebound)), Some(side));
            assert_eq!(solver.check_sat_with(&Var(input), info), if side { Sat } else { Unsat });
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(input))), info), if side { Unsat } else { Sat });
            assert_eq!(solver.enums.enums.len(), 1);
            assert!(solver.enums.enums.contains_key(&Name::from_u32(if side { 900 } else { 901 })));
            let root = solver.start_transaction();
            solver.add(DefineConst(rebound, Bool(!side)));
            solver.get_enum(Name::from_u32(902), 3);
            solver.rollback_transaction(root);
            replay.finish();
        }
        assert!(visits[0] >= 256);
        assert_eq!(visits[1..], [5, 5, 0], "同一前缀的兄弟臂只需重放后缀");
    }

    #[test]
    fn checkpoint_replay_preserves_each_assertion_without_simplifying_each_binding() {
        use z3_sys::{
            Z3_ast_vector_dec_ref, Z3_ast_vector_get, Z3_ast_vector_inc_ref, Z3_ast_vector_size,
            Z3_solver_get_assertions,
        };

        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut original = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let input = original.declare_const(Ty::BitVec(16), info);
        AST_SIMPLIFY_CALLS.set(0);
        let mut tail = input;
        for index in 1..=192 {
            tail = original.define_const(Bvadd(Box::new(Var(tail)), Box::new(smtlib::bits64(1, 16))), info);
            if index % 48 == 0 {
                original.assert(Eq(Box::new(Var(tail)), Box::new(smtlib::bits64(index + 7, 16))));
                checkpoint(&mut original);
            }
        }
        let original_calls = AST_SIMPLIFY_CALLS.get();
        AST_SIMPLIFY_CALLS.set(0);
        let mut replayed = Solver::from_arm_checkpoint(&context, checkpoint(&mut original));
        let replay_calls = AST_SIMPLIFY_CALLS.get();

        unsafe {
            let ctx = context.z3_ctx;
            let before = Z3_solver_get_assertions(ctx, original.z3_solver);
            Z3_ast_vector_inc_ref(ctx, before);
            let after = Z3_solver_get_assertions(ctx, replayed.z3_solver);
            Z3_ast_vector_inc_ref(ctx, after);
            assert_eq!(Z3_ast_vector_size(ctx, before), 4);
            assert_eq!(Z3_ast_vector_size(ctx, after), 4);
            for index in 0..4 {
                let proof = new_z3_solver(ctx, Tactic::Default.as_c_str(), None);
                let lhs = Z3_ast_vector_get(ctx, before, index);
                let rhs = Z3_ast_vector_get(ctx, after, index);
                let equality = Z3_mk_eq(ctx, lhs, rhs);
                let difference = Z3_mk_not(ctx, equality);
                Z3_solver_assert(ctx, proof, difference);
                assert_eq!(Z3_solver_check(ctx, proof), Z3_L_FALSE, "第 {index} 条断言必须双向蕴含");
                Z3_solver_dec_ref(ctx, proof);
            }
            Z3_ast_vector_dec_ref(ctx, after);
            Z3_ast_vector_dec_ref(ctx, before);
        }

        let constant =
            replayed.define_const(Bvadd(Box::new(smtlib::bits64(3, 16)), Box::new(smtlib::bits64(4, 16))), info);
        let before = AST_SIMPLIFY_CALLS.get();
        assert_eq!(replayed.translate_exp(&Var(constant)).get_numeral_u64().unwrap(), 7);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "新定义的已知常量可直接求值");
        eprintln!("重放／原执行的化简次数：{replay_calls}／{original_calls}");
        assert!(replay_calls * 10 < original_calls, "重放／原执行的化简次数：{replay_calls}／{original_calls}");
    }

    #[test]
    fn guarded_checkpoint_defers_definition_simplification_b64() {
        guarded_checkpoint_defers_definition_simplification(B64::new(9, 64));
    }

    #[test]
    fn guarded_checkpoint_defers_definition_simplification_b129() {
        use crate::bitvector::b129::B129;
        guarded_checkpoint_defers_definition_simplification(B129::new(9, 129));
    }

    fn guarded_checkpoint_defers_definition_simplification<B: BV>(concrete_output: B) {
        configure_tastic(Tactic::Qfaufbv);
        let direct_ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let width = concrete_output.len();
        let bits = |value| smtlib::bits64(value, width);
        let mut direct = Solver::<B>::new(&direct_ctx);
        let guard = direct.declare_const(Ty::Bool, info);
        let input = direct.declare_const(Ty::BitVec(width), info);
        let incremented = direct.define_bitvector(Bvadd(Box::new(Var(input)), Box::new(bits(2))), info);
        checkpoint(&mut direct);
        let output =
            direct.define_bitvector(Ite(Box::new(Var(guard)), Box::new(Var(incremented)), Box::new(bits(0))), info);
        direct.assert(Var(guard));
        direct.assert_eq(Var(output), bits(9));
        let point = checkpoint(&mut direct);

        let assert_model = |solver: &mut Solver<B>| {
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(guard))), info), Unsat);
            let different_input = Neq(Box::new(Var(input)), Box::new(bits(7)));
            assert_eq!(solver.check_sat_with(&different_input, info), Unsat);
            assert_eq!(solver.check_sat(info), Sat);
            let mut model = Model::new(solver);
            assert_eq!(model.get_exp(&Var(input)).unwrap().unwrap_exp(), bits(7));
            let sample = Val::Guarded(guard, Box::new((Val::Symbolic(output), Val::Bits(B::new(0, width)))));
            assert_eq!(model.get_val(&sample).unwrap(), Val::Bits(concrete_output));
        };
        assert_model(&mut direct);

        let replay_ctx = Context::new(Config::new());
        let before = AST_SIMPLIFY_CALLS.get();
        let mut replayed = Solver::from_checkpoint(&replay_ctx, point.clone());
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "检查点重放应延期定义的化简");
        let before = AST_SIMPLIFY_CALLS.get();
        replayed.define_bitvector(Bvadd(Box::new(Var(incremented)), Box::new(bits(1))), info);
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 1, "重放结束后首次消费定义应恢复按需化简");
        assert_model(&mut replayed);

        let batch_ctx = Context::new(Config::new());
        let mut batch = Solver::new_seeded(&batch_ctx, 0);
        let events: Vec<_> = direct.trace().to_vec().into_iter().rev().cloned().collect();
        let before = AST_SIMPLIFY_CALLS.get();
        batch.replay_events(&events);
        assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0, "批量重放应延期定义的化简");
        assert_eq!(batch.trace().to_vec().len(), 6);
        assert_model(&mut batch);

        let mut bounded_config = Config::new();
        bounded_config.set_param_value("rlimit", "1000000");
        let bounded_ctx = Context::new(bounded_config);
        let mut bounded = Solver::from_checkpoint(&bounded_ctx, point);
        assert_model(&mut bounded);
    }

    #[test]
    fn transaction_keeps_trace_and_solver_state_isolated() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let before = solver.trace.head.len();
        let tx = solver.start_transaction();
        let speculative = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.add_event(Event::Cycle);
        solver.assert(Exp::Bool(false));
        assert!(!solver.transaction_invalid());
        assert_eq!(solver.trace.head.len(), before);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Unsat);
        solver.rollback_transaction(tx);
        assert!(!solver.decls.contains_key(&speculative));
        assert!(solver.fresh().id > speculative.id);
        assert!(!solver.has_stashed_model());
        assert_eq!(solver.trace.head.len(), before);
    }

    #[test]
    fn committed_transaction_replays_buffered_events() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let tx = solver.start_transaction();
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.add_event(Event::Cycle);
        solver.add_event(Event::ReadReg(Name::from_u32(0), Vec::new(), Val::Symbolic(symbol)));
        solver.add_event(Event::ReadReg(Name::from_u32(0), Vec::new(), Val::Symbolic(symbol)));
        assert_eq!(solver.trace.head.len(), tx.head_len);
        solver.commit_transaction();
        assert_eq!(solver.trace.head.len(), tx.head_len + 4);
        assert!(matches!(&solver.trace.head[tx.head_len], Event::Smt(Def::DeclareConst(v, _), _, _) if *v == symbol));
    }

    #[test]
    fn 推测臂条件必须隔离且不得进入提交或回滚后的路径() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        for commit in [false, true] {
            let mut solver = Solver::<B64>::new(&ctx);
            let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let before = solver.trace.head.len();
            let tx = solver.start_transaction();
            for condition in [Var(flag), Not(Box::new(Var(flag)))] {
                solver.with_transaction_condition(&condition, |solver| {
                    assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
                    assert_eq!(solver.check_sat_with(&Not(Box::new(condition.clone())), SourceLoc::unknown()), Unsat);
                    assert_eq!(solver.check_sat_with(&condition, SourceLoc::unknown()), Sat);
                });
                assert!(!solver.has_stashed_model(), "臂模型不能泄漏到前缀");
                assert!(!solver.transaction_invalid());
            }
            if commit {
                solver.commit_transaction();
            } else {
                solver.rollback_transaction(tx);
            }
            assert_eq!(solver.trace.head.len(), before);
            assert_eq!(solver.check_sat_with(&Var(flag), SourceLoc::unknown()), Sat);
            assert_eq!(solver.check_sat_with(&Not(Box::new(Var(flag))), SourceLoc::unknown()), Sat);
            let point = checkpoint(&mut solver);
            let mut replayed = Solver::from_checkpoint(&ctx, point);
            assert_eq!(replayed.check_sat_with(&Var(flag), SourceLoc::unknown()), Sat);
            assert_eq!(replayed.check_sat_with(&Not(Box::new(Var(flag))), SourceLoc::unknown()), Sat);
        }
    }

    macro_rules! bv {
        ( $bv_string:expr ) => {{
            let mut vec = Vec::new();
            for c in $bv_string.chars().rev() {
                if c == '1' {
                    vec.push(true)
                } else if c == '0' {
                    vec.push(false)
                } else {
                    ()
                }
            }
            Bits(vec)
        }};
    }

    fn var(id: u32) -> Exp<Sym> {
        Var(Sym::from_u32(id))
    }

    struct FixedDump;

    impl SmtDumpSource for FixedDump {
        fn materialize(&self) -> Result<String, String> {
            Ok("(check-sat)\n".to_string())
        }
    }

    #[test]
    fn path_smt_stats_accumulate_protected_z3_calls_with_their_source_location() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        reset_path_smt_stats();
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(smtlib::Ty::BitVec(8), SourceLoc::unknown());
        let y = solver.declare_const(smtlib::Ty::BitVec(8), SourceLoc::unknown());
        solver.assert(Bvult(Box::new(Var(x)), Box::new(Var(y))));
        let check_sat_loc = SourceLoc::new(1, 30, 2, 30, 40);
        let check_sat_with_loc = SourceLoc::new(1, 41, 6, 41, 20);

        assert_eq!(solver.check_sat(check_sat_loc), SmtResult::Sat);
        let one_call = path_smt_stats();
        assert_eq!(one_call.calls, 1);
        assert_eq!(one_call.timeouts, 0);
        let slowest = one_call.slowest.expect("check_sat 应当被记录");
        assert_eq!(slowest.operation, SmtOperation::CheckSat);
        assert_eq!(slowest.source_loc, check_sat_loc);

        // 互斥的不等式需要原生检查，才能检验 check_sat_with 的调用点统计。
        let exp = Bvult(Box::new(Var(y)), Box::new(Var(x)));
        assert_eq!(solver.check_sat_with(&exp, check_sat_with_loc), SmtResult::Unsat);
        let two_calls = path_smt_stats();
        // 两次原生检查之间还有一次缓存模型求值。
        assert_eq!(two_calls.calls, 3);
        assert_eq!(two_calls.solver_checks, 2);
        assert!(two_calls.hottest_sites(2).iter().any(|site| site.source_loc == check_sat_with_loc));
        assert!(two_calls.wall >= one_call.wall);
        assert!(matches!(
            two_calls.slowest.map(|slowest| slowest.source_loc),
            Some(location) if location == check_sat_loc || location == check_sat_with_loc
        ));

        // 路径开始执行时清零，统计才是"这条路径的"。
        reset_path_smt_stats();
        assert_eq!(path_smt_stats(), crate::timeout::SmtCallStats::empty());
    }

    fn timeout_artifact() -> Arc<SmtTimeout> {
        Arc::new(SmtTimeout {
            source_loc: SourceLoc::new(0, 1, 0, 1, 1),
            operation: SmtOperation::CheckSat,
            query_purpose: "unclassified",
            limit: Duration::from_secs(10),
            operation_wall: Duration::from_secs(11),
            dump: Arc::new(TimeoutSmtDump::new(Arc::new(FixedDump))),
        })
    }

    #[test]
    fn configured_tastic_is_used_by_solver() {
        configure_tastic(Tactic::Qfaufbv);
        assert_eq!(SMT_CONFIG.get().unwrap().tactic, Tactic::Qfaufbv);

        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
    }

    #[test]
    fn smt_timeout_result_preserves_error_artifact_identity() {
        let timeout = timeout_artifact();
        let same = SmtResult::Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout.clone())));
        let same_again = SmtResult::Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout.clone())));
        let different = SmtResult::Error(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout_artifact())));

        assert_eq!(same, same_again);
        assert_ne!(same, different);
        match same.is_sat() {
            Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(error)))) => {
                assert!(Arc::ptr_eq(&error, &timeout))
            }
            result => panic!("unexpected timeout conversion: {:?}", result),
        }
    }

    #[test]
    fn bv_macro() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(Assert(Eq(Box::new(bv!("0110")), Box::new(bv!("1001")))));
        assert!(solver.check_sat(SourceLoc::unknown()) == Unsat);
    }

    #[test]
    fn get_const() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::BitVec(4)));
        solver.add(DeclareConst(Sym::from_u32(1), Ty::BitVec(1)));
        solver.add(DeclareConst(Sym::from_u32(2), Ty::BitVec(5)));
        solver.add(DeclareConst(Sym::from_u32(3), Ty::BitVec(5)));
        solver.add(DeclareConst(Sym::from_u32(4), Ty::BitVec(257)));
        solver.add(Assert(Eq(Box::new(bv!("0110")), Box::new(var(0)))));
        solver.add(Assert(Eq(Box::new(var(2)), Box::new(var(3)))));
        let big_bv = Box::new(SignExtend(251, Box::new(Bits(vec![true, false, false, true, false, true]))));
        solver.add(Assert(Eq(Box::new(var(4)), big_bv)));
        assert!(solver.check_sat(SourceLoc::unknown()) == Sat);
        let (v0, v2, v3, v4);
        {
            let mut model = Model::new(&solver);
            v0 = model.get_var(Sym::from_u32(0)).unwrap().unwrap_exp();
            assert!(model.get_var(Sym::from_u32(1)).unwrap().is_arbitrary());
            v2 = model.get_var(Sym::from_u32(2)).unwrap().unwrap_exp();
            v3 = model.get_var(Sym::from_u32(3)).unwrap().unwrap_exp();
            v4 = model.get_var(Sym::from_u32(4)).unwrap().unwrap_exp();
        }
        solver.add(Assert(Eq(Box::new(var(0)), Box::new(v0))));
        solver.add(Assert(Eq(Box::new(var(2)), Box::new(v2))));
        solver.add(Assert(Eq(Box::new(var(3)), Box::new(v3))));
        solver.add(Assert(Eq(Box::new(var(4)), Box::new(v4))));
        match solver.check_sat(SourceLoc::unknown()) {
            Sat => (),
            _ => panic!("Round-trip failed, trace {:?}", solver.trace()),
        }
    }

    #[test]
    fn model_get_var_reuses_concrete_typed_values_and_mixed_segments() {
        use crate::bitvector::b129::B129;
        use crate::ir::BitsSegment;

        configure_tastic(Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B129>::new(&ctx);
        let loc = SourceLoc::unknown();
        let bits64 = solver.declare_const(Ty::BitVec(64), loc);
        let bits129 = solver.declare_const(Ty::BitVec(129), loc);
        let boolean = solver.declare_const(Ty::Bool, loc);
        let enum_id = solver.get_enum(Name::from_u32(777), 3);
        let enumeration = solver.declare_const(Ty::Enum(enum_id), loc);
        let member = EnumMember { enum_id, member: 2 };
        let wide_bits: Vec<bool> = (0..129).map(|i| i == 0 || i == 64 || i == 128).collect();
        solver.assert_eq(Var(bits64), Bits64(B64::new(0x1234_5678_9abc_def0, 64)));
        solver.assert_eq(Var(bits129), Bits(wide_bits.clone()));
        solver.assert_eq(Var(boolean), Bool(true));
        solver.assert_eq(Var(enumeration), Enum(member));
        assert_eq!(solver.check_sat(loc), Sat);

        let mut model = Model::new(&solver);
        for (sym, expected) in [
            (bits64, Bits64(B64::new(0x1234_5678_9abc_def0, 64))),
            (bits129, Bits(wide_bits)),
            (boolean, Bool(true)),
            (enumeration, Enum(member)),
        ] {
            assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), expected);
            reset_path_smt_stats();
            assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), expected);
            assert_eq!(path_smt_stats().calls, 0, "相同 Model 内的具体 get_var 不应再次调用 Z3");
        }

        let wide =
            B129::zeros(129).set_slice(0, B129::BIT_ONE).set_slice(64, B129::BIT_ONE).set_slice(128, B129::BIT_ONE);
        let value = Val::MixedBits(vec![BitsSegment::Symbolic(bits129), BitsSegment::Concrete(B129::new(5, 3))]);
        reset_path_smt_stats();
        assert_eq!(
            model.get_val(&value).unwrap(),
            Val::MixedBits(vec![BitsSegment::Concrete(wide), BitsSegment::Concrete(B129::new(5, 3))])
        );
        assert_eq!(path_smt_stats().calls, 0, "MixedBits 应复用同一个符号的具体值");

        reset_path_smt_stats();
        assert_eq!(model.get_exp(&Var(bits129)).unwrap().unwrap_exp(), Bits(wide.to_vec()));
        assert!(path_smt_stats().calls > 0, "get_exp 应保留原有求值路径");
    }

    #[test]
    fn model_get_var_cache_is_local_and_cleared_on_completion_switch() {
        configure_tastic(Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(8), loc);
        solver.assert_eq(Var(sym), Bits64(B64::new(0xa5, 8)));
        assert_eq!(solver.check_sat(loc), Sat);

        let mut model = Model::new(&solver);
        assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), Bits64(B64::new(0xa5, 8)));
        reset_path_smt_stats();
        model.get_var(sym).unwrap();
        assert_eq!(path_smt_stats().calls, 0);

        model.set_complete_model(true);
        reset_path_smt_stats();
        assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), Bits64(B64::new(0xa5, 8)));
        assert!(path_smt_stats().calls > 0, "切换到 completion 后须重新求值");

        model.set_complete_model(false);
        reset_path_smt_stats();
        assert_eq!(model.get_var(sym).unwrap().unwrap_exp(), Bits64(B64::new(0xa5, 8)));
        assert!(path_smt_stats().calls > 0, "切换回非 completion 后须重新求值");

        let mut fresh = Model::new(&solver);
        reset_path_smt_stats();
        assert_eq!(fresh.get_var(sym).unwrap().unwrap_exp(), Bits64(B64::new(0xa5, 8)));
        assert!(path_smt_stats().calls > 0, "新 Model 不应继承另一实例的缓存");
    }

    #[test]
    fn model_get_var_does_not_cache_arbitrary_or_errors() {
        configure_tastic(Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let arbitrary = solver.declare_const(Ty::BitVec(8), loc);
        let unsupported = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), loc);
        assert_eq!(solver.check_sat(loc), Sat);

        let mut model = Model::new(&solver);
        assert!(model.get_var(arbitrary).unwrap().is_arbitrary());
        assert!(model.concrete_cache.is_empty());
        reset_path_smt_stats();
        assert!(model.get_var(arbitrary).unwrap().is_arbitrary());
        assert!(path_smt_stats().calls > 0, "Arbitrary 不应跳过再次求值");
        assert!(model.concrete_cache.is_empty());

        model.set_complete_model(true);
        assert_eq!(model.get_exp(&Var(arbitrary)).unwrap().unwrap_exp(), Bits64(B64::new(0, 8)));
        model.set_complete_model(false);
        assert_eq!(model.get_var(arbitrary).unwrap().unwrap_exp(), Bits64(B64::new(0, 8)));
        reset_path_smt_stats();
        model.get_var(arbitrary).unwrap();
        assert_eq!(path_smt_stats().calls, 0, "completion 后得到的具体值可在当前模式下复用");

        let invalid = Sym::from_u32(9999);
        assert!(matches!(model.get_var(invalid), Err(ExecError::Type(_, _))));
        assert!(matches!(model.get_var(invalid), Err(ExecError::Type(_, _))));
        assert!(!model.concrete_cache.contains_key(&invalid));
        assert!(matches!(model.get_var(unsupported), Err(ExecError::Type(_, _))));
        assert!(matches!(model.get_var(unsupported), Err(ExecError::Type(_, _))));
        assert!(!model.concrete_cache.contains_key(&unsupported));
    }

    #[test]
    fn local_model_debug_preserves_original_model_text_semantics() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::Bool));
        solver.add(Assert(Var(Sym::from_u32(0))));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);

        let model = Model::new(&solver);
        let text = format!("{:?}", model);

        assert!(text.contains("true"), "unexpected model text:\n{}", text);
    }

    #[test]
    fn model_sort_released_on_nested_eval_stop() {
        use crate::executor::program_control::stop_after_checks;
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let id = solver.get_enum(Name::from_u32(0), 2);
        let wide = Ast::mk_bv_u64(&ctx, 129, 42);
        let member = Ast::mk_enum_member(&solver.enums, id, 1);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        let mut model = Model::new(&solver);
        let drops = [wide, member].map(|ast| {
            let sort = unsafe { Z3_get_sort(ctx.z3_ctx, ast.z3_ast) };
            TEST_SORT_DROPS.set((sort, 0));
            // 首次模型求值通过入口、出口两次检查，在分片或构造子识别器求值时停止。
            let result = stop_after_checks(2, || model.get_ast(ast.clone(), SmtDumpRequest::CheckSat));
            assert!(matches!(result, Err(ExecError::ProgramStopped)));
            let interrupted = TEST_SORT_DROPS.get().1;
            model.get_ast(ast, SmtDumpRequest::CheckSat).unwrap();
            (interrupted, TEST_SORT_DROPS.replace((ptr::null_mut(), 0)).1 - interrupted)
        });
        assert_eq!(drops, [(1, 1), (1, 1)]);
    }

    #[test]
    fn get_enum_const() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let e = solver.get_enum(Name::from_u32(0), 3);
        let v0 = solver.declare_const(Ty::Enum(e), SourceLoc::unknown());
        let v1 = solver.declare_const(Ty::Enum(e), SourceLoc::unknown());
        let _v2 = solver.declare_const(Ty::Enum(e), SourceLoc::unknown());
        solver.assert_eq(Var(v0), Var(v1));
        assert!(solver.check_sat(SourceLoc::unknown()) == Sat);
        let (m0, m1) = {
            let mut model = Model::new(&solver);
            (model.get_var(v0).unwrap().unwrap_exp(), model.get_var(v1).unwrap().unwrap_exp())
        };
        solver.assert_eq(Var(v0), m0);
        solver.assert_eq(Var(v1), m1);
        match solver.check_sat(SourceLoc::unknown()) {
            Sat => (),
            _ => panic!("Round-trip failed, trace {:?}", solver.trace()),
        }
    }

    #[test]
    fn get_single_member_enum_const_after_checkpoint_replay() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let e = solver.get_enum(Name::from_u32(11), 1);
        let v = solver.declare_const(Ty::Enum(e), SourceLoc::unknown());
        solver.assert_eq(Var(v), Enum(e.first_member()));

        let checkpoint = checkpoint(&mut solver);
        let mut replayed = Solver::from_checkpoint(&ctx, checkpoint);
        assert!(unsafe { Z3_is_eq_sort(ctx.z3_ctx, solver.enums.enums[&e.id].sort, replayed.enums.enums[&e.id].sort) });
        assert_eq!(replayed.check_sat(SourceLoc::unknown()), Sat);

        let mut model = Model::new(&replayed);
        assert_eq!(model.get_var(v).unwrap().unwrap_exp(), Enum(e.first_member()));
    }

    #[test]
    fn get_multi_member_enum_const_after_checkpoint_replay() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let e = solver.get_enum(Name::from_u32(12), 4);
        let v = solver.declare_const(Ty::Enum(e), SourceLoc::unknown());
        let member = EnumMember { enum_id: e, member: 2 };
        solver.assert_eq(Var(v), Enum(member));

        let checkpoint = checkpoint(&mut solver);
        let mut replayed = Solver::from_checkpoint(&ctx, checkpoint);
        assert!(unsafe { Z3_is_eq_sort(ctx.z3_ctx, solver.enums.enums[&e.id].sort, replayed.enums.enums[&e.id].sort) });
        assert_eq!(replayed.check_sat(SourceLoc::unknown()), Sat);

        let mut model = Model::new(&replayed);
        assert_eq!(model.get_var(v).unwrap().unwrap_exp(), Enum(member));
    }

    #[test]
    fn enum_checkpoint_replays_after_all_solvers_drop() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let loc = SourceLoc::unknown();
        let (point, small_var, large_var, small_member, large_member) = {
            let mut source = Solver::<B64>::new(&ctx);
            let small = source.get_enum(Name::from_u32(30), 1);
            let large = source.get_enum(Name::from_u32(31), 4);
            let small_var = source.declare_const(Ty::Enum(small), loc);
            let large_var = source.declare_const(Ty::Enum(large), loc);
            let small_member = small.first_member();
            let large_member = EnumMember { enum_id: large, member: 3 };
            source.assert_eq(Var(small_var), Enum(small_member));
            source.assert_eq(Var(large_var), Enum(large_member));
            (checkpoint(&mut source), small_var, large_var, small_member, large_member)
        };

        for _ in 0..3 {
            let mut replayed = Solver::from_checkpoint(&ctx, point.clone());
            assert_eq!(replayed.check_sat(loc), Sat);
            let mut model = Model::new(&replayed);
            assert_eq!(model.get_var(small_var).unwrap().unwrap_exp(), Enum(small_member));
            assert_eq!(model.get_var(large_var).unwrap().unwrap_exp(), Enum(large_member));
        }

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let other_ctx = Context::new(Config::new());
        let mut replayed = Solver::from_checkpoint(&other_ctx, point);
        assert_eq!(replayed.check_sat(loc), Sat);
        let mut model = Model::new(&replayed);
        assert_eq!(model.get_var(small_var).unwrap().unwrap_exp(), Enum(small_member));
        assert_eq!(model.get_var(large_var).unwrap().unwrap_exp(), Enum(large_member));
    }

    #[test]
    #[should_panic(expected = "枚举类型的成员数量冲突")]
    fn get_enum_rejects_conflicting_member_count() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        solver.get_enum(Name::from_u32(32), 2);
        solver.get_enum(Name::from_u32(32), 3);
    }

    #[test]
    #[should_panic(expected = "枚举类型的成员数量冲突")]
    fn get_enum_rejects_conflicting_member_count_across_solvers() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        Solver::<B64>::new(&ctx).get_enum(Name::from_u32(33), 2);
        Solver::<B64>::new(&ctx).get_enum(Name::from_u32(33), 3);
    }

    #[test]
    #[should_panic(expected = "枚举类型的成员数量冲突")]
    fn define_enum_rejects_conflicting_member_count() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let name = Name::from_u32(35);
        solver.add(DefineEnum(name, 2));
        solver.add(DefineEnum(name, 3));
    }

    #[test]
    fn different_enums_keep_distinct_sorts_when_members_share_symbols() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let loc = SourceLoc::unknown();
        let mut first = Solver::<B64>::new(&ctx);
        let mut second = Solver::<B64>::new(&ctx);
        let first_enum = first.get_enum(Name::from_u32(36), 2);
        let second_enum = second.get_enum(Name::from_u32(37), 2);
        assert!(!unsafe {
            Z3_is_eq_sort(ctx.z3_ctx, first.enums.enums[&first_enum.id].sort, second.enums.enums[&second_enum.id].sort)
        });
        let first_var = first.declare_const(Ty::Enum(first_enum), loc);
        let second_var = second.declare_const(Ty::Enum(second_enum), loc);
        let first_member = EnumMember { enum_id: first_enum, member: 1 };
        let second_member = EnumMember { enum_id: second_enum, member: 1 };
        first.assert_eq(Var(first_var), Enum(first_member));
        second.assert_eq(Var(second_var), Enum(second_member));
        assert_eq!(first.check_sat(loc), Sat);
        assert_eq!(second.check_sat(loc), Sat);
        assert_eq!(Model::new(&first).get_var(first_var).unwrap().unwrap_exp(), Enum(first_member));
        assert_eq!(Model::new(&second).get_var(second_var).unwrap().unwrap_exp(), Enum(second_member));
    }

    #[test]
    #[should_panic(expected = "枚举类型至少需要一个成员")]
    fn get_enum_rejects_empty_enumeration() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        Solver::<B64>::new(&ctx).get_enum(Name::from_u32(34), 0);
    }

    #[test]
    fn shared_suffix_preserves_replay_and_shares_sealed_events() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut root = Solver::<B64>::new(&ctx);
        let flag = root.declare_const(Ty::Bool, loc);
        root.assert(Var(flag));
        let root = checkpoint(&mut root);

        for (encodings, length, segments, event_count, guard_count) in [
            (1, 4, 2, 5, 2),
            (2, 4, 4, 5, 2),
            (32, 4, 64, 5, 2),
            (1, 10_000, 2, 10_001, 9_998),
            (2, 10_000, 4, 10_001, 9_998),
            (32, 10_000, 64, 10_001, 9_998),
        ] {
            let mut originals = (0..encodings)
                .map(|index| {
                    let mut solver = Solver::from_checkpoint(&ctx, root.clone());
                    solver.define_const(bits64(index as u64, 8), loc);
                    // 让原编码的检查点深度不同，验证接回后逐段编号。
                    if index % 2 != 0 {
                        checkpoint(&mut solver);
                    }
                    checkpoint(&mut solver)
                })
                .collect::<Vec<_>>();
            let mut base = root.clone();
            base.reserve_shared_suffix(&mut originals);
            let mut solver = Solver::from_checkpoint(&ctx, base.clone());
            let result =
                solver.with_def_attrs(DefAttrs::uninteresting(), |solver| solver.define_bitvector(bits64(42, 8), loc));
            for index in 0..length - 2 {
                solver.add_event(Event::Instr(Val::Vector(vec![Val::I64(index as i64), Val::Symbolic(result)])));
            }
            solver.trace.event_guards = (1..length - 1)
                .map(|position| {
                    (position, EventGuard::new(And(Box::new(Var(flag)), Box::new(Bool(position % 2 == 0)))))
                })
                .collect();
            solver.cycle_count();
            let intermediate = checkpoint(&mut solver);
            solver.cycle_count();
            let candidate = checkpoint(&mut solver);

            let mut chains = HashSet::new();
            let mut events = HashSet::new();
            let mut guards = HashSet::new();
            let restored: Vec<_> = candidate.append_suffix_to(&base, &originals).collect();
            assert_eq!(restored.len(), encodings);
            let mut seen = HashSet::new();
            candidate.estimated_bytes(&mut seen);
            for point in &originals {
                point.estimated_bytes(&mut seen);
            }
            assert_eq!(
                restored.iter().map(|point| point.estimated_bytes(&mut seen)).sum::<usize>(),
                segments * mem::size_of::<Option<Trace<B64>>>() + encodings * mem::size_of::<Checkpoint<B64>>(),
                "复用候选的载荷后，估算新增字节只来自检查点与链接"
            );
            for (index, (original, restored)) in originals.iter().zip(&restored).enumerate() {
                let source = candidate.trace().as_ref().unwrap();
                let source_first = intermediate.trace().as_ref().unwrap();
                let first = restored.trace().as_ref().unwrap();
                let second = first.tail.as_ref().as_ref().unwrap();
                assert!(Arc::ptr_eq(&second.tail, &original.trace));
                assert_eq!(
                    (restored.num, first.checkpoints, second.checkpoints),
                    (original.num + 2, original.num + 1, original.num)
                );
                assert_eq!((restored.next_var, restored.cycles), (3, 2));
                chains.extend([Arc::as_ptr(&restored.trace), Arc::as_ptr(&first.tail)]);

                // 与原接法逐项比较。事件和守卫走消费者使用的有序迭代器。
                let mut old_first = source_first.clone();
                old_first.checkpoints = original.num;
                old_first.set_tail(original.trace.clone());
                Arc::make_mut(old_first.sealed_head.as_mut().unwrap());
                let mut old = source.clone();
                old.checkpoints = original.num + 1;
                old.set_tail(Arc::new(Some(old_first)));
                Arc::make_mut(old.sealed_head.as_mut().unwrap());
                for ((actual, actual_guard), (expected, expected_guard)) in
                    first.events_with_guards_rev().zip(old.events_with_guards_rev())
                {
                    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
                    assert_eq!(actual_guard, expected_guard);
                }
                if length == 4 {
                    let flag = Sym::from_u32(0);
                    let encoding = Sym::from_u32(1);
                    let result = Sym::from_u32(2);
                    let attrs = DefAttrs::default();
                    let expected: [(Event<B64>, Option<Exp<Sym>>); 8] = [
                        (Event::Cycle, None),
                        (Event::Cycle, None),
                        (
                            Event::Instr(Val::Vector(vec![Val::I64(1), Val::Symbolic(result)])),
                            Some(And(Box::new(Var(flag)), Box::new(Bool(true)))),
                        ),
                        (
                            Event::Instr(Val::Vector(vec![Val::I64(0), Val::Symbolic(result)])),
                            Some(And(Box::new(Var(flag)), Box::new(Bool(false)))),
                        ),
                        (
                            Event::Smt(
                                Def::DefineConst(result, bits64(42, 8)),
                                DefAttrs::uninteresting().sail_bitvector(),
                                loc,
                            ),
                            None,
                        ),
                        (Event::Smt(Def::DefineConst(encoding, bits64(index as u64, 8)), attrs, loc), None),
                        (Event::Smt(Def::Assert(Var(flag)), attrs, loc), None),
                        (Event::Smt(Def::DeclareConst(flag, Ty::Bool), attrs, loc), None),
                    ];
                    let actual: Vec<_> = first.events_with_guards_rev().collect();
                    assert_eq!(actual.len(), expected.len());
                    for ((event, guard), (expected_event, expected_guard)) in actual.into_iter().zip(&expected) {
                        assert_eq!(format!("{event:?}"), format!("{expected_event:?}"));
                        assert_eq!(guard, expected_guard.as_ref());
                    }
                }
                let mut expected_counts = if index % 2 == 0 { vec![2, 1] } else { vec![2, 1, 0] };
                expected_counts.extend([length, 1]);
                assert_eq!(first.segment_event_counts(), expected_counts);
                for ((event, guard), (shared_event, shared_guard)) in
                    first.events_with_guards_rev().zip(source.events_with_guards_rev()).take(event_count)
                {
                    assert!(std::ptr::eq(event, shared_event));
                    assert_eq!(guard.map(std::ptr::from_ref), shared_guard.map(std::ptr::from_ref));
                    events.insert(event as *const Event<B64>);
                    guards.extend(guard.map(std::ptr::from_ref));
                }
                let blocks = std::cell::OnceCell::new();
                let Event::Smt(Def::DefineConst(symbol, exp), attrs, _) = second.head_event(0, &blocks) else {
                    unreachable!()
                };
                assert_eq!((*symbol, exp, attrs.attrs), (Sym::from_u32(2), &bits64(42, 8), 3));

                let old = Checkpoint { trace: Arc::new(Some(old)), ..restored.clone() };
                for point in [restored.clone(), old] {
                    let mut replay = Solver::from_checkpoint(&ctx, point);
                    assert_eq!(replay.fresh(), Sym::from_u32(3));
                    assert_eq!(replay.get_cycle_count(), 2);
                    assert_eq!(replay.check_sat(loc), Sat);
                    let mut model = Model::new(&replay);
                    assert!(matches!(model.get_val(&Val::Symbolic(Sym::from_u32(1))).unwrap(),
                        Val::Bits(value) if value == B64::new(index as u64, 8)));
                    assert!(matches!(model.get_val(&Val::Symbolic(result)).unwrap(),
                        Val::Bits(value) if value == B64::new(42, 8)));
                    assert!(replay.is_sail_bitvector(result));
                }
            }
            assert_eq!(chains.len(), segments);
            assert_eq!(events.len(), event_count, "各编码必须共用一份后缀事件");
            assert_eq!(guards.len(), guard_count, "各编码必须共用一份守卫");
        }
    }

    #[test]
    fn shared_suffix_drops_deep_restored_checkpoints_on_a_small_stack() {
        const DEPTH: usize = 16_384;
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut trace = Trace::<B64>::new();
                for _ in 1..DEPTH {
                    trace.checkpoint(0);
                }
                let original = trace.checkpoint(0);
                for _ in 1..DEPTH {
                    trace.checkpoint(0);
                }
                let candidate = trace.checkpoint(0);
                let originals = [original.clone(), original.clone(), original.clone()];
                let restored: Vec<_> = candidate.append_suffix_to(&original, &originals).collect();
                assert_eq!(restored.len(), 3);
                assert!(restored.iter().all(|point| point.num == 2 * DEPTH));
                let ancestor = Arc::downgrade(&original.trace);
                drop(originals);
                drop(original);
                drop(trace);
                let mut restored = restored.into_iter();
                drop(restored.next().unwrap());
                assert_eq!(ancestor.strong_count(), 3);
                drop(candidate);
                drop(restored.next().unwrap());
                assert_eq!(ancestor.strong_count(), 1);
                drop(restored.next().unwrap());
                assert_eq!(ancestor.strong_count(), 0);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn shared_suffix_propagates_marks_without_changing_sibling_projections() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix_value = solver.declare_const(Ty::BitVec(8), loc);
        let _ancestor = checkpoint(&mut solver);
        let entry_value = solver.declare_const(Ty::BitVec(8), loc);
        let base = checkpoint(&mut solver);
        let originals = [base.clone(), base.clone()];

        solver.mark_bitvector(prefix_value);
        solver.mark_bitvector(entry_value);
        let local = solver.declare_const(Ty::BitVec(8), loc);
        let root = solver.start_transaction();
        let arm = solver.new_logical_arm(None);
        let (projected, candidate) = solver.with_logical_arm(arm, |solver| {
            let projected = solver.define_const(Var(local), loc);
            (projected, solver.arm_error_snapshot(arm).0)
        });
        solver.rollback_transaction(root);
        let mut restored = candidate.append_suffix_to(&base, &originals);
        let left = restored.next().unwrap();
        let right = restored.next().unwrap();
        assert_eq!(restored.count(), 0);
        let projections =
            [&left, &right, &candidate].map(|point| point.trace().as_ref().unwrap().projected.as_ref().unwrap());
        assert!(Arc::ptr_eq(projections[0], projections[1]));
        assert!(Arc::ptr_eq(projections[0], projections[2]));
        let branch_marks = |point: Checkpoint<B64>| {
            let replay = Solver::from_checkpoint(&ctx, point);
            [prefix_value, entry_value, local, projected].map(|value| replay.is_sail_bitvector(value))
        };
        assert_eq!(branch_marks(base.clone()), [false, false, false, false]);
        assert_eq!(branch_marks(left.clone()), [true, true, false, false]);
        assert_eq!(branch_marks(right.clone()), [true, true, false, false]);
        let mut replay = Solver::from_checkpoint(&ctx, left);
        replay.mark_bitvector(local);
        replay.mark_bitvector(projected);
        let modified = checkpoint(&mut replay);
        assert_eq!(branch_marks(modified), [true, true, true, true]);
        assert_eq!(branch_marks(right), [true, true, false, false]);
        assert_eq!(branch_marks(candidate), [true, true, false, false]);
    }

    #[test]
    fn shared_suffix_preserves_repeated_definition_for_projection_check() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let base = checkpoint(&mut solver);
        let value = solver.define_const(Bool(false), SourceLoc::unknown());
        checkpoint(&mut solver);
        solver.add(Def::DefineConst(value, Bool(true)));
        let restored = base.with_suffix_from(&base, &checkpoint(&mut solver));
        assert_eq!(restored.project_encoding_guard(&base), None);
    }

    #[test]
    #[should_panic(expected = "候选与辅助基点必须共享迹祖先")]
    fn shared_suffix_rejects_unrelated_ancestor() {
        let candidate = Trace::<B64>::new().checkpoint(0);
        let unrelated = Trace::new().checkpoint(0);
        candidate.append_suffix_to(&unrelated, &[]).count();
    }

    #[test]
    fn isolated_checkpoint_preserves_definitions_and_rebases_only_new_constraints() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut execution = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let enum_id = execution.get_enum(Name::from_u32(214), 2);
        let choice = execution.declare_const(Ty::Bool, loc);
        let derived = execution.define_const(Var(choice), loc);
        let enum_value = execution.declare_const(Ty::Enum(enum_id), loc);
        execution.assert(Var(choice));
        execution.trace_call(Name::from_u32(215));
        let full = checkpoint(&mut execution);

        let isolated = full.with_instruction_assertions(&Val::Unit);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let helper_ctx = Context::new(Config::new());
        let mut helper = Solver::from_checkpoint(&helper_ctx, isolated.clone());
        assert_eq!(helper.check_sat(loc), Sat);
        helper.assert(Not(Box::new(Var(derived))));
        assert_eq!(helper.check_sat(loc), Sat);
        helper.trace_call(Name::from_u32(216));
        let _intermediate = checkpoint(&mut helper);
        let new_symbol = helper.declare_const(Ty::Bool, loc);
        assert_ne!(new_symbol, choice);
        assert_ne!(new_symbol, derived);
        assert_ne!(new_symbol, enum_value);
        let new_enum = helper.get_enum(Name::from_u32(217), 2);
        let enum_symbol = helper.declare_const(Ty::Enum(new_enum), loc);
        helper.assert_eq(Var(enum_symbol), Enum(new_enum.first_member()));
        helper.assert(Var(new_symbol));
        let candidate = checkpoint(&mut helper);

        let combined = full.with_suffix_from(&isolated, &candidate);
        let events = combined.trace().as_ref().unwrap().to_vec();
        assert_eq!(events.iter().filter(|event| matches!(event, Event::Function { call: true, .. })).count(), 2);
        assert_eq!(events.iter().filter(|event| matches!(event, Event::Smt(Def::Assert(_), _, _))).count(), 4);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let verified_ctx = Context::new(Config::new());
        let mut verified = Solver::from_checkpoint(&verified_ctx, combined);
        assert_eq!(verified.check_sat(loc), Unsat);

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let next_helper_ctx = Context::new(Config::new());
        let mut helper = Solver::from_checkpoint(&next_helper_ctx, isolated.clone());
        helper.assert(Var(derived));
        helper.assert_eq(Enum(enum_id.first_member()), Var(enum_value));
        let combined = full.with_suffix_from(&isolated, &checkpoint(&mut helper));
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let next_verified_ctx = Context::new(Config::new());
        let mut verified = Solver::from_checkpoint(&next_verified_ctx, combined);
        assert_eq!(verified.check_sat(loc), Sat);
    }

    #[test]
    fn instruction_checkpoint_keeps_only_instruction_derived_assertions() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut execution = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let op = execution.declare_const(Ty::Bool, loc);
        let fpr = execution.declare_const(Ty::BitVec(32), loc);
        let first = execution.define_const(Var(op), loc);
        let second = execution.define_const(Var(first), loc);
        let mixed = execution
            .define_const(And(Box::new(Var(second)), Box::new(Eq(Box::new(Var(fpr)), Box::new(bits64(0, 32))))), loc);
        let function = execution.fresh();
        execution.add(DeclareFun(function, vec![Ty::Bool], Ty::Bool));
        let unknown = execution.define_const(App(function, vec![Var(op)]), loc);
        execution.assert(Var(op));
        execution.assert(Var(second));
        execution.assert_eq(Var(fpr), bits64(0, 32));
        execution.assert(Var(mixed));
        execution.assert(Var(unknown));
        execution.assert(Bool(true));
        let full = checkpoint(&mut execution);

        let instruction = Val::<B64>::Symbolic(op);
        let isolated = full.with_instruction_assertions(&instruction);
        let kept: Vec<_> = isolated
            .trace()
            .as_ref()
            .unwrap()
            .to_vec()
            .into_iter()
            .filter_map(|event| if let Event::Smt(Def::Assert(exp), _, _) = event { Some(exp.clone()) } else { None })
            .collect();
        assert_eq!(kept.len(), 3);
        assert!(kept.contains(&Var(op)));
        assert!(kept.contains(&Var(second)));
        assert!(kept.contains(&Bool(true)));

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let helper_ctx = Context::new(Config::new());
        let mut helper = Solver::from_checkpoint(&helper_ctx, isolated.clone());
        assert_eq!(helper.check_sat(loc), Sat);
        assert_eq!(helper.check_sat_with(&Not(Box::new(Var(op))), loc), Unsat);
        assert_eq!(helper.check_sat_with(&Neq(Box::new(Var(fpr)), Box::new(bits64(0, 32))), loc), Sat);
        helper.assert_eq(Var(fpr), bits64(1, 32));
        let combined = full.with_suffix_from(&isolated, &checkpoint(&mut helper));
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let verified_ctx = Context::new(Config::new());
        let mut verified = Solver::from_checkpoint(&verified_ctx, combined);
        assert_eq!(verified.check_sat(loc), Unsat);
    }

    #[test]
    fn get_struct_with_enum_field_after_checkpoint_replay() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let enum_id = solver.get_enum(Name::from_u32(13), 3);
        let enum_sym = solver.declare_const(Ty::Enum(enum_id), SourceLoc::unknown());
        let bits_sym = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let enum_member = EnumMember { enum_id, member: 2 };
        solver.assert_eq(Var(enum_sym), Enum(enum_member));
        solver.assert_eq(Var(bits_sym), bv!("10101010"));

        let enum_field = Name::from_u32(100);
        let bits_field = Name::from_u32(101);
        let mut fields = StructFields::with_capacity(2);
        fields.insert(enum_field, Val::Symbolic(enum_sym));
        fields.insert(bits_field, Val::Symbolic(bits_sym));
        let value = Val::Struct(fields);

        let checkpoint = checkpoint(&mut solver);
        let mut replayed = Solver::from_checkpoint(&ctx, checkpoint);
        assert_eq!(replayed.check_sat(SourceLoc::unknown()), Sat);

        let mut model = Model::new(&replayed);
        let resolved = model.get_val(&value).unwrap();

        let mut expected_fields = StructFields::with_capacity(2);
        expected_fields.insert(enum_field, Val::Enum(enum_member));
        expected_fields.insert(bits_field, Val::Bits(B64::new(0b10101010, 8)));
        assert_eq!(resolved, Val::Struct(expected_fields));
    }

    #[test]
    fn smt_func() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        cfg.set_param_value("model", "true");
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareFun(Sym::from_u32(0), vec![Ty::BitVec(2), Ty::BitVec(4)], Ty::BitVec(8)));
        solver.add(DeclareConst(Sym::from_u32(1), Ty::BitVec(8)));
        solver.add(DeclareConst(Sym::from_u32(2), Ty::BitVec(2)));
        solver
            .add(Assert(Eq(Box::new(App(Sym::from_u32(0), vec![bv!("10"), bv!("0110")])), Box::new(bv!("01011011")))));
        solver.add(Assert(Eq(Box::new(App(Sym::from_u32(0), vec![var(2), bv!("0110")])), Box::new(var(1)))));
        solver.add(Assert(Eq(Box::new(var(2)), Box::new(bv!("10")))));
        assert!(solver.check_sat(SourceLoc::unknown()) == Sat);
        let mut model = Model::new(&solver);
        let val = model.get_var(Sym::from_u32(1)).unwrap().unwrap_exp();
        assert!(match val {
            Bits64(bv) if bv == B64::new(0b01011011, 8) => true,
            _ => false,
        });
    }

    #[test]
    fn array() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::Array(Box::new(Ty::BitVec(3)), Box::new(Ty::BitVec(4)))));
        solver.add(DeclareConst(Sym::from_u32(1), Ty::BitVec(3)));
        solver.add(Assert(Neq(
            Box::new(Select(
                Box::new(Store(Box::new(var(0)), Box::new(var(1)), Box::new(bv!("0101")))),
                Box::new(var(1)),
            )),
            Box::new(bv!("0101")),
        )));
        assert!(solver.check_sat(SourceLoc::unknown()) == Unsat);
    }

    /// `take_stashed_model` 是"跳过终值重解"的依据：Sat check 后缓存模型，
    /// 新增 `Def::Assert` 使缓存失效。关键语义：后续 **Unsat 探测**
    /// （check_sat_with 探针，如 `__monomorphize` 的唯一性探测）不能让缓存
    /// 失效——Z3 自己会丢弃"最后模型"，但缓存模型满足的当前断言集没变。
    #[test]
    fn 模型缓存跟踪新增断言且不被unsat探测失效() {
        let cfg = Config::new();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::Bool));

        assert!(solver.take_stashed_model().is_none(), "从未 check 过的 solver 无缓存模型");

        // Unsat 的 check 不产生缓存
        solver.add(Assert(Bool(false)));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
        assert!(solver.take_stashed_model().is_none());

        // Sat 后缓存可用
        let cfg2 = Config::new();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx2 = Context::new(cfg2);
        let mut solver = Solver::<B64>::new(&ctx2);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::Bool));
        // 钉住 var0 = true（此断言先使缓存失效，随后重新 Sat 产生新缓存）
        solver.add(Assert(Var(Sym::from_u32(0))));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        assert_eq!(
            solver.take_stashed_model().expect("SAT 查询必须缓存模型").get_var(Sym::from_u32(0)).unwrap().unwrap_exp(),
            Bool(true),
            "首次 SAT 缓存必须给出 var0 的具体值"
        );
        assert!(solver.take_stashed_model().is_none(), "取出后缓存应转移为空");

        // 重新 Sat 恢复缓存
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        assert!(solver.has_stashed_model());

        // Unsat 探测（var0 已钉成 true，取反必 Unsat）不清空缓存
        assert_eq!(solver.check_sat_with(&Not(Box::new(Var(Sym::from_u32(0)))), SourceLoc::unknown()), Unsat);
        assert_eq!(
            solver.take_stashed_model().expect("SAT 查询必须缓存模型").get_var(Sym::from_u32(0)).unwrap().unwrap_exp(),
            Bool(true),
            "UNSAT 探测后保留模型中 var0 的具体值"
        );

        // check_sat_with 的 Sat 查询同样刷新缓存（assumption 只收紧约束）
        assert_eq!(solver.check_sat_with(&Var(Sym::from_u32(0)), SourceLoc::unknown()), Sat);
        assert_eq!(
            solver.take_stashed_model().expect("SAT 查询必须缓存模型").get_var(Sym::from_u32(0)).unwrap().unwrap_exp(),
            Bool(true),
            "带假设 SAT 缓存中 var0 的具体值"
        );

        // 新增 Assert 后缓存失效（即使是语义上恒真的断言）
        solver.add(Assert(Bool(true)));
        assert!(solver.take_stashed_model().is_none(), "新增断言后缓存必须失效");
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        assert_eq!(
            solver.take_stashed_model().expect("SAT 查询必须缓存模型").get_var(Sym::from_u32(0)).unwrap().unwrap_exp(),
            Bool(true),
            "新增断言并重新求解后缓存中 var0 的具体值"
        );
    }

    /// 复用缓存模型与重解取模型结果一致：断言集未变时，缓存模型满足当前
    /// 全部断言，跳过重解不改变物化值的可用性。
    #[test]
    fn 复用缓存模型与重解结果一致() {
        let cfg = Config::new();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        solver.add(DeclareConst(Sym::from_u32(0), Ty::BitVec(8)));
        solver.add(Assert(Bvugt(Box::new(var(0)), Box::new(bv!("00000101")))));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);

        // 模拟 __monomorphize 的唯一性探测：Unsat 的 check_sat_with 之后再取缓存
        assert_eq!(
            solver.check_sat_with(&Bvult(Box::new(var(0)), Box::new(bv!("00000010"))), SourceLoc::unknown()),
            Unsat
        );
        let reused = {
            let mut model = solver.take_stashed_model().expect("Unsat 探测后缓存应仍可用");
            match model.get_var(Sym::from_u32(0)).unwrap() {
                ModelVal::Exp(Bits64(value)) => value,
                other => panic!("期望位向量模型值，实际 {:?}", other),
            }
        };
        assert!(reused.lower_u64() > 5, "缓存模型应满足既有约束 x > 5，实际 {}", reused.lower_u64());

        // 重解一次取模型，值同样满足约束（两个模型可以不同，但都必须满足约束）
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Sat);
        let resolved = {
            let mut model = Model::new(&solver);
            match model.get_var(Sym::from_u32(0)).unwrap() {
                ModelVal::Exp(Bits64(value)) => value,
                other => panic!("期望位向量模型值，实际 {:?}", other),
            }
        };
        assert!(resolved.lower_u64() > 5, "重解模型应满足既有约束 x > 5，实际 {}", resolved.lower_u64());
    }

    /// deadline 查询可在限时内完成，也可返回 CheckSat 超时错误；两种结果
    /// 都不应破坏同一 solver 后续的正常查询。watchdog 的确定性中断另有专测。
    #[cfg(feature = "smt-thread-interrupt")]
    #[test]
    fn deadline查询完成或中断后仍可重用() {
        let cfg = Config::new();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        // 64 位乘法逆运算用于触发限时调用；具体求解器可能很快找到解。
        let p = Sym::from_u32(0);
        let q = Sym::from_u32(1);
        solver.add(DeclareConst(p, Ty::BitVec(64)));
        solver.add(DeclareConst(q, Ty::BitVec(64)));
        solver.add(DeclareConst(Sym::from_u32(2), Ty::BitVec(64)));
        solver.add(Assert(Eq(Box::new(Bvmul(Box::new(Var(p)), Box::new(Var(q)))), Box::new(Var(Sym::from_u32(2))))));
        // 固定乘积，让两次查询使用相同断言。
        let prime_bits: Vec<bool> = (0..64).rev().map(|i| (0xC71CA6CBB5F1B7AEu64 >> i) & 1 == 1).collect();
        solver.add(Assert(Eq(Box::new(Var(Sym::from_u32(2))), Box::new(Bits(prime_bits)))));

        let result = solver.check_sat_deadline(SourceLoc::unknown(), Duration::from_millis(1));
        match result {
            Sat => (),
            SmtResult::Error(smt_error) => {
                let message = format!("{}", smt_error);
                assert!(message.contains("CheckSat"), "超时错误应标记 CheckSat 操作，实际 {}", message);
            }
            other => panic!("1ms deadline 下应返回 Sat 或超时，实际 {:?}", other),
        }

        // 给足时间后同一 solver 状态可正常求解（软中断不破坏 solver 状态的后续使用）
        let result = solver.check_sat_deadline(SourceLoc::unknown(), Duration::from_secs(60));
        assert_eq!(result, Sat);
    }
}

pub use z3_timeout::configure_z3_timeout;
pub(crate) use z3_timeout::interrupt_program_checks;

#[cfg(test)]
mod transaction_tests;

// 私有属性只通过缓存镜像受控进出，不向调用方暴露核心字段。
impl From<DefAttrs> for crate::executor::path_cache::event::DefAttrs {
    fn from(value: DefAttrs) -> Self {
        // 汇合选择只随可执行检查点传递，路径缓存的事件格式维持原样。
        Self { bits: value.attrs & 3 }
    }
}
impl From<crate::executor::path_cache::event::DefAttrs> for DefAttrs {
    fn from(value: crate::executor::path_cache::event::DefAttrs) -> Self {
        assert_eq!(value.bits & !3, 0, "缓存定义属性包含未知位");
        Self { attrs: value.bits }
    }
}
impl From<ReadOpts> for crate::executor::path_cache::event::ReadOpts {
    fn from(value: ReadOpts) -> Self {
        Self { is_exclusive: value.is_exclusive, is_ifetch: value.is_ifetch }
    }
}
impl From<crate::executor::path_cache::event::ReadOpts> for ReadOpts {
    fn from(value: crate::executor::path_cache::event::ReadOpts) -> Self {
        Self { is_exclusive: value.is_exclusive, is_ifetch: value.is_ifetch }
    }
}
impl From<WriteOpts> for crate::executor::path_cache::event::WriteOpts {
    fn from(value: WriteOpts) -> Self {
        Self { is_exclusive: value.is_exclusive }
    }
}
impl From<crate::executor::path_cache::event::WriteOpts> for WriteOpts {
    fn from(value: crate::executor::path_cache::event::WriteOpts) -> Self {
        Self { is_exclusive: value.is_exclusive }
    }
}

impl<B> Checkpoint<B> {
    pub(crate) fn path_cache_parts(&self) -> (usize, u32, &Arc<Option<Trace<B>>>) {
        (self.num, self.next_var, &self.trace)
    }
    pub(crate) fn from_path_cache_parts(num: usize, next_var: u32, trace: Arc<Option<Trace<B>>>) -> Self {
        Self { num, next_var, trace, cycles: 0, witnesses: WitnessPool::default() }
    }
}
impl<B> Trace<B> {
    pub(crate) fn path_cache_parts(&self) -> (usize, impl Iterator<Item = &Event<B>>, &Arc<Option<Trace<B>>>) {
        (self.checkpoints, self.head_events(), &self.tail)
    }
    pub(crate) fn path_cache_head(&self) -> (usize, impl Iterator<Item = &Event<B>>, Option<&Arc<TraceHead<B>>>) {
        (self.local_len(), self.local_events(), self.head_prefix.as_ref())
    }
    pub(crate) fn path_cache_prefix(
        events: Vec<Event<B>>,
        event_guards: Vec<(usize, Arc<EventGuard>)>,
    ) -> Arc<TraceHead<B>> {
        let memory_events = events.iter().filter(|event| event.is_memory_read_or_write()).count();
        Arc::new(TraceHead {
            events,
            event_guards,
            memory_events,
            memory_events_before_arm: 0,
            replay_cache: OnceLock::new(),
        })
    }
    pub(crate) fn from_path_cache_parts(
        checkpoints: usize,
        head: Vec<Event<B>>,
        event_guards: Vec<(usize, Arc<EventGuard>)>,
        head_prefix: Option<Arc<TraceHead<B>>>,
        tail: Arc<Option<Trace<B>>>,
    ) -> Self {
        let memory_events = head.iter().filter(|event| event.is_memory_read_or_write()).count()
            + head_prefix.as_ref().map_or(0, |prefix| prefix.memory_events)
            + tail.as_ref().as_ref().map_or(0, |tail| tail.memory_events);
        Self { checkpoints, head, event_guards, sealed_head: None, head_prefix, projected: None, tail, memory_events }
            .seal()
    }
}

/// 仅单测使用的当前线程求解查询次数，不进入生产路径。
#[cfg(test)]
pub(crate) fn test_query_count() -> usize {
    z3_timeout::test_query_count()
}

#[cfg(test)]
impl<B: BV> Solver<'_, B> {
    /// 在独立求解器中核对活动路径的位宽和数据，包括事务内的守卫。
    pub(crate) fn assert_test_bitvector(&self, value: &Val<B>, expected: B) {
        use smtlib::Exp::{Bits, Neq, Or, Var};

        let info = SourceLoc::unknown();
        let mut config = Config::new();
        config.solver_options.no_smt = false;
        let context = Context::new(config);
        let mut verification = Solver::from_checkpoint(&context, self.checkpoint_snapshot());
        assert!(verification.check_sat(info).is_sat().unwrap(), "要验证的路径必须可达");
        let unequal = |actual, expected| Neq(Box::new(actual), Box::new(expected));
        let width = expected.len();
        let different = match value {
            Val::Bits(actual) => {
                assert_eq!(*actual, expected);
                return;
            }
            Val::Symbolic(data) => {
                assert_eq!(verification.length(*data), Some(width));
                unequal(Var(*data), Bits(expected.to_vec()))
            }
            Val::SymBits { data, len, cap } => {
                assert_eq!(verification.length(*data), Some(*cap));
                assert_eq!(verification.length(*len), Some(128));
                assert!(width <= *cap);
                let mut padded = expected.to_vec();
                padded.resize(*cap as usize, false);
                Or(
                    Box::new(unequal(Var(*len), smtlib::bits64(u64::from(width), 128))),
                    Box::new(unequal(Var(*data), Bits(padded))),
                )
            }
            _ => panic!("预期位向量，实际 {value:?}"),
        };
        assert!(verification.check_sat_with(&different, info).is_unsat().unwrap(), "{value:?} 与 {expected:?} 不同");
    }
}

// 只在显式内存采样时遍历；不创建 checkpoint、不翻译表达式、不查询 Z3。
impl<B: BV> Checkpoint<B> {
    pub fn estimated_bytes(&self, seen: &mut HashSet<usize>) -> usize {
        std::mem::size_of_val(self) + estimated_tail_bytes(&self.trace, seen) + self.witnesses.estimated_bytes(seen)
    }
}
fn estimated_tail_bytes<B: BV>(tail: &Arc<Option<Trace<B>>>, seen: &mut HashSet<usize>) -> usize {
    let mut bytes = 0;
    let mut tail = tail;
    loop {
        let new_segment = seen.insert(Arc::as_ptr(tail) as usize);
        if new_segment {
            bytes += std::mem::size_of::<Option<Trace<B>>>();
        }
        let Some(trace) = tail.as_ref() else {
            break;
        };
        bytes += trace.estimated_head_bytes(seen, new_segment);
        tail = &trace.tail;
    }
    bytes
}

impl<B: BV> Trace<B> {
    fn estimated_head_bytes(&self, seen: &mut HashSet<usize>, new_segment: bool) -> usize {
        use crate::executor::stats::memory_stats::event_heap_bytes;
        let mut bytes = self.event_guards.iter().map(|(_, guard)| guard.heap_bytes(seen)).sum::<usize>();
        if new_segment {
            bytes += self.head.capacity() * mem::size_of::<Event<B>>()
                + self.head.iter().map(event_heap_bytes).sum::<usize>()
                + self.event_guards.capacity() * mem::size_of::<(usize, Arc<EventGuard>)>();
            if let Some(projected) = &self.projected {
                bytes += error_snapshot::Segment::estimated_bytes(projected, seen);
            }
        }
        // 共享段的固定载荷只统计一次，每次登记仍检查按需展开的守卫。
        for head in self.head_prefix.iter().chain(&self.sealed_head) {
            if seen.insert(Arc::as_ptr(head) as usize) {
                bytes += mem::size_of::<TraceHead<B>>()
                    + head.replay_cache.get().map_or(0, arm_replay::TraceHeadReplayCache::heap_bytes)
                    + head.events.capacity() * mem::size_of::<Event<B>>()
                    + head.events.iter().map(event_heap_bytes).sum::<usize>()
                    + head.event_guards.capacity() * mem::size_of::<(usize, Arc<EventGuard>)>();
            }
            bytes += head.event_guards.iter().map(|(_, guard)| guard.heap_bytes(seen)).sum::<usize>();
        }
        bytes
    }
}

impl<B: BV> Solver<'_, B> {
    pub fn estimated_trace_bytes(&self, seen: &mut HashSet<usize>) -> usize {
        std::mem::size_of_val(&self.trace)
            + self.trace.estimated_head_bytes(seen, true)
            + estimated_tail_bytes(&self.trace.tail, seen)
    }
}

// 有界短探针的只读逐查询诊断。
pub(crate) use z3_timeout::{probe_query_event, probe_query_timings_enabled, thread_smt_check_count, ArmErrorSmtCall};
