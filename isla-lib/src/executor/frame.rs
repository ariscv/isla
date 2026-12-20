// BSD 2-Clause License
//
// Copyright (c) 2019-2024 Alasdair Armstrong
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

use crate::executor::stats::region_cost as cost;
use ahash;

use std::collections::{HashMap, HashSet};
use std::mem;
use std::sync::{Arc, OnceLock};

use crate::bitvector::BV;
use crate::error::{ExecError, SmtError, Z3Timeout};
use crate::executor::execution_limits::{splitmix64, ExecutionLimitPathState};
use crate::executor::path_timing::{PathTimeTotals, PathTiming};
use crate::executor::stats::path_account;
use crate::executor::task::{Task, TaskId, TaskState, WriteSet};
use crate::executor::SpeculationMode;
use crate::fraction::Fraction;
use crate::ir::*;
use crate::memory::Memory;
use crate::register::RegisterBindings;
use crate::smt::{smtlib, Checkpoint, EventGuard, Solver, Sym};
use crate::timeout::{SmtCallStats, SmtDumpNames};
#[cfg(feature = "tracetool")]
use crate::tracetool::TracePerPath;

/// 入口前缀执行到此调用位置时，恢复各自的编码检查点。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct EntryResume {
    pub function: Name,
    pub pc: usize,
    pub callers: Backtrace,
}

pub(super) struct SharedEncodings<B> {
    resume_at: Arc<[EntryResume]>,
    prefix: Checkpoint<B>,
    originals: Vec<Checkpoint<B>>,
    sibling_roots: Box<[usize]>,
}

#[derive(Clone)]
pub struct LocalDebugProbes {
    pub probe_this_function: bool,
}

#[derive(Clone)]
pub struct LocalState<'ir, B> {
    pub(super) call_instance: usize,
    pub(super) loop_attempt_seen: bool,
    /// 当前路径继承的根区域拒绝次数；仅用于终态来源诊断。
    pub(super) region_fallbacks: usize,
    pub(super) vars: Bindings<'ir, B>,
    /// 无序执行的架构周期数；空值表示尚未推进。
    pub(super) cycles: Option<Val<B>>,
    pub(super) regs: RegisterBindings<'ir, B>,
    pub(super) lets: Arc<IndexedBindings<UVal<'ir, B>>>,
    pub(super) probes: LocalDebugProbes,
    // 记录输出或枚举开启时保存路径上纯计算的符号区间，随分叉、调用和保存点一起复制。
    pub(super) pure_definitions: Vec<(u32, u32)>,
    pub(super) enumerate_merges: bool,
    pub(super) speculative_access: Option<super::region_merge::AccessLog<B>>,
    // 只保存本路径断言过的具体候选决定。
    pub(super) concrete_choices: Option<HashMap<Sym, bool>>,
    // 表达式地址在 IR 生命周期内稳定；缓存只跨同一条指令的分叉重试。
    pub(super) expression_values: HashMap<usize, Val<B>>,
    pub(super) expression_retry_operands: Option<Vec<Val<B>>>,
}

impl<'ir, B: BV> LocalState<'ir, B> {
    fn remap_symbols(&mut self, remap: &crate::smt::SymRemap) {
        for value in self.vars.values_mut().chain(cost::make_mut(&mut self.lets).values_mut()) {
            if let UVal::Init(value) = value {
                *value = value.remap_symbols(remap);
            }
        }
        self.regs.remap_symbols(remap);
        if let Some(cycles) = &mut self.cycles {
            *cycles = cycles.remap_symbols(remap);
        }
        for value in self.expression_values.values_mut() {
            *value = value.remap_symbols(remap);
        }
        if let Some(values) = &mut self.expression_retry_operands {
            for value in values {
                *value = value.remap_symbols(remap);
            }
        }
        if let Some(access) = &mut self.speculative_access {
            *access = access.remap_symbols(remap);
        }
        if let Some(choices) = &mut self.concrete_choices {
            *choices = choices.drain().map(|(symbol, choice)| (remap.get(symbol), choice)).collect();
        }
        for (start, end) in &mut self.pure_definitions {
            *start = remap.get(Sym::from_u32(*start)).as_u32();
            *end = remap.get(Sym::from_u32(*end)).as_u32();
        }
    }

    pub fn should_probe(&self, shared_state: &SharedState<'ir, B>, id: &Name) -> bool {
        if !self.probes.probe_this_function {
            return false;
        }

        shared_state.probes.contains(id)
    }

    pub fn collect_symbolic_variables(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        for (_, var) in self.vars.iter().chain(self.lets.iter()) {
            if let UVal::Init(value) = var {
                value.collect_symbolic_variables(vars)
            }
        }
        for value in self.expression_values.values() {
            value.collect_symbolic_variables(vars);
        }
        if let Some(cycles) = &self.cycles {
            cycles.collect_symbolic_variables(vars);
        }
        for (_, reg) in self.regs.iter() {
            reg.collect_symbolic_variables(vars)
        }
    }
}

/// The callstack is implemented as a closure that restores the
/// caller's stack frame. It additionally takes the shared state as
/// input also to avoid ownership issues when creating the closure.
pub(super) type Stack<'ir, B> = Option<
    Arc<
        dyn 'ir
            + Send
            + Sync
            + Fn(Val<B>, &mut LocalFrame<'ir, B>, &SharedState<'ir, B>, &mut Solver<B>) -> Result<(), ExecError>,
    >,
>;

pub type Backtrace = Vec<(Name, usize)>;

pub fn backtrace_string<'ir>(backtrace: &[(Name, usize)], symtab: &Symtab<'ir>) -> String {
    let mut formatted = String::new();
    for (name, _) in backtrace {
        formatted.push_str(symtab.to_str(*name));
        formatted.push('\n')
    }
    formatted
}

pub(super) struct ArmErrorMemoryGuards {
    guards: Vec<(usize, Arc<EventGuard>)>,
    expressions: OnceLock<Vec<(usize, smtlib::Exp<Sym>)>>,
}

impl ArmErrorMemoryGuards {
    pub(super) fn shared(guards: Vec<(usize, Arc<EventGuard>)>) -> Option<Arc<Self>> {
        (!guards.is_empty()).then(|| Arc::new(Self { guards, expressions: OnceLock::new() }))
    }

    pub(super) fn estimated_bytes(guards: &Arc<Self>, seen: &mut HashSet<usize>) -> usize {
        if !seen.insert(Arc::as_ptr(guards) as usize) {
            return 0;
        }
        mem::size_of::<Self>()
            + 2 * mem::size_of::<usize>()
            + guards.guards.capacity() * mem::size_of::<(usize, Arc<EventGuard>)>()
            + guards.guards.iter().map(|(_, guard)| guard.heap_bytes(seen)).sum::<usize>()
            + guards.expressions.get().map_or(0, |expressions| {
                expressions.capacity() * mem::size_of::<(usize, smtlib::Exp<Sym>)>()
                    + expressions.iter().map(|(_, exp)| super::stats::memory_stats::exp_heap_bytes(exp)).sum::<usize>()
            })
    }
}

type RetryRemainder = Option<Box<(Sym, super::SourceLoc, Vec<smtlib::Exp<Sym>>)>>;

/// A `Frame` is an immutable snapshot of the program state while it
/// is being symbolically executed.
#[derive(Clone)]
pub struct Frame<'ir, B> {
    pub(super) control_observation: Option<super::control_observation::ControlObservation>,
    // ATTENTION git-block: 不要恢复旧字段 branch_conditions。
    // 分支约束已经作为 SMT Assert 保存在 solver 的 trace/checkpoint 中；Frame 只保存执行状态。
    // 若在 Frame 中再缓存一份条件，fork、事务回滚和 checkpoint 恢复时可能出现两份约束不一致。
    pub(super) path_time_totals: PathTimeTotals,
    pub(super) path_smt_stats: SmtCallStats,
    pub(super) path_account: Option<Arc<path_account::Totals>>,
    pub(super) function_name: Name,
    pub(super) pc: usize,
    pub(super) speculation_mode: SpeculationMode,
    // 符号悲观断言拒绝后，按普通分叉重跑到原区域汇合点。
    pub(super) region_replay: Option<(usize, crate::ir::regions::RegionPoint)>,
    pub(super) prefix_resume: Option<super::region_engine::prefix_resume::Site>,
    pub(super) region_execution: Option<super::region_merge::RegionExecution>,
    pub(super) region_merge_records: super::MergeHistory<B>,
    pub(super) arm_error: Option<(ExecError, bool)>,
    pub(super) arm_error_reads: Vec<Option<usize>>,
    pub(super) arm_error_slice: Option<super::region_merge::loop_control::ControlSlice>,
    pub(super) arm_error_memory_guards: Option<Arc<ArmErrorMemoryGuards>>,
    pub(super) pending_join_branch: Option<Arc<smtlib::Exp<Sym>>>,
    pub(super) retry_remainder: RetryRemainder,
    pub(super) pending_retry_operand: Option<(usize, Val<B>)>,
    pub(super) pending_loop_split: Option<super::region_merge::loop_control::PendingLoopSplit<B>>,
    pub(super) loop_control_retry: Option<super::region_merge::loop_control::Retry<B>>,
    pub(super) loop_control_sites: Option<Arc<[crate::ir::regions::loop_control::Site]>>,
    pub(super) execution_limit_state: Arc<ExecutionLimitPathState>,
    pub(super) encoding_root: Option<usize>,
    pub(super) shared_encodings: Option<Arc<SharedEncodings<B>>>,
    pub(super) local_state: Arc<LocalState<'ir, B>>,
    pub(super) memory: Arc<Memory<B>>,
    pub(super) instrs: &'ir [Instr<Name, B>],
    pub(super) stack_vars: Arc<Vec<Arc<IndexedBindings<UVal<'ir, B>>>>>,
    pub(super) stack_call: Stack<'ir, B>,
    pub(super) backtrace: Arc<Backtrace>,
    pub(super) function_assumptions: Arc<HashMap<Name, Vec<(Vec<Val<B>>, Val<B>)>>>,
    pub(super) pc_counts: Arc<HashMap<B, usize>>,
    pub(super) taken_interrupts: Arc<Vec<(TaskId, u8)>>,
    /*
     * ATTENTION git-block:
     * 不要恢复旧字段 `pub(super) branch_conditions: Vec<crate::smt::smtlib::Exp<crate::smt::Sym>>,`。
     * 该字段来自 origin/dev-isarch-pathmerge；字段本身由 dea623a
     * `feat(executor): add ForkTreeNode + StateSerialize trait + IR merge annotation stub` 引入。
     * 真正需要它的是 38923e3 `feat(executor): add N-way merge_frames with write-set-aware constraint diffing`，
     * 用途是 `merge_frames` 通过 `branch_conditions[fork_depth..]` 计算执行语义级路径条件；
     * 更早的 9d561d1 也出现过 `frame.branch_conditions.push(...)` 的 exec-around 实验逻辑。
     * 分支条件是 itrace/path 级别的观测元数据，必须保存在 trace_path 内部。
     * 这里故意保留一个被注释掉且带说明的旧字段形状，方便当前 review 识别并忽略；
     * 将来合并旧分支时，如果旧字段被带回到这个位置，应优先触发人工 review，而不是直接恢复字段。
     */
    // pub(super) branch_conditions: Vec<crate::smt::smtlib::Exp<crate::smt::Sym>>, // git-block: use trace_path
    #[cfg(feature = "tracetool")]
    pub(super) trace_path: Arc<TracePerPath>,
}

pub fn unfreeze_frame<'ir, B: BV>(frame: &Frame<'ir, B>) -> LocalFrame<'ir, B> {
    LocalFrame {
        control_observation: frame.control_observation.clone(),
        path_timing: PathTiming::from_snapshot(frame.path_time_totals),
        path_account: frame.path_account.clone(),
        path_smt_stats: frame.path_smt_stats.clone(),
        function_name: frame.function_name,
        pc: frame.pc,
        speculation_mode: frame.speculation_mode,
        region_execution: frame.region_execution.clone(),
        prefix_resume: frame.prefix_resume,
        region_replay: frame.region_replay,
        region_merge_records: frame.region_merge_records.clone(),
        region_arrivals: Vec::new(),
        region_arm: None,
        retry_remainder: frame.retry_remainder.clone(),
        arm_error: frame.arm_error.clone(),
        arm_error_memory_guards: frame.arm_error_memory_guards.clone(),
        pending_join_branch: frame.pending_join_branch.clone(),
        pending_retry_operand: frame.pending_retry_operand.clone(),
        pending_loop_split: frame.pending_loop_split.clone(),
        loop_control_retry: frame.loop_control_retry.clone(),
        loop_control_sites: frame.loop_control_sites.clone(),
        execution_limit_state: Arc::clone(&frame.execution_limit_state),
        encoding_root: frame.encoding_root,
        shared_encodings: frame.shared_encodings.clone(),
        local_state: Arc::clone(&frame.local_state),
        memory: Memory::fork_for_frame(&frame.memory),
        instrs: frame.instrs,
        stack_vars: Arc::clone(&frame.stack_vars),
        stack_call: frame.stack_call.clone(),
        backtrace: Arc::clone(&frame.backtrace),
        function_assumptions: Arc::clone(&frame.function_assumptions),
        pc_counts: Arc::clone(&frame.pc_counts),
        taken_interrupts: Arc::clone(&frame.taken_interrupts),
        #[cfg(feature = "tracetool")]
        trace_path: Arc::clone(&frame.trace_path),
    }
}

/// A `LocalFrame` is a mutable frame which is used by a currently
/// executing thread. It is turned into an immutable `Frame` when the
/// control flow forks on a choice, which can be shared by threads.
pub struct LocalFrame<'ir, B> {
    pub(super) control_observation: Option<super::control_observation::ControlObservation>,
    pub(super) path_timing: PathTiming,
    pub(super) path_smt_stats: SmtCallStats,
    pub(super) path_account: Option<Arc<path_account::Totals>>,
    pub(super) function_name: Name,
    pub(super) pc: usize,
    pub(super) speculation_mode: SpeculationMode,
    // 符号悲观断言拒绝后，按普通分叉重跑到原区域汇合点。
    pub(super) region_replay: Option<(usize, crate::ir::regions::RegionPoint)>,
    pub(super) region_execution: Option<super::region_merge::RegionExecution>,
    pub(super) prefix_resume: Option<super::region_engine::prefix_resume::Site>,
    /// 未能汇合的已到达片段，仅在活动区域的挂起边界上传递。
    pub(super) region_arrivals: Vec<LocalFrame<'ir, B>>,
    pub(super) region_arm: Option<crate::smt::LogicalArm>,
    /// 余集随互补片段或普通子任务移交，进入重试前交给当前求解器。
    pub(super) retry_remainder: RetryRemainder,
    pub(super) region_merge_records: super::MergeHistory<B>,
    pub(super) arm_error: Option<(ExecError, bool)>,
    pub(super) arm_error_memory_guards: Option<Arc<ArmErrorMemoryGuards>>,
    pub(super) pending_join_branch: Option<Arc<smtlib::Exp<Sym>>>,
    pub(super) pending_retry_operand: Option<(usize, Val<B>)>,
    pub(super) pending_loop_split: Option<super::region_merge::loop_control::PendingLoopSplit<B>>,
    pub(super) loop_control_retry: Option<super::region_merge::loop_control::Retry<B>>,
    pub(super) loop_control_sites: Option<Arc<[crate::ir::regions::loop_control::Site]>>,
    pub(super) execution_limit_state: Arc<ExecutionLimitPathState>,
    encoding_root: Option<usize>,
    shared_encodings: Option<Arc<SharedEncodings<B>>>,
    pub(super) local_state: Arc<LocalState<'ir, B>>,
    pub(super) memory: Arc<Memory<B>>,
    pub(super) instrs: &'ir [Instr<Name, B>],
    pub(super) stack_vars: Arc<Vec<Arc<IndexedBindings<UVal<'ir, B>>>>>,
    pub(super) stack_call: Stack<'ir, B>,
    pub(super) backtrace: Arc<Backtrace>,
    pub(super) function_assumptions: Arc<HashMap<Name, Vec<(Vec<Val<B>>, Val<B>)>>>,
    pub(super) pc_counts: Arc<HashMap<B, usize>>,
    pub(super) taken_interrupts: Arc<Vec<(TaskId, u8)>>,
    /*
     * ATTENTION git-block:
     * 不要恢复旧字段 `pub(super) branch_conditions: Vec<crate::smt::smtlib::Exp<crate::smt::Sym>>,`。
     * 该字段来自 origin/dev-isarch-pathmerge；字段本身由 dea623a
     * `feat(executor): add ForkTreeNode + StateSerialize trait + IR merge annotation stub` 引入。
     * 真正需要它的是 38923e3 `feat(executor): add N-way merge_frames with write-set-aware constraint diffing`，
     * 用途是 `merge_frames` 通过 `branch_conditions[fork_depth..]` 计算执行语义级路径条件；
     * 更早的 9d561d1 也出现过 `frame.branch_conditions.push(...)` 的 exec-around 实验逻辑。
     * 分支条件属于当前 itrace path 的输出上下文，不属于 executor 的可执行状态。
     * 这里故意保留一个被注释掉且带说明的旧字段形状，方便当前 review 识别并忽略；
     * 将来合并旧分支时，如果旧字段被带回到这个位置，应优先触发人工 review，而不是直接恢复字段。
     */
    // pub(super) branch_conditions: Vec<crate::smt::smtlib::Exp<crate::smt::Sym>>, // git-block: use trace_path
    #[cfg(feature = "tracetool")]
    pub(super) trace_path: Arc<TracePerPath>,
}

// 内存读取可能通过内部可变性更新路径状态，不能直接派生共享 Arc 的 Clone。
impl<'ir, B: Clone> Clone for LocalFrame<'ir, B> {
    fn clone(&self) -> Self {
        assert!(self.region_arrivals.is_empty(), "挂起片段必须移动，不能复制");
        let cost_scope = cost::Scope::enter(cost::Category::FrameClone);
        let _ = &cost_scope;
        if cost::enabled() {
            cost::count(
                cost::Category::FrameClone,
                self.region_merge_records.len(),
                self.region_merge_records.len() * std::mem::size_of::<super::RegionMergeRecord<B>>(),
            );
        }

        Self {
            control_observation: self.control_observation.clone(),
            path_timing: self.path_timing.clone(),
            path_account: self.path_account.clone(),
            path_smt_stats: self.path_smt_stats.clone(),
            function_name: self.function_name,
            pc: self.pc,
            speculation_mode: self.speculation_mode,
            prefix_resume: self.prefix_resume,
            region_replay: self.region_replay,
            region_execution: self.region_execution.clone(),
            region_arrivals: Vec::new(),
            region_arm: self.region_arm,
            retry_remainder: self.retry_remainder.clone(),
            region_merge_records: self.region_merge_records.clone(),
            arm_error: self.arm_error.clone(),
            arm_error_memory_guards: self.arm_error_memory_guards.clone(),
            pending_join_branch: self.pending_join_branch.clone(),
            pending_retry_operand: self.pending_retry_operand.clone(),
            pending_loop_split: self.pending_loop_split.clone(),
            loop_control_retry: self.loop_control_retry.clone(),
            loop_control_sites: self.loop_control_sites.clone(),
            execution_limit_state: self.execution_limit_state.clone(),
            encoding_root: self.encoding_root,
            shared_encodings: self.shared_encodings.clone(),
            local_state: self.local_state.clone(),
            memory: Memory::fork_for_frame(&self.memory),
            instrs: self.instrs,
            stack_vars: self.stack_vars.clone(),
            stack_call: self.stack_call.clone(),
            backtrace: self.backtrace.clone(),
            function_assumptions: self.function_assumptions.clone(),
            pc_counts: self.pc_counts.clone(),
            taken_interrupts: self.taken_interrupts.clone(),
            #[cfg(feature = "tracetool")]
            trace_path: self.trace_path.clone(),
        }
    }
}

pub fn freeze_frame<'ir, B: BV>(frame: &LocalFrame<'ir, B>) -> Frame<'ir, B> {
    assert!(frame.region_arrivals.is_empty(), "区域内片段不能向普通任务池发布");
    let _scope = path_account::Scope::enter(path_account::Category::Frame);
    let (path_time_totals, path_account) = if path_account::active() {
        let now = std::time::Instant::now();
        (frame.path_timing.snapshot_at(now, crate::timing::thread_cpu_time()), path_account::snapshot(now))
    } else {
        (frame.path_timing.fork_snapshot(), frame.path_account.clone())
    };
    Frame {
        control_observation: frame.control_observation.clone(),
        path_time_totals,
        path_account,
        path_smt_stats: frame.path_smt_stats.clone(),
        function_name: frame.function_name,
        pc: frame.pc,
        speculation_mode: frame.speculation_mode,
        region_execution: frame.region_execution.clone(),
        prefix_resume: frame.prefix_resume,
        region_replay: frame.region_replay,
        region_merge_records: frame.region_merge_records.clone(),
        arm_error: frame.arm_error.clone(),
        arm_error_reads: Vec::new(),
        arm_error_slice: None,
        arm_error_memory_guards: frame.arm_error_memory_guards.clone(),
        pending_join_branch: frame.pending_join_branch.clone(),
        retry_remainder: frame.retry_remainder.clone(),
        pending_retry_operand: frame.pending_retry_operand.clone(),
        pending_loop_split: frame.pending_loop_split.clone(),
        loop_control_retry: frame.loop_control_retry.clone(),
        loop_control_sites: frame.loop_control_sites.clone(),
        execution_limit_state: Arc::clone(&frame.execution_limit_state),
        encoding_root: frame.encoding_root,
        shared_encodings: frame.shared_encodings.clone(),
        local_state: Arc::clone(&frame.local_state),
        memory: Memory::fork_for_frame(&frame.memory),
        instrs: frame.instrs,
        stack_vars: Arc::clone(&frame.stack_vars),
        stack_call: frame.stack_call.clone(),
        backtrace: Arc::clone(&frame.backtrace),
        function_assumptions: Arc::clone(&frame.function_assumptions),
        pc_counts: Arc::clone(&frame.pc_counts),
        taken_interrupts: Arc::clone(&frame.taken_interrupts),
        #[cfg(feature = "tracetool")]
        trace_path: Arc::clone(&frame.trace_path),
    }
}

impl<'ir, B: BV> LocalFrame<'ir, B> {
    /// 远端臂到达 A 前的纯数据 alpha 重命名。
    ///
    /// 接收者已确认调用续体归位。只改写入口后新增的合并记录。
    pub(crate) fn remap_symbols(&mut self, remap: &crate::smt::SymRemap, history_prefix: usize) {
        assert!(self.region_arrivals.is_empty(), "远端到达帧不得携带内层片段");
        assert!(self.arm_error.is_none(), "远端到达帧不得携带错误叶");
        assert!(self.arm_error_memory_guards.is_none(), "远端到达帧不得携带错误叶访存守卫");
        cost::make_mut(&mut self.local_state).remap_symbols(remap);
        Memory::map_symbolic_state(&mut self.memory, |slot| remap.get(slot.symbol));
        if let Some(execution) = &mut self.region_execution {
            execution.remap_symbols(remap);
        }
        #[cfg(feature = "tracetool")]
        cost::make_mut(&mut self.trace_path).remap_branch_conditions(remap);
        self.region_merge_records.remap_suffix(history_prefix, remap);
        self.remap_control_selectors(remap);
        if let Some(guard) = &mut self.pending_join_branch {
            *guard = Arc::new(remap.exp(guard));
        }
        if let Some(bound) = &mut self.retry_remainder {
            bound.0 = remap.get(bound.0);
        }
        if let Some((_, value)) = &mut self.pending_retry_operand {
            *value = value.remap_symbols(remap);
        }
        if let Some(split) = &mut self.pending_loop_split {
            split.remap(remap);
        }
        if let Some(retry) = &mut self.loop_control_retry {
            retry.remap(remap);
        }
        for bindings in Arc::make_mut(&mut self.stack_vars) {
            for value in Arc::make_mut(bindings).values_mut() {
                if let UVal::Init(value) = value {
                    *value = value.remap_symbols(remap);
                }
            }
        }
        // 汇合用共享的函数假设识别同一入口。只在其中确有编号变化时复制。
        let mut symbols = HashSet::default();
        for (args, result) in self.function_assumptions.values().flatten() {
            for value in args.iter().chain(std::iter::once(result)) {
                value.collect_symbolic_variables(&mut symbols);
            }
        }
        if symbols.into_iter().any(|symbol| remap.get(symbol) != symbol) {
            for (args, result) in Arc::make_mut(&mut self.function_assumptions).values_mut().flatten() {
                for argument in args {
                    *argument = argument.remap_symbols(remap);
                }
                *result = result.remap_symbols(remap);
            }
        }
    }

    pub fn arm_error_memory_guards(&self) -> &[(usize, smtlib::Exp<Sym>)] {
        let Some(memory) = &self.arm_error_memory_guards else { return &[] };
        memory
            .expressions
            .get_or_init(|| memory.guards.iter().map(|(index, guard)| (*index, guard.expression().clone())).collect())
    }

    pub fn arm_error(&self) -> Option<&ExecError> {
        self.arm_error.as_ref().map(|(error, _)| error)
    }

    pub fn arm_error_certified(&self) -> bool {
        self.arm_error.as_ref().is_some_and(|(_, certified)| *certified)
    }

    pub fn region_merge_records(&self) -> &super::MergeHistory<B> {
        &self.region_merge_records
    }

    pub fn speculation_mode(&self) -> SpeculationMode {
        self.speculation_mode
    }

    pub fn set_speculation_mode(&mut self, mode: SpeculationMode) -> &mut Self {
        self.speculation_mode = mode;
        self
    }

    /// 在把当前路径交给调度器前，固定它已累计的 SMT 调用统计。
    pub(super) fn capture_path_smt_stats(&mut self) {
        self.path_smt_stats = crate::smt::path_smt_stats();
    }

    pub fn path_time_snapshot(&self) -> crate::timeout::PathTimeSnapshot {
        self.path_timing.snapshot()
    }

    pub fn collect_symbolic_variables(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        self.local_state.collect_symbolic_variables(vars);
        if let Some(bound) = &self.retry_remainder {
            vars.insert(bound.0);
        }
        if let Some((_, operand)) = &self.pending_retry_operand {
            operand.collect_symbolic_variables(vars);
        }

        if let Some(split) = &self.pending_loop_split {
            split.collect(vars);
        }
        if let Some(retry) = &self.loop_control_retry {
            retry.collect(vars);
        }
        for (_, var) in self.stack_vars.iter().flat_map(|frame| frame.iter()) {
            if let UVal::Init(value) = var {
                value.collect_symbolic_variables(vars)
            }
        }
    }

    fn add_value_dump_names(names: &mut SmtDumpNames, name: Name, value: &Val<B>) {
        let mut symbols = HashSet::default();
        value.collect_symbolic_variables(&mut symbols);
        for symbol in symbols {
            names.bind_symbol_to_ir_name(symbol.id, name.as_u32());
        }
    }

    fn add_binding_dump_names(names: &mut SmtDumpNames, bindings: &Bindings<'ir, B>) {
        for (name, value) in bindings {
            if let UVal::Init(value) = value {
                Self::add_value_dump_names(names, *name, value);
            }
        }
    }

    pub(crate) fn smt_dump_names(&self, shared_state: &SharedState<'ir, B>) -> SmtDumpNames {
        let mut names = SmtDumpNames::from_shared_state(shared_state);
        Self::add_binding_dump_names(&mut names, &self.local_state.vars);
        Self::add_binding_dump_names(&mut names, &self.local_state.lets);
        for bindings in self.stack_vars.iter() {
            Self::add_binding_dump_names(&mut names, bindings);
        }
        for (name, register) in self.local_state.regs.iter() {
            let mut symbols = HashSet::default();
            register.collect_symbolic_variables(&mut symbols);
            for symbol in symbols {
                names.bind_symbol_to_ir_name(symbol.id, name.as_u32());
            }
        }
        names
    }

    pub fn configure_timeout_smt_dump(&self, error: &ExecError, shared_state: &SharedState<'ir, B>) {
        let dump = match error {
            ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(timeout))) => &timeout.dump,
            _ => return,
        };
        dump.configure_names(self.smt_dump_names(shared_state));
    }

    pub fn vars_mut(&mut self) -> &mut Bindings<'ir, B> {
        &mut cost::make_mut(&mut self.local_state).vars
    }

    pub fn vars(&self) -> &Bindings<'ir, B> {
        &self.local_state.vars
    }

    pub fn backtrace(&self) -> &Backtrace {
        &self.backtrace
    }

    pub fn function_name(&self) -> Name {
        self.function_name
    }

    pub fn pc(&self) -> usize {
        self.pc
    }

    pub fn has_sampled_branch(&self) -> bool {
        self.execution_limit_state.has_sampled_branch()
    }

    pub fn region_fallbacks(&self) -> usize {
        self.local_state.region_fallbacks
    }

    pub fn forks(&self) -> u64 {
        self.execution_limit_state.total_forks()
    }

    /// 这条路径的身份签名：每个 fork 点按选择的方向推进，兄弟路径必然不同，且只由本
    /// 路径自己的分叉序列决定（与线程数、调度顺序无关）。需要"不同路径给出不同具体值"
    /// 的地方（受限分支的具体化抽样、用例生成时给未约束字段取值）用它当种子。
    pub fn path_signature(&self) -> u64 {
        self.execution_limit_state.path_signature()
    }

    /// 为同次探索的多个入口添加等长前缀，防止不同入口的相同分叉序列重用签名。
    /// 单入口保留原签名；入口编号必须来自确定顺序，不能使用 worker 或 TaskId。
    pub fn with_path_root(mut self, index: usize, roots: usize) -> Self {
        assert!(self.encoding_root.replace(index).is_none(), "路径入口只能设置一次");
        let state = cost::make_mut(&mut self.execution_limit_state);
        assert_eq!(state.total_forks(), 0, "只能给尚未分叉的初始帧设置入口");
        assert_eq!(state.control_flow_steps(), 0, "只能在执行开始前设置路径入口");
        assert_eq!(state.path_signature(), 0, "路径入口只能设置一次");
        state.set_path_signature(Self::root_path_signature(index, roots));
        self
    }

    pub fn encoding_root(&self) -> usize {
        assert!(!self.has_shared_entries(), "读取编码前必须展开共享入口");
        self.encoding_root.expect("执行帧没有编码入口根")
    }

    fn root_path_signature(index: usize, roots: usize) -> u64 {
        assert!(roots > 0 && index < roots, "路径入口编号越界");
        let width = usize::BITS - (roots - 1).leading_zeros();
        (0..width).rev().fold(0, |signature, bit| splitmix64((signature << 1) | ((index >> bit) & 1) as u64))
    }

    pub fn with_shared_path_roots(
        self,
        members: &[usize],
        roots: usize,
        resume_at: Arc<[EntryResume]>,
        prefix: Checkpoint<B>,
        originals: Vec<Checkpoint<B>>,
    ) -> Self {
        assert_eq!(members.len(), originals.len());
        let signatures: Arc<[u64]> =
            members[1..].iter().map(|&index| Self::root_path_signature(index, roots)).collect();
        let mut frame = self.with_path_root(members[0], roots);
        cost::make_mut(&mut frame.execution_limit_state).encoding_signatures = Some(signatures);
        frame.shared_encodings =
            Some(Arc::new(SharedEncodings { resume_at, prefix, originals, sibling_roots: members[1..].into() }));
        frame
    }

    pub(super) fn has_shared_entries(&self) -> bool {
        self.shared_encodings.is_some()
    }

    pub(super) fn shared_entry_boundary(&self) -> Option<usize> {
        self.shared_encodings.as_ref().and_then(|group| {
            group.resume_at.iter().position(|point| {
                point.function == self.function_name && point.pc == self.pc && point.callers == *self.backtrace
            })
        })
    }

    /// 对同层恢复点使用其指令位置，对更深的恢复点使用本层调用位置。
    pub(super) fn entry_boundaries(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let backtrace = self.backtrace.as_slice();
        let current = self.function_name;
        self.shared_encodings.iter().flat_map(|group| group.resume_at.iter()).enumerate().filter_map(
            move |(index, point)| {
                if !point.callers.starts_with(backtrace) {
                    return None;
                }
                let (function, pc) = point.callers.get(backtrace.len()).copied().unwrap_or((point.function, point.pc));
                (function == current).then_some((index, pc))
            },
        )
    }

    /// 恢复原编码迹与路径签名。各编码的公共前缀定义域相同，无须逐编码重新求解。
    pub fn restore_entries(&mut self, solver: &mut Solver<B>) -> Option<Vec<(Self, Checkpoint<B>)>> {
        let group = self.shared_encodings.take()?;
        let signatures = cost::make_mut(&mut self.execution_limit_state).encoding_signatures.take().unwrap();
        let executed = crate::smt::checkpoint(solver);
        let mut originals = executed.append_suffix_to(&group.prefix, &group.originals);
        let first = originals.next().unwrap();
        *solver = Solver::from_checkpoint(solver.context(), first);
        Some(
            signatures
                .iter()
                .zip(&group.sibling_roots)
                .zip(originals)
                .map(|((&signature, &root), point)| {
                    let mut frame = self.clone();
                    frame.encoding_root = Some(root);
                    cost::make_mut(&mut frame.execution_limit_state).set_path_signature(signature);
                    (frame, point)
                })
                .collect(),
        )
    }

    pub fn regs_mut(&mut self) -> &mut RegisterBindings<'ir, B> {
        &mut cost::make_mut(&mut self.local_state).regs
    }

    #[cfg(feature = "tracetool")]
    pub fn concretize_function_trace(&mut self, model: &mut crate::smt::Model<B>) -> Result<(), ExecError> {
        cost::make_mut(&mut self.trace_path).concretize_functions(model)
    }

    pub fn regs(&self) -> &RegisterBindings<'ir, B> {
        &self.local_state.regs
    }

    pub fn add_regs(&mut self, regs: &RegisterBindings<'ir, B>) -> &mut Self {
        for (k, v) in regs {
            cost::make_mut(&mut self.local_state).regs.insert_register(*k, v.clone())
        }
        self
    }

    pub fn lets_mut(&mut self) -> &mut Bindings<'ir, B> {
        &mut *cost::make_mut(&mut cost::make_mut(&mut self.local_state).lets)
    }

    pub fn lets(&self) -> &Bindings<'ir, B> {
        &self.local_state.lets
    }

    pub fn add_lets(&mut self, lets: &Bindings<'ir, B>) -> &mut Self {
        self.lets_mut().extend(lets.iter().map(|(name, value)| (*name, value.clone())));
        self
    }

    pub fn get_exception(&self) -> Option<(&Val<B>, &str)> {
        if let Some(UVal::Init(Val::Bool(true))) = self.lets().get(&HAVE_EXCEPTION) {
            if let Some(UVal::Init(val)) = self.lets().get(&CURRENT_EXCEPTION) {
                let loc = match self.lets().get(&THROW_LOCATION) {
                    Some(UVal::Init(Val::String(s))) => s,
                    Some(UVal::Init(_)) => "location has wrong type",
                    _ => "missing location",
                };
                Some((val, loc))
            } else {
                None
            }
        } else {
            None
        }
    }

    pub(crate) fn synchronize_registers(&mut self) {
        let local = cost::make_mut(&mut self.local_state);
        let synchronized = local.regs.synchronize();
        if let Some(access) = &mut local.speculative_access {
            access.writes.modified_regs.extend(synchronized);
        }
    }

    pub fn memory(&self) -> &Memory<B> {
        &self.memory
    }

    pub fn memory_mut(&mut self) -> &mut Memory<B> {
        cost::make_mut(&mut self.memory)
    }

    pub(crate) fn write_memory(
        &mut self,
        kind: Val<B>,
        address: Val<B>,
        data: Option<Val<B>>,
        tag: Option<Val<B>>,
        solver: &mut Solver<B>,
        opts: crate::smt::WriteOpts,
    ) -> Result<Val<B>, ExecError> {
        use crate::memory::MemoryWriteError;
        let speculative = self.local_state.speculative_access.is_some();
        self.memory_mut().write_request(kind, address, data, solver, tag, opts, speculative).map_err(
            |error| match error {
                MemoryWriteError::Execution(error) => error,
                MemoryWriteError::HostIo => super::region_merge::reject_with_detail(
                    self,
                    super::SpeculativeRejectReason::HostIo,
                    super::RejectionDetail::HostMemory,
                ),
            },
        )
    }

    pub fn set_memory(&mut self, memory: Memory<B>) -> &mut Self {
        self.memory = Arc::new(memory);
        self
    }

    pub fn new(
        name: Name,
        args: &[(Name, &'ir Ty<Name>)],
        ret_ty: &'ir Ty<Name>,
        vals: Option<&[Val<B>]>,
        instrs: &'ir [Instr<Name, B>],
    ) -> Self {
        let mut vars = HashMap::default();
        vars.insert(RETURN, UVal::Uninit(ret_ty));
        match vals {
            Some(vals) => {
                for ((id, _), val) in args.iter().zip(vals) {
                    vars.insert(*id, UVal::Init(val.clone()));
                }
            }
            None => {
                for (id, ty) in args {
                    vars.insert(*id, UVal::Uninit(ty));
                }
            }
        }

        let mut lets = HashMap::default();
        lets.insert(HAVE_EXCEPTION, UVal::Init(Val::Bool(false)));
        lets.insert(CURRENT_EXCEPTION, UVal::Uninit(&Ty::Union(SAIL_EXCEPTION)));
        lets.insert(THROW_LOCATION, UVal::Uninit(&Ty::String));
        lets.insert(NULL, UVal::Init(Val::List(Vec::new())));

        let regs = RegisterBindings::new();

        let probe_this_function = false;
        let probes = LocalDebugProbes { probe_this_function };

        LocalFrame {
            control_observation: None,
            path_timing: PathTiming::default(),
            path_account: None,
            path_smt_stats: SmtCallStats::empty(),
            function_name: name,
            pc: 0,
            speculation_mode: SpeculationMode::Off,
            region_execution: None,
            region_arrivals: Vec::new(),
            region_arm: None,
            retry_remainder: None,
            prefix_resume: None,
            region_replay: None,
            region_merge_records: super::MergeHistory::default(),
            arm_error: None,
            arm_error_memory_guards: None,
            pending_join_branch: None,
            pending_retry_operand: None,
            pending_loop_split: None,
            loop_control_retry: None,
            loop_control_sites: None,
            execution_limit_state: Arc::new(ExecutionLimitPathState::default()),
            encoding_root: None,
            shared_encodings: None,
            local_state: Arc::new(LocalState {
                call_instance: if super::stats::region_progress::enabled() {
                    super::stats::region_progress::fresh_invocation()
                } else {
                    0
                },
                loop_attempt_seen: false,
                region_fallbacks: 0,
                vars,
                cycles: None,
                regs,
                lets: Arc::new(lets.into()),
                probes,
                speculative_access: None,
                pure_definitions: Vec::new(),
                enumerate_merges: false,
                concrete_choices: None,
                expression_values: HashMap::new(),
                expression_retry_operands: None,
            }),
            memory: Arc::new(Memory::new()),
            instrs,
            stack_vars: Arc::new(Vec::new()),
            stack_call: None,
            backtrace: Arc::new(Vec::new()),
            function_assumptions: Arc::new(HashMap::new()),
            pc_counts: Arc::new(HashMap::new()),
            taken_interrupts: Arc::new(Vec::new()),
            #[cfg(feature = "tracetool")]
            trace_path: Arc::new(TracePerPath::default()),
        }
    }

    pub fn write_set_mut(&mut self) -> Option<&mut WriteSet> {
        cost::make_mut(&mut self.local_state).speculative_access.as_mut().map(|access| &mut access.writes)
    }

    pub fn write_set(&self) -> Option<&WriteSet> {
        self.local_state.speculative_access.as_ref().map(|access| &access.writes)
    }

    /// ExecuteAs 等以检查点重建帧的入口必须同时携带本路径合并历史。
    pub fn pure_definitions(&self) -> &[(u32, u32)] {
        &self.local_state.pure_definitions
    }

    pub fn merge_history(&self) -> (super::MergeHistory<B>, Vec<(u32, u32)>) {
        (self.region_merge_records.clone(), self.local_state.pure_definitions.clone())
    }

    pub fn restore_merge_history(&mut self, history: (super::MergeHistory<B>, Vec<(u32, u32)>)) {
        assert!(
            self.region_merge_records.is_empty() && self.local_state.pure_definitions.is_empty(),
            "只向新帧恢复合并历史"
        );
        (self.region_merge_records, cost::make_mut(&mut self.local_state).pure_definitions) = history;
    }

    pub fn new_call(
        &self,
        name: Name,
        args: &[(Name, &'ir Ty<Name>)],
        ret_ty: &'ir Ty<Name>,
        vals: Option<&[Val<B>]>,
        instrs: &'ir [Instr<Name, B>],
    ) -> Self {
        let mut new_frame = LocalFrame::new(name, args, ret_ty, vals, instrs);
        cost::make_mut(&mut new_frame.local_state).concrete_choices = self.local_state.concrete_choices.clone();
        new_frame.speculation_mode = self.speculation_mode;
        new_frame.region_execution = self.region_execution.clone();
        new_frame.region_arm = self.region_arm;
        new_frame.region_replay = self.region_replay;
        new_frame.region_merge_records = self.region_merge_records.clone();
        cost::make_mut(&mut new_frame.local_state).speculative_access = self.local_state.speculative_access.clone();
        cost::make_mut(&mut new_frame.local_state).pure_definitions = self.local_state.pure_definitions.clone();
        cost::make_mut(&mut new_frame.local_state).enumerate_merges = self.local_state.enumerate_merges;
        new_frame.path_timing = self.path_timing.clone();
        new_frame.path_account = self.path_account.clone();
        new_frame.path_smt_stats = self.path_smt_stats.clone();
        new_frame.execution_limit_state = self.execution_limit_state.clone();
        assert!(!self.has_shared_entries(), "续接执行前必须展开共享入口");
        new_frame.encoding_root = self.encoding_root;
        cost::make_mut(&mut new_frame.local_state).regs = self.local_state.regs.clone();
        cost::make_mut(&mut new_frame.local_state).lets = self.local_state.lets.clone();
        new_frame.memory = Memory::fork_for_frame(&self.memory);
        #[cfg(feature = "tracetool")]
        {
            new_frame.trace_path = self.trace_path.clone();
        }
        new_frame
    }

    pub fn task_with_checkpoint<'task>(
        &self,
        task_id: TaskId,
        state: &'task TaskState<B>,
        checkpoint: Checkpoint<B>,
    ) -> Task<'ir, 'task, B> {
        let mut frame = freeze_frame(self);
        cost::make_mut(&mut frame.local_state).enumerate_merges =
            state.execution_options.as_ref().is_some_and(|limits| {
                limits.path_merge.merge_enumeration.enabled || limits.path_merge.collect_merge_definitions
            });
        Task {
            id: task_id,
            fraction: Fraction::one(),
            frame,
            checkpoint,
            fork_cond: None,
            state,
            stop_conditions: None,
        }
    }

    pub fn task<'task>(&self, task_id: TaskId, state: &'task TaskState<B>) -> Task<'ir, 'task, B> {
        self.task_with_checkpoint(task_id, state, Checkpoint::new())
    }

    pub fn set_probes(&mut self, shared_state: &SharedState<'ir, B>) {
        let should_probe_here = if shared_state.probe_functions.is_empty() {
            true
        } else {
            self.backtrace.iter().any(|(n, _)| shared_state.probe_functions.contains(n))
        };

        cost::make_mut(&mut self.local_state).probes.probe_this_function = should_probe_here
    }
}

impl<'ir, B: BV> Frame<'ir, B> {
    pub fn path_time_snapshot(&self) -> crate::timeout::PathTimeSnapshot {
        self.path_time_totals
    }

    pub fn backtrace(&self) -> &Backtrace {
        &self.backtrace
    }

    pub fn has_sampled_branch(&self) -> bool {
        self.execution_limit_state.has_sampled_branch()
    }

    pub fn forks(&self) -> u64 {
        self.execution_limit_state.total_forks()
    }
}

pub(super) fn push_call_stack<B: BV>(frame: &mut LocalFrame<'_, B>) {
    let mut vars = HashMap::default();
    mem::swap(&mut vars, frame.vars_mut());
    // 进出调用只修改栈顶，各分支仍可共用暂停调用者的绑定。
    cost::make_mut(&mut frame.stack_vars).push(Arc::new(vars.into()))
}

pub(super) fn pop_call_stack<B: BV>(frame: &mut LocalFrame<'_, B>) {
    if let Some(vars) = cost::make_mut(&mut frame.stack_vars).pop() {
        *frame.vars_mut() = Arc::unwrap_or_clone(vars).into_table();
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::source_loc::SourceLoc;
    use crate::timeout::{SmtCallStats, SmtOperation};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{Duration, Instant};

    #[test]
    fn shared_suffix_restores_signatures_in_original_order() {
        use crate::smt::{checkpoint, configure_tastic, Config, Context, Tactic};

        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        for signatures in [
            &[0_u64][..],
            &[0xe220a8397b1dcdaf, 0x910a2dec89025cc1],
            &[
                0x5c98ca2f20a938dc,
                0x51594c06845a31cd,
                0x5c981f1c32a014be,
                0xa71ac142b2e3abbf,
                0xf3008ff6990250d7,
                0x8441d8045d0e0736,
                0xd3d1ddfda4aae33b,
                0x705e20b9b9e2e35f,
                0xca7890569df3c997,
                0x84459c5981031b0e,
                0x101870419433104c,
                0x70756bc35bd3f729,
                0x23abf9cae34fb88f,
                0x79b88b4898b39eb6,
                0x4616cfa2eaffcd18,
                0x890f92745d646696,
                0xc66a070e986cfc38,
                0x177f880ebb242f3e,
                0xac8da0e868e16b0a,
                0x43e4e0c488371820,
                0x17c2a4b45f6e67d2,
                0x4c1a2ca3389d09ec,
                0xd081196045b0a484,
                0x7bb6d1b7a4e435a3,
                0xccae990d36b575c6,
                0x7cd4c2007f3b675a,
                0xcd77a12c3c8826cf,
                0xf7ab3b9064bcae98,
                0x79dc7c1e377c9eb1,
                0xa46abafcc2967b68,
                0x2f01113e25cc90e,
                0x7e45e9a654a5bb02,
            ],
        ] {
            let mut solver = Solver::<B64>::new(&context);
            let root = checkpoint(&mut solver);
            let mut prefix = root.clone();
            let members: Vec<_> = (0..signatures.len()).collect();
            let mut originals: Vec<_> = members
                .iter()
                .map(|&index| {
                    let mut solver = Solver::from_checkpoint(&context, root.clone());
                    solver.add_event(crate::smt::Event::Instr(Val::I64(index as i64)));
                    checkpoint(&mut solver)
                })
                .collect();
            prefix.reserve_shared_suffix(&mut originals);
            let mut solver = Solver::from_checkpoint(&context, prefix.clone());
            let symbol = solver.define_const(smtlib::Exp::Bool(true), loc);
            solver.cycle_count();
            let mut frame = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &[]).with_shared_path_roots(
                &members,
                signatures.len(),
                Arc::from([]),
                prefix,
                originals,
            );
            let siblings = frame.restore_entries(&mut solver).unwrap();
            let paths: Vec<_> = std::iter::once((frame, checkpoint(&mut solver))).chain(siblings).collect();
            assert_eq!(paths.iter().map(|(frame, _)| frame.path_signature()).collect::<Vec<_>>(), signatures);
            for (index, (frame, point)) in paths.into_iter().enumerate() {
                assert!(!frame.has_shared_entries());
                assert!(matches!(point.trace().as_ref().unwrap().to_vec().as_slice(), [
                    crate::smt::Event::Cycle,
                    crate::smt::Event::Smt(smtlib::Def::DefineConst(value, smtlib::Exp::Bool(true)), ..),
                    crate::smt::Event::Instr(Val::I64(encoding)),
                ] if *value == symbol && *encoding == index as i64));
                assert_eq!(Solver::from_checkpoint(&context, point).get_cycle_count(), 1);
            }
        }
    }

    #[test]
    fn frozen_and_resumed_frames_share_heavy_state_until_written() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Frame<'static, B64>>();
        assert_send_sync::<LocalFrame<'static, B64>>();

        let instrs: Vec<Instr<Name, B64>> = vec![];
        let mut parent = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        let variable = Name::from_u32(42);
        parent.vars_mut().insert(variable, UVal::Init(Val::Bool(false)));
        let snapshot = freeze_frame(&parent);
        let mut first = unfreeze_frame(&snapshot);
        let second = unfreeze_frame(&snapshot);

        assert!(Arc::ptr_eq(&parent.execution_limit_state, &snapshot.execution_limit_state));
        assert!(Arc::ptr_eq(&parent.local_state, &snapshot.local_state));
        assert!(Arc::ptr_eq(&parent.memory, &snapshot.memory));
        assert!(Arc::ptr_eq(&parent.stack_vars, &snapshot.stack_vars));
        assert!(Arc::ptr_eq(&parent.backtrace, &snapshot.backtrace));
        assert!(Arc::ptr_eq(&parent.function_assumptions, &snapshot.function_assumptions));
        assert!(Arc::ptr_eq(&parent.pc_counts, &snapshot.pc_counts));
        assert!(Arc::ptr_eq(&parent.taken_interrupts, &snapshot.taken_interrupts));
        #[cfg(feature = "tracetool")]
        assert!(Arc::ptr_eq(&parent.trace_path, &snapshot.trace_path));

        assert!(Arc::ptr_eq(&snapshot.execution_limit_state, &first.execution_limit_state));
        assert!(std::ptr::eq(&*snapshot.local_state, &*first.local_state));
        assert!(std::ptr::eq(&*snapshot.local_state, &*second.local_state));
        assert!(std::ptr::eq(&*snapshot.memory, &*first.memory));
        assert!(std::ptr::eq(&*snapshot.stack_vars, &*first.stack_vars));
        assert!(std::ptr::eq(&*snapshot.backtrace, &*first.backtrace));
        assert!(std::ptr::eq(&*snapshot.function_assumptions, &*first.function_assumptions));
        assert!(std::ptr::eq(&*snapshot.pc_counts, &*first.pc_counts));
        assert!(std::ptr::eq(&*snapshot.taken_interrupts, &*first.taken_interrupts));
        #[cfg(feature = "tracetool")]
        assert!(Arc::ptr_eq(&snapshot.trace_path, &first.trace_path));

        first.vars_mut().insert(variable, UVal::Init(Val::Bool(true)));
        assert!(!std::ptr::eq(&*snapshot.local_state, &*first.local_state));
        assert!(matches!(parent.vars().get(&variable), Some(UVal::Init(Val::Bool(false)))));
        assert!(matches!(second.vars().get(&variable), Some(UVal::Init(Val::Bool(false)))));
        assert!(matches!(snapshot.local_state.vars.get(&variable), Some(UVal::Init(Val::Bool(false)))));

        first.memory_mut().add_symbolic_region(0..8);
        assert_eq!(first.memory().regions().len(), 1);
        assert!(parent.memory().regions().is_empty());
        assert!(second.memory().regions().is_empty());
        assert!(!Arc::ptr_eq(&snapshot.memory, &first.memory));

        push_call_stack(&mut first);
        assert_eq!(first.stack_vars.len(), 1);
        assert!(snapshot.stack_vars.is_empty());
        assert!(second.stack_vars.is_empty());
        assert!(!Arc::ptr_eq(&snapshot.stack_vars, &first.stack_vars));
    }

    #[test]
    fn nested_calls_share_suspended_bindings_across_a_fork() {
        let code = [Instr::End];
        let name = Name::from_u32(42);
        let mut frame = LocalFrame::<B64>::new(name, &[], &Ty::Unit, None, &code);
        frame.vars_mut().insert(name, UVal::Init(Val::I64(1)));
        push_call_stack(&mut frame);
        frame.vars_mut().insert(name, UVal::Init(Val::I64(2)));
        let mut fork = frame.clone();
        push_call_stack(&mut fork);
        assert!(std::ptr::eq(&frame.stack_vars[0][&name], &fork.stack_vars[0][&name]), "进栈必须共享暂停的调用者绑定");
        pop_call_stack(&mut fork);
        assert!(matches!(fork.vars()[&name], UVal::Init(Val::I64(2))));
        pop_call_stack(&mut fork);
        fork.vars_mut().insert(name, UVal::Init(Val::I64(3)));
        pop_call_stack(&mut frame);
        assert!(matches!(frame.vars()[&name], UVal::Init(Val::I64(1))));
        assert!(matches!(fork.vars()[&name], UVal::Init(Val::I64(3))));
    }

    #[test]
    fn unique_local_frame_writes_in_place() {
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let mut local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        let state_ptr = Arc::as_ptr(&local.local_state);
        let memory_ptr = Arc::as_ptr(&local.memory);

        local.vars_mut().insert(Name::from_u32(42), UVal::Init(Val::Bool(true)));
        local.memory_mut().add_symbolic_region(0..8);

        assert_eq!(state_ptr, Arc::as_ptr(&local.local_state));
        assert_eq!(memory_ptr, Arc::as_ptr(&local.memory));
    }

    #[derive(Debug, Default)]
    pub(in crate::executor) struct CountingReader {
        path_reads: AtomicU64,
        total_reads: Arc<AtomicU64>,
        return_address: bool,
    }

    impl CountingReader {
        pub(in crate::executor) fn for_address_reads() -> Self {
            Self { return_address: true, ..Self::default() }
        }

        fn next_read(&self) -> u64 {
            self.total_reads.fetch_add(1, Ordering::SeqCst);
            self.path_reads.fetch_add(1, Ordering::SeqCst)
        }

        pub(in crate::executor) fn take_read_count(&self) -> u64 {
            self.total_reads.swap(0, Ordering::SeqCst)
        }
    }

    impl Clone for CountingReader {
        fn clone(&self) -> Self {
            let cost_scope = cost::Scope::enter(cost::Category::FrameClone);
            let _ = &cost_scope;
            Self {
                path_reads: AtomicU64::new(self.path_reads.load(Ordering::SeqCst)),
                total_reads: self.total_reads.clone(),
                return_address: self.return_address,
            }
        }
    }

    impl crate::memory::CustomRegion<B64> for CountingReader {
        fn read(
            &self,
            read_kind: Val<B64>,
            address: u64,
            bytes: u32,
            solver: &mut Solver<B64>,
            tag: bool,
        ) -> Result<Val<B64>, ExecError> {
            assert_eq!(bytes, 8);
            assert!(!tag);
            let count = self.next_read();
            let value = Val::Bits(B64::new(if self.return_address { address } else { count }, 64));
            solver.add_memory_read_event(crate::smt::Event::ReadMem {
                value: value.clone(),
                read_kind,
                address: Val::Bits(B64::new(address, 64)),
                bytes,
                tag_value: None,
                opts: crate::smt::ReadOpts::default(),
                region: self.region_name(),
            });
            Ok(value)
        }
        fn write(
            &mut self,
            _: crate::memory::WriteRequest<B64>,
            _: u64,
            _: &mut Solver<B64>,
        ) -> Result<Val<B64>, ExecError> {
            panic!("本测试不写设备")
        }
        fn initial_value(&self, _: u64, _: u32) -> Option<B64> {
            None
        }
        fn region_name(&self) -> &'static str {
            "读计数设备"
        }
        fn clone_dyn(&self) -> Box<dyn Send + Sync + crate::memory::CustomRegion<B64>> {
            Box::new(self.clone())
        }
    }

    #[test]
    fn 非纯读设备触发内存克隆时仍共享具体字节直到写入() {
        use crate::memory::Region;

        let mut memory = Memory::<B64>::new();
        memory.add_concrete_region(0x1000..0x2000, HashMap::from([(0x1000, 42)]));
        memory.add_concrete_region(0x2000..0x3000, HashMap::from([(0x2000, 7)]));
        memory.add_region(Region::Custom(0x3000..0x3008, Box::new(CountingReader::default())));
        let parent = Arc::new(memory);
        let mut child = Memory::fork_for_frame(&parent);
        let sibling = Memory::fork_for_frame(&parent);

        assert!(!Arc::ptr_eq(&parent, &child));
        assert!(!Arc::ptr_eq(&parent, &sibling));
        for index in 0..2 {
            let Region::Concrete(_, parent_bytes) = &parent.regions()[index] else { panic!("预期具体区域") };
            let Region::Concrete(_, child_bytes) = &child.regions()[index] else { panic!("预期具体区域") };
            let Region::Concrete(_, sibling_bytes) = &sibling.regions()[index] else { panic!("预期具体区域") };
            assert!(Arc::ptr_eq(parent_bytes, child_bytes));
            assert!(Arc::ptr_eq(parent_bytes, sibling_bytes));
        }

        cost::make_mut(&mut child).write_byte(0x1000, 99);
        assert_eq!(child.read_initial(0x1000, 1).unwrap(), Val::Bits(B64::new(99, 8)));
        assert_eq!(parent.read_initial(0x1000, 1).unwrap(), Val::Bits(B64::new(42, 8)));
        assert_eq!(sibling.read_initial(0x1000, 1).unwrap(), Val::Bits(B64::new(42, 8)));
        let Region::Concrete(_, parent_bytes) = &parent.regions()[0] else { panic!("预期具体区域") };
        let Region::Concrete(_, child_bytes) = &child.regions()[0] else { panic!("预期具体区域") };
        let Region::Concrete(_, sibling_bytes) = &sibling.regions()[0] else { panic!("预期具体区域") };
        assert!(!Arc::ptr_eq(parent_bytes, child_bytes));
        assert!(Arc::ptr_eq(parent_bytes, sibling_bytes));
        let Region::Concrete(_, parent_bytes) = &parent.regions()[1] else { panic!("预期具体区域") };
        let Region::Concrete(_, child_bytes) = &child.regions()[1] else { panic!("预期具体区域") };
        assert!(Arc::ptr_eq(parent_bytes, child_bytes));
    }

    impl crate::memory::MemoryCallbacks<B64> for CountingReader {
        fn handles_concrete_reads(&self) -> bool {
            true
        }
        fn symbolic_read(
            &self,
            _: &[crate::memory::Region<B64>],
            solver: &mut Solver<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
            bytes: u32,
            _: &Option<Val<B64>>,
            _: &crate::smt::ReadOpts,
        ) -> (Val<B64>, bool) {
            let value = solver.declare_bitvector(8 * bytes, SourceLoc::unknown());
            let count = self.next_read();
            solver.assert_eq(crate::smt::smtlib::Exp::Var(value), crate::smt::smtlib::bits64(count, 64));
            (Val::Symbolic(value), false)
        }
        fn symbolic_write(
            &mut self,
            _: &[crate::memory::Region<B64>],
            _: &mut Solver<B64>,
            _: Sym,
            _: &crate::memory::WriteRequest<B64>,
        ) -> Result<bool, ExecError> {
            panic!("本测试不写数组内存")
        }
    }

    fn assert_counting_read(frame: &LocalFrame<B64>, expected: u64) {
        use crate::smt::smtlib::{bits64, Exp};
        let ctx = crate::smt::Context::new(crate::smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let value = frame
            .memory()
            .read(
                Val::Unit,
                Val::Bits(B64::new(0, 64)),
                Val::I128(8),
                &mut solver,
                false,
                crate::smt::ReadOpts::default(),
            )
            .unwrap();
        match value {
            Val::Bits(bits) => assert_eq!(bits.lower_u64(), expected),
            Val::Symbolic(value) => {
                assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
                assert!(solver
                    .check_sat_with(
                        &Exp::Neq(Box::new(Exp::Var(value)), Box::new(bits64(expected, 64))),
                        SourceLoc::unknown()
                    )
                    .is_unsat()
                    .unwrap());
            }
            _ => panic!("预期位向量读取"),
        }
    }

    #[test]
    fn impure_readers_keep_path_state_across_all_frame_copy_entries() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        for custom_region in [true, false] {
            let instrs = vec![];
            let mut parent = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
            if custom_region {
                parent
                    .memory_mut()
                    .add_region(crate::memory::Region::Custom(0..8, Box::new(CountingReader::default())));
            } else {
                parent.memory_mut().add_symbolic_region(0..8);
                parent.memory_mut().set_client_info(Box::new(CountingReader::default()));
            }
            assert_counting_read(&parent, 0);
            let frozen = freeze_frame(&parent);
            let cloned = parent.clone();
            let called = parent.new_call(Name::from_u32(1), &[], &Ty::Unit, None, &instrs);
            assert_counting_read(&parent, 1);
            let first = unfreeze_frame(&frozen);
            let second = unfreeze_frame(&frozen);
            for child in [&first, &second, &cloned, &called] {
                assert_counting_read(child, 1);
                assert_counting_read(child, 2);
            }
            assert_counting_read(&parent, 2);
            assert_counting_read(&unfreeze_frame(&frozen.clone()), 1);
        }
    }

    #[test]
    fn frozen_frames_store_only_settled_path_timing_totals() {
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        let base = Instant::now();
        local.path_timing.start_active_at(base, Duration::from_millis(10));
        local.path_timing.pause_active_at(base + Duration::from_millis(25), Duration::from_millis(15));

        let frozen = freeze_frame(&local);
        assert_eq!(frozen.path_time_snapshot().active_wall, Duration::from_millis(25));
        assert_eq!(frozen.path_time_snapshot().executor_cpu, Duration::from_millis(5));

        let resumed = unfreeze_frame(&frozen);
        assert!(!resumed.path_timing.is_active());
        assert_eq!(resumed.path_time_snapshot(), frozen.path_time_snapshot());
    }

    #[test]
    fn forked_frames_restore_the_path_smt_statistics_prefix() {
        let mut prefix = SmtCallStats::empty();
        prefix.record(SmtOperation::CheckSat, SourceLoc::new(1, 10, 0, 10, 4), Duration::from_millis(12), false);
        prefix.record(SmtOperation::ModelEval, SourceLoc::new(1, 11, 0, 11, 4), Duration::from_millis(3), false);

        let instrs: Vec<Instr<Name, B64>> = vec![];
        let mut local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        crate::smt::restore_path_smt_stats(prefix.clone());
        local.capture_path_smt_stats();
        let first_child = freeze_frame(&local);
        let second_child = freeze_frame(&local);

        crate::smt::reset_path_smt_stats();
        for child in [&first_child, &second_child] {
            let resumed = unfreeze_frame(child);
            crate::smt::restore_path_smt_stats(resumed.path_smt_stats);
            assert_eq!(crate::smt::path_smt_stats(), prefix);
        }
        crate::smt::reset_path_smt_stats();
    }

    #[test]
    fn dump_names_recover_ir_binding_names_from_shared_state() {
        let local_text = crate::zencode::encode("local_value");
        let function_text = crate::zencode::encode("test_function");
        let mut symtab = Symtab::new();
        let local_name = symtab.intern(&local_text);
        let function_name = symtab.intern(&function_text);
        let shared_state: SharedState<B64> = SharedState::empty(symtab);
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let mut frame = LocalFrame::new(function_name, &[], &Ty::Unit, None, &instrs);

        frame.vars_mut().insert(local_name, UVal::Init(Val::Symbolic(Sym::from_u32(17))));

        let names = frame.smt_dump_names(&shared_state);
        assert_eq!(names.symbol_name(17), "isla_local_value__s17");
    }
}

#[cfg(all(test, feature = "tracetool"))]
mod trace_tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn itrace_fork_paths_grow_independently() {
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let instrs_ref: &[Instr<Name, B64>] = &instrs;

        let mut local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, instrs_ref);

        cost::make_mut(&mut local.trace_path).record(Name::from_u32(1), vec![(Name::from_u32(10), 1)], 10);
        cost::make_mut(&mut local.trace_path).record(Name::from_u32(2), vec![(Name::from_u32(20), 2)], 20);
        assert_eq!(local.trace_path.record_count(), 2);

        let frozen = freeze_frame(&local);
        assert_eq!(frozen.trace_path.record_count(), 2);
        assert!(
            std::ptr::eq(local.trace_path.records().next().unwrap(), frozen.trace_path.records().next().unwrap()),
            "真实 freeze 必须共享 itrace payload"
        );

        let mut fork_a = unfreeze_frame(&frozen);
        let mut fork_b = unfreeze_frame(&frozen);

        cost::make_mut(&mut fork_a.trace_path).record(Name::from_u32(3), vec![(Name::from_u32(30), 3)], 30);
        cost::make_mut(&mut fork_b.trace_path).record(Name::from_u32(4), vec![(Name::from_u32(40), 4)], 40);
        cost::make_mut(&mut fork_b.trace_path).record(Name::from_u32(5), vec![(Name::from_u32(50), 5)], 50);

        assert_eq!(fork_a.trace_path.record_count(), 3);
        assert_eq!(fork_b.trace_path.record_count(), 4);
        assert_eq!(local.trace_path.record_count(), 2);

        assert_eq!(fork_a.trace_path.records().nth(2).unwrap().function_name, Name::from_u32(3));
        assert_eq!(fork_a.trace_path.records().nth(2).unwrap().pc, 30);
        assert_eq!(fork_a.trace_path.records().nth(2).unwrap().backtrace, vec![(Name::from_u32(30), 3)]);
        assert!(fork_a.trace_path.records().nth(2).unwrap().summary.is_none());

        assert_eq!(fork_b.trace_path.records().nth(2).unwrap().function_name, Name::from_u32(4));
        assert_eq!(fork_b.trace_path.records().nth(2).unwrap().pc, 40);
        assert_eq!(fork_b.trace_path.records().nth(2).unwrap().backtrace, vec![(Name::from_u32(40), 4)]);
        assert!(fork_b.trace_path.records().nth(2).unwrap().summary.is_none());

        assert_eq!(fork_b.trace_path.records().nth(3).unwrap().function_name, Name::from_u32(5));
        assert_eq!(fork_b.trace_path.records().nth(3).unwrap().pc, 50);
        assert_eq!(fork_b.trace_path.records().nth(3).unwrap().backtrace, vec![(Name::from_u32(50), 5)]);
        assert!(fork_b.trace_path.records().nth(3).unwrap().summary.is_none());
    }

    #[test]
    fn itrace_sharing_real_frame_fork_and_submission() {
        use crate::smt::smtlib;
        use crate::tracetool::TraceHandler;
        let mut symtab = Symtab::new();
        let function = symtab.intern("zsharing_frame");
        let caller = symtab.intern("zsharing_caller");
        let instrs: Vec<Instr<Name, B64>> = Vec::new();
        let mut parent = LocalFrame::new(function, &[], &Ty::Unit, None, &instrs);
        cost::make_mut(&mut parent.trace_path).record_summary(function, vec![(caller, 8)], 0, "parent-summary");
        cost::make_mut(&mut parent.trace_path).push_branch_condition(smtlib::Exp::Bool(true));
        cost::make_mut(&mut parent.trace_path).record_branch_edge(function, vec![(caller, 8)], 0, 7, true);
        let identity = parent.trace_path.prefix_identity_for_test();
        assert!(identity.iter().all(|pointer| !pointer.is_null()));
        let frozen = freeze_frame(&parent);
        let mut left = unfreeze_frame(&frozen);
        let mut right = unfreeze_frame(&frozen);
        for path in [&*frozen.trace_path, &left.trace_path, &right.trace_path] {
            assert_eq!(path.prefix_identity_for_test(), identity);
        }
        cost::make_mut(&mut left.trace_path).record_summary(function, vec![(caller, 9)], 7, "left-summary");
        cost::make_mut(&mut left.trace_path).push_branch_condition(smtlib::Exp::Bool(false));
        cost::make_mut(&mut left.trace_path).record_branch_edge(function, vec![(caller, 9)], 7, 8, false);
        cost::make_mut(&mut right.trace_path).record_summary(function, vec![(caller, 10)], 7, "right-summary");
        cost::make_mut(&mut right.trace_path).push_branch_condition(smtlib::Exp::Bool(true));
        cost::make_mut(&mut right.trace_path).record_branch_edge(function, vec![(caller, 10)], 7, 12, true);
        let filename = std::env::temp_dir().join(format!("itrace_shared_frame_{}.txt", std::process::id()));
        let handler = TraceHandler::default();
        handler.set_path(Some(filename.clone()));
        handler.submit_path(&parent.trace_path, &symtab);
        handler.submit_path(&left.trace_path, &symtab);
        handler.submit_path(&right.trace_path, &symtab);
        handler.dump();
        let text = std::fs::read_to_string(&filename).unwrap();
        assert_eq!(text.matches("parent-summary").count(), 3);
        assert_eq!(text.matches("left-summary").count(), 1);
        assert_eq!(text.matches("right-summary").count(), 1);
        assert!(text.contains("branch_true_false):"));
        assert!(text.contains("branch_true_true):"));
        assert_eq!(text.matches("context=[zsharing_caller:8]").count(), 3);
        assert_eq!(text.matches("context=[zsharing_caller:9]").count(), 1);
        assert_eq!(text.matches("context=[zsharing_caller:10]").count(), 1);
        assert_eq!(parent.trace_path.record_count(), 1);
        assert_eq!(frozen.trace_path.record_count(), 1);
        assert_eq!(left.trace_path.record_count(), 2);
        assert_eq!(right.trace_path.record_count(), 2);
        for path in [&parent.trace_path, &*frozen.trace_path, &left.trace_path, &right.trace_path] {
            assert_eq!(path.prefix_identity_for_test(), identity, "追加及提交后共享前缀身份不变");
        }
        if let Ok(out) = std::env::var("ITRACE_SHARING_EVIDENCE") {
            std::fs::write(std::path::PathBuf::from(out).join("frame-submission.txt"), text).unwrap();
        }
        std::fs::remove_file(filename).unwrap();
    }

    #[test]
    fn freeze_unfreeze_independent_path_state() {
        itrace_fork_paths_grow_independently();
    }

    #[test]
    fn new_frame_has_default_trace_path() {
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        assert!(local.trace_path.record_count() == 0);
    }

    #[test]
    fn new_call_carries_trace_path() {
        let instrs: Vec<Instr<Name, B64>> = vec![];
        let mut local = LocalFrame::new(Name::from_u32(0), &[], &Ty::Unit, None, &instrs);
        cost::make_mut(&mut local.trace_path).record(Name::from_u32(1), vec![], 10);

        let callee = local.new_call(Name::from_u32(99), &[], &Ty::Unit, None, &instrs);
        assert_eq!(callee.trace_path.record_count(), 1);
        assert_eq!(callee.trace_path.records().nth(0).unwrap().pc, 10);
    }
}
