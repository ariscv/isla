//! 区域推演只调用真实执行循环；此模块负责边界、事务与状态合并。
use super::concrete_values::ConsumerRetry;
use super::region_engine::{
    advance_arm, append_loop_exit, branch_arm, charge_fragment_growth, finish_arrivals, finish_prepared_region,
    finish_region, loop_exit_guard, publish_committed_records, publish_region_records, publish_register_writes,
    record_projected_arrival, LoopDependencies, ReadyFragments, WaveOrder,
};
use super::region_summary::{function_effect_summaries, instruction_effect, CachedReject, FunctionEffect};
use super::stats::merge_diagnostics as diagnostics;
use super::*;
use crate::config::MergeMode;
use crate::error::{SmtError, Z3Timeout};
use crate::executor::stats::region_cost as cost;
use crate::ir::regions::{FunctionRegions, Region, RegionKind, RegionOptions, RegionPoint, RegionRejection};

mod consumer_continuation;
mod delivery;
mod exception_continuation;
pub(super) mod loop_control;
mod loop_fold;
mod normal_continuation;
pub(super) mod ordinary_effect;
pub(super) mod parallel_arms;
mod parallel_errors;
pub(super) mod prefix_commit;
mod sequential_continuation;
pub(super) mod specialize;
mod top_level_continuation;
pub(super) use top_level_continuation::limits_unreachable;

/// 任一祖先区域拒绝时，随该次推演撤销失败任务的发布。
pub(super) struct ArmErrorSink<'ir, 'task, B: BV> {
    tasks: Mutex<Vec<Task<'ir, 'task, B>>>,
}

impl<'ir, 'task, B: BV> ArmErrorSink<'ir, 'task, B> {
    pub(super) fn new() -> Self {
        Self { tasks: Mutex::new(Vec::new()) }
    }

    pub(super) fn forward(self, sink: &(impl ForkSink<'ir, 'task, B> + ?Sized)) {
        for task in self.tasks.into_inner().unwrap() {
            sink.submit_consumer_error(task);
        }
    }

    /// 区域事务回滚后，缓冲的错误叶也必须由普通片段重新生成。
    fn discard(&self) {
        self.tasks.lock().unwrap().clear();
    }
}

impl<'ir, 'task, B: BV> ForkSink<'ir, 'task, B> for ArmErrorSink<'ir, 'task, B> {
    fn submit(&self, task: Task<'ir, 'task, B>) {
        assert!(task.frame.arm_error.is_some(), "区域内仅允许缓冲错误终态");
        self.tasks.lock().unwrap().push(task);
    }

    fn submit_consumer_error(&self, task: Task<'ir, 'task, B>) {
        self.submit(task);
    }
}

pub(super) struct ScheduledErrors<'a, 'ir, 'task, B: BV> {
    pub errors: &'a ArmErrorSink<'ir, 'task, B>,
    pub scheduler: Option<region_arm::Scheduler<'a, 'ir, B>>,
}

impl<'ir, 'task, B: BV> ForkSink<'ir, 'task, B> for ScheduledErrors<'_, 'ir, 'task, B> {
    fn submit(&self, task: Task<'ir, 'task, B>) {
        self.errors.submit(task);
    }

    fn arm_scheduler(&self) -> Option<region_arm::Scheduler<'_, 'ir, B>> {
        self.scheduler
    }
}

/// 普通区域的两臂与调用共享预算；可收敛的循环按完整轮核算，单轮仍受限。
/// 这只限制一次合并尝试，不截断普通符号执行的路径；配置 -1 时不创建或续配计数器。
pub const DEFAULT_REGION_STEP_BUDGET: Option<usize> = None;
pub(super) static NEXT_RECORD: AtomicUsize = AtomicUsize::new(0);

pub(super) fn next_region_record() -> usize {
    NEXT_RECORD.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1)).expect("合并记录编号溢出")
}
static LOGGED_ITERATION_FOLDS: AtomicUsize = AtomicUsize::new(0);
static NEXT_CALL_SCOPE: AtomicUsize = AtomicUsize::new(0);
pub(super) fn fresh_call_scope() -> usize {
    NEXT_CALL_SCOPE
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |scope| scope.checked_add(1))
        .expect("调用作用域编号溢出")
}

#[derive(Clone)]
pub(super) struct RegionExecution {
    pub remote_cancel: Option<Arc<region_arm::Cancellation>>,
    pub region: Arc<Region>,
    pub entry_depth: usize,
    pub write_depth: usize,
    pub catch_return: Option<usize>,
    pub depth: usize,
    pub remaining: Option<Arc<AtomicUsize>>,
    pub iteration_budget: Option<usize>,
    /// 与根区域共享：局部汇合失败额外产生的片段从同一个上限扣除。
    pub additional_fragments: Option<Arc<AtomicUsize>>,
    pub mode: MergeMode,
    pub origin: (Name, usize, SourceLoc),
    pub(super) handles_loop_branches: bool,
    pub(super) local_control_slice: Option<loop_control::ControlSlice>,
    pub pending_branch: Option<(Sym, usize, Arc<Region>, SourceLoc)>,
    pub verified_prefix: Option<prefix_commit::Cut>,
    pub(super) wave_stop: Option<WaveStop>,
    pub(super) continuation_pc: Option<usize>,
    pub(super) ordinary_effect_exits: bool,
    pub(super) ordinary_effect: Option<ordinary_effect::Frontier>,
    pub(super) terminal_exits: bool,
}

#[derive(Clone)]
pub(super) struct WaveStop {
    order: Arc<WaveOrder>,
    minimum: usize,
    reached: bool,
}

impl RegionExecution {
    pub(crate) fn remap_symbols(&mut self, remap: &crate::smt::SymRemap) {
        if let Some((condition, _, _, _)) = &mut self.pending_branch {
            *condition = remap.get(*condition);
        }
    }
}

/// 有序写在实际位置缓冲。只含纯局部计算及直接写入的区域可在出口合并整个写序列。
#[derive(Clone, Debug)]
pub(super) enum OrderedWrites<B> {
    Emitted,
    AtExit(Vec<(Name, Vec<Accessor>, Val<B>)>),
}

/// 未读取寄存器的帧不分配计数表。分叉后仅在某臂继续读取时复制共享表。
#[derive(Clone, Default, Debug)]
pub(super) struct ReadOccurrences(Option<Arc<HashMap<(Name, Vec<Accessor>), usize>>>);

impl ReadOccurrences {
    fn next(&mut self, reg: Name, accessor: &[Accessor]) -> usize {
        let counts = Arc::make_mut(self.0.get_or_insert_with(Arc::default));
        let next = counts.entry((reg, accessor.to_vec())).or_default();
        let occurrence = *next;
        *next += 1;
        occurrence
    }

    pub(super) fn merge(&self, other: &Self) -> Self {
        let (Some(left), Some(right)) = (&self.0, &other.0) else {
            return if self.0.is_some() { self.clone() } else { other.clone() };
        };
        let mut merged = Arc::clone(left);
        if !Arc::ptr_eq(left, right) {
            for (key, count) in right.iter() {
                if left.get(key).is_none_or(|previous| previous < count) {
                    Arc::make_mut(&mut merged).insert(key.clone(), *count);
                }
            }
        }
        Self(Some(merged))
    }
}

#[derive(Clone, Debug)]
pub(super) struct AccessLog<B> {
    pub writes: WriteSet,
    pub reads: Vec<(Name, Vec<Accessor>, Val<B>)>,
    pub read_guards: Vec<smtlib::Exp<Sym>>,
    /// 无序访问迹的下一读取序号。前态读取足迹独立去重。
    pub read_occurrences: ReadOccurrences,
    pub guard: Option<smtlib::Exp<Sym>>,
    pub initial_registers: HashMap<Name, Val<B>>,
    pub initial_variables: HashMap<(usize, Name, Name), Val<B>>,
    pub initial_lets: HashMap<Name, Val<B>>,
    pub call_scope: usize,
    pub function: Name,
    pub pc: usize,
    pub location: SourceLoc,
    pub arm: Option<crate::smt::LogicalArm>,
    pub writes_allowed: bool,
    pub global_state: bool,
    pub ordered_events: bool,
    pub ordered_writes: Option<OrderedWrites<B>>,
}

/// 保留同一读取足迹的完整到达域，只在确实增加析取时登记新定义。
pub(super) fn union_read_guard(
    previous: &mut smtlib::Exp<Sym>,
    incoming: &smtlib::Exp<Sym>,
    name_union: impl FnOnce(smtlib::Exp<Sym>) -> smtlib::Exp<Sym>,
) {
    use smtlib::Exp::{And, Bool, Not, Or};
    let covers = |outer: &smtlib::Exp<Sym>, inner: &smtlib::Exp<Sym>| {
        outer == inner
            || matches!(outer, Bool(true))
            || matches!(inner, Bool(false))
            || matches!(outer, Or(_, last) if last.as_ref() == inner)
            || matches!(inner, And(parent, _) if parent.as_ref() == outer)
    };
    if covers(previous, incoming) {
        return;
    }
    if covers(incoming, previous) {
        previous.clone_from(incoming);
        return;
    }
    if let Some((parent, _)) = super::region_engine::join_groups::factor_guards(previous, incoming) {
        *previous = parent.clone();
        return;
    }
    if matches!(previous, Not(inner) if inner.as_ref() == incoming)
        || matches!(incoming, Not(inner) if inner.as_ref() == previous)
    {
        *previous = Bool(true);
        return;
    }
    let outer = std::mem::replace(previous, Bool(false));
    *previous = name_union(Or(Box::new(outer), Box::new(incoming.clone())));
}

impl<B: BV> AccessLog<B> {
    pub(crate) fn remap_symbols(&self, remap: &crate::smt::SymRemap) -> Self {
        Self {
            writes: self.writes.clone(),
            reads: self
                .reads
                .iter()
                .map(|(name, accessor, value)| (*name, accessor.clone(), value.remap_symbols(remap)))
                .collect(),
            read_occurrences: self.read_occurrences.clone(),
            read_guards: self.read_guards.iter().map(|guard| remap.exp(guard)).collect(),
            guard: self.guard.as_ref().map(|guard| remap.exp(guard)),
            initial_registers: self
                .initial_registers
                .iter()
                .map(|(name, value)| (*name, value.remap_symbols(remap)))
                .collect(),
            initial_variables: self
                .initial_variables
                .iter()
                .map(|(name, value)| (*name, value.remap_symbols(remap)))
                .collect(),
            initial_lets: self.initial_lets.iter().map(|(name, value)| (*name, value.remap_symbols(remap))).collect(),
            call_scope: self.call_scope,
            function: self.function,
            pc: self.pc,
            location: self.location,
            arm: self.arm,
            writes_allowed: self.writes_allowed,
            global_state: self.global_state,
            ordered_events: self.ordered_events,
            ordered_writes: self.ordered_writes.as_ref().map(|writes| match writes {
                OrderedWrites::Emitted => OrderedWrites::Emitted,
                OrderedWrites::AtExit(writes) => OrderedWrites::AtExit(
                    writes
                        .iter()
                        .map(|(name, path, value)| (*name, path.clone(), value.remap_symbols(remap)))
                        .collect(),
                ),
            }),
        }
    }

    /// 后续段合并读取范围时只引用上一段已记录的条件缩写。
    fn abbreviate_read_guards(&mut self, solver: &mut Solver<B>, info: SourceLoc) {
        let mut abbreviations = Vec::new();
        for guard in &mut self.read_guards {
            if !solver.guard_needs_abbreviation(guard) {
                continue;
            }
            let symbol = abbreviations.iter().find_map(|(original, sym)| (original == guard).then_some(*sym));
            let symbol = symbol.unwrap_or_else(|| {
                let sym = solver.abbreviate_guard(guard.clone(), info);
                abbreviations.push((guard.clone(), sym));
                sym
            });
            *guard = smtlib::Exp::Var(symbol);
        }
    }

    /// 每个臂在实际读取处缓冲事件，投影时按读取序号复用事件。
    pub fn record_read(
        &mut self,
        reg: Name,
        accessor: Vec<Accessor>,
        value: &Val<B>,
        traced: bool,
        solver: &mut Solver<B>,
    ) -> Result<(), ExecError> {
        let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
        let _ = &cost_scope;
        let footprint = if self.global_state || !self.ordered_events {
            if self.writes.modified_regs.contains(&reg) {
                false
            } else if let Some(index) = self.reads.iter().position(|(name, path, _)| *name == reg && *path == accessor)
            {
                let guard = self.guard.as_ref().expect("区域读取必须有臂条件");
                union_read_guard(&mut self.read_guards[index], guard, |expr| expr);
                false
            } else {
                true
            }
        } else {
            if !self.writes.register_write_order.is_empty() {
                return Err(self.reject(SpeculativeRejectReason::RegisterReadAfterWrite));
            }
            true
        };
        let trace_occurrences = !self.global_state && !self.ordered_events;
        if !footprint && !(traced && trace_occurrences) {
            return Ok(());
        }

        let mut observed = value.clone();
        if traced {
            crate::primop_util::materialize_overlays(&mut observed, solver, self.location)?;
            let occurrence = if trace_occurrences {
                self.read_occurrences.next(reg, &accessor)
            } else {
                self.reads.iter().filter(|(name, path, _)| *name == reg && *path == accessor).count()
            };
            solver.add_region_register_read(
                Event::ReadReg(reg, accessor.clone(), observed.clone()),
                occurrence,
                self.ordered_events,
            );
        }
        if footprint {
            self.initial_registers.entry(reg).or_insert_with(|| value.clone());
            self.writes.read_regs.insert(reg);
            self.read_guards.push(self.guard.clone().expect("区域读取必须有臂条件"));
            self.reads.push((reg, accessor, observed));
        }
        Ok(())
    }

    pub fn reject(&self, reason: SpeculativeRejectReason) -> ExecError {
        self.reject_with_detail(reason, RejectionDetail::General)
    }

    pub fn reject_with_detail(&self, reason: SpeculativeRejectReason, detail: RejectionDetail) -> ExecError {
        ExecError::SpeculativeReject {
            cause: None,
            reason,
            provenance: RejectionProvenance::new(detail, RejectionStage::ArmExecution, self.arm),
            function: self.function,
            pc: self.pc,
            location: self.location,
        }
    }
}

/// 初值提升跨过一层臂条件时，同步提升类型约束。当前 symbolic 唯一的显式
/// 合法性约束来自 union 标签；复合值的每个候选载荷也由 symbolic 无条件初始化。
fn assert_initial_type<B: BV>(value: &Val<B>, solver: &mut Solver<B>) {
    use smtlib::Exp::{Bool, Eq, Or, Var};
    match value {
        Val::OverlayVector(_) => {
            // 只提升实际槽中的标签约束，守卫为假的写入不限制初态。
            let mut initial = value.clone();
            crate::primop_util::materialize_overlays(&mut initial, solver, SourceLoc::unknown())
                .expect("向量初值必须能展开");
            assert_initial_type(&initial, solver);
        }
        Val::SymbolicCtor(tag, possibilities) => {
            let valid = possibilities.keys().fold(Bool(false), |valid, ctor| {
                Or(Box::new(valid), Box::new(Eq(Box::new(Var(*tag)), Box::new(ctor.to_smt()))))
            });
            solver.assert_region_input_fact(valid);
            for value in possibilities.values() {
                assert_initial_type(value, solver);
            }
        }
        Val::Ctor(_, value) => assert_initial_type(value, solver),
        Val::Struct(fields) => {
            for value in fields.values() {
                assert_initial_type(value, solver);
            }
        }
        Val::Vector(values) | Val::List(values) => {
            for value in values {
                assert_initial_type(value, solver);
            }
        }
        _ => (),
    }
}

pub(super) fn reject<B: BV>(frame: &LocalFrame<B>, reason: SpeculativeRejectReason) -> ExecError {
    reject_with_detail(frame, reason, RejectionDetail::General)
}

pub(super) fn reject_with_detail<B: BV>(
    frame: &LocalFrame<B>,
    reason: SpeculativeRejectReason,
    detail: RejectionDetail,
) -> ExecError {
    let stage = if matches!(detail, RejectionDetail::RetryOperand(_)) {
        RejectionStage::CandidateRetry
    } else {
        RejectionStage::ArmExecution
    };
    ExecError::SpeculativeReject {
        cause: None,
        reason,
        provenance: RejectionProvenance::new(detail, stage, frame.region_arm),
        function: frame.function_name,
        pc: frame.pc,
        location: frame.instrs.get(frame.pc).and_then(stats::instr_source_loc).unwrap_or(SourceLoc::unknown()),
    }
}

pub(super) fn reject_query<B: BV>(frame: &LocalFrame<B>, cause: crate::error::SmtError) -> ExecError {
    ExecError::SpeculativeReject {
        reason: cause.reject_reason(),
        provenance: RejectionProvenance::new(RejectionDetail::General, RejectionStage::ArmExecution, frame.region_arm),
        location: cause.source_loc(),
        function: frame.function_name,
        pc: frame.pc,
        cause: Some(Box::new(cause)),
    }
}

/// 判定各侧可行性。未查询的候选保留守卫，真实失败只丢弃被查询的一侧。
pub(super) fn feasible<B: BV>(
    frame: &LocalFrame<B>,
    solver: &mut Solver<B>,
    exp: &smtlib::Exp<Sym>,
    info: SourceLoc,
    shared: &SharedState<B>,
) -> Result<bool, ExecError> {
    let speculative = frame.region_execution.is_some() && !super::region_engine::prefix_resume::active(frame);
    let recursive_deferred = speculative && loop_control::recursive_queries(frame, solver, shared);
    let checked = |solver: &mut Solver<B>| solver.check_sat_with_for_branch(exp, info, speculative);
    let result = if recursive_deferred { solver.with_region_resume_queries(checked) } else { checked(solver) };
    match result {
        None => Ok(true),
        Some(SmtResult::Unproven(cause)) if speculative => Err(reject_query(frame, cause)),
        Some(SmtResult::Error(cause))
            if speculative
                && !matches!(&cause, SmtError::Z3Timeout(Z3Timeout::Interrupted(_)))
                && cause.reject_reason().partial_commit(crate::config::RegionOptions::current()) =>
        {
            Err(reject_query(frame, cause))
        }
        Some(result) => path_is_feasible(result, frame, solver, shared),
    }
}

/// 两侧查询共用同一内层拒绝处理。None 表示已把两个片段交回父组织者。
pub(super) fn branch_feasibility<B: BV>(
    condition: Sym,
    target: usize,
    frame: &mut LocalFrame<B>,
    state: &TaskState<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<(bool, bool)>, ExecError> {
    let _scope = stats::region_progress::QueryScope::enter("branch_feasibility");
    let yes = smtlib::Exp::Var(condition);
    let no = smtlib::Exp::Not(Box::new(yes.clone()));
    let tracks_policy_forks = state.execution_limits.as_ref().is_some_and(ExecutionLimits::tracks_policy_forks);
    let mut sides = [false; 2];
    for (side, guard) in sides.iter_mut().zip([&yes, &no]) {
        let feasible = if tracks_policy_forks && frame.region_execution.is_some() {
            solver.with_region_resume_queries(|solver| feasible(frame, solver, guard, info, shared))
        } else {
            feasible(frame, solver, guard, info, shared)
        };
        match feasible {
            Ok(feasible) => *side = feasible,
            Err(error @ ExecError::SpeculativeReject { reason, .. })
                if !tracks_policy_forks
                    && frame.region_execution.is_some()
                    && reason.partial_commit(crate::config::RegionOptions::current())
                    && !prefix_commit::can_capture(frame, reason) =>
            {
                // 子事务尚未创建，父臂保留此前的推演和两个续接片段。
                shared.execution_stats.merge_rejected(frame.function_name, frame.pc, &error);
                state.speculation_stats.record_reject(reason);
                separate_nested_branch(condition, target, frame, solver)?;
                return Ok(None);
            }
            Err(error) => return Err(error),
        }
    }
    let [yes, no] = sides;
    stats::region_progress::branch_result(yes, no);
    solver.note_jump_results(condition, yes, no);
    Ok(Some((yes, no)))
}

pub(super) fn path_is_feasible<B: BV>(
    result: SmtResult,
    frame: &LocalFrame<B>,
    solver: &Solver<B>,
    shared: &SharedState<B>,
) -> Result<bool, ExecError> {
    match result.is_sat() {
        Err(error)
            if super::stats::solver_failures::handle_solver_path_failure(
                solver.exploration_on_unknown(),
                &error,
                frame,
                shared,
            ) =>
        {
            Ok(false)
        }
        result => result,
    }
}

pub(super) fn record_read<B: BV>(
    state: &mut LocalState<B>,
    reg: Name,
    accessor: Vec<Accessor>,
    value: &Val<B>,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    match &mut state.speculative_access {
        Some(log) => log.record_read(reg, accessor, value, true, solver),
        None => {
            solver.add_event(Event::ReadReg(reg, accessor, value.clone()));
            Ok(())
        }
    }
}

pub(super) fn record_write<B: BV>(state: &mut LocalState<B>, id: Name, register: bool) -> Result<(), ExecError> {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    if let Some(log) = &mut state.speculative_access {
        if !register && state.lets.contains_key(&id) && !log.global_state && !log.writes_allowed {
            return Err(log.reject(SpeculativeRejectReason::CalleeStateWrite));
        }
        if register {
            let first = log.writes.modified_regs.insert(id);
            if log.ordered_events
                && !log.global_state
                && !first
                && (state.regs.is_relaxed(id) || state.regs.has_old_writes(id))
            {
                return Err(log.reject(SpeculativeRejectReason::RepeatedRegisterWrite));
            }
            if log.ordered_events && !log.global_state && log.writes.read_regs.contains(&id) {
                return Err(log.reject(SpeculativeRejectReason::RegisterReadWrite));
            }
            if first {
                log.writes.register_write_order.push(id);
            }
        } else {
            log.writes.modified_vars.insert(id);
        }
    }
    Ok(())
}

/// 按实际位置缓冲写事件，或按已对齐的原始写序在出口发布。
pub(super) fn record_register_write_event<B: BV>(state: &mut LocalState<B>, event: Event<B>, solver: &mut Solver<B>) {
    let Some(access) = &mut state.speculative_access else {
        solver.add_event(event);
        return;
    };
    match access.ordered_writes.as_mut().expect("有序写入必须保存写序列") {
        OrderedWrites::Emitted => solver.add_ordered_region_register_write(event),
        OrderedWrites::AtExit(writes) => {
            let Event::WriteReg(name, accessor, value) = event else {
                unreachable!("只延迟直接寄存器写入");
            };
            writes.push((name, accessor, value));
        }
    }
}

pub(super) fn policy<B: BV>(frame: &LocalFrame<B>, state: &TaskState<B>, info: SourceLoc) -> MergeMode {
    let inherited = frame.region_execution.as_ref().map(|region| region.mode);
    let mode = state
        .execution_limits
        .as_ref()
        .map_or(MergeMode::Off, |limits| limits.merge_mode(frame.function_name, info, inherited));
    if frame.region_replay.is_some() && mode == MergeMode::Adaptive {
        MergeMode::Off
    } else {
        mode
    }
}

/// 本地校验每一步的真实栈深度，并跟踪全局 let 的写许可。
pub(super) fn step<B: BV>(frame: &mut LocalFrame<B>) -> Result<bool, ExecError> {
    if let Some((depth, join)) = frame.region_replay {
        if frame.backtrace.len() < depth
            || (frame.backtrace.len() == depth
                && (join == RegionPoint::Instruction(frame.pc)
                    || (join == RegionPoint::FunctionExit && matches!(frame.instrs.get(frame.pc), Some(Instr::End)))))
        {
            frame.region_replay = None;
        }
    }
    let Some(execution) = &mut frame.region_execution else { return Ok(false) };
    if execution.remote_cancel.as_ref().is_some_and(|cancel| cancel.is_cancelled()) {
        return Err(reject(frame, SpeculativeRejectReason::IncompatibleState));
    }
    let depth = frame.backtrace.len();
    if depth < execution.entry_depth {
        return Err(reject(frame, SpeculativeRejectReason::StackEscaped));
    }
    if depth == execution.entry_depth {
        if execution.region.join == RegionPoint::Instruction(frame.pc) || execution.continuation_pc == Some(frame.pc) {
            return Ok(true);
        }
        if execution.region.join == RegionPoint::FunctionExit
            && (matches!(frame.instrs.get(frame.pc), Some(Instr::End))
                || (execution.catch_return.is_some() && matches!(frame.instrs.get(frame.pc), Some(Instr::Arbitrary))))
        {
            return Ok(true);
        }
        // 重访入口本身不授予新预算；只有完整轮次与退出前沿收敛后，
        // execute_loop_region才可为下一轮更新预算。
        if !execution.region.nodes.contains(&frame.pc)
            && !(execution.region.has_back_edge && frame.pc == execution.region.branch_pc)
        {
            return Err(reject(frame, SpeculativeRejectReason::RegionEscaped));
        }
        if let Some(stop) = &mut execution.wave_stop {
            if stop.order.rank(frame.pc).is_some_and(|rank| rank >= stop.minimum) {
                stop.reached = true;
                return Ok(true);
            }
        }
    }
    if let Some(remaining) = &execution.remaining {
        if remaining.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |remaining| remaining.checked_sub(1)).is_err() {
            return Err(reject(frame, SpeculativeRejectReason::StepBudget));
        }
    }
    let location = frame.instrs.get(frame.pc).and_then(stats::instr_source_loc).unwrap_or(SourceLoc::unknown());
    let log = cost::make_mut(&mut frame.local_state).speculative_access.as_mut().expect("区域推演必须启用访问记录");
    log.function = frame.function_name;
    log.pc = frame.pc;
    log.location = location;
    log.arm = frame.region_arm;
    log.writes_allowed = depth == execution.write_depth;
    // 回边这一步仍须先成功扣费；只有当前轮确已完成，才授予下一轮预算。
    // 即使后续条件已具体化、不再产生pending_branch，也不能丢掉轮次边界。
    if let Some(budget) = execution.iteration_budget {
        if depth == execution.entry_depth
            && log.writes.modified_regs.is_empty()
            && matches!(frame.instrs.get(frame.pc), Some(Instr::Goto(target)) if *target <= frame.pc)
        {
            execution.remaining.as_ref().expect("逐轮续配必须有有限预算").store(budget, Ordering::Relaxed);
        }
    }
    Ok(false)
}

pub(super) fn preflight<B: BV>(
    frame: &mut LocalFrame<B>,
    state: &TaskState<B>,
    shared: &SharedState<B>,
) -> Result<bool, ExecError> {
    if frame.region_execution.is_none() {
        return Ok(false);
    }
    if frame.region_execution.as_ref().unwrap().ordinary_effect_exits
        && ordinary_effect::is_interrupt(&frame.instrs[frame.pc], state, shared)
    {
        // 触发的复位已从区域交回普通执行，留在本臂的调用只返回 false。
        return Ok(false);
    }
    let ordered_events = state.execution_limits.as_ref().is_some_and(|limits| limits.ordered_events);
    let instruction = &frame.instrs[frame.pc];
    let variadic_effect = match instruction {
        Instr::PrimopVariadic(_, f, _, _) => primop::variadic_effect(*f),
        _ => None,
    };
    let unordered_data_write = !ordered_events
        && matches!(instruction, Instr::PrimopVariadic(_, f, _, _)
        if std::ptr::fn_addr_eq(*f, primop::write_mem::<B> as primop::Variadic<B>));
    // 两个组织者和远程臂都在调用读原语前检查回调状态。RAM 版本只记录数组内容。
    if variadic_effect == Some(primop::Effect::ReadsMemory) {
        let memory = frame.memory();
        if !memory.is_pure_reader() {
            return Err(reject(frame, SpeculativeRejectReason::ImpureMemoryRead));
        }
        if ordered_events && memory.regions().iter().any(|region| matches!(region, crate::memory::Region::Custom(..))) {
            return Err(reject_with_detail(
                frame,
                SpeculativeRejectReason::StateEffect,
                RejectionDetail::StateEffect(StateEffectReason::CustomRegion),
            ));
        }
    }
    if frame.region_execution.as_ref().unwrap().remote_cancel.is_some()
        && !parallel_arms::transferable_instruction(
            frame,
            shared,
            variadic_effect,
            ordered_events,
            unordered_data_write,
        )
    {
        return Err(reject_with_detail(
            frame,
            SpeculativeRejectReason::StateEffect,
            RejectionDetail::StateEffect(StateEffectReason::RemoteArmNotTransferable),
        ));
    }
    let global_state = state.execution_limits.as_ref().is_some_and(|limits| limits.region_global_state);
    let summaries = state.effect_summaries(shared);
    if let Instr::Call(_, _, callee, _, _) = &frame.instrs[frame.pc] {
        if summaries.get(callee).is_some_and(|summary| summary.non_returning) {
            let limits = state.execution_limits.as_ref().unwrap();
            // 只有所有终止路径都到达已配置过滤的出口，才允许推演执行这个调用。
            if (limits.filter_model_exceptions.is_empty() && !limits.filter_match_failures)
                || !state
                    .filtered_terminal_calls
                    .get_or_init(|| super::region_summary::filtered_terminal_calls(shared, summaries, limits))
                    .contains(callee)
            {
                if frame.region_execution.as_ref().unwrap().terminal_exits {
                    frame.region_execution.as_mut().unwrap().ordinary_effect =
                        Some(ordinary_effect::Frontier::Terminal);
                    return Ok(true);
                }
                return Err(reject(frame, SpeculativeRejectReason::RegionEscaped));
            }
        }
    }
    // 已证明直接结束的异常写入属于死臂保存点，可以在严格的被调函数作用域内记账。
    if !global_state
        && matches!(&frame.instrs[frame.pc], Instr::Copy(Loc::Id(CURRENT_EXCEPTION | HAVE_EXCEPTION), ..))
        && state.filtered_terminal_calls.get().is_some_and(|calls| calls.contains(&frame.function_name))
    {
        cost::make_mut(&mut frame.local_state).speculative_access.as_mut().unwrap().writes_allowed = true;
    }
    // 数据写按实际字节数在 write_ram 检查，空写不会调用任何回调。
    if variadic_effect == Some(primop::Effect::WritesMemory)
        && !unordered_data_write
        && frame.memory().ram_version().is_none()
    {
        return Err(reject_with_detail(
            frame,
            SpeculativeRejectReason::StateEffect,
            RejectionDetail::StateEffect(StateEffectReason::MissingRamVersion),
        ));
    }
    let defer_call_effect_checks =
        state.execution_limits.as_ref().is_some_and(|limits| limits.defer_call_effect_checks);
    if let Some(rejection) = instruction_effect(
        frame.function_name,
        frame.pc,
        &frame.instrs[frame.pc],
        shared,
        summaries,
        defer_call_effect_checks,
        ordered_events,
    ) {
        return Err(rejection.error(frame, RejectionStage::ArmExecution));
    }
    Ok(false)
}

fn function_regions<B: BV>(
    instrs: &[Instr<Name, B>],
    shared: &SharedState<B>,
    summaries: &HashMap<Name, FunctionEffect>,
    loop_analysis: bool,
) -> FunctionRegions<B> {
    FunctionRegions::with_options(
        instrs,
        RegionOptions {
            bounded_loops: loop_analysis,
            filter_assertion_failures: loop_analysis,
            recreated_slot_liveness: loop_analysis,
            have_exception: Some(shared.symtab.lookup(shared.symtab.to_str(HAVE_EXCEPTION))),
            terminal_calls: &summaries
                .iter()
                .filter_map(|(name, summary)| summary.non_returning.then_some(*name))
                .collect::<Vec<_>>(),
        },
    )
    .with_reference_writes(&shared.type_info)
    .with_constant_returns(
        summaries.iter().filter_map(|(name, summary)| summary.constant_return.map(|value| (*name, value))).collect(),
    )
}

fn with_function_regions<'ir, B: BV, T>(
    frame: &LocalFrame<'ir, B>,
    shared: &SharedState<'ir, B>,
    summaries: &HashMap<Name, FunctionEffect>,
    loop_analysis: bool,
    f: impl FnOnce(&mut FunctionRegions<B>) -> T,
) -> T {
    let mut cache = shared.function_regions.lock().unwrap();
    let analysis = cache
        .entry((frame.function_name, loop_analysis))
        .or_insert_with(|| function_regions(frame.instrs, shared, summaries, loop_analysis));
    f(analysis)
}

pub(super) fn region<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    shared: &SharedState<'ir, B>,
    summaries: &HashMap<Name, FunctionEffect>,
    loop_analysis: bool,
) -> Result<Arc<Region>, ExecError> {
    region_candidate(frame, shared, summaries, loop_analysis, false).map(|(region, _)| region)
}

fn region_candidate<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    shared: &SharedState<'ir, B>,
    summaries: &HashMap<Name, FunctionEffect>,
    loop_analysis: bool,
    relocate_references: bool,
) -> Result<(Arc<Region>, bool), ExecError> {
    let (region, cache_hit) = with_function_regions(frame, shared, summaries, loop_analysis, |analysis| {
        let (candidate, hit) = analysis.region_with_cache_hit(frame.pc);
        let candidate = candidate.map(|region| {
            if !relocate_references {
                return region;
            }
            let extended = analysis.reference_region(region.clone());
            if let Some(parent) = &frame.region_execution {
                if parent.entry_depth == frame.backtrace.len()
                    && extended
                        .nodes
                        .difference(&region.nodes)
                        .any(|pc| !parent.region.nodes.contains(pc) || parent.continuation_pc == Some(*pc))
                {
                    return region;
                }
            }
            extended
        });
        (candidate, hit)
    });
    region.map(|region| (region, cache_hit)).map_err(|reason| {
        reject(
            frame,
            match reason {
                RegionRejection::NoJoin => SpeculativeRejectReason::NoJoin,
                RegionRejection::HasBackEdge => SpeculativeRejectReason::HasBackEdge,
                RegionRejection::ExceptionCheck => SpeculativeRejectReason::ExceptionCheck,
                RegionRejection::ExitsRegion { .. } => SpeculativeRejectReason::RegionEscaped,
                RegionRejection::NotJump => panic!("区域入口必须是 Jump"),
            },
        )
    })
}

/// 折叠和分段交付同一有界展开。显式采样和控制流限制仍按原执行入口生效。
fn can_fold_iterations<B: BV>(state: &TaskState<B>, mode: MergeMode) -> bool {
    state.pc_limit.is_none() && unrestricted_adaptive(state, mode)
}

fn unrestricted_adaptive<B: BV>(state: &TaskState<B>, mode: MergeMode) -> bool {
    if mode != MergeMode::Adaptive {
        return false;
    }
    state.execution_limits.as_ref().is_some_and(|limits| {
        limits.max_forks_per_branch.is_none()
            && limits.max_forks_per_path.is_none()
            && limits.max_backjumps_per_loop.is_none()
            && limits.max_path_depth.is_none()
            && limits.max_fork_pct_per_branch.is_none()
            && limits.branch_region_limits.is_empty()
            && limits.region_fork_limits.is_empty()
    })
}

/// 用父组织者运行普通分支时，不能绕过使用普通 fork 计数的配置。
pub(super) fn can_split_nested_branch<B: BV>(frame: &LocalFrame<B>, state: &TaskState<B>) -> bool {
    frame.region_execution.as_ref().is_some_and(|execution| {
        can_fold_iterations(state, execution.mode)
            || (execution.mode == MergeMode::Adaptive && frame.execution_limit_state.has_staged_jump_fork())
    })
}

/// 只有负责出口认证的普通根区域可以接收尚未求解的比较守卫。
pub(super) fn comparison_jump<'ir, B: BV>(
    loc: &Loc<Name>,
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &Solver<B>,
) -> Option<usize> {
    let Loc::Id(name) = loc else { return None };
    if frame.region_execution.is_some()
        || frame.region_replay.is_some()
        || frame.speculation_mode != SpeculationMode::Off
        || frame.execution_limit_state.has_sampled_branch()
        || !solver.defer_region_checks()
        || !frame.vars().contains_key(name)
    {
        return None;
    }
    // 前瞻只跨过声明。普通表达式和调用可能读写状态或改变约束。
    let (jump, taken, info) = frame
        .instrs
        .iter()
        .enumerate()
        .skip(frame.pc + 1)
        .find(|(_, instr)| !matches!(instr, Instr::Decl(..)))
        .and_then(|(jump, instr)| match instr {
            Instr::Jump(Exp::Id(input), taken, info) if input == name => Some((jump, *taken, *info)),
            _ => None,
        })?;
    if !can_fold_iterations(state, policy(frame, state, info))
        || state.region_negative_cache.lock().unwrap().contains_key(&(frame.function_name, jump))
        || (state.zero_announce_exit && can_reach_instruction_announcement(frame, shared))
    {
        return None;
    }
    let limits = state.execution_limits.as_ref().expect("区域准入须有执行配置");
    let summaries = state.effect_summaries(shared);
    let region = with_function_regions(frame, shared, summaries, limits.region_loop_analysis, |analysis| {
        (analysis.comparison_jump(frame.pc, *name) == Some(jump)).then(|| analysis.region(jump).ok()).flatten()
    })?;
    if region.has_back_edge || region.kind != RegionKind::Reconvergent {
        return None;
    }
    // 布尔短路的左项常可直接证真，使右项按原求值边界执行。
    // 对直接写布尔常量并汇合的臂，保留这次证明及右项的查询时机。
    let boolean_shortcut = |pc| {
        matches!(frame.instrs.get(pc), Some(Instr::Copy(Loc::Id(_), Exp::Bool(_), _)))
            && (region.join == RegionPoint::Instruction(pc + 1)
                || matches!(frame.instrs.get(pc + 1), Some(Instr::Goto(join)) if region.join == RegionPoint::Instruction(*join)))
    };
    if [jump + 1, taken].into_iter().any(boolean_shortcut) {
        return None;
    }
    let mut nodes = region.nodes.iter().copied();
    static_call_rejection(&mut nodes, frame, shared, summaries, limits.defer_call_effect_checks)
        .is_none()
        .then_some(jump)
}

fn static_call_rejection<B: BV>(
    nodes: &mut impl Iterator<Item = usize>,
    frame: &LocalFrame<B>,
    shared: &SharedState<B>,
    summaries: &HashMap<Name, FunctionEffect>,
    defer_call_effect_checks: bool,
) -> Option<(usize, CachedReject)> {
    nodes.find_map(|pc| {
        let instr = &frame.instrs[pc];
        // 直接原语在指令可达时由 preflight 拦截。
        if !matches!(instr, Instr::Call(_, _, callee, _, _) if shared.functions.contains_key(callee)) {
            return None;
        }
        instruction_effect(frame.function_name, pc, instr, shared, summaries, defer_call_effect_checks, true)
            .map(|rejection| (pc, rejection))
    })
}

/// 汇合产生的标签分支可由新的根区域认证。仍使用原始标签守卫构造两臂。
pub(super) fn defer_joined_ctor_branch<'ir, B: BV>(
    condition: Sym,
    frame: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &Solver<B>,
    info: SourceLoc,
) -> bool {
    if frame.region_execution.is_some()
        || frame.region_replay.is_some()
        || frame.speculation_mode != SpeculationMode::Off
        || frame.execution_limit_state.has_sampled_branch()
        || super::region_engine::prefix_resume::active(frame)
        || !solver.validates_candidates()
        || !solver.defer_region_checks()
        || solver.joined_ctor_test(condition).is_none()
        || !can_fold_iterations(state, policy(frame, state, info))
        || state.region_negative_cache.lock().unwrap().contains_key(&(frame.function_name, frame.pc))
        || (state.zero_announce_exit && can_reach_instruction_announcement(frame, shared))
    {
        return false;
    }
    let limits = state.execution_limits.as_ref().expect("区域准入须有执行配置");
    let summaries = state.effect_summaries(shared);
    region(frame, shared, summaries, limits.region_loop_analysis).is_ok_and(|region| {
        !region.has_back_edge
            && region.kind == RegionKind::Reconvergent
            && static_call_rejection(
                &mut region.nodes.iter().copied(),
                frame,
                shared,
                summaries,
                limits.defer_call_effect_checks,
            )
            .is_none()
    })
}

pub(super) enum RegionResult {
    GuardedExits,
    Merged,
    Dead,
    Rejected,
    /// 前沿停在各自的指令边界，尚待本层认证并交付。
    VerifiedPrefix(ExecError),
    /// 当前汇合分成多个组；各组已保留在挂起帧。
    Separate {
        reason: SpeculativeRejectReason,
        merged_groups: bool,
    },
    /// 同一有环区域的后续轮次交回本层显式工作栈。
    Suspended,
}

/// 两个互补片段仍属于父臂，由当前区域的工作栈继续。
pub(super) fn separate_nested_fragments<'ir, B: BV>(
    frame: &mut LocalFrame<'ir, B>,
    solver: &mut Solver<B>,
    branches: [(usize, smtlib::Exp<Sym>); 2],
) -> Result<(), ExecError> {
    assert!(frame.region_execution.is_some(), "仅嵌套区域可保留普通分叉片段");
    assert!(frame.region_arrivals.is_empty(), "区域入口不能已有未交付片段");
    let parent = frame.region_arm.expect("嵌套区域入口必须属于祖先逻辑臂");
    charge_fragment_growth(frame, 1)?;
    frame.region_arrivals = branches
        .into_iter()
        .map(|(pc, guard)| branch_arm(frame, pc, guard, solver.new_logical_arm(Some(parent))))
        .collect();
    Ok(())
}

pub(super) fn separate_nested_branch<'ir, B: BV>(
    condition: Sym,
    target: usize,
    frame: &mut LocalFrame<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    use smtlib::Exp::{Not, Var};
    separate_nested_fragments(
        frame,
        solver,
        [(target, Var(condition)), (frame.pc + 1, Not(Box::new(Var(condition))))],
    )?;
    for (side, part) in frame.region_arrivals.iter_mut().enumerate() {
        if part.execution_limit_state.has_staged_jump_fork() {
            cost::make_mut(&mut part.execution_limit_state).consume_jump_fork(side == 0);
        }
    }
    Ok(())
}

/// 局部拆分后保留原拒绝原因及其出错位置。
pub(super) fn record_local_rejection<B: BV>(
    frame: &LocalFrame<B>,
    state: &TaskState<B>,
    shared: &SharedState<B>,
    error: &ExecError,
) {
    let reason = error.rejection_reason().expect("局部拒绝必须有原因");
    let site;
    let rejection = if matches!(error, ExecError::SpeculativeReject { .. }) {
        error
    } else {
        site = reject(frame, reason);
        &site
    };
    shared.execution_stats.merge_rejected(frame.function_name, frame.pc, rejection);
    state.speculation_stats.record_reject(reason);
    if diagnostics::enabled() {
        let stage = if reason == SpeculativeRejectReason::RetryOperand {
            RejectionStage::CandidateRetry
        } else {
            RejectionStage::FinalDelivery
        };
        diagnostics::emit_rejection(
            || {
                serde_json::json!({
                    "stage":"local_arm_rejected",
                    "difference":"local_arm_rejected",
                    "cause":error.query_failure().map(|cause|cause.diagnostic()),"error":error.to_string(),
                })
            },
            rejection,
            &shared.symtab,
            stage,
        );
    }
}

pub(super) fn separate_nested_retry<B: BV>(
    operand: RetryOperandKind,
    guards: [smtlib::Exp<Sym>; 2],
    frame: &mut LocalFrame<B>,
    state: &TaskState<B>,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) -> Result<(), ExecError> {
    let pc = frame.pc;
    separate_nested_fragments(frame, solver, guards.map(|guard| (pc, guard)))?;
    let error =
        reject_with_detail(frame, SpeculativeRejectReason::RetryOperand, RejectionDetail::RetryOperand(operand));
    record_local_rejection(frame, state, shared, &error);
    Ok(())
}

/// 零编码退出按原始路径交付回调。仍可执行公告的续行需要保留成员。
fn can_reach_instruction_announcement<'ir, B: BV>(frame: &LocalFrame<'ir, B>, shared: &SharedState<'ir, B>) -> bool {
    !shared.functions.contains_key(&INSTR_ANNOUNCE)
        && continuation_contains(
            frame,
            shared,
            |instruction| matches!(instruction, Instr::Call(_, _, callee, _, _) if *callee == INSTR_ANNOUNCE),
        )
}

pub(super) fn continuation_contains<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    shared: &SharedState<'ir, B>,
    matches_instruction: impl Fn(&Instr<Name, B>) -> bool,
) -> bool {
    use crate::ir::regions::RegionCfg;
    let mut pending = vec![(frame.instrs, frame.pc)];
    for (caller, pc) in frame.backtrace.iter() {
        let Some((_, _, body)) = shared.functions.get(caller) else { return true };
        pending.push((*body, pc + 1));
    }

    let mut cfgs = HashMap::new();
    let mut reached = HashSet::new();
    while let Some((body, pc)) = pending.pop() {
        let Some(instr) = body.get(pc) else { continue };
        if !reached.insert((body.as_ptr(), body.len(), pc)) {
            continue;
        }
        if matches_instruction(instr) {
            return true;
        }
        if let Instr::Call(_, _, callee, _, _) = instr {
            if let Some((_, _, callee_body)) = shared.functions.get(callee) {
                pending.push((*callee_body, 0));
            }
        }
        let cfg =
            cfgs.entry((body.as_ptr(), body.len())).or_insert_with(|| RegionCfg::new(body, RegionOptions::default()));
        pending.extend(cfg.successors(pc).filter_map(|(point, _)| match point {
            RegionPoint::Instruction(next) => Some((body, next)),
            RegionPoint::FunctionExit => None,
        }));
    }
    false
}

/// 组织区域事务。可局部化的汇合失败保留原片段；其余推演拒绝沿原错误出口处理。
#[allow(clippy::too_many_arguments)]
pub(super) fn try_region<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    condition: Sym,
    target: usize,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    let _scope = super::path_account::Scope::enter(super::path_account::Category::Merge);
    if state.stopping() {
        return Err(ExecError::ProgramStopped);
    }
    if !frame.region_arrivals.is_empty() {
        return Ok(RegionResult::Suspended);
    }
    let mode = policy(frame, state, info);
    if mode == MergeMode::Adaptive && state.zero_announce_exit && can_reach_instruction_announcement(frame, shared) {
        return if frame.region_execution.is_some() {
            Err(reject(frame, SpeculativeRejectReason::ZeroInstruction))
        } else {
            Ok(RegionResult::Rejected)
        };
    }
    if loop_control::recursive_queries(frame, solver, shared) {
        loop_control::report_recursive_unproven(frame, info, shared);
        if can_split_nested_branch(frame, state) {
            separate_nested_branch(condition, target, frame, solver)?;
            return Ok(RegionResult::Separate {
                reason: SpeculativeRejectReason::RecursiveEffect,
                merged_groups: false,
            });
        }
        return Err(reject(frame, SpeculativeRejectReason::RecursiveEffect));
    }
    let defer_call_effect_checks =
        state.execution_limits.as_ref().is_some_and(|limits| limits.defer_call_effect_checks);
    assert_ne!(mode, MergeMode::Off, "Off 不能进入区域合并");
    let nested = frame.region_execution.is_some();
    if normal_continuation::crosses_pause(frame, state, shared, mode) {
        separate_nested_branch(condition, target, frame, solver)?;
        return Ok(RegionResult::Suspended);
    }
    // 有环组织者接收同一调用层、同一出口的分叉。其他组织者直接运行嵌套区域。
    if frame.region_execution.as_ref().is_some_and(|execution| {
        execution.handles_loop_branches && execution.entry_depth == frame.backtrace.len() && execution.mode == mode
    }) {
        let summaries = state.effect_summaries(shared);
        if let Ok(candidate) = region(frame, shared, summaries, true) {
            let execution = frame.region_execution.as_mut().unwrap();
            if candidate.has_back_edge
                && candidate.join == execution.region.join
                && candidate
                    .nodes
                    .iter()
                    .all(|pc| *pc == execution.region.branch_pc || execution.region.nodes.contains(pc))
            {
                assert!(execution.pending_branch.is_none(), "循环分叉必须先被本层消费");
                execution.pending_branch = Some((condition, target, candidate, info));
                return Ok(RegionResult::Suspended);
            }
        }
    }
    use diagnostics::FailurePhase;
    let mut diagnostics_attempt = diagnostics::enabled().then(|| {
        diagnostics::AttemptGuard::start(
            task_id.as_usize(),
            frame.function_name,
            frame.pc,
            &shared.symtab,
            info,
            &frame.backtrace,
        )
    });
    let mut failure_phase = FailurePhase::Admission;
    let depth = frame.region_execution.as_ref().map_or(1, |execution| execution.depth + 1);
    if diagnostics::enabled() {
        diagnostics::record_depth(depth, frame.backtrace.len(), solver.transaction_depth());
    }
    shared.execution_stats.merge_attempt();
    let diagnostics_active = diagnostics_attempt.is_some();
    let rule = state
        .execution_limits
        .as_ref()
        .and_then(|limits| {
            limits.merge_rule(frame.function_name, info).or_else(|| {
                frame
                    .region_execution
                    .as_ref()
                    .and_then(|execution| limits.merge_rule(execution.origin.0, execution.origin.2))
            })
        })
        .map(|(rule, _)| rule);
    shared.execution_stats.rule_attempt(rule);
    let key = (frame.function_name, frame.pc);
    let arguments = || {
        shared.functions.get(&frame.function_name).into_iter().flat_map(|(params, _, _)| params).filter_map(
            |(name, ty)| match (ty, frame.vars().get(name)) {
                (Ty::Bool, Some(UVal::Init(Val::Bool(value)))) if mode == MergeMode::Adaptive => Some((*name, *value)),
                _ => None,
            },
        )
    };
    let mut cacheable = true;
    let cached = state.region_negative_cache.lock().unwrap().get(&key).cloned().filter(|cached| {
        !matches!(cached.reason, SpeculativeRejectReason::StateEffect | SpeculativeRejectReason::CalleeStateWrite)
            || arguments().next().is_none()
    });
    let candidate = if frame.region_replay.is_some() {
        Err(reject(frame, SpeculativeRejectReason::SymbolicAssertion))
    } else if frame.execution_limit_state.has_sampled_branch() {
        Err(reject(frame, SpeculativeRejectReason::SamplingState))
    } else {
        match cached {
            Some(cached) => {
                shared.execution_stats.merge_cache_hit();
                Err(cached.error(frame, RejectionStage::StaticAdmission))
            }
            None => {
                let summaries = state.effect_summaries(shared);
                region_candidate(
                    frame,
                    shared,
                    summaries,
                    state.execution_limits.as_ref().is_some_and(|limits| limits.region_loop_analysis),
                    mode == MergeMode::Adaptive
                        && state.execution_limits.as_ref().is_some_and(|limits| !limits.ordered_events),
                )
                .and_then(|(region, cache_hit)| {
                    use super::stats::merge_scan::Kind;
                    let kind = if cache_hit { Kind::WarmCandidateNodes } else { Kind::ColdCandidateNodes };
                    let mut scan = shared.execution_stats.measure_merge_scan(kind);
                    let mut nodes = region.nodes.iter().copied().inspect(|_| scan.items += 1);
                    let mut specialized = None;
                    while let Some((pc, rejection)) =
                        static_call_rejection(&mut nodes, frame, shared, summaries, defer_call_effect_checks)
                    {
                        let reachable = specialized.get_or_insert_with(|| {
                            let facts: HashMap<_, _> = arguments().collect();
                            if facts.is_empty() {
                                return None;
                            }
                            cacheable = false;
                            let loops =
                                state.execution_limits.as_ref().is_some_and(|limits| limits.region_loop_analysis);
                            with_function_regions(frame, shared, summaries, loops, |analysis| {
                                analysis.reachable_with_arguments(&region, facts)
                            })
                        });
                        if reachable.as_ref().is_some_and(|nodes| !nodes.contains(&pc)) {
                            continue;
                        }
                        return Err(rejection.error(frame, RejectionStage::StaticAdmission));
                    }
                    Ok(region)
                })
            }
        }
    };
    let replay_join = candidate.as_ref().ok().map(|region| region.join);
    let mut pending_errors = ArmErrorSink::new();
    let mut segmented = false;
    let mut prefix_dead = false;
    // 准入拒绝没有子事务，执行拒绝必须先撤销子事务，再向父区域交付片段。
    let mut arm_execution_rolled_back = false;
    let result = match candidate {
        Err(mut error) => {
            if let ExecError::SpeculativeReject { reason, function, pc, location, provenance, .. } = &mut error {
                provenance.stage = RejectionStage::StaticAdmission;
                if cacheable
                    && !matches!(
                        reason,
                        SpeculativeRejectReason::SamplingState | SpeculativeRejectReason::SymbolicAssertion
                    )
                {
                    state.region_negative_cache.lock().unwrap().insert(
                        key,
                        CachedReject {
                            reason: *reason,
                            function: *function,
                            pc: *pc,
                            location: *location,
                            detail: provenance.detail.clone(),
                        },
                    );
                }
            }
            Err(error)
        }
        Ok(region) => {
            if region.has_back_edge && super::stats::region_progress::enabled() {
                cost::make_mut(&mut frame.local_state).loop_attempt_seen = true;
            }
            shared.execution_stats.merge_candidate();
            if crate::config::RegionOptions::current().merge_depth_limit().is_some_and(|limit| depth > limit) {
                let mut error = reject(frame, SpeculativeRejectReason::NestingLimit);
                let ExecError::SpeculativeReject { provenance, .. } = &mut error else { unreachable!() };
                provenance.stage = RejectionStage::StaticAdmission;
                diagnostics::emit_rejection(
                    || {
                        serde_json::json!({"stage":"region_admission",
                    "region_depth":depth,"call_depth":frame.backtrace.len(),"transaction_depth":solver.transaction_depth(),
                    "difference":SpeculativeRejectReason::NestingLimit})
                    },
                    &error,
                    &shared.symtab,
                    RejectionStage::StaticAdmission,
                );
                Err(error)
            } else {
                let record_start = frame.region_merge_records.len();
                failure_phase = FailurePhase::ArmExecution;
                let mut candidate_frame = solver.validates_candidates().then(|| frame.clone());
                let arm_task_entry = parallel_arms::entry(sink, frame, state, &region, shared, solver);
                let tx = solver.start_transaction();
                let defer = solver.defer_region_checks();
                // 开启义务作用域的这一层认证出口；借用父作用域的层把义务留给其所有者。
                let owns_obligations = defer && !solver.region_queries_deferred();
                let probe_context = (!nested && crate::smt::probe_query_timings_enabled()).then(|| {
                    serde_json::json!({
                    "attempt":super::stats::region_progress::probe_attempt_id(),"task":task_id.as_usize(),
                    "call_instance":frame.local_state.call_instance,
                    "function":zencode::decode(shared.symtab.to_str(frame.function_name)), "branch_pc":key.1})
                });
                let log_phase = |phase: &str, result: Option<&SmtResult>| {
                    if let Some(context) = &probe_context {
                        crate::smt::probe_query_event(|| {
                            serde_json::json!({"type":phase,"region":context,
                            "result":result.map(|r|format!("{r:?}"))})
                        });
                    }
                };
                let execute = |solver: &mut Solver<B>| {
                    log_phase("execute_start", None);
                    let output = execute_region(
                        condition,
                        target,
                        frame.pc + 1,
                        arm_task_entry,
                        None,
                        &mut [],
                        region,
                        depth,
                        mode,
                        tid,
                        task_id,
                        fraction,
                        timeout,
                        stop,
                        &ScheduledErrors { errors: &pending_errors, scheduler: sink.arm_scheduler() },
                        match &mut candidate_frame {
                            Some(candidate) => candidate,
                            None => &mut *frame,
                        },
                        state,
                        shared,
                        solver,
                        info,
                    );
                    log_phase("execute_end", None);
                    if state.stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    if let Ok(RegionResult::VerifiedPrefix(error)) = &output {
                        let reason = error.rejection_reason().expect("切点必须记录拒绝原因");
                        state.speculation_stats.record_reject(reason);
                        shared.execution_stats.merge_rejected(key.0, key.1, error);
                        diagnostics::emit_rejection(
                            || {
                                serde_json::json!({
                                    "stage":"verified_prefix_candidate", "difference":"verified_prefix_candidate",
                                    "cause":error.query_failure().map(|cause|cause.diagnostic()),
                                    "error":error.to_string(), "location":error.source_loc(),
                                })
                            },
                            error,
                            &shared.symtab,
                            RejectionStage::CandidateRetry,
                        );
                        failure_phase = FailurePhase::ExitCertification;
                        let candidate = candidate_frame.as_mut().expect("切点必须有可认证候选");
                        prefix_commit::certify_groups(candidate, solver, info, timeout)?;
                        prefix_dead = candidate.region_arrivals.is_empty();
                        return output;
                    }
                    if owns_obligations && output.is_ok() {
                        failure_phase = FailurePhase::ExitObligation;
                        log_phase("obligation_start", None);
                        let _scope = stats::region_progress::QueryScope::enter("exit_obligations");
                        let checked = solver.check_deferred_assertions(info);
                        log_phase("obligation_end", checked.as_ref());
                        match checked {
                            None | Some(SmtResult::Unsat) => (),
                            Some(SmtResult::Sat) => {
                                return Err(reject(frame, SpeculativeRejectReason::SymbolicAssertion))
                            }
                            Some(SmtResult::Unproven(cause)) => return Err(reject_query(frame, cause)),
                            Some(SmtResult::Error(cause))
                                if cause.z3_query_failure().is_some() && solver.exploration_on_unknown().is_some() =>
                            {
                                return Err(reject_query(frame, cause));
                            }
                            Some(SmtResult::Error(error)) => return Err(ExecError::Smt(error)),
                        }
                    }
                    output
                };
                let result = if defer { solver.with_deferred_region_queries(execute) } else { execute(solver) };
                // 完成义务认证后才检查本作用域的正常出口，子层交付仍带原守卫。
                let result = if owns_obligations
                    && result
                        .as_ref()
                        .is_ok_and(|output| !matches!(output, RegionResult::Dead | RegionResult::VerifiedPrefix(_)))
                {
                    failure_phase = FailurePhase::ExitCertification;
                    log_phase("exit_check_start", None);
                    let _scope = stats::region_progress::QueryScope::enter("region_exit");
                    let checked = if solver.validates_candidates() && solver.coi_query_slicing_enabled() {
                        let candidate = candidate_frame.as_ref().expect("出口认证必须有候选帧");
                        let mut symbols = Default::default();
                        candidate.collect_symbolic_variables(&mut symbols);
                        for arrival in &candidate.region_arrivals {
                            arrival.collect_symbolic_variables(&mut symbols);
                        }
                        Some(solver.check_exit_feasibility(symbols, info))
                    } else {
                        solver.check_candidate_sat(info)
                    };
                    log_phase("exit_check_end", checked.as_ref());
                    match checked {
                        None | Some(SmtResult::Sat) => result,
                        // 分段可能还有继续前沿；退出前沿为空不代表整次调用为空。
                        Some(SmtResult::Unsat)
                            if !matches!(result, Ok(RegionResult::GuardedExits))
                                && !pending_errors.tasks.get_mut().unwrap().is_empty() =>
                        {
                            Ok(RegionResult::Dead)
                        }
                        Some(SmtResult::Unsat) => Err(reject(frame, SpeculativeRejectReason::ExitUnsat)),
                        Some(SmtResult::Unproven(cause)) => Err(reject_query(frame, cause)),
                        Some(SmtResult::Error(cause))
                            if cause.z3_query_failure().is_some() && solver.exploration_on_unknown().is_some() =>
                        {
                            Err(reject_query(frame, cause))
                        }
                        Some(SmtResult::Error(error)) => Err(ExecError::Smt(error)),
                    }
                } else {
                    result
                };
                match &result {
                    Ok(_) => {
                        assert!(!solver.transaction_invalid(), "区域提交前保存点必须有效");
                        log_phase("commit_start", None);
                        segmented = matches!(result, Ok(RegionResult::GuardedExits));
                        if let Some(candidate) = candidate_frame {
                            *frame = candidate;
                        }
                        let output = result.as_ref().unwrap();
                        delivery::finish(
                            output,
                            frame,
                            record_start,
                            &mut pending_errors,
                            task_id,
                            fraction,
                            stop,
                            sink,
                            state,
                            shared,
                            solver,
                            info,
                        );
                        log_phase("commit_end", None);
                        if !nested && !matches!(output, RegionResult::VerifiedPrefix(_)) {
                            crate::smt::probe_query_event(
                                || serde_json::json!({"type":"region_commit", "function":zencode::decode(shared.symtab.to_str(frame.function_name)), "branch_pc":key.1, "call_instance":frame.local_state.call_instance,"region":probe_context}),
                            );
                        }
                    }
                    Err(_) => {
                        solver.rollback_transaction(tx);
                        arm_execution_rolled_back = true;
                    }
                }
                result
            }
        }
    };
    let result = match result {
        Err(error)
            if nested
                && error.rejection_reason().is_some_and(|reason| {
                    if !stats::solver_failures::is_solver_failure(&error) && prefix_commit::can_capture(frame, reason) {
                        return false;
                    }
                    let options = crate::config::RegionOptions::current();
                    if arm_execution_rolled_back {
                        !matches!(&error, ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Interrupted(_))))
                            && reason.partial_commit(options)
                    } else {
                        mode == MergeMode::Adaptive
                            && can_split_nested_branch(frame, state)
                            && reason.split_admission(options)
                    }
                }) =>
        {
            let reason = error.rejection_reason().unwrap();
            // 仍在父臂的分叉点，完整互补守卫和预算一起交给父组织者。
            // 回滚撤销的子事务义务、事件和错误叶由两个片段重新建立。
            match separate_nested_branch(condition, target, frame, solver) {
                Ok(()) => {
                    pending_errors.discard();
                    record_local_rejection(frame, state, shared, &error);
                    Ok(RegionResult::Separate { reason, merged_groups: false })
                }
                Err(error) => Err(error),
            }
        }
        result => result,
    };
    match result {
        Ok(RegionResult::VerifiedPrefix(error)) => {
            let reason = error.rejection_reason().unwrap();
            if let Some(attempt) = diagnostics_attempt.as_mut() {
                attempt.finish_verified_prefix(&error, &shared.symtab);
            }
            shared.execution_stats.rule_finished(rule, Some(reason));
            shared.execution_stats.merge_finished(false);
            if prefix_dead {
                Ok(RegionResult::Dead)
            } else if nested {
                Ok(RegionResult::Separate { reason, merged_groups: false })
            } else {
                Ok(RegionResult::Merged)
            }
        }
        Ok(RegionResult::Separate { reason, merged_groups }) => {
            assert_eq!(nested, !frame.region_arrivals.is_empty());
            if let Some(attempt) = diagnostics_attempt.as_mut() {
                attempt.finish_local_rejection(reason);
            }
            shared.execution_stats.rule_finished(rule, Some(reason));
            shared.execution_stats.merge_finished(!nested && merged_groups);
            if nested {
                Ok(RegionResult::Separate { reason, merged_groups })
            } else {
                Ok(RegionResult::Merged)
            }
        }
        Ok(result) => {
            if let Some(attempt) = diagnostics_attempt.as_mut() {
                attempt.finish_success(matches!(result, RegionResult::Dead));
                if segmented {
                    attempt.finish_segmented();
                }
            }
            shared.execution_stats.merge_finished(true);
            shared.execution_stats.rule_finished(rule, None);
            Ok(if segmented {
                if nested {
                    RegionResult::Suspended
                } else {
                    RegionResult::Merged
                }
            } else {
                result
            })
        }
        Err(error) => {
            if shared.execution_stats.enabled() {
                if let ExecError::Smt(error) = &error {
                    let _log = crate::executor::stats::path_account::Scope::enter(
                        crate::executor::stats::path_account::Category::Log,
                    );
                    eprintln!(
                        "[REGION_SMT_REJECT] {}",
                        serde_json::json!({
                            "function": zencode::decode(shared.symtab.to_str(frame.function_name)),
                            "branch_pc": frame.pc, "nested": nested,
                            "reason":error.reject_reason(), "error": error.to_string(), "source_loc": error.source_loc(),
                        })
                    );
                }
            }
            let reason = error.rejection_reason().unwrap_or(SpeculativeRejectReason::IncompatibleState);
            let site;
            let rejection = if matches!(&error, ExecError::SpeculativeReject { .. }) {
                &error
            } else {
                site = reject(frame, reason);
                &site
            };
            if diagnostics_active {
                diagnostics_attempt.as_mut().unwrap().finish_rejected(failure_phase, rejection, &error, &shared.symtab);
                if matches!(reason, SpeculativeRejectReason::IncompatibleState | SpeculativeRejectReason::UnionPayload)
                {
                    diagnostics::unattributed_error(frame.function_name, frame.pc, &error, &shared.symtab);
                }
                diagnostics::propagated();
            }
            shared.execution_stats.merge_rejected(key.0, key.1, rejection);
            state.speculation_stats.record_reject(reason);
            shared.execution_stats.rule_finished(rule, Some(reason));
            shared.execution_stats.merge_finished(false);
            if solver.exploration_on_unknown().is_none() && stats::solver_failures::is_solver_failure(&error) {
                return Err(error);
            }
            if state.stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if mode == MergeMode::Force {
                speculation::force_failure(frame, state, shared, info, &error);
            }
            if nested {
                Err(error)
            } else {
                let local = cost::make_mut(&mut frame.local_state);
                local.region_fallbacks = local.region_fallbacks.checked_add(1).expect("区域拒绝计数溢出");
                if reason == SpeculativeRejectReason::SymbolicAssertion {
                    // 重新合并内层返回值会再次触发悲观断言的存在性失败。
                    // 本次区域按普通分叉回放，到汇合点恢复其后的合并。
                    frame.region_replay = Some((frame.backtrace.len(), replay_join.expect("动态拒绝必须有区域")));
                }
                Ok(RegionResult::Rejected)
            }
        }
    }
}

/// 失败叶在根保存点提交后才可交给调度器。继续组继承同一次路径拆分。
pub(super) fn publish_arm_errors<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    frame: &mut LocalFrame<'ir, B>,
    errors: Vec<Task<'ir, 'task, B>>,
    solver: &Solver<B>,
    fraction: &mut Fraction,
    sink: &S,
    shared: &SharedState<'ir, B>,
) {
    parallel_errors::publish(errors, solver, sink.arm_scheduler(), |mut task, checked| {
        let Some((_, Event::Fork(id, ..))) = &mut task.fork_cond else {
            unreachable!("失败前沿必须有分叉元数据")
        };
        if matches!(checked, Some(SmtResult::Error(SmtError::ProgramStopped))) {
            task.state.stopped_paths.as_ref().unwrap().fetch_add(1, Ordering::Relaxed);
            return;
        }
        if matches!(checked, Some(SmtResult::Unsat)) {
            return;
        }
        if let Some(SmtResult::Error(error)) = &checked {
            let error = ExecError::Smt(error.clone());
            let failed = unfreeze_frame(&task.frame);
            if stats::solver_failures::handle_solver_path_failure(
                solver.exploration_on_unknown(),
                &error,
                &failed,
                shared,
            ) {
                return;
            }
        }
        if task.frame.local_state.speculative_access.is_some() {
            let mut failed = unfreeze_frame(&task.frame);
            task.checkpoint.finish_error_writes(solver.context(), |leaf_solver| {
                publish_register_writes(&mut failed, shared, leaf_solver);
                failed.regs_mut().materialize_post_state(leaf_solver, SourceLoc::unknown());
            });
            task.frame.local_state = failed.local_state;
        }
        task.frame.arm_error.as_mut().unwrap().1 = matches!(checked, Some(SmtResult::Sat));
        *id = cost::make_mut(&mut frame.execution_limit_state).record_fork();
        task.frame.execution_limit_state = frame.execution_limit_state.clone();
        cost::make_mut(&mut task.frame.execution_limit_state).advance_path_signature(true);
        cost::make_mut(&mut frame.execution_limit_state).advance_path_signature(false);
        for group in &mut frame.region_arrivals {
            let limits = cost::make_mut(&mut group.execution_limit_state);
            assert_eq!(limits.record_fork(), *id, "继续前沿继承同一区域的分叉计数");
            limits.advance_path_signature(false);
        }
        fraction.halve();
        task.fraction = fraction.clone();
        sink.submit(task);
    });
}

/// 组织者共享的区域入口帧、调用范围和预算。
pub(super) fn prepare_region_base<'ir, B: BV>(
    frame: &LocalFrame<'ir, B>,
    region: &Arc<Region>,
    depth: usize,
    mode: MergeMode,
    state: &TaskState<B>,
    info: SourceLoc,
) -> LocalFrame<'ir, B> {
    let parent = frame.region_execution.clone();
    let iterative = region.has_back_edge
        && can_fold_iterations(state, mode)
        && match region.join {
            RegionPoint::FunctionExit => true,
            RegionPoint::Instruction(pc) => matches!(frame.instrs.get(pc), Some(Instr::End)),
        };
    let execution = RegionExecution {
        remote_cancel: parent.as_ref().and_then(|execution| execution.remote_cancel.clone()),
        region: region.clone(),
        handles_loop_branches: false,
        pending_branch: None,
        local_control_slice: parent.as_ref().and_then(|outer| outer.local_control_slice),
        verified_prefix: None,
        wave_stop: None,
        continuation_pc: None,
        ordinary_effect_exits: false,
        terminal_exits: false,
        ordinary_effect: None,
        entry_depth: frame.backtrace.len(),
        catch_return: None,
        write_depth: parent.as_ref().map_or(frame.backtrace.len(), |execution| execution.write_depth),
        // 可按轮收敛的子循环独立核算单轮预算；非循环仍共享调用者预算。
        // 总路径限时仍生效，未完成的一轮仍会正常拒绝，不据此猜测循环会终止。
        remaining: if iterative {
            state.region_step_budget().map(|budget| Arc::new(AtomicUsize::new(budget)))
        } else {
            parent.as_ref().map_or_else(
                || state.region_step_budget().map(|budget| Arc::new(AtomicUsize::new(budget))),
                |execution| execution.remaining.clone(),
            )
        },
        depth,
        iteration_budget: iterative.then(|| state.region_step_budget()).flatten(),
        additional_fragments: parent.as_ref().map_or_else(
            || {
                state
                    .execution_limits
                    .as_ref()
                    .and_then(|limits| limits.max_region_fragments)
                    .map(|limit| Arc::new(AtomicUsize::new(limit - 1)))
            },
            |execution| execution.additional_fragments.clone(),
        ),
        mode,
        origin: if mode == MergeMode::Force {
            parent
                .as_ref()
                .filter(|execution| execution.mode == MergeMode::Force)
                .map_or((frame.function_name, frame.pc, info), |execution| execution.origin)
        } else {
            (frame.function_name, frame.pc, info)
        },
    };
    let mut base = frame.clone();
    base.region_execution = Some(execution);
    base.speculation_mode = SpeculationMode::On;
    if base.local_state.speculative_access.is_none() {
        cost::make_mut(&mut base.local_state).speculative_access = Some(AccessLog {
            writes: WriteSet::default(),
            reads: Vec::new(),
            read_guards: Vec::new(),
            read_occurrences: ReadOccurrences::default(),
            guard: None,
            initial_registers: HashMap::new(),
            initial_variables: HashMap::new(),
            initial_lets: HashMap::new(),
            call_scope: fresh_call_scope(),
            function: frame.function_name,
            pc: frame.pc,
            location: info,
            arm: frame.region_arm,
            writes_allowed: true,
            global_state: state.execution_limits.as_ref().is_some_and(|limits| limits.region_global_state),
            ordered_events: state.execution_limits.as_ref().is_some_and(|limits| limits.ordered_events),
            ordered_writes: state
                .execution_limits
                .as_ref()
                .filter(|limits| limits.ordered_events)
                .map(|_| OrderedWrites::Emitted),
        });
    }
    base
}

#[allow(clippy::too_many_arguments)]
pub(super) fn merge_same_pc<'ir, B: BV>(
    arrivals: Vec<LocalFrame<'ir, B>>,
    base: &LocalFrame<'ir, B>,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Vec<LocalFrame<'ir, B>>, ExecError> {
    use super::region_engine::join_groups::{Arrival, JoinPlan, Joined};
    let Some(first) = arrivals.first() else { return Ok(arrivals) };
    let call_scope = base.local_state.speculative_access.as_ref().unwrap().call_scope;
    if arrivals.len() == 1
        || arrivals.iter().any(|arm| {
            arm.pc != first.pc
                || arm.function_name != base.function_name
                || !std::ptr::eq(arm.instrs, base.instrs)
                || arm.local_state.speculative_access.as_ref().unwrap().call_scope != call_scope
                || arm.backtrace != base.backtrace
                || !matches!((&arm.stack_call, &base.stack_call), (None, None))
                    && !matches!((&arm.stack_call, &base.stack_call), (Some(a), Some(b)) if Arc::ptr_eq(a, b))
                || !Arc::ptr_eq(&arm.function_assumptions, &base.function_assumptions)
                || !Arc::ptr_eq(&arm.pc_counts, &base.pc_counts)
                || !Arc::ptr_eq(&arm.taken_interrupts, &base.taken_interrupts)
                || arm.region_replay != base.region_replay
                || arm.prefix_resume.is_some()
                || arm.pending_retry_operand.is_some()
                || arm.local_state.concrete_choices != base.local_state.concrete_choices
                || !arm.local_state.expression_values.is_empty()
                || arm.local_state.expression_retry_operands.is_some()
        })
    {
        return Ok(arrivals);
    }
    let join = RegionPoint::Instruction(first.pc);
    let limits = state.execution_limits.as_ref().unwrap();
    let local_variables = if limits.region_loop_analysis {
        let unknown_slots: std::collections::BTreeSet<_> = arrivals
            .iter()
            .flat_map(|arm| arm.vars().keys().copied())
            .filter(|slot| !base.vars().contains_key(slot))
            .collect();
        if unknown_slots.is_empty() {
            unknown_slots
        } else {
            let summaries = state.effect_summaries(shared);
            with_function_regions(base, shared, summaries, true, |analysis| {
                unknown_slots.into_iter().filter(|slot| analysis.slot_unused_at(first.pc, *slot)).collect()
            })
        }
    } else {
        Default::default()
    };
    let region = Region {
        branch_pc: base.region_execution.as_ref().unwrap().region.branch_pc,
        has_back_edge: false,
        join,
        nodes: Default::default(),
        kind: crate::ir::regions::RegionKind::Reconvergent,
        local_variables,
    };
    let mut base = base.clone();
    base.prefix_resume = None;
    base.pending_retry_operand = None;
    let local = cost::make_mut(&mut base.local_state);
    local.expression_values.clear();
    local.expression_retry_operands = None;
    // 历史和纯定义已在共同前缀发生，只需在合并时追加各成员的独立后缀。
    base.region_merge_records = arrivals[1..]
        .iter()
        .fold(first.region_merge_records.clone(), |prefix, arm| prefix.common_prefix(&arm.region_merge_records));
    let defs = &first.local_state.pure_definitions;
    let common = arrivals[1..].iter().fold(defs.len(), |count, arm| {
        defs[..count].iter().zip(&arm.local_state.pure_definitions).take_while(|(left, right)| left == right).count()
    });
    cost::make_mut(&mut base.local_state).pure_definitions = defs[..common].to_vec();
    let arrivals: Vec<_> =
        arrivals.into_iter().enumerate().map(|(index, frame)| Arrival { source: (0, index), frame }).collect();
    let plan = JoinPlan::prepare(arrivals, None, true, &base, &region, state, shared, solver, info)?;
    Ok(match plan.construct(&base, &region, state, shared, solver, info)? {
        Joined::Complete { arms, pair } => {
            assert!(pair.is_none(), "波前成员都属于同一规划侧");
            arms.into_iter().flatten().collect()
        }
        Joined::Groups { frames, .. } => frames.into_iter().map(|(frame, _)| frame).collect(),
    })
}

#[allow(clippy::too_many_arguments)]
fn advance_region_arm<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    arm: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    consumer: bool,
    tx: crate::smt::SolverTransaction,
    info: SourceLoc,
) -> Result<bool, ExecError> {
    if let Some(alive) =
        advance_arm(tid, task_id, fraction, timeout, stop, sink, arm, state, shared, solver, consumer, tx, info)?
    {
        return Ok(alive);
    }
    if arm.region_arrivals.iter().any(prefix_commit::is_cut) {
        // 子层已认证需普通执行的前沿；停止推进兄弟并把完整集合交给本层认证。
        solver.commit_transaction();
        return Ok(true);
    }
    // 本臂已经分成互斥片段；分别关闭，不把任何一个临时条件留在主求解器上。
    let execution = arm.region_execution.as_ref().unwrap();
    let order = (!consumer
        && !execution.region.has_back_edge
        && arm.backtrace.len() == execution.entry_depth
        && execution.remote_cancel.is_none()
        && state.pc_limit.is_none()
        && execution.mode == MergeMode::Adaptive)
        .then(|| {
            let limits = state.execution_limits.as_ref().unwrap();
            let summaries = state.effect_summaries(shared);
            with_function_regions(arm, shared, summaries, limits.region_loop_analysis, |analysis| {
                WaveOrder::new(&execution.region, analysis.cfg())
            })
        })
        .flatten()
        .map(Arc::new);
    type Work<'ir, B> = (Vec<usize>, LocalFrame<'ir, B>, bool);
    let depth = execution.entry_depth;
    let location = |frame: &LocalFrame<'ir, B>| (frame.function_name, frame.backtrace.len(), frame.pc);
    let rank = |(_, frame, _): &Work<'ir, B>| {
        order
            .as_ref()
            .and_then(|order| (frame.backtrace.len() == depth).then(|| order.rank(frame.pc)).flatten())
            .unwrap_or(0)
    };
    let mut pending =
        if order.is_some() { ReadyFragments::Wave(Default::default()) } else { ReadyFragments::new(state) };
    let first_site = location(arm);
    pending.extend_ranked(
        std::mem::take(&mut arm.region_arrivals).into_iter().enumerate().map(|(index, frame)| {
            let forward = location(&frame) != first_site;
            (vec![index], frame, forward)
        }),
        rank,
    );
    let mut reached = Vec::new();
    let live_forks = stats::merge_timing::LiveForks::start();
    'waves: loop {
        let (mut wave, position) = pending.next_wave();
        if wave.is_empty() {
            break;
        }
        if position.is_some_and(|(rank, _)| rank != 0) && wave.len() > 1 && wave.iter().all(|part| part.2) {
            wave.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let (branches, frames): (Vec<_>, Vec<_>) =
                wave.into_iter().map(|(branch, frame, _)| (branch, frame)).unzip();
            let result = merge_same_pc(frames, arm, state, shared, solver, info);
            wave = match result {
                Ok(frames) => branches.into_iter().zip(frames).map(|(branch, frame)| (branch, frame, true)).collect(),
                Err(error) => {
                    solver.rollback_transaction(tx);
                    return Err(error);
                }
            };
        }
        // 不可合的同 PC 成员各走至少一条指令。单成员只赶到下一个仍有人等待的拓扑位置。
        let minimum = position.and_then(|(rank, next)| match (rank, wave.len()) {
            (0, 2..) => Some(1),
            (_, 2..) => Some(rank + 1),
            _ => next,
        });
        let mut wave = wave.into_iter();
        while let Some((branch, mut fragment, _)) = wave.next() {
            live_forks.set(wave.len() + pending.len() + reached.len());
            fragment.region_execution.as_mut().unwrap().wave_stop =
                minimum.map(|minimum| WaveStop { order: order.as_ref().unwrap().clone(), minimum, reached: false });
            let owner = fragment.region_arm.expect("独立片段必须拥有逻辑臂");
            let guard = fragment.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
            let part_tx = solver.start_transaction_with_guard(Some(guard));
            if loop_control::resumes_loop_body(&fragment) {
                solver.mark_refutation_start();
            }
            let outcome = solver.with_logical_arm(owner, |solver| {
                let step = advance_arm(
                    tid,
                    task_id,
                    fraction,
                    timeout,
                    stop,
                    sink,
                    &mut fragment,
                    state,
                    shared,
                    solver,
                    consumer,
                    part_tx,
                    info,
                )?;
                if step.is_none() {
                    solver.commit_transaction();
                }
                Ok(step)
            });
            let mut cut = false;
            match outcome {
                Ok(Some(true)) => {
                    cut = prefix_commit::is_cut(&fragment);
                    if fragment.region_execution.as_mut().unwrap().wave_stop.take().is_some_and(|stop| stop.reached) {
                        pending.extend_ranked(std::iter::once((branch, fragment, true)), rank);
                    } else {
                        reached.push((branch, fragment));
                    }
                }
                Ok(Some(false)) => solver.discard_logical_arm_effects(owner),
                Ok(None) => {
                    cut = fragment.region_arrivals.iter().any(prefix_commit::is_cut);
                    let split_site = location(&fragment);
                    let children = fragment.region_arrivals.into_iter().enumerate().map(|(index, mut frame)| {
                        let mut path = branch.clone();
                        path.push(index);
                        frame.region_execution.as_mut().unwrap().wave_stop = None;
                        let forward = location(&frame) != split_site;
                        (path, frame, forward)
                    });
                    if cut {
                        reached.extend(children.map(|(branch, frame, _)| (branch, frame)));
                    } else {
                        pending.extend_ranked(children, rank);
                    }
                }
                Err(error) => {
                    solver.rollback_transaction(tx);
                    return Err(error);
                }
            }
            if cut {
                reached.extend(wave.map(|(branch, frame, _)| (branch, frame)));
                while let Some((branch, frame, _)) = pending.pop() {
                    reached.push((branch, frame));
                }
                break 'waves;
            }
        }
    }
    if reached.is_empty() {
        solver.commit_dead_transaction();
        return Ok(false);
    }
    solver.commit_transaction();
    if reached.len() == 1 {
        *arm = reached.pop().unwrap().1;
    } else {
        // 汇合用逻辑臂顺序，不能让调度产生不同的 ITE 折叠或历史父子关系。
        reached.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        arm.region_arrivals = reached.into_iter().map(|(_, frame)| frame).collect();
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn execute_region<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    condition: Sym,
    target: usize,
    fallthrough: usize,
    arm_task_entry: Option<parallel_arms::Entry<'_, B>>,
    consumer: Option<ConsumerRetry>,
    exit_slices: &mut [LoopExitSlice],
    region: Arc<Region>,
    depth: usize,
    mode: MergeMode,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    use smtlib::Exp::{Not, Var};
    let record_id = next_region_record();
    let mut base = prepare_region_base(frame, &region, depth, mode, state, info);
    if frame.region_execution.is_none()
        && state.execution_limits.as_ref().is_some_and(|limits| limits.ordered_events)
        && !region.has_back_edge
    {
        // 只有两条直线臂的写序列逐项对齐，才能在出口发布合并值。
        let is_register = |name| frame.regs().contains_key(name) || shared.registers.contains_key(&name);
        let writes = |mut pc| -> Option<Vec<Name>> {
            let mut writes = Vec::new();
            while region.nodes.contains(&pc) {
                let exp = match &frame.instrs[pc] {
                    Instr::Goto(next) => {
                        pc = *next;
                        continue;
                    }
                    Instr::Decl(..) => {
                        pc += 1;
                        continue;
                    }
                    Instr::Init(_, _, exp, _) => exp,
                    Instr::Copy(Loc::Id(name), exp, _) => {
                        if is_register(*name) {
                            writes.push(*name);
                        }
                        exp
                    }
                    _ => return None,
                };
                let mut names = HashSet::new();
                exp.collect_ids(&mut names);
                if names.into_iter().any(is_register) {
                    return None;
                }
                pc += 1;
            }
            (region.join == RegionPoint::Instruction(pc)).then_some(writes)
        };
        if writes(target).is_some_and(|target_writes| writes(fallthrough) == Some(target_writes)) {
            let access = cost::make_mut(&mut base.local_state).speculative_access.as_mut().unwrap();
            access.ordered_writes = Some(OrderedWrites::AtExit(Vec::new()));
        }
    }

    let mut control_retry = if matches!(consumer, Some(ConsumerRetry::LoopControl { .. })) {
        // 入口重试只属于尚未消费的片，不随汇合后的基帧继续。
        frame.loop_control_retry = None;
        base.loop_control_retry.take()
    } else {
        None
    };
    if region.has_back_edge && control_retry.is_none() {
        return execute_loop_region(
            record_id, condition, target, region, base, tid, task_id, fraction, timeout, stop, sink, frame, state,
            shared, solver, info,
        );
    }
    if control_retry.is_some() {
        charge_fragment_growth(&base, 1)?;
        // 没有真实入口 Jump，循环的真实回边继续使用共享预算。
        let execution = base.region_execution.as_mut().unwrap();
        execution.iteration_budget = None;
        if control_retry.as_ref().is_some_and(loop_control::Retry::is_local) {
            execution.local_control_slice = Some(loop_control::ControlSlice::new(
                base.function_name,
                base.backtrace.len(),
                &region,
                base.loop_control_sites.as_deref(),
            ));
        }
        if let Some(parent) = &frame.region_execution {
            execution.remaining = parent.remaining.clone();
        }
    }
    let catcher = (consumer.is_none() && region.join == RegionPoint::FunctionExit)
        .then(|| exception_continuation::find_catcher(frame, &region, shared))
        .flatten();
    // 同一调用内的子区域也应把异常出口交还给已找到捕获点的父区域。
    let catch_return = catcher.as_ref().map(|_| fresh_call_scope()).or_else(|| {
        let parent = frame.region_execution.as_ref()?;
        (region.join == RegionPoint::FunctionExit
            && parent.region.join == RegionPoint::FunctionExit
            && parent.entry_depth == frame.backtrace.len())
        .then_some(parent.catch_return)
        .flatten()
    });
    base.region_execution.as_mut().unwrap().catch_return = catch_return;
    let continuation = if consumer.is_none() && catch_return.is_none() {
        normal_continuation::pause_pc(frame, state, shared, &region, mode)
    } else {
        None
    };
    base.region_execution.as_mut().unwrap().continuation_pc = continuation;
    let first_continuation_symbol = solver.next_join_symbol();
    let ordinary_effect_exits = consumer.is_none()
        && control_retry.is_none()
        && catch_return.is_none()
        && !region.has_back_edge
        && mode == MergeMode::Adaptive
        && solver.validates_candidates()
        && state.pc_limit.is_none()
        && state.execution_limits.as_ref().is_some_and(|limits| !limits.ordered_events)
        && (!state.interrupts.is_empty() || frame.memory().has_opaque_read_callback(false))
        && frame.region_execution.as_ref().is_none_or(|parent| parent.ordinary_effect_exits);
    base.region_execution.as_mut().unwrap().ordinary_effect_exits = ordinary_effect_exits;
    base.region_execution.as_mut().unwrap().terminal_exits = mode == MergeMode::Adaptive
        && !state.execution_limits.as_ref().unwrap().ordered_events
        && consumer.is_none()
        && catcher.is_none()
        && !region.has_back_edge
        && frame.region_execution.as_ref().is_none_or(|parent| parent.terminal_exits);
    if crate::config::RegionOptions::current().partial_commit_prefix
        && (frame.speculation_mode == SpeculationMode::Off || frame.region_execution.is_some())
        && unrestricted_adaptive(state, mode)
        && catcher.is_none()
        && solver.validates_candidates()
        && frame.region_execution.as_ref().is_none_or(|parent| parent.remote_cancel.is_none())
    {
        base.region_execution.as_mut().unwrap().verified_prefix = Some(prefix_commit::Cut {
            record_start: frame.region_merge_records.len(),
            resume_in_parent: frame.region_execution.is_some(),
            can_resume_normally: frame
                .region_execution
                .as_ref()
                .is_none_or(|parent| parent.verified_prefix.as_ref().is_some_and(|cut| cut.can_resume_normally)),
            saw_live_merge: false,
            rejection: None,
        });
    }
    let split_pc = if let Some(retry) = &mut control_retry {
        loop_control::try_shared_prefix(tid, task_id, fraction, timeout, stop, &mut base, retry, state, shared, solver)?
    } else {
        None
    };
    let mut arms = [Vec::new(), Vec::new()];
    let mut ready = ReadyFragments::new(state);
    let guards = match &consumer {
        Some(ConsumerRetry::Operand { guards, .. }) => guards.clone(),
        _ => [
            Var(condition),
            control_retry
                .as_ref()
                .and_then(loop_control::Retry::remainder_guard)
                .unwrap_or_else(|| Not(Box::new(Var(condition)))),
        ],
    };
    let sides = if control_retry.as_ref().is_some_and(loop_control::Retry::single_iteration_group) { 1 } else { 2 };
    ready.extend(
        [split_pc.unwrap_or(target), split_pc.unwrap_or(fallthrough)].into_iter().zip(guards).enumerate().take(sides),
    );
    let live_forks = stats::merge_timing::LiveForks::start();
    let (cost, remote) = arm_task_entry
        .filter(|_| catcher.is_none() && continuation.is_none() && !ordinary_effect_exits)
        .map_or((None, None), |entry| (entry.cost, entry.remote));
    let initial_state = remote.as_ref().map(|_| base.local_state.clone());
    let scheduler = sink.arm_scheduler();
    let job = remote.map(|(slot, checkpoint)| {
        let mut remote_base = base.clone();
        // 切点由本地组织者认证。远端若无法完整到达，交回本地执行并使用原切点规则。
        remote_base.region_execution.as_mut().unwrap().verified_prefix = None;
        remote_base.path_timing = super::path_timing::PathTiming::from_snapshot(base.path_timing.fork_snapshot());
        let job = region_arm::ArmJob {
            cost: cost.clone(),
            checkpoint,
            options: solver.arm_context_options(),
            base: remote_base,
            pc: fallthrough,
            guard: Not(Box::new(Var(condition))),
            task: task_id,
            fraction: fraction.clone(),
            timeout,
            info,
        };
        (slot, job, reject(frame, SpeculativeRejectReason::IncompatibleState))
    });
    let mut cut = false;
    let mut local = |cell: Option<&parallel_arms::ArmCell<'ir, B>>| -> Result<(), ExecError> {
        while let Some((side, (pc, guard))) = ready.pop() {
            live_forks.set(if side == 0 { 1 } else { arms[0].len() });
            if side == 1 && !cut {
                if let Some(cell) = cell {
                    match parallel_arms::receive(
                        cell,
                        initial_state.as_ref().unwrap(),
                        &arms[0],
                        &mut base,
                        state,
                        solver,
                        sink,
                        tid,
                        stop,
                        shared,
                        cost.as_deref(),
                    )? {
                        parallel_arms::Received::Dead => continue,
                        parallel_arms::Received::Arrived(arm) => {
                            arms[1].push(arm);
                            continue;
                        }
                        parallel_arms::Received::Retry => (),
                    }
                }
            }
            if !cut && consumer.is_some() && control_retry.is_none() && !feasible(frame, solver, &guard, info, shared)?
            {
                solver.assert(Not(Box::new(guard)));
                continue;
            }
            let parent = if split_pc.is_some() { base.region_arm } else { solver.current_logical_arm() };
            let owner = solver.new_logical_arm(parent);
            let mut arm = branch_arm(&base, pc, guard.clone(), owner);
            if arm.execution_limit_state.has_staged_jump_fork() {
                cost::make_mut(&mut arm.execution_limit_state).consume_jump_fork(side == 0);
            }
            if let Some(retry) = &control_retry {
                arm.loop_control_retry = Some(retry.clone());
                loop_control::select_arm(&mut arm, side);
            }
            if let Some(ConsumerRetry::Choice(guard)) = consumer {
                cost::make_mut(&mut arm.local_state)
                    .concrete_choices
                    .as_mut()
                    .expect("消费者拆分必须已启用")
                    .insert(guard, side == 0);
            }
            if cut {
                // 尚未开始的互补臂从自己的入口继续，其守卫由区域切点认证。
                arms[side].push(arm);
                continue;
            }
            let active = if split_pc.is_some() {
                arm.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap()
            } else {
                guard
            };
            let tx = solver.start_transaction_with_guard(Some(active));
            if let Some(ConsumerRetry::Operand { split: Some((sym, values)), .. }) = &consumer {
                let bound = if side == 0 { &values[..1] } else { &values[1..] };
                solver.set_operand_bound(*sym, info, bound.to_vec());
            }
            let sample = cost.as_ref().filter(|_| side == 1).map(|_| super::arm_cost::ArmCpu::start());
            #[cfg(test)]
            if sample.is_some() {
                region_arm::observe(state, "serial_body_sample").expect("采样观察点不可失败");
            }
            let live = solver.with_logical_arm(owner, |solver| {
                advance_region_arm(
                    tid,
                    task_id,
                    fraction,
                    timeout,
                    stop,
                    sink,
                    &mut arm,
                    state,
                    shared,
                    solver,
                    consumer.is_some(),
                    tx,
                    info,
                )
            })?;
            if let (Some(cost), Some(sample)) = (&cost, sample) {
                if arm.region_arrivals.is_empty() && !prefix_commit::is_cut(&arm) {
                    super::arm_cost::ArmCost::sample(&cost.body, sample.elapsed());
                }
            }
            if live {
                if arm.region_arrivals.is_empty() {
                    promote_initials(&mut base, &arm, solver);
                    arms[side].push(arm);
                } else {
                    arms[side] = std::mem::take(&mut arm.region_arrivals);
                    for fragment in &arms[side] {
                        promote_initials(&mut base, fragment, solver);
                    }
                }
                cut = arms[side].iter().any(prefix_commit::is_cut);
            } else {
                solver.discard_logical_arm_effects(owner);
            }
        }
        Ok(())
    };
    if let Some((slot, work, failure)) = job {
        parallel_arms::with_worker(slot, scheduler, state, stop, shared, failure, work, local)?;
    } else {
        local(None)?;
    }
    if let Some(pc) = continuation.filter(|_| !cut) {
        cut = normal_continuation::resume(
            pc, &mut base, &mut arms, tid, task_id, fraction, timeout, stop, sink, state, shared, solver, info,
        )?;
    }
    live_forks.set(arms.iter().map(Vec::len).sum::<usize>().saturating_sub(1));
    if cut {
        return Ok(prefix_commit::prepare_frontiers(frame, arms));
    }
    if arms.iter().flatten().any(|arm| arm.region_execution.as_ref().unwrap().ordinary_effect.is_some()) {
        return ordinary_effect::finish(record_id, &region, &base, arms, frame, state, shared, solver, info);
    }
    if let Some(catcher) = catcher {
        if arms.iter().flatten().any(|arm| matches!(arm.instrs[arm.pc], Instr::Arbitrary)) {
            return exception_continuation::finish_catch(
                catcher, record_id, condition, base, arms, tid, task_id, fraction, timeout, stop, sink, frame, state,
                shared, solver, info,
            );
        }
    }
    if consumer.is_some()
        && control_retry.is_none()
        && crate::config::RegionOptions::current().width_closed_continuation
    {
        if let Some(result) = consumer_continuation::try_width_closed_join(
            record_id, condition, &base, &arms, tid, task_id, fraction, timeout, stop, sink, frame, state, shared,
            solver, info,
        )? {
            return Ok(result);
        }
    }
    if !exit_slices.is_empty() {
        for arrival in arms.iter().flatten() {
            loop_control::record_exit_arrival(exit_slices, arrival);
        }
        if diagnostics::detail_enabled() {
            eprintln!(
                "{}",
                serde_json::json!({"kind":"loop_exit_arrivals","function":shared.symtab.to_str(base.function_name),
                "entry":region.branch_pc,"exit":format!("{:?}",region.join),"slices":exit_slices.iter().filter(|s| s.reach.is_some()).count()})
            );
        }
    }
    let result = finish_arrivals(
        record_id,
        condition,
        &region,
        consumer.is_some(),
        frame.region_execution.is_none(),
        &base,
        arms,
        frame,
        state,
        shared,
        solver,
        info,
    )?;
    if continuation.is_some()
        && matches!(result, RegionResult::Merged)
        && matches!(frame.instrs.get(frame.pc), Some(Instr::End))
    {
        normal_continuation::share_return(frame, first_continuation_symbol, solver, info);
    }
    if consumer.is_none()
        && matches!(result, RegionResult::Separate { reason: SpeculativeRejectReason::IncompatibleState, .. })
    {
        if let Some(continued) = sequential_continuation::try_join(
            condition, &base, tid, task_id, fraction, timeout, stop, sink, frame, state, shared, solver, info,
        )? {
            return Ok(continued);
        }
        if let Some(continued) = top_level_continuation::try_join(
            &region, condition, tid, task_id, fraction, timeout, stop, sink, frame, state, shared, solver, info,
        )? {
            return Ok(continued);
        }
    }
    Ok(result)
}

/// 执行前只校验显式 Force 命中的结构；调用方负责配置名称、源码范围和哈希校验。
pub fn validate_force_regions<B: BV>(shared: &SharedState<B>, limits: &ExecutionLimits) -> Result<(), String> {
    if !limits.has_force_merge_policy() {
        return Ok(());
    }
    let summaries = std::sync::OnceLock::new();
    for (function, (_, _, body)) in &shared.functions {
        for (pc, instr) in body.iter().enumerate() {
            if let Instr::Jump(_, _, info) = instr {
                if limits.merge_mode(*function, *info, None) == MergeMode::Force {
                    let mut cache = shared.function_regions.lock().unwrap();
                    let regions = cache.entry((*function, limits.region_loop_analysis)).or_insert_with(|| {
                        let summaries = summaries.get_or_init(|| {
                            function_effect_summaries(shared, limits.region_global_state, limits.ordered_events)
                        });
                        function_regions(body, shared, summaries, limits.region_loop_analysis)
                    });
                    match regions.region(pc) {
                        Ok(_) | Err(RegionRejection::ExceptionCheck) => (),
                        Err(reason) => {
                            let reason = match reason {
                                RegionRejection::NoJoin => SpeculativeRejectReason::NoJoin,
                                RegionRejection::HasBackEdge => SpeculativeRejectReason::HasBackEdge,
                                RegionRejection::ExitsRegion { .. } => SpeculativeRejectReason::RegionEscaped,
                                RegionRejection::NotJump | RegionRejection::ExceptionCheck => {
                                    panic!("Force 结构校验的候选必须是普通 Jump")
                                }
                            };
                            let error = ExecError::SpeculativeReject {
                                cause: None,
                                reason,
                                provenance: RejectionProvenance::new(
                                    RejectionDetail::General,
                                    RejectionStage::StaticAdmission,
                                    None,
                                ),
                                function: *function,
                                pc,
                                location: *info,
                            };
                            let diagnostic = speculation::force_diagnostic(
                                limits.merge_rule(*function, *info).map(|(rule, _)| rule),
                                &zencode::decode(shared.symtab.to_str(*function)),
                                pc,
                                *info,
                                &error,
                                None,
                                &shared.symtab,
                            );
                            shared.execution_stats.print(shared);
                            return Err(diagnostic);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// 继续帧读取已写入寄存器的新鲜符号。原臂和已有事件继续引用原值。
fn abbreviate_written_registers<B: BV>(continued: &mut LocalFrame<B>, solver: &mut Solver<B>, info: SourceLoc) {
    let local = cost::make_mut(&mut continued.local_state);
    let modified = &local.speculative_access.as_ref().unwrap().writes.modified_regs;
    let mut symbols = HashSet::with_hasher(ahash::RandomState::new());
    for &register in modified {
        if let Some(value) = local.regs.get_last_if_initialized(register) {
            value.collect_symbolic_variables(&mut symbols);
        }
    }
    let mut symbols: Vec<_> = symbols.into_iter().collect();
    symbols.sort_unstable_by_key(|sym| sym.as_u32());
    let substitutions: HashMap<_, _> =
        symbols.into_iter().filter_map(|sym| solver.abbreviate_value(sym, info).map(|alias| (sym, alias))).collect();
    if !substitutions.is_empty() {
        let remap = crate::smt::SymRemap::for_value_substitution(substitutions);
        local.regs.update_values(|name, value| {
            if modified.contains(&name) && value.symbolic_variables().iter().any(|&sym| remap.get(sym) != sym) {
                *value = value.remap_symbols(&remap);
            }
        });
    }
}

/// 循环轮次和平级臂都复用相同入口初值，防止另一臂重新创建自由变量。
pub(super) fn promote_initials<'ir, B: BV>(
    base: &mut LocalFrame<'ir, B>,
    arm: &LocalFrame<'ir, B>,
    solver: &mut Solver<B>,
) {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    // 首臂惰性初始化的前置寄存器在另臂复用；无读事件的提升不扩大足迹。
    let access = arm.local_state.speculative_access.as_ref().unwrap();
    for (reg, initial) in &access.initial_registers {
        if base.regs().get_last_if_initialized(*reg).is_none() {
            assert_initial_type(initial, solver);
            base.regs_mut().reserve_initial(*reg, initial.clone());
        }
    }
    for ((scope, function, name), value) in &access.initial_variables {
        if *scope == base.local_state.speculative_access.as_ref().unwrap().call_scope
            && *function == base.function_name
            && matches!(base.vars().get(name), Some(UVal::Uninit(_)))
        {
            assert_initial_type(value, solver);
            base.vars_mut().insert(*name, UVal::Init(value.clone()));
        }
    }
    for (name, value) in &access.initial_lets {
        if matches!(base.lets().get(name), Some(UVal::Uninit(_))) {
            assert_initial_type(value, solver);
            base.lets_mut().insert(*name, UVal::Init(value.clone()));
        }
    }
}

/// 只把同一循环的轮次放在显式栈中；保存点随每段执行提交，不随轮次累积。
/// 每个汇合仍复用二臂状态合并和原记录格式，外层事务覆盖所有已提交的段。
struct LoopWork<'ir, B> {
    original: LocalFrame<'ir, B>,
    base: LocalFrame<'ir, B>,
    region: Arc<Region>,
    condition: Sym,
    target: usize,
    info: SourceLoc,
    record_id: usize,
    arms: [Vec<LocalFrame<'ir, B>>; 2],
    completed: usize,
    continuations: ReadyFragments<LocalFrame<'ir, B>>,
    parent_arm: Option<crate::smt::LogicalArm>,
    active_arm: Option<crate::smt::LogicalArm>,
}

/// 两个前沿都已到函数出口，只合并返回结果；继续帧从不经过此接口。
#[allow(clippy::too_many_arguments)]
pub(super) fn fold_loop_exit<'ir, B: BV>(
    previous: LocalFrame<'ir, B>,
    next: LocalFrame<'ir, B>,
    history_ids: &mut Option<HashSet<usize>>,
    base: &LocalFrame<'ir, B>,
    region: &Region,
    loop_writes_memory: bool,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<LocalFrame<'ir, B>, ExecError> {
    let cost_scope = cost::Scope::enter(cost::Category::StateMerge);
    let _ = &cost_scope;
    for exit in [&previous, &next] {
        let access = exit.local_state.speculative_access.as_ref().unwrap();
        let at_end = matches!(exit.instrs.get(exit.pc), Some(Instr::End));
        let at_join = region.join == RegionPoint::Instruction(exit.pc);
        let detail = if !(at_end || (!access.ordered_events && at_join)) {
            StateEffectReason::LoopExitShape
        } else if access.ordered_events && !access.global_state && !access.writes.modified_regs.is_empty() {
            StateEffectReason::LoopRegisterOrder
        } else if loop_writes_memory
            && !(if access.ordered_events {
                crate::config::RegionOptions::current().loop_fold_shapes && exit.memory.ram_version().is_some()
            } else {
                exit.memory.has_mergeable_ram_writes()
            })
        {
            StateEffectReason::LoopMemoryWrite
        } else {
            continue;
        };
        let error =
            reject_with_detail(exit, SpeculativeRejectReason::StateEffect, RejectionDetail::StateEffect(detail));
        diagnostics::note_failure_phase(diagnostics::FailurePhase::LoopFold, &error);
        return Err(error);
    }
    fold_exit_frontiers(previous, next, history_ids, base, region, state, shared, solver, info)
}

#[cfg(test)]
thread_local! {
    pub(super) static CLOSED_ARMS_REMOVED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static FOLD_SAMPLES: std::cell::RefCell<Option<Vec<[usize; 8]>>> = const { std::cell::RefCell::new(None) };
    pub(super) static FOLD_HISTORY_ID_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// 已到同一出口的前沿共享记录重编号和状态合并；调用方校验各策略的适用形状。
#[allow(clippy::too_many_arguments)]
pub(super) fn fold_exit_frontiers<'ir, B: BV>(
    previous: LocalFrame<'ir, B>,
    next: LocalFrame<'ir, B>,
    history_ids: &mut Option<HashSet<usize>>,
    base: &LocalFrame<'ir, B>,
    region: &Region,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<LocalFrame<'ir, B>, ExecError> {
    let (planned, (start, end)) = super::region_engine::join_groups::PreparedFold::prepare_loop(
        &previous, &next, base, region, state, shared, solver, info,
    )
    .inspect_err(|error| diagnostics::note_failure_phase(diagnostics::FailurePhase::StateMerge, error))?;
    solver.reserve_join_symbols(start, end);
    fold_prepared_exit_frontiers(previous, next, history_ids, base, region, state, shared, solver, info, planned)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn fold_prepared_exit_frontiers<'ir, B: BV>(
    previous: LocalFrame<'ir, B>,
    mut next: LocalFrame<'ir, B>,
    history_ids: &mut Option<HashSet<usize>>,
    base: &LocalFrame<'ir, B>,
    region: &Region,
    state: &TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
    planned: super::region_engine::join_groups::PreparedFold<'ir, B>,
) -> Result<LocalFrame<'ir, B>, ExecError> {
    if crate::config::RegionOptions::current().progress && diagnostics::enabled() {
        stats::merge_timing::live_sample(base.function_name, region.branch_pc, &shared.symtab, "fold_exit_frontiers");
    }
    // 两前沿可能共享先前轮次的记录，但在本次不同臂条件下各有一份出现。
    // 只给尚未发布的重复后缀换新ID，保留符号与父子关系；已发布前缀不动。
    let prefix = base.region_merge_records.len();
    let previous_ids = history_ids.get_or_insert_with(|| {
        previous
            .region_merge_records
            .suffix(prefix)
            .map(|record| {
                #[cfg(test)]
                FOLD_HISTORY_ID_VISITS.set(FOLD_HISTORY_ID_VISITS.get() + 1);
                record.record_id
            })
            .collect()
    });
    let mut renamed = HashMap::new();
    let mut incoming_ids = Vec::with_capacity(next.region_merge_records.len() - prefix);
    for record in next.region_merge_records.suffix(prefix) {
        let mut id = record.record_id;
        if previous_ids.contains(&id) {
            id = *renamed.entry(id).or_insert_with(next_region_record);
        }
        incoming_ids.push(id);
    }
    if !renamed.is_empty() {
        next.region_merge_records.edit_occurrences(prefix, |record| {
            let id = renamed.get(&record.record_id).copied();
            let parent = record.parent_record.and_then(|parent| renamed.get(&parent).copied());
            if id.is_none() && parent.is_none() {
                return None;
            }
            let mut record = record.clone();
            record.record_id = id.unwrap_or(record.record_id);
            record.parent_record = parent.or(record.parent_record);
            Some(record)
        });
    }
    let (condition, union, prepared) = planned.publish_guards(solver);
    let id = next_region_record();
    let mut merged = base.clone();
    let owner = solver.new_logical_arm(base.region_arm);
    merged.region_arm = Some(owner);
    let result = solver.with_logical_arm(owner, |solver| {
        solver.with_transaction_condition(&union, |solver| {
            finish_prepared_region(
                id,
                condition,
                region,
                base,
                vec![Some(previous), Some(next)],
                &mut merged,
                state,
                shared,
                solver,
                info,
                Some(prepared),
            )
        })
    })?;
    assert!(matches!(result, RegionResult::Merged), "两个存活退出前沿必须保留");
    // 双臂汇合按累计侧、新侧、新根的顺序追加。成功后才更新索引。
    previous_ids.extend(incoming_ids);
    previous_ids.insert(id);
    cost::make_mut(&mut merged.local_state).speculative_access.as_mut().unwrap().guard = Some(union);
    Ok(merged)
}

/// 展开同一循环中尚未到达出口的独立片段，等待关系仍指向原臂槽位。
fn take_loop_continuation<'ir, B: BV>(work: &mut LoopWork<'ir, B>, state: &TaskState<B>) -> Option<LoopWork<'ir, B>> {
    let mut arm = work.continuations.pop()?;
    let (condition, target, region, info) = arm.region_execution.as_mut().unwrap().pending_branch.take().unwrap();
    let record_id = NEXT_RECORD
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
        .expect("合并记录编号溢出");
    let parent_arm = arm.region_arm;
    Some(LoopWork {
        original: arm.clone(),
        base: arm,
        region,
        condition,
        target,
        info,
        record_id,
        arms: [Vec::new(), Vec::new()],
        completed: 0,
        continuations: ReadyFragments::new(state),
        parent_arm,
        active_arm: None,
    })
}

fn execute_loop_region<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    record_id: usize,
    condition: Sym,
    target: usize,
    region: Arc<Region>,
    mut base: LocalFrame<'ir, B>,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegionResult, ExecError> {
    use smtlib::Exp::{And, Not, Var};
    base.region_execution.as_mut().unwrap().handles_loop_branches = true;
    let iterative = can_fold_iterations(state, base.region_execution.as_ref().unwrap().mode)
        && match region.join {
            RegionPoint::FunctionExit => true,
            RegionPoint::Instruction(pc) => matches!(frame.instrs.get(pc), Some(Instr::End)),
        };
    let expanded = iterative && crate::config::RegionOptions::current().loop_fold_shapes;
    let back_edges = if expanded {
        let summaries = state.region_effect_summaries.get().expect("循环分析必须已具有函数摘要");
        with_function_regions(frame, shared, summaries, true, |analysis| {
            loop_fold::back_edge_predecessors(analysis.cfg(), &region)
        })
    } else {
        HashSet::new()
    };
    let mut first_pmp_fold =
        super::stats::region_progress::enabled() && shared.symtab.to_str(frame.function_name) == "zpmpCheck";
    let mut exit_prefix = Vec::new();
    let mut exit_ids = None;
    let mut compact_exits = None;
    let arm_start = solver.loop_arm_count();
    let root_branch = region.branch_pc;
    let root_region = region.clone();
    let remaining = base.region_execution.as_ref().unwrap().remaining.clone();
    let original_base = base.clone();
    let original_frame = frame.clone();
    let mut last_boundary = 0;
    let mut largest_round = 0;
    let mut continuation: Option<LocalFrame<'ir, B>> = None;
    let mut return_guard = None;
    let live_forks = stats::merge_timing::LiveForks::start();
    let (mut pending, mut frontier) = LoopDependencies::new(LoopWork {
        original: frame.clone(),
        base,
        region,
        condition,
        target,
        info,
        record_id,
        arms: [Vec::new(), Vec::new()],
        completed: 0,
        continuations: ReadyFragments::new(state),
        parent_arm: solver.current_logical_arm(),
        active_arm: None,
    });
    loop {
        if crate::config::RegionOptions::current().progress && diagnostics::enabled() {
            let suspended = pending
                .ancestors(frontier)
                .map(|work| {
                    let slots = work.arms.iter().map(Vec::len).sum::<usize>();
                    (1 - work.completed.min(1)).max(slots) + work.continuations.len()
                })
                .sum::<usize>();
            live_forks.set(suspended + exit_prefix.len() + usize::from(continuation.is_some()));
        }
        super::stats::memory_stats::poll(frame, solver);
        if pending.work(frontier).completed == 2 {
            let (mut work, parent) = pending.complete(frontier);
            if back_edges.contains(&work.target) && !back_edges.contains(&(work.original.pc + 1)) {
                work.arms.swap(0, 1);
            }
            if parent.is_none() && compact_exits == Some(false) && !exit_prefix.is_empty() {
                // 保留最后一轮的原始成员，和早期轮次一起做精确分组。
                assert!(continuation.is_none(), "闭合重分组只接收已到真实出口的成员");
                exit_prefix.extend(work.arms.into_iter().flatten());
                let guard = loop_exit_guard(&exit_prefix);
                let condition = solver.define_const(guard.clone(), info);
                solver.assert_region_exit(guard);
                let result = finish_arrivals(
                    record_id,
                    condition,
                    &root_region,
                    false,
                    original_frame.region_execution.is_none(),
                    &original_base,
                    [exit_prefix, Vec::new()],
                    frame,
                    state,
                    shared,
                    solver,
                    info,
                )?;
                if crate::config::RegionOptions::current().prefix_compact {
                    // 已闭合的原始成员不再单独到达。保护交回父层的分组以及所有跨入口引用。
                    let mut live: Vec<_> = frame
                        .region_arrivals
                        .iter()
                        .map(|arrival| arrival.region_arm.expect("独立交付的循环分组必须拥有逻辑臂"))
                        .collect();
                    #[cfg(test)]
                    let before = solver.loop_arm_count();
                    solver.compact_loop_arms(arm_start, &mut live);
                    #[cfg(test)]
                    CLOSED_ARMS_REMOVED.set(before - solver.loop_arm_count());
                    for (arrival, id) in frame.region_arrivals.iter_mut().zip(live) {
                        arrival.region_arm = Some(id);
                    }
                }
                return Ok(result);
            }
            let finishing_segment = parent.is_none() && continuation.is_some();
            let mut guard = work.base.local_state.speculative_access.as_ref().unwrap().guard.clone();
            if let Some(returned) = return_guard {
                guard = Some(match guard {
                    Some(parent) => And(Box::new(parent), Box::new(Var(returned))),
                    None => Var(returned),
                });
            }
            let owner = if finishing_segment {
                // 退出组暂时保留访问记录，最后连同继续片段交给父层或普通调度器。
                let owner = solver.new_logical_arm(work.parent_arm);
                work.original.region_execution = work.base.region_execution.clone();
                work.original.region_arm = Some(owner);
                let mut access = work.base.local_state.speculative_access.as_ref().unwrap().clone();
                access.guard = guard.clone();
                cost::make_mut(&mut work.original.local_state).speculative_access = Some(access);
                Some(owner)
            } else {
                work.parent_arm
            };
            // 子循环段已提交为完整条件保护的约束；汇合时也保留所属臂条件。
            let finish = |solver: &mut Solver<B>| {
                finish_arrivals(
                    work.record_id,
                    work.condition,
                    &work.region,
                    false,
                    parent.is_none() && original_frame.region_execution.is_none(),
                    &work.base,
                    work.arms,
                    &mut work.original,
                    state,
                    shared,
                    solver,
                    work.info,
                )
            };
            let finish_with_guard = |solver: &mut Solver<B>| match guard {
                Some(guard) => solver.with_transaction_condition(&guard, finish),
                None => finish(solver),
            };
            let result = match owner {
                Some(owner) => solver.with_logical_arm(owner, finish_with_guard),
                None => finish_with_guard(solver),
            }?;
            if let Some((parent, side)) = parent {
                frontier = parent;
                let parent = pending.work_mut(parent);
                assert_eq!(parent.completed, side, "调用栈组织者按两臂顺序收尾");
                match result {
                    RegionResult::Merged => {
                        promote_initials(&mut parent.base, &work.original, solver);
                        parent.arms[side].push(work.original);
                    }
                    RegionResult::Dead => {
                        solver.discard_logical_arm_effects(work.parent_arm.expect("挂起臂必须持有逻辑事务"));
                    }
                    RegionResult::Separate { .. } => {
                        for fragment in std::mem::take(&mut work.original.region_arrivals) {
                            promote_initials(&mut parent.base, &fragment, solver);
                            parent.arms[side].push(fragment);
                        }
                    }
                    RegionResult::Rejected
                    | RegionResult::Suspended
                    | RegionResult::GuardedExits
                    | RegionResult::VerifiedPrefix(_) => {
                        panic!("子循环汇合结果必须已经收尾")
                    }
                }
                if let Some(next) = take_loop_continuation(parent, state) {
                    frontier = pending.attach(frontier, side, next);
                } else {
                    parent.completed += 1;
                    parent.active_arm = None;
                }
            } else {
                if let Some(mut continued) = continuation.take() {
                    assert!(exit_prefix.is_empty(), "预算续配时累计出口须仍在循环依赖中");
                    let mut groups = match result {
                        RegionResult::Merged => vec![work.original],
                        RegionResult::Dead => Vec::new(),
                        RegionResult::Separate { .. } => std::mem::take(&mut work.original.region_arrivals),
                        _ => panic!("分段出口必须已经收尾"),
                    };
                    if original_frame.region_execution.is_none() {
                        // 普通调度器在继续 PC 投影这组的事件；此片段尚未到达真实循环出口。
                        let continuation_region =
                            Region { join: RegionPoint::Instruction(continued.pc), ..(*root_region).clone() };
                        record_projected_arrival(&mut continued, &original_base, &continuation_region, solver, info);
                    } else if !groups.is_empty() {
                        charge_fragment_growth(&original_base, 1)?;
                    }
                    groups.push(continued);
                    for group in &mut groups {
                        group.region_execution = original_frame.region_execution.clone();
                        group.speculation_mode = original_frame.speculation_mode;
                    }
                    frame.region_arrivals = groups;
                    return Ok(RegionResult::GuardedExits);
                }
                if let RegionResult::Separate { .. } = result {
                    if original_frame.region_execution.is_none() {
                        for exit in &mut exit_prefix {
                            record_projected_arrival(exit, &original_base, &root_region, solver, info);
                        }
                    }
                    work.original.region_arrivals.append(&mut exit_prefix);
                    for part in &mut work.original.region_arrivals {
                        part.region_execution = original_frame.region_execution.clone();
                        part.speculation_mode = original_frame.speculation_mode;
                    }
                    work.original.region_execution = original_frame.region_execution.clone();
                    work.original.region_arm = original_frame.region_arm;
                    work.original.speculation_mode = original_frame.speculation_mode;
                    *frame = work.original;
                    return Ok(result);
                }
                if !exit_prefix.is_empty() {
                    // 折叠另开计划保存点，须在此前读取本循环层已提交的写入。
                    let loop_writes_memory = solver.transaction_has_memory_writes();
                    match result {
                        RegionResult::Merged => append_loop_exit(
                            &mut exit_prefix,
                            &mut exit_ids,
                            work.original,
                            &shared.symtab,
                            solver,
                            |previous, next, ids, solver| {
                                fold_loop_exit(
                                    previous,
                                    next,
                                    ids,
                                    &original_base,
                                    &root_region,
                                    loop_writes_memory,
                                    state,
                                    shared,
                                    solver,
                                    info,
                                )
                            },
                        )?,
                        RegionResult::Dead => (),
                        _ => panic!("循环收尾只能汇合或全部死亡"),
                    }
                    let guard = loop_exit_guard(&exit_prefix);
                    let condition = solver.define_const(guard.clone(), info);
                    // 完整循环的存活域就是已累计的退出并集；死亡域保持原来的条件约束。
                    solver.assert_region_exit(guard);
                    let mut restored = original_frame.clone();
                    let result = finish_arrivals(
                        record_id,
                        condition,
                        &root_region,
                        false,
                        restored.region_execution.is_none(),
                        &original_base,
                        [exit_prefix, Vec::new()],
                        &mut restored,
                        state,
                        shared,
                        solver,
                        info,
                    )?;
                    *frame = restored;
                    return Ok(result);
                }
                *frame = work.original;
                return Ok(result);
            }
            continue;
        }
        let completed_exits = pending.ancestors(frontier).count();
        let single_work = completed_exits == 1;
        let exit_spine = iterative
            && continuation.is_none()
            && pending.ancestors(frontier).all(|work| {
                work.completed == 1
                    && work.continuations.len() == 0
                    && work.arms[1].is_empty()
                    && work.arms[0].len() == 1
                    && work.arms[0].first().is_some_and(|arm| {
                        matches!(arm.instrs.get(arm.pc), Some(Instr::End)) && {
                            let access = arm.local_state.speculative_access.as_ref().unwrap();
                            !access.ordered_events || access.global_state || access.writes.modified_regs.is_empty()
                        }
                    })
            });
        let work = pending.work_mut(frontier);
        assert!(work.active_arm.is_none(), "前一逻辑臂必须先收尾");
        let owner = solver.new_logical_arm(work.parent_arm);
        work.active_arm = Some(owner);
        let reversed = back_edges.contains(&work.target) && !back_edges.contains(&(work.original.pc + 1));
        let first = (work.completed == 0) != reversed;
        let guard = if first { Var(work.condition) } else { Not(Box::new(Var(work.condition))) };
        let mut arm = branch_arm(&work.base, if first { work.target } else { work.original.pc + 1 }, guard, owner);
        if arm.execution_limit_state.has_staged_jump_fork() {
            cost::make_mut(&mut arm.execution_limit_state).consume_jump_fork(first);
        }
        let guard = arm.local_state.speculative_access.as_ref().unwrap().guard.clone().unwrap();
        let tx = solver.start_transaction_with_guard(Some(guard));
        if solver.with_logical_arm(owner, |solver| {
            advance_region_arm(
                tid, task_id, fraction, timeout, stop, sink, &mut arm, state, shared, solver, false, tx, work.info,
            )
        })? {
            if !arm.region_arrivals.is_empty() {
                let side = work.completed;
                let mut continuing = Vec::new();
                for part in std::mem::take(&mut arm.region_arrivals) {
                    if part.region_execution.as_ref().unwrap().pending_branch.is_some() {
                        continuing.push(part);
                    } else {
                        promote_initials(&mut work.base, &part, solver);
                        work.arms[side].push(part);
                    }
                }
                work.continuations.extend(continuing.into_iter());
                if let Some(next) = take_loop_continuation(work, state) {
                    frontier = pending.attach(frontier, side, next);
                } else {
                    work.completed += 1;
                    work.active_arm = None;
                }
                continue;
            }
            let branch = arm.region_execution.as_mut().unwrap().pending_branch.take();
            if let Some((condition, target, region, info)) = branch {
                let used = state.region_step_budget().map(|budget| {
                    budget.saturating_sub(remaining.as_ref().expect("有限预算必须有计数器").load(Ordering::Relaxed))
                });
                if let Some(used) = used {
                    if region.branch_pc == root_branch {
                        largest_round = largest_round.max(used.saturating_sub(last_boundary));
                        last_boundary = used;
                    }
                }
                let access = arm.local_state.speculative_access.as_ref().unwrap();
                let loop_writes_memory = exit_spine && solver.transaction_has_memory_writes();
                let fold_writes =
                    !access.ordered_events || access.global_state || access.writes.modified_regs.is_empty();
                if iterative
                    && (single_work || expanded)
                    && exit_spine
                    && region.branch_pc == root_branch
                    && fold_writes
                    && (!loop_writes_memory
                        || if access.ordered_events {
                            expanded && arm.memory.ram_version().is_some()
                        } else {
                            arm.memory.has_mergeable_ram_writes()
                        })
                {
                    let children = pending.drain_spine(&mut frontier);
                    let work = pending.work_mut(frontier);
                    let exits = std::iter::once(work.arms[0].pop().expect("根退出前沿必须存活")).chain(
                        children.into_iter().map(|mut child| child.arms[0].pop().expect("退出脊柱必须已有存活前沿")),
                    );
                    let compact = *compact_exits.get_or_insert_with(|| {
                        loop_fold::exits_always_compatible(
                            &original_base,
                            &root_region,
                            solver,
                            state.execution_limits.as_ref().unwrap().merge_concrete_values,
                        )
                    });
                    let before = exit_prefix.len();
                    if compact {
                        for exit in exits {
                            append_loop_exit(
                                &mut exit_prefix,
                                &mut exit_ids,
                                exit,
                                &shared.symtab,
                                solver,
                                |previous, next, ids, solver| {
                                    fold_loop_exit(
                                        previous,
                                        next,
                                        ids,
                                        &original_base,
                                        &root_region,
                                        loop_writes_memory,
                                        state,
                                        shared,
                                        solver,
                                        info,
                                    )
                                },
                            )?;
                        }
                    } else {
                        // 配对可能受未见到的出口影响，先保留各轮的到达状态。
                        exit_prefix.extend(exits);
                    }
                    let guard = arm
                        .local_state
                        .speculative_access
                        .as_ref()
                        .unwrap()
                        .guard
                        .clone()
                        .expect("继续前沿必须有完整条件");
                    let returned = solver.define_const(Not(Box::new(guard.clone())), info);
                    let prefix_region = Region {
                        branch_pc: root_branch,
                        has_back_edge: false,
                        join: RegionPoint::Instruction(arm.pc),
                        nodes: root_region.nodes.clone(),
                        kind: crate::ir::regions::RegionKind::Reconvergent,
                        local_variables: Default::default(),
                    };
                    let prefix_id = NEXT_RECORD
                        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                        .expect("合并记录编号溢出");
                    let mut next = original_base.clone();
                    let owner = solver.new_logical_arm(original_base.region_arm);
                    next.region_arm = Some(owner);
                    let result = solver.with_logical_arm(owner, |solver| {
                        solver.with_transaction_condition(&guard, |solver| {
                            finish_region(
                                prefix_id,
                                returned,
                                &prefix_region,
                                &original_base,
                                vec![None, Some(arm)],
                                &mut next,
                                state,
                                shared,
                                solver,
                                info,
                            )
                        })
                    })?;
                    assert!(matches!(result, RegionResult::Merged));
                    #[cfg(test)]
                    let arms_before = solver.loop_arm_count();
                    if crate::config::RegionOptions::current().prefix_compact {
                        if compact {
                            loop_fold::compact_frontiers(
                                &mut exit_prefix,
                                &mut next,
                                &mut exit_ids,
                                &original_base,
                                solver,
                                info,
                            );
                        } else {
                            loop_fold::compact_history(
                                &mut exit_prefix[before..],
                                &mut next,
                                &original_base,
                                solver,
                                info,
                            );
                        }
                        loop_fold::compact_arms(&mut exit_prefix, &mut next, arm_start, solver);
                    }
                    #[cfg(test)]
                    loop_fold::sample_frontiers(&exit_prefix, &next, &exit_ids, solver, arms_before);
                    solver.compact_region_query_prefix();
                    // 返回选择器已保存完整到达条件。下一轮引用它的补集，避免每个事件
                    // 复制前面所有轮次的守卫树。
                    cost::make_mut(&mut next.local_state).speculative_access.as_mut().unwrap().guard =
                        Some(Not(Box::new(Var(returned))));
                    let id = NEXT_RECORD
                        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                        .expect("合并记录编号溢出");
                    if super::stats::region_progress::enabled()
                        && (LOGGED_ITERATION_FOLDS.fetch_add(1, Ordering::Relaxed) < 2048 || first_pmp_fold)
                    {
                        first_pmp_fold = false;
                        let _log = crate::executor::stats::path_account::Scope::enter(
                            crate::executor::stats::path_account::Category::Log,
                        );
                        eprintln!(
                            "{}",
                            serde_json::json!({"kind":"loop_iteration_fold","task":task_id.as_usize(),"root_attempt":diagnostics::root_attempt(),
                            "function":diagnostics::name_string(original_frame.function_name,&shared.symtab),
                            "pc":root_branch,"call_instance":original_frame.local_state.call_instance,
                            "steps_since_budget_renewal":used,"step_budget_unlimited":remaining.is_none(),"logical_frontiers":exit_prefix.len() + 1,
                            "returned_records":exit_prefix.iter().map(|exit| exit.region_merge_records.len()).sum::<usize>(),
                            "continuation_records":next.region_merge_records.len(),
                            "savepoint_depth":solver.transaction_depth()})
                        );
                    }
                    // 写入回边本身不续配。只有本轮已交付新的退出域才允许下一轮继续。
                    if !next.local_state.speculative_access.as_ref().unwrap().writes.modified_regs.is_empty() {
                        if let (Some(remaining), Some(budget)) = (&remaining, state.region_step_budget()) {
                            remaining.store(budget, Ordering::Relaxed);
                        }
                    }
                    let parent_arm = next.region_arm;
                    *work = LoopWork {
                        original: next.clone(),
                        base: next,
                        region,
                        condition,
                        target,
                        info,
                        record_id: id,
                        arms: [Vec::new(), Vec::new()],
                        completed: 0,
                        continuations: ReadyFragments::new(state),
                        parent_arm,
                        active_arm: None,
                    };
                    // 预算由实际回边更新；此处只收敛前沿，避免半轮重复授予预算。
                    last_boundary = 0;
                    largest_round = 0;
                    continue;
                }
                if access.ordered_events && !exit_prefix.is_empty() && !(expanded && region.branch_pc != root_branch) {
                    return Err(reject_with_detail(
                        &arm,
                        SpeculativeRejectReason::StateEffect,
                        RejectionDetail::StateEffect(StateEffectReason::LoopExitPrefix),
                    ));
                }
                if exit_prefix.is_empty()
                    && exit_spine
                    && region.branch_pc == root_branch
                    && fold_writes
                    && !loop_writes_memory
                    && largest_round > 0
                    && remaining
                        .as_ref()
                        .is_some_and(|remaining| remaining.load(Ordering::Relaxed) <= largest_round.saturating_mul(2))
                {
                    let continued_guard = arm
                        .local_state
                        .speculative_access
                        .as_ref()
                        .unwrap()
                        .guard
                        .clone()
                        .expect("继续臂必须有完整条件");
                    let returned = solver.define_const(Not(Box::new(continued_guard.clone())), info);
                    if diagnostics::enabled() {
                        let _log = crate::executor::stats::path_account::Scope::enter(
                            crate::executor::stats::path_account::Category::Log,
                        );
                        eprintln!(
                            "{}",
                            serde_json::json!({"kind":"loop_segment","function":diagnostics::name_string(original_frame.function_name,&shared.symtab),"pc":root_branch,"call_instance":original_frame.local_state.call_instance,"steps":used,"remaining":remaining.as_ref().map(|remaining| remaining.load(Ordering::Relaxed)),"completed_exits":completed_exits,"continuation_pc":arm.pc})
                        );
                    }
                    arm.pending_retry_operand = Some((arm.pc, Val::Symbolic(condition)));
                    continuation = Some(arm);
                    return_guard = Some(returned);
                    // 继续臂单独保存；当前层只折叠已完成出口，两类片段在本层边界一起交付。
                    work.completed += 1;
                    work.active_arm = None;
                    continue;
                }

                let record_id = NEXT_RECORD
                    .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                    .expect("合并记录编号溢出");
                let side = work.completed;
                frontier = pending.attach(
                    frontier,
                    side,
                    LoopWork {
                        original: arm.clone(),
                        base: arm,
                        region,
                        condition,
                        target,
                        info,
                        record_id,
                        arms: [Vec::new(), Vec::new()],
                        completed: 0,
                        continuations: ReadyFragments::new(state),
                        parent_arm: Some(owner),
                        active_arm: None,
                    },
                );
            } else {
                assert!(
                    work.region.join == RegionPoint::Instruction(arm.pc)
                        || (work.region.join == RegionPoint::FunctionExit && matches!(arm.instrs[arm.pc], Instr::End)),
                    "非分叉挂起必须抵达共同出口"
                );
                promote_initials(&mut work.base, &arm, solver);
                work.arms[work.completed].push(arm);
                work.completed += 1;
                work.active_arm = None;
            }
        } else {
            solver.discard_logical_arm_effects(owner);
            work.completed += 1;
            work.active_arm = None;
        }
    }
}

/// 候选重试从当前操作数快照开始。只有真实 Jump 使用控制流的公共后支配点。
#[allow(clippy::too_many_arguments)]
pub(super) fn concrete_consumer<'ir, 'task, B: BV, S: ForkSink<'ir, 'task, B> + ?Sized>(
    retry: ConsumerRetry,
    info: SourceLoc,
    tid: usize,
    task_id: TaskId,
    fraction: &mut Fraction,
    timeout: PathTimeout,
    stop: Option<&'task StopConditions>,
    sink: &S,
    frame: &mut LocalFrame<'ir, B>,
    state: &'task TaskState<B>,
    shared: &SharedState<'ir, B>,
    solver: &mut Solver<B>,
) -> Result<Option<bool>, ExecError> {
    let mode = policy(frame, state, info);
    if mode == MergeMode::Off
        || !state.execution_limits.as_ref().is_some_and(|limits| limits.merge_concrete_values)
        || frame.execution_limit_state.has_sampled_branch()
    {
        return Ok(None);
    }
    let pc = frame.pc;
    let control = matches!(&retry, ConsumerRetry::LoopControl { .. });
    let nested = frame.region_execution.is_some();
    let local_retry = mode == MergeMode::Adaptive
        && can_split_nested_branch(frame, state)
        && crate::config::RegionOptions::current().partial_commit_retry_operand
        && !matches!(&retry, ConsumerRetry::Operand { split: Some(_), .. });
    let depth = frame.region_execution.as_ref().map_or(1, |parent| parent.depth + 1);
    if crate::config::RegionOptions::current().merge_depth_limit().is_some_and(|limit| depth > limit) {
        if nested && !control {
            return Err(reject(frame, SpeculativeRejectReason::NestingLimit));
        }
        return Ok(None);
    }
    let region = if let ConsumerRetry::LoopControl { region, .. } = &retry {
        region.clone()
    } else {
        match &frame.instrs[pc] {
            Instr::End => return Ok(None),
            Instr::Jump(..) => {
                let summaries = state.effect_summaries(shared);
                let candidate = match region(frame, shared, summaries, false) {
                    Ok(candidate) if !candidate.has_back_edge => candidate,
                    Ok(_) if nested && !local_retry => return Err(reject(frame, SpeculativeRejectReason::HasBackEdge)),
                    Err(error) if local_retry => {
                        // 调用方仍持有这条指令已求值的操作数和完整守卫。
                        record_local_rejection(frame, state, shared, &error);
                        return Ok(None);
                    }
                    Err(error) if nested => return Err(error),
                    _ => return Ok(None),
                };
                let mut candidate = (*candidate).clone();
                candidate.nodes.insert(pc);
                Arc::new(candidate)
            }
            _ => Arc::new(Region {
                branch_pc: pc,
                has_back_edge: false,
                join: RegionPoint::Instruction(pc + 1),
                nodes: [pc].into_iter().collect(),
                kind: crate::ir::regions::RegionKind::Reconvergent,
                local_variables: Default::default(),
            }),
        }
    };
    let record_start = frame.region_merge_records.len();
    let mut pending_errors = ArmErrorSink::new();
    let tx = solver.start_transaction();
    let mut candidate = frame.clone();
    if !control {
        candidate.pending_retry_operand.get_or_insert((pc, Val::Unit));
    }
    let condition = match &retry {
        ConsumerRetry::Choice(guard) => *guard,
        ConsumerRetry::Operand { guards: [selected, _], .. } => solver.define_const(selected.clone(), info),
        ConsumerRetry::LoopControl { guard, .. } => solver.define_const(guard.clone(), info),
    };
    let can_split_locally = nested
        && crate::config::RegionOptions::current().partial_commit_retry_operand
        && !matches!(&retry, ConsumerRetry::Operand { split: Some(_), .. });
    let deferred = control && solver.defer_region_checks() && !solver.region_queries_deferred();
    let mut slices = candidate
        .loop_control_retry
        .as_ref()
        .filter(|_| deferred && solver.validates_candidates())
        .map_or_else(Vec::new, |retry| retry.exit_slices(solver));
    let execute = |solver: &mut Solver<B>| {
        let output = execute_region(
            condition,
            pc,
            pc,
            None,
            Some(retry),
            &mut slices,
            region,
            depth,
            mode,
            tid,
            task_id,
            fraction,
            timeout,
            stop,
            &pending_errors,
            &mut candidate,
            state,
            shared,
            solver,
            info,
        )?;
        if !control {
            return Ok(output);
        }
        if state.stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if let RegionResult::VerifiedPrefix(_) = &output {
            prefix_commit::certify_groups(&mut candidate, solver, info, timeout)?;
        } else if deferred {
            match solver.check_deferred_assertions(info) {
                None | Some(SmtResult::Unsat) => (),
                Some(SmtResult::Sat) => return Err(reject(frame, SpeculativeRejectReason::SymbolicAssertion)),
                Some(SmtResult::Unproven(cause)) => return Err(reject_query(frame, cause)),
                Some(SmtResult::Error(cause))
                    if cause.z3_query_failure().is_some() && solver.exploration_on_unknown().is_some() =>
                {
                    return Err(reject_query(frame, cause))
                }
                Some(SmtResult::Error(error)) => return Err(ExecError::Smt(error)),
            }
        }
        Ok(output)
    };
    let execution = if deferred { solver.with_deferred_region_queries(execute) } else { execute(solver) };
    let multi_slice = slices.iter().filter(|slice| slice.reach.is_some()).count() > 1;
    let execution = match execution {
        Ok(output) if deferred && !matches!(output, RegionResult::Dead | RegionResult::VerifiedPrefix(_)) => {
            let checked = if multi_slice {
                Some(solver.check_loop_slice_exit(&slices, info))
            } else if solver.validates_candidates() && solver.coi_query_slicing_enabled() {
                let mut symbols = Default::default();
                candidate.collect_symbolic_variables(&mut symbols);
                for arrival in &candidate.region_arrivals {
                    arrival.collect_symbolic_variables(&mut symbols);
                }
                Some(solver.check_exit_feasibility(symbols, info))
            } else {
                solver.check_candidate_sat(info)
            };
            match checked {
                None | Some(SmtResult::Sat) => Ok(output),
                Some(SmtResult::Unsat) => Err(reject(frame, SpeculativeRejectReason::ExitUnsat)),
                Some(SmtResult::Unproven(cause)) => Err(reject_query(frame, cause)),
                Some(SmtResult::Error(cause))
                    if cause.z3_query_failure().is_some() && solver.exploration_on_unknown().is_some() =>
                {
                    Err(reject_query(frame, cause))
                }
                Some(SmtResult::Error(error)) => Err(ExecError::Smt(error)),
            }
        }
        other => other,
    };
    let mut result = match execution {
        Ok(output) => output,
        Err(error) => {
            solver.rollback_transaction(tx);
            if matches!(&error, ExecError::SpeculativeReject { .. }) {
                diagnostics::emit_rejection(
                    || serde_json::json!({"stage":"consumer_retry_rejected","difference":"consumer_retry_rejected"}),
                    &error,
                    &shared.symtab,
                    RejectionStage::CandidateRetry,
                );
            }
            if can_split_locally && error.rejection_reason() == Some(SpeculativeRejectReason::RetryOperand) {
                // 原来的具体化入口仍持有完整的互补守卫和操作数。
                return Ok(None);
            }
            if (!control && nested) || !matches!(error, ExecError::SpeculativeReject { .. }) {
                return Err(error);
            }
            // 不可推演效应和控制流屏障沿用原来的执行入口。
            return Ok(None);
        }
    };
    if !control && matches!(result, RegionResult::Separate { reason: SpeculativeRejectReason::IncompatibleState, .. }) {
        match consumer_continuation::try_join_after_last_use(
            condition,
            info,
            tid,
            task_id,
            fraction,
            timeout,
            stop,
            &pending_errors,
            &mut candidate,
            state,
            shared,
            solver,
        ) {
            Ok(Some(joined)) => result = joined,
            Ok(None) => (),
            Err(error) => {
                solver.rollback_transaction(tx);
                return Err(error);
            }
        }
    }
    if let RegionResult::VerifiedPrefix(error) = &result {
        record_local_rejection(frame, state, shared, error);
        if !control {
            if let Err(error) = prefix_commit::certify_groups(&mut candidate, solver, info, timeout) {
                solver.rollback_transaction(tx);
                if !nested && matches!(error, ExecError::SpeculativeReject { .. }) {
                    return Ok(None);
                }
                return Err(error);
            }
        }
    }
    let dead_prefix = matches!(result, RegionResult::VerifiedPrefix(_)) && candidate.region_arrivals.is_empty();
    *frame = candidate;
    delivery::finish(
        &result,
        frame,
        record_start,
        &mut pending_errors,
        task_id,
        fraction,
        stop,
        sink,
        state,
        shared,
        solver,
        info,
    );
    if multi_slice && diagnostics::detail_enabled() {
        eprintln!(
            "{}",
            serde_json::json!({"type":"ls_region_delivery","entry":pc,"pc":frame.pc,
            "function":shared.symtab.to_str(frame.function_name)})
        );
    }
    match result {
        RegionResult::Merged => {
            frame.pending_retry_operand = None;
            let local = cost::make_mut(&mut frame.local_state);
            local.expression_values.clear();
            local.expression_retry_operands = None;
            Ok(Some(true))
        }
        RegionResult::VerifiedPrefix(_) => Ok(Some(!dead_prefix)),
        RegionResult::Separate { .. } => Ok(Some(true)),
        RegionResult::Dead => Ok(Some(false)),
        _ => panic!("具体消费者区域必须完成或全死"),
    }
}
