//! 求解器保存点及事务交付。日志共用一个缓冲，各层保存自己的起始偏移。
use super::*;
use call_memo::MemoMark;
use finite_domain::BUFFERED;
use std::borrow::{Borrow, Cow};
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::num::NonZeroUsize;
use std::ops::Bound::{Excluded, Unbounded};
use std::sync::atomic::{AtomicU64, Ordering};

mod event_guard;
pub(crate) use event_guard::EventGuard;

static NEXT_TRANSACTION_ID: AtomicU64 = AtomicU64::new(0);

enum EventFootprint {
    Definition(usize),
    Assertion(usize),
    Ignored,
}

/// 详细进度启用时，每个缓冲事件保留一个计数。快照直接复制当前合计。
#[derive(Default)]
pub(super) struct TransactionFootprint {
    events: Vec<EventFootprint>,
    pub(super) definitions: usize,
    pub(super) definition_nodes: usize,
    pub(super) assertion_nodes: usize,
}

impl TransactionFootprint {
    pub(super) fn push<B>(&mut self, event: &Event<B>) {
        use crate::executor::stats::memory_stats::exp_stats;
        self.events.push(match event {
            Event::Smt(Def::DefineConst(_, exp), ..) => {
                let nodes = exp_stats(exp).0;
                self.definitions += 1;
                self.definition_nodes += nodes;
                EventFootprint::Definition(nodes)
            }
            Event::Smt(Def::Assert(exp), ..) => {
                let nodes = exp_stats(exp).0;
                self.assertion_nodes += nodes;
                EventFootprint::Assertion(nodes)
            }
            _ => EventFootprint::Ignored,
        });
    }

    fn truncate(&mut self, start: usize) {
        for event in self.events.drain(start..) {
            match event {
                EventFootprint::Definition(nodes) => {
                    self.definitions -= 1;
                    self.definition_nodes -= nodes;
                }
                EventFootprint::Assertion(nodes) => self.assertion_nodes -= nodes,
                EventFootprint::Ignored => (),
            }
        }
    }

    fn clear(&mut self) {
        self.events.clear();
        self.definitions = 0;
        self.definition_nodes = 0;
        self.assertion_nodes = 0;
    }

    pub(super) fn discard_effects(&mut self, removed: &[bool]) {
        assert_eq!(self.events.len(), removed.len(), "事务诊断计数必须与事件对齐");
        let mut removed = removed.iter();
        self.events.retain(|event| {
            let drop = *removed.next().unwrap();
            assert!(!drop || matches!(event, EventFootprint::Ignored), "死臂撤销必须保留 SMT 事件");
            !drop
        });
    }

    fn wrap_assertion(&mut self, index: usize, nodes: usize) {
        let EventFootprint::Assertion(previous) = &mut self.events[index] else {
            unreachable!("守卫包装必须更新对应的断言计数");
        };
        *previous += nodes;
        self.assertion_nodes += nodes;
    }
}

/// 事务句柄只用于定位保存点，必须按后进先出顺序回滚。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolverTransaction {
    pub(super) id: u64,
    has_parent: bool,
    pub(super) head_len: usize,
}

/// 同一最外层汇合组的已提交条件事件和周期。
pub(crate) struct RegionGroupEffects<B> {
    projected: Option<Arc<error_snapshot::Segment<B>>>,
    guards: Vec<Option<Arc<EventGuard>>>,
    prefix_depth: usize,
    cycles: i128,
}

/// 根事务交付后，守卫槽与主迹的后缀对齐。旧的拥有所有权的视图按需冻结。
pub(super) struct CommittedEvents<B> {
    start: usize,
    guards: Vec<Option<Arc<EventGuard>>>,
    detached: Option<Arc<error_snapshot::Segment<B>>>,
    owned: OnceCell<Vec<(Option<Exp<Sym>>, Event<B>)>>,
}

impl<B> Default for CommittedEvents<B> {
    fn default() -> Self {
        Self { start: 0, guards: Vec::new(), detached: None, owned: OnceCell::new() }
    }
}

impl<B> CommittedEvents<B> {
    pub(super) fn range(&self) -> std::ops::Range<usize> {
        if self.detached.is_some() {
            0..0
        } else {
            self.start..self.start + self.guards.len()
        }
    }
}

struct RegisterReadSelection<'events, B> {
    value: &'events Val<B>,
    first: usize,
    selected: Option<usize>,
}

type RegisterReadCandidates<'events, B> =
    HashMap<(Name, &'events [Accessor], NonZeroUsize), Vec<RegisterReadSelection<'events, B>>>;

impl<'events, B: BV> RegisterReadSelection<'events, B> {
    fn at<'candidates>(
        reads: &'candidates mut RegisterReadCandidates<'events, B>,
        event: &'events Event<B>,
        occurrence: NonZeroUsize,
        index: usize,
    ) -> &'candidates mut Self {
        let Event::ReadReg(register, accessor, value) = event else {
            unreachable!("只有寄存器读取拥有读取序号")
        };
        let candidates = reads.entry((*register, accessor.as_slice(), occurrence)).or_default();
        if let Some(candidate) = candidates.iter().position(|entry| entry.value == value) {
            &mut candidates[candidate]
        } else {
            candidates.push(Self { value, first: index, selected: None });
            candidates.last_mut().unwrap()
        }
    }
}

// 独立持有保存点的模型引用，提交、回滚以及带活动保存点销毁 Solver 都会正确释放。
struct SavedModel<'ctx> {
    model: Option<Z3_model>,
    ctx: &'ctx Context,
}

impl Drop for SavedModel<'_> {
    fn drop(&mut self) {
        if let Some(model) = self.model.take() {
            unsafe { Z3_model_dec_ref(self.ctx.z3_ctx, model) };
        }
    }
}

pub(super) enum DeclarationUndoOp {
    RemoveConstant(Sym),
    RestoreConstant(Sym),
    RemoveFunction(Sym),
    RestoreFunction(Sym),
    RestoreJoinMetadata(Sym),
    ClearBitvector(Sym),
    RemoveEnum(Name),
}

const _: () = assert!(std::mem::size_of::<DeclarationUndoOp>() == 8);

/// 保存点只记操作偏移；旧值按类型保留，子层提交后仍由父层撤销。
#[derive(Default)]
pub(super) struct DeclarationUndoLog<'ctx> {
    pub(super) ops: Vec<DeclarationUndoOp>,
    pub(super) constants: Vec<ConstBinding<'ctx>>,
    pub(super) functions: Vec<FuncDecl<'ctx>>,
    pub(super) join_metadata: Vec<join_selection::JoinMetadata<'ctx>>,
}

impl DeclarationUndoLog<'_> {
    pub(super) fn len(&self) -> usize {
        self.ops.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    fn clear(&mut self) {
        self.ops.clear();
        self.constants.clear();
        self.functions.clear();
        self.join_metadata.clear();
    }

    fn heap_bytes(&self) -> usize {
        use std::mem::size_of;
        self.ops.capacity() * size_of::<DeclarationUndoOp>()
            + self.constants.capacity() * size_of::<ConstBinding>()
            + self.functions.capacity() * size_of::<FuncDecl>()
            + self.join_metadata.capacity() * size_of::<join_selection::JoinMetadata>()
    }
}

pub(super) struct SolverSavepoint<'ctx, B> {
    pub(super) token: SolverTransaction,
    pub(super) operand_bound: Option<Box<finite_domain::OperandBound>>,
    pub(super) loop_slice: Option<Box<finite_domain::LoopSlice>>,
    pub(super) refutation_start: Option<usize>,
    arm_error_prefix: OnceCell<Arc<TraceHead<B>>>,
    arm_error_blocks: RefCell<error_snapshot::SnapshotBlocks<B>>,
    pub(super) events_len: usize,
    memo_mark: MemoMark,
    // 只表示不支持的操作；新层继承父层状态，普通断言不会置位。
    pub(super) invalid: bool,
    declaration_undo_len: usize,
    def_attrs: DefAttrs,
    cycles: i128,
    asserts_since_check: usize,
    floating_point_seen: bool,
    last_check_sat: bool,
    pub(super) knowledge: dedup::Knowledge,
    model: SavedModel<'ctx>,
    performance_info: PerformanceInfo,
    smt_stats: crate::timeout::SmtCallStats,
    path_account: Option<crate::executor::stats::path_account::Watermark>,
    condition_depth: usize,
    guard: Option<Exp<Sym>>,
    preserve_complement: bool,
    order_register_reads: bool,
    pub(super) logical_arms: logical_arm::LogicalArmSavepoint,
    pub(super) deferred: deferred_assertions::DeferredSavepoint,
}

fn restore_binding<T>(bindings: &mut HashMap<Sym, T>, sym: Sym, previous: Option<T>) {
    let replaced = match previous {
        Some(value) => bindings.insert(sym, value),
        None => bindings.remove(&sym),
    };
    assert!(replaced.is_some(), "撤销的声明必须存在");
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 仅显式探针读取：断言树节点与保存点表项，不建快照、不翻译表达式、不查询。
    pub(crate) fn probe_transaction_snapshot(&self) -> serde_json::Value {
        let mut count = 0;
        let mut prefix = Vec::new();
        for (index, event) in self.transaction_events.iter().map(Arc::as_ref).enumerate() {
            if let Event::Smt(Def::Assert(exp), _, location) = event {
                count += 1;
                if prefix.len() < 4096 {
                    prefix.push(serde_json::json!({"event_index":index,
                        "nodes":crate::executor::stats::memory_stats::exp_stats(exp).0,
                        "source":location}));
                }
            }
        }
        serde_json::json!({"savepoint_count":self.savepoints.len(),
            "native_condition_scopes":unsafe { Z3_solver_get_num_scopes(self.ctx.z3_ctx, self.z3_solver) },
            "saved_decl_entries":self.declaration_undo.constants.len(),
            "saved_function_entries":self.declaration_undo.functions.len(),
            "declaration_undo_entries":self.declaration_undo.len(),
            "saved_assert_counters":self.savepoints.iter().map(|s|s.asserts_since_check).sum::<usize>(),
            "buffered_event_count":self.transaction_events.len(),"buffered_assertion_count":count,
            "omitted_assertions":count-prefix.len(),"prefix_assertions":prefix})
    }

    fn lazy_condition_scopes(&self) -> bool {
        self.deferred_region_queries && crate::config::RegionOptions::current().lazy_z3_scope
    }

    pub fn transaction_depth(&self) -> usize {
        self.savepoints.len()
    }

    /// 在保存点内用同一 Context、同一断言集做只读增量查询。
    /// tactic solver 每次查询可能重新执行预处理；计数 DFS 需要复用查询间的学习结果。
    /// 现有构造接口不能临时切换后端，因此在此资源边界配对替换、恢复 solver。
    pub(crate) fn with_incremental_checks<T>(&mut self, query: impl FnOnce(&mut Self) -> T) -> T {
        assert!(self.transaction_depth() > 0, "增量查询必须位于保存点内");
        self.sync_arm_entry_z3();
        let original = self.z3_solver;
        let was_incremental = self.incremental_checks;
        self.incremental_checks = true;
        let model = self.stashed_model.take();
        let last_check_sat = self.last_check_sat;
        let asserts_since_check = self.asserts_since_check;
        let depth = self.transaction_depth();
        let events_len = self.transaction_events.len();
        unsafe {
            let incremental = Z3_mk_solver(self.ctx.z3_ctx);
            Z3_solver_inc_ref(self.ctx.z3_ctx, incremental);
            let assertions: Vec<_> = self.native_assertion_asts().collect();
            rewrite::narrow::assert_all(self.ctx, incremental, &assertions);
            self.z3_solver = incremental;
        }
        self.last_check_sat = false;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| query(self)));
        self.clear_stashed_model();
        unsafe { Z3_solver_dec_ref(self.ctx.z3_ctx, self.z3_solver) };
        self.z3_solver = original;
        self.incremental_checks = was_incremental;
        self.stashed_model = model;
        self.last_check_sat = last_check_sat;
        self.asserts_since_check = asserts_since_check;
        assert_eq!(self.transaction_depth(), depth, "增量查询不得遗留保存点");
        assert_eq!(self.transaction_events.len(), events_len, "增量查询不得修改执行迹");
        match result {
            Ok(value) => value,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }

    pub(super) fn current_loop_slice(&self) -> Option<(SolverTransaction, &finite_domain::LoopSlice)> {
        self.savepoints.iter().rev().find_map(|saved| saved.loop_slice.as_deref().map(|slice| (saved.token, slice)))
    }

    pub fn start_transaction(&mut self) -> SolverTransaction {
        self.start_transaction_with_guard(None)
    }

    /// 按发布顺序导入独立检查点的全部 SMT 事件。调用方在同一保存点内用返回的映射
    /// 重命名路径载荷，并在查询结束（包括中断）后回滚。枚举与新符号计数跨回滚保留。
    pub fn import_checkpoint(&mut self, point: &Checkpoint<B>) -> Result<SymRemap, ExecError> {
        assert!(!self.savepoints.is_empty(), "导入独立检查点需要活动事务");
        let mut remap = SymRemap { independent: true, ..Default::default() };
        let segments: Vec<_> = std::iter::successors(point.trace().as_ref(), |tr| tr.tail.as_ref().as_ref()).collect();
        for segment in segments.into_iter().rev() {
            for event in segment.head_events() {
                if crate::executor::program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                let Event::Smt(def, attrs, loc) = event else { continue };
                let mapped = match def {
                    Def::DefineEnum(name, size) if self.enums.enums.contains_key(name) => {
                        self.get_enum(*name, *size);
                        continue;
                    }
                    Def::DeclareConst(id, _) | Def::DeclareFun(id, ..) => {
                        remap.symbols.insert(*id, self.fresh());
                        remap.def(def)
                    }
                    Def::DefineConst(id, rhs) => {
                        // 右侧读取旧绑定。新编号使延迟翻译的早先断言仍指向发布时的值。
                        let rhs = remap.exp(rhs);
                        let target = self.fresh();
                        remap.symbols.insert(*id, target);
                        Def::DefineConst(target, rhs)
                    }
                    Def::DefineEnum(..) | Def::Assert(_) => remap.def(def),
                };
                self.add_event(Event::Smt(mapped, *attrs, *loc));
            }
        }
        Ok(remap)
    }

    pub(crate) fn start_local_first_arm(&mut self, condition: Sym) -> SolverTransaction {
        let proven = self.has_proven_complement(condition);
        let tx = self.start_transaction_with_guard(Some(Exp::Var(condition)));
        self.savepoints.last_mut().unwrap().preserve_complement = proven;
        tx
    }

    /// 创建可嵌套的分支臂保存点。None 表示无条件层；Some(g) 在结束本层时配对 pop。
    pub fn start_transaction_with_guard(&mut self, guard: Option<Exp<Sym>>) -> SolverTransaction {
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::EventBuffer,
        );
        let _ = &cost_scope;

        // 先翻译，非法符号不能留下半初始化的保存点或 Z3 scope。
        let choice_guard = guard.as_ref().and_then(|exp| self.choice_guard(exp));
        let condition = guard.as_ref().map(|exp| self.translate_exp(exp));
        let lazy = self.lazy_condition_scopes();
        let token = SolverTransaction {
            // 全局唯一编号也能拒绝已销毁求解器的旧句柄，且不引入裸指针的 Send/Sync 限制。
            id: NEXT_TRANSACTION_ID
                .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .expect("保存点编号溢出"),
            has_parent: !self.savepoints.is_empty(),
            head_len: self.trace.head.len(),
        };
        if !token.has_parent {
            assert!(self.transaction_events.is_empty(), "保存点栈与缓冲必须同时清空");
            assert!(self.transaction_event_guards.is_empty(), "事件及其条件必须同时清空");
            assert!(self.declaration_undo.is_empty(), "根保存点之间不得保留声明撤销记录");
            self.last_committed_transaction = None;
            self.committed_transaction_events = CommittedEvents::default();
        }
        if let Some(model) = self.stashed_model {
            unsafe { Z3_model_inc_ref(self.ctx.z3_ctx, model) };
        }
        // next_var 不回退：符号已经交给调用方，复用编号会让旧值错误引用新定义。
        // 枚举 sort 是 Context 的全局注册状态，不能撤销；其定义在回滚时仍须可重放。
        // z3_solver/ctx/symbol_namer 不变，迹在活动保存点期间不发布也不能建检查点。
        // 声明变更日志也记录已有 Sym 的旧绑定，支持嵌套提交后回滚外层。
        {
            let snapshot_scope = crate::executor::stats::region_cost::Scope::enter(
                crate::executor::stats::region_cost::Category::Savepoint,
            );
            let _ = &snapshot_scope;
            self.savepoints.push(SolverSavepoint {
                token,
                operand_bound: None,
                loop_slice: None,
                refutation_start: None,
                arm_error_prefix: OnceCell::new(),
                arm_error_blocks: RefCell::default(),
                events_len: self.transaction_events.len(),
                memo_mark: self.call_memo.mark(),
                invalid: self.transaction_invalid(),
                declaration_undo_len: self.declaration_undo.len(),
                def_attrs: self.def_attrs,
                cycles: self.cycles,
                asserts_since_check: self.asserts_since_check,
                floating_point_seen: self.floating_point_seen.get(),
                last_check_sat: self.last_check_sat,
                knowledge: self.knowledge,
                model: SavedModel { model: self.stashed_model, ctx: self.ctx },
                performance_info: self.performance_info.clone(),
                smt_stats: path_smt_stats(),
                path_account: crate::executor::stats::path_account::watermark(),
                condition_depth: self.transaction_conditions.len(),
                guard,
                preserve_complement: false,
                order_register_reads: false,
                logical_arms: self.logical_arms.savepoint(),
                deferred: self.deferred_assertions.as_ref().map(|state| state.savepoint()).unwrap_or_default(),
            });
        }
        if let Some(condition) = condition {
            let sat = self.guard_known_sat(self.savepoints.last().unwrap().guard.as_ref().unwrap());
            self.knowledge.change();
            self.knowledge.sat = sat;
            self.clear_stashed_model();
            self.last_check_sat = false;
            // 入口同步中断时，条件仍须能随保存点撤销。
            let scope = if lazy || !self.sync_arm_entry_z3() {
                Some(condition)
            } else {
                let native_scope = crate::executor::stats::region_cost::Scope::enter(
                    crate::executor::stats::region_cost::Category::NativeScope,
                );
                let _ = &native_scope;
                unsafe { Z3_solver_push(self.ctx.z3_ctx, self.z3_solver) };
                crate::executor::stats::region_cost::count(
                    crate::executor::stats::region_cost::Category::ReplayAssert,
                    1,
                    0,
                );
                self.assert_native(condition);
                None
            };
            self.transaction_choice_guards.push(choice_guard);
            self.transaction_condition_scopes.push(scope);
            self.push_transaction_condition(self.savepoints.last().unwrap().guard.clone().unwrap());
            if let Some(prefix) = &mut self.finite_prefix {
                prefix.push_guard(self.transaction_conditions.last().unwrap());
            }
        }
        token
    }

    pub(super) fn rewind_declarations(&mut self, len: usize) {
        let undo = &mut self.declaration_undo;
        while undo.len() > len {
            match undo.ops.pop().unwrap() {
                DeclarationUndoOp::RemoveConstant(sym) => self.decls.pop(sym),
                DeclarationUndoOp::RestoreConstant(sym) => {
                    *self.decls.get_mut(&sym).unwrap() = undo.constants.pop().unwrap();
                }
                DeclarationUndoOp::RemoveFunction(sym) => restore_binding(&mut self.func_decls, sym, None),
                DeclarationUndoOp::RestoreFunction(sym) => {
                    restore_binding(&mut self.func_decls, sym, Some(undo.functions.pop().unwrap()));
                }
                DeclarationUndoOp::RestoreJoinMetadata(sym) => {
                    self.decls.get_mut(&sym).unwrap().join = undo.join_metadata.pop().unwrap();
                }
                DeclarationUndoOp::ClearBitvector(sym) => {
                    assert!(self.sail_bitvectors.remove(&sym), "撤销的位向量标记必须存在");
                }
                DeclarationUndoOp::RemoveEnum(name) => {
                    self.enums.enums.remove(&name).unwrap().dec_refs(self.ctx.z3_ctx)
                }
            }
        }
    }

    pub fn rollback_transaction(&mut self, tx: SolverTransaction) {
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Release);
        let _ = &cost_scope;
        if crate::executor::stats::region_cost::enabled() {
            crate::executor::stats::region_cost::count(
                crate::executor::stats::region_cost::Category::Release,
                self.decls.len() + self.func_decls.len() + self.sail_bitvectors.len(),
                self.decls.heap_bytes(),
            );
        }

        let savepoint = self.savepoints.last().expect("没有可回滚的保存点");
        assert_eq!(savepoint.token, tx, "必须回滚当前求解器最内层的保存点");
        assert_eq!(
            self.transaction_conditions.len(),
            savepoint.condition_depth + usize::from(savepoint.guard.is_some()),
            "不能在尚未退出的臂条件内结束保存点"
        );
        assert_eq!(self.trace.head.len(), tx.head_len, "保存点期间不能改写已发布的迹");
        let mut savepoint = self.savepoints.pop().unwrap();
        if savepoint.guard.is_some() {
            if self.transaction_condition_scopes.pop().expect("条件作用域必须对齐").is_none() {
                self.sync_arm_entry_z3();
                unsafe {
                    let native_scope = crate::executor::stats::region_cost::Scope::enter(
                        crate::executor::stats::region_cost::Category::NativeScope,
                    );
                    let _ = &native_scope;
                    Z3_solver_pop(self.ctx.z3_ctx, self.z3_solver, 1)
                }
                self.native_assertions.pop().expect("原生作用域必须有臂条件断言");
            }
            self.pop_transaction_condition();
            self.transaction_choice_guards.pop().unwrap();
        }
        self.call_memo.rollback(savepoint.memo_mark);
        debug_assert_eq!(self.call_memo.active_depth(), self.transaction_conditions.len());
        self.clear_stashed_model();
        self.rewind_declarations(savepoint.declaration_undo_len);
        self.def_attrs = savepoint.def_attrs;
        self.cycles = savepoint.cycles;
        self.asserts_since_check = savepoint.asserts_since_check;
        self.floating_point_seen.set(savepoint.floating_point_seen);
        self.last_check_sat = savepoint.last_check_sat;
        self.knowledge = savepoint.knowledge;
        self.stashed_model = savepoint.model.model.take();
        self.performance_info = savepoint.performance_info;
        if let Some(state) = &mut self.deferred_assertions {
            state.rewind(savepoint.deferred);
        }
        self.rewind_deferred_prefix(savepoint.events_len, true);
        if let Some(saved) = savepoint.path_account {
            crate::executor::stats::path_account::rollback(saved);
        }
        restore_path_smt_stats(savepoint.smt_stats);
        if let Some(prefix) = &mut self.finite_prefix {
            prefix.guards_changed(self.transaction_conditions.len());
            prefix.remove_suffix(BUFFERED, &self.transaction_events, savepoint.events_len);
        }
        self.invalidate_error_snapshot(savepoint.events_len);
        if let Some(footprint) = &mut self.transaction_footprint {
            footprint.truncate(savepoint.events_len);
        }
        // 只保留本层的全局枚举定义；内层回滚也不能提前发布到迹。
        let enums: Vec<_> = self
            .transaction_events
            .drain(savepoint.events_len..)
            .zip(self.transaction_event_guards.drain(savepoint.events_len..))
            .filter(|(event, _)| matches!(event.as_ref(), Event::Smt(Def::DefineEnum(..), ..)))
            .collect();
        self.logical_arms.rewind(savepoint.logical_arms, savepoint.events_len);
        for (event, _) in enums {
            if let Some(footprint) = &mut self.transaction_footprint {
                footprint.push(&event);
            }
            // 枚举 sort 是 Context 全局状态，不属于已回滚的分支臂。
            self.logical_arms.record_global_event(&event);
            self.transaction_events.push(event);
            self.transaction_event_guards.push(None);
        }
        if self.savepoints.is_empty() {
            // 查询前缀只供活动区域复用；回滚后不能让辅助solver继续持有废弃AST。
            self.region_query = None;
            // 根回滚后只发布全局枚举定义，访存事件总数不变。
            self.trace.head.extend(self.transaction_events.drain(..).map(Arc::unwrap_or_clone));
            if let Some(footprint) = &mut self.transaction_footprint {
                footprint.clear();
            }
            self.transaction_event_guards.clear();
            self.logical_arms.clear();
        }
        self.rebase_deferred_assertions(savepoint.events_len);
    }

    pub fn transaction_invalid(&self) -> bool {
        self.savepoints.iter().any(|savepoint| savepoint.invalid)
    }

    /// 继续片段仍位于入口时，当前求解器与失败指令前的前提等价。
    pub(crate) fn at_retry_fragment_entry(&self, guard: &Exp<Sym>, instruction: Option<SolverTransaction>) -> bool {
        let frames = match (instruction, self.savepoints.split_last()) {
            (None, Some(_)) => self.savepoints.as_slice(),
            (Some(token), Some((saved, parents))) if saved.token == token && saved.guard.is_none() => parents,
            _ => return false,
        };
        frames.last().is_some_and(|fragment| {
            fragment.guard.as_ref() == Some(guard)
                && self.transaction_conditions.len() == fragment.condition_depth + 1
                && !self.transaction_invalid()
                // 具体化数据可新增纯定义。新断言或事件意味着不能使用当前求解器代替指令前状态。
                && self.transaction_events[fragment.events_len..]
                    .iter()
                    .all(|event| matches!(event.as_ref(), Event::Smt(Def::DeclareConst(..) | Def::DefineConst(..), ..)))
        })
    }

    /// 臂条件只在推演期间生效；正常返回、Err 返回及 panic 展开均配对 pop。
    pub(crate) fn with_transaction_condition<T>(&mut self, condition: &Exp<Sym>, f: impl FnOnce(&mut Self) -> T) -> T {
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Guard);
        let _ = &cost_scope;
        assert!(!self.savepoints.is_empty(), "推测臂条件必须位于事务中");
        let deferred_ast =
            (self.lazy_condition_scopes() || !self.sync_arm_entry_z3()).then(|| self.translate_exp(condition));
        let native = deferred_ast.is_none();
        let saved = self.knowledge;
        // 暂时加入的臂条件不能使用调用者见证；纯定义范围退出后可归还它。
        // SavedModel接管同一引用，不复制模型；断言或改绑均会改变constraints版本。
        let mut caller_model = SavedModel { model: self.stashed_model.take(), ctx: self.ctx };
        let caller_last_check_sat = self.last_check_sat;
        let sat = self.guard_known_sat(condition);
        self.knowledge.change();
        self.knowledge.sat = sat;
        self.clear_stashed_model();
        self.last_check_sat = false;
        if native {
            unsafe {
                let native_scope = crate::executor::stats::region_cost::Scope::enter(
                    crate::executor::stats::region_cost::Category::NativeScope,
                );
                let _ = &native_scope;
                Z3_solver_push(self.ctx.z3_ctx, self.z3_solver)
            }
        }
        self.transaction_choice_guards.push(self.choice_guard(condition));
        self.transaction_condition_scopes.push(deferred_ast);
        self.push_transaction_condition(condition.clone());
        if let Some(prefix) = &mut self.finite_prefix {
            prefix.push_guard(condition);
        }
        let depth = self.transaction_depth();
        let events_len = self.transaction_events.len();
        let native_len = self.native_assertions.len();
        // 翻译条件也可能 panic，必须一并纳入清理范围。
        drop(cost_scope);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if native {
                self.z3_assert(condition);
            }
            f(self)
        }));
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Guard);
        let _ = &cost_scope;
        let balanced = self.transaction_depth() == depth;
        // panic 或遗漏结束内层保存点时，先在所属臂条件内撤销它们，避免恢复带已退出条件的模型。
        while self.transaction_depth() > depth {
            let token = self.savepoints.last().unwrap().token;
            self.rollback_transaction(token);
        }
        // 兼容旧执行器在同一个事务中依次推演两个臂：仅包装本次臂新增的事件，
        // 另一臂的查询因而只看到带条件的约束，定义则像以前一样跨 pop 保留。
        let unchanged = self.knowledge.constraints == saved.constraints;
        self.knowledge.sat = unchanged && (self.knowledge.sat || saved.sat);
        self.knowledge.change();
        if self.transaction_condition_scopes.pop().expect("条件作用域必须对齐").is_none() {
            self.sync_arm_entry_z3();
            unsafe {
                let native_scope = crate::executor::stats::region_cost::Scope::enter(
                    crate::executor::stats::region_cost::Category::NativeScope,
                );
                let _ = &native_scope;
                Z3_solver_pop(self.ctx.z3_ctx, self.z3_solver, 1)
            }
            self.native_assertions.truncate(native_len);
        }
        self.pop_transaction_condition();
        self.transaction_choice_guards.pop().unwrap();
        self.guard_transaction_events(events_len, Cow::Borrowed(condition));
        self.clear_stashed_model();
        self.last_check_sat = false;
        if unchanged && balanced && result.is_ok() {
            self.stashed_model = caller_model.model.take();
            self.last_check_sat = caller_last_check_sat && self.has_stashed_model();
        }
        match result {
            Ok(value) => {
                assert!(balanced, "退出臂条件前必须结束其内层保存点");
                value
            }
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }

    fn preserved_complement(&self, savepoint: &SolverSavepoint<'ctx, B>) -> Option<(Sym, bool)> {
        if !savepoint.preserve_complement || self.region_queries_deferred() {
            return None;
        }
        let Some(Exp::Var(condition)) = savepoint.guard else { unreachable!("本地首臂必须有正文字守卫") };
        let rebindings = self.declaration_undo.ops[savepoint.declaration_undo_len..].iter().any(|entry| {
            matches!(entry, DeclarationUndoOp::RestoreConstant(_) | DeclarationUndoOp::RestoreFunction(_))
        });
        (!rebindings).then_some((condition, false))
    }

    pub fn commit_transaction(&mut self) {
        self.finish_transaction(false);
    }

    fn finish_transaction(&mut self, split_groups: bool) {
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::EventBuffer,
        );
        let _ = &cost_scope;
        let savepoint = self.savepoints.last().expect("没有可提交的保存点");
        assert!(!self.transaction_invalid(), "不能提交失效的保存点");
        assert_eq!(
            self.transaction_conditions.len(),
            savepoint.condition_depth + usize::from(savepoint.guard.is_some()),
            "不能在尚未退出的臂条件内结束保存点"
        );
        assert_eq!(self.trace.head.len(), savepoint.token.head_len, "保存点期间不能改写已发布的迹");
        // !c 使正文中所有 c → A 成立。缩写等式直接提交到父层，保守地跳过它们。
        let complement = self.preserved_complement(savepoint).filter(|_| {
            !self.transaction_events[savepoint.events_len..]
                .iter()
                .any(|event| matches!(event.as_ref(), Event::Smt(Def::Assert(_), attrs, _) if attrs.is_abbreviation()))
        });
        let savepoint = self.savepoints.pop().unwrap();
        let unchanged = self.knowledge.constraints == savepoint.knowledge.constraints;
        self.knowledge.sat = unchanged && (self.knowledge.sat || savepoint.knowledge.sat);
        self.knowledge.change();
        if let Some(guard) = savepoint.guard {
            if self.transaction_condition_scopes.pop().expect("条件作用域必须对齐").is_none() {
                self.sync_arm_entry_z3();
                unsafe {
                    let native_scope = crate::executor::stats::region_cost::Scope::enter(
                        crate::executor::stats::region_cost::Category::NativeScope,
                    );
                    let _ = &native_scope;
                    Z3_solver_pop(self.ctx.z3_ctx, self.z3_solver, 1)
                }
                self.native_assertions.pop().expect("原生作用域必须有臂条件断言");
            }
            self.pop_transaction_condition();
            self.transaction_choice_guards.pop().unwrap();
            self.guard_transaction_events(savepoint.events_len, Cow::Owned(guard));
            // 已缓存的模型满足全部前提、活动臂条件与缓冲断言。
            // 撤去 g 并把 c 改为 g→c 只会弱化约束，同一见证仍然有效。
        }
        if self.savepoints.is_empty() {
            self.declaration_undo.clear();
            // 最外层已提交，辅助solver的旧scope与学习状态不再属于活动区域。
            // 主solver和其模型各自持有引用；释放辅助资源不改变已提交约束。
            self.region_query = None;
            if let Some(prefix) = &mut self.finite_prefix {
                prefix.remove_suffix(BUFFERED, &self.transaction_events, 0);
            }
            if self.logical_arms.has_register_reads() {
                let (mut reads, _) = self.project_register_reads(None, None);
                let mut owners = self.logical_arms.group_events(None).enumerate();
                self.transaction_events.retain(|_| {
                    let (index, (_, _, read)) = owners.next().unwrap();
                    read.is_none() || reads.contains_key(&index)
                });
                let mut owners = self.logical_arms.group_events(None).enumerate();
                self.transaction_event_guards.retain_mut(|guard| {
                    let (index, (_, _, read)) = owners.next().unwrap();
                    if let Some(condition) = reads.remove(&index) {
                        *guard = condition;
                        true
                    } else {
                        read.is_none()
                    }
                });
            }
            if savepoint.order_register_reads {
                order_register_reads(&mut self.transaction_events, &mut self.transaction_event_guards, 0);
            }
            // 定义已在符号表中跨 pop 保留；只把缓冲的断言重放到 Z3。
            // 内层不写 Z3，由父层再次包装，所以得到 g1→(g2→c)。
            // 断言计数和性能记录在入缓冲时已更新，重放不再次记账。
            let mut events = std::mem::take(&mut self.transaction_events);
            // 这些断言已经参与模型查询；新增 assert 本身会清除旧模型。
            // 提交只发布缓冲内容，不凭空恢复没有验证过的见证。
            let mut memory_events = 0;
            let assertions: Vec<_> = events
                .iter()
                .filter_map(|event| match event.as_ref() {
                    Event::Smt(Def::Assert(exp), ..) => Some((self.assertion_ast(exp, true), guarded_assertion(exp))),
                    event => {
                        memory_events += usize::from(event.is_memory_read_or_write());
                        None
                    }
                })
                .collect();
            if !assertions.is_empty() {
                self.sync_arm_entry_z3();
                for ast in self.compact_transaction_assertions(assertions) {
                    self.publish_assertion(ast);
                }
            }
            let start = self.trace.head.len();
            let guards = std::mem::take(&mut self.transaction_event_guards);
            assert_eq!(guards.len(), events.len());
            if split_groups {
                // 汇合组各自持有可见事件。保留完整提交视图，但不把它发布到随后要共用的入口迹。
                let detached = error_snapshot::SnapshotBlocks::freeze_all(&events);
                self.committed_transaction_events = CommittedEvents { guards, detached, ..CommittedEvents::default() };
                self.trace.checkpoint(self.next_var);
                self.last_committed_transaction = None;
                events.clear();
            } else {
                self.trace
                    .record_event_guards(start, guards.iter().map(Option::as_ref).zip(events.iter().map(Arc::as_ref)));
                self.trace.head.extend(events.drain(..).map(Arc::unwrap_or_clone));
                self.trace.memory_events += memory_events;
                self.committed_transaction_events = CommittedEvents { start, guards, ..CommittedEvents::default() };
                self.index_published_suffix(start);
                self.last_committed_transaction = Some((savepoint.token, self.trace.head.len()));
            }
            self.transaction_events = events;
            if let Some(footprint) = &mut self.transaction_footprint {
                footprint.clear();
            }
            self.logical_arms.clear();
            self.rebase_deferred_assertions(0);
            self.call_memo.commit_outermost();
        }
        self.knowledge.literal = complement;
        // 内层提交保留定义、带条件事件与统计；父层回滚仍可完整撤销。
    }

    /// 内层各组保留逻辑臂身份，供父层继续执行和回滚。发布独立迹需要关闭全部保存点。
    pub(crate) fn commit_region_groups(
        &mut self,
        arms: &[LogicalArm],
        stats: &crate::executor::stats::ExecutionStats,
    ) -> Option<Vec<RegionGroupEffects<B>>> {
        let savepoint = self.savepoints.last().expect("交付汇合组必须位于保存点内");
        if savepoint.token.has_parent {
            self.commit_transaction();
            return None;
        }
        assert!(!savepoint.order_register_reads && savepoint.guard.is_none(), "组迹从无条件区域入口分离");
        let groups = arms.iter().map(|arm| self.project_logical_arm(*arm, stats)).collect();
        self.finish_transaction(true);
        Some(groups)
    }

    fn project_logical_arm(
        &self,
        arm: LogicalArm,
        stats: &crate::executor::stats::ExecutionStats,
    ) -> RegionGroupEffects<B> {
        let mut scan = stats.measure_merge_scan(crate::executor::stats::merge_scan::Kind::GroupTrace);
        use error_snapshot::BLOCK;
        let root = self.savepoints.first().expect("投影必须处于区域事务中");
        let mut cycles = root.cycles;
        let len = self.transaction_events.len();
        assert_eq!(len, self.transaction_event_guards.len());
        let mut masks = vec![0u64; len.div_ceil(BLOCK)];
        let mut guards = Vec::with_capacity(len);
        let (mut reads, inspected) = self.project_register_reads(Some(arm), None);
        scan.items = inspected + len;
        let owners = self.logical_arms.group_owners(Some(arm));
        assert_eq!(owners.len(), len);
        for (index, (selected, owner)) in owners.enumerate() {
            cycles += i128::from(selected && owner.cycle);
            let guard = if owner.register_read.is_some() {
                let Some(condition) = reads.remove(&index) else { continue };
                condition
            } else if selected || owner.is_smt() {
                self.transaction_event_guards[index].clone()
            } else {
                continue;
            };
            masks[index / BLOCK] |= 1 << (index % BLOCK);
            guards.push(guard);
        }
        assert!(reads.is_empty());
        let projected = root.arm_error_blocks.borrow_mut().project(&self.transaction_events, &masks);
        RegionGroupEffects { projected, guards, cycles, prefix_depth: self.trace.checkpoints + 1 }
    }

    pub(crate) fn add_region_register_read(&mut self, event: Event<B>, occurrence: usize) {
        self.add_event(event);
        self.logical_arms.mark_register_read(occurrence);
    }

    pub(crate) fn replay_region_register_read(&mut self, event: Event<B>, guard: Option<Exp<Sym>>, occurrence: usize) {
        self.add_event_with_guard(event, guard);
        self.logical_arms.mark_register_read(occurrence);
    }

    /// 将已 alpha 重命名的远端臂事件加入当前保存点。
    ///
    /// 后缀携带纯 SMTLIB 和执行迹数据，断言已应用远端臂的守卫。当前保存点提交时
    /// 再应用本地守卫，事件仍由它的父保存点管理。
    #[cfg(test)]
    pub(crate) fn import_arm_suffix(&mut self, arm: LogicalArm, suffix: impl IntoIterator<Item = ArmSuffixEvent<B>>) {
        assert!(!self.savepoints.is_empty() && !self.transaction_invalid(), "远端臂需要有效的保存点");
        let mut next_var = self.next_var;
        self.with_logical_arm(arm, |solver| {
            for item in suffix {
                let event = item.event.as_ref();
                assert_eq!(item.cycle, matches!(event, Event::Cycle), "周期标记必须与事件对齐");
                assert!(
                    item.register_read_occurrence.is_none() || matches!(event, Event::ReadReg(..)),
                    "读取投影必须与 ReadReg 对齐"
                );
                if item.cycle {
                    solver.cycles += 1;
                }
                if let Some(symbol) = event.defines() {
                    next_var = next_var.max(symbol.id.checked_add(1).expect("远端符号编号溢出"));
                }
                solver.add_buffered_event(item.event);
                *solver.transaction_event_guards.last_mut().expect("导入事件必须进入事务缓冲") = item.guard;
                if let Some(occurrence) = item.register_read_occurrence {
                    solver.logical_arms.mark_register_read(occurrence);
                }
                if item.cycle {
                    solver.logical_arms.mark_cycle(&solver.transaction_events);
                }
            }
        });
        self.next_var = next_var;
    }

    /// 导出当前保存点内一个逻辑臂可见的纯数据后缀及读取投影元数据。
    #[cfg(test)]
    pub(crate) fn export_arm_suffix(&self, arm: LogicalArm) -> Option<Vec<ArmSuffixEvent<B>>> {
        let start = self.savepoints.last().expect("远端臂导出必须位于保存点内").events_len;
        self.transaction_events[start..]
            .iter()
            .zip(&self.transaction_event_guards[start..])
            .zip(self.logical_arms.group_events(Some(arm)).skip(start))
            .map(|((event, guard), (selected, cycle, read))| {
                // 死臂也可能定义存活义务引用的符号。未选中的非 SMT 事件需要原来的投影位置。
                (selected || matches!(event.as_ref(), Event::Smt(..))).then(|| ArmSuffixEvent {
                    guard: guard.clone(),
                    event: event.clone(),
                    register_read_occurrence: read.map(|value| value.get() - 1),
                    cycle,
                })
            })
            .collect()
    }

    /// 同值同序号的读取可共用位置，前提是该位置已有守卫依赖，且经过的事件在守卫下不可见。
    pub(super) fn project_register_reads(
        &self,
        arm: Option<LogicalArm>,
        memo_start: Option<usize>,
    ) -> (HashMap<usize, Option<Arc<EventGuard>>>, usize) {
        let mut reads = RegisterReadCandidates::new();
        let mut projected = HashMap::<usize, Option<Arc<EventGuard>>>::new();
        let mut timeline = BTreeSet::new();
        let mut definitions: HashMap<_, _, ahash::RandomState> = HashMap::default();
        for (index, ((event, guard), (selected, owner))) in self
            .transaction_events
            .iter()
            .map(Arc::as_ref)
            .zip(&self.transaction_event_guards)
            .zip(self.logical_arms.group_owners(arm))
            .enumerate()
            .skip(memo_start.unwrap_or(0))
        {
            if memo_start.is_some() && crate::executor::program_control::stopping() {
                break;
            }
            let Some(occurrence) = owner.register_read else {
                // 首次读取前的定义对所有候选位置都可见。
                if !reads.is_empty() && owner.is_smt() {
                    if let Some(symbol) = event.defines() {
                        definitions.insert(symbol, index);
                    }
                }
                if selected && owner.has_trace_guard() {
                    timeline.insert(index);
                }
                continue;
            };
            // 调用备忘录的候选位置来自本次调用的可见读取。
            if memo_start.is_some() && !selected {
                continue;
            }
            let entry = RegisterReadSelection::at(&mut reads, event, occurrence, index);
            if !selected {
                continue;
            }
            let earlier = entry.selected.unwrap_or(entry.first);
            let guard = guard.as_ref();
            // 析取后的守卫在较早位置使用，必须已经声明其常量和函数。
            let guard_available = earlier == index
                || guard.is_none_or(|guard| {
                    guard.support().all(|symbol| definitions.get(&symbol).is_none_or(|position| *position < earlier))
                });
            let can_share = guard_available
                && timeline.range((Excluded(earlier), Unbounded)).rev().all(|previous| {
                    if memo_start.is_some() && crate::executor::program_control::stopping() {
                        return false;
                    }
                    let other = projected.get(previous).unwrap_or(&self.transaction_event_guards[*previous]).as_ref();
                    match (guard, other) {
                        (Some(guard), Some(other)) => {
                            self.structural_bool(&Exp::And(
                                Box::new(guard.expression().clone()),
                                Box::new(other.expression().clone()),
                            )) == Some(false)
                        }
                        _ => false,
                    }
                });
            let position = if can_share { earlier } else { index };
            projected
                .entry(position)
                .and_modify(|condition| union_event_guard(condition, guard))
                .or_insert_with(|| guard.cloned());
            timeline.insert(position);
            entry.selected = Some(position);
        }
        (projected, self.transaction_events.len() - memo_start.unwrap_or(0))
    }

    /// 在排除正常域之前，冻结当前臂的前缀和完整到达条件。
    pub(super) fn invalidate_error_snapshot(&mut self, start: usize) {
        if let Some(root) = self.savepoints.first_mut() {
            root.arm_error_blocks.get_mut().truncate(start);
        }
    }

    /// 在排除正常域之前，冻结当前臂的前缀和完整到达条件。
    pub(crate) fn arm_error_snapshot(&self, arm: LogicalArm) -> (Checkpoint<B>, Vec<(usize, Arc<EventGuard>)>) {
        self.freeze_arm_error(arm, None)
    }

    pub(crate) fn freeze_arm_error(
        &self,
        arm: LogicalArm,
        read_occurrences: Option<&mut Vec<Option<usize>>>,
    ) -> (Checkpoint<B>, Vec<(usize, Arc<EventGuard>)>) {
        let (mut point, guards) = self.freeze_arm_error_trace(arm, read_occurrences);
        point.witnesses = self.witness_pool();
        (point, guards)
    }

    pub(super) fn freeze_arm_error_trace(
        &self,
        arm: LogicalArm,
        mut read_occurrences: Option<&mut Vec<Option<usize>>>,
    ) -> (Checkpoint<B>, Vec<(usize, Arc<EventGuard>)>) {
        use error_snapshot::BLOCK;

        assert_eq!(self.current_logical_arm(), Some(arm));
        let root = self.savepoints.first().expect("错误叶必须处于根保存点内");
        let prefix = root.arm_error_prefix.get_or_init(|| {
            Arc::new(TraceHead {
                replay_cache: OnceLock::new(),
                events: self.trace.head.clone(),
                event_guards: self.trace.event_guards.clone(),
                memory_events: self.trace.unsealed_head_memory_events(),
                memory_events_before_arm: self.trace.memory_events_count(),
            })
        });
        let len = self.transaction_events.len();
        let owners = self.logical_arms.group_owners(Some(arm));
        assert_eq!(owners.len(), len);
        assert_eq!(self.transaction_event_guards.len(), len);
        let mut selected = vec![0u64; len.div_ceil(BLOCK)];
        let mut candidates = RegisterReadCandidates::new();
        let mut last_effect = None;
        let mut event_guards = Vec::new();
        let mut guards = Vec::new();
        let mut cycles = root.cycles;
        let mut memory_index = prefix.memory_events_before_arm;
        for (index, (visible, owner)) in owners.enumerate() {
            if owner.is_smt() {
                selected[index / BLOCK] |= 1 << (index % BLOCK);
                continue;
            }
            let position = if let Some(occurrence) = owner.register_read {
                let entry =
                    RegisterReadSelection::at(&mut candidates, &self.transaction_events[index], occurrence, index);
                if !visible {
                    continue;
                }
                let earlier = entry.selected.unwrap_or(entry.first);
                // 同值的读取可越过 SMT 定义。较早槽位严格晚于上一个已选效果，
                // 本次守卫为空或与原守卫相同时，重放也无需更晚的定义。
                let can_share = last_effect.is_none_or(|last| last < earlier)
                    && self.transaction_event_guards[index].as_ref().is_none_or(|guard| {
                        self.transaction_event_guards[earlier]
                            .as_ref()
                            .is_some_and(|other| Arc::ptr_eq(guard, other) || guard.expression() == other.expression())
                    });
                let position = if can_share { earlier } else { index };
                entry.selected = Some(position);
                position
            } else if visible {
                index
            } else {
                continue;
            };
            last_effect = Some(position);
            selected[position / BLOCK] |= 1 << (position % BLOCK);
            cycles += i128::from(owner.cycle);
            if owner.is_register_read() {
                if let Some(reads) = read_occurrences.as_deref_mut() {
                    reads.push(owner.register_read.map(|n| n.get() - 1));
                }
            }
            let memory = owner.is_memory_read_or_write();
            // 复用槽位时沿用本臂读取的守卫。访存与读取序号均按已选效果的顺序交付。
            if let Some(guard) = self.transaction_event_guards[index].as_ref().filter(|_| owner.has_trace_guard()) {
                if memory {
                    guards.push((memory_index, guard.clone()));
                }
                event_guards.push((position, guard.clone()));
            }
            memory_index += usize::from(memory);
        }

        // 守卫槽位严格递增，完整位图字只需计数一次。
        let mut word = 0;
        let mut preceding = 0;
        for (index, _) in &mut event_guards {
            let next_word = *index / BLOCK;
            preceding += selected[word..next_word].iter().map(|bits| bits.count_ones() as usize).sum::<usize>();
            word = next_word;
            let lower = (1u64 << (*index % BLOCK)) - 1;
            *index = preceding + (selected[word] & lower).count_ones() as usize;
        }
        let projected = root.arm_error_blocks.borrow_mut().project(&self.transaction_events, &selected);
        let memory_events =
            prefix.memory_events_before_arm + projected.as_ref().map_or(0, |segment| segment.memory_events);
        let mut trace = Trace {
            checkpoints: self.trace.checkpoints,
            head: Vec::with_capacity(self.transaction_conditions.len()),
            event_guards,
            sealed_head: None,
            head_prefix: Some(prefix.clone()),
            projected,
            tail: self.trace.tail.clone(),
            memory_events,
        };
        trace.head.extend(
            self.transaction_conditions
                .iter()
                .cloned()
                .map(|guard| Event::Smt(Def::Assert(guard), DefAttrs::default(), SourceLoc::unknown())),
        );
        let mut point = trace.checkpoint(self.next_var);
        point.cycles = cycles;
        (point, guards)
    }

    /// 各组共用事务前的迹和已提交 SMT 约束，分别发布组内非 SMT 事件。
    pub(crate) fn select_region_group(&mut self, effects: RegionGroupEffects<B>) {
        assert!(self.savepoints.is_empty(), "切换已发布的组迹需要关闭全部保存点");
        self.clear_call_memo();
        self.remove_published_suffix(0);
        self.trace.event_guards.clear();
        self.trace.memory_events -= self.trace.unsealed_head_memory_events();
        self.trace.head.clear();
        // 组迹单独封存，随后新事件仍从空的可写头开始。切组时保留入口属性改写。
        let mut shared = 0;
        if self.trace.checkpoints != effects.prefix_depth {
            assert_eq!(self.trace.checkpoints, effects.prefix_depth + 1, "汇合组必须共用同一入口");
            let previous = self.trace.tail.as_ref().as_ref().unwrap();
            if let Some(prefix) = &mut self.finite_prefix {
                // 只复用事件身份和位置均相同的连续前缀。位向量标记改写会把投影移入独立头部。
                assert!(previous.head_prefix.is_none());
                if let (Some(old), Some(new)) = (&previous.projected, &effects.projected) {
                    shared = error_snapshot::Segment::common_prefix(old, new);
                }
                let suffix: Vec<_> =
                    previous.projected.iter().flat_map(|s| s.iter_from(shared)).chain(previous.head_slice()).collect();
                if !suffix.is_empty() {
                    prefix.remove_events(previous.checkpoints, shared, &suffix);
                }
            }
            self.trace.set_tail(previous.tail.clone());
            self.trace.checkpoints -= 1;
        }
        let RegionGroupEffects { projected, guards, cycles, .. } = effects;
        assert_eq!(projected.as_ref().map_or(0, |s| s.len), guards.len());
        self.trace
            .record_event_guards(0, guards.iter().map(Option::as_ref).zip(projected.iter().flat_map(|s| s.iter())));
        self.trace.set_projected(projected.clone());
        if let Some(prefix) = &mut self.finite_prefix {
            let trace = finite_domain::TraceEvents::new(&self.trace);
            for (offset, event) in projected.iter().flat_map(|s| s.iter_from(shared)).enumerate() {
                prefix.push(self.trace.checkpoints, shared + offset, event, &trace, &[], None);
            }
        }
        self.trace.checkpoint(self.next_var);
        self.committed_transaction_events =
            CommittedEvents { guards, detached: projected, ..CommittedEvents::default() };
        self.cycles = cycles;
    }

    pub(crate) fn region_group_checkpoint(&self) -> Checkpoint<B> {
        assert!(self.savepoints.is_empty(), "普通任务检查点需要关闭全部保存点");
        // 选组已封存投影。只有发布寄存器等操作追加事件后才需要再封存可写头。
        if self.trace.head.is_empty() {
            assert!(
                self.trace.projected.is_none() && self.trace.head_prefix.is_none() && self.trace.sealed_head.is_none()
            );
            return Checkpoint {
                num: self.trace.checkpoints,
                trace: self.trace.tail.clone(),
                next_var: self.next_var,
                cycles: self.cycles,
                witnesses: self.witness_pool(),
            };
        }
        let mut point = self.trace.clone().checkpoint(self.next_var);
        point.cycles = self.cycles;
        point.witnesses = self.witness_pool();
        point
    }

    /// 提交已判死的臂：撤销本层全部状态，仅向父层加入 g→false。
    /// None 的死臂意味着当前父路径不可满足；调用方负责证明死亡，Unknown 不能当作 Unsat。
    pub fn commit_dead_transaction(&mut self) {
        assert!(!self.transaction_invalid(), "不能提交失效的保存点");
        let savepoint = self.savepoints.last().expect("没有可提交的保存点");
        let token = savepoint.token;
        let guard = savepoint.guard.clone();
        let complement = if token.has_parent
            && self
                .deferred_assertions
                .as_ref()
                .is_some_and(|deferred| deferred.arm.obligations.len() > savepoint.deferred.obligations_len)
        {
            // 正常出口死亡不排除先前断言的反例。保留受守卫的 SMT 定义和义务，撤去死臂效果。
            let start = savepoint.events_len;
            self.commit_transaction();
            self.discard_dead_transaction_effects(start);
            self.knowledge.literal
        } else {
            let complement = self.preserved_complement(savepoint);
            self.rollback_transaction(token);
            complement
        };
        let constraint = match &guard {
            Some(g) => Exp::Not(Box::new(g.clone())),
            None => Exp::Bool(false),
        };
        self.assert(constraint);
        // 正文字首臂回滚后，父层只多出已证明可满足的 !c。
        self.knowledge.literal = complement;
        if self.savepoints.is_empty() {
            let start = token.head_len;
            let mut guards = vec![None; self.trace.head.len() - start];
            *guards.last_mut().unwrap() = guard.map(EventGuard::new);
            self.committed_transaction_events = CommittedEvents { start, guards, ..CommittedEvents::default() };
            self.last_committed_transaction = Some((token, self.trace.head.len()));
        } else {
            *self.transaction_event_guards.last_mut().unwrap() = guard.map(EventGuard::new);
        }
    }

    /// 检查当前保存点新增的可见事件。事件分类与执行迹使用同一契约。
    pub(crate) fn transaction_has_visible_events(&self) -> bool {
        let start = self.savepoints.last().expect("检查事件需要活动保存点").events_len;
        self.transaction_events[start..].iter().any(|event| event.has_trace_guard())
    }

    /// 最近一次最外层提交的带条件事件，用于收集合并记录。新根事务或普通检查点发布后清空。
    pub fn committed_transaction_events(&self) -> &[(Option<Exp<Sym>>, Event<B>)] {
        self.committed_transaction_events.owned.get_or_init(|| {
            self.committed_events(|_| true).map(|(guard, event)| (guard.cloned(), event.clone())).collect()
        })
    }

    pub(crate) fn committed_events(
        &self,
        select: impl Fn(&Event<B>) -> bool + Copy,
    ) -> impl Iterator<Item = (Option<&Exp<Sym>>, &Event<B>)> {
        let committed = &self.committed_transaction_events;
        let owned = committed.owned.get();
        let head = owned.is_none().then(|| {
            self.trace.head[committed.range()]
                .iter()
                .chain(committed.detached.iter().flat_map(|segment| segment.iter()))
        });
        committed
            .guards
            .iter()
            .map(Option::as_deref)
            .zip(head.into_iter().flatten())
            .filter(move |(_, event)| select(event))
            .map(|(guard, event)| (guard.map(EventGuard::expression), event))
            .chain(
                owned
                    .into_iter()
                    .flatten()
                    .filter(move |(_, event)| select(event))
                    .map(|(guard, event)| (guard.as_ref(), event)),
            )
    }

    /// 轨迹需要原地改写时，保留提交时的记录供已有消费者读取。
    pub(super) fn detach_committed_events(&mut self) {
        let committed = &mut self.committed_transaction_events;
        if committed.detached.is_none() && !committed.guards.is_empty() {
            if committed.owned.get().is_some() {
                committed.guards = Vec::new();
            } else {
                let events: Vec<_> = self.trace.head[committed.range()].iter().cloned().map(Arc::new).collect();
                committed.detached = error_snapshot::SnapshotBlocks::freeze_all(&events);
            }
        }
        committed.start = 0;
    }

    fn guard_transaction_events(&mut self, start: usize, guard: Cow<'_, Exp<Sym>>) {
        self.invalidate_error_snapshot(start);
        self.rewind_deferred_prefix(start, false);
        if let Some(prefix) = &mut self.finite_prefix {
            prefix.guarded_suffix(start, self.transaction_conditions.len());
        }
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Guard);
        let _ = &cost_scope;
        if crate::executor::stats::region_cost::enabled() {
            let diagnostic = crate::executor::stats::region_cost::Scope::enter(
                crate::executor::stats::region_cost::Category::Diagnostics,
            );
            let g = crate::executor::stats::memory_stats::exp_stats(&guard).0;
            let mut nodes = g * (self.transaction_events.len() - start);
            for event in &self.transaction_events[start..] {
                if let Event::Smt(Def::Assert(exp), ..) = event.as_ref() {
                    nodes += g + crate::executor::stats::memory_stats::exp_stats(exp).0;
                }
            }
            crate::executor::stats::region_cost::count(
                crate::executor::stats::region_cost::Category::Guard,
                nodes,
                nodes * std::mem::size_of::<Exp<Sym>>(),
            );
            drop(diagnostic);
        }

        assert_eq!(self.transaction_events.len(), self.transaction_event_guards.len(), "事件条件必须对齐");
        // Or 和 Not 各增加一个节点，旧断言的节点数已记录。
        let wrapper_nodes = self.transaction_footprint.as_ref().map_or(0, |_| guard.subexpressions().count() + 2);
        // 相邻事件若原来共享守卫，新的一层合取也只构造一次。
        let mut previous: Option<(Arc<EventGuard>, Arc<EventGuard>)> = None;
        let layer = (start < self.transaction_events.len()).then(|| EventGuard::new(guard.into_owned()));
        for (offset, (event, condition)) in
            self.transaction_events[start..].iter_mut().zip(&mut self.transaction_event_guards[start..]).enumerate()
        {
            let layer = layer.as_ref().unwrap();
            // 新符号的定义可跨臂共享，且它的输入已先发布为声明或定义。
            if matches!(event.as_ref(), Event::Smt(Def::Assert(_), attrs, _) if !attrs.is_abbreviation()) {
                let Event::Smt(Def::Assert(exp), ..) = Arc::make_mut(event) else { unreachable!() };
                let inner = std::mem::replace(exp, Exp::Bool(false));
                *exp = Exp::Or(Box::new(Exp::Not(Box::new(layer.layer().clone()))), Box::new(inner));
                if let Some(footprint) = &mut self.transaction_footprint {
                    footprint.wrap_assertion(start + offset, wrapper_nodes);
                }
            }
            let Some(inner) = condition.take() else {
                previous = None;
                *condition = Some(layer.clone());
                continue;
            };
            if let Some((last, combined)) = &previous {
                if Arc::ptr_eq(last, &inner) {
                    *condition = Some(combined.clone());
                    continue;
                }
            }
            let combined = EventGuard::and(layer.clone(), inner.clone());
            *condition = Some(combined.clone());
            previous = Some((inner, combined));
        }
        if let Some(prefix) = &mut self.finite_prefix {
            prefix.index_wrapped_bounds(start, &self.trace, &self.transaction_events);
        }
    }

    /// 同步入口断言，收集正文缓冲和活动臂条件，并让 AST 存活到 Z3 检查返回。
    pub(super) fn transaction_assertions(&self) -> Vec<Ast<'ctx>> {
        self.transaction_assertions_where(|_, _| true)
    }

    fn transaction_assertions_where(&self, include: impl Fn(usize, DefAttrs) -> bool) -> Vec<Ast<'ctx>> {
        self.sync_arm_entry_z3();
        let cost_scope = crate::executor::stats::region_cost::Scope::enter(
            crate::executor::stats::region_cost::Category::ReplayAssert,
        );
        let _ = &cost_scope;
        let timer = WorkTimer::start(WorkKind::BufferTranslate);
        assert_eq!(self.transaction_conditions.len(), self.transaction_condition_scopes.len(), "条件作用域必须对齐");
        let replay = self.replay_mode != ReplayMode::None || self.ctx.has_unbounded_rewriting();
        let buffered = self.transaction_events.iter().enumerate().filter_map(|(index, event)| match event.as_ref() {
            Event::Smt(Def::Assert(exp), attrs, _) if include(index, *attrs) => {
                Some((self.translate_exp_with_replay(exp, replay), guarded_assertion(exp)))
            }
            _ => None,
        });
        let mut assertions = self.compact_transaction_assertions(buffered.collect());
        assertions.extend(self.transaction_condition_scopes.iter().flatten().cloned());
        drop(timer);
        assertions
    }

    /// 只压缩交给求解器的断言。缓冲事件仍按原顺序供执行迹、投影和错误叶读取。
    fn compact_transaction_assertions(&self, mut assertions: Vec<(Ast<'ctx>, bool)>) -> Vec<Ast<'ctx>> {
        if assertions.is_empty() {
            return Vec::new();
        }
        let ctx = self.ctx.z3_ctx;
        let truth = Ast::mk_bool(self.ctx, true);
        // 已发布约束始终有效。原生臂条件会被撤销，不能覆盖稳定前缀中的断言。
        let stable_len = self.native_assertions.len() - self.native_arm_guards().len();
        let published: ahash::AHashSet<_> = self
            .arm_entry_z3
            .installed_assertions()
            .chain(self.native_assertions[..stable_len].iter().map(|ast| ast.z3_ast))
            .collect();
        let mut seen = ahash::AHashSet::with_capacity(assertions.len());
        let mut remove = vec![false; assertions.len()];
        let mut groups = ahash::AHashMap::<Z3_ast, (usize, Vec<Z3_ast>)>::new();
        for (index, (assertion, guarded)) in assertions.iter().enumerate() {
            let ast = assertion.z3_ast;
            if ast == truth.z3_ast || published.contains(&ast) || !seen.insert(ast) {
                remove[index] = true;
                continue;
            }
            if !guarded {
                continue;
            }
            // 化简可能改变外层形状。只分解仍为二元析取的断言。
            let Some((negative, body)) = (unsafe {
                rewrite::application(ctx, ast)
                    .filter(|(app, kind)| *kind == decl_kind::OR && Z3_get_app_num_args(ctx, *app) == 2)
                    .map(|(app, _)| (Z3_get_app_arg(ctx, app, 0), Z3_get_app_arg(ctx, app, 1)))
            }) else {
                continue;
            };
            if body == truth.z3_ast || published.contains(&body) || seen.contains(&body) {
                remove[index] = true;
                continue;
            }
            let (first, bodies) = groups.entry(negative).or_insert_with(|| (index, Vec::new()));
            bodies.push(body);
            remove[index] = index != *first;
        }

        // 构造期间所有原始断言都须存活，组内暂借其子 AST 的句柄。
        let replacements: Vec<_> = groups
            .into_iter()
            .filter(|(_, (_, bodies))| bodies.len() > 1)
            .map(|(negative, (index, bodies))| unsafe {
                let conjunction = witness_shadow::owned_ast(
                    self.ctx,
                    Z3_mk_and(ctx, bodies.len().try_into().unwrap(), bodies.as_ptr()),
                );
                let disjunction = Z3_mk_or(ctx, 2, [negative, conjunction.z3_ast].as_ptr());
                (index, witness_shadow::owned_ast(self.ctx, disjunction))
            })
            .collect();
        for (index, ast) in replacements {
            assertions[index].0 = ast;
        }
        assertions.into_iter().zip(remove).filter_map(|((ast, _), remove)| (!remove).then_some(ast)).collect()
    }

    /// 出口已经证实不可满足。只移除本区域新增的 Sail 断言，检查其余出口约束能否成立。
    pub(crate) fn sail_assertions_exhaust_region(
        &self,
        tx: SolverTransaction,
        slices: &[LoopExitSlice<'ctx>],
        info: SourceLoc,
    ) -> bool {
        let savepoint = self.savepoints.last().expect("出口认证必须位于区域事务中");
        assert_eq!(savepoint.token, tx, "出口认证必须对应当前区域事务");
        let start = savepoint.events_len;
        if !self.transaction_events[start..]
            .iter()
            .any(|event| matches!(event.as_ref(), Event::Smt(Def::Assert(_), attrs, _) if attrs.is_sail_assertion()))
        {
            return false;
        }
        let _scope = crate::executor::stats::region_progress::QueryScope::enter("region_exit_without_sail_assertions");
        let mut pending = self.transaction_assertions_where(|index, attrs| index < start || !attrs.is_sail_assertion());
        if !slices.is_empty() {
            let reach = slices
                .iter()
                .filter_map(|slice| slice.reach.as_ref().map(|reach| (slice, reach)))
                .fold(Ast::mk_bool(self.ctx, false), |domain, (slice, reach)| {
                    domain.mk_or(&slice.guard.mk_and(&self.translate_exp(reach)))
                });
            pending.push(reach);
        }
        let assumptions: Vec<_> = pending.iter().map(|ast| ast.z3_ast).collect();
        let Ok(query) = self.independent_query(&assumptions) else { return false };
        // 见证只适用于放宽后的公式，不能进入原执行求解器的模型缓存。
        matches!(timeout_Z3_solver_check(self.ctx.z3_ctx, query.z3_solver, &[], info), Ok(Z3_L_TRUE))
    }

    /// 内层整理请求无副作用：只追加事件，不修改父层偏移，也不提前跨臂移动读取。
    /// 最外层提交前的请求延迟到发布时执行；内层调用方在最外层另行请求整理。
    /// 同时保留旧执行器在提交后补发合并寄存器事件、再调用此方法的契约。
    #[cfg(test)]
    pub(crate) fn order_transaction_register_reads(&mut self, tx: SolverTransaction) {
        if tx.has_parent {
            return;
        }
        if let Some(savepoint) = self.savepoints.first_mut() {
            assert_eq!(savepoint.token, tx, "只能重排当前最外层保存点");
            savepoint.order_register_reads = true;
            return;
        }
        let (committed, published_end) = self.last_committed_transaction.expect("只能重排本求解器最近提交的事务");
        assert_eq!(committed, tx, "只能重排本求解器最近提交的最外层事务");
        self.detach_committed_events();
        // 旧执行器显式调用此整理口，用补发的合并读取替换两臂的原始读写，
        // 随后再补发合并写入。commit 出口本身始终发布全部缓冲事件。
        // 只清理本次提交区间的寄存器事件，保留其他事件和真正重复的合并读取。
        self.remove_published_suffix(tx.head_len);
        let start = tx.head_len;
        let mut removed = 0;
        let mut previous_guards = self
            .trace
            .event_guards
            .split_off(self.trace.event_guards.partition_point(|(index, _)| *index < start))
            .into_iter()
            .peekable();
        let published: Vec<_> = self
            .trace
            .head
            .drain(start..published_end)
            .enumerate()
            .filter_map(|(offset, event)| {
                let index = start + offset;
                let guard = if previous_guards.peek().is_some_and(|(position, _)| *position == index) {
                    previous_guards.next()
                } else {
                    None
                };
                if matches!(event, Event::ReadReg(..) | Event::WriteReg(..)) {
                    removed += 1;
                    None
                } else {
                    if let Some((_, guard)) = guard {
                        self.trace.event_guards.push((index - removed, guard));
                    }
                    Some(event)
                }
            })
            .collect();
        self.trace.event_guards.extend(previous_guards.map(|(index, guard)| (index - removed, guard)));
        // 上面的筛选只移除了寄存器事件，访存事件总数不变。
        self.trace.head.splice(start..start, published);
        self.last_committed_transaction = None;
        // 发布后的兼容整理不修改发布时快照；主迹的新增合并事件没有臂条件。
        let mut guards = vec![None; self.trace.head.len()];
        order_register_reads(&mut self.trace.head, &mut guards, tx.head_len);
        self.index_published_suffix(tx.head_len);
    }

    fn remove_published_suffix(&mut self, start: usize) {
        if let Some(prefix) = &mut self.finite_prefix {
            prefix.remove_suffix(self.trace.checkpoints, &self.trace.head, start);
        }
    }

    fn index_published_suffix(&mut self, start: usize) {
        if let Some(prefix) = &mut self.finite_prefix {
            let trace = finite_domain::TraceEvents::new(&self.trace);
            for (offset, event) in self.trace.head.iter().enumerate().skip(start) {
                prefix.push(self.trace.checkpoints, offset, event, &trace, &[], None);
            }
        }
    }
}

fn guarded_assertion(exp: &Exp<Sym>) -> bool {
    matches!(exp, Exp::Or(left, _) if matches!(left.as_ref(), Exp::Not(_)))
}

fn union_event_guard(condition: &mut Option<Arc<EventGuard>>, guard: Option<&Arc<EventGuard>>) {
    *condition = match (condition.take(), guard) {
        (Some(left), Some(right)) if Arc::ptr_eq(&left, right) => Some(left),
        (Some(left), Some(right)) => {
            let left_exp = left.expression();
            let right_exp = right.expression();
            if left_exp == right_exp {
                Some(left)
            } else {
                Some(EventGuard::new(Exp::Or(Box::new(left_exp.clone()), Box::new(right_exp.clone()))))
            }
        }
        _ => None,
    };
}

fn order_register_reads<B: BV>(
    events: &mut Vec<impl Borrow<Event<B>>>,
    guards: &mut Vec<Option<Arc<EventGuard>>>,
    start: usize,
) {
    // 非 SMT 事件是顺序屏障。读取只能越过 SMT 定义，并且必须位于所用符号定义之后。
    let mut position = start;
    for index in start..events.len() {
        if let Event::ReadReg(_, _, value) = events[index].borrow() {
            let mut symbols = value.symbolic_variables();
            if let Some(guard) = &guards[index] {
                // 带条件读取也使用 guard 的符号，不能越过其声明或定义。
                guard.collect_variables(&mut symbols);
            }
            let base = position;
            for (offset, definition) in events[base..index].iter().enumerate() {
                if let Event::Smt(Def::DeclareConst(sym, _) | Def::DefineConst(sym, _), _, _) = definition.borrow() {
                    if symbols.contains(sym) {
                        position = base + offset + 1;
                    }
                }
            }
            let event = events.remove(index);
            let guard = guards.remove(index);
            events.insert(position, event);
            guards.insert(position, guard);
            position += 1;
        } else if !matches!(events[index].borrow(), Event::Smt(..)) {
            position = index + 1;
        }
    }
}

impl<B: BV> Solver<'_, B> {
    /// 各层真实 capacity 的 payload 估算；模型只数引用，不访问 Z3 opaque 对象。
    pub fn memory_stats(&self) -> crate::executor::stats::memory_stats::SolverMemory {
        self.memory_stats_with_seen(&mut HashSet::new())
    }

    pub(crate) fn memory_stats_with_seen(
        &self,
        seen: &mut HashSet<usize>,
    ) -> crate::executor::stats::memory_stats::SolverMemory {
        use crate::executor::stats::memory_stats::{event_heap_bytes, exp_heap_bytes, map_bytes, SolverMemory};
        use std::mem::{size_of, size_of_val};
        let mut layers = vec![serde_json::json!({
            "layer": 0,
            "decls_capacity": self.decls.capacity(),
            "sail_bitvectors_capacity": self.sail_bitvectors.capacity(),
            "func_decls_capacity": self.func_decls.capacity(),
        })];
        let mut bytes = size_of_val(self)
            + self.decls.heap_bytes()
            + self.sail_bitvectors.capacity() * size_of::<Sym>()
            + map_bytes::<Sym, FuncDecl>(self.func_decls.capacity());
        let mut models = usize::from(self.stashed_model.is_some());
        bytes += self.savepoints.capacity() * size_of::<SolverSavepoint<B>>() + self.declaration_undo.heap_bytes();
        for (index, point) in self.savepoints.iter().enumerate() {
            let end =
                self.savepoints.get(index + 1).map_or(self.declaration_undo.len(), |child| child.declaration_undo_len);
            layers.push(serde_json::json!({"layer":index+1,"declaration_undo_entries":end-point.declaration_undo_len}));
            bytes += point.guard.as_ref().map_or(0, exp_heap_bytes);
            models += usize::from(point.model.model.is_some());
        }
        let buffered_events_bytes = self.transaction_events.capacity() * size_of::<Arc<Event<B>>>()
            + self.transaction_events.iter().map(|event| error_snapshot::event_allocation_bytes(event)).sum::<usize>();
        let event_guard_bytes = self.transaction_event_guards.capacity() * size_of::<Option<Arc<EventGuard>>>()
            + self.transaction_event_guards.iter().flatten().map(|guard| guard.heap_bytes(seen)).sum::<usize>();
        bytes += buffered_events_bytes
            + event_guard_bytes
            + self.logical_arms.heap_bytes()
            + self.finite_prefix.as_ref().map_or(0, finite_domain::PrefixIndex::heap_bytes)
            + self.committed_transaction_events.guards.capacity() * size_of::<Option<Arc<EventGuard>>>()
            + self
                .committed_transaction_events
                .guards
                .iter()
                .flatten()
                .map(|guard| guard.heap_bytes(seen))
                .sum::<usize>()
            + self
                .committed_transaction_events
                .detached
                .as_ref()
                .map_or(0, |events| error_snapshot::Segment::estimated_bytes(events, seen))
            + self.committed_transaction_events.owned.get().map_or(0, |events| {
                events.capacity() * size_of::<(Option<Exp<Sym>>, Event<B>)>()
                    + events
                        .iter()
                        .map(|(guard, event)| guard.as_ref().map_or(0, exp_heap_bytes) + event_heap_bytes(event))
                        .sum::<usize>()
            })
            + self.transaction_condition_scopes.capacity() * size_of::<Option<Ast>>()
            + self.transaction_choice_guards.capacity() * size_of::<Option<Ast>>()
            + self.transaction_conditions.capacity() * size_of::<Exp<Sym>>()
            + self.transaction_conditions.iter().map(exp_heap_bytes).sum::<usize>();
        SolverMemory {
            bytes,
            layers,
            model_caches: models,
            buffered_events_bytes,
            event_guard_bytes,
            buffered_event_count: self.transaction_events.len(),
        }
    }
}
