//! 区域断言按执行顺序先验证后假设；不使用自身、后续断言或正常退出域。
use super::*;
use std::collections::btree_map::Entry;
use std::collections::BTreeMap;

#[cfg(test)]
thread_local! {
    static TEST_RETAINED_OBLIGATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_OBLIGATION_PROOFS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_MANDATORY_QUERY_COUNT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static TEST_CERTIFICATION_SEEDS: RefCell<Option<Vec<Option<u32>>>> = const { RefCell::new(None) };
}

#[cfg(test)]
pub(super) fn count_test_obligation_proof() {
    TEST_OBLIGATION_PROOFS.set(TEST_OBLIGATION_PROOFS.get() + 1);
}

#[cfg(test)]
pub(crate) fn reset_test_mandatory_query_count() {
    TEST_MANDATORY_QUERY_COUNT.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn test_mandatory_query_count() -> u64 {
    TEST_MANDATORY_QUERY_COUNT.with(std::cell::Cell::get)
}

pub(super) struct DeferredAssertions<B> {
    entry: Checkpoint<B>,
    event_start: usize,
    prefix: DeferredPrefix,
    pub(super) arm: DeferredArmAssertions,
    undo: Vec<DeferredUndo>,
    verification_seconds: f64,
    verification_result: Option<String>,
}

#[derive(Default)]
pub(super) struct DeferredSavepoint {
    pub(super) obligations_len: usize,
    input_facts_len: usize,
    undo_len: usize,
    first_blocked: Option<SourceLoc>,
}

enum DeferredUndo {
    ExitConstraint(Sym),
    Blocked(&'static str, Option<usize>),
}

impl<B> DeferredAssertions<B> {
    pub(super) fn savepoint(&self) -> DeferredSavepoint {
        DeferredSavepoint {
            obligations_len: self.arm.obligations.len(),
            input_facts_len: self.arm.input_facts.len(),
            undo_len: self.undo.len(),
            first_blocked: self.arm.first_blocked,
        }
    }

    pub(super) fn rewind(&mut self, saved: DeferredSavepoint) {
        self.arm.obligations.truncate(saved.obligations_len);
        self.arm.input_facts.truncate(saved.input_facts_len);
        self.arm.first_blocked = saved.first_blocked;
        let marker_count = self.arm.exit_constraints.len();
        while self.undo.len() > saved.undo_len {
            match self.undo.pop().unwrap() {
                DeferredUndo::ExitConstraint(marker) => {
                    assert!(self.arm.exit_constraints.remove(&marker), "只撤销首次插入的出口标记");
                }
                DeferredUndo::Blocked(purpose, Some(previous)) => {
                    self.arm.blocked.insert(purpose, previous);
                }
                DeferredUndo::Blocked(purpose, None) => {
                    self.arm.blocked.remove(purpose);
                }
            }
        }
        if self.arm.exit_constraints.len() != marker_count {
            self.rescan_prefix();
        }
    }

    fn mark_exit(&mut self, marker: Sym) {
        if self.arm.exit_constraints.insert(marker) {
            self.undo.push(DeferredUndo::ExitConstraint(marker));
        }
    }

    fn add_blocked(&mut self, purpose: &'static str, count: usize) {
        let previous = match self.arm.blocked.entry(purpose) {
            Entry::Occupied(mut entry) => {
                let old = *entry.get();
                *entry.get_mut() += count;
                Some(old)
            }
            Entry::Vacant(entry) => {
                entry.insert(count);
                None
            }
        };
        self.undo.push(DeferredUndo::Blocked(purpose, previous));
    }

    fn rescan_prefix(&mut self) {
        self.prefix.steps.clear();
        self.prefix.scanned = self.event_start;
        self.prefix.exit_constraints_len = self.arm.exit_constraints.len();
    }
}

struct DeferredPrefix {
    scanned: usize,
    loop_slice: Option<SolverTransaction>,
    anchor_event: Option<usize>,
    exit_constraints_len: usize,
    steps: Vec<PrefixStep>,
}

struct PrefixStep {
    first_assertion: usize,
    last_assertion: usize,
    definition_event: usize,
    sym: Sym,
}

impl DeferredPrefix {
    fn new(event_start: usize) -> Self {
        Self { scanned: event_start, loop_slice: None, anchor_event: None, exit_constraints_len: 0, steps: Vec::new() }
    }
}

/// 只携带当前臂在执行顺序中已冻结的数据。认证入口和 Z3 状态属于最外层 A。
#[derive(Default)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) struct DeferredArmAssertions {
    pub(super) obligations: Vec<DeferredObligation>,
    pub(super) input_facts: Vec<Exp<Sym>>,
    prefix_anchor: Option<Sym>,
    exit_constraints: HashSet<Sym>,
    blocked: BTreeMap<&'static str, usize>,
    first_blocked: Option<SourceLoc>,
}

#[derive(Clone)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(super) struct DeferredObligation {
    prefix: Sym,
    bad: Sym,
}

const OBLIGATIONS_PER_QUERY: usize = 512;
const OBLIGATION_PROOF_MAX_REPLAY_EVENTS: usize = 128 * 1024;
const NATIVE_GROUP_WIDTH: usize = 16;

fn obligation_and_pair<'ctx>(term: &Ast<'ctx>) -> Option<[Ast<'ctx>; 2]> {
    term.rewrite_kind(DeclKind::AND).then(|| term.rewrite_args())?.try_into().ok()
}

// 前提从锚点向左折叠。仅提取组内每项共同引用的合取子链，
// 将每项自己的后缀仍与本项的到达守卫和违例相合取。
fn shared_obligation_prefix<'ctx>(roots: &[Ast<'ctx>], indices: &[usize]) -> Option<(Ast<'ctx>, Vec<Ast<'ctx>>)> {
    let mut uses = HashMap::<_, usize>::new();
    let mut histories = Vec::with_capacity(indices.len());
    for &index in indices {
        let [mut prefix, reach] = obligation_and_pair(&roots[index])?;
        let mut history = Vec::new();
        while let Some([earlier, fact]) = obligation_and_pair(&prefix) {
            *uses.entry(prefix.z3_ast).or_default() += 1;
            history.push((prefix, fact));
            prefix = earlier;
        }
        histories.push((history, reach));
    }
    let (common, _) = histories[0].0.iter().find(|(prefix, _)| uses[&prefix.z3_ast] == histories.len())?;
    let common = common.clone();
    let alternatives = histories
        .into_iter()
        .map(|(history, reach)| {
            history
                .into_iter()
                .take_while(|(prefix, _)| prefix.z3_ast != common.z3_ast)
                .fold(reach, |remaining, (_, fact)| remaining.mk_and(&fact))
        })
        .collect();
    Some((common, alternatives))
}

fn obligation_target<'ctx>(ctx: &'ctx Context, roots: &[Ast<'ctx>], indices: &[usize]) -> Ast<'ctx> {
    let factored =
        (2..=NATIVE_GROUP_WIDTH).contains(&indices.len()).then(|| shared_obligation_prefix(roots, indices)).flatten();
    let args: Vec<_> = match &factored {
        Some((_, alternatives)) => alternatives.iter().map(|alternative| alternative.z3_ast).collect(),
        None => indices.iter().map(|&index| roots[index].z3_ast).collect(),
    };
    let disjunction =
        unsafe { witness_shadow::owned_ast(ctx, Z3_mk_or(ctx.z3_ctx, args.len().try_into().unwrap(), args.as_ptr())) };
    match factored {
        Some((common, _)) => common.mk_and(&disjunction),
        None => disjunction,
    }
}

impl DeferredArmAssertions {
    pub(crate) fn remap_symbols(&mut self, remap: &SymRemap) {
        self.prefix_anchor = self.prefix_anchor.map(|sym| remap.get(sym));
        for item in &mut self.obligations {
            item.prefix = remap.get(item.prefix);
            item.bad = remap.get(item.bad);
        }
        for fact in &mut self.input_facts {
            *fact = remap.exp(fact);
        }
        self.exit_constraints = self.exit_constraints.drain().map(|sym| remap.get(sym)).collect();
    }
}

// 臂守卫从 true 左折叠，替换起点即可恢复串行顺序。
fn prepend_conjunction(exp: &mut Exp<Sym>, prefix: &Exp<Sym>) {
    let mut first = exp;
    while let Exp::And(left, _) = first {
        first = left;
    }
    assert_eq!(*first, Exp::Bool(true), "远端合取必须从 true 开始");
    *first = prefix.clone();
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(crate) fn take_arm_assertions(&mut self) -> Option<DeferredArmAssertions> {
        self.deferred_assertions.as_mut().map(|state| {
            state.prefix = DeferredPrefix::new(state.event_start);
            state.undo.clear();
            std::mem::take(&mut state.arm)
        })
    }

    /// B 从私有检查点执行。补齐 A 中排在 B 前面的断言和活动的祖先守卫，
    /// 保留每项义务和类型域事实在臂内的执行边界。
    #[cfg(test)]
    pub(crate) fn import_arm_assertions(
        &mut self,
        remote: Option<DeferredArmAssertions>,
        suffix: &mut [ArmSuffixEvent<B>],
    ) {
        self.import_suffix_assertions(remote, suffix.iter_mut().map(|item| &mut item.event), None);
    }

    pub(crate) fn import_suffix_assertions<'a>(
        &mut self,
        remote: Option<DeferredArmAssertions>,
        suffix: impl Iterator<Item = &'a mut Arc<Event<B>>>,
        slice_guard: Option<Exp<Sym>>,
    ) where
        B: 'a,
    {
        assert_eq!(self.deferred_assertions.is_some(), remote.is_some(), "两臂的延后查询模式必须一致");
        let Some(mut remote) = remote else { return };
        let ancestors = (!self.transaction_conditions.is_empty()).then(|| {
            self.transaction_conditions.iter().cloned().fold(Exp::Bool(true), |a, b| Exp::And(Box::new(a), Box::new(b)))
        });
        if !remote.obligations.is_empty() {
            let mut anchor = Some(remote.prefix_anchor.expect("远端义务必须引用前缀起点"));
            let mut bad: HashSet<_> =
                ancestors.iter().flat_map(|_| remote.obligations.iter().map(|item| item.bad)).collect();
            // worker 的每项反例已含整片入口守卫。沿用串行片的前缀投影，
            // 将互斥兄弟的历史排除在该片锚点之外。定义在临时保存点提交后继续有效。
            let prior = if let Some(guard) = slice_guard {
                self.start_transaction_with_guard(Some(guard));
                self.mark_loop_slice();
                let prior = self.preceding_prefix(SourceLoc::unknown(), true);
                self.commit_transaction();
                prior
            } else {
                self.preceding_prefix(SourceLoc::unknown(), false)
            };
            for item in suffix {
                let Event::Smt(Def::DefineConst(sym, _), ..) = item.as_ref() else { continue };
                let is_anchor = anchor == Some(*sym);
                if !is_anchor && !bad.remove(sym) {
                    continue;
                }
                // 只有这些定义需要补入本地前缀。错误叶继续持有改写前的事件。
                let Event::Smt(Def::DefineConst(_, exp), ..) = Arc::make_mut(item) else { unreachable!() };
                if is_anchor {
                    assert_eq!(*exp, Exp::Bool(true), "远端前缀起点必须从 true 开始");
                    *exp = Exp::Var(prior);
                    anchor = None;
                } else {
                    let Exp::And(_, rest) = exp else { unreachable!("义务反例必须包含前序断言") };
                    let Exp::And(guard, _) = rest.as_mut() else { unreachable!("义务反例必须包含守卫") };
                    prepend_conjunction(guard, ancestors.as_ref().unwrap());
                }
            }
            assert!(anchor.is_none() && bad.is_empty(), "前缀起点和反例定义必须随臂交付");
        }
        if let Some(ancestors) = &ancestors {
            for fact in &mut remote.input_facts {
                let Exp::Or(negated_guard, _) = fact else { unreachable!("类型域事实必须包含守卫") };
                let Exp::Not(guard) = negated_guard.as_mut() else {
                    unreachable!("类型域事实必须由守卫推出")
                };
                prepend_conjunction(guard, ancestors);
            }
        }
        let local = self.deferred_assertions.as_mut().unwrap();
        local.arm.obligations.extend(remote.obligations);
        local.arm.input_facts.extend(remote.input_facts);
        for marker in remote.exit_constraints {
            local.mark_exit(marker);
        }
        local.arm.first_blocked = local.arm.first_blocked.or(remote.first_blocked);
        for (purpose, count) in remote.blocked {
            local.add_blocked(purpose, count);
        }
    }

    pub(super) fn rewind_deferred_prefix(&mut self, start: usize, rollback: bool) {
        let Some(state) = &mut self.deferred_assertions else { return };
        let prefix = &mut state.prefix;
        prefix.scanned = prefix.scanned.min(start).max(state.event_start);
        while prefix
            .steps
            .last()
            .is_some_and(|step| step.last_assertion >= start || (rollback && step.definition_event >= start))
        {
            prefix.scanned = prefix.scanned.min(prefix.steps.pop().unwrap().first_assertion);
        }
        if rollback && prefix.anchor_event.is_some_and(|index| index >= start) {
            assert!(prefix.steps.is_empty(), "回滚前缀起点时不得留下后继定义");
            prefix.anchor_event = None;
            state.arm.prefix_anchor = None;
        }
    }

    pub(super) fn invalidate_deferred_prefix(&mut self) {
        if let Some(state) = &mut self.deferred_assertions {
            state.rescan_prefix();
        }
    }

    pub(super) fn compact_deferred_prefix(&mut self, removed: &[bool], start: usize) {
        let Some(state) = &mut self.deferred_assertions else { return };
        let prefix = &mut state.prefix;
        let removed: Vec<_> =
            removed.iter().enumerate().skip(start).filter_map(|(i, &drop)| drop.then_some(i)).collect();
        let offset = |index| index - removed.partition_point(|&i| i < index);
        state.event_start = offset(state.event_start);
        prefix.scanned = offset(prefix.scanned);
        prefix.anchor_event = prefix.anchor_event.map(offset);
        let first = prefix.steps.partition_point(|step| step.definition_event < start);
        for step in &mut prefix.steps[first..] {
            step.first_assertion = offset(step.first_assertion);
            step.last_assertion = offset(step.last_assertion);
            step.definition_event = offset(step.definition_event);
        }
    }

    pub(super) fn rebase_deferred_assertions(&mut self, start: usize) {
        let Some(state) = self.deferred_assertions.as_ref() else { return };
        if !self.savepoints.is_empty() && state.event_start <= start {
            return;
        }
        let entry = self.checkpoint_snapshot();
        let state = self.deferred_assertions.as_mut().unwrap();
        state.entry = entry;
        state.event_start = self.transaction_events.len();
        state.prefix = DeferredPrefix::new(state.event_start);
        state.arm.obligations.clear();
        state.arm.input_facts.clear();
        state.arm.exit_constraints.clear();
        state.arm.prefix_anchor = None;
        state.undo.clear();
    }

    /// 嵌套区域复用同一义务集合；作用域退出或panic时清理，不能泄漏到普通执行。
    pub fn with_deferred_region_queries<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let previous = self.deferred_region_queries;
        if !previous {
            assert!(self.deferred_assertions.is_none(), "上次区域的断言义务必须已清理");
            self.deferred_assertions = Some(DeferredAssertions {
                entry: self.checkpoint_snapshot(),
                event_start: self.transaction_events.len(),
                prefix: DeferredPrefix::new(self.transaction_events.len()),
                arm: DeferredArmAssertions::default(),
                undo: Vec::new(),
                verification_seconds: 0.0,
                verification_result: None,
            });
        }
        self.deferred_region_queries = true;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self)));
        self.deferred_region_queries = previous;
        if !previous {
            let state = self.deferred_assertions.take().expect("区域必须有义务上下文");
            static LOGGED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            if crate::executor::stats::region_progress::enabled()
                && (!state.arm.obligations.is_empty() || !state.arm.blocked.is_empty())
                && LOGGED.fetch_add(1, std::sync::atomic::Ordering::Relaxed) < 128
            {
                crate::log::json_detail("", || {
                    serde_json::json!({"kind":"region_deferred_exit",
                    "obligations":state.arm.obligations.len(),"blocked_queries":state.arm.blocked,
                    "first_blocked_source":state.arm.first_blocked,"verification_seconds":state.verification_seconds,
                    "verification_result":state.verification_result,
                    "attempt":crate::executor::stats::merge_diagnostics::root_attempt()})
                });
            }
        }
        match result {
            Ok(value) => value,
            Err(error) => std::panic::resume_unwind(error),
        }
    }

    /// 仅选中的区域指令可做必需查询，求解器条件和义务集合沿用活动前缀。
    pub(crate) fn with_region_resume_queries<R>(&mut self, run: impl FnOnce(&mut Self) -> R) -> R {
        let previous = self.ordinary_region_resume_queries;
        self.ordinary_region_resume_queries = !self.no_smt();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(self)));
        self.ordinary_region_resume_queries = previous;
        match result {
            Ok(value) => value,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }

    pub(crate) fn end_region_resume_queries(&mut self) {
        self.ordinary_region_resume_queries = false;
    }

    pub(crate) fn note_deferred_mandatory_query(
        &mut self,
        purpose: &'static str,
        info: SourceLoc,
        returns_unknown: bool,
    ) {
        #[cfg(test)]
        TEST_MANDATORY_QUERY_COUNT.with(|count| count.set(count.get() + u64::from(returns_unknown)));
        crate::executor::stats::merge_diagnostics::record_deferred_query(purpose, info, returns_unknown);
        let state = self.deferred_assertions.as_mut().expect("延迟查询必须属于活动区域");
        state.add_blocked(purpose, 1);
        state.arm.first_blocked.get_or_insert(info);
    }

    /// 范围与标签共用原到达域下的出口义务，未验证时不登记求解知识。
    pub fn defer_safety_check(
        &mut self,
        condition: &Exp<Sym>,
        enabled: bool,
        purpose: &'static str,
        info: SourceLoc,
    ) -> bool {
        if !self.deferred_region_queries || !enabled {
            return false;
        }
        self.note_deferred_mandatory_query(purpose, info, false);
        self.defer_assertion(condition.clone(), info);
        true
    }

    // 标签相等只需比较当前绑定。若标签是 ITE，活动守卫直接选中
    // 字面量臂时也可证明；冻结的作用域与当前守卫必须仍代表同一条件。
    fn guard_proves_tag(&self, condition: &Exp<Sym>) -> bool {
        let Exp::Eq(left, right) = condition else { return false };
        let (Exp::Var(tag), Exp::Bits64(label)) = (&**left, &**right) else { return false };
        let tag = self.decls[tag].current_ast();
        let label = Ast::mk_bv_u64(self.ctx, label.len(), label.lower_u64());
        if tag.z3_ast == label.z3_ast {
            return true;
        }
        let equal = tag.mk_eq(&label);
        let choice = tag.rewrite_kind(DeclKind::ITE).then(|| tag.rewrite_args());
        self.transaction_conditions.iter().zip(&self.transaction_condition_scopes).rev().any(|(guard, frozen)| {
            let Some(frozen) = frozen else { return false };
            let Some((sym, positive)) = dedup::literal(guard) else { return false };
            let current = self.decls[&sym].current_ast();
            let active = if positive { current } else { current.mk_not() };
            if active.z3_ast != frozen.z3_ast {
                return false;
            }
            active.z3_ast == equal.z3_ast
                || choice.as_ref().is_some_and(|args| {
                    (active.z3_ast == args[0].z3_ast && args[1].z3_ast == label.z3_ast)
                        || (active.z3_ast == args[0].mk_not().z3_ast && args[2].z3_ast == label.z3_ast)
                })
        })
    }

    pub(crate) fn defer_assertion(&mut self, condition: Exp<Sym>, info: SourceLoc) {
        assert!(self.deferred_region_queries && !self.savepoints.is_empty(), "义务必须在延迟区域事务中记录");
        if self.guard_proves_tag(&condition) {
            self.assert(condition);
            return;
        }
        let obligation = self.freeze_obligation(Exp::Not(Box::new(condition.clone())), info);
        self.deferred_assertions.as_mut().unwrap().arm.obligations.push(obligation);
        // 只供正常结果和后续义务使用；当前义务已在此之前冻结。
        self.assert(condition);
    }

    fn freeze_obligation(&mut self, violation: Exp<Sym>, info: SourceLoc) -> DeferredObligation {
        let guard = self
            .transaction_conditions
            .iter()
            .cloned()
            .fold(Exp::Bool(true), |a, b| Exp::And(Box::new(a), Box::new(b)));
        let prefix = self.preceding_prefix(info, true);
        let bad = self.define_deferred_const(
            Exp::And(Box::new(Exp::Var(prefix)), Box::new(Exp::And(Box::new(guard), Box::new(violation)))),
            info,
            false,
        );
        DeferredObligation { prefix, bad }
    }

    fn define_deferred_const(&mut self, exp: Exp<Sym>, info: SourceLoc, prefix: bool) -> Sym {
        let attrs = if prefix { self.def_attrs.deferred_prefix() } else { self.def_attrs };
        #[cfg(test)]
        let attrs = attrs.deferred_obligation();
        self.with_def_attrs(attrs, |solver| solver.define_const(exp, info))
    }

    fn append_prefix_block(&mut self, prior: Sym, conjuncts: &mut Vec<(usize, Exp<Sym>)>, info: SourceLoc) -> Sym {
        let first_assertion = conjuncts.first().expect("前缀块必须有断言").0;
        let last_assertion = conjuncts.last().unwrap().0;
        let conjunction = conjuncts
            .drain(..)
            .fold(Exp::Var(prior), |prefix, (_, assertion)| Exp::And(Box::new(prefix), Box::new(assertion)));
        let definition_event = self.transaction_events.len();
        let sym = self.define_deferred_const(conjunction, info, true);
        self.deferred_assertions.as_mut().unwrap().prefix.steps.push(PrefixStep {
            first_assertion,
            last_assertion,
            definition_event,
            sym,
        });
        sym
    }

    fn preceding_prefix(&mut self, info: SourceLoc, local_slice: bool) -> Sym {
        // 只取在本义务之前出现的断言；已提交的兄弟臂断言已带守卫。
        // 片内义务的反例已包含该片前提，包括从 worker 导入的循环片。
        let slice = self.current_loop_slice().filter(|_| local_slice).map(|(token, _)| token);
        let end = self.transaction_events.len();
        if self.deferred_assertions.as_ref().unwrap().arm.prefix_anchor.is_none() {
            let sym = self.define_deferred_const(Exp::Bool(true), info, true);
            let state = self.deferred_assertions.as_mut().unwrap();
            state.arm.prefix_anchor = Some(sym);
            state.prefix.anchor_event = Some(end);
        }
        let state = self.deferred_assertions.as_mut().unwrap();
        if state.prefix.exit_constraints_len != state.arm.exit_constraints.len() || state.prefix.loop_slice != slice {
            state.rescan_prefix();
            state.prefix.loop_slice = slice;
        }
        let prefix = &state.prefix;
        let mut sym = prefix.steps.last().map_or_else(|| state.arm.prefix_anchor.unwrap(), |step| step.sym);
        // 合取的原始顺序不变。每块共享一个绑定，保存点只记录这一块的源事件范围。
        const ASSERTIONS_PER_BLOCK: usize = 64;
        let mut conjuncts = Vec::new();
        for index in prefix.scanned..end {
            let Event::Smt(Def::Assert(exp), attrs, _) = self.transaction_events[index].as_ref() else { continue };
            // 缩写给新符号赋值，可跨臂共享。在认证检查点按引用重放它，
            // 避免无关的定义等式成为每条反例的路径前提。
            if attrs.is_abbreviation() {
                continue;
            }
            if slice.is_some() && self.assertion_excluded_by_loop_slice(exp) {
                continue;
            }
            let markers = &self.deferred_assertions.as_ref().unwrap().arm.exit_constraints;
            if !markers.is_empty()
                && exp.subexpressions().any(|part| matches!(part, Exp::Var(v) if markers.contains(v)))
            {
                continue;
            }
            conjuncts.push((index, exp.clone()));
            if conjuncts.len() == ASSERTIONS_PER_BLOCK {
                sym = self.append_prefix_block(sym, &mut conjuncts, info);
            }
        }
        if !conjuncts.is_empty() {
            sym = self.append_prefix_block(sym, &mut conjuncts, info);
        }
        // 本轮在末尾只追加定义，下轮从新事件起扫描。
        self.deferred_assertions.as_mut().unwrap().prefix.scanned = self.transaction_events.len();
        sym
    }

    /// 首次符号化/提升初始值的类型域事实，与假设断言成功分开。
    pub(crate) fn assert_region_input_fact(&mut self, exp: Exp<Sym>) {
        if self.deferred_region_queries {
            let guard = self
                .transaction_conditions
                .iter()
                .cloned()
                .fold(Exp::Bool(true), |a, b| Exp::And(Box::new(a), Box::new(b)));
            self.deferred_assertions
                .as_mut()
                .unwrap()
                .arm
                .input_facts
                .push(Exp::Or(Box::new(Exp::Not(Box::new(guard))), Box::new(exp.clone())));
        }
        self.assert(exp);
    }

    /// 正常出口域不能进入任何安全义务的前序前提。
    pub(crate) fn assert_region_exit(&mut self, exp: Exp<Sym>) {
        if self.deferred_region_queries {
            let marker = self.define_const(exp, SourceLoc::unknown());
            self.deferred_assertions.as_mut().unwrap().mark_exit(marker);
            self.assert(Exp::Var(marker));
        } else {
            self.assert(exp);
        }
    }

    pub(crate) fn region_definition_footprint(&self) -> serde_json::Value {
        let footprint = self.transaction_footprint.as_ref().expect("进度快照需要启用事务诊断");
        serde_json::json!({
            "definition_events": footprint.definitions,
            "definition_expression_nodes": footprint.definition_nodes,
            "assertion_expression_nodes": footprint.assertion_nodes,
            "obligations": self.deferred_assertions.as_ref().map_or(0, |s| s.arm.obligations.len()),
        })
    }

    /// 使用失败点的前缀认证错误，后续正常域的约束不参与检查。
    pub(crate) fn check_arm_error(
        &self,
        guard: Sym,
        point: &Checkpoint<B>,
        info: SourceLoc,
        queries: Option<&mut ArmErrorQueries<'_, B>>,
    ) -> Option<SmtResult> {
        if !self.validates_candidates() {
            return None;
        }
        let target = Exp::Var(guard);
        match queries {
            Some(queries) => Some(queries.check(point, &target, info)),
            None => Solver::from_checkpoint(self.ctx, point.clone()).check_candidate_sat_with(&target, info),
        }
    }

    // 同一切片重放一次。只用局部到达条件分组和反证，原生组始终使用
    // 各自完整的冻结根。一个组的约束不能成为另一个组的前提。
    fn check_obligation_groups(
        &mut self,
        obligations: &[DeferredObligation],
        prove_local_reach: bool,
        info: SourceLoc,
    ) -> SmtResult {
        if crate::executor::program_control::stopping() {
            return Error(SmtError::ProgramStopped);
        }
        let roots: Vec<_> = obligations.iter().map(|item| self.decls[&item.bad].current_ast()).collect();
        let mut groups = Vec::<(Option<Ast<'ctx>>, Vec<usize>)>::new();
        if prove_local_reach {
            let local_reach: Vec<_> =
                roots.iter().map(|root| obligation_and_pair(root).map(|[_, reach]| reach)).collect();
            let mut frequencies = HashMap::<_, usize>::new();
            let dependencies: Vec<_> = local_reach
                .iter()
                .map(|reach| {
                    let [guard, violation] = obligation_and_pair(reach.as_ref()?)?;
                    *frequencies.entry((false, guard.z3_ast)).or_default() += 1;
                    *frequencies.entry((true, violation.z3_ast)).or_default() += 1;
                    Some([guard, violation])
                })
                .collect();
            let mut group_indices = HashMap::new();
            let mut reach_terms = Vec::with_capacity(roots.len());
            for (index, (pair, reach)) in dependencies.into_iter().zip(local_reach).enumerate() {
                // 优先共享出现较多的守卫或违例，同频时按守卫分组。
                let (key, common, term) = if let Some([guard, violation]) = pair {
                    let guard_key = (false, guard.z3_ast);
                    let violation_key = (true, violation.z3_ast);
                    if frequencies[&guard_key] >= frequencies[&violation_key] {
                        (Some(guard_key), Some(guard), Some(violation))
                    } else {
                        (Some(violation_key), Some(violation), Some(guard))
                    }
                } else {
                    (None, None, reach)
                };
                reach_terms.push(term);
                let group = *group_indices.entry(key).or_insert_with(|| {
                    groups.push((common, Vec::new()));
                    groups.len() - 1
                });
                groups[group].1.push(index);
            }
            arm_error_proof::retain_reachable(self.ctx, &reach_terms, &mut groups);
        } else {
            groups.push((None, (0..roots.len()).collect()));
        }

        for (_, group) in &mut groups {
            let mut retained = 0;
            'obligation: for offset in 0..group.len() {
                let index = group[offset];
                let parts = obligation_and_pair(&roots[index]).and_then(|[prior, reach]| {
                    let [guard, violation] = obligation_and_pair(&reach)?;
                    violation
                        .rewrite_kind(DeclKind::NOT)
                        .then(|| (prior, guard, violation.rewrite_args().pop().unwrap()))
                });
                // 只沿 AND 展开。前提或守卫本身要求 wanted，才可删除 not(wanted)。
                if let Some((prior, guard, wanted)) = parts {
                    let mut pending = vec![prior, guard];
                    let mut seen = HashSet::new();
                    while let Some(term) = pending.pop() {
                        if term.z3_ast == wanted.z3_ast {
                            continue 'obligation;
                        }
                        if crate::executor::program_control::stopping() {
                            return Error(SmtError::ProgramStopped);
                        }
                        if seen.insert(term.z3_ast) && term.rewrite_kind(DeclKind::AND) {
                            pending.extend(term.rewrite_args());
                        }
                    }
                }
                group[retained] = index;
                retained += 1;
            }
            group.truncate(retained);
        }
        #[cfg(test)]
        TEST_RETAINED_OBLIGATIONS.set(groups.iter().map(|(_, group)| group.len()).sum());

        let mut order: Vec<_> = groups.into_iter().flat_map(|(_, group)| group).collect();
        // 相邻冻结点更可能沿用同一条前序合取子链。
        order.sort_unstable();
        // 短批次共用一次原生检查。至少能填满三组时才分摊宽前提的求解开销。
        // 大切片和含省略事实的完整重放沿用既有批次边界。
        let width = if prove_local_reach && order.len() >= 3 * NATIVE_GROUP_WIDTH {
            NATIVE_GROUP_WIDTH
        } else {
            OBLIGATIONS_PER_QUERY
        };
        let mut unresolved = None;
        for chunk in order.chunks(width) {
            let target = obligation_target(self.ctx, &roots, chunk);
            let bad = chunk
                .iter()
                .map(|&index| Exp::Var(obligations[index].bad))
                .fold(Exp::Bool(false), |a, b| Exp::Or(Box::new(a), Box::new(b)));
            let purpose = if order.len() > width {
                query::QueryPurpose::ExitObligationGroup
            } else {
                query::QueryPurpose::General
            };
            let result = self.check_sat_with_target(&bad, info, purpose, Some(target));
            match &result {
                Unsat => continue,
                Unproven(SmtError::ProgramStopped | SmtError::Z3Timeout(Z3Timeout::Interrupted(_))) => return result,
                Unproven(_) => (),
                Error(cause) if cause.z3_query_failure().is_some() && self.exploration_on_unknown().is_some() => (),
                Sat | Error(_) => return result,
            }
            // 后续组仍可能有真实反例。保留首个未决结果供整批返回。
            unresolved.get_or_insert(result);
        }
        unresolved.unwrap_or(Unsat)
    }

    pub fn check_deferred_assertions(&mut self, info: SourceLoc) -> Option<SmtResult> {
        self.check_deferred_assertions_from(0, info)
    }

    pub(crate) fn check_deferred_assertions_since_savepoint(&mut self, info: SourceLoc) -> Option<SmtResult> {
        let start = self.savepoints.last().expect("前缀认证必须在活动保存点内").deferred.obligations_len;
        self.check_deferred_assertions_from(start, info)
    }

    fn check_deferred_assertions_from(&mut self, start: usize, info: SourceLoc) -> Option<SmtResult> {
        if !self.validates_candidates() {
            return None;
        }
        let state = self.deferred_assertions.as_ref().expect("验证必须在活动义务作用域中");
        let obligations = &state.arm.obligations[start..];
        if obligations.is_empty() {
            return Some(Unsat);
        }
        let started = Instant::now();
        let (point, definition_nodes) = self.obligation_checkpoint(info);
        // 全部批次不可满足才接受正常出口，单一可满足批次已足以证明存在反例。
        let mut result = Unsat;
        for batch in obligations.chunks(OBLIGATIONS_PER_QUERY) {
            result = self.check_obligation_batch(&point, batch, definition_nodes, obligations.len() <= 8, info);
            if result != Unsat {
                break;
            }
        }
        let state = self.deferred_assertions.as_mut().unwrap();
        state.verification_seconds += started.elapsed().as_secs_f64();
        state.verification_result = Some(format!("{result:?}"));
        Some(result)
    }

    fn obligation_checkpoint(&self, info: SourceLoc) -> (Checkpoint<B>, usize) {
        let state = self.deferred_assertions.as_ref().expect("验证必须在活动义务作用域中");
        // 前序断言已经冻结到各自的bad定义中；此处仅重放定义和初始类型域。
        // 不再无条件加入所有正常结果断言，避免后续约束掩盖前面的错误。
        let events = &self.transaction_events[state.event_start..];
        let selected: Vec<_> = events
            .iter()
            .map(Arc::as_ref)
            .map(|event| matches!(event, Event::Smt(def, attrs, _) if !matches!(def, Def::Assert(_)) || attrs.is_abbreviation()))
            .collect();
        let projected = error_snapshot::SnapshotBlocks::default().project(events, &selected);
        let facts = state
            .arm
            .input_facts
            .iter()
            .cloned()
            .map(|fact| Event::Smt(Def::Assert(fact), DefAttrs::default(), info))
            .collect();
        let diagnostic = crate::executor::stats::region_progress::enabled();
        let definition_nodes: usize = if diagnostic {
            projected
                .iter()
                .flat_map(|segment| segment.iter())
                .filter_map(|e| match e {
                    Event::Smt(Def::DefineConst(_, exp), ..) => {
                        Some(crate::executor::stats::memory_stats::exp_stats(exp).0)
                    }
                    _ => None,
                })
                .sum()
        } else {
            0
        };
        let trace = Arc::new(Some(
            Trace {
                checkpoints: state.entry.num,
                head: facts,
                event_guards: Vec::new(),
                sealed_head: None,
                head_prefix: None,
                projected,
                tail: state.entry.trace.clone(),
            }
            .seal(),
        ));
        (Checkpoint { num: state.entry.num + 1, next_var: self.next_var, trace, cycles: 0 }, definition_nodes)
    }

    fn check_obligation_batch(
        &self,
        point: &Checkpoint<B>,
        obligations: &[DeferredObligation],
        definition_nodes: usize,
        dump_allowed: bool,
        info: SourceLoc,
    ) -> SmtResult {
        let started = Instant::now();
        let diagnostic = crate::executor::stats::region_progress::enabled();
        let state = self.deferred_assertions.as_ref().unwrap();
        let count = point.trace.as_ref().as_ref().unwrap().local_len();
        let obligation_count = obligations.len();
        let bad = obligations
            .iter()
            .map(|item| Exp::Var(item.bad))
            .fold(Exp::Bool(false), |a, b| Exp::Or(Box::new(a), Box::new(b)));
        if diagnostic {
            crate::log::json_detail(
                "",
                || serde_json::json!({"kind":"region_assert_obligation_start", "obligations":obligation_count, "definition_events":count, "definition_expression_nodes":definition_nodes, "obligation_expression_nodes":crate::executor::stats::memory_stats::exp_stats(&bad).0}),
            );
        }
        let slice_started = Instant::now();
        let (slice, [head_events, tail_events], omitted_facts) =
            point.obligation_slice(&bad, state.arm.input_facts.len());
        let replay_events = head_events + tail_events;
        // 大切片的多个反例可能共享宽广的到达图，逐项构造结构反证的成本会重复。
        let prove_local_reach = replay_events <= OBLIGATION_PROOF_MAX_REPLAY_EVENTS;
        let slice_seconds = slice_started.elapsed().as_secs_f64();
        let mut replay_seconds = 0.0;
        let mut check_seconds = 0.0;
        let mut certify = |checkpoint, events, prove_local_reach| {
            query::HEAVY_QUERIES
                .with_certification_context(self.ctx, events, |ctx| {
                    let replay_started = Instant::now();
                    // 沿用臂入口重放的延后化简及原始绑定。
                    let verifier = match self.seed {
                        SolverSeed::Explicit(seed) => Solver::<B>::new_seeded(ctx, seed),
                        SolverSeed::Automatic(_) | SolverSeed::Unspecified => Solver::<B>::new(ctx),
                    };
                    let verifier = verifier.restore_arm_checkpoint(checkpoint, true);
                    replay_seconds += replay_started.elapsed().as_secs_f64();
                    let mut verifier = match verifier {
                        Ok(verifier) => verifier,
                        Err(error) => return Error(error),
                    };
                    #[cfg(test)]
                    TEST_CERTIFICATION_SEEDS.with_borrow_mut(|seeds| {
                        if let Some(seeds) = seeds {
                            seeds.push(verifier.seed.value());
                        }
                    });
                    let check_started = Instant::now();
                    let result = verifier.check_obligation_groups(obligations, prove_local_reach, info);
                    check_seconds += check_started.elapsed().as_secs_f64();
                    result
                })
                .unwrap_or_else(Error)
        };
        let mut result = certify(slice, replay_events, prove_local_reach);
        // 弱化后的公式不可满足已足以证伪。若可满足，还需确认被略去的类型域
        // 事实，避免独立事实本身矛盾时返回伪反例。
        let replayed_full = matches!(result, Sat) && omitted_facts > 0;
        if replayed_full {
            let events = point.trace.as_ref().as_ref().unwrap().segment_event_counts().into_iter().sum();
            result = certify(point.clone(), events, false);
        }
        // 大型冻结求解器已销毁。此处归还空闲页不会阻塞程序限时的轮询线程。
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if check_seconds >= 1.0 {
            static LAST: std::sync::Mutex<Option<Instant>> = std::sync::Mutex::new(None);
            reclaim_after_large_verifier(&LAST, Instant::now(), unsafe { Z3_get_estimated_alloc_size() });
        }
        // 仅显式诊断开关导出少量小检查；旧日志没有这些dump，不能冒充旧查询重放。
        if matches!(result, Sat) && dump_allowed {
            if let Some(directory) = &crate::config::RegionOptions::current().obligation_dump_dir {
                static DUMPS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
                let ordinal = DUMPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if ordinal < 4 {
                    let extra: Vec<_> = self.transaction_events[state.event_start..]
                        .iter()
                        .map(Arc::as_ref)
                        .filter_map(|event| match event {
                            Event::Smt(Def::Assert(exp), _, loc) => Some((exp.clone(), *loc)),
                            _ => None,
                        })
                        .collect();
                    let values: Vec<_> = self.transaction_events[state.event_start..]
                        .iter()
                        .map(Arc::as_ref)
                        .filter_map(|event| match event {
                            Event::Smt(Def::DefineConst(sym, _) | Def::DeclareConst(sym, _), _, loc)
                                if self.length(*sym) == Some(2) =>
                            {
                                Some((*sym, *loc))
                            }
                            _ => None,
                        })
                        .collect();
                    dump::write_obligation_diagnostic(
                        point.clone(),
                        &bad,
                        &extra,
                        &values,
                        &std::path::PathBuf::from(directory),
                        ordinal,
                        replay_seconds,
                        check_seconds,
                    );
                }
            }
        }
        let seconds = started.elapsed().as_secs_f64();
        if diagnostic {
            crate::log::json_detail("", || {
                serde_json::json!({"kind":"region_assert_obligation_check","obligations":obligation_count,"definition_events":count,"definition_expression_nodes":definition_nodes,"obligation_expression_nodes":crate::executor::stats::memory_stats::exp_stats(&bad).0,"seconds":seconds, "slice_seconds":slice_seconds,"replay_seconds":replay_seconds,
                "replay_head_events":head_events,"replay_tail_events":tail_events,"omitted_input_facts":omitted_facts,
                "replayed_full":replayed_full,"check_seconds":check_seconds,"result":format!("{result:?}")})
            });
        }
        result
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn reclaim_after_large_verifier(last: &std::sync::Mutex<Option<Instant>>, now: Instant, native_bytes: u64) -> bool {
    // 多个验证器共用进程堆，单个线程结束一次查询就有机会回收以前释放的页。
    if native_bytes < 8 * 1024 * 1024 * 1024 {
        return false;
    }
    let mut previous = last.lock().expect("进程堆回收时钟锁已中毒");
    if previous.is_some_and(|time| now.saturating_duration_since(time) < std::time::Duration::from_secs(60)) {
        return false;
    }
    *previous = Some(now);
    drop(previous);
    unsafe { libc::malloc_trim(0) };
    true
}

#[cfg(test)]
mod tests;
