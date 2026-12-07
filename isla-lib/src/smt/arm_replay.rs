//! B 臂的私有求解器复用不可变入口，正文仍由既有事务处理。
use super::*;
use std::any::Any;
use std::cell::OnceCell;
use std::ops::Deref;

use finite_domain::DefinitionInputs;

const ASSERTIONS_PER_SCOPE: usize = 128;
// 迟滞保留 16–32 条查询假设，避免每次追加或回滚一条断言就修改原生作用域。
const RETAINED_ASSUMPTIONS: usize = 16;

#[derive(Clone)]
pub(super) struct EntryExp(EntryExpStorage);

#[derive(Clone)]
enum EntryExpStorage {
    #[allow(dead_code)] // 供独立于封存迹的表达式使用。
    Owned(Rc<Exp<Sym>>),
    Pinned {
        owner: Rc<dyn Any>,
        exp: *const Exp<Sym>,
    },
}

impl Deref for EntryExp {
    type Target = Exp<Sym>;

    fn deref(&self) -> &Self::Target {
        match &self.0 {
            EntryExpStorage::Owned(exp) => exp,
            // 封存段的 Arc 由 owner 保活。共享引用及写时复制保证地址和内容稳定。
            EntryExpStorage::Pinned { exp, .. } => unsafe { &**exp },
        }
    }
}

impl EntryExp {
    pub(super) fn guard(&self) -> Self {
        let (_, guard) = abbreviation_parts(self);
        Self(match &self.0 {
            EntryExpStorage::Owned(_) => EntryExpStorage::Owned(Rc::new(guard.clone())),
            // 右式和根表达式属于同一个封存事件。
            EntryExpStorage::Pinned { owner, .. } => EntryExpStorage::Pinned { owner: Rc::clone(owner), exp: guard },
        })
    }
}

pub(super) struct EntryExpression<'a> {
    pub(super) exp: EntryExp,
    pub(super) has_floating_point: bool,
    pub(super) direct_inputs: &'a [Sym],
}

#[derive(Clone, Debug)]
struct EventReplayMeta {
    input_start: u32,
    input_end: u32,
    has_floating_point: bool,
}

#[derive(Clone, Debug)]
pub(super) struct TraceHeadReplayCache {
    events: Vec<EventReplayMeta>,
    inputs: Arc<[Sym]>,
}

impl TraceHeadReplayCache {
    pub(super) fn new<'a, B: 'a>(events: impl Iterator<Item = &'a Event<B>>) -> Self {
        let mut inputs = Vec::new();
        let mut seen = ahash::AHashSet::new();
        let events = events
            .map(|event| {
                let input_start = inputs.len().try_into().expect("迹段的直接输入过多");
                let has_floating_point = match event {
                    Event::Smt(Def::DefineConst(_, exp), ..) => Some(exp),
                    Event::Smt(Def::Assert(exp), attrs, _) if attrs.is_abbreviation() => {
                        Some(abbreviation_parts(exp).1)
                    }
                    _ => None,
                }
                .map_or_else(
                    || match event {
                        Event::Smt(Def::Assert(exp), ..) => exp.subexpressions().any(Exp::is_floating_point_operation),
                        _ => false,
                    },
                    |exp| {
                        let mut has_floating_point = false;
                        for term in exp.subexpressions() {
                            has_floating_point |= term.is_floating_point_operation();
                            if let Exp::Var(input) = term {
                                if seen.insert(*input) {
                                    inputs.push(*input);
                                }
                            }
                        }
                        seen.clear();
                        has_floating_point
                    },
                );
                let input_end = inputs.len().try_into().expect("迹段的直接输入过多");
                EventReplayMeta { input_start, input_end, has_floating_point }
            })
            .collect();
        Self { events, inputs: inputs.into() }
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.events.capacity() * mem::size_of::<EventReplayMeta>() + mem::size_of_val(self.inputs.as_ref())
    }

    /// 调用方保证 events 中的事件由 owner 持有，且编号与缓存对应。
    unsafe fn replay<'a, B: 'a>(
        &'a self,
        owner: &Arc<impl Any>,
        events: impl Iterator<Item = (usize, &'a Event<B>)>,
        append: &mut impl FnMut(&Event<B>, Option<EntryExpression<'_>>, Option<DefinitionInputs>),
    ) {
        let pinned_owner = OnceCell::<Rc<dyn Any>>::new();
        let cached_inputs = OnceCell::new();
        for (index, event) in events {
            let (entry, inputs) = match event {
                Event::Smt(Def::DefineConst(_, exp) | Def::Assert(exp), ..) => {
                    let meta = &self.events[index];
                    let owner = Rc::clone(pinned_owner.get_or_init(|| Rc::new(Arc::clone(owner))));
                    let exp = EntryExp(EntryExpStorage::Pinned { owner, exp });
                    let range = meta.input_start..meta.input_end;
                    let direct_inputs = &self.inputs[range.start as usize..range.end as usize];
                    let inputs = match event {
                        Event::Smt(Def::DefineConst(..), ..) => true,
                        Event::Smt(Def::Assert(_), attrs, _) => attrs.is_value_abbreviation(),
                        _ => unreachable!(),
                    }
                    .then(|| {
                        if range.is_empty() {
                            DefinitionInputs::Local(Box::default())
                        } else {
                            let symbols = Rc::clone(cached_inputs.get_or_init(|| Rc::new(Arc::clone(&self.inputs))));
                            DefinitionInputs::Replay { symbols, range }
                        }
                    });
                    (Some(EntryExpression { exp, has_floating_point: meta.has_floating_point, direct_inputs }), inputs)
                }
                _ => (None, None),
            };
            append(event, entry, inputs);
        }
    }
}

enum ReplayBlock<'a, B> {
    Head(&'a Arc<TraceHead<B>>),
    Projected(&'a error_snapshot::Segment<B>),
}

impl<B: BV> ReplayBlock<'_, B> {
    fn len(&self) -> usize {
        match self {
            Self::Head(head) => head.events.len(),
            Self::Projected(block) => block.selected_len(),
        }
    }

    fn replay(
        self,
        start: usize,
        append: &mut impl FnMut(&Event<B>, Option<EntryExpression<'_>>, Option<DefinitionInputs>),
    ) {
        match self {
            Self::Head(head) => {
                let cache = head.replay_cache.get_or_init(|| TraceHeadReplayCache::new(head.events.iter()));
                // 事件借自封存头的 Vec，写入时需经 Arc 写时复制。
                unsafe { cache.replay(head, head.events.iter().enumerate().skip(start), append) };
            }
            Self::Projected(block) => {
                let frozen = block.frozen();
                let cache = frozen
                    .replay_cache
                    .get_or_init(|| TraceHeadReplayCache::new(frozen.events.iter().map(Arc::as_ref)));
                // 源块持有每个 Arc<Event>，投影只选择位置。
                unsafe { cache.replay(frozen, block.indexed_events().skip(start), append) };
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Mark {
    declarations: usize,
    assertions: usize,
    join_selectors: usize,
    enum_next: u32,
    floating_point: bool,
}

pub(crate) struct ArmReplay<'ctx, B> {
    solver: Solver<'ctx, B>,
    marks: Vec<Mark>,
    undo: Vec<DeclarationUndo<'ctx>>,
}

#[derive(Default)]
pub(super) struct ArmEntryZ3Sync<'ctx> {
    desired: Vec<EntryAssertion<'ctx>>,
    pub(super) join_selectors: join_selection::EntrySelectorGuards<'ctx>,
    pub(super) replaying: bool,
    /// 每个原生作用域的起始断言偏移。回滚最多重装一个保留片段的 AST。
    scopes: RefCell<Vec<usize>>,
    installed: Cell<usize>,
    /// 自上次同步以来，各次重放仍共同保留的断言数。
    common_prefix: Cell<usize>,
    pub(super) dirty: Cell<bool>,
}

struct EntryAssertion<'ctx> {
    ctx: &'ctx Context,
    exp: EntryExp,
    ast: Cell<Z3_ast>,
    rebindings: Vec<EntryRebinding<'ctx>>,
}

#[derive(Clone)]
pub(super) enum EntryRebinding<'ctx> {
    Constant(Sym, Ast<'ctx>),
    Function(Sym, FuncDecl<'ctx>),
}

impl<'ctx> EntryAssertion<'ctx> {
    fn cached_ast(&self) -> Ast<'ctx> {
        let z3_ast = self.ast.get();
        assert!(!z3_ast.is_null(), "必须先翻译入口断言");
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, z3_ast) };
        Ast { ctx: self.ctx, z3_ast }
    }
}

impl Drop for EntryAssertion<'_> {
    fn drop(&mut self) {
        let z3_ast = self.ast.get();
        if !z3_ast.is_null() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, z3_ast) };
        }
    }
}

impl<'ctx> ArmEntryZ3Sync<'ctx> {
    /// 入口假设直接借用当前快照的后缀，重放后必须重新同步才能读取。
    pub(super) fn assumptions(&self) -> impl ExactSizeIterator<Item = Ast<'ctx>> + '_ {
        assert!(!self.dirty.get(), "必须同步入口断言后再收集查询假设");
        self.desired[self.installed.get()..].iter().map(EntryAssertion::cached_ast)
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn defer_arm_entry_assertion(&mut self, exp: EntryExp) {
        self.arm_entry_z3.desired.push(EntryAssertion {
            ctx: self.ctx,
            exp,
            ast: Cell::new(std::ptr::null_mut()),
            rebindings: Vec::new(),
        });
    }

    fn translate_entry_assertion(&self, entry: &EntryAssertion<'ctx>) -> Z3_ast {
        if entry.ast.get().is_null() {
            #[cfg(test)]
            ARM_ENTRY_ASSERT_TRANSLATIONS.set(ARM_ENTRY_ASSERT_TRANSLATIONS.get() + 1);
            let ast = self.translate_exp_with_rebindings(&entry.exp, true, &entry.rebindings);
            entry.ast.set(ast.z3_ast);
            std::mem::forget(ast);
        }
        entry.ast.get()
    }

    pub(super) fn observe_arm_entry_assertions(&self) -> Vec<Ast<'ctx>> {
        self.arm_entry_z3
            .desired
            .iter()
            .map(|entry| {
                self.translate_entry_assertion(entry);
                entry.cached_ast()
            })
            .collect()
    }

    /// 改绑前冻结直接依赖旧声明的定义。入口断言只保留被覆盖的操作数。
    pub(super) fn freeze_arm_entry_binding(&mut self, symbol: Sym, function: bool) {
        if !self.arm_entry_z3.replaying && self.arm_body_enums.is_none() {
            return;
        }
        let references = |exp: &Exp<Sym>| match exp {
            Exp::Var(sym) => !function && *sym == symbol,
            Exp::App(sym, ..) => function && *sym == symbol,
            _ => false,
        };
        for (&sym, binding) in &self.decls {
            if binding.is_deferred() && binding.deferred_exp().subexpressions().any(references) {
                self.translate_deferred_bindings(sym);
            }
        }
        self.freeze_join_metadata(symbol, references, !function);
        let needs_binding = |entry: &EntryAssertion<'ctx>| {
            entry.ast.get().is_null()
                && !entry.rebindings.iter().any(|binding| match binding {
                    EntryRebinding::Constant(sym, _) => !function && *sym == symbol,
                    EntryRebinding::Function(sym, _) => function && *sym == symbol,
                })
                && entry.exp.subexpressions().any(references)
        };
        let Some(first) = self.arm_entry_z3.desired.iter().position(needs_binding) else { return };
        let binding = if function {
            EntryRebinding::Function(symbol, self.func_decls[&symbol].clone())
        } else {
            EntryRebinding::Constant(symbol, self.constant_binding(symbol).unwrap().raw_ast())
        };
        for entry in self.arm_entry_z3.desired[first..].iter_mut().filter(|entry| needs_binding(entry)) {
            entry.rebindings.push(binding.clone());
        }
    }

    pub(super) fn sync_arm_entry_z3(&self) {
        let entry = &self.arm_entry_z3;
        if !entry.dirty.get() {
            return;
        }
        assert!(self.transaction_condition_scopes.iter().all(Option::is_some), "同步入口断言前不能叠加原生事务作用域");

        let ctx = self.ctx.z3_ctx;
        let native = self.z3_solver;
        let mut installed = entry.installed.get();
        let common_prefix = entry.common_prefix.get();
        let mut scopes = entry.scopes.borrow_mut();
        let total = entry.desired.len();
        unsafe {
            let old_scopes = scopes.len();
            assert_eq!(Z3_solver_get_num_scopes(ctx, native) as usize, old_scopes);
            while installed > common_prefix {
                installed = scopes.pop().expect("回滚入口断言必须有原生作用域");
            }
            let pop = old_scopes - scopes.len();
            if pop > 0 {
                Z3_solver_pop(ctx, native, pop.try_into().unwrap());
            }
            if total - installed > 2 * RETAINED_ASSUMPTIONS {
                let stable_end = total - RETAINED_ASSUMPTIONS;
                while installed < stable_end {
                    if scopes.last().is_none_or(|start| installed - start == ASSERTIONS_PER_SCOPE) {
                        scopes.push(installed);
                        Z3_solver_push(ctx, native);
                    }
                    let end = (scopes.last().unwrap() + ASSERTIONS_PER_SCOPE).min(stable_end);
                    for assertion in &entry.desired[installed..end] {
                        let ast = self.translate_entry_assertion(assertion);
                        Z3_solver_assert(ctx, native, ast);
                    }
                    installed = end;
                }
            }
        }
        for assertion in &entry.desired[installed..] {
            self.translate_entry_assertion(assertion);
        }
        entry.installed.set(installed);
        entry.common_prefix.set(installed);
        entry.dirty.set(false);
    }
}

impl<B> Trace<B> {
    fn arm_event_count(&self) -> usize {
        self.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len()) + self.local_len()
    }

    fn common_arm_events(&self, other: &Self) -> usize {
        if std::ptr::eq(self, other) {
            return self.arm_event_count();
        }
        let shared_head = match (&self.head_prefix, &other.head_prefix) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        };
        if !shared_head {
            return self.head_events().zip(other.head_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count();
        }
        let prefix = self.head_prefix.as_ref().map_or(0, |prefix| prefix.events.len());
        let shared_projection = match (&self.projected, &other.projected) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        };
        if shared_projection {
            // 封存后重接的段仍可按事件身份重用回放前缀。
            let (left, right) = (self.head_slice(), other.head_slice());
            let shared = if std::ptr::eq(left, right) {
                left.len()
            } else {
                left.iter().zip(right).take_while(|(a, b)| std::ptr::eq(*a, *b)).count()
            };
            return prefix + self.projected.as_ref().map_or(0, |s| s.len) + shared;
        }
        prefix + self.local_events().zip(other.local_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count()
    }
}

impl<B> Checkpoint<B> {
    /// 调度时只看共享的已冻结迹链。实际恢复还会比较最后一段的事件身份。
    pub(crate) fn shared_arm_depth(&self, other: &Self) -> usize {
        let (mut a, mut b) = (&self.trace, &other.trace);
        let (mut an, mut bn) = (self.num, other.num);
        while an > bn {
            a = &a.as_ref().as_ref().unwrap().tail;
            an -= 1;
        }
        while bn > an {
            b = &b.as_ref().as_ref().unwrap().tail;
            bn -= 1;
        }
        while an > 0 && !Arc::ptr_eq(a, b) {
            a = &a.as_ref().as_ref().unwrap().tail;
            b = &b.as_ref().as_ref().unwrap().tail;
            an -= 1;
        }
        an
    }
}

impl<'ctx, B: BV> ArmReplay<'ctx, B> {
    pub(crate) fn new(ctx: &'ctx Context) -> Self {
        Self { solver: Solver::new(ctx), marks: Vec::new(), undo: Vec::new() }
    }

    pub(crate) fn options(&self) -> (SolverOptions, bool) {
        self.solver.arm_context_options()
    }

    pub(crate) fn restore(&mut self, point: Checkpoint<B>) -> (&mut Solver<'ctx, B>, usize) {
        // SMT 性能图带跨事件边。保留该编译选项的完整图和原计数行为。
        if cfg!(feature = "smtperf") {
            let events = std::iter::successors(point.trace.as_ref().as_ref(), |t| t.tail.as_ref().as_ref())
                .map(Trace::arm_event_count)
                .sum();
            self.solver = Solver::from_arm_checkpoint(self.solver.ctx, point);
            self.solver.arm_body_enums = Some(Vec::new());
            return (&mut self.solver, events);
        }

        let old_tail = Arc::clone(&self.solver.trace.tail);
        let mut old: Vec<_> = std::iter::successors(old_tail.as_ref().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
        let mut new: Vec<_> =
            std::iter::successors(point.trace.as_ref().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
        old.reverse();
        new.reverse();
        assert_eq!(old.len(), self.solver.trace.checkpoints);
        assert_eq!(new.len(), point.num);
        let (mut segment, mut offset, mut common) = (0, 0, 0);
        for (a, b) in old.iter().zip(&new) {
            offset = a.common_arm_events(b);
            common += offset;
            if offset != a.arm_event_count() || offset != b.arm_event_count() {
                break;
            }
            segment += 1;
            offset = 0;
        }
        let mark = common.checked_sub(1).map_or_else(Mark::default, |index| self.marks[index]);
        let solver = &mut self.solver;
        assert!(solver.trace.head.is_empty());
        assert!(solver.declaration_undo.is_empty() && solver.savepoints.is_empty());
        solver.declaration_undo = std::mem::take(&mut self.undo);
        solver.rewind_declarations(mark.declarations);
        if common < self.marks.len() {
            if let Some(prefix) = &mut solver.finite_prefix {
                prefix.rewind(
                    segment,
                    offset,
                    old.iter().enumerate().skip(segment).rev().flat_map(|(index, trace)| {
                        let start = if segment == index { offset } else { 0 };
                        let end = trace.arm_event_count();
                        trace
                            .head_events()
                            .rev()
                            .take(end - start)
                            .enumerate()
                            .map(move |(i, e)| (index, end - 1 - i, e))
                    }),
                );
            }
        }
        self.marks.truncate(common);
        solver.arm_entry_z3.desired.truncate(mark.assertions);
        solver.arm_entry_z3.join_selectors.truncate(mark.join_selectors);
        solver.asserts_since_check = mark.assertions;
        solver.floating_point_seen.set(mark.floating_point);
        solver.next_var = mark.enum_next;
        solver.knowledge = dedup::Knowledge::default();
        let generation = &solver.ctx.arm_entry_generation;
        generation.set(generation.get().checked_add(1).expect("臂入口重放代次溢出"));
        solver.replay_mode = ReplayMode::ArmEntry;
        solver.arm_entry_z3.replaying = true;
        let trace_events = new.last().copied().map(finite_domain::TraceEvents::new);
        for (index, trace) in new.iter().enumerate().skip(segment) {
            let mut i = if index == segment { offset } else { 0 };
            let mut start = i;
            let mut append = |event: &Event<B>, entry: Option<EntryExpression<'_>>, inputs| {
                solver.add_event_internal(event, entry);
                if let Some(prefix) = &mut solver.finite_prefix {
                    prefix.push(index, i, event, trace_events.as_ref().unwrap(), &[], inputs);
                }
                self.marks.push(Mark {
                    declarations: solver.declaration_undo.len(),
                    assertions: solver.arm_entry_z3.desired.len(),
                    join_selectors: solver.arm_entry_z3.join_selectors.len(),
                    enum_next: solver.next_var,
                    floating_point: solver.floating_point_seen.get(),
                });
                i += 1;
            };
            assert!(trace.head.is_empty(), "臂入口检查点必须封存本地事件");
            let projected: Vec<_> = trace.projected.iter().flat_map(|block| block.blocks()).collect();
            let blocks = trace
                .head_prefix
                .iter()
                .map(ReplayBlock::Head)
                .chain(projected.into_iter().rev().map(ReplayBlock::Projected))
                .chain(trace.sealed_head.iter().map(ReplayBlock::Head));
            for block in blocks {
                let len = block.len();
                if start >= len {
                    start -= len;
                } else {
                    block.replay(start, &mut append);
                    start = 0;
                }
            }
        }
        drop(trace_events);
        solver.replay_mode = ReplayMode::None;
        self.undo = std::mem::take(&mut solver.declaration_undo);
        let entry = &mut solver.arm_entry_z3;
        entry.replaying = false;
        entry.common_prefix.set(entry.common_prefix.get().min(mark.assertions));
        entry.dirty.set(true);

        solver.trace.checkpoints = point.num;
        solver.trace.tail = point.trace;
        solver.next_var = point.next_var;
        solver.arm_entry_end = point.next_var;
        solver.cycles = point.cycles;
        solver.arm_body_enums = Some(Vec::new());
        (solver, self.marks.len() - common)
    }

    pub(crate) fn finish(&mut self) {
        let solver = &mut self.solver;
        assert!(solver.savepoints.is_empty() && solver.declaration_undo.is_empty());
        solver.arm_entry_end = 0;
        for name in solver.arm_body_enums.take().expect("必须先恢复入口") {
            solver.enums.enums.remove(&name).unwrap().dec_refs(solver.ctx.z3_ctx);
        }
        // 正文创建的枚举可在事务内共享，退出 B 后只保留入口可见的枚举。
        solver.detach_committed_events();
        solver.trace.head.clear();
        solver.trace.event_guards.clear();
        solver.clear_stashed_model();
        solver.last_check_sat = false;
        solver.shadow_witnesses = witness_shadow::Bank::new(solver.ctx);
        solver.loop_exit_witness = None;
        if let Some(prefix) = &mut solver.finite_prefix {
            prefix.invalidate_candidates();
        }
    }
}

#[cfg(all(test, not(feature = "smtperf")))]
mod tests {
    use super::*;
    use Exp::*;

    #[test]
    fn entry_expressions_share_the_checkpoint_across_workers() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let other = parent.declare_const(Ty::Bool, info);
        let initial = parent.define_const(Var(input), info);
        let base = parent.arm_entry_checkpoint();

        let deep = (0..64).fold(Var(input), |exp, _| And(Box::new(exp), Box::new(Var(other))));
        let output = parent.fresh();
        parent.add_join_definition(
            Def::DefineConst(output, Ite(Box::new(Var(input)), Box::new(deep), Box::new(Var(other)))),
            false,
            info,
        );
        parent.add(Def::DefineConst(initial, Not(Box::new(Var(initial)))));
        let float = FPConstant(smtlib::FPConstant::Zero { negative: false }, 8, 24);
        let exp = FPUnary(smtlib::FPUnary::IsZero, Box::new(float));
        parent.assert(And(Box::new(Var(other)), Box::new(exp)));
        let point = parent.arm_entry_checkpoint();
        drop(parent);

        let head = point.trace.as_ref().as_ref().unwrap().sealed_head.as_ref().unwrap();
        let source = Arc::downgrade(head);
        let [Event::Smt(Def::DefineConst(_, definition), ..), _, Event::Smt(Def::Assert(assertion), ..)] =
            head.events.as_slice()
        else {
            panic!("入口检查点必须保留定义、重绑和断言");
        };
        assert!(head.replay_cache.get().is_none());
        let check = |solver: &Solver<B64>| {
            assert!(std::ptr::eq(&*solver.decls[&output].deferred_exp(), definition));
            assert!(std::ptr::eq(&*solver.arm_entry_z3.desired[0].exp, assertion));
            assert!(solver.floating_point_seen.get());
            let handles: Vec<_> = solver.decls[&output].join.test_entry_expressions().collect();
            assert_eq!(handles.len(), 3);
            assert!(handles.iter().all(|exp| std::ptr::eq(&***exp, definition)));
            let cached = head.replay_cache.get().unwrap();
            let prefix = solver.finite_prefix.as_ref().unwrap();
            let inputs = prefix.test_inputs(output).unwrap();
            assert_eq!(inputs, [input, other]);
            assert!(std::ptr::eq(inputs.as_ptr(), cached.inputs.as_ptr()));
            assert_eq!(prefix.test_users(input), [initial, output]);
            assert_eq!(prefix.test_users(other), [output]);
        };
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let point2 = point.clone();
            scope.spawn(|| {
                let worker = Context::new(Config::new());
                let mut replay = ArmReplay::new(&worker);
                barrier.wait();
                let (solver, _) = replay.restore(point2);
                check(solver);
                replay.finish();
            });
            let mut replay = ArmReplay::new(&ctx);
            barrier.wait();
            let (solver, _) = replay.restore(point.clone());
            check(solver);
            replay.finish();
        });

        let mut replay = ArmReplay::new(&ctx);
        let (solver, _) = replay.restore(point);
        let held = solver.arm_entry_z3.desired[0].exp.clone();
        let selector = solver.decls[&output].join.test_entry_expressions().nth(1).unwrap().clone();
        assert_eq!(solver.check_sat_with(&And(Box::new(Var(input)), Box::new(Var(initial))), info), Unsat);
        replay.finish();
        let (solver, _) = replay.restore(base);
        assert!(!solver.floating_point_seen.get());
        assert!(!solver.decls.contains_key(&output));
        assert!(solver.arm_entry_z3.desired.is_empty());
        let prefix = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(prefix.test_inputs(initial), Some(&[input][..]));
        assert_eq!(prefix.test_inputs(output), None);
        assert_eq!(prefix.test_users(input), [initial]);
        assert!(prefix.test_users(other).is_empty());
        replay.finish();
        drop(replay);
        drop(ctx);
        assert!(source.strong_count() > 0);
        assert!(matches!(&*held, And(..)));
        drop(held);
        assert!(matches!(&*selector, Ite(..)));
        drop(selector);
        assert!(source.upgrade().is_none());
    }

    #[test]
    fn entry_projection_shares_cache_across_masks() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let guard = parent.declare_const(Ty::Bool, info);
        let output = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        let events = [
            Arc::new(Event::Cycle),
            Arc::new(Event::Smt(Def::DefineConst(output, Var(input)), DefAttrs::default(), info)),
            Arc::new(Event::Smt(
                Def::Assert(Eq(Box::new(Var(guard)), Box::new(Not(Box::new(Var(input)))))),
                DefAttrs { attrs: 16 },
                info,
            )),
            Arc::new(Event::Cycle),
        ];
        let mut blocks = error_snapshot::SnapshotBlocks::default();
        let left = blocks.project(&events, &[true, true, true, false]).unwrap();
        let right = blocks.project(&events, &[true, false, true, true]).unwrap();
        assert!(Arc::ptr_eq(left.frozen(), right.frozen()));
        assert!(left.frozen().replay_cache.get().is_none());
        let point = |selection| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.tail = Arc::clone(&base.trace);
            trace.projected = Some(selection);
            trace.checkpoint(base.next_var)
        };
        let left_point = point(Arc::clone(&left));
        let right_point = point(right);
        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(left_point);
        assert_eq!(count, 5);
        let Event::Smt(Def::Assert(exp), ..) = events[2].as_ref() else { unreachable!() };
        let deferred = solver.decls[&guard].join.test_entry_expressions().next().unwrap();
        assert!(std::ptr::eq(&**deferred, abbreviation_parts(exp).1));
        let dependency = left.frozen().replay_cache.get().unwrap().inputs.as_ptr();
        assert!(std::ptr::eq(solver.finite_prefix.as_ref().unwrap().test_inputs(output).unwrap().as_ptr(), dependency));
        replay.finish();
        let (solver, count) = replay.restore(right_point);
        assert_eq!(count, 2);
        assert!(std::ptr::eq(&*solver.arm_entry_z3.desired[0].exp, exp));
        assert_eq!(solver.finite_prefix.as_ref().unwrap().test_inputs(output), None);
        assert!(solver.finite_prefix.as_ref().unwrap().test_users(input).is_empty());
        replay.finish();
    }
}
