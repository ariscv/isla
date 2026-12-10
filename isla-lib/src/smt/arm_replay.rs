//! B 臂的私有求解器复用不可变入口，正文仍由既有事务处理。
use super::*;
use std::any::Any;
use std::cell::OnceCell;
use std::ops::Deref;

use finite_domain::{DefinitionInputs, PrefixRewindAction, ScalarLayout, UnresolvedLayout};

#[derive(Clone)]
pub(super) struct EntryExp {
    owner: Arc<dyn Any + Send + Sync>,
    exp: *const Exp<Sym>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<EntryExp>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Option<EntryExp>>() == 24);

impl Deref for EntryExp {
    type Target = Exp<Sym>;

    fn deref(&self) -> &Self::Target {
        // owner 保活封存迹头或单个投影事件。共享引用及写时复制保证表达式地址和内容稳定。
        unsafe { &*self.exp }
    }
}

impl EntryExp {
    pub(super) fn guard(&self) -> Self {
        let (_, guard) = abbreviation_parts(self);
        // 右式和根表达式属于同一个封存事件。
        Self { owner: Arc::clone(&self.owner), exp: guard }
    }

    pub(super) fn ite_condition(&self) -> Self {
        let Exp::Ite(condition, ..) = &**self else { unreachable!("复合守卫必须来自 ITE") };
        // 守卫子表达式与整条定义由同一封存事件保活。
        Self { owner: Arc::clone(&self.owner), exp: condition.as_ref() }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum JoinReplayShape {
    None,
    Relation,
    VariableGuard,
    ComplexGuard,
}

pub(super) struct EntryExpression {
    pub(super) exp: EntryExp,
    pub(super) self_references: bool,
    pub(super) join_shape: JoinReplayShape,
    pub(super) guard_symbol: Sym,
}

pub(super) struct ReplayDefinition {
    pub(super) inputs: DefinitionInputs,
    pub(super) layout: Result<ScalarLayout, UnresolvedLayout>,
}

#[derive(Debug)]
struct EventReplayMeta {
    input_end: usize,
    layout: ScalarLayout,
    flags: u8,
    join_shape: JoinReplayShape,
    // 只在 VariableGuard 时读取。
    guard_symbol: Sym,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<EventReplayMeta>() == 24);

impl EventReplayMeta {
    const FLOATING_POINT: u8 = 1 << 0;
    const SELF_REFERENCES: u8 = 1 << 1;
    const FIXED_LAYOUT: u8 = 1 << 2;
    const DYNAMIC_LAYOUT: u8 = 1 << 3;

    fn has_floating_point(&self) -> bool {
        self.flags & Self::FLOATING_POINT != 0
    }

    fn self_references(&self) -> bool {
        self.flags & Self::SELF_REFERENCES != 0
    }

    fn definition_layout(&self) -> Result<ScalarLayout, UnresolvedLayout> {
        match self.flags & (Self::FIXED_LAYOUT | Self::DYNAMIC_LAYOUT) {
            0 => Err(UnresolvedLayout::Absent),
            Self::FIXED_LAYOUT => Ok(self.layout),
            Self::DYNAMIC_LAYOUT => Err(UnresolvedLayout::Dynamic),
            _ => unreachable!("标量布局标签必须互斥"),
        }
    }
}

#[derive(Debug)]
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
                let mut join_shape = JoinReplayShape::None;
                let mut guard_symbol = Sym::from_u32(0);
                let mut flags = 0;
                let mut layout = ScalarLayout::full(0);
                let has_floating_point = match event {
                    Event::Smt(Def::DefineConst(output, exp), attrs, _) => {
                        use Exp::*;
                        join_shape = match exp {
                            Var(symbol) if attrs.is_join_choice() => {
                                guard_symbol = *symbol;
                                JoinReplayShape::VariableGuard
                            }
                            Ite(condition, ..) if attrs.is_join_choice() => match condition.as_ref() {
                                Var(symbol) => {
                                    guard_symbol = *symbol;
                                    JoinReplayShape::VariableGuard
                                }
                                _ => JoinReplayShape::ComplexGuard,
                            },
                            Var(_) | Not(_) | And(..) | Or(..) => JoinReplayShape::Relation,
                            Eq(left, right) | Neq(left, right)
                                if [left, right].iter().any(|exp| matches!(exp.as_ref(), Bits64(_) | Bits(_))) =>
                            {
                                JoinReplayShape::Relation
                            }
                            _ => JoinReplayShape::None,
                        };
                        match ScalarLayout::static_definition(exp) {
                            Ok(fixed) => {
                                layout = fixed;
                                flags |= EventReplayMeta::FIXED_LAYOUT;
                            }
                            Err(UnresolvedLayout::Dynamic) => flags |= EventReplayMeta::DYNAMIC_LAYOUT,
                            Err(UnresolvedLayout::Absent) => (),
                        }
                        Some((exp, Some(*output)))
                    }
                    Event::Smt(Def::Assert(exp), attrs, _) if attrs.is_abbreviation() => {
                        let (output, value) = abbreviation_parts(exp);
                        Some((value, attrs.is_guard_abbreviation().then_some(output)))
                    }
                    _ => None,
                }
                .map_or_else(
                    || match event {
                        Event::Smt(Def::Assert(exp), ..) => exp.subexpressions().any(Exp::is_floating_point_operation),
                        _ => false,
                    },
                    |(exp, output)| {
                        let mut has_floating_point = false;
                        for term in exp.subexpressions() {
                            has_floating_point |= term.is_floating_point_operation();
                            if let Exp::Var(input) = term {
                                if Some(*input) == output {
                                    flags |= EventReplayMeta::SELF_REFERENCES;
                                }
                                if seen.insert(*input) {
                                    inputs.push(*input);
                                }
                            }
                        }
                        seen.clear();
                        has_floating_point
                    },
                );
                if has_floating_point {
                    flags |= EventReplayMeta::FLOATING_POINT;
                }
                let input_end = inputs.len();
                EventReplayMeta { input_end, layout, flags, join_shape, guard_symbol }
            })
            .collect();
        Self { events, inputs: inputs.into() }
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.events.capacity() * mem::size_of::<EventReplayMeta>() + mem::size_of_val(self.inputs.as_ref())
    }

    fn input_range(&self, index: usize) -> std::ops::Range<usize> {
        // 投影保留源事件的编号，上一条源事件的累计终点仍是本事件的起点。
        let start = if index == 0 { 0 } else { self.events[index - 1].input_end };
        start..self.events[index].input_end
    }

    fn replay<'a, B: 'a>(
        &'a self,
        events: impl Iterator<Item = (usize, &'a Event<B>, ReplayOwner<'a, B>)>,
        append: &mut impl FnMut(ReplayEvent<'_, B>),
    ) {
        let cached_inputs = OnceCell::new();
        for (index, event, owner) in events {
            append(ReplayEvent { event, owner, index, cache: self, cached_inputs: &cached_inputs });
        }
    }
}

enum ReplayOwner<'a, B> {
    Head(&'a Arc<TraceHead<B>>),
    Projected(&'a Arc<Event<B>>),
}

pub(super) struct ReplayEvent<'a, B> {
    event: &'a Event<B>,
    owner: ReplayOwner<'a, B>,
    index: usize,
    cache: &'a TraceHeadReplayCache,
    cached_inputs: &'a OnceCell<Rc<Arc<[Sym]>>>,
}

impl<'a, B: BV> ReplayEvent<'a, B> {
    pub(super) fn event(&self) -> &'a Event<B> {
        self.event
    }

    /// 调用方保证 exp 借自 self.event。owner 保活该表达式，写时复制保持其地址和内容。
    pub(super) unsafe fn expression(
        self,
        exp: &Exp<Sym>,
        record_inputs: bool,
        floating_point_seen: &Cell<bool>,
    ) -> (EntryExpression, Option<ReplayDefinition>) {
        let meta = &self.cache.events[self.index];
        if meta.has_floating_point() {
            floating_point_seen.set(true);
        }
        let owner = match self.owner {
            ReplayOwner::Head(head) => Arc::clone(head) as Arc<dyn Any + Send + Sync>,
            ReplayOwner::Projected(event) => Arc::clone(event) as Arc<dyn Any + Send + Sync>,
        };
        let definition = record_inputs.then(|| {
            let range = self.cache.input_range(self.index);
            let inputs = if range.is_empty() {
                DefinitionInputs::Local(Box::default())
            } else {
                let symbols = Rc::clone(self.cached_inputs.get_or_init(|| Rc::new(Arc::clone(&self.cache.inputs))));
                DefinitionInputs::Replay { symbols, range }
            };
            ReplayDefinition { inputs, layout: meta.definition_layout() }
        });
        (
            EntryExpression {
                exp: EntryExp { owner, exp },
                self_references: meta.self_references(),
                join_shape: meta.join_shape,
                guard_symbol: meta.guard_symbol,
            },
            definition,
        )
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

    fn replay(self, start: usize, append: &mut impl FnMut(ReplayEvent<'_, B>)) {
        match self {
            Self::Head(head) => {
                let cache = head.replay_cache.get_or_init(|| TraceHeadReplayCache::new(head.events.iter()));
                let events = head
                    .events
                    .iter()
                    .enumerate()
                    .skip(start)
                    .map(|(index, event)| (index, event, ReplayOwner::Head(head)));
                cache.replay(events, append);
            }
            Self::Projected(block) => {
                let frozen = block.frozen();
                let cache = frozen
                    .replay_cache
                    .get_or_init(|| TraceHeadReplayCache::new(frozen.events.iter().map(Arc::as_ref)));
                let events = block
                    .indexed_arc_events()
                    .skip(start)
                    .map(|(index, event)| (index, event.as_ref(), ReplayOwner::Projected(event)));
                cache.replay(events, append);
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Mark {
    declarations: u32,
    assertions: u32,
    join_selectors: u32,
    enum_next: u32,
    prefix_segment: u32,
    prefix_offset: u32,
    prefix_sym: u32,
    // 最高位保存浮点状态，其余位保存前缀撤销动作。
    flags: u8,
}

const _: () = assert!(std::mem::size_of::<Mark>() == 32);

impl Mark {
    const FLOATING_POINT: u8 = 1 << 7;
}

pub(crate) struct ArmEntry<B> {
    checkpoint: Checkpoint<B>,
    proven_complement: Option<Sym>,
}

impl<B> ArmEntry<B> {
    pub(crate) fn checkpoint(&self) -> &Checkpoint<B> {
        &self.checkpoint
    }
}

impl<B> From<Checkpoint<B>> for ArmEntry<B> {
    fn from(checkpoint: Checkpoint<B>) -> Self {
        Self { checkpoint, proven_complement: None }
    }
}

impl<B: BV> Solver<'_, B> {
    pub(crate) fn complementary_arm_entry(&mut self, condition: Sym) -> ArmEntry<B> {
        // 在冻结入口时核对证明版本。远端重放的前缀冻结在第一臂执行之前。
        let proven = self.has_proven_complement(condition);
        ArmEntry { checkpoint: self.arm_entry_checkpoint(), proven_complement: proven.then_some(condition) }
    }
}

pub(crate) struct ArmReplay<'ctx, B> {
    solver: Solver<'ctx, B>,
    marks: Vec<Mark>,
    undo: DeclarationUndoLog<'ctx>,
    witnesses: WitnessPool,
    #[cfg(feature = "smtperf")]
    performance_undo: Vec<PerformanceUndo>,
}

#[cfg(feature = "smtperf")]
struct PerformanceUndo {
    event: usize,
    edges: usize,
    binding: Option<(Sym, Option<NodeIndex>)>,
}

#[derive(Default)]
pub(super) struct ArmEntryZ3Sync<'ctx> {
    desired: Vec<EntryAssertion<'ctx>>,
    pub(super) join_selectors: join_selection::EntrySelectorGuards<'ctx>,
    pub(super) replaying: bool,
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
    pub(super) fn installed_assertions(&self) -> impl Iterator<Item = Z3_ast> + '_ {
        assert!(!self.dirty.get() || crate::executor::program_control::stopping(), "必须先同步入口断言");
        self.desired[..self.installed.get()].iter().map(|entry| entry.ast.get())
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
        for &(sym, ref binding) in self.decls.iter() {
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

    pub(super) fn sync_arm_entry_z3(&self) -> bool {
        use crate::executor::program_control::stopping;
        use crate::smt::finite_domain::singleton::DivisorDomains;

        let entry = &self.arm_entry_z3;
        if !entry.dirty.get() {
            return true;
        }
        if stopping() {
            return false;
        }
        assert!(self.transaction_condition_scopes.iter().all(Option::is_some), "同步入口断言前不能叠加原生事务作用域");

        let ctx = self.ctx.z3_ctx;
        let native = self.z3_solver;
        let installed = entry.installed.get();
        assert!(installed <= entry.common_prefix.get(), "回退已安装的入口断言后必须重建求解器");
        let mut domains = DivisorDomains::default();
        unsafe {
            assert_eq!(Z3_solver_get_num_scopes(ctx, native), 0);
            for (index, assertion) in entry.desired.iter().enumerate().skip(installed) {
                if stopping() {
                    return false;
                }
                let original = self.translate_entry_assertion(assertion);
                let lowered = rewrite::narrow::lower_in_batch(self.ctx, original, &mut domains, |scanned| {
                    entry.desired[scanned..index].iter().map(|entry| entry.ast.get())
                });
                if stopping() {
                    return false;
                }
                Z3_solver_assert(ctx, native, lowered.as_ref().map_or(original, |ast| ast.z3_ast));
                entry.installed.set(index + 1);
                entry.common_prefix.set(index + 1);
            }
        }
        entry.dirty.set(false);
        true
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
        if let (Some(left), Some(right)) = (&self.projected, &other.projected) {
            let matched = error_snapshot::Segment::common_prefix(left, right);
            if matched < left.len.min(right.len) {
                return prefix + matched;
            }
            let left = left.iter_from(matched).chain(self.head_slice());
            let right = right.iter_from(matched).chain(other.head_slice());
            return prefix + matched + left.zip(right).take_while(|(a, b)| std::ptr::eq(*a, *b)).count();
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
        Self {
            solver: Solver::new(ctx),
            marks: Vec::new(),
            undo: DeclarationUndoLog::default(),
            witnesses: WitnessPool::default(),
            #[cfg(feature = "smtperf")]
            performance_undo: Vec::new(),
        }
    }

    pub(crate) fn options(&self) -> (SolverOptions, bool) {
        self.solver.arm_context_options()
    }

    pub(crate) fn restore_entry(&mut self, entry: ArmEntry<B>) -> (&mut Solver<'ctx, B>, usize) {
        let (_, visited) = self.restore(entry.checkpoint);
        if let Some(condition) = entry.proven_complement {
            // 已安装的断言和仍缓冲的断言在改绑时可能采用不同绑定。
            // 撤销日志覆盖复用前缀和本轮重放新增的事件。
            let rebindings = !self.undo.constants.is_empty() || !self.undo.functions.is_empty();
            if !rebindings {
                assert!(self.solver.validates_candidates(), "可满足性证明需要使用 SMT 的工作线程");
                self.solver.knowledge.literal = Some((condition, false));
            }
        }
        (&mut self.solver, visited)
    }

    pub(crate) fn restore(&mut self, point: Checkpoint<B>) -> (&mut Solver<'ctx, B>, usize) {
        let mut old: Vec<_> =
            std::iter::successors(self.solver.trace.tail.as_ref().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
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
        let previous = std::mem::take(&mut self.witnesses);
        let keeps_entry = common != 0 && common == self.marks.len();
        let mark = common.checked_sub(1).map_or_else(Mark::default, |index| self.marks[index]);
        let assertions = mark.assertions as usize;
        let solver = &mut self.solver;
        assert!(solver.trace.head.is_empty());
        assert!(solver.declaration_undo.is_empty() && solver.savepoints.is_empty());
        #[cfg(feature = "smtperf")]
        {
            let perf = &mut solver.performance_info;
            // 原生图的节点和新边均按事件追加。倒序删除尾项，保留共享前缀中的下标。
            while self.performance_undo.last().is_some_and(|undo| undo.event >= common) {
                let undo = self.performance_undo.pop().unwrap();
                for edge in (undo.edges..perf.vars.edge_count()).rev() {
                    perf.vars.remove_edge(petgraph::graph::EdgeIndex::new(edge)).unwrap();
                }
                if let Some((sym, previous)) = undo.binding {
                    let node = NodeIndex::new(perf.vars.node_count() - 1);
                    assert_eq!(perf.vars.remove_node(node).unwrap().0, sym);
                    assert_eq!(perf.var_nodes.remove(&sym), Some(node));
                    if let Some(previous) = previous {
                        perf.var_nodes.insert(sym, previous);
                    }
                }
            }
            perf.time_per_location.clear();
            perf.start();
        }
        solver.declaration_undo = std::mem::take(&mut self.undo);
        solver.clear_call_memo();
        solver.rewind_declarations(mark.declarations as usize);
        if common < self.marks.len() {
            if let Some(prefix) = &mut solver.finite_prefix {
                prefix.rewind_actions(
                    segment,
                    offset,
                    self.marks[common..].iter().rev().map(|mark| {
                        let action = PrefixRewindAction {
                            sym: Sym::from_u32(mark.prefix_sym),
                            kind: mark.flags & !Mark::FLOATING_POINT,
                        };
                        (mark.prefix_segment as usize, mark.prefix_offset as usize, action)
                    }),
                );
            }
        }
        self.marks.truncate(common);
        solver.arm_entry_z3.desired.truncate(assertions);
        solver.arm_entry_z3.join_selectors.truncate(mark.join_selectors as usize);
        solver.asserts_since_check = assertions;
        solver.floating_point_seen.set(mark.flags & Mark::FLOATING_POINT != 0);
        solver.next_var = mark.enum_next;
        solver.knowledge = dedup::Knowledge::default();
        let generation = &solver.ctx.arm_entry_generation;
        generation.set(generation.get().checked_add(1).expect("臂入口重放代次溢出"));
        solver.replay_mode = ReplayMode::ArmEntry;
        solver.arm_entry_z3.replaying = true;
        let trace_events = new.last().copied().map(finite_domain::TraceEvents::new);
        let mut selector_index = join_selection::EntrySelectorIndex::default();
        for (index, trace) in new.iter().enumerate().skip(segment) {
            let prefix_segment = u32::try_from(index).expect("臂入口段号溢出");
            let mut i = if index == segment { offset } else { 0 };
            let mut start = i;
            let mut append = |replay: ReplayEvent<'_, B>| {
                let event = replay.event();
                #[cfg(feature = "smtperf")]
                let (edges, binding) = {
                    let perf = &solver.performance_info;
                    let binding = match event {
                        Event::Smt(
                            Def::DeclareConst(sym, _) | Def::DeclareFun(sym, ..) | Def::DefineConst(sym, _),
                            ..,
                        ) => Some((*sym, perf.var_nodes.get(sym).copied())),
                        _ => None,
                    };
                    (perf.vars.edge_count(), binding)
                };
                let definition = solver.add_event_internal(EventInput::ArmEntry(replay, &mut selector_index));
                #[cfg(feature = "smtperf")]
                if binding.is_some() || solver.performance_info.vars.edge_count() != edges {
                    self.performance_undo.push(PerformanceUndo { event: self.marks.len(), edges, binding });
                }
                let action = solver.finite_prefix.as_mut().map_or(PrefixRewindAction::NONE, |prefix| {
                    prefix.push(index, i, event, trace_events.as_ref().unwrap(), &[], definition)
                });
                self.marks.push(Mark {
                    declarations: u32::try_from(solver.declaration_undo.len()).expect("臂入口声明数溢出"),
                    assertions: u32::try_from(solver.arm_entry_z3.desired.len()).expect("臂入口断言数溢出"),
                    join_selectors: u32::try_from(solver.arm_entry_z3.join_selectors.len())
                        .expect("臂入口汇合选择器数溢出"),
                    enum_next: solver.next_var,
                    prefix_segment,
                    prefix_offset: u32::try_from(i).expect("臂入口段内偏移溢出"),
                    prefix_sym: action.sym.as_u32(),
                    flags: action.kind | (u8::from(solver.floating_point_seen.get()) * Mark::FLOATING_POINT),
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
        drop(selector_index);
        drop(trace_events);
        solver.replay_mode = ReplayMode::None;
        self.undo = std::mem::take(&mut solver.declaration_undo);
        let entry = &mut solver.arm_entry_z3;
        entry.replaying = false;
        entry.common_prefix.set(entry.common_prefix.get().min(assertions));
        if entry.installed.get() > entry.common_prefix.get() {
            assert!(solver.native_assertions.is_empty());
            let config = SMT_CONFIG.get().unwrap();
            let ctx = solver.ctx.z3_ctx;
            // Z3_solver_reset 会无锁改写进程级配置。换掉求解器，仍在首次同步时安装入口 AST。
            unsafe {
                Z3_solver_dec_ref(ctx, solver.z3_solver);
                solver.z3_solver = new_z3_solver(
                    ctx,
                    config.tactic.as_c_str(),
                    solver.seed.value().map(|seed| (config.seed_param, seed)),
                );
            }
            entry.installed.set(0);
            entry.common_prefix.set(0);
        }
        entry.dirty.set(true);

        solver.trace.checkpoints = point.num;
        solver.trace.set_tail(point.trace);
        solver.next_var = point.next_var;
        solver.arm_entry_end = point.next_var;
        solver.cycles = point.cycles;
        solver.arm_body_enums = Some(Vec::new());
        if keeps_entry {
            solver.remember_witness_pools(&[&point.witnesses, &previous]);
        } else {
            solver.remember_witness_pool(&point.witnesses);
        }
        (solver, self.marks.len() - common)
    }

    pub(crate) fn finish(&mut self) {
        let solver = &mut self.solver;
        assert!(solver.savepoints.is_empty() && solver.declaration_undo.is_empty());
        // 正文已回滚。仅冻结当前仍可见的入口声明，供同一前缀上的下一臂重新验真。
        self.witnesses = solver.witness_pool();
        solver.arm_entry_end = 0;
        for name in solver.arm_body_enums.take().expect("必须先恢复入口") {
            solver.enums.enums.remove(&name).unwrap().dec_refs(solver.ctx.z3_ctx);
        }
        // 正文创建的枚举可在事务内共享，退出 B 后只保留入口可见的枚举。
        solver.detach_committed_events();
        solver.trace.memory_events -= solver.trace.unsealed_head_memory_events();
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

#[cfg(test)]
mod tests {
    use super::*;
    use Exp::*;

    #[cfg(feature = "smtperf")]
    #[test]
    fn shared_arm_replay_rewinds_performance_graph_and_attribution() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = |line| SourceLoc::new(0, line, 0, line, 1);
        let mut parent = Solver::<B64>::new(&ctx);
        let a = parent.declare_const(Ty::Bool, info(1));
        let b = parent.declare_const(Ty::Bool, info(2));
        let base = parent.arm_entry_checkpoint();
        parent.assert_eq(Var(a), Var(b));
        parent.add_with_location(Def::DefineConst(a, Not(Box::new(Var(b)))), info(3));
        let left = parent.arm_entry_checkpoint();
        let mut sibling = Solver::<B64>::from_checkpoint(&ctx, base.clone());
        let c = sibling.define_const(Not(Box::new(Var(a))), info(4));
        let right = sibling.arm_entry_checkpoint();

        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(base.clone());
        assert_eq!(count, 2);
        let a_node = solver.performance_info.var_nodes[&a];
        let b_node = solver.performance_info.var_nodes[&b];
        replay.finish();
        let (solver, count) = replay.restore(left);
        assert_eq!(count, 2);
        assert_eq!(solver.performance_info.vars.edge_count(), 4);
        assert_ne!(solver.performance_info.var_nodes[&a], a_node);
        assert_eq!(solver.check_sat_with(&Var(a), info(3)), Sat);
        assert!(solver.performance_info.time_per_location.contains_key(&info(3)));
        replay.finish();

        let (solver, count) = replay.restore(right);
        assert_eq!(count, 1);
        let perf = &solver.performance_info;
        assert!(perf.time_per_location.is_empty());
        assert_eq!(perf.var_nodes[&a], a_node);
        assert_eq!(perf.var_nodes[&b], b_node);
        assert_eq!(perf.vars.node_count(), 3);
        assert_eq!(perf.vars.edge_count(), 2);
        assert!(perf.vars.find_edge(a_node, b_node).is_none());
        assert!(perf.vars.find_edge(a_node, perf.var_nodes[&c]).is_some());
        replay.finish();
        let (solver, count) = replay.restore(base);
        assert_eq!(count, 0);
        assert_eq!(solver.performance_info.vars.node_count(), 2);
        assert_eq!(solver.performance_info.vars.edge_count(), 0);
        replay.finish();
    }

    #[test]
    fn direct_inputs_match_ordinary_push_and_replay_after_rewind() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let first = parent.declare_const(Ty::Bool, info);
        let second = parent.declare_const(Ty::Bool, info);
        let output = parent.fresh();
        let next = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        let add_definitions = |solver: &mut Solver<B64>| {
            let repeated = And(Box::new(Var(first)), Box::new(Var(second)));
            solver.add_with_location(Def::DefineConst(output, And(Box::new(Var(second)), Box::new(repeated))), info);
            solver.add_with_location(Def::DefineConst(next, And(Box::new(Var(second)), Box::new(Var(second)))), info);
        };
        let check_inputs = |solver: &Solver<B64>| {
            let prefix = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(prefix.test_inputs(output), Some(&[second, first][..]));
            assert_eq!(prefix.test_inputs(next), Some(&[second][..]));
            assert_eq!(prefix.test_users(first), [output]);
            assert_eq!(prefix.test_users(second), [next, output]);
        };
        let check_rewound = |solver: &Solver<B64>| {
            let prefix = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(prefix.test_inputs(output), None);
            assert_eq!(prefix.test_inputs(next), None);
            assert_eq!(prefix.test_users(first), []);
            assert_eq!(prefix.test_users(second), []);
        };

        let tx = parent.start_transaction();
        add_definitions(&mut parent);
        check_inputs(&parent);
        parent.rollback_transaction(tx);
        check_rewound(&parent);

        add_definitions(&mut parent);
        check_inputs(&parent);
        let point = parent.arm_entry_checkpoint();
        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(point);
        assert_eq!(count, 4);
        check_inputs(solver);
        replay.finish();
        let (solver, count) = replay.restore(base);
        assert_eq!(count, 0);
        check_rewound(solver);
        replay.finish();
    }

    #[test]
    fn projected_layouts_use_active_bindings_and_source_input_ranges() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.fresh();
        let condition = parent.declare_const(Ty::Bool, info);
        let skipped = parent.fresh();
        let dynamic = parent.fresh();
        let fixed = parent.fresh();
        let absent = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        let define = |sym, exp| Event::Smt(Def::DefineConst(sym, exp), DefAttrs::default(), info);
        let events = [
            Arc::new(define(skipped, Var(condition))),
            Arc::new(define(dynamic, SignExtend(8, Box::new(Var(input))))),
            Arc::new(define(fixed, Extract(5, 2, Box::new(Var(input))))),
            Arc::new(define(absent, Concat(Box::new(Var(input)), Box::new(Var(input))))),
        ];
        let projection = error_snapshot::SnapshotBlocks::default().project(&events, &[0b1110]).unwrap();
        let point = |literal| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.set_tail(Arc::clone(&base.trace));
            trace.push_event(if literal {
                define(input, bits64(7, 8))
            } else {
                Event::Smt(Def::DeclareConst(input, Ty::BitVec(8)), DefAttrs::default(), info)
            });
            let prefix = trace.checkpoint(base.next_var);
            let mut trace = Trace::new();
            trace.checkpoints = prefix.num;
            trace.set_tail(prefix.trace);
            trace.set_projected(Some(Arc::clone(&projection)));
            trace.checkpoint(base.next_var)
        };
        let mut replay = ArmReplay::new(&ctx);
        for (point, count, expected) in [(point(true), 5, Some((16, 4))), (point(false), 4, Some((16, 8)))] {
            let (solver, appended) = replay.restore(point);
            assert_eq!(appended, count);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.test_layout(dynamic), expected);
            assert_eq!(index.test_layout(fixed), Some((4, 4)));
            assert_eq!(index.test_layout(absent), None);
            assert_eq!(index.test_inputs(skipped), None);
            assert_eq!(index.test_inputs(dynamic), Some(&[input][..]));
            assert_eq!(index.test_inputs(fixed), Some(&[input][..]));
            assert_eq!(index.test_inputs(absent), Some(&[input][..]));
            assert_eq!(index.test_users(input), [absent, fixed, dynamic]);
            assert_eq!(index.test_users(condition), []);
            replay.finish();
        }
    }

    #[test]
    fn replay_layouts_preserve_first_bindings_during_rebinding_and_rewind() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let fixed = parent.fresh();
        let absent = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        parent.add(Def::DefineConst(fixed, bits64(1, 8)));
        parent.add(Def::DefineConst(absent, Bool(false)));
        let first = parent.arm_entry_checkpoint();
        parent.add(Def::DefineConst(fixed, Bool(true)));
        parent.add(Def::DefineConst(absent, bits64(7, 8)));
        let rebound = parent.arm_entry_checkpoint();
        let mut replay = ArmReplay::new(&ctx);
        for (point, count, expected) in
            [(first.clone(), 2, Some((8, 2))), (rebound, 2, Some((8, 2))), (first, 0, Some((8, 2))), (base, 0, None)]
        {
            let (solver, appended) = replay.restore(point);
            assert_eq!(appended, count);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.test_layout(fixed), expected);
            assert_eq!(index.test_layout(absent), None);
            replay.finish();
        }
    }

    #[test]
    fn replay_self_reference_freezes_only_the_old_operand() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let first = parent.define_const(bits64(3, 8), info);
        let output = parent.define_const(bits64(2, 8), info);
        let base = parent.arm_entry_checkpoint();
        parent.add(Def::DefineConst(output, Var(first)));
        let non_self = parent.arm_entry_checkpoint();
        parent.add(Def::DefineConst(output, Var(output)));
        let bare = parent.arm_entry_checkpoint();
        parent.add(Def::DefineConst(output, Bvadd(Box::new(Var(output)), Box::new(bits64(4, 8)))));
        let nested = parent.arm_entry_checkpoint();
        let mut replay = ArmReplay::new(&ctx);
        for (point, count, self_references, value) in [
            (base.clone(), 2, false, 2),
            (non_self, 1, false, 3),
            (bare, 1, true, 3),
            (nested, 1, true, 7),
            (base, 0, false, 2),
        ] {
            let head = point.trace().as_ref().unwrap().sealed_head.as_ref().unwrap().clone();
            let (solver, appended) = replay.restore(point);
            assert_eq!(appended, count);
            let cache = head.replay_cache.get().unwrap();
            assert_eq!(cache.events.last().unwrap().self_references(), self_references);
            assert_eq!(solver.structural_i128(first), Some(3));
            assert_eq!(solver.structural_i128(output), Some(value));
            replay.finish();
        }
    }

    #[test]
    fn replay_self_referencing_guard_abbreviation_uses_old_ast_after_rewind() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = parent.define_const(Bool(false), info);
        let base = parent.arm_entry_checkpoint();
        parent.add_event(Event::Smt(
            Def::Assert(Eq(Box::new(Var(guard)), Box::new(Not(Box::new(Var(guard)))))),
            DefAttrs { attrs: 16 },
            info,
        ));
        let left = parent.arm_entry_checkpoint();
        let mut sibling = Solver::<B64>::from_checkpoint(&ctx, base.clone());
        sibling.add(Def::DefineConst(guard, Bool(true)));
        let right = sibling.arm_entry_checkpoint();
        let head = left.trace().as_ref().unwrap().sealed_head.as_ref().unwrap().clone();
        let mut replay = ArmReplay::new(&ctx);
        for (point, count, native, relation) in
            [(left.clone(), 2, false, true), (right, 1, true, true), (base, 0, false, false), (left, 1, false, true)]
        {
            let (solver, appended) = replay.restore(point);
            assert_eq!(appended, count);
            assert_eq!(solver.constant_binding(guard).unwrap().current_ast().get_bool_value(), Some(native));
            let mut relation_ast = solver.choice_guard(&Var(guard)).unwrap();
            relation_ast.simplify();
            assert_eq!(relation_ast.get_bool_value(), Some(relation));
            replay.finish();
        }
        assert!(head.replay_cache.get().unwrap().events[0].self_references());
    }

    #[test]
    fn copied_head_rebuilds_replay_cache_after_absorbing_projection() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_bitvector(8, info);
        let projected = parent.fresh();
        let output = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        let events = [Arc::new(Event::Smt(Def::DefineConst(projected, Var(input)), DefAttrs::default(), info))];
        let mut trace = Trace::new();
        trace.checkpoints = base.num;
        trace.set_tail(Arc::clone(&base.trace));
        trace.set_projected(error_snapshot::SnapshotBlocks::default().project(&events, &[0b1]));
        trace.push_event(Event::Smt(Def::DefineConst(output, Var(projected)), DefAttrs::default(), info));
        let point = trace.checkpoint(base.next_var);

        let mut replay = ArmReplay::new(&ctx);
        let (_, count) = replay.restore(point.clone());
        assert_eq!(count, 3);
        replay.finish();
        let original = Arc::clone(point.trace().as_ref().unwrap().sealed_head.as_ref().unwrap());
        assert_eq!(original.replay_cache.get().unwrap().events.len(), 1);
        assert!(Arc::strong_count(&original) > 1);

        let mut merged = point.clone();
        let trace = Arc::make_mut(&mut merged.trace).as_mut().unwrap();
        trace.mark_bitvector(projected);
        assert!(trace.projected.is_none());
        let head = trace.sealed_head.as_ref().unwrap();
        assert!(head.replay_cache.get().is_none());
        let Event::Smt(_, attrs, _) = &head.events[0] else { unreachable!() };
        assert!(attrs.is_sail_bitvector());
        assert_eq!(original.events.len(), 1);

        let (solver, count) = replay.restore(merged);
        assert_eq!(count, 2);
        let head = solver.trace.tail.as_ref().as_ref().unwrap().sealed_head.as_ref().unwrap();
        assert_eq!(head.replay_cache.get().unwrap().events.len(), 2);
        let prefix = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(prefix.test_inputs(projected), Some(&[input][..]));
        assert_eq!(prefix.test_inputs(output), Some(&[projected][..]));
        assert_eq!(prefix.test_users(input), [projected]);
        assert_eq!(prefix.test_users(projected), [output]);
        replay.finish();

        let mut copied = Arc::clone(&original);
        assert!(Arc::make_mut(&mut copied).replay_cache.get().is_none());
    }

    #[test]
    fn shared_projected_event_does_not_keep_old_block_alive() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let base = parent.arm_entry_checkpoint();
        let kept = Arc::new(Event::Smt(Def::Assert(Var(input)), DefAttrs::default(), info));
        let skipped = Arc::new(Event::Cycle);
        let skipped_weak = Arc::downgrade(&skipped);
        let left = error_snapshot::SnapshotBlocks::default().project(&[skipped, Arc::clone(&kept)], &[0b10]).unwrap();
        let old_block = Arc::downgrade(left.frozen());
        let right = error_snapshot::SnapshotBlocks::default().project(&[kept], &[0b1]).unwrap();
        assert!(!Arc::ptr_eq(left.frozen(), right.frozen()));
        let point = |selection| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.set_tail(Arc::clone(&base.trace));
            trace.set_projected(Some(selection));
            trace.checkpoint(base.next_var)
        };
        let left_point = point(left);
        let right_point = point(right);
        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(left_point.clone());
        assert_eq!(count, 2);
        let exp = solver.arm_entry_z3.desired[0].exp.deref() as *const Exp<Sym>;
        replay.finish();
        let (solver, count) = replay.restore(right_point);
        assert_eq!(count, 0);
        drop(left_point);
        assert_eq!(solver.arm_entry_z3.desired[0].exp.deref() as *const Exp<Sym>, exp);
        assert_eq!(solver.arm_entry_z3.desired[0].exp.deref(), &Var(input));
        assert_eq!(old_block.strong_count(), 0);
        assert_eq!(skipped_weak.strong_count(), 0);
        replay.finish();
    }

    #[test]
    fn projected_entry_exp_owner_is_direct_event_arc() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let base = parent.arm_entry_checkpoint();
        let event = Arc::new(Event::<B64>::Smt(Def::Assert(Var(input)), DefAttrs::default(), info));
        let event_weak = Arc::downgrade(&event);
        assert_eq!(Arc::strong_count(&event), 1);

        let mut blocks = error_snapshot::SnapshotBlocks::default();
        let mut trace = Trace::new();
        trace.checkpoints = base.num;
        trace.set_tail(Arc::clone(&base.trace));
        trace.set_projected(blocks.project(std::slice::from_ref(&event), &[0b1]));
        let point = trace.checkpoint(base.next_var);
        assert_eq!(Arc::strong_count(&event), 2);

        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(point);
        assert_eq!(count, 2);
        assert_eq!(Arc::strong_count(&event), 3);
        let exp = &solver.arm_entry_z3.desired[0].exp;
        let owned_event = exp.owner.as_ref().downcast_ref::<Event<B64>>().unwrap();
        assert!(std::ptr::eq(owned_event, event.as_ref()));
        let held = exp.clone();
        assert_eq!(Arc::strong_count(&event), 4);

        drop(blocks);
        drop(trace);
        drop(event);
        replay.finish();
        // finish 保留入口前缀，恢复到基准检查点后只剩独立持有的表达式。
        let (_, count) = replay.restore(base);
        assert_eq!(count, 0);
        assert_eq!(event_weak.strong_count(), 1);
        assert_eq!(&*held, &Var(input));
        replay.finish();
        drop(held);
        assert_eq!(event_weak.strong_count(), 0);
    }

    #[test]
    fn head_entry_expressions_keep_the_frozen_head_alive_after_rewind() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let base = parent.arm_entry_checkpoint();
        let defined = parent.define_const(Not(Box::new(Var(input))), info);
        parent.assert(Var(defined));
        let point = parent.arm_entry_checkpoint();
        let head = Arc::downgrade(point.trace().as_ref().unwrap().sealed_head.as_ref().unwrap());
        drop(parent);

        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(point);
        assert_eq!(count, 3);
        assert_eq!(&*solver.decls[&defined].deferred_exp(), &Not(Box::new(Var(input))));
        let assertion = solver.arm_entry_z3.desired[0].exp.clone();
        assert_eq!(solver.check_sat_with(&Var(input), info), SmtResult::Unsat);
        replay.finish();

        let (_, count) = replay.restore(base);
        assert_eq!(count, 0);
        assert_eq!(&*assertion, &Var(defined));
        assert_eq!(head.strong_count(), 1);
        drop(assertion);
        assert_eq!(head.strong_count(), 0);
        replay.finish();
    }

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
            assert_eq!(handles.len(), 2);
            assert!(handles.iter().all(|exp| std::ptr::eq(&***exp, definition)));
            let cached = head.replay_cache.get().unwrap();
            let prefix = solver.finite_prefix.as_ref().unwrap();
            let inputs = prefix.test_inputs(output).unwrap();
            assert_eq!(inputs, [input, other]);
            assert!(std::ptr::eq(inputs.as_ptr(), cached.inputs.as_ptr()));
            assert_eq!(prefix.test_users(input), [output, initial]);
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
    fn projected_siblings_reuse_constant_symbols() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = parent.define_const(smtlib::bits64(2, 8), info);
        let t = parent.fresh();
        let y = parent.fresh();
        let base = parent.arm_entry_checkpoint();

        let add = |input, offset| Bvadd(Box::new(Var(input)), Box::new(smtlib::bits64(offset, 8)));
        let define = |symbol, exp| Arc::new(Event::Smt(Def::DefineConst(symbol, exp), DefAttrs::default(), info));
        let events = [define(t, add(x, 1)), define(y, add(t, 1)), define(t, add(x, 3)), define(y, add(t, 1))];
        let mut blocks = error_snapshot::SnapshotBlocks::default();
        let mut point = |mask| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.set_tail(Arc::clone(&base.trace));
            trace.set_projected(Some(blocks.project(&events, &[mask]).unwrap()));
            trace.checkpoint(base.next_var)
        };
        let left = point(0b0011);
        let right = point(0b1100);

        let mut replay = ArmReplay::new(&ctx);
        let initial_translations = ARM_ENTRY_CONST_TRANSLATIONS.get();
        let observations = [left.clone(), right, left].map(|point| {
            let (solver, count) = replay.restore(point);
            let value = solver.structural_i128(y);
            let translations = ARM_ENTRY_CONST_TRANSLATIONS.get() - initial_translations;
            replay.finish();
            (count, value, translations)
        });
        assert_eq!(observations, [(3, Some(4), 3), (2, Some(6), 5), (2, Some(4), 7)]);
    }

    #[test]
    fn common_arm_events_skips_shared_projection_ancestor_and_matching_blocks() {
        let block = error_snapshot::BLOCK;
        let events: Vec<_> = (0..3 * block).map(|_| Arc::new(Event::<B64>::Cycle)).collect();
        let mut blocks = error_snapshot::SnapshotBlocks::default();
        let left = blocks.project(&events, &[0b101, 0b1010, 0b011]).unwrap();
        // 临时投影替换中间块的缓存条目，使右臂独立创建同掩码段。
        let detour = blocks.project(&events, &[0b101, 0b0101, 0b011]).unwrap();
        let right = blocks.project(&events, &[0b101, 0b1010, 0b101]).unwrap();
        let (left_middle, right_middle) = (left.blocks().nth(1).unwrap(), right.blocks().nth(1).unwrap());
        assert!(!std::ptr::eq(left_middle, right_middle));
        assert!(Arc::ptr_eq(left_middle.frozen(), right_middle.frozen()));
        assert!(std::ptr::eq(left.blocks().nth(2).unwrap(), right.blocks().nth(2).unwrap()));
        drop(detour);

        let check = |left: &Trace<B64>, right: &Trace<B64>, expected| {
            let baseline = left.local_events().zip(right.local_events()).take_while(|(a, b)| std::ptr::eq(*a, *b));
            assert_eq!(baseline.count(), expected);
            assert_eq!(left.common_arm_events(right), expected);
            assert_eq!(right.common_arm_events(left), expected);
        };
        let trace = |projection| {
            let mut trace = Trace::new();
            trace.set_projected(projection);
            trace
        };
        check(&trace(Some(left)), &trace(Some(right)), 5);

        let mut left = trace(blocks.project(&events, &[0b101, 0, 0]));
        let moved = [Arc::clone(&events[1]), Arc::clone(&events[0]), Arc::clone(&events[2])];
        let mut right = trace(error_snapshot::SnapshotBlocks::default().project(&moved, &[0b110]));
        assert!(!Arc::ptr_eq(left.projected.as_ref().unwrap().frozen(), right.projected.as_ref().unwrap().frozen()));
        left.push_event(Event::Cycle);
        let left = left.seal();
        right.memory_events += left.sealed_head.as_ref().unwrap().memory_events;
        right.sealed_head = left.sealed_head.clone();
        check(&left, &right, 3);

        right.set_projected(blocks.project(&events, &[0b101, 0b010, 0]));
        check(&left, &right, 2);
        right.set_projected(None);
        check(&left, &right, 0);

        let prefix = left.sealed_head.clone();
        let mut left = left;
        let prefix_memory_events = prefix.as_ref().unwrap().memory_events;
        left.memory_events += prefix_memory_events;
        right.memory_events += prefix_memory_events;
        left.head_prefix = prefix.clone();
        right.head_prefix = prefix;
        assert_eq!(left.head_events().zip(right.head_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count(), 1);
        assert_eq!(left.common_arm_events(&right), 1);
    }

    #[test]
    fn common_arm_events_distinguishes_value_equal_distinct_event_allocations() {
        let trace = || {
            let mut trace = Trace::new();
            trace.set_projected(
                error_snapshot::SnapshotBlocks::default().project(&[Arc::new(Event::<B64>::Cycle)], &[1]),
            );
            trace
        };
        let (left, right) = (trace(), trace());
        assert_eq!(left.local_events().zip(right.local_events()).take_while(|(a, b)| std::ptr::eq(*a, *b)).count(), 0);
        assert_eq!(left.common_arm_events(&right), 0);
    }

    #[test]
    fn entry_projection_shares_cache_across_masks() {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(mem::size_of::<EventReplayMeta>(), 24);
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut parent = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = parent.declare_const(Ty::Bool, info);
        let guard = parent.declare_const(Ty::Bool, info);
        let output = parent.fresh();
        let variable = parent.fresh();
        let complex = parent.fresh();
        let base = parent.arm_entry_checkpoint();
        let events = [
            Arc::new(Event::Cycle),
            Arc::new(Event::Smt(Def::DefineConst(output, Var(input)), DefAttrs::default(), info)),
            Arc::new(Event::Smt(
                Def::Assert(Eq(Box::new(Var(guard)), Box::new(Not(Box::new(Var(input)))))),
                DefAttrs { attrs: 16 },
                info,
            )),
            Arc::new(Event::Smt(
                Def::DefineConst(variable, Ite(Box::new(Var(guard)), Box::new(Var(input)), Box::new(Var(guard)))),
                DefAttrs::default().join_choice(),
                info,
            )),
            Arc::new(Event::Smt(
                Def::DefineConst(
                    complex,
                    Ite(Box::new(Not(Box::new(Var(guard)))), Box::new(Var(guard)), Box::new(Var(input))),
                ),
                DefAttrs::default().join_choice(),
                info,
            )),
            Arc::new(Event::Cycle),
        ];
        let mut blocks = error_snapshot::SnapshotBlocks::default();
        let left = blocks.project(&events, &[0b001111]).unwrap();
        let right = blocks.project(&events, &[0b110101]).unwrap();
        assert!(Arc::ptr_eq(left.frozen(), right.frozen()));
        assert!(left.frozen().replay_cache.get().is_none());
        let point = |selection| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.set_tail(Arc::clone(&base.trace));
            trace.set_projected(Some(selection));
            trace.checkpoint(base.next_var)
        };
        let left_point = point(Arc::clone(&left));
        let right_point = point(right);
        let mut replay = ArmReplay::new(&ctx);
        let (solver, count) = replay.restore(left_point);
        assert_eq!(count, 6);
        let Event::Smt(Def::Assert(exp), ..) = events[2].as_ref() else { unreachable!() };
        let deferred = solver.decls[&guard].join.test_entry_expressions().next().unwrap();
        assert!(std::ptr::eq(&**deferred, abbreviation_parts(exp).1));
        let cache = left.frozen().replay_cache.get().unwrap();
        let zero = Sym::from_u32(0);
        assert_eq!(
            cache
                .events
                .iter()
                .enumerate()
                .map(|(index, meta)| (meta.join_shape, meta.guard_symbol, &cache.inputs[cache.input_range(index)]))
                .collect::<Vec<_>>(),
            [
                (JoinReplayShape::None, zero, &[][..]),
                (JoinReplayShape::Relation, zero, &[input][..]),
                (JoinReplayShape::None, zero, &[input][..]),
                (JoinReplayShape::VariableGuard, guard, &[guard, input][..]),
                (JoinReplayShape::ComplexGuard, zero, &[guard, input][..]),
                (JoinReplayShape::None, zero, &[][..]),
            ]
        );
        let prefix = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(prefix.test_inputs(output), Some(&[input][..]));
        assert_eq!(prefix.test_inputs(variable), Some(&[guard, input][..]));
        assert!(std::ptr::eq(prefix.test_inputs(output).unwrap().as_ptr(), cache.inputs.as_ptr()));
        assert!(!solver.has_join_selector(output));
        assert!(solver.has_join_choice(variable));
        let mut selection = solver.live_branch_selection(&Var(guard), true);
        assert_eq!(solver.select_join_symbol(variable, &mut selection), input);
        replay.finish();
        let (solver, count) = replay.restore(right_point.clone());
        assert_eq!(count, 3);
        assert!(std::ptr::eq(&*solver.arm_entry_z3.desired[0].exp, exp));
        let prefix = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(prefix.test_inputs(output), None);
        assert_eq!(prefix.test_inputs(variable), None);
        assert_eq!(prefix.test_inputs(complex), Some(&[guard, input][..]));
        assert_eq!(prefix.test_users(input), [complex]);
        assert!(std::ptr::eq(
            prefix.test_inputs(complex).unwrap().as_ptr(),
            cache.inputs[cache.input_range(4)].as_ptr()
        ));
        assert!(solver.has_join_choice(complex));
        let mut selection = solver.live_branch_selection(&Var(guard), true);
        assert_eq!(solver.select_join_symbol(complex, &mut selection), input);
        replay.finish();
        let (_, count) = replay.restore(right_point);
        assert_eq!(count, 0);
        replay.finish();
    }
}
