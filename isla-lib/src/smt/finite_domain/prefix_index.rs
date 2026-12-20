use super::scalar::{ArmFacts, ScalarLayout, UnresolvedLayout};
use super::*;
use crate::smt::arm_replay::ReplayDefinition;
use std::cell::OnceCell;
use std::collections::hash_map::Entry;
use std::ops::Range;
use std::rc::Rc;

pub(in crate::smt) const BUFFERED: usize = usize::MAX;
const ORDINARY_PROJECTION_AST_WATERMARK: usize = 32_768;

// 已发布的段号在建检查点后保持不变；缓冲区使用单独的段号。
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Position(usize, usize);

// 即使是缓冲段，偏移也必须能索引事件，因此最大偏移可以标记空槽。
const UNBOUND: Position = Position(BUFFERED, usize::MAX);

type GuardBounds = HashMap<Sym, Option<Arc<Vec<Exp<Sym>>>>>;

pub(in crate::smt) enum DefinitionInputs {
    Local(Box<[Sym]>),
    Replay { symbols: Rc<Arc<[Sym]>>, range: Range<usize> },
}

impl DefinitionInputs {
    fn local(exp: &Exp<Sym>) -> Self {
        let mut inputs = Vec::new();
        append_direct_inputs(exp, &mut inputs);
        Self::Local(inputs.into_boxed_slice())
    }
}

impl AsRef<[Sym]> for DefinitionInputs {
    fn as_ref(&self) -> &[Sym] {
        match self {
            Self::Local(inputs) => inputs,
            Self::Replay { symbols, range } => &symbols[range.clone()],
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Slice {
    source: Sym,
    high: u32,
    low: u32,
}

// 允许别名与嵌套切片。复杂定义以所属符号为起点，保留绑定身份。
pub(super) fn narrow_slice<'a>(exp: &'a Exp<Sym>, definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>) -> Option<Slice> {
    let Exp::Extract(high, low, source) = exp else { return None };
    let (mut high, mut low) = (*high, *low);
    if high.checked_sub(low)? >= 4 {
        return None;
    }
    let mut source = &**source;
    for _ in 0..16 {
        match source {
            Exp::Var(sym) => match definition(*sym) {
                Some(alias @ (Exp::Var(_) | Exp::Extract(..))) => source = alias,
                _ => return Some(Slice { source: *sym, high, low }),
            },
            Exp::Extract(parent_high, parent_low, parent) if high <= parent_high.checked_sub(*parent_low)? => {
                high += parent_low;
                low += parent_low;
                source = parent;
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn slice_comparison<'a>(
    mut exp: &'a Exp<Sym>,
    resolve: impl Fn(&'a Exp<Sym>) -> &'a Exp<Sym>,
    definition: impl Fn(Sym) -> Option<&'a Exp<Sym>>,
) -> Option<(Slice, B64, bool)> {
    let mut equal = true;
    let (lhs, rhs) = loop {
        match resolve(exp) {
            Exp::Not(inner) => {
                equal = !equal;
                exp = inner;
            }
            Exp::Eq(lhs, rhs) => break (lhs, rhs),
            Exp::Neq(lhs, rhs) => {
                equal = !equal;
                break (lhs, rhs);
            }
            _ => return None,
        }
    };
    [(lhs, rhs), (rhs, lhs)].into_iter().find_map(|(field, value)| {
        let slice = narrow_slice(resolve(field), &definition)?;
        let Exp::Bits64(value) = constant(resolve(value))? else { return None };
        (value.len() == slice.high - slice.low + 1).then_some((slice, value, equal))
    })
}

fn slice_exclusion(exp: &Exp<Sym>) -> Option<(Slice, B64)> {
    let excluded = |exp| match slice_comparison(exp, |exp| exp, |_| None) {
        Some((slice, value, false)) => Some((slice, value)),
        _ => None,
    };
    if let Exp::Or(lhs, rhs) = exp {
        // 前态的常量配置条件仍保留在原公式里。仅在另一侧恒假时登记排除。
        [(lhs, rhs), (rhs, lhs)].into_iter().find_map(|(candidate, condition)| {
            let fact = excluded(candidate)?;
            (ground::eval_assertion(condition, |_| None, |_| None) == Some(false)).then_some(fact)
        })
    } else {
        excluded(exp)
    }
}

struct ScalarUpperBound {
    definition: Position,
    proof_assertions: usize,
    candidates: Vec<Exp<Sym>>,
}

type DefinitionProjection = (Exp<Sym>, Option<Exp<Sym>>);
type AffectedDefinitions = (Box<[Sym]>, Arc<ahash::AHashSet<Sym>>);

const NO_EDGE: u32 = u32::MAX;

struct UserEdge {
    output: Sym,
    previous: u32,
}

#[derive(Default)]
struct AssertionInputs {
    symbols: Vec<Sym>,
    ranges: Vec<Range<usize>>,
}

impl AssertionInputs {
    fn push(&mut self, exp: &Exp<Sym>) {
        self.ranges.push(append_direct_inputs(exp, &mut self.symbols));
    }

    fn truncate(&mut self, len: usize) {
        self.ranges.truncate(len);
        self.symbols.truncate(self.ranges.last().map_or(0, |range| range.end));
    }
}

pub(in crate::smt) struct PrefixIndex<'ctx> {
    pub(super) arm_facts: RefCell<ArmFacts>,
    pub(super) layouts: ahash::AHashMap<Sym, ScalarLayout>,
    symbols: Vec<Position>,
    definition_inputs: Vec<Option<DefinitionInputs>>,
    user_heads: Vec<u32>,
    user_edges: Vec<UserEdge>,
    affected_definitions: RefCell<Option<AffectedDefinitions>>,
    abbreviations: ahash::AHashMap<Sym, Position>,
    symbol_upper_bounds: RefCell<HashMap<Sym, ScalarUpperBound>>,
    rebindings: usize,
    // 守卫和断言不改变定义。符号绑定回退或重绑时统一清空。
    pub(super) definitions: RefCell<HashMap<Sym, Vec<DefinitionProjection>>>,
    bounds: RefCell<HashMap<Sym, (usize, Bound)>>,
    guard_bounds: RefCell<Vec<GuardBounds>>,
    assertions: Vec<Position>,
    assertion_inputs: AssertionInputs,
    guard_inputs: AssertionInputs,
    bound_index: bound_index::BoundIndex,
    guard_shapes: ahash::AHashMap<Sym, [bound_index::Shape; 2]>,
    slice_exclusions: HashMap<Slice, Vec<(Position, B64)>>,
    bool_symbols: Vec<(Position, Sym)>,
    pub(super) projection: RefCell<ProjectionCache>,
    pub(super) rewrites: rewrites::ScopedRewriteCache<'ctx>,
    pub(super) domains: RefCell<HashMap<DomainKey, FiniteDomain>>,
    pub(super) retry_bound: Option<Box<OperandBound>>,
    // 仅用于排列谓词反证的候选。守卫变化后仍要逐项检查当前前缀。
    pub(super) last_assignment: RefCell<HashMap<Sym, Exp<Sym>>>,
    pub(super) asts: ProjectionAsts<'ctx>,
    pub(super) ordinary_asts: ProjectionAsts<'ctx>,
    pub(super) branch: RefCell<Option<BranchCandidates>>,
}

pub(super) struct ProjectedAssertion {
    pub(super) assignments: Vec<(Sym, Exp<Sym>)>,
    pub(super) saw_floating_point: bool,
    pub(super) excluded: bool,
}

#[derive(Default)]
pub(super) struct ProjectedAssertions {
    entries: HashMap<usize, Vec<ProjectedAssertion>>,
    insertion_order: VecDeque<usize>,
}

impl ProjectedAssertions {
    pub(super) fn get(&self, index: usize) -> Option<&[ProjectedAssertion]> {
        self.entries.get(&index).map(Vec::as_slice)
    }

    pub(super) fn insert(&mut self, index: usize, projection: ProjectedAssertion) {
        const MAX_POSITIONS: usize = 4_096;
        match self.entries.entry(index) {
            Entry::Occupied(mut entry) => {
                // 位置内保留最近八种赋值，写入已有位置时沿用其插入顺序。
                let entries = entry.get_mut();
                if entries.len() == 8 {
                    entries.remove(0);
                }
                entries.push(projection);
            }
            Entry::Vacant(entry) => {
                entry.insert(vec![projection]);
                if self.entries.len() > MAX_POSITIONS {
                    let oldest = self.insertion_order.pop_front().unwrap();
                    self.entries.remove(&oldest).unwrap();
                }
                self.insertion_order.push_back(index);
            }
        }
    }

    pub(super) fn retain_prefix(&mut self, preserve: usize) {
        let before = self.entries.len();
        self.entries.retain(|&index, _| index < preserve);
        if self.entries.len() != before {
            self.insertion_order.retain(|&index| index < preserve);
        }
    }
}

#[derive(Default)]
pub(super) struct ProjectionCache {
    pub(super) projected: ProjectedAssertions,
    pub(super) assertions: Vec<Option<Z3_ast>>,
    complete_assertions: usize,
    loop_slice: Option<SolverTransaction>,
    pub(super) visible_assertions: Vec<usize>,
    pub(super) guards: Vec<Option<Z3_ast>>,
    pub(super) ordinary: ProjectionLayer,
    pub(super) active: ProjectionLayer,
}

#[cfg(test)]
thread_local! {
    pub(super) static ORDINARY_ANCHOR_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static DEFINITION_DEPENDENCY_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static AFTER_SPARSE_GUARD: std::cell::Cell<Option<fn()>> = const { std::cell::Cell::new(None) };
}

#[derive(Default)]
pub(super) struct ProjectionLayer {
    pub(super) anchors: ProjectionAnchors,
}

#[derive(Default)]
pub(super) struct ProjectionAnchors {
    graph: Rc<RefCell<projection::AssertionGraph>>,
    facts: HashMap<Z3_ast, AnchorFacts>,
    insertion_order: VecDeque<(Z3_ast, Option<Z3_ast>)>,
}

impl ProjectionAnchors {
    #[cfg(test)]
    pub(super) fn test_entry_counts(&self) -> (usize, usize) {
        (self.facts.values().map(|facts| facts.candidates.len()).sum(), self.insertion_order.len())
    }

    pub(super) fn get_or_insert(&mut self, owners: &ProjectionAsts, anchor: &Ast, is_guard: bool) -> &mut AnchorFacts {
        let key = anchor.z3_ast;
        self.facts.entry(key).or_insert_with(|| {
            if is_guard {
                owners.keep(anchor.clone());
            } else {
                owners.keep_stable(anchor.clone());
                self.insertion_order.push_back((key, None));
            }
            AnchorFacts {
                projection: AnchorProjection::new(Rc::clone(&self.graph)),
                indexed: 0,
                related: Vec::new(),
                candidates: HashMap::new(),
                queued_anchor: !is_guard,
            }
        })
    }

    fn evict_ordinary(&mut self, owners: &ProjectionAsts) {
        while owners.retained_count() > ORDINARY_PROJECTION_AST_WATERMARK {
            let (anchor, candidate) = self.insertion_order.pop_front().expect("超水位的普通投影必须有待淘汰的条目");
            let Entry::Occupied(mut entry) = self.facts.entry(anchor) else {
                unreachable!("投影队列必须对应活跃锚点")
            };
            let facts = entry.get_mut();
            if let Some(candidate) = candidate {
                facts.candidates.remove(&candidate).expect("投影队列必须对应活跃候选");
                owners.release_stable(candidate);
            } else {
                facts.queued_anchor = false;
            }
            // 候选共享锚点的依赖索引，最后一个使用方淘汰后才释放锚点。
            if !facts.queued_anchor && facts.candidates.is_empty() {
                entry.remove();
                owners.release_stable(anchor);
            }
        }
    }

    fn retain_prefix(&mut self, owners: &ProjectionAsts, preserve: usize) {
        let mut removed_candidates = false;
        self.facts.retain(|&anchor, facts| {
            // 依赖索引含有被删根的子节点，先丢掉裸指针再释放根引用。
            facts.projection.clear();
            facts.candidates.retain(|&candidate, check| match check {
                BranchCheck::ExcludedAt(index) if *index >= preserve => {
                    removed_candidates = true;
                    owners.release_stable(candidate);
                    false
                }
                BranchCheck::ExcludedAt(_) => true,
                BranchCheck::Checked(count) => {
                    // 下方会清空 related 并把 indexed 归零，检查游标必须同步归零，避免后续切片越界。
                    *count = 0;
                    true
                }
            });
            facts.indexed = 0;
            facts.related.clear();
            if !facts.queued_anchor && facts.candidates.is_empty() {
                owners.release_stable(anchor);
                return false;
            }
            true
        });
        if removed_candidates {
            self.insertion_order.retain(|&(anchor, candidate)| {
                candidate.is_none_or(|candidate| {
                    self.facts.get(&anchor).is_some_and(|facts| facts.candidates.contains_key(&candidate))
                })
            });
        }
    }
}

pub(super) struct AnchorFacts {
    pub(super) projection: AnchorProjection,
    indexed: usize,
    related: Vec<(usize, Z3_ast)>,
    candidates: HashMap<Z3_ast, BranchCheck>,
    queued_anchor: bool,
}

pub(super) struct BranchAnchor<'ast, 'ctx> {
    ast: &'ast Ast<'ctx>,
    required_input: Option<Sym>,
}

#[derive(Clone, Copy)]
enum BranchCheck {
    ExcludedAt(usize),
    Checked(usize),
}

// 与 ConstBinding 相同，接管 Ast 的引用，由原 Context 释放。
// 可变容器只存原生句柄，故 Solver 仍可借给生命周期较短的 Model。
pub(super) struct ProjectionAsts<'ctx> {
    pub(super) ctx: &'ctx Context,
    refs: RefCell<HashSet<Z3_ast>>,
    stable: RefCell<HashMap<Z3_ast, usize>>,
}

impl<'ctx> ProjectionAsts<'ctx> {
    pub(super) fn new(ctx: &'ctx Context) -> Self {
        Self { ctx, refs: Default::default(), stable: Default::default() }
    }

    pub(super) fn retain(&self, key: Z3_ast) {
        if self.refs.borrow_mut().insert(key) {
            unsafe { Z3_inc_ref(self.ctx.z3_ctx, key) };
        }
    }

    pub(super) fn retained_count(&self) -> usize {
        self.refs.borrow().len() + self.stable.borrow().len()
    }

    pub(super) fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::map_bytes;
        map_bytes::<Z3_ast, ()>(self.refs.borrow().capacity())
            + map_bytes::<Z3_ast, usize>(self.stable.borrow().capacity())
    }

    pub(super) fn keep(&self, ast: Ast<'_>) -> Z3_ast {
        assert!(std::ptr::eq(self.ctx, ast.ctx));
        let key = ast.z3_ast;
        if self.refs.borrow_mut().insert(key) {
            std::mem::forget(ast);
        }
        key
    }

    pub(super) fn get(&self, key: Z3_ast) -> Ast<'ctx> {
        assert!(self.refs.borrow().contains(&key) || self.stable.borrow().contains_key(&key));
        unsafe { Z3_inc_ref(self.ctx.z3_ctx, key) };
        Ast { ctx: self.ctx, z3_ast: key }
    }

    fn keep_stable(&self, ast: Ast<'_>) -> Z3_ast {
        assert!(std::ptr::eq(self.ctx, ast.ctx));
        let key = ast.z3_ast;
        let mut roots = self.stable.borrow_mut();
        let count = roots.entry(key).or_default();
        if *count == 0 {
            std::mem::forget(ast);
        }
        *count += 1;
        key
    }

    fn release_stable(&self, key: Z3_ast) {
        let mut roots = self.stable.borrow_mut();
        let count = roots.get_mut(&key).expect("缓存条目必须持有 AST 引用");
        *count -= 1;
        if *count == 0 {
            roots.remove(&key);
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, key) };
        }
    }

    pub(super) fn release_all(&self) {
        for key in self.refs.borrow_mut().drain() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, key) };
        }
    }

    fn release_stable_all(&self) {
        for (key, _) in self.stable.borrow_mut().drain() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, key) };
        }
    }

    #[cfg(test)]
    pub(super) fn stable_references(&self, key: Z3_ast) -> usize {
        self.stable.borrow().get(&key).copied().unwrap_or_default()
    }
}

impl Drop for ProjectionAsts<'_> {
    fn drop(&mut self) {
        self.release_all();
        self.release_stable_all();
    }
}

pub(super) struct BranchCandidates {
    pub(super) predicate: Exp<Sym>,
    pub(super) subjects: Vec<Option<Vec<Candidate>>>,
}

pub(super) struct Candidate {
    pub(super) value: Exp<Sym>,
    pub(super) excluded: Option<bool>,
}

#[derive(Clone, Copy)]
pub(in crate::smt) struct PrefixRewindAction {
    pub(in crate::smt) sym: Sym,
    pub(in crate::smt) kind: u8,
}

impl PrefixRewindAction {
    pub(in crate::smt) const NONE: Self = Self { sym: Sym { id: 0 }, kind: 0 };
    const DECLARE_BINDING: u8 = 1;
    const DEFINE_BINDING: u8 = 2;
    const GUARD_ABBREVIATION: u8 = 4;
    const VALUE_ABBREVIATION: u8 = 8;
    const GUARD_VALUE_ABBREVIATION: u8 = Self::GUARD_ABBREVIATION | Self::VALUE_ABBREVIATION;

    fn abbreviation(sym: Sym, attrs: DefAttrs) -> Self {
        let guard = u8::from(attrs.is_guard_abbreviation()) * Self::GUARD_ABBREVIATION;
        let value = u8::from(attrs.is_value_abbreviation()) * Self::VALUE_ABBREVIATION;
        Self { sym, kind: guard | value }
    }
}

fn binding<B>(event: &Event<B>) -> Option<(PrefixRewindAction, bool)> {
    match event {
        Event::Smt(Def::DeclareConst(sym, ty), ..) => {
            Some((PrefixRewindAction { sym: *sym, kind: PrefixRewindAction::DECLARE_BINDING }, matches!(ty, Ty::Bool)))
        }
        Event::Smt(Def::DeclareFun(sym, ..), ..) => {
            Some((PrefixRewindAction { sym: *sym, kind: PrefixRewindAction::DECLARE_BINDING }, false))
        }
        Event::Smt(Def::DefineConst(sym, _), ..) => {
            Some((PrefixRewindAction { sym: *sym, kind: PrefixRewindAction::DEFINE_BINDING }, false))
        }
        _ => None,
    }
}

fn trim_dense_tail<T>(slots: &mut Vec<T>, retained: impl FnMut(&T) -> bool) {
    let len = slots.iter().rposition(retained).map_or(0, |last| last + 1);
    if len < slots.len() {
        slots.truncate(len);
        shrink_sparse_capacity(slots);
    }
}

fn shrink_sparse_capacity<T>(entries: &mut Vec<T>) {
    // 常规臂切换保留容量，供下一臂复用。
    let target = entries.len().saturating_mul(2);
    if entries.capacity() > target.max(2048) {
        entries.shrink_to(target.max(1024));
    }
}

impl<'ctx> PrefixIndex<'ctx> {
    pub(super) fn abbreviation_shape(&self, sym: Sym, negated: bool) -> Option<&bound_index::Shape> {
        self.guard_shapes.get(&sym).map(|pair| &pair[usize::from(negated)])
    }

    pub(super) fn has_binding(&self, sym: Sym) -> bool {
        self.symbol_position(sym).is_some()
    }

    fn symbol_position(&self, sym: Sym) -> Option<Position> {
        self.symbols.get(sym.id as usize).copied().filter(|&position| position != UNBOUND)
    }

    fn definition_inputs(&self, output: Sym) -> Option<&[Sym]> {
        self.definition_inputs.get(output.id as usize)?.as_ref().map(DefinitionInputs::as_ref)
    }

    fn definition_users(&self, input: Sym) -> impl Iterator<Item = Sym> + '_ {
        let mut head = self.user_heads.get(input.id as usize).copied().unwrap_or(NO_EDGE);
        std::iter::from_fn(move || {
            if head == NO_EDGE {
                return None;
            }
            let edge = &self.user_edges[head as usize];
            head = edge.previous;
            Some(edge.output)
        })
    }

    /// 收集具有相同切片排除条件的输入，按声明顺序供独立见证查询试值。
    pub(in crate::smt) fn repeated_field_inputs(&self) -> Vec<Sym> {
        const MIN_GROUP: usize = 8;
        if self.rebindings != 0 || self.slice_exclusions.len() < MIN_GROUP {
            return Vec::new();
        }
        let mut groups = std::collections::BTreeMap::<_, Vec<Sym>>::new();
        for (slice, exclusions) in &self.slice_exclusions {
            if self.definition_inputs(slice.source).is_some() || exclusions.iter().any(|(_, v)| v.lower_u64() == 0) {
                continue;
            }
            let excluded = exclusions.iter().map(|(_, v)| v.lower_u64()).min().unwrap();
            groups.entry((slice.high, slice.low, excluded)).or_default().push(slice.source);
        }
        let mut inputs = groups.into_values().max_by_key(Vec::len).unwrap_or_default();
        if inputs.len() < MIN_GROUP {
            return Vec::new();
        }
        inputs.sort_unstable_by_key(|sym| sym.id);
        inputs
    }

    pub(in crate::smt) fn new(ctx: &'ctx Context) -> Self {
        Self {
            arm_facts: Default::default(),
            layouts: Default::default(),
            symbols: Default::default(),
            definition_inputs: Default::default(),
            user_heads: Default::default(),
            user_edges: Default::default(),
            affected_definitions: RefCell::default(),
            abbreviations: Default::default(),
            symbol_upper_bounds: Default::default(),
            rebindings: 0,
            definitions: RefCell::default(),
            bounds: Default::default(),
            guard_bounds: RefCell::default(),
            assertions: Vec::new(),
            assertion_inputs: Default::default(),
            guard_inputs: Default::default(),
            bound_index: Default::default(),
            guard_shapes: Default::default(),
            slice_exclusions: Default::default(),
            bool_symbols: Vec::new(),
            projection: RefCell::default(),
            asts: ProjectionAsts::new(ctx),
            ordinary_asts: ProjectionAsts::new(ctx),
            domains: Default::default(),
            retry_bound: None,
            last_assignment: Default::default(),
            rewrites: rewrites::ScopedRewriteCache::new(ctx),
            branch: RefCell::default(),
        }
    }

    fn record_inputs(&mut self, output: Sym, inputs: DefinitionInputs) {
        self.affected_definitions.get_mut().take();
        for &input in inputs.as_ref() {
            let id = input.id as usize;
            if id >= self.user_heads.len() {
                self.user_heads.resize(id + 1, NO_EDGE);
            }
            let edge_index = self.user_edges.len();
            assert!(edge_index < NO_EDGE as usize, "反向用户边编号溢出");
            let head = &mut self.user_heads[id];
            self.user_edges.push(UserEdge { output, previous: *head });
            *head = edge_index as u32;
        }
        let id = output.id as usize;
        if id >= self.definition_inputs.len() {
            self.definition_inputs.resize_with(id + 1, || None);
        }
        assert!(self.definition_inputs[id].replace(inputs).is_none());
    }

    fn remove_inputs(&mut self, output: Sym) {
        self.affected_definitions.get_mut().take();
        let inputs = self.definition_inputs[output.id as usize].take().expect("定义必须已登记直接输入");
        // 定义依事件顺序追加，每个定义的边依直接输入顺序追加。
        for input in inputs.as_ref().iter().rev() {
            let edge = self.user_edges.pop().expect("定义必须已登记反向用户边");
            let head = &mut self.user_heads[input.id as usize];
            assert_eq!(edge.output, output, "定义须按相反顺序撤销");
            assert_eq!(*head as usize, self.user_edges.len(), "撤销的反向用户边必须位于链头");
            *head = edge.previous;
        }
    }

    #[cfg(test)]
    pub(in crate::smt) fn test_inputs(&self, output: Sym) -> Option<&[Sym]> {
        self.definition_inputs(output)
    }

    #[cfg(test)]
    pub(in crate::smt) fn test_users(&self, input: Sym) -> Vec<Sym> {
        self.definition_users(input).collect()
    }

    pub(in crate::smt) fn push<B: BV>(
        &mut self,
        segment: usize,
        offset: usize,
        event: &Event<B>,
        trace: &TraceEvents<'_, B>,
        buffered: &[Arc<Event<B>>],
        replay: Option<ReplayDefinition>,
    ) -> PrefixRewindAction {
        #[cfg(test)]
        PREFIX_EVENT_VISITS.set(PREFIX_EVENT_VISITS.get() + 1);
        let position = Position(segment, offset);
        let action = if let Some((action, boolean)) = binding(event) {
            let sym = action.sym;
            let id = sym.id as usize;
            if id >= self.symbols.len() {
                self.symbols.resize(id + 1, UNBOUND);
            }
            if self.symbols[id] == UNBOUND {
                self.symbols[id] = position;
                let layout = match event {
                    Event::Smt(Def::DeclareConst(_, Ty::BitVec(width)), ..) => Some(ScalarLayout::full(*width)),
                    Event::Smt(Def::DefineConst(_, exp), ..) => {
                        let (inputs, layout) = match replay {
                            Some(replay) => (replay.inputs, replay.layout),
                            None => (DefinitionInputs::local(exp), Err(UnresolvedLayout::Dynamic)),
                        };
                        self.record_inputs(sym, inputs);
                        match layout {
                            Ok(fixed) => Some(fixed),
                            Err(UnresolvedLayout::Absent) => None,
                            Err(UnresolvedLayout::Dynamic) => ScalarLayout::definition(exp, &self.layouts),
                        }
                    }
                    _ => None,
                };
                if let Some(layout) = layout {
                    self.layouts.insert(sym, layout);
                }
            } else {
                self.rebindings += 1;
                self.invalidate_candidates();
            }
            if boolean {
                self.domains.get_mut().clear();
                self.bool_symbols.push((position, sym));
            }
            action
        } else if let Event::Smt(Def::Assert(exp), attrs, _) = event {
            let abbreviation = attrs.is_abbreviation().then(|| abbreviation_parts(exp));
            let view = PathConditions::from_parts(self, trace, buffered, &[]);
            let shape = if attrs.is_value_abbreviation() {
                // 两侧值解析到相同的右式。只有常量右式可能限制被比项。
                let rhs = resolve(abbreviation.unwrap().1, &view);
                if matches!(rhs, Exp::Bits(_) | Exp::Bits64(_)) {
                    bound_index::Shape::Check
                } else {
                    bound_index::Shape::Unbounded
                }
            } else {
                bound_index::classify(exp, &view, false)
            };
            let guard_shapes = attrs.is_guard_abbreviation().then(|| {
                let guard = abbreviation.unwrap().1;
                [false, true].map(|negated| bound_index::classify(guard, &view, negated))
            });
            let action = if let Some((symbol, value)) = abbreviation {
                if self
                    .assertions
                    .last()
                    .is_some_and(|&last| self.symbol_position(symbol).is_some_and(|decl| decl < last))
                {
                    self.bound_index.changed_binding();
                    self.guard_shapes.clear();
                    self.bounds.get_mut().clear();
                    self.guard_bounds.get_mut().clear();
                }
                if let Some(shapes) = guard_shapes {
                    self.guard_shapes.insert(symbol, shapes);
                }
                assert!(self.abbreviations.insert(symbol, position).is_none());
                if attrs.is_value_abbreviation() {
                    let inputs = replay.map_or_else(|| DefinitionInputs::local(value), |replay| replay.inputs);
                    self.record_inputs(symbol, inputs);
                }
                PrefixRewindAction::abbreviation(symbol, *attrs)
            } else {
                PrefixRewindAction::NONE
            };
            // 缓冲断言可能在提交时套上臂守卫。只登记已发布的公式。
            if segment != BUFFERED {
                if let Some((slice, value)) = slice_exclusion(exp) {
                    self.slice_exclusions.entry(slice).or_default().push((position, value));
                }
            }
            self.domains.get_mut().clear();
            self.retry_bound = None;
            self.bound_index.push(shape);
            self.assertions.push(position);
            self.assertion_inputs.push(exp);
            action
        } else {
            return PrefixRewindAction::NONE;
        };
        *self.branch.get_mut() = None;
        action
    }

    pub(in crate::smt) fn remove_suffix<B>(
        &mut self,
        segment: usize,
        events: &[impl std::borrow::Borrow<Event<B>>],
        start: usize,
    ) {
        self.remove_events(segment, start, &events[start..]);
    }

    /// 冻结投影只需提供从 start 起的差异部分，位置仍按整段计算。
    pub(in crate::smt) fn remove_events<B>(
        &mut self,
        segment: usize,
        start: usize,
        suffix: &[impl std::borrow::Borrow<Event<B>>],
    ) {
        self.rewind_actions(
            segment,
            start,
            (start..start + suffix.len()).zip(suffix).rev().map(|(offset, event)| {
                let event = event.borrow();
                let action = match event {
                    Event::Smt(Def::Assert(exp), attrs, _) if attrs.is_abbreviation() => {
                        PrefixRewindAction::abbreviation(abbreviation_parts(exp).0, *attrs)
                    }
                    _ => binding(event).map_or(PrefixRewindAction::NONE, |(action, _)| action),
                };
                (segment, offset, action)
            }),
        );
    }

    pub(in crate::smt) fn rewind_actions(
        &mut self,
        segment: usize,
        start: usize,
        reversed: impl ExactSizeIterator<Item = (usize, usize, PrefixRewindAction)>,
    ) {
        let first = Position(segment, start);
        self.assertions.truncate(self.assertions.partition_point(|position| *position < first));
        self.assertion_inputs.truncate(self.assertions.len());
        shrink_sparse_capacity(&mut self.assertion_inputs.ranges);
        shrink_sparse_capacity(&mut self.assertion_inputs.symbols);
        self.bound_index.truncate(self.assertions.len());
        if segment != BUFFERED {
            self.slice_exclusions.retain(|_, facts| {
                facts.truncate(facts.partition_point(|(position, _)| *position < first));
                !facts.is_empty()
            });
        }
        self.bool_symbols.truncate(self.bool_symbols.partition_point(|(position, _)| *position < first));
        // 普通断言和非 SMT 事件也占据后缀位置，并触发候选缓存清理。
        let has_suffix = reversed.len() != 0;
        let mut removed_binding = false;
        use PrefixRewindAction as Action;
        for (segment, index, Action { sym, kind }) in reversed {
            match kind {
                0 => (),
                Action::GUARD_ABBREVIATION | Action::VALUE_ABBREVIATION | Action::GUARD_VALUE_ABBREVIATION => {
                    if self
                        .assertions
                        .last()
                        .is_some_and(|&last| self.symbol_position(sym).is_some_and(|decl| decl < last))
                    {
                        self.bound_index.changed_binding();
                        self.guard_shapes.clear();
                        self.guard_bounds.get_mut().clear();
                    }
                    if !self.abbreviations.is_empty() {
                        self.abbreviations.remove(&sym);
                    }
                    if kind & Action::GUARD_ABBREVIATION != 0 && !self.guard_shapes.is_empty() {
                        self.guard_shapes.remove(&sym);
                    }
                    if kind & Action::VALUE_ABBREVIATION != 0 {
                        self.remove_inputs(sym);
                        removed_binding = true;
                    }
                }
                Action::DECLARE_BINDING | Action::DEFINE_BINDING => {
                    removed_binding = true;
                    let slot = &mut self.symbols[sym.id as usize];
                    assert!(*slot != UNBOUND, "撤销前必须已登记绑定");
                    if *slot == Position(segment, index) {
                        *slot = UNBOUND;
                        if kind == Action::DEFINE_BINDING {
                            self.remove_inputs(sym);
                        }
                        if let Some(&head) = self.user_heads.get(sym.id as usize) {
                            assert_eq!(head, NO_EDGE, "撤销首次绑定前必须已撤销其全部用户");
                        }
                        if !self.layouts.is_empty() {
                            self.layouts.remove(&sym);
                        }
                        for layer in self.guard_bounds.get_mut() {
                            layer.remove(&sym);
                        }
                    } else {
                        self.rebindings -= 1;
                    }
                }
                _ => unreachable!("未知的前缀撤销动作"),
            }
        }
        if removed_binding {
            trim_dense_tail(&mut self.symbols, |&position| position != UNBOUND);
            trim_dense_tail(&mut self.definition_inputs, Option::is_some);
            let len = self.symbols.len();
            if self.user_heads.len() > len {
                // 保留存活符号的链头槽位，供后续登记反向用户时复用。
                self.user_heads.truncate(len);
                if self.user_heads.capacity() > len.max(2048).saturating_mul(2) {
                    self.user_heads.shrink_to(len.max(1024).saturating_mul(2));
                }
            }
            shrink_sparse_capacity(&mut self.user_edges);
            self.projection.get_mut().projected.retain_prefix(0);
            self.definitions.get_mut().clear();
        }
        if has_suffix {
            let retained = self.assertions.len();
            self.symbol_upper_bounds
                .get_mut()
                .retain(|_, bound| bound.definition < first && bound.proof_assertions <= retained);
            self.arm_facts.get_mut().truncate_assertions(self.assertions.len());
            self.clear_candidate_caches(self.assertions.len());
        }
    }

    pub(in crate::smt) fn invalidate_candidates(&mut self) {
        self.last_assignment.get_mut().clear();
        self.definitions.get_mut().clear();
        self.symbol_upper_bounds.get_mut().clear();
        *self.arm_facts.get_mut() = ArmFacts::default();
        self.guard_bounds.get_mut().clear();
        self.projection.get_mut().ordinary = ProjectionLayer::default();
        self.ordinary_asts.release_stable_all();
        self.clear_candidate_caches(0);
    }

    pub(in crate::smt) fn guarded_suffix(&mut self, offset: usize, guard_depth: usize) {
        let retained = self.assertions.partition_point(|p| *p < Position(BUFFERED, offset));
        self.symbol_upper_bounds.get_mut().retain(|_, bound| bound.proof_assertions <= retained);
        self.arm_facts.get_mut().truncate_assertions(retained);
        self.truncate_guards(guard_depth);
        self.clear_candidate_caches(retained);
    }

    pub(in crate::smt) fn index_wrapped_bounds<B: BV>(
        &mut self,
        offset: usize,
        trace: &Trace<B>,
        buffered: &[Arc<Event<B>>],
    ) {
        let retained = self.assertions.partition_point(|p| *p < Position(BUFFERED, offset));
        // 分类读取已有绑定和断言，生成的形状直接写入取出的上界索引。
        let mut bounds = std::mem::take(&mut self.bound_index);
        bounds.truncate(retained);
        let mut inputs = std::mem::take(&mut self.assertion_inputs);
        inputs.truncate(retained);
        let view = PathConditions::from_parts(self, TraceEvents::new(trace), buffered, &[]);
        for i in retained..self.assertions.len() {
            let exp = view.ordinary_assertion(i);
            bounds.push(bound_index::classify(exp, &view, false));
            inputs.push(exp);
        }
        self.assertion_inputs = inputs;
        self.bound_index = bounds;
    }

    fn clear_candidate_caches(&mut self, preserve: usize) {
        self.bounds.get_mut().clear();
        let cache = self.projection.get_mut();
        cache.projected.retain_prefix(preserve);
        let preserve = preserve.min(cache.assertions.len());
        if preserve < cache.assertions.len() {
            cache.complete_assertions = 0;
            cache.visible_assertions.clear();
            let anchors = &mut cache.ordinary.anchors;
            *anchors.graph.borrow_mut() = Default::default();
            anchors.retain_prefix(&self.ordinary_asts, preserve);
            for key in cache.assertions.drain(preserve..).flatten() {
                self.asts.release_stable(key);
            }
        }
        self.clear_guard_caches();
    }

    fn truncate_guards(&mut self, depth: usize) {
        self.arm_facts.get_mut().truncate_guards(depth);
        self.guard_bounds.get_mut().truncate(depth);
        self.guard_inputs.truncate(depth);
    }

    pub(in crate::smt) fn push_guard(&mut self, guard: &Exp<Sym>) {
        self.guard_inputs.push(guard);
        self.clear_guard_caches();
    }

    pub(in crate::smt) fn guards_changed(&mut self, depth: usize) {
        self.truncate_guards(depth);
        self.clear_guard_caches();
    }

    fn clear_guard_caches(&mut self) {
        let cache = self.projection.get_mut();
        cache.active = ProjectionLayer::default();
        cache.ordinary.anchors.evict_ordinary(&self.ordinary_asts);
        cache.guards.clear();
        self.asts.release_all();
        self.domains.get_mut().clear();
        self.retry_bound = None;
        self.rewrites.advance();
        *self.branch.get_mut() = None;
    }

    pub(in crate::smt) fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::{exp_heap_bytes, map_bytes};
        use std::mem::size_of;

        let cache = self.projection.borrow();
        let layers = self.guard_bounds.borrow();
        let mut unique = HashSet::new();
        let guarded_bytes = layers
            .iter()
            .map(|layer| {
                map_bytes::<Sym, Option<Arc<Vec<Exp<Sym>>>>>(layer.capacity())
                    + layer
                        .values()
                        .flatten()
                        .filter(|v| unique.insert(Arc::as_ptr(v)))
                        .map(|v| v.capacity() * size_of::<Exp<Sym>>() + v.iter().map(exp_heap_bytes).sum::<usize>())
                        .sum::<usize>()
            })
            .sum::<usize>();
        let definitions = self.definitions.borrow();
        let definition_bytes = map_bytes::<Sym, Vec<DefinitionProjection>>(definitions.capacity())
            + definitions
                .values()
                .map(|entries| {
                    entries.capacity() * size_of::<DefinitionProjection>()
                        + entries
                            .iter()
                            .map(|(expression, value)| {
                                exp_heap_bytes(expression) + value.as_ref().map_or(0, exp_heap_bytes)
                            })
                            .sum::<usize>()
                })
                .sum::<usize>();
        let projected_bytes = cache.projected.insertion_order.capacity() * size_of::<usize>()
            + map_bytes::<usize, Vec<ProjectedAssertion>>(cache.projected.entries.capacity())
            + cache
                .projected
                .entries
                .values()
                .map(|entries| {
                    entries.capacity() * size_of::<ProjectedAssertion>()
                        + entries
                            .iter()
                            .map(|entry| {
                                entry.assignments.capacity() * size_of::<(Sym, Exp<Sym>)>()
                                    + entry.assignments.iter().map(|(_, value)| exp_heap_bytes(value)).sum::<usize>()
                            })
                            .sum::<usize>()
                })
                .sum::<usize>();
        definition_bytes
            + projected_bytes
            + self.arm_facts.borrow().heap_bytes()
            + self.retry_bound.as_ref().map_or(0, |bound| {
                size_of::<OperandBound>()
                    + bound.values.capacity() * size_of::<Exp<Sym>>()
                    + bound.values.iter().map(exp_heap_bytes).sum::<usize>()
            })
            + map_bytes::<Sym, ScalarLayout>(self.layouts.capacity())
            + layers.capacity() * size_of::<GuardBounds>()
            + guarded_bytes
            + cache.assertions.capacity() * size_of::<Option<Z3_ast>>()
            + cache.visible_assertions.capacity() * size_of::<usize>()
            + cache.guards.capacity() * size_of::<Option<Z3_ast>>()
            + map_bytes::<Sym, Position>(self.abbreviations.capacity())
            + self.asts.heap_bytes()
            + self.ordinary_asts.heap_bytes()
            + [&cache.ordinary, &cache.active]
                .into_iter()
                .map(|layer| {
                    layer.anchors.graph.borrow().heap_bytes()
                        + layer.anchors.insertion_order.capacity() * size_of::<(Z3_ast, Option<Z3_ast>)>()
                        + map_bytes::<Z3_ast, AnchorFacts>(layer.anchors.facts.capacity())
                        + layer
                            .anchors
                            .facts
                            .values()
                            .map(|facts| {
                                facts.projection.heap_bytes()
                                    + facts.related.capacity() * size_of::<(usize, Z3_ast)>()
                                    + map_bytes::<Z3_ast, BranchCheck>(facts.candidates.capacity())
                            })
                            .sum::<usize>()
                })
                .sum::<usize>()
            + map_bytes::<Sym, (usize, Bound)>(self.bounds.borrow().capacity())
            + self
                .bounds
                .borrow()
                .values()
                .filter_map(|(_, v)| v.as_ref())
                .map(|v| v.capacity() * size_of::<Exp<Sym>>() + v.iter().map(exp_heap_bytes).sum::<usize>())
                .sum::<usize>()
            + self.rewrites.heap_bytes()
            + map_bytes::<Sym, Exp<Sym>>(self.last_assignment.borrow().capacity())
            + self.last_assignment.borrow().values().map(exp_heap_bytes).sum::<usize>()
            + map_bytes::<DomainKey, FiniteDomain>(self.domains.borrow().capacity())
            + self
                .domains
                .borrow()
                .values()
                .map(|domain| match domain {
                    FiniteDomain::Known(v) | FiniteDomain::Bounded(v) => {
                        v.capacity() * size_of::<Exp<Sym>>() + v.iter().map(exp_heap_bytes).sum::<usize>()
                    }
                    FiniteDomain::Unknown => 0,
                })
                .sum::<usize>()
            + self.symbols.capacity() * size_of::<Position>()
            + self.user_heads.capacity() * size_of::<u32>()
            + self.user_edges.capacity() * size_of::<UserEdge>()
            + self.affected_definitions.borrow().as_ref().map_or(0, |(inputs, affected)| {
                std::mem::size_of_val(&**inputs) + map_bytes::<Sym, ()>(affected.capacity())
            })
            + self.definition_inputs.capacity() * size_of::<Option<DefinitionInputs>>()
            + self
                .definition_inputs
                .iter()
                .flatten()
                .map(|inputs| match inputs {
                    DefinitionInputs::Local(inputs) => std::mem::size_of_val(&**inputs),
                    DefinitionInputs::Replay { .. } => 0,
                })
                .sum::<usize>()
            + map_bytes::<Sym, ScalarUpperBound>(self.symbol_upper_bounds.borrow().capacity())
            + self
                .symbol_upper_bounds
                .borrow()
                .values()
                .map(|bound| {
                    bound.candidates.capacity() * size_of::<Exp<Sym>>()
                        + bound.candidates.iter().map(exp_heap_bytes).sum::<usize>()
                })
                .sum::<usize>()
            + map_bytes::<Slice, Vec<(Position, B64)>>(self.slice_exclusions.capacity())
            + self.slice_exclusions.values().map(|facts| facts.capacity() * size_of::<(Position, B64)>()).sum::<usize>()
            + self.bound_index.heap_bytes()
            + self.assertions.capacity() * size_of::<Position>()
            + [&self.assertion_inputs, &self.guard_inputs]
                .into_iter()
                .map(|inputs| {
                    inputs.ranges.capacity() * size_of::<Range<usize>>() + inputs.symbols.capacity() * size_of::<Sym>()
                })
                .sum::<usize>()
            + self.bool_symbols.capacity() * size_of::<(Position, Sym)>()
            + self.branch.borrow().as_ref().map_or(0, |branch| {
                exp_heap_bytes(&branch.predicate)
                    + branch.subjects.capacity() * size_of::<Option<Vec<Candidate>>>()
                    + branch
                        .subjects
                        .iter()
                        .flatten()
                        .map(|candidates| {
                            candidates.capacity() * size_of::<Candidate>()
                                + candidates.iter().map(|candidate| exp_heap_bytes(&candidate.value)).sum::<usize>()
                        })
                        .sum::<usize>()
            })
    }
}

pub(super) struct PathConditions<'a, B, E = TraceEvents<'a, B>> {
    pub(super) index: &'a PrefixIndex<'a>,
    trace: E,
    buffered: &'a [Arc<Event<B>>],
    guards: &'a [Exp<Sym>],
}

/// 读取单次查询或登记批次涉及的轨迹位置，按需为每段建立冻结块索引。
pub(in crate::smt) struct TraceEvents<'a, B> {
    current: SegmentEvents<'a, B>,
    published: OnceCell<Vec<SegmentEvents<'a, B>>>,
}

pub(super) trait TraceEventLookup<'a, B> {
    fn event(&self, segment: usize, offset: usize) -> &'a Event<B>;
}

impl<'a, B> TraceEvents<'a, B> {
    pub(in crate::smt) fn new(trace: &'a Trace<B>) -> Self {
        Self { current: SegmentEvents::new(trace), published: OnceCell::new() }
    }
}

impl<'a, 'trace: 'a, B> TraceEventLookup<'a, B> for TraceEvents<'trace, B> {
    fn event(&self, segment: usize, offset: usize) -> &'a Event<B> {
        let trace = self.current.trace;
        if segment == trace.checkpoints {
            self.current.event(offset)
        } else {
            self.published.get_or_init(|| {
                std::iter::successors(trace.tail.as_ref().as_ref(), |trace| trace.tail.as_ref().as_ref())
                    .map(SegmentEvents::new)
                    .collect()
            })[trace.checkpoints - 1 - segment]
                .event(offset)
        }
    }
}

impl<'a, B, E: TraceEventLookup<'a, B>> TraceEventLookup<'a, B> for &E {
    fn event(&self, segment: usize, offset: usize) -> &'a Event<B> {
        E::event(self, segment, offset)
    }
}

struct SegmentEvents<'a, B> {
    trace: &'a Trace<B>,
    // 只在首次读取本段的冻结投影时登记块引用。
    projected: OnceCell<Vec<&'a error_snapshot::Segment<B>>>,
}

impl<'a, B> SegmentEvents<'a, B> {
    fn new(trace: &'a Trace<B>) -> Self {
        Self { trace, projected: OnceCell::new() }
    }

    fn event(&self, offset: usize) -> &'a Event<B> {
        self.trace.head_event(offset, &self.projected)
    }
}

impl<'a, B: BV, E: TraceEventLookup<'a, B>> PathConditions<'a, B, E> {
    fn from_parts(index: &'a PrefixIndex<'a>, trace: E, buffered: &'a [Arc<Event<B>>], guards: &'a [Exp<Sym>]) -> Self {
        Self { index, trace, buffered, guards }
    }

    fn event(&self, position: Position) -> &'a Event<B> {
        let Position(segment, offset) = position;
        if segment == BUFFERED {
            &self.buffered[offset]
        } else {
            self.trace.event(segment, offset)
        }
    }

    pub(super) fn definition(&self, sym: Sym) -> Option<&'a Exp<Sym>> {
        match self.event(self.index.symbol_position(sym)?) {
            Event::Smt(Def::DefineConst(_, exp), ..) => Some(exp),
            _ => self.abbreviation(sym, DefAttrs::is_value_abbreviation),
        }
    }

    pub(super) fn guard_abbreviation(&self, sym: Sym) -> Option<&'a Exp<Sym>> {
        self.abbreviation(sym, DefAttrs::is_guard_abbreviation)
    }

    fn abbreviation(&self, sym: Sym, matches: impl FnOnce(DefAttrs) -> bool) -> Option<&'a Exp<Sym>> {
        let Event::Smt(Def::Assert(equality), attrs, _) = self.event(*self.index.abbreviations.get(&sym)?) else {
            unreachable!("缩写位置必须引用等式断言");
        };
        matches(*attrs).then(|| abbreviation_parts(equality).1)
    }

    fn assertion(&self, position: Position) -> &'a Exp<Sym> {
        match self.event(position) {
            Event::Smt(Def::Assert(exp), ..) => exp,
            _ => unreachable!("断言索引必须指向断言"),
        }
    }

    pub(super) fn ordinary_assertion(&self, index: usize) -> &'a Exp<Sym> {
        self.assertion(self.index.assertions[index])
    }
}

impl<'a, B: BV> PathConditions<'a, B> {
    pub(super) fn new(solver: &'a Solver<'_, B>) -> Option<Self> {
        let index = solver.finite_prefix.as_ref()?;
        // 已发布断言保留发布时的绑定，不能用重绑后的符号表解释。
        (index.rebindings == 0).then(|| {
            Self::from_parts(
                index,
                TraceEvents::new(&solver.trace),
                &solver.transaction_events,
                &solver.transaction_conditions,
            )
        })
    }

    pub(super) fn known_choice(&self, solver: &Solver<'_, B>, guard: &Exp<Sym>) -> Option<bool> {
        let mut facts = self.index.arm_facts.borrow_mut();
        facts.choice(guard, solver, self)
    }

    /// 赋值只会影响原始定义图中可从这些输入到达的消费方。
    pub(super) fn affected_definitions(
        &self,
        inputs: impl IntoIterator<Item = Sym>,
    ) -> Option<Arc<ahash::AHashSet<Sym>>> {
        if stopping() {
            return None;
        }
        let mut inputs: Vec<_> = inputs.into_iter().collect();
        inputs.sort_unstable_by_key(|sym| sym.as_u32());
        inputs.dedup();
        let mut cached = self.index.affected_definitions.borrow_mut();
        if let Some((_, affected)) = cached.as_ref().filter(|(known, _)| known.as_ref() == inputs.as_slice()) {
            return Some(affected.clone());
        }
        let mut affected: ahash::AHashSet<_> = inputs.iter().copied().collect();
        let mut pending = inputs.clone();
        while let Some(sym) = pending.pop() {
            if stopping() {
                return None;
            }
            #[cfg(test)]
            DEFINITION_DEPENDENCY_VISITS.set(DEFINITION_DEPENDENCY_VISITS.get() + 1);
            for user in self.index.definition_users(sym) {
                if stopping() {
                    return None;
                }
                if affected.insert(user) {
                    pending.push(user);
                }
            }
        }
        let affected = Arc::new(affected);
        // 缓存一个输入集合，定义图改变时清除。大集合只在调用方的证明期间保留。
        const AFFECTED_DEFINITION_WATERMARK: usize = 32_768;
        *cached =
            (affected.len() <= AFFECTED_DEFINITION_WATERMARK).then(|| (inputs.into_boxed_slice(), affected.clone()));
        Some(affected)
    }

    pub(super) fn definition_inputs(&self, sym: Sym) -> Option<&'a [Sym]> {
        self.index.definition_inputs(sym)
    }

    pub(super) fn assertions(&self) -> impl Iterator<Item = &'a Exp<Sym>> + '_ {
        self.index.assertions.iter().rev().map(|position| self.assertion(*position)).chain(self.guards)
    }

    pub(super) fn excluded_slice_comparison(&self, exp: &Exp<Sym>) -> Option<bool> {
        if self.index.slice_exclusions.is_empty() {
            return None;
        }
        let (slice, compared, equal) = slice_comparison(exp, |exp| resolve(exp, self), |sym| self.definition(sym))?;
        self.index.slice_exclusions.get(&slice)?.iter().any(|&(_, value)| value == compared).then_some(!equal)
    }

    // 原顺序是最新断言在前、活动臂守卫在后。追加后用新后缀作交集的左操作数，
    // 保留第一个给出有限集合的断言所规定的候选顺序。守卫与普通断言分别索引。
    pub(super) fn assertion_bound(&self, input: &Exp<Sym>, subject: &Exp<Sym>) -> Bound {
        let symbol = match input {
            Exp::Var(s) if self.index.has_binding(*s) => Some(*s),
            _ => None,
        };
        let count = self.index.assertions.len();
        let (start, previous) = symbol.and_then(|s| self.index.bounds.borrow().get(&s).cloned()).unwrap_or_default();
        let mut memo = HashMap::new();
        let mut total = previous;
        if start < count {
            let suffix = self.index.bound_index.fold(self, subject, start, &mut memo);
            total = intersect(suffix, total);
            if stopping() {
                return None;
            }
            if let Some(s) = symbol {
                self.index.bounds.borrow_mut().insert(s, (count, total.clone()));
            }
        }
        if let Some(sym) = symbol.filter(|_| super::scalar::enabled() && !self.guards.is_empty()) {
            let mut layers = self.index.guard_bounds.borrow_mut();
            layers.resize_with(self.guards.len(), HashMap::new);
            let start = layers.iter().rposition(|layer| layer.contains_key(&sym)).map_or(0, |i| i + 1);
            let mut inherited = start.checked_sub(1).and_then(|i| layers[i][&sym].clone());
            for (guard, layer) in self.guards[start..].iter().zip(&mut layers[start..]) {
                if let Some(values) = bound(guard, subject, self, false, &mut memo) {
                    let common = intersect(inherited.as_deref().cloned(), Some(values));
                    inherited = common.map(Arc::new);
                }
                if stopping() {
                    return None;
                }
                layer.insert(sym, inherited.clone());
            }
            return intersect(total, inherited.as_deref().cloned());
        }
        for guard in self.guards {
            if stopping() {
                return None;
            }
            total = intersect(total, bound(guard, subject, self, false, &mut memo));
        }
        total
    }

    pub(super) fn ordinary_assertion_count(&self) -> usize {
        self.index.assertions.len()
    }

    pub(super) fn ordinary_suffix(&self, start: usize) -> impl Iterator<Item = &'a Exp<Sym>> + '_ {
        self.index.assertions[start..].iter().map(|position| self.assertion(*position))
    }

    fn prepare_projection_scope(&self, solver: &Solver<'_, B>, cache: &mut ProjectionCache) {
        let slice = solver.current_loop_slice().map(|(token, _)| token);
        if cache.loop_slice != slice {
            cache.loop_slice = slice;
            cache.complete_assertions = 0;
            cache.visible_assertions.clear();
            cache.ordinary = ProjectionLayer::default();
            self.index.ordinary_asts.release_stable_all();
        }
        cache.assertions.resize(self.index.assertions.len(), None);
        cache.guards.resize(self.guards.len(), None);
    }

    pub(super) fn translate_projection_suffix(
        &self,
        solver: &Solver<'_, B>,
        cache: &mut ProjectionCache,
    ) -> Option<()> {
        self.prepare_projection_scope(solver, cache);
        {
            let graph = &cache.ordinary.anchors.graph;
            for index in cache.complete_assertions..self.index.assertions.len() {
                if stopping() {
                    return None;
                }
                let exp = self.ordinary_assertion(index);
                if cache.loop_slice.is_none() || !solver.assertion_excluded_by_loop_slice(exp) {
                    let Some(_) = self.try_projection_key(solver, &mut cache.assertions[index], exp, Some(graph))
                    else {
                        return None;
                    };
                    cache.visible_assertions.push(index);
                }
                // 中断后从下一条断言继续，已发布的位置与依赖图根保持对齐。
                cache.complete_assertions = index + 1;
            }
        }
        if stopping() {
            return None;
        }
        self.translate_projection_guards(solver, cache)
    }

    pub(super) fn projection_assertion(
        &self,
        solver: &Solver<'_, B>,
        cache: &mut ProjectionCache,
        reverse_index: usize,
        exp: &Exp<Sym>,
    ) -> Ast<'_> {
        cache.assertions.resize(self.index.assertions.len(), None);
        let entry = &mut cache.assertions[self.index.assertions.len() - 1 - reverse_index];
        let key = self.projection_key(solver, entry, exp);
        self.index.asts.get(key)
    }

    fn projection_key(&self, solver: &Solver<'_, B>, entry: &mut Option<Z3_ast>, exp: &Exp<Sym>) -> Z3_ast {
        *entry.get_or_insert_with(|| self.index.asts.keep_stable(solver.translate_projection_assertion(exp)))
    }

    fn try_projection_key(
        &self,
        solver: &Solver<'_, B>,
        entry: &mut Option<Z3_ast>,
        exp: &Exp<Sym>,
        graph: Option<&RefCell<projection::AssertionGraph>>,
    ) -> Option<Z3_ast> {
        let key = match *entry {
            Some(key) => key,
            None => {
                let ast = solver.translate_projection_assertion(exp);
                if stopping() {
                    return None;
                }
                let key = self.index.asts.keep_stable(ast);
                *entry = Some(key);
                key
            }
        };
        if let Some(graph) = graph {
            // 依赖图重置后，已缓存的断言仍须登记为可见根。
            graph.borrow_mut().add_roots([key]);
        }
        Some(key)
    }

    fn try_projection_guard(
        &self,
        solver: &Solver<'_, B>,
        entry: &mut Option<Z3_ast>,
        guard: &Exp<Sym>,
        graph: &RefCell<projection::AssertionGraph>,
    ) -> Option<Z3_ast> {
        if let Some(key) = *entry {
            return Some(key);
        }
        let ast = solver.translate_projection_assertion(guard);
        if stopping() {
            return None;
        }
        let key = self.index.asts.keep(ast);
        // 恢复时会略过已有 AST 的槽位，发布槽位之前必须登记依赖图根。
        graph.borrow_mut().add_roots([key]);
        *entry = Some(key);
        Some(key)
    }

    pub(super) fn translate_projection_guards(
        &self,
        solver: &Solver<'_, B>,
        cache: &mut ProjectionCache,
    ) -> Option<()> {
        cache.guards.resize(self.guards.len(), None);
        let graph = &cache.active.anchors.graph;
        for (entry, guard) in cache.guards.iter_mut().zip(self.guards) {
            if stopping() {
                return None;
            }
            self.try_projection_guard(solver, entry, guard, graph)?;
        }
        Some(())
    }

    pub(super) fn scalar_proof_prefix(&self, sym: Sym, savepoint: usize) -> Option<usize> {
        let position = self.index.symbol_position(sym)?;
        (position < Position(BUFFERED, savepoint)).then(|| self.index.assertions.partition_point(|p| *p < position))
    }

    pub(super) fn remember_scalar_upper(&self, sym: Sym, count: usize, values: Vec<Exp<Sym>>) {
        let mut bounds = self.index.symbol_upper_bounds.borrow_mut();
        // 只限制缓存开销。容量满时仍按原入口完整推导。
        if bounds.len() < 64 {
            bounds.insert(
                sym,
                ScalarUpperBound {
                    definition: self.index.symbol_position(sym).expect("标量上界必须对应已有绑定"),
                    proof_assertions: count,
                    candidates: values,
                },
            );
        }
    }

    pub(super) fn scalar_upper(&self, solver: &Solver<'_, B>, sym: Sym) -> Option<Vec<Exp<Sym>>> {
        let bounds = self.index.symbol_upper_bounds.borrow();
        let upper = bounds.get(&sym)?;
        let ast = solver.translate_exp(&Exp::Var(sym));
        let anchor = self.branch_anchor(solver, &ast);
        Some(
            upper
                .candidates
                .iter()
                .filter(|value| {
                    let candidate = solver.translate_exp(value);
                    !self.excludes_branch_candidate(solver, &anchor, &candidate)
                })
                .cloned()
                .collect(),
        )
    }

    pub(super) fn branch_anchor<'ast, 'ctx>(
        &self,
        solver: &Solver<'ctx, B>,
        ast: &'ast Ast<'ctx>,
    ) -> BranchAnchor<'ast, 'ctx> {
        let required_input = projection::required_free_input(ast, |name, raw| {
            let sym = solver.symbol_namer.decode_symbol(solver.ctx, name)?;
            let position = self.index.symbol_position(sym)?;
            // 名称只用于定位。声明事件和当前原生零元节点共同确认身份。
            (matches!(self.event(position), Event::Smt(Def::DeclareConst(..), ..))
                && solver.decls[&sym].current_ast().z3_ast == raw)
                .then_some(sym)
        });
        BranchAnchor { ast, required_input }
    }

    pub(super) fn excludes_branch_candidate(
        &self,
        solver: &Solver<'_, B>,
        candidate: &BranchAnchor,
        value: &Ast,
    ) -> bool {
        let anchor = candidate.ast;
        if stopping() || value.z3_ast == anchor.z3_ast {
            return false;
        }
        let asts = &self.index.asts;
        let mut cache = self.index.projection.borrow_mut();
        self.prepare_projection_scope(solver, &mut cache);
        let ProjectionCache { assertions, guards, ordinary, active, loop_slice, .. } = &mut *cache;
        let affected = OnceCell::new();
        let mut rebuilt = HashMap::new();
        for (is_guard, layer, owners, roots, inputs) in [
            (true, active, asts, guards, &self.index.guard_inputs),
            (false, ordinary, &self.index.ordinary_asts, assertions, &self.index.assertion_inputs),
        ] {
            let graph = Rc::clone(&layer.anchors.graph);
            let facts = layer.anchors.get_or_insert(owners, anchor, is_guard);
            let checked = match facts.candidates.get(&value.z3_ast) {
                Some(BranchCheck::ExcludedAt(_)) => return true,
                Some(BranchCheck::Checked(count)) => *count,
                None => 0,
            };
            assert_eq!(roots.len(), inputs.ranges.len(), "断言输入必须与作用域中的位置对齐");
            if facts.indexed < roots.len() {
                let affected = match candidate.required_input {
                    Some(sym) => {
                        let Some(affected) = affected.get_or_init(|| self.affected_definitions([sym])) else {
                            return false;
                        };
                        Some(affected)
                    }
                    None => None,
                };
                let mut selected = Vec::new();
                for (index, (entry, range)) in roots.iter_mut().zip(&inputs.ranges).enumerate().skip(facts.indexed) {
                    if stopping() {
                        return false;
                    }
                    // 任何包含锚点的根都必须包含这个已核实的自由输入。
                    if let Some(affected) = affected {
                        let mut related = false;
                        for sym in &inputs.symbols[range.clone()] {
                            if stopping() {
                                return false;
                            }
                            if affected.contains(sym) {
                                related = true;
                                break;
                            }
                        }
                        if !related {
                            continue;
                        }
                    }
                    let exp = if is_guard { &self.guards[index] } else { self.ordinary_assertion(index) };
                    if !is_guard && loop_slice.is_some() && solver.assertion_excluded_by_loop_slice(exp) {
                        continue;
                    }
                    let Some(key) = (if is_guard {
                        self.try_projection_guard(solver, entry, exp, &graph)
                    } else {
                        self.try_projection_key(solver, entry, exp, Some(&graph))
                    }) else {
                        return false;
                    };
                    #[cfg(test)]
                    if is_guard {
                        if let Some(stop) = AFTER_SPARSE_GUARD.take() {
                            stop();
                        }
                    }
                    selected.push((index, key));
                }
                if !selected.is_empty() {
                    if facts.projection.index_dependencies(anchor, value).is_none() {
                        return false;
                    }
                    selected.retain(|&(_, key)| {
                        if stopping() {
                            return false;
                        }
                        #[cfg(test)]
                        if !is_guard {
                            ORDINARY_ANCHOR_CHECKS.set(ORDINARY_ANCHOR_CHECKS.get() + 1);
                        }
                        facts.projection.contains_indexed_anchor(key)
                            && !facts.projection.has_independent_witness(solver.ctx, key, anchor.z3_ast)
                    });
                }
                if stopping() {
                    return false;
                }
                // 相关根和逻辑位置一起发布，取消时保留上一轮的完整游标。
                facts.related.extend(selected);
                facts.indexed = roots.len();
            }
            let mut result = None;
            for &(index, key) in &facts.related[checked..] {
                if stopping() {
                    return false;
                }
                let fact = self.index.rewrites.for_assertion(is_guard).single(anchor.z3_ast, value.z3_ast, key, || {
                    facts.projection.project_assertion(
                        asts,
                        key,
                        anchor,
                        value,
                        &mut rebuilt,
                        projection::ProjectionPurpose::ExcludeCandidate,
                    )
                });
                if fact.is_some_and(|fact| !fact.unchanged && fact.truth == Some(false)) {
                    result = Some(index);
                    break;
                }
            }
            if stopping() {
                return false;
            }
            let progress = result.map_or(BranchCheck::Checked(facts.related.len()), BranchCheck::ExcludedAt);
            if facts.candidates.insert(value.z3_ast, progress).is_none() {
                if is_guard {
                    owners.keep(value.clone());
                } else {
                    owners.keep_stable(value.clone());
                    layer.anchors.insertion_order.push_back((anchor.z3_ast, Some(value.z3_ast)));
                }
            }
            if result.is_some() {
                return true;
            }
        }
        false
    }

    /// 活动臂条件及已发布的路径断言。缓冲内可能包含尚待认证的出口约束。
    pub(super) fn path_guards(&self) -> impl Iterator<Item = &'a Exp<Sym>> + '_ {
        self.guards.iter().rev().chain(
            self.index
                .assertions
                .iter()
                .rev()
                .skip_while(|position| position.0 == BUFFERED)
                .map(|position| self.assertion(*position)),
        )
    }

    pub(super) fn bool_symbols(&self) -> impl Iterator<Item = Sym> + '_ {
        self.index.bool_symbols.iter().rev().map(|(_, sym)| *sym)
    }

    pub(super) fn declares_bool(&self, sym: Sym) -> bool {
        self.index.symbol_position(sym).is_some_and(|position| {
            self.index.bool_symbols.binary_search_by_key(&position, |(position, _)| *position).is_ok()
        })
    }
}

#[cfg(all(test, not(feature = "smtperf")))]
mod tests {
    use super::*;

    #[test]
    fn arm_replay_rewinds_mixed_prefix_across_blocks_and_checkpoints() {
        use crate::smt::{arm_replay::ArmReplay, error_snapshot::SnapshotBlocks};
        use Exp::*;

        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let input = parent.declare_const(Ty::Bool, info);
        let [value, guard, both, output, function] = std::array::from_fn(|_| parent.fresh());
        let base = parent.arm_entry_checkpoint();
        let attrs = DefAttrs::default();
        let smt = |def, attrs| Event::Smt(def, attrs, info);
        let declare = |sym| smt(Def::DeclareConst(sym, Ty::Bool), attrs);
        let abbreviation = |sym, rhs, attrs| smt(Def::Assert(Eq(Box::new(Var(sym)), Box::new(rhs))), attrs);
        let mut events = vec![
            Arc::new(Event::Cycle),
            Arc::new(declare(value)),
            Arc::new(abbreviation(value, Var(input), DefAttrs { attrs: 32 })),
            Arc::new(declare(guard)),
            Arc::new(abbreviation(guard, Not(Box::new(Var(input))), DefAttrs { attrs: 16 })),
            Arc::new(declare(both)),
            Arc::new(abbreviation(both, Var(input), DefAttrs { attrs: 16 | 32 })),
        ];
        events.resize(64, Arc::new(Event::Cycle));
        events.extend([
            Arc::new(smt(Def::DefineConst(output, And(Box::new(Var(value)), Box::new(Var(both)))), attrs)),
            Arc::new(smt(Def::Assert(Var(input)), attrs)),
            Arc::new(smt(Def::Assert(Not(Box::new(Var(input)))), attrs)),
        ]);
        let mut blocks = SnapshotBlocks::default();
        let mut point = |mask| {
            let mut trace = Trace::new();
            trace.checkpoints = base.num;
            trace.set_tail(Arc::clone(&base.trace));
            trace.set_projected(blocks.project(&events, &[0b111_1110, mask]));
            trace.push_event(Event::Cycle);
            trace.checkpoint(base.next_var)
        };
        let left = point(0b011);
        let right = point(0b101);
        let mut trace = Trace::new();
        trace.checkpoints = left.num;
        trace.set_tail(Arc::clone(&left.trace));
        trace.push_event(smt(Def::DeclareFun(function, vec![Ty::Bool], Ty::Bool), attrs));
        trace.push_event(smt(Def::DefineEnum(Name::from_u32(7), 2), attrs));
        trace.push_event(smt(Def::DefineConst(output, Var(guard)), attrs));
        trace.push_event(Event::Cycle);
        let deep = trace.checkpoint(left.next_var + 2);

        let mut replay = ArmReplay::new(&ctx);
        use SmtResult::{Sat, Unsat};
        for (point, visited, prefix_len, rebindings, input_result, output_result) in [
            (&deep, 14, 4, 1, Sat, Some(Unsat)),
            (&left, 0, 4, 0, Sat, Some(Sat)),
            (&right, 2, 4, 0, Unsat, Some(Unsat)),
            (&base, 0, 0, 0, Sat, None),
            (&right, 9, 4, 0, Unsat, Some(Unsat)),
            (&deep, 6, 4, 1, Sat, Some(Unsat)),
            (&base, 0, 0, 0, Sat, None),
        ] {
            let (solver, count) = replay.restore(point.clone());
            assert_eq!(count, visited);
            let prefix = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(prefix.assertions.len(), prefix_len);
            assert_eq!(prefix.assertion_inputs.ranges.len(), prefix_len);
            assert_eq!(prefix.rebindings, rebindings);
            assert_eq!(prefix.has_binding(function), rebindings == 1);
            assert_eq!(solver.enums.enums.contains_key(&Name::from_u32(7)), rebindings == 1);
            if prefix_len == 0 {
                assert_eq!(prefix.bool_symbols.iter().map(|&(_, sym)| sym).collect::<Vec<_>>(), [input]);
                assert!(prefix.abbreviations.is_empty() && prefix.guard_shapes.is_empty());
                assert!(prefix.user_edges.is_empty());
                assert!(!prefix.has_binding(output));
            } else {
                assert_eq!(
                    prefix.bool_symbols.iter().map(|&(_, sym)| sym).collect::<Vec<_>>(),
                    [input, value, guard, both]
                );
                assert_eq!(prefix.abbreviations.len(), 3);
                assert_eq!(prefix.guard_shapes.len(), 2);
                assert!(prefix.guard_shapes.contains_key(&guard) && prefix.guard_shapes.contains_key(&both));
                assert_eq!(prefix.test_inputs(value), Some(&[input][..]));
                assert_eq!(prefix.test_inputs(guard), None);
                assert_eq!(prefix.test_inputs(both), Some(&[input][..]));
                assert_eq!(prefix.test_inputs(output), Some(&[value, both][..]));
                assert_eq!(prefix.test_users(input), [both, value]);
                assert_eq!(prefix.test_users(value), [output]);
                assert_eq!(prefix.test_users(both), [output]);
            }
            assert_eq!(solver.check_sat(info), Sat);
            assert_eq!(solver.check_sat_with(&Var(input), info), input_result);
            if let Some(result) = output_result {
                assert_eq!(solver.check_sat_with(&Var(output), info), result);
            }
            replay.finish();
        }
    }

    #[test]
    fn prefix_rewind_removes_flat_user_edges_in_reverse_order() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let y = solver.declare_const(Ty::BitVec(8), info);
        let var = |sym| Box::new(Exp::Var(sym));
        let before_a = solver.start_transaction();
        let a = solver.define_const(Exp::Bvadd(Box::new(Exp::Bvadd(var(x), var(x))), var(y)), info);
        let before_b = solver.start_transaction();
        let b = solver.define_const(Exp::Bvsub(var(y), var(a)), info);

        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(index.test_inputs(a), Some(&[x, y][..]));
        assert_eq!(index.test_inputs(b), Some(&[y, a][..]));
        assert_eq!(size_of::<UserEdge>(), 8);
        assert_eq!(index.user_edges.len(), 4);
        assert_eq!(index.test_users(y), [b, a]);
        assert_eq!(
            *PathConditions::new(&solver).unwrap().affected_definitions([x]).unwrap(),
            [x, a, b].into_iter().collect()
        );

        solver.rollback_transaction(before_b);
        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(index.user_edges.len(), 2);
        assert_eq!(index.test_users(y), [a]);
        assert_eq!(
            *PathConditions::new(&solver).unwrap().affected_definitions([x]).unwrap(),
            [x, a].into_iter().collect()
        );

        solver.rollback_transaction(before_a);
        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(index.user_edges.len(), 0);
        assert!(index.test_users(x).is_empty());
        assert!(index.test_users(y).is_empty());
    }

    #[test]
    fn prefix_rewind_reuses_users_and_restores_bindings() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let fields: Vec<_> = (0..9).map(|_| solver.declare_const(Ty::BitVec(8), info)).collect();
        for &field in &fields[..8] {
            solver.assert(Exp::Neq(Box::new(Exp::Extract(2, 0, Box::new(Exp::Var(field)))), Box::new(bits64(3, 3))));
        }
        let output = solver.fresh();
        let next = solver.fresh();
        let inputs = [fields[0], fields[8]];
        let mut storage = None;
        let unbound = Sym::from_u32(u32::MAX);

        for arm in [0, 1, 0] {
            let [input, other] = [inputs[arm], inputs[1 - arm]];
            let tx = solver.start_transaction();
            solver.add(Def::DefineConst(output, Exp::Var(input)));
            solver.add(Def::DefineConst(next, Exp::Bvadd(Box::new(Exp::Var(output)), Box::new(Exp::Var(input)))));

            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.test_inputs(output), Some(&[input][..]));
            assert_eq!(index.test_inputs(next), Some(&[output, input][..]));
            assert_eq!(index.test_users(input), [next, output]);
            assert_eq!(index.test_users(output), [next]);
            assert!(index.test_users(other).is_empty());
            assert!(index.has_binding(output) && index.has_binding(next));
            assert!(!index.has_binding(unbound));
            assert_eq!(index.test_inputs(unbound), None);
            assert!(index.test_users(unbound).is_empty());
            assert_eq!(index.repeated_field_inputs(), fields[..8]);
            assert_eq!(index.rebindings, 0);
            let live_storage = (index.user_edges.as_ptr(), index.user_edges.capacity());
            assert_eq!(index.user_edges.len(), 3);
            assert_eq!(*storage.get_or_insert(live_storage), live_storage, "重放须复用反向用户边数组");
            let prefix = PathConditions::new(&solver).unwrap();
            assert_eq!(*prefix.affected_definitions([input]).unwrap(), [input, output, next].into_iter().collect());
            assert_eq!(*prefix.affected_definitions([other]).unwrap(), [other].into_iter().collect());

            let rebound = solver.start_transaction();
            solver.add(Def::DefineConst(output, Exp::Var(other)));
            solver.add(Def::DefineConst(output, Exp::Var(next)));
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.rebindings, 2);
            assert!(index.repeated_field_inputs().is_empty());
            assert!(index.has_binding(output));
            assert_eq!(index.test_inputs(output), Some(&[input][..]));
            assert!(PathConditions::new(&solver).is_none());

            solver.rollback_transaction(rebound);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.rebindings, 0);
            assert_eq!(index.repeated_field_inputs(), fields[..8]);
            assert_eq!(index.test_users(input), [next, output]);
            let prefix = PathConditions::new(&solver).unwrap();
            assert_eq!(*prefix.affected_definitions([input]).unwrap(), [input, output, next].into_iter().collect());

            solver.rollback_transaction(tx);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.rebindings, 0);
            assert_eq!(index.repeated_field_inputs(), fields[..8]);
            for sym in [output, next] {
                assert!(!index.has_binding(sym));
                assert_eq!(index.test_inputs(sym), None);
            }
            assert!(index.has_binding(input));
            assert!(index.test_users(input).is_empty());
            assert!(index.test_users(output).is_empty());
            let prefix = PathConditions::new(&solver).unwrap();
            assert_eq!(*prefix.affected_definitions([input]).unwrap(), [input].into_iter().collect());
            assert_eq!(index.user_heads, [NO_EDGE; 9]);
            assert!(index.user_edges.is_empty());
            assert_eq!(
                (index.user_edges.as_ptr(), index.user_edges.capacity()),
                live_storage,
                "常规撤销须保留反向用户边数组的容量"
            );
        }
    }

    #[test]
    fn prefix_rewind_reclaims_dead_tables_and_retains_live_users() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        solver.define_const(Exp::Bool(true), info);
        solver.declare_const(Ty::Bool, info);
        let hole = solver.fresh();
        let input = solver.declare_const(Ty::Bool, info);
        for _ in 0..3 {
            solver.define_const(Exp::Bool(true), info);
        }
        let retained = solver.define_const(Exp::Var(input), info);
        let index = solver.finite_prefix.as_ref().unwrap();
        let baseline = index.heap_bytes();

        let mut steady_bytes = None;
        for count in [8, 32, 4096] {
            let tx = solver.start_transaction();
            solver.add(Def::DefineConst(hole, Exp::Var(input)));
            let first = solver.define_const(Exp::Var(hole), info);
            let mut last = first;
            for _ in 1..count {
                last = solver.define_const(Exp::Var(last), info);
            }
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.test_users(input), [hole, retained]);
            assert!(index.has_binding(last));
            assert_eq!(index.test_users(hole), [first]);
            assert_eq!(index.user_edges.len(), count + 2);

            solver.rollback_transaction(tx);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!((index.symbols.len(), index.definition_inputs.len(), index.user_heads.len()), (8, 8, 8));
            assert_eq!(index.user_heads[hole.id as usize], NO_EDGE);
            assert_eq!(index.user_edges.len(), 1);
            if count == 4096 {
                // 大幅扩张回退后收缩至稳定上限，不再随历史增长。
                let cap_bytes = index.heap_bytes();
                assert_eq!(index.symbols.capacity(), 1024);
                assert_eq!(index.definition_inputs.capacity(), 1024);
                assert_eq!(index.user_heads.capacity(), 2048);
                assert_eq!(index.user_edges.capacity(), 1024);
                assert!(cap_bytes > baseline);
                steady_bytes = Some(cap_bytes);
            }
            assert!(!index.has_binding(last));
            assert_eq!(index.test_users(input), [retained]);
        }
        // 再次扩张回退后内存保持同一稳态值。
        let tx = solver.start_transaction();
        let mut last = solver.define_const(Exp::Var(input), info);
        for _ in 1..4096 {
            last = solver.define_const(Exp::Var(last), info);
        }
        solver.rollback_transaction(tx);
        assert_eq!(solver.finite_prefix.as_ref().unwrap().heap_bytes(), steady_bytes.unwrap());
    }

    #[test]
    fn prefix_rewind_preserves_sparse_and_zero_input_semantics() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let high = Sym::from_u32(10_000);
        let output = Sym::from_u32(10_001);
        let gap = Sym::from_u32(5_000);
        let tx = solver.start_transaction();
        solver.add(Def::DefineConst(high, Exp::Bool(true)));
        solver.add(Def::DefineConst(output, Exp::Var(high)));

        let index = solver.finite_prefix.as_ref().unwrap();
        assert_eq!(
            (index.symbols.len(), index.definition_inputs.len(), index.user_heads.len()),
            (10_002, 10_002, 10_001)
        );
        assert_eq!(index.user_edges.len(), 1);
        assert!(!index.has_binding(gap));
        assert_eq!(index.test_inputs(gap), None);
        assert!(index.test_users(gap).is_empty());
        assert!(index.has_binding(high));
        assert_eq!(index.test_inputs(high), Some(&[][..]));
        assert_eq!(index.test_users(high), [output]);

        solver.rollback_transaction(tx);
        let index = solver.finite_prefix.as_ref().unwrap();
        assert!(!index.has_binding(high));
        assert_eq!(index.test_inputs(high), None);
        assert!(index.test_users(high).is_empty());
        assert!(index.user_heads.is_empty());
        assert!(index.user_edges.is_empty());
    }

    #[test]
    fn prefix_rewind_retains_user_head_for_live_sparse_input() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let high = Sym::from_u32(10_000);
        let output = Sym::from_u32(10_001);
        solver.add(Def::DefineConst(high, Exp::Bool(true)));

        for _ in 0..3 {
            let tx = solver.start_transaction();
            solver.add(Def::DefineConst(output, Exp::Var(high)));
            let index = solver.finite_prefix.as_ref().unwrap();
            assert_eq!(index.test_users(high), [output]);
            assert_eq!((index.user_heads.len(), index.user_heads.capacity()), (10_001, 10_001));

            solver.rollback_transaction(tx);
            let index = solver.finite_prefix.as_ref().unwrap();
            assert!(index.has_binding(high));
            assert_eq!(index.test_inputs(high), Some(&[][..]));
            assert!(index.test_users(high).is_empty());
            assert_eq!((index.user_heads.len(), index.user_heads.capacity()), (10_001, 10_001));
        }
    }

    #[test]
    #[should_panic(expected = "定义须按相反顺序撤销")]
    fn prefix_rewind_rejects_out_of_order_users() {
        let ctx = Context::new(Config::new());
        let mut index = PrefixIndex::new(&ctx);
        let [input, first, second] = [0, 1, 2].map(Sym::from_u32);
        for output in [first, second] {
            index.record_inputs(output, DefinitionInputs::Local(Box::new([input])));
        }
        index.remove_inputs(first);
    }

    #[test]
    #[should_panic(expected = "定义须按相反顺序撤销")]
    fn prefix_rewind_rejects_out_of_order_users_with_disjoint_inputs() {
        let ctx = Context::new(Config::new());
        let mut index = PrefixIndex::new(&ctx);
        let [x, y, first, second] = [0, 1, 2, 3].map(Sym::from_u32);
        index.record_inputs(first, DefinitionInputs::Local(Box::new([x])));
        index.record_inputs(second, DefinitionInputs::Local(Box::new([y])));
        index.remove_inputs(first);
    }
}
