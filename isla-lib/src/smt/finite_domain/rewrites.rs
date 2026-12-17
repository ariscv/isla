//! Z3 表达式的纯改写结果由本代的 Context 引用保活。输入依赖索引借用断言根。
use super::*;
use crate::executor::stats::memory_stats::map_bytes;
use prefix_index::ProjectionAsts;
use projection::{ast_children, AstChildren, FoldOp};
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::mem::size_of;
use std::num::NonZeroUsize;
use witness_shadow::owned_ast;

pub(super) type Replacement = (Z3_ast, Z3_ast);
#[derive(Clone, Copy)]
struct Rebuilt {
    raw: Z3_ast,
    truth: Option<bool>,
}

type ByNode = ahash::AHashMap<Z3_ast, Rebuilt>;
type ByAssertion = HashMap<Z3_ast, Narrowed>;

#[cfg(test)]
thread_local! {
    pub(super) static SUBGRAPH_ARGUMENT_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static AFTER_SUBGRAPH_REBUILD: Cell<Option<fn(&InputDependencies)>> = const { Cell::new(None) };
}

#[inline]
unsafe fn subgraph_argument(z3: Z3_context, app: Z3_app, index: u32) -> Z3_ast {
    #[cfg(test)]
    SUBGRAPH_ARGUMENT_READS.set(SUBGRAPH_ARGUMENT_READS.get() + 1);
    Z3_get_app_arg(z3, app, index)
}

#[derive(Clone, Copy)]
struct Narrowed {
    unchanged: bool,
    truth: Option<bool>,
    residual: Z3_ast,
}

enum Narrowing<'ctx> {
    Independent,
    Cached(Narrowed, Ast<'ctx>),
    Rebuilt(bool, Option<bool>, Ast<'ctx>),
}

struct Generation<'ctx, K, V> {
    asts: ProjectionAsts<'ctx>,
    entries: RefCell<HashMap<K, V>>,
}

impl<'ctx, K, V> Generation<'ctx, K, V> {
    fn new(ctx: &'ctx Context) -> Self {
        Self { asts: ProjectionAsts::new(ctx), entries: Default::default() }
    }

    fn heap_bytes(&self) -> usize {
        self.asts.heap_bytes() + map_bytes::<K, V>(self.entries.borrow().capacity())
    }
}

// 单锚点和联合边界可以相隔多个臂。每张表只在自身被查询后换代。
struct Recent<'ctx, K, V> {
    current: Generation<'ctx, K, V>,
    previous: Generation<'ctx, K, V>,
}

impl<'ctx, K, V> Recent<'ctx, K, V> {
    fn new(ctx: &'ctx Context) -> Self {
        Self { current: Generation::new(ctx), previous: Generation::new(ctx) }
    }

    fn advance(&mut self) {
        if !self.current.entries.get_mut().is_empty() {
            self.previous = std::mem::replace(&mut self.current, Generation::new(self.previous.asts.ctx));
        }
    }

    fn heap_bytes(&self) -> usize {
        self.current.heap_bytes() + self.previous.heap_bytes()
    }
}

/// 普通断言的改写按 AST 和实际代入项共享。守卫及临时绑定随活跃臂换代。
pub(super) struct ScopedRewriteCache<'ctx> {
    base_rewrites: Rewrites<'ctx>,
    guard_rewrites: Rewrites<'ctx>,
}

impl<'ctx> ScopedRewriteCache<'ctx> {
    pub(super) fn new(ctx: &'ctx Context) -> Self {
        Self { base_rewrites: Rewrites::new(ctx), guard_rewrites: Rewrites::new(ctx) }
    }

    pub(super) fn for_assertion(&self, is_guard: bool) -> &Rewrites<'ctx> {
        if is_guard {
            &self.guard_rewrites
        } else {
            &self.base_rewrites
        }
    }

    pub(super) fn advance(&mut self) {
        self.guard_rewrites.advance();
        // 沿用普通纯改写的 32,768 引用软水位，换代时保留上一代热查询。
        const BASE_REWRITE_AST_WATERMARK: usize = 32_768;
        if self.base_rewrites.retained_ast_count() > BASE_REWRITE_AST_WATERMARK {
            self.base_rewrites.advance();
        }
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.guard_rewrites.heap_bytes() + self.base_rewrites.heap_bytes()
    }
}

pub(super) struct Rewrites<'ctx> {
    single: Recent<'ctx, (Z3_ast, Z3_ast, Z3_ast), ProjectedFact>,
    joint: Recent<'ctx, Vec<Replacement>, ByAssertion>,
    simplified: Recent<'ctx, Z3_ast, (Option<bool>, Z3_ast)>,
}

impl<'ctx> Rewrites<'ctx> {
    pub(super) fn new(ctx: &'ctx Context) -> Self {
        Self { single: Recent::new(ctx), joint: Recent::new(ctx), simplified: Recent::new(ctx) }
    }

    pub(super) fn advance(&mut self) {
        self.single.advance();
        self.joint.advance();
        self.simplified.advance();
    }

    fn retained_ast_count(&self) -> usize {
        self.single.current.asts.retained_count()
            + self.joint.current.asts.retained_count()
            + self.simplified.current.asts.retained_count()
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.single.heap_bytes()
            + self.joint.heap_bytes()
            + self.simplified.heap_bytes()
            + [&self.joint.current, &self.joint.previous]
                .into_iter()
                .map(|g| {
                    g.entries
                        .borrow()
                        .iter()
                        .map(|(key, values)| {
                            key.capacity() * size_of::<Replacement>() + map_bytes::<Z3_ast, Narrowed>(values.capacity())
                        })
                        .sum::<usize>()
                })
                .sum::<usize>()
    }

    pub(super) fn single(
        &self,
        anchor: Z3_ast,
        value: Z3_ast,
        root: Z3_ast,
        compute: impl FnOnce() -> Option<ProjectedFact>,
    ) -> Option<ProjectedFact> {
        let key = (anchor, value, root);
        if let Some(&fact) = self.single.current.entries.borrow().get(&key) {
            return Some(fact);
        }
        let fact = self.single.previous.entries.borrow().get(&key).copied().map(Some).unwrap_or_else(compute)?;
        for key in [anchor, value, root].into_iter().chain(fact.literal) {
            self.single.current.asts.retain(key);
        }
        self.single.current.entries.borrow_mut().insert(key, fact);
        Some(fact)
    }

    pub(super) fn narrow(
        &self,
        replacements: &[Replacement],
        original: &Ast<'ctx>,
        dependencies: &mut InputDependencies,
        subgraphs: &mut SubgraphRewrites<'ctx>,
    ) -> Option<(bool, Option<bool>, Ast<'ctx>)> {
        #[cfg(test)]
        NARROW_CALLS.set(NARROW_CALLS.get() + 1);
        if stopping() {
            return None;
        }
        let (unchanged, truth, residual) = match self.prepare_narrow(replacements, original, dependencies, subgraphs)? {
            Narrowing::Independent => {
                let (truth, residual) = self.simplified(original.clone());
                return (!stopping()).then_some((true, truth, residual));
            }
            Narrowing::Cached(fact, residual) => (fact.unchanged, fact.truth, residual),
            Narrowing::Rebuilt(unchanged, truth, mut residual) => {
                let truth = truth.or_else(|| residual.structural_bool());
                (unchanged, truth, residual)
            }
        };
        if stopping() {
            return None;
        }
        self.remember_narrow(replacements, original, unchanged, truth, &residual);
        Some((unchanged, truth, residual))
    }

    fn prepare_narrow(
        &self,
        replacements: &[Replacement],
        original: &Ast<'ctx>,
        dependencies: &mut InputDependencies,
        subgraphs: &mut SubgraphRewrites<'ctx>,
    ) -> Option<Narrowing<'ctx>> {
        if replacements.is_empty() {
            return Some(Narrowing::Independent);
        }
        for generation in [&self.joint.current, &self.joint.previous] {
            let entries = generation.entries.borrow();
            if let Some(&fact) = entries.get(replacements).and_then(|facts| facts.get(&original.z3_ast)) {
                return Some(Narrowing::Cached(fact, generation.asts.get(fact.residual)));
            }
        }
        if original.ctx.has_unbounded_rewriting() && !dependencies.affected(original, replacements)? {
            return Some(Narrowing::Independent);
        }
        if let Some((truth, changed)) = ground::AstEvaluator::new(original.ctx).evaluate(original.z3_ast, replacements)
        {
            return Some(Narrowing::Rebuilt(!changed, Some(truth), Ast::mk_bool(original.ctx, truth)));
        }
        let (residual, folded) = subgraphs.substitute(original, replacements, dependencies, true)?;
        let unchanged = residual.z3_ast == original.z3_ast;
        let residual = folded.map_or(residual, |truth| Ast::mk_bool(original.ctx, truth));
        Some(Narrowing::Rebuilt(unchanged, folded, residual))
    }

    fn remember_narrow(
        &self,
        replacements: &[Replacement],
        original: &Ast<'ctx>,
        unchanged: bool,
        truth: Option<bool>,
        residual: &Ast<'ctx>,
    ) {
        let mut tables = self.joint.current.entries.borrow_mut();
        if let Some(facts) = tables.get(replacements) {
            if facts.contains_key(&original.z3_ast) {
                return;
            }
        } else {
            for &(anchor, value) in replacements {
                self.joint.current.asts.retain(anchor);
                self.joint.current.asts.retain(value);
            }
            tables.insert(replacements.to_vec(), HashMap::new());
        }
        self.joint.current.asts.retain(original.z3_ast);
        self.joint.current.asts.retain(residual.z3_ast);
        let fact = Narrowed { unchanged, truth, residual: residual.z3_ast };
        tables.get_mut(replacements).unwrap().insert(original.z3_ast, fact);
    }

    pub(super) fn narrow_batch(
        &self,
        replacements: &[Replacement],
        originals: &[&Ast<'ctx>],
        dependencies: &mut InputDependencies,
        subgraphs: &mut SubgraphRewrites<'ctx>,
    ) -> Option<Vec<(bool, Option<bool>, Ast<'ctx>)>> {
        if let [original] = originals {
            return Some(vec![self.narrow(replacements, original, dependencies, subgraphs)?]);
        }
        #[cfg(test)]
        NARROW_CALLS.set(NARROW_CALLS.get() + originals.len());
        let mut facts = Vec::with_capacity(originals.len());
        let mut independent = Vec::new();
        let mut pending = Vec::new();
        for original in originals {
            if stopping() {
                return None;
            }
            match self.prepare_narrow(replacements, original, dependencies, subgraphs)? {
                Narrowing::Independent => {
                    independent.push(*original);
                    facts.push((false, true, None));
                }
                Narrowing::Cached(fact, residual) => {
                    facts.push((true, fact.unchanged, Some((fact.truth, residual))));
                }
                Narrowing::Rebuilt(unchanged, Some(truth), residual) => {
                    facts.push((true, unchanged, Some((Some(truth), residual))));
                }
                Narrowing::Rebuilt(unchanged, None, residual) => {
                    pending.push(residual);
                    facts.push((true, unchanged, None));
                }
            }
        }
        let mut narrowed = batch::simplify_bools(&pending)?.into_iter();
        let mut independent = self.simplified_batch(&independent)?.into_iter();
        if stopping() {
            return None;
        }
        Some(
            originals
                .iter()
                .zip(facts)
                .map(|(original, (joint, unchanged, ready))| {
                    let (truth, residual) = ready.unwrap_or_else(|| {
                        if joint {
                            narrowed.next().unwrap()
                        } else {
                            independent.next().unwrap()
                        }
                    });
                    if joint {
                        self.remember_narrow(replacements, original, unchanged, truth, &residual);
                    }
                    (unchanged, truth, residual)
                })
                .collect(),
        )
    }

    fn needs_after_narrow(truth: Option<bool>, residual: &Ast<'ctx>) -> bool {
        !residual.ctx.has_unbounded_rewriting() || (truth.is_none() && !projection::is_literal_shape(residual))
    }

    pub(super) fn after_narrow(&self, truth: Option<bool>, residual: Ast<'ctx>) -> (Option<bool>, Ast<'ctx>) {
        if !Self::needs_after_narrow(truth, &residual) {
            return (truth, residual);
        }
        // 未知的复杂残余仍需走原入口，不能用前一次 Z3 输出推定不动点。
        #[cfg(test)]
        AFTER_NARROW.set(AFTER_NARROW.get() + 1);
        self.simplified(residual)
    }

    pub(super) fn after_narrow_batch(&self, facts: &mut [(Option<bool>, Ast<'ctx>)]) -> Option<()> {
        let (indices, roots): (Vec<_>, Vec<_>) = facts
            .iter()
            .enumerate()
            .filter_map(|(index, (truth, residual))| {
                Self::needs_after_narrow(*truth, residual).then_some((index, residual))
            })
            .unzip();
        #[cfg(test)]
        AFTER_NARROW.set(AFTER_NARROW.get() + roots.len());
        let simplified = self.simplified_batch(&roots)?;
        for (index, fact) in indices.into_iter().zip(simplified) {
            facts[index] = fact;
        }
        Some(())
    }

    fn prepare_simplified(&self, original: &Ast<'ctx>) -> Option<(Option<bool>, Ast<'ctx>)> {
        let key = original.z3_ast;
        for generation in [&self.simplified.current, &self.simplified.previous] {
            if let Some(&(truth, raw)) = generation.entries.borrow().get(&key) {
                return Some((truth, generation.asts.get(raw)));
            }
        }
        ground::AstEvaluator::new(original.ctx)
            .evaluate(key, &[])
            .map(|(truth, _)| (Some(truth), Ast::mk_bool(original.ctx, truth)))
    }

    fn remember_simplified(&self, original: &Ast<'ctx>, truth: Option<bool>, residual: &Ast<'ctx>) {
        let mut entries = self.simplified.current.entries.borrow_mut();
        entries.entry(original.z3_ast).or_insert_with(|| {
            self.simplified.current.asts.retain(original.z3_ast);
            self.simplified.current.asts.retain(residual.z3_ast);
            (truth, residual.z3_ast)
        });
    }

    pub(super) fn simplified(&self, original: Ast<'ctx>) -> (Option<bool>, Ast<'ctx>) {
        let (truth, residual) = self.prepare_simplified(&original).unwrap_or_else(|| {
            let mut value = original.clone();
            (value.structural_bool(), value)
        });
        if stopping() {
            return (None, residual);
        }
        self.remember_simplified(&original, truth, &residual);
        (truth, residual)
    }

    fn simplified_batch(&self, originals: &[&Ast<'ctx>]) -> Option<Vec<(Option<bool>, Ast<'ctx>)>> {
        let mut facts = Vec::with_capacity(originals.len());
        let mut pending = Vec::new();
        for original in originals {
            if stopping() {
                return None;
            }
            let fact = self.prepare_simplified(original);
            if fact.is_none() {
                pending.push((*original).clone());
            }
            facts.push(fact);
        }
        let mut simplified = batch::simplify_bools(&pending)?.into_iter();
        if stopping() {
            return None;
        }
        Some(
            originals
                .iter()
                .zip(facts)
                .map(|(original, ready)| {
                    let (truth, residual) = ready.unwrap_or_else(|| simplified.next().unwrap());
                    self.remember_simplified(original, truth, &residual);
                    (truth, residual)
                })
                .collect(),
        )
    }
}

#[repr(transparent)]
#[derive(Clone, Copy)]
struct DepChild(Z3_ast);

impl DepChild {
    fn new(ast: Z3_ast, index: Option<NonZeroUsize>) -> Self {
        if let Some(index) = index {
            // 编号只用于下标。Rust 的 Vec 长度在 isize::MAX 以内，左移一位后仍能表示。
            Self(ptr::without_provenance_mut(((index.get() - 1) << 1) | 1))
        } else {
            assert!(!ast.is_null() && ast.addr() & 1 == 0, "Z3 子项指针必须对齐");
            Self(ast)
        }
    }

    #[inline]
    fn index(self) -> Option<usize> {
        let addr = self.0.addr();
        (addr & 1 != 0).then_some(addr >> 1)
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<DepChild>() == 8);

struct DepNode {
    mask: u128,
    ast: Z3_ast,
    children_start: usize,
    result_ast: Cell<Z3_ast>,
    num_args: u32,
    fold_op: Cell<FoldOp>,
    result_truth: Cell<u8>,
    result_flags: Cell<u8>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<DepNode>() == 48);

impl DepNode {
    // 不透明节点没有子项，用无法成为 Vec 下标的值区分普通叶节点。
    const OPAQUE: usize = usize::MAX;
    const FLAG_CHANGED: u8 = 1 << 0;
    // 本槽持有一份 Z3 引用，由 DirtyResults 释放或移交给返回值。
    const FLAG_OWNED: u8 = 1 << 1;

    fn children<'a>(&self, edges: &'a [DepChild]) -> &'a [DepChild] {
        &edges[self.children_start..self.children_start + self.num_args as usize]
    }

    fn truth(&self) -> Option<bool> {
        match self.result_truth.get() {
            0 => None,
            1 => Some(false),
            2 => Some(true),
            _ => panic!("无效的改写真值编码"),
        }
    }

    fn substitute_leaf<'ctx>(
        &self,
        ctx: &'ctx Context,
        replacements: &[Replacement],
    ) -> Option<(Z3_ast, Option<Ast<'ctx>>)> {
        unsafe {
            if self.children_start == Self::OPAQUE && Z3_get_ast_kind(ctx.z3_ctx, self.ast) == AstKind::Quantifier {
                let (from, to): (Vec<_>, Vec<_>) = replacements.iter().copied().unzip();
                // 输入根保活量词及其子式。
                let owned = Ast::substitute_many_native(ctx, self.ast, &from, &to)?;
                let raw = owned.z3_ast;
                Some((raw, (raw != self.ast).then_some(owned)))
            } else {
                Some((self.ast, None))
            }
        }
    }
}

#[derive(Default)]
struct RewriteArguments {
    inline: [Z3_ast; 8],
    wide: Vec<Z3_ast>,
}

impl RewriteArguments {
    fn prepare(
        &mut self,
        children: &[DepChild],
        mut resolve: impl FnMut(usize) -> (Z3_ast, bool),
    ) -> (&[Z3_ast], bool) {
        let args = if children.len() <= self.inline.len() {
            &mut self.inline[..children.len()]
        } else {
            self.wide.resize(children.len(), ptr::null_mut());
            &mut self.wide[..]
        };
        let mut changed = false;
        for (arg, &child) in args.iter_mut().zip(children) {
            if let Some(index) = child.index() {
                let (raw, child_changed) = resolve(index);
                *arg = raw;
                changed |= child_changed;
            } else {
                *arg = child.0;
            }
        }
        (args, changed)
    }
}

struct DirtyResults<'a> {
    z3: Z3_context,
    apps: &'a [DepNode],
    dirty: Vec<usize>,
}

impl DirtyResults<'_> {
    fn write(&mut self, index: usize, result: Rebuilt, owned: Option<Ast<'_>>) {
        let node = &self.apps[index];
        debug_assert!(node.result_ast.get().is_null() && !result.raw.is_null());
        // 先预留空间，扩容失败时仍由 Ast 释放引用。
        self.dirty.reserve(1);
        let mut flags = if result.raw != node.ast { DepNode::FLAG_CHANGED } else { 0 };
        if let Some(owned) = owned {
            debug_assert_eq!(owned.z3_ast, result.raw);
            debug_assert_eq!(owned.ctx.z3_ctx, self.z3);
            std::mem::forget(owned);
            flags |= DepNode::FLAG_OWNED;
        }
        self.dirty.push(index);
        node.result_truth.set(result.truth.map_or(0, |truth| 1 + u8::from(truth)));
        node.result_flags.set(flags);
        node.result_ast.set(result.raw);
    }

    fn take_root<'ctx>(&mut self, index: usize, ctx: &'ctx Context) -> Ast<'ctx> {
        let node = &self.apps[index];
        let raw = node.result_ast.get();
        assert!(!raw.is_null(), "受影响的根必须已有改写结果");
        debug_assert_eq!(ctx.z3_ctx, self.z3);
        let flags = node.result_flags.get();
        if flags & DepNode::FLAG_OWNED != 0 {
            node.result_flags.set(flags & !DepNode::FLAG_OWNED);
            Ast { ctx, z3_ast: raw }
        } else {
            unsafe { owned_ast(ctx, raw) }
        }
    }
}

impl Drop for DirtyResults<'_> {
    fn drop(&mut self) {
        for &index in &self.dirty {
            let node = &self.apps[index];
            let raw = node.result_ast.replace(ptr::null_mut());
            let flags = node.result_flags.replace(0);
            if flags & DepNode::FLAG_OWNED != 0 {
                unsafe { Z3_dec_ref(self.z3, raw) };
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RootLifetime {
    MayDropBeforeCache,
    // 调用方必须持有所有经此索引访问的根，直至共享改写表释放。
    OutlivesCache,
}

// 索引借用调用方持有的根及其子项。取模碰撞只多标记依赖，不漏掉实际的替换。
pub(super) struct InputDependencies {
    anchors: ahash::AHashMap<Z3_ast, (u128, bool)>,
    index: DependencyIndex,
    root_lifetime: RootLifetime,
}

#[derive(Default)]
struct DependencyIndex {
    nodes: ahash::AHashMap<Z3_ast, Option<NonZeroUsize>>,
    apps: Vec<DepNode>,
    children: Vec<DepChild>,
}

impl InputDependencies {
    #[cfg(test)]
    pub(super) fn result_slots(&self) -> impl Iterator<Item = (Z3_ast, u8)> + '_ {
        self.index.apps.iter().map(|node| (node.result_ast.get(), node.result_flags.get()))
    }

    #[cfg(test)]
    pub(super) fn cached_mask_count(&self) -> usize {
        self.index.nodes.len()
    }

    #[cfg(test)]
    pub(super) fn index_storage_sizes(&self) -> (usize, usize, usize) {
        (self.index.nodes.len(), self.index.apps.len(), self.index.children.len())
    }

    pub(super) fn new(inputs: impl Iterator<Item = (usize, Z3_ast)>) -> Self {
        Self::with_root_lifetime(inputs, RootLifetime::MayDropBeforeCache)
    }

    pub(super) fn with_root_lifetime(
        inputs: impl Iterator<Item = (usize, Z3_ast)>,
        root_lifetime: RootLifetime,
    ) -> Self {
        Self::with_required(inputs.map(|(index, anchor)| (index, anchor, false)), root_lifetime)
    }

    pub(super) fn with_required(
        inputs: impl Iterator<Item = (usize, Z3_ast, bool)>,
        root_lifetime: RootLifetime,
    ) -> Self {
        let mut anchors = ahash::AHashMap::new();
        for (index, anchor, required) in inputs {
            let (mask, always_replaced) = anchors.entry(anchor).or_insert((0, false));
            *mask |= arithmetic::input_bit(index);
            *always_replaced |= required;
        }
        Self { anchors, index: DependencyIndex::default(), root_lifetime }
    }

    pub(super) fn mask(&mut self, root: Z3_ast, z3: Z3_context) -> Option<u128> {
        let index = self.index.scan::<false>(root, z3, &self.anchors, None)?;
        Some(index.map_or(0, |index| self.index.apps[index.get() - 1].mask))
    }

    fn replacement_mask(&self, replacements: &[Replacement]) -> u128 {
        replacements.iter().fold(0, |mask, (from, _)| mask | self.anchors[from].0)
    }

    fn replacements_for_mask(&self, replacements: &[Replacement], mask: u128) -> Vec<Replacement> {
        replacements.iter().copied().filter(|(from, _)| self.anchors[from].0 & mask != 0).collect()
    }

    fn affected(&mut self, original: &Ast, replacements: &[Replacement]) -> Option<bool> {
        let active = self.replacement_mask(replacements);
        Some(self.mask(original.z3_ast, original.ctx.z3_ctx)? & active != 0)
    }
}

impl DependencyIndex {
    // 外层 None 表示中断，内层 None 表示该节点的依赖掩码为零。
    fn scan<const OVERLAY: bool>(
        &mut self,
        root: Z3_ast,
        z3: Z3_context,
        anchors: &ahash::AHashMap<Z3_ast, (u128, bool)>,
        shared: Option<&Self>,
    ) -> Option<Option<NonZeroUsize>> {
        let shared = OVERLAY.then(|| shared.expect("局部依赖扫描必须提供共享索引"));
        let shared_nodes = shared.map(|index| &index.nodes);
        let shared_apps = shared.map_or(&[][..], |index| index.apps.as_slice());
        let offset = shared_apps.len();
        if let Some(&index) = shared_nodes.and_then(|nodes| nodes.get(&root)).or_else(|| self.nodes.get(&root)) {
            return Some(index);
        }
        enum Step {
            Visit(Z3_ast),
            Merge(Z3_ast, u32, u128),
        }
        let single_anchor = anchors.len() == 1;
        let mut pending = vec![Step::Visit(root)];
        let mut pending_children = Vec::new();
        let mut completed: Vec<Option<NonZeroUsize>> = Vec::new();
        while let Some(step) = pending.pop() {
            if z3_timeout::substitution_stopped() || bool_expired() {
                return None;
            }
            let (entry, ast, mask, children_start, num_args) = match step {
                Step::Merge(node, arity, own_mask) => {
                    let first_index = completed.len() - arity as usize;
                    let indices = &completed[first_index..];
                    let mask = indices.iter().flatten().fold(own_mask, |union, index| {
                        let index = index.get() - 1;
                        let child =
                            if OVERLAY && index < offset { &shared_apps[index] } else { &self.apps[index - offset] };
                        union | child.mask
                    });
                    let first_child = pending_children.len() - arity as usize;
                    let start = self.children.len();
                    if mask != 0 {
                        // 子项按逆序访问，保存边时恢复原有实参顺序。
                        self.children.extend(
                            pending_children[first_child..]
                                .iter()
                                .zip(indices.iter().rev())
                                .map(|(&child, &index)| DepChild::new(child, index)),
                        );
                    }
                    completed.truncate(first_index);
                    pending_children.truncate(first_child);
                    (self.nodes.entry(node), node, mask, start, arity)
                }
                Step::Visit(node) => {
                    if let Some(&index) = shared_nodes.and_then(|nodes| nodes.get(&node)) {
                        // 即使掩码为零，已有的共享记录也足以结束此子图的扫描。
                        completed.push(index);
                        continue;
                    }
                    let entry = self.nodes.entry(node);
                    if let Entry::Occupied(entry) = &entry {
                        completed.push(*entry.get());
                        continue;
                    }
                    let (mut mask, required) = anchors.get(&node).copied().unwrap_or_default();
                    // 同时代入在命中的节点处结束。该锚点生效时，无需记录它后代的依赖。
                    let start = if mask != 0 && (required || single_anchor) {
                        0
                    } else {
                        unsafe {
                            match ast_children(z3, node) {
                                AstChildren::Application(app, arity) => {
                                    let start = pending_children.len();
                                    // 宽析取还需在实参之间检查分区和布尔反证的限时。
                                    let partition = z3_timeout::partition_active();
                                    for i in 0..arity {
                                        if bool_expired() || (partition && z3_timeout::rewrite_stopped()) {
                                            return None;
                                        }
                                        pending_children.push(subgraph_argument(z3, app, i));
                                    }
                                    pending.push(Step::Merge(node, arity, mask));
                                    pending.extend(pending_children[start..].iter().copied().map(Step::Visit));
                                    continue;
                                }
                                AstChildren::Leaf => 0,
                                // 量词的绑定深度和模式交给 Z3 按替换表处理。
                                AstChildren::Opaque => {
                                    mask = u128::MAX;
                                    DepNode::OPAQUE
                                }
                            }
                        }
                    };
                    (entry, node, mask, start, 0)
                }
            };
            let Entry::Vacant(entry) = entry else { panic!("依赖节点只能登记一次") };
            let index = (mask != 0).then(|| {
                self.apps.push(DepNode {
                    mask,
                    ast,
                    children_start,
                    result_ast: Cell::new(ptr::null_mut()),
                    num_args,
                    fold_op: Cell::new(FoldOp::Unknown),
                    result_truth: Cell::new(0),
                    result_flags: Cell::new(0),
                });
                // 局部编号接在共享编号之后，共享边与局部边可使用相同的表示。
                NonZeroUsize::new(offset + self.apps.len()).unwrap()
            });
            entry.insert(index);
            completed.push(index);
        }
        Some(completed.pop().expect("根节点必须已有依赖记录"))
    }
}

/// 同一证明内共享原生改写，逐根结果由依赖索引记录。
pub(super) struct SubgraphRewrites<'ctx> {
    asts: ProjectionAsts<'ctx>,
    bool_literals: Option<[Ast<'ctx>; 2]>,
    by_fold: [ahash::AHashMap<Vec<Replacement>, usize>; 2],
    tables: Vec<ByNode>,
    remaining: usize,
    in_candidate: bool,
}

impl<'ctx> SubgraphRewrites<'ctx> {
    pub(super) fn new(ctx: &'ctx Context) -> Self {
        // 每个节点记录和首次登记的替换对各占一个额度。
        const SUBGRAPH_BUDGET: usize = 262_144;
        Self {
            asts: ProjectionAsts::new(ctx),
            bool_literals: None,
            by_fold: Default::default(),
            tables: Vec::new(),
            remaining: SUBGRAPH_BUDGET,
            in_candidate: false,
        }
    }

    #[cfg(test)]
    pub(super) fn set_remaining_budget(&mut self, budget: usize) {
        self.remaining = budget;
    }

    // 新候选的替换对和首个结果都放不下时，释放旧表以恢复本组断言间的共享。
    // 只在候选边界换表。依赖索引仍借用原断言，上一组交付的结果各自持有引用。
    pub(super) fn begin_candidate(&mut self, inputs: usize) {
        if self.remaining <= inputs {
            *self = Self::new(self.asts.ctx);
        }
        self.in_candidate = true;
    }

    #[cfg(test)]
    pub(super) fn retained_ast_count(&self) -> usize {
        self.asts.retained_count()
    }

    pub(super) fn substitute_once(
        &self,
        original: &Ast<'ctx>,
        replacements: &[Replacement],
        shared_deps: &InputDependencies,
    ) -> Option<Ast<'ctx>> {
        let ctx = original.ctx;
        let z3 = ctx.z3_ctx;
        let active = shared_deps.replacement_mask(replacements);
        let shared = &shared_deps.index;
        let mut local = DependencyIndex::default();
        let root_index = local.scan::<true>(original.z3_ast, z3, &shared_deps.anchors, Some(shared))?;
        let offset = shared.apps.len();
        let dependency = |index: usize| {
            if index < offset {
                (&shared.apps[index], shared.children.as_slice())
            } else {
                (&local.apps[index - offset], local.children.as_slice())
            }
        };
        let Some(root_index) = root_index.map(|index| index.get() - 1).filter(|&i| dependency(i).0.mask & active != 0)
        else {
            return (!stopping()).then(|| original.clone());
        };

        enum Step {
            Visit(usize),
            Rebuild(usize),
        }
        // 布尔折叠只额外记录真值，两类表的 raw 都是未化简的代入式。
        // 同一组替换在两张表中可以覆盖不同子图，须按节点查找。
        let lookup = |pairs: &[Replacement]| self.by_fold.each_ref().map(|table| table.get(pairs).copied());
        let full_tables = lookup(replacements);
        let mut groups = ahash::AHashMap::new();
        // 每个临时改写结果由本次调用拥有。共享节点的 Cell 全程保持原状。
        let mut results: ahash::AHashMap<usize, (Z3_ast, Option<Ast<'ctx>>)> = ahash::AHashMap::new();
        let mut args = RewriteArguments::default();
        let mut pending = vec![Step::Visit(root_index)];
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            let (index, raw, owned) = match step {
                Step::Visit(index) => {
                    if results.contains_key(&index) {
                        continue;
                    }
                    let (node, edges) = dependency(index);
                    // 即使是恒等替换，也在命中锚点时结束遍历。
                    if let Some(&(_, to)) = replacements.iter().find(|&&(from, _)| from == node.ast) {
                        results.insert(index, (to, None));
                        continue;
                    }
                    if index < offset && !self.tables.is_empty() {
                        let mask = node.mask & active;
                        let tables = if mask == active {
                            full_tables
                        } else {
                            *groups.entry(mask).or_insert_with(|| {
                                let relevant = shared_deps.replacements_for_mask(replacements, mask);
                                lookup(&relevant)
                            })
                        };
                        if let Some(cached) = tables.into_iter().flatten().find_map(|i| self.tables[i].get(&node.ast)) {
                            results.insert(index, (cached.raw, None));
                            continue;
                        }
                    }
                    if node.num_args != 0 {
                        pending.push(Step::Rebuild(index));
                        pending.extend(
                            node.children(edges)
                                .iter()
                                .filter_map(|child| child.index())
                                .filter(|&i| dependency(i).0.mask & active != 0)
                                .map(Step::Visit),
                        );
                        continue;
                    }
                    let (raw, owned) = node.substitute_leaf(ctx, replacements)?;
                    (index, raw, owned)
                }
                Step::Rebuild(index) => {
                    let (node, edges) = dependency(index);
                    let (args, changed) = args.prepare(node.children(edges), |child| {
                        let child_ast = dependency(child).0;
                        if let Some(&(raw, _)) = results.get(&child) {
                            (raw, raw != child_ast.ast)
                        } else {
                            assert_eq!(child_ast.mask & active, 0, "受影响的子项必须已有改写结果");
                            (child_ast.ast, false)
                        }
                    });
                    let owned = changed.then(|| unsafe {
                        let raw = Z3_update_term(z3, node.ast, node.num_args, args.as_ptr());
                        owned_ast(ctx, raw)
                    });
                    (index, owned.as_ref().map_or(node.ast, |ast| ast.z3_ast), owned)
                }
            };
            results.insert(index, (raw, owned));
            #[cfg(test)]
            {
                SUBGRAPH_REBUILDS.set(SUBGRAPH_REBUILDS.get() + 1);
                if let Some(hook) = AFTER_SUBGRAPH_REBUILD.take() {
                    hook(shared_deps);
                }
            }
        }
        (!stopping()).then(|| {
            let (raw, owned) = results.remove(&root_index).expect("受影响的根必须已有改写结果");
            owned.unwrap_or_else(|| unsafe { owned_ast(ctx, raw) })
        })
    }

    pub(super) fn substitute(
        &mut self,
        original: &Ast<'ctx>,
        replacements: &[Replacement],
        dependencies: &mut InputDependencies,
        fold_booleans: bool,
    ) -> Option<(Ast<'ctx>, Option<bool>)> {
        #[cfg(test)]
        SUBGRAPH_SUBSTITUTIONS.set(SUBGRAPH_SUBSTITUTIONS.get() + 1);
        let z3 = original.ctx.z3_ctx;
        let root = original.z3_ast;
        let active = dependencies.replacement_mask(replacements);
        let root_index = dependencies
            .index
            .scan::<false>(root, z3, &dependencies.anchors, None)?
            .map(|index| index.get() - 1)
            .filter(|&index| dependencies.index.apps[index].mask & active != 0);
        let Some(root_index) = root_index else {
            return (!stopping()).then(|| (original.clone(), None));
        };
        let fold = fold_booleans && original.ctx.has_unbounded_rewriting();
        enum Step {
            Visit(usize),
            Rebuild(usize, Option<usize>),
        }
        let table_indices = &mut self.by_fold[usize::from(fold)];
        // 一项替换时，任何受影响的子式都使用同一张表。
        let single_table = (replacements.len() == 1).then(|| table_indices.get(replacements).copied()).flatten();
        if let Some(&cached) = single_table.and_then(|index| self.tables[index].get(&root)) {
            return (!stopping()).then(|| (unsafe { owned_ast(original.ctx, cached.raw) }, cached.truth));
        }
        let retain_original = dependencies.root_lifetime == RootLifetime::MayDropBeforeCache;
        // 联合投影的断言根共用本候选的输入赋值。跨候选额度耗尽时，仍把这组断言的
        // 受影响子图建完，下一次 begin_candidate 再整体释放。临时绑定及单根代入仍受原额度约束。
        let finish_candidate = self.in_candidate && !retain_original;
        let mut groups = ahash::AHashMap::new();
        let apps = &dependencies.index.apps;
        let edges = &dependencies.index.children;
        let mut results = DirtyResults { z3, apps, dirty: Vec::new() };
        let mut pending = vec![Step::Visit(root_index)];
        let mut args = RewriteArguments::default();
        while let Some(step) = pending.pop() {
            if z3_timeout::substitution_stopped() || bool_expired() {
                return None;
            }
            let (index, table, result, owned) = match step {
                Step::Visit(index) => {
                    let dependency = &apps[index];
                    if !dependency.result_ast.get().is_null() {
                        continue;
                    }
                    let node = dependency.ast;
                    // 命中父节点即结束，恒等替换也遮住其后代。新值不再参与本次代入。
                    if let Some(&(_, to)) = replacements.iter().find(|&&(from, _)| from == node) {
                        results.write(index, Rebuilt { raw: to, truth: None }, None);
                        continue;
                    }
                    let table = single_table.or_else(|| {
                        let mask = dependency.mask & active;
                        *groups.entry(mask).or_insert_with(|| {
                            let local = dependencies.replacements_for_mask(replacements, mask);
                            match table_indices.entry(local) {
                                Entry::Occupied(entry) => Some(*entry.get()),
                                Entry::Vacant(entry) if finish_candidate || self.remaining > entry.key().len() => {
                                    for &(from, to) in entry.key() {
                                        self.asts.retain(from);
                                        self.asts.retain(to);
                                    }
                                    self.remaining = self.remaining.saturating_sub(entry.key().len());
                                    let index = self.tables.len();
                                    self.tables.push(ByNode::new());
                                    entry.insert(index);
                                    Some(index)
                                }
                                Entry::Vacant(_) => None,
                            }
                        })
                    });
                    if let Some(&cached) = table.and_then(|table_index| self.tables[table_index].get(&node)) {
                        results.write(index, cached, None);
                        continue;
                    }
                    if dependency.num_args != 0 {
                        pending.push(Step::Rebuild(index, table));
                        for child in dependency.children(edges) {
                            if let Some(child_index) = child.index() {
                                if apps[child_index].mask & active != 0 {
                                    pending.push(Step::Visit(child_index));
                                }
                            }
                        }
                        continue;
                    }
                    let (raw, owned) = dependency.substitute_leaf(original.ctx, replacements)?;
                    (index, table, Rebuilt { raw, truth: None }, owned)
                }
                Step::Rebuild(index, table) => unsafe {
                    let dependency = &apps[index];
                    let node = dependency.ast;
                    let children = dependency.children(edges);
                    let (args, changed) = args.prepare(children, |child_index| {
                        let child = &apps[child_index];
                        let raw = child.result_ast.get();
                        if raw.is_null() {
                            assert_eq!(child.mask & active, 0, "受影响的子项必须已有改写结果");
                            (child.ast, false)
                        } else {
                            (raw, child.result_flags.get() & DepNode::FLAG_CHANGED != 0)
                        }
                    });
                    let count = dependency.num_args;
                    let truth = if fold {
                        let mut kind = dependency.fold_op.get();
                        if kind == FoldOp::Unknown {
                            // 仅应用节点在依赖索引中记录非零参数个数。
                            kind = FoldOp::classify(z3, projection::ast_as_app_unchecked(z3, node));
                            dependency.fold_op.set(kind);
                        }
                        let [true_ast, false_ast] = self.bool_literals.get_or_insert_with(|| {
                            [Ast::mk_bool(original.ctx, true), Ast::mk_bool(original.ctx, false)]
                        });
                        projection::fold_bool(
                            z3,
                            kind,
                            count,
                            |i| args[i],
                            |i| {
                                children[i]
                                    .index()
                                    .and_then(|child_index| {
                                        let child = &apps[child_index];
                                        if child.result_ast.get().is_null() {
                                            None
                                        } else {
                                            child.truth()
                                        }
                                    })
                                    .or_else(|| match args[i] {
                                        raw if raw == true_ast.z3_ast => Some(true),
                                        raw if raw == false_ast.z3_ast => Some(false),
                                        _ => None,
                                    })
                            },
                        )
                    } else {
                        None
                    };
                    let raw = if changed { Z3_update_term(z3, node, count, args.as_ptr()) } else { node };
                    (index, table, Rebuilt { raw, truth }, None)
                },
            };
            let node = apps[index].ast;
            let owned = if let Some(index) = table.filter(|_| finish_candidate || self.remaining != 0) {
                if retain_original {
                    self.asts.retain(node);
                }
                if let Some(owned) = owned {
                    self.asts.keep(owned);
                } else if result.raw != node {
                    self.asts.retain(result.raw);
                }
                self.remaining = self.remaining.saturating_sub(1);
                self.tables[index].insert(node, result);
                None
            } else if result.raw != node {
                Some(owned.unwrap_or_else(|| unsafe { owned_ast(original.ctx, result.raw) }))
            } else {
                None
            };
            #[cfg(test)]
            SUBGRAPH_REBUILDS.set(SUBGRAPH_REBUILDS.get() + 1);
            results.write(index, result, owned);
            #[cfg(test)]
            if let Some(hook) = AFTER_SUBGRAPH_REBUILD.take() {
                hook(dependencies);
            }
        }
        (!stopping()).then(|| {
            let truth = apps[root_index].truth();
            (results.take_root(root_index, original.ctx), truth)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dep_child_keeps_the_original_pointer_or_a_dense_index() {
        let ctx = Context::new(Config::new());
        let ast = Ast::mk_bool(&ctx, true);
        let child = DepChild::new(ast.z3_ast, None);
        assert_eq!(child.index(), None);
        assert_eq!(child.0, ast.z3_ast);
        assert_eq!(unsafe { Z3_get_bool_value(ctx.z3_ctx, child.0) }, Z3_L_TRUE);

        for (number, index) in [(1, 0), (41, 40), (isize::MAX as usize, isize::MAX as usize - 1)] {
            let child = DepChild::new(ast.z3_ast, Some(NonZeroUsize::new(number).unwrap()));
            assert_eq!(child.index(), Some(index));
            assert_eq!(child.0.addr() & 1, 1);
        }
    }
}
