//! Z3 表达式的纯改写结果由本代的 Context 引用保活。输入依赖索引借用断言根。
use super::*;
use crate::executor::stats::memory_stats::map_bytes;
use prefix_index::ProjectionAsts;
use projection::{ast_children, AstChildren, FoldOp};
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::ops::Range;

type Replacement = (Z3_ast, Z3_ast);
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

enum DepShape {
    Application { native: Z3_app, children: Range<usize>, fold_op: Cell<FoldOp> },
    Leaf,
    Opaque,
}

struct DepNode {
    mask: u128,
    shape: DepShape,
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
    nodes: ahash::AHashMap<Z3_ast, Option<NonZeroUsize>>,
    nonzero_nodes: Vec<DepNode>,
    children: Vec<Z3_ast>,
    root_lifetime: RootLifetime,
}

impl InputDependencies {
    #[cfg(test)]
    pub(super) fn cached_mask_count(&self) -> usize {
        self.nodes.len()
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
        Self { anchors, nodes: Default::default(), nonzero_nodes: Vec::new(), children: Vec::new(), root_lifetime }
    }

    fn node(&self, raw: Z3_ast) -> Option<&DepNode> {
        self.nodes[&raw].map(|index| &self.nonzero_nodes[index.get() - 1])
    }

    pub(super) fn mask(&mut self, root: Z3_ast, z3: Z3_context) -> Option<u128> {
        if let Some(index) = self.nodes.get(&root) {
            return Some(index.map_or(0, |index| self.nonzero_nodes[index.get() - 1].mask));
        }
        enum Step {
            Visit(Z3_ast),
            Merge(Z3_ast, Z3_app, usize),
        }
        let single_anchor = self.anchors.len() == 1;
        let mut pending = vec![Step::Visit(root)];
        let mut pending_children = Vec::new();
        let mut masks = Vec::new();
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            let (entry, mask, shape) = match step {
                Step::Merge(node, app, arity) => {
                    // 合并栈上的本节点及其子项掩码。只有非零掩码应用才保留有序子项。
                    let first_mask = masks.len() - arity - 1;
                    let mask = masks[first_mask..].iter().fold(0, |union, child| union | child);
                    masks.truncate(first_mask);
                    let first_child = pending_children.len() - arity;
                    let start = self.children.len();
                    if mask != 0 {
                        self.children.extend_from_slice(&pending_children[first_child..]);
                    }
                    pending_children.truncate(first_child);
                    let shape = DepShape::Application {
                        native: app,
                        children: start..self.children.len(),
                        fold_op: Cell::new(FoldOp::Unknown),
                    };
                    (self.nodes.entry(node), mask, shape)
                }
                Step::Visit(node) => {
                    let entry = self.nodes.entry(node);
                    if let Entry::Occupied(entry) = &entry {
                        masks.push(entry.get().map_or(0, |index| self.nonzero_nodes[index.get() - 1].mask));
                        continue;
                    }
                    let (mut mask, required) = self.anchors.get(&node).copied().unwrap_or_default();
                    // 同时代入在命中的节点处结束。该锚点生效时，无需记录它后代的依赖。
                    let shape = if mask != 0 && (required || single_anchor) {
                        DepShape::Leaf
                    } else {
                        unsafe {
                            match ast_children(z3, node) {
                                AstChildren::Application(app, arity) => {
                                    let start = pending_children.len();
                                    pending_children.extend((0..arity).map(|i| subgraph_argument(z3, app, i)));
                                    masks.push(mask);
                                    pending.push(Step::Merge(node, app, arity as usize));
                                    pending.extend(pending_children[start..].iter().copied().map(Step::Visit));
                                    continue;
                                }
                                AstChildren::Leaf => DepShape::Leaf,
                                // 量词的绑定深度和模式交给 Z3 按替换表处理。
                                AstChildren::Opaque => {
                                    mask = u128::MAX;
                                    DepShape::Opaque
                                }
                            }
                        }
                    };
                    (entry, mask, shape)
                }
            };
            let Entry::Vacant(entry) = entry else { panic!("依赖节点只能登记一次") };
            let index = (mask != 0).then(|| {
                self.nonzero_nodes.push(DepNode { mask, shape });
                NonZeroUsize::new(self.nonzero_nodes.len()).unwrap()
            });
            entry.insert(index);
            masks.push(mask);
        }
        Some(masks.pop().expect("根节点必须已有依赖掩码"))
    }

    fn replacement_mask(&self, replacements: &[Replacement]) -> u128 {
        replacements.iter().fold(0, |mask, (from, _)| mask | self.anchors[from].0)
    }

    fn affected(&mut self, original: &Ast, replacements: &[Replacement]) -> Option<bool> {
        let active = self.replacement_mask(replacements);
        Some(self.mask(original.z3_ast, original.ctx.z3_ctx)? & active != 0)
    }
}

/// 同一证明内共享原生改写。预算花完后，当前根仍用原有的逐根工作表。
pub(super) struct SubgraphRewrites<'ctx> {
    asts: ProjectionAsts<'ctx>,
    bool_literals: Option<[Ast<'ctx>; 2]>,
    by_fold: [ahash::AHashMap<Vec<Replacement>, usize>; 2],
    tables: Vec<ByNode>,
    remaining: usize,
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
        }
    }

    #[cfg(test)]
    pub(super) fn set_remaining_budget(&mut self, budget: usize) {
        self.remaining = budget;
    }

    #[cfg(test)]
    pub(super) fn retained_ast_count(&self) -> usize {
        self.asts.retained_count()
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
        let root_mask = dependencies.mask(root, z3)? & active;
        if root_mask == 0 {
            return (!stopping()).then(|| (original.clone(), None));
        }
        let fold = fold_booleans && original.ctx.has_unbounded_rewriting();
        enum Step<'a> {
            Visit(Z3_ast, &'a DepNode),
            Rebuild(Z3_ast, Z3_app, &'a Cell<FoldOp>, usize, Option<usize>),
        }
        struct Argument {
            raw: Z3_ast,
            affected: bool,
            truth: Option<bool>,
        }
        let table_indices = &mut self.by_fold[usize::from(fold)];
        // 一项替换时，任何受影响的子式都使用同一张表。
        let single_table = (replacements.len() == 1).then(|| table_indices.get(replacements).copied()).flatten();
        if let Some(&cached) = single_table.and_then(|index| self.tables[index].get(&root)) {
            return (!stopping()).then(|| {
                unsafe { Z3_inc_ref(z3, cached.raw) };
                (Ast { ctx: original.ctx, z3_ast: cached.raw }, cached.truth)
            });
        }
        let retain_original = dependencies.root_lifetime == RootLifetime::MayDropBeforeCache;
        let scratch = ProjectionAsts::new(original.ctx);
        let mut groups = ahash::AHashMap::new();
        let mut done: ByNode = ahash::AHashMap::new();
        let root_dependency = dependencies.node(root).expect("受影响根必须已有非零依赖掩码");
        let mut pending = vec![Step::Visit(root, root_dependency)];
        let mut arguments = Vec::new();
        let mut inline_args = [ptr::null_mut(); 8];
        let mut wide_args = Vec::new();
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            let (node, table, result) = match step {
                Step::Visit(node, dependency) => {
                    let Entry::Vacant(entry) = done.entry(node) else { continue };
                    // 命中父节点即结束，恒等替换也遮住其后代。新值不再参与本次代入。
                    if let Some(&(_, to)) = replacements.iter().find(|&&(from, _)| from == node) {
                        entry.insert(Rebuilt { raw: to, truth: None });
                        continue;
                    }
                    let table = single_table.or_else(|| {
                        let mask = dependency.mask & active;
                        *groups.entry(mask).or_insert_with(|| {
                            let local = replacements
                                .iter()
                                .copied()
                                .filter(|(from, _)| dependencies.anchors[from].0 & mask != 0)
                                .collect::<Vec<_>>();
                            match table_indices.entry(local) {
                                Entry::Occupied(entry) => Some(*entry.get()),
                                Entry::Vacant(entry) if self.remaining > entry.key().len() => {
                                    for &(from, to) in entry.key() {
                                        self.asts.retain(from);
                                        self.asts.retain(to);
                                    }
                                    self.remaining -= entry.key().len();
                                    let index = self.tables.len();
                                    self.tables.push(ByNode::new());
                                    entry.insert(index);
                                    Some(index)
                                }
                                Entry::Vacant(_) => None,
                            }
                        })
                    });
                    if let Some(&cached) = table.and_then(|index| self.tables[index].get(&node)) {
                        entry.insert(cached);
                        continue;
                    }
                    let raw = unsafe {
                        match &dependency.shape {
                            DepShape::Application { native, children, fold_op } => {
                                pending.push(Step::Rebuild(node, *native, fold_op, arguments.len(), table));
                                for &child in &dependencies.children[children.clone()] {
                                    let dependency = dependencies.node(child).filter(|dep| dep.mask & active != 0);
                                    arguments.push(Argument {
                                        raw: child,
                                        affected: dependency.is_some(),
                                        truth: None,
                                    });
                                    if let Some(dependency) = dependency {
                                        pending.push(Step::Visit(child, dependency));
                                    }
                                }
                                continue;
                            }
                            DepShape::Opaque if Z3_get_ast_kind(z3, node) == AstKind::Quantifier => {
                                let (from, to): (Vec<_>, Vec<_>) = replacements.iter().copied().unzip();
                                scratch.retain(node);
                                scratch.keep(scratch.get(node).substitute_many(&from, &to)?)
                            }
                            DepShape::Leaf | DepShape::Opaque => node,
                        }
                    };
                    (node, table, Rebuilt { raw, truth: None })
                }
                Step::Rebuild(node, app, fold_op, start, table) => unsafe {
                    // 子应用已弹出自己的参数，只留下当前应用的原始子项。
                    let children = &mut arguments[start..];
                    let args = if children.len() <= inline_args.len() {
                        &mut inline_args[..children.len()]
                    } else {
                        wide_args.resize(children.len(), ptr::null_mut());
                        &mut wide_args[..]
                    };
                    let mut changed = false;
                    for (arg, child) in args.iter_mut().zip(children.iter_mut()) {
                        if child.affected {
                            let known = done[&child.raw];
                            *arg = known.raw;
                            child.truth = known.truth;
                            changed |= known.raw != child.raw;
                        } else {
                            *arg = child.raw;
                        }
                    }
                    let count = children.len().try_into().expect("应用子项数须能表示为 u32");
                    let truth = if fold {
                        let mut kind = fold_op.get();
                        if kind == FoldOp::Unknown {
                            kind = FoldOp::classify(z3, app);
                            fold_op.set(kind);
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
                                children[i].truth.or_else(|| match args[i] {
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
                    arguments.truncate(start);
                    (node, table, Rebuilt { raw, truth })
                },
            };
            if let Some(index) = table.filter(|_| self.remaining != 0) {
                if retain_original {
                    self.asts.retain(node);
                }
                if result.raw != node {
                    self.asts.retain(result.raw);
                }
                self.remaining -= 1;
                self.tables[index].insert(node, result);
            } else if result.raw != node {
                scratch.retain(result.raw);
            }
            #[cfg(test)]
            SUBGRAPH_REBUILDS.set(SUBGRAPH_REBUILDS.get() + 1);
            done.insert(node, result);
        }
        let result = done[&root];
        (!stopping()).then(|| {
            unsafe { Z3_inc_ref(z3, result.raw) };
            (Ast { ctx: original.ctx, z3_ast: result.raw }, result.truth)
        })
    }
}
