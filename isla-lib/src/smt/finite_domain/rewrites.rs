//! 这些表只存 Z3 表达式的纯改写。每个键、残余和字面量都由本代的 Context 引用保活。
use super::*;
use crate::executor::stats::memory_stats::map_bytes;
use prefix_index::ProjectionAsts;
use projection::{ast_children, AstChildren};
use std::mem::size_of;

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
        if replacements.is_empty() {
            let (truth, residual) = self.simplified(original.clone());
            return (!stopping()).then_some((true, truth, residual));
        }
        let find = |g: &Generation<Vec<Replacement>, ByAssertion>| {
            g.entries.borrow().get(replacements).and_then(|m| m.get(&original.z3_ast)).copied()
        };
        let present = find(&self.joint.current);
        let cached = present.or_else(|| find(&self.joint.previous));
        let fact = if let Some(fact) = cached {
            fact
        } else {
            if original.ctx.has_unbounded_rewriting() && !dependencies.affected(original, replacements)? {
                let (truth, residual) = self.simplified(original.clone());
                return (!stopping()).then_some((true, truth, residual));
            }
            let (unchanged, truth, residual) = if let Some((truth, changed)) =
                ground::AstEvaluator::new(original.ctx).evaluate(original.z3_ast, replacements)
            {
                (!changed, Some(truth), Ast::mk_bool(original.ctx, truth))
            } else {
                let (mut residual, folded) = subgraphs.substitute(original, replacements, dependencies, true)?;
                let unchanged = residual.z3_ast == original.z3_ast;
                let truth = if let Some(truth) = folded {
                    residual = Ast::mk_bool(original.ctx, truth);
                    Some(truth)
                } else {
                    residual.structural_bool()
                };
                (unchanged, truth, residual)
            };
            if stopping() {
                return None;
            }
            Narrowed { unchanged, truth, residual: self.joint.current.asts.keep(residual) }
        };
        if present.is_none() {
            let mut tables = self.joint.current.entries.borrow_mut();
            if !tables.contains_key(replacements) {
                for &(a, v) in replacements {
                    self.joint.current.asts.retain(a);
                    self.joint.current.asts.retain(v);
                }
                tables.insert(replacements.to_vec(), HashMap::new());
            }
            self.joint.current.asts.retain(original.z3_ast);
            self.joint.current.asts.retain(fact.residual);
            tables.get_mut(replacements).unwrap().insert(original.z3_ast, fact);
        }
        Some((fact.unchanged, fact.truth, self.joint.current.asts.get(fact.residual)))
    }

    pub(super) fn after_narrow(&self, truth: Option<bool>, residual: Ast<'ctx>) -> (Option<bool>, Ast<'ctx>) {
        if residual.ctx.has_unbounded_rewriting() && (truth.is_some() || projection::is_literal_shape(&residual)) {
            return (truth, residual);
        }
        // 未知的复杂残余仍需走原入口，不能用前一次 Z3 输出推定不动点。
        #[cfg(test)]
        AFTER_NARROW.set(AFTER_NARROW.get() + 1);
        self.simplified(residual)
    }

    pub(super) fn simplified(&self, original: Ast<'ctx>) -> (Option<bool>, Ast<'ctx>) {
        let key = original.z3_ast;
        if let Some(&(truth, raw)) = self.simplified.current.entries.borrow().get(&key) {
            return (truth, self.simplified.current.asts.get(raw));
        }
        self.simplified.current.asts.retain(key);
        let (truth, raw) = self.simplified.previous.entries.borrow().get(&key).copied().unwrap_or_else(|| {
            if let Some((truth, _)) = ground::AstEvaluator::new(original.ctx).evaluate(key, &[]) {
                return (Some(truth), self.simplified.current.asts.keep(Ast::mk_bool(original.ctx, truth)));
            }
            let mut value = original;
            (value.structural_bool(), self.simplified.current.asts.keep(value))
        });
        self.simplified.current.asts.retain(raw);
        if stopping() {
            return (None, self.simplified.current.asts.get(raw));
        }
        self.simplified.current.entries.borrow_mut().insert(key, (truth, raw));
        (truth, self.simplified.current.asts.get(raw))
    }
}

// 根由本次联合查询持有。取模碰撞只多标记依赖，不漏掉实际的替换。
pub(super) struct InputDependencies {
    anchors: ahash::AHashMap<Z3_ast, (u128, bool)>,
    nodes: ahash::AHashMap<Z3_ast, u128>,
}

impl InputDependencies {
    #[cfg(test)]
    pub(super) fn cached_mask_count(&self) -> usize {
        self.nodes.len()
    }

    pub(super) fn new(inputs: impl Iterator<Item = (usize, Z3_ast)>) -> Self {
        Self::with_required(inputs.map(|(index, anchor)| (index, anchor, false)))
    }

    pub(super) fn with_required(inputs: impl Iterator<Item = (usize, Z3_ast, bool)>) -> Self {
        let mut anchors = ahash::AHashMap::new();
        for (index, anchor, required) in inputs {
            let (mask, always_replaced) = anchors.entry(anchor).or_insert((0, false));
            *mask |= arithmetic::input_bit(index);
            *always_replaced |= required;
        }
        Self { anchors, nodes: Default::default() }
    }

    pub(super) fn mask(&mut self, root: Z3_ast, z3: Z3_context) -> Option<u128> {
        if let Some(&mask) = self.nodes.get(&root) {
            return Some(mask);
        }
        let single_anchor = self.anchors.len() == 1;
        let mut pending = vec![(root, 0)];
        let mut masks = Vec::new();
        while let Some((node, children)) = pending.pop() {
            if stopping() {
                return None;
            }
            if children != 0 {
                // 合并栈上的本节点及其子项掩码。
                let first = masks.len() - children as usize - 1;
                let mask = masks[first..].iter().fold(0, |union, child| union | child);
                masks.truncate(first);
                self.nodes.insert(node, mask);
                masks.push(mask);
                continue;
            }
            let entry = match self.nodes.entry(node) {
                std::collections::hash_map::Entry::Occupied(entry) => {
                    masks.push(*entry.get());
                    continue;
                }
                std::collections::hash_map::Entry::Vacant(entry) => entry,
            };
            let (mut mask, required) = self.anchors.get(&node).copied().unwrap_or_default();
            if mask == 0 || !(required || single_anchor) {
                // 同时代入在命中的节点处结束。该锚点生效时，无需记录它后代的依赖。
                unsafe {
                    match ast_children(z3, node) {
                        AstChildren::Application(app, arity) => {
                            masks.push(mask);
                            pending.push((node, arity));
                            pending.extend((0..arity).map(|i| (Z3_get_app_arg(z3, app, i), 0)));
                            continue;
                        }
                        AstChildren::Leaf => (),
                        // 量词的绑定深度和模式交给 Z3 按替换表处理。
                        AstChildren::Opaque => mask = u128::MAX,
                    }
                }
            }
            entry.insert(mask);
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
            by_fold: Default::default(),
            tables: Vec::new(),
            remaining: SUBGRAPH_BUDGET,
        }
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
        enum Step {
            Visit(Z3_ast, u128),
            Rebuild(Z3_ast, Z3_app, usize, Option<usize>),
        }
        struct Argument {
            raw: Z3_ast,
            affected: bool,
            truth: Option<bool>,
        }
        use std::collections::hash_map::Entry;

        let table_indices = &mut self.by_fold[usize::from(fold)];
        // 一项替换时，任何受影响的子式都使用同一张表。
        let single_table = (replacements.len() == 1).then(|| table_indices.get(replacements).copied()).flatten();
        if let Some(&cached) = single_table.and_then(|index| self.tables[index].get(&root)) {
            return (!stopping()).then(|| {
                unsafe { Z3_inc_ref(z3, cached.raw) };
                (Ast { ctx: original.ctx, z3_ast: cached.raw }, cached.truth)
            });
        }
        let scratch = ProjectionAsts::new(original.ctx);
        let mut groups = ahash::AHashMap::new();
        let mut done: ByNode = ahash::AHashMap::new();
        let mut pending = vec![Step::Visit(root, root_mask)];
        let mut arguments = Vec::new();
        let mut inline_args = [ptr::null_mut(); 8];
        let mut wide_args = Vec::new();
        while let Some(step) = pending.pop() {
            if stopping() {
                return None;
            }
            let (node, table, result) = match step {
                Step::Visit(node, mask) => {
                    let Entry::Vacant(entry) = done.entry(node) else { continue };
                    // 命中父节点即结束，恒等替换也遮住其后代。新值不再参与本次代入。
                    if let Some(&(_, to)) = replacements.iter().find(|&&(from, _)| from == node) {
                        entry.insert(Rebuilt { raw: to, truth: None });
                        continue;
                    }
                    let table = single_table.or_else(|| {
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
                        match ast_children(z3, node) {
                            AstChildren::Application(app, count) => {
                                pending.push(Step::Rebuild(node, app, arguments.len(), table));
                                for i in 0..count {
                                    let child = subgraph_argument(z3, app, i);
                                    let mask = dependencies.nodes[&child] & active;
                                    let affected = mask != 0;
                                    arguments.push(Argument { raw: child, affected, truth: None });
                                    if affected {
                                        pending.push(Step::Visit(child, mask));
                                    }
                                }
                                continue;
                            }
                            AstChildren::Opaque if Z3_get_ast_kind(z3, node) == AstKind::Quantifier => {
                                let (from, to): (Vec<_>, Vec<_>) = replacements.iter().copied().unzip();
                                scratch.retain(node);
                                scratch.keep(scratch.get(node).substitute_many(&from, &to)?)
                            }
                            _ => node,
                        }
                    };
                    (node, table, Rebuilt { raw, truth: None })
                }
                Step::Rebuild(node, app, start, table) => unsafe {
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
                        projection::fold_bool(
                            z3,
                            app,
                            count,
                            |i| args[i],
                            |i| children[i].truth.or_else(|| projection::literal_bool(z3, args[i])),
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
                self.asts.retain(node);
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
