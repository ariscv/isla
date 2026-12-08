//! 单锚点投影的依赖索引、稀疏代入和布尔常量折叠。
use super::*;
use prefix_index::ProjectionAsts;
use std::collections::hash_map::Entry;
use std::num::NonZeroU32;
use std::rc::Rc;

pub(super) enum AstChildren {
    Application(Z3_app, u32),
    Leaf,
    Opaque,
}

#[cfg(test)]
thread_local! {
    pub(super) static AST_CHILDREN_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static FOLD_OP_CLASSIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static FOLD_BOOL_VALUE_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static DURING_DEPENDENCY_PROPAGATION: std::cell::Cell<Option<fn()>> = const { std::cell::Cell::new(None) };
}

/// 调用方须已确认 `Z3_is_app(z3, node)` 为真。Z3 的 `Z3_to_app` 对应用节点只做指针类型转换。
#[inline]
pub(super) unsafe fn ast_as_app_unchecked(z3: Z3_context, node: Z3_ast) -> Z3_app {
    let app = node.cast();
    debug_assert_eq!(app, Z3_to_app(z3, node));
    app
}

pub(super) unsafe fn ast_children(z3: Z3_context, node: Z3_ast) -> AstChildren {
    #[cfg(test)]
    AST_CHILDREN_VISITS.set(AST_CHILDREN_VISITS.get() + 1);
    if Z3_is_app(z3, node) {
        let app = ast_as_app_unchecked(z3, node);
        match Z3_get_app_num_args(z3, app) {
            0 => AstChildren::Leaf,
            arity => AstChildren::Application(app, arity),
        }
    } else if Z3_get_ast_kind(z3, node) == AstKind::Var {
        AstChildren::Leaf
    } else {
        AstChildren::Opaque
    }
}

// 只需证明独立时，遇到锚点或绑定器即可结束。根保活遍历中的全部节点。
pub(super) fn may_contain_anchor(root: &Ast, anchor: &Ast) -> Option<bool> {
    let z3 = root.ctx.z3_ctx;
    let mut pending = vec![root.z3_ast];
    let mut seen = ahash::AHashSet::new();
    while let Some(node) = pending.pop() {
        if stopping() {
            return None;
        }
        if node == anchor.z3_ast {
            return Some(true);
        }
        if seen.insert(node) {
            unsafe {
                match ast_children(z3, node) {
                    AstChildren::Application(app, arity) => {
                        pending.extend((0..arity).rev().map(|i| Z3_get_app_arg(z3, app, i)));
                    }
                    AstChildren::Leaf => (),
                    AstChildren::Opaque => return Some(true),
                }
            }
        }
    }
    (!stopping()).then_some(false)
}

pub(super) fn required_free_input(
    anchor: &Ast,
    mut declaration: impl FnMut(Z3_symbol, Z3_ast) -> Option<Sym>,
) -> Option<Sym> {
    let z3 = anchor.ctx.z3_ctx;
    let mut node = anchor.z3_ast;
    let mut pending = Vec::new();
    let mut seen = ahash::AHashSet::new();
    loop {
        if stopping() {
            return None;
        }
        unsafe {
            if Z3_is_app(z3, node) {
                let app = ast_as_app_unchecked(z3, node);
                let count = Z3_get_app_num_args(z3, app);
                if count == 0 {
                    let decl = Z3_get_app_decl(z3, app);
                    if let Some(input) = declaration(Z3_get_decl_name(z3, decl), node) {
                        return Some(input);
                    }
                } else if seen.insert(node) {
                    pending.extend((0..count).rev().map(|i| Z3_get_app_arg(z3, app, i)));
                }
            }
        }
        node = pending.pop()?;
    }
}

/// 可见断言的原生 DAG。反向边按登记顺序追加，根保活其中的全部节点。
#[derive(Default)]
pub(super) struct AssertionGraph {
    roots: Vec<Z3_ast>,
    // 只在首个锚点查询时分配节点表。仅记录断言的求解器只持有根列表。
    graph: Option<Box<DependencyGraph>>,
}

#[derive(Default)]
struct DependencyGraph {
    ids: ahash::AHashMap<Z3_ast, u32>,
    nodes: Vec<IndexedNode>,
    parents: Vec<ParentEdge>,
    opaque: Vec<u32>,
    pending: Vec<u32>,
}

struct IndexedNode {
    raw: Z3_ast,
    parents: Option<NonZeroU32>,
}

struct ParentEdge {
    child: u32,
    parent: u32,
    next: Option<NonZeroU32>,
}

impl AssertionGraph {
    pub(super) fn add_roots(&mut self, roots: impl IntoIterator<Item = Z3_ast>) {
        self.roots
            .extend(roots.into_iter().filter(|root| self.graph.as_ref().is_none_or(|g| !g.ids.contains_key(root))));
    }

    pub(super) fn heap_bytes(&self) -> usize {
        use std::mem::size_of;
        // 每层分别拥有一个 Rc 分配，其内容由该层的所有锚点共享。
        2 * size_of::<usize>()
            + size_of::<RefCell<Self>>()
            + self.roots.capacity() * size_of::<Z3_ast>()
            + self.graph.as_ref().map_or(0, |graph| size_of::<DependencyGraph>() + graph.heap_bytes())
    }
}

impl DependencyGraph {
    fn index(&mut self, z3: Z3_context, roots: &mut Vec<Z3_ast>) -> Option<()> {
        for root in roots.drain(..).rev() {
            self.register(root);
        }
        // 中断时保留待访问节点，恢复后继续登记反向边。
        while let Some(&id) = self.pending.last() {
            if stopping() {
                return None;
            }
            self.pending.pop();
            let raw = self.nodes[id as usize].raw;
            unsafe {
                match ast_children(z3, raw) {
                    AstChildren::Leaf => (),
                    AstChildren::Application(app, arity) => {
                        for i in 0..arity {
                            let child = self.register(Z3_get_app_arg(z3, app, i));
                            let entry = &mut self.nodes[child as usize].parents;
                            if entry.is_some_and(|edge| self.parents[edge.get() as usize - 1].parent == id) {
                                continue;
                            }
                            self.parents.push(ParentEdge { child, parent: id, next: *entry });
                            let number = u32::try_from(self.parents.len()).expect("依赖边序号须能表示为 u32");
                            *entry = NonZeroU32::new(number);
                        }
                    }
                    AstChildren::Opaque => self.opaque.push(id),
                }
            }
        }
        Some(())
    }

    fn register(&mut self, raw: Z3_ast) -> u32 {
        match self.ids.entry(raw) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let id = u32::try_from(self.nodes.len()).expect("原生节点序号须能表示为 u32");
                entry.insert(id);
                self.nodes.push(IndexedNode { raw, parents: None });
                self.pending.push(id);
                id
            }
        }
    }

    fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::map_bytes;
        use std::mem::size_of;
        map_bytes::<Z3_ast, u32>(self.ids.capacity())
            + self.nodes.capacity() * size_of::<IndexedNode>()
            + self.parents.capacity() * size_of::<ParentEdge>()
            + (self.opaque.capacity() + self.pending.capacity()) * size_of::<u32>()
    }
}

pub(super) struct AnchorProjection {
    graph: Rc<RefCell<AssertionGraph>>,
    // 仅保留通向锚点的节点，均由已登记的断言或臂条件保活。
    affected: ahash::AHashSet<Z3_ast>,
    indexed: usize,
    edges: usize,
    opaque: usize,
}

#[derive(Clone, Copy)]
pub(super) struct ProjectedFact {
    pub(super) truth: Option<bool>,
    pub(super) literal: Option<Z3_ast>,
    pub(super) unchanged: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ProjectionPurpose {
    Exact,
    ExcludeCandidate,
}

impl AnchorProjection {
    pub(super) fn new(graph: Rc<RefCell<AssertionGraph>>) -> Self {
        Self { graph, affected: Default::default(), indexed: 0, edges: 0, opaque: 0 }
    }

    pub(super) fn clear(&mut self) {
        self.affected = Default::default();
        self.indexed = 0;
        self.edges = 0;
        self.opaque = 0;
    }

    pub(super) fn index_dependencies(&mut self, anchor: &Ast, probe: &Ast) -> Option<()> {
        let ctx = anchor.ctx;
        let z3 = ctx.z3_ctx;
        let graph = Rc::clone(&self.graph);
        let mut state = graph.borrow_mut();
        let AssertionGraph { roots, graph } = &mut *state;
        if roots.is_empty() && graph.as_ref().is_none_or(|g| g.pending.is_empty() && self.indexed == g.nodes.len()) {
            return Some(());
        }
        let graph = graph.get_or_insert_with(Box::default);
        graph.index(z3, roots)?;
        let mut pending = Vec::new();
        pending.extend(graph.ids.get(&anchor.z3_ast).copied());
        for &id in &graph.opaque[self.opaque..] {
            if stopping() {
                return None;
            }
            let raw = graph.nodes[id as usize].raw;
            if raw != anchor.z3_ast {
                // 带绑定器的子树由 Z3 处理绑定深度及量词模式。
                unsafe { Z3_inc_ref(z3, raw) };
                if (Ast { ctx, z3_ast: raw }).substitute(anchor, probe)?.z3_ast != raw {
                    pending.push(id);
                }
            }
        }
        if !self.affected.is_empty() {
            // 新断言才会给旧节点增加父边。只从新增边跨入新子图。
            for edge in &graph.parents[self.edges..] {
                if stopping() {
                    return None;
                }
                if self.affected.contains(&graph.nodes[edge.child as usize].raw) {
                    pending.push(edge.parent);
                }
            }
        }
        let mut added = Vec::new();
        while let Some(id) = pending.pop() {
            #[cfg(test)]
            if let Some(stop) = DURING_DEPENDENCY_PROPAGATION.take() {
                stop();
            }
            if stopping() {
                // 已发布的相关根游标仍依赖上一轮完整传播的节点。
                for raw in added {
                    self.affected.remove(&raw);
                }
                return None;
            }
            let node = &graph.nodes[id as usize];
            if self.affected.insert(node.raw) {
                added.push(node.raw);
                let mut parent = node.parents;
                while let Some(edge) = parent {
                    let edge = &graph.parents[edge.get() as usize - 1];
                    pending.push(edge.parent);
                    parent = edge.next;
                }
            }
        }
        self.indexed = graph.nodes.len();
        self.edges = graph.parents.len();
        self.opaque = graph.opaque.len();
        Some(())
    }

    pub(super) fn contains_indexed_anchor(&self, root: Z3_ast) -> bool {
        self.affected.contains(&root)
    }

    pub(super) fn contains_anchor(&mut self, root: Z3_ast, anchor: &Ast, probe: &Ast) -> Option<bool> {
        self.index_dependencies(anchor, probe)?;
        Some(self.contains_indexed_anchor(root))
    }

    /// 若一个独立的析取项有见证，代入锚点的任何值都不能把整条断言变成假。
    /// 此结论仅用于单条断言的候选排除，不能用来认证多个断言的合取。
    pub(super) fn has_independent_witness(&self, ctx: &Context, root: Z3_ast, anchor: Z3_ast) -> bool {
        if !ctx.has_unbounded_rewriting() {
            return false;
        }
        let z3 = ctx.z3_ctx;
        let mut pending = std::collections::VecDeque::from([(root, true)]);
        let mut seen = HashSet::new();
        while let Some((node, desired)) = pending.pop_front() {
            if !seen.insert((node, desired)) || node == anchor {
                continue;
            }
            if stopping() {
                return false;
            }
            unsafe {
                let Some((app, kind)) = rewrite::application(z3, node) else { continue };
                if kind == DeclKind::NOT as u32 {
                    pending.push_back((Z3_get_app_arg(z3, app, 0), !desired));
                } else if kind == (if desired { DeclKind::OR } else { DeclKind::AND }) as u32 {
                    pending.extend((0..Z3_get_app_num_args(z3, app)).map(|i| (Z3_get_app_arg(z3, app, i), desired)));
                } else if !self.affected.contains(&node) && ground::AstEvaluator::new(ctx).has_witness(node, desired) {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn project_assertion<'ctx>(
        &mut self,
        asts: &ProjectionAsts<'ctx>,
        root: Z3_ast,
        anchor: &Ast<'ctx>,
        value: &Ast<'ctx>,
        rebuilt: &mut HashMap<Z3_ast, (Ast<'ctx>, Option<bool>)>,
        purpose: ProjectionPurpose,
    ) -> Option<ProjectedFact> {
        let evaluator = ground::AstEvaluator::new(asts.ctx);
        let replacement = [(anchor.z3_ast, value.z3_ast)];
        let replacements = if value.z3_ast == anchor.z3_ast { &replacement[..0] } else { &replacement };
        if let Some((truth, changed)) = evaluator.evaluate(root, replacements) {
            return Some(ProjectedFact { truth: Some(truth), literal: None, unchanged: !changed });
        }
        let (mut residual, folded) = if value.z3_ast == anchor.z3_ast {
            (asts.get(root), None)
        } else {
            self.rebuild(root, anchor, value, rebuilt)?
        };
        let unchanged = residual.z3_ast == root;
        if purpose == ProjectionPurpose::ExcludeCandidate
            && folded.is_none()
            && asts.ctx.has_unbounded_rewriting()
            && evaluator.has_witness(residual.z3_ast, true)
        {
            // 见证只跳过本条断言的独立证假。共享缓存仍须留给精确投影记录完整结果。
            return None;
        }
        let truth = folded.or_else(|| residual.structural_bool());
        // DeclareConst 的布尔字面量只可能是零元应用或其否定。复杂残余
        // 只记“非字面量”，缓存不保活其表达式。字面量仍在每次调用按当前声明查找。
        let literal = (truth.is_none() && is_literal_shape(&residual)).then(|| asts.keep(residual));
        (!stopping()).then_some(ProjectedFact { truth, literal, unchanged })
    }

    // 同一候选的断言共用重建的子式。复杂残余继续使用精确的原始结构。
    fn rebuild<'ctx>(
        &self,
        root: Z3_ast,
        anchor: &Ast<'ctx>,
        value: &Ast<'ctx>,
        rebuilt: &mut HashMap<Z3_ast, (Ast<'ctx>, Option<bool>)>,
    ) -> Option<(Ast<'ctx>, Option<bool>)> {
        let ctx = anchor.ctx;
        let z3 = ctx.z3_ctx;
        let mut pending = vec![(root, false)];
        while let Some((node, expanded)) = pending.pop() {
            if stopping() {
                return None;
            }
            if rebuilt.contains_key(&node) {
                continue;
            }
            if node == anchor.z3_ast {
                rebuilt.insert(node, (value.clone(), value.get_bool_value()));
                continue;
            }
            unsafe {
                let AstChildren::Application(app, arity) = ast_children(z3, node) else {
                    Z3_inc_ref(z3, node);
                    let residual = (Ast { ctx, z3_ast: node }).substitute(anchor, value)?;
                    rebuilt.insert(node, (residual, None));
                    continue;
                };
                let children = (0..arity).map(|i| Z3_get_app_arg(z3, app, i));
                if !expanded {
                    pending.push((node, true));
                    pending.extend(children.filter(|k| self.affected.contains(k)).map(|k| (k, false)));
                    continue;
                }
                let args: Vec<_> = children.map(|k| rebuilt.get(&k).map_or(k, |(a, _)| a.z3_ast)).collect();
                let folded = fold_bool(
                    z3,
                    FoldOp::classify(z3, app),
                    arity,
                    |i| args[i],
                    |i| {
                        let original = Z3_get_app_arg(z3, app, i as u32);
                        rebuilt.get(&original).and_then(|(_, b)| *b).or_else(|| literal_bool(z3, args[i]))
                    },
                );
                let replacement = Z3_update_term(z3, node, args.len().try_into().unwrap(), args.as_ptr());
                Z3_inc_ref(z3, replacement);
                rebuilt.insert(node, (Ast { ctx, z3_ast: replacement }, folded));
            }
        }
        Some(rebuilt[&root].clone())
    }

    pub(super) fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::map_bytes;
        map_bytes::<Z3_ast, ()>(self.affected.capacity())
    }
}

pub(super) fn is_literal_shape(ast: &Ast) -> bool {
    unsafe {
        let z3 = ast.ctx.z3_ctx;
        let atom = if ast.rewrite_kind(DeclKind::NOT) {
            Z3_get_app_arg(z3, ast_as_app_unchecked(z3, ast.z3_ast), 0)
        } else {
            ast.z3_ast
        };
        Z3_is_app(z3, atom) && Z3_get_app_num_args(z3, ast_as_app_unchecked(z3, atom)) == 0
    }
}

unsafe fn literal_bool(z3: Z3_context, node: Z3_ast) -> Option<bool> {
    #[cfg(test)]
    FOLD_BOOL_VALUE_CALLS.set(FOLD_BOOL_VALUE_CALLS.get() + 1);
    match Z3_get_bool_value(z3, node) {
        Z3_L_TRUE => Some(true),
        Z3_L_FALSE => Some(false),
        _ => None,
    }
}

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FoldOp {
    Unknown,
    Not,
    And,
    Or,
    Ite,
    Eq,
    Other,
}

impl FoldOp {
    pub(super) unsafe fn classify(z3: Z3_context, app: Z3_app) -> Self {
        #[cfg(test)]
        FOLD_OP_CLASSIFICATIONS.set(FOLD_OP_CLASSIFICATIONS.get() + 1);
        match rewrite::decl_kind_raw(z3, Z3_get_app_decl(z3, app)) {
            kind if kind == DeclKind::NOT as u32 => Self::Not,
            kind if kind == DeclKind::AND as u32 => Self::And,
            kind if kind == DeclKind::OR as u32 => Self::Or,
            kind if kind == DeclKind::ITE as u32 => Self::Ite,
            kind if kind == DeclKind::EQ as u32 => Self::Eq,
            _ => Self::Other,
        }
    }
}

// 只折叠 Z3 化简器直接消去的常量布尔运算。未判定时保留原始代入式。
pub(super) unsafe fn fold_bool(
    z3: Z3_context,
    kind: FoldOp,
    count: u32,
    arg: impl Fn(usize) -> Z3_ast,
    child: impl Fn(usize) -> Option<bool>,
) -> Option<bool> {
    match kind {
        FoldOp::Eq => {
            if arg(0) == arg(1) {
                return Some(true);
            }
            if rewrite::is_bitvector_numeral(z3, arg(0)) && rewrite::is_bitvector_numeral(z3, arg(1)) {
                return Some(false);
            }
            None
        }
        FoldOp::Not => child(0).map(|b| !b),
        FoldOp::Ite => child(if child(0)? { 1 } else { 2 }),
        FoldOp::And | FoldOp::Or => {
            let absorbing = kind == FoldOp::Or;
            let mut all_constant = true;
            for i in 0..count as usize {
                match child(i) {
                    Some(b) if b == absorbing => return Some(b),
                    None => all_constant = false,
                    _ => (),
                }
            }
            all_constant.then_some(!absorbing)
        }
        FoldOp::Other => None,
        FoldOp::Unknown => panic!("折叠前必须分类应用运算"),
    }
}
