//! 单锚点投影的依赖索引、稀疏代入和布尔常量折叠。
use super::*;
use prefix_index::ProjectionAsts;

pub(super) enum AstChildren {
    Application(Z3_app, u32),
    Leaf,
    Opaque(AstKind),
}

#[cfg(test)]
thread_local! {
    pub(super) static AST_CHILDREN_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) unsafe fn ast_children(z3: Z3_context, node: Z3_ast) -> AstChildren {
    #[cfg(test)]
    AST_CHILDREN_VISITS.set(AST_CHILDREN_VISITS.get() + 1);
    match Z3_get_ast_kind(z3, node) {
        AstKind::App => {
            let app = Z3_to_app(z3, node);
            let arity = Z3_get_app_num_args(z3, app);
            if arity == 0 {
                AstChildren::Leaf
            } else {
                AstChildren::Application(app, arity)
            }
        }
        // 原生浮点数值即使有三个构造参数，在代入中也仍是一个字面量。
        AstKind::Numeral | AstKind::Var => AstChildren::Leaf,
        kind => AstChildren::Opaque(kind),
    }
}

pub(super) struct PendingApplication {
    app: Z3_app,
    first: usize,
}

// 子项句柄随深度优先遍历保存在同一个栈上。父节点完成后回收其槽位。
pub(super) struct RebuildStack {
    pub(super) pending: Vec<(Z3_ast, Option<PendingApplication>)>,
    children: Vec<Z3_ast>,
    args: Vec<Z3_ast>,
}

impl RebuildStack {
    pub(super) fn new(root: Z3_ast) -> Self {
        Self { pending: vec![(root, None)], children: Vec::new(), args: Vec::new() }
    }

    pub(super) unsafe fn expand(
        &mut self,
        z3: Z3_context,
        node: Z3_ast,
        app: Z3_app,
        count: u32,
        affected: impl Fn(&Z3_ast) -> bool,
    ) {
        let first = self.children.len();
        self.pending.push((node, Some(PendingApplication { app, first })));
        self.children.extend((0..count).map(|i| Z3_get_app_arg(z3, app, i)));
        self.pending.extend(self.children[first..].iter().filter(|child| affected(child)).map(|&child| (child, None)));
    }

    pub(super) unsafe fn finish(
        &mut self,
        z3: Z3_context,
        node: Z3_ast,
        PendingApplication { app, first }: PendingApplication,
        fold: bool,
        rebuilt: impl Fn(Z3_ast) -> (Z3_ast, Option<bool>),
    ) -> (Z3_ast, Option<bool>) {
        let children = &self.children[first..];
        self.args.clear();
        let mut changed = false;
        self.args.extend(children.iter().map(|&original| {
            let (raw, _) = rebuilt(original);
            changed |= raw != original;
            raw
        }));
        let truth = if fold {
            fold_bool(
                z3,
                app,
                self.args.len(),
                |i| self.args[i],
                |i| rebuilt(children[i]).1.or_else(|| literal_bool(z3, self.args[i])),
            )
        } else {
            None
        };
        let raw = if changed {
            Z3_update_term(z3, node, self.args.len().try_into().unwrap(), self.args.as_ptr())
        } else {
            node
        };
        self.children.truncate(first);
        (raw, truth)
    }
}

/// 每个原生子项第一次出现在第几条可见普通断言中。已登记断言的根保活其子项。
#[derive(Default)]
pub(super) struct FirstOccurrence {
    pub(super) nodes: ahash::AHashMap<Z3_ast, usize>,
    indexed: usize,
    opaque: Option<usize>,
}

impl FirstOccurrence {
    pub(super) fn first_possible(
        &mut self,
        anchor: &Ast,
        visible: &[usize],
        assertions: &[Option<Z3_ast>],
    ) -> Option<usize> {
        let z3 = anchor.ctx.z3_ctx;
        let mut pending = Vec::new();
        for (position, &index) in visible.iter().enumerate().skip(self.indexed) {
            pending.push(assertions[index].expect("可见普通断言必须已翻译"));
            while let Some(node) = pending.pop() {
                if stopping() {
                    // 即使稍后恢复，也不能把半棵树当作已经完整登记。
                    *self = Self::default();
                    return None;
                }
                let std::collections::hash_map::Entry::Vacant(entry) = self.nodes.entry(node) else { continue };
                entry.insert(position);
                unsafe {
                    match ast_children(z3, node) {
                        AstChildren::Leaf => (),
                        AstChildren::Application(app, arity) => {
                            pending.extend((0..arity).map(|i| Z3_get_app_arg(z3, app, i)));
                        }
                        AstChildren::Opaque(_) => {
                            // 绑定器内可能含锚点，由原有代入检查处理。
                            self.opaque.get_or_insert(position);
                        }
                    }
                }
            }
        }
        self.indexed = visible.len();
        Some(self.nodes.get(&anchor.z3_ast).copied().unwrap_or(self.indexed).min(self.opaque.unwrap_or(self.indexed)))
    }
}

#[derive(Default)]
pub(super) struct AnchorProjection {
    dependencies: HashMap<Z3_ast, bool>,
    // 仅持久保留通向锚点的节点，均由已登记的断言或臂条件保活。
    affected: HashSet<Z3_ast>,
}

#[derive(Clone, Copy)]
pub(super) struct ProjectedFact {
    pub(super) truth: Option<bool>,
    pub(super) literal: Option<Z3_ast>,
    pub(super) unchanged: bool,
}

impl AnchorProjection {
    pub(super) fn contains_anchor(
        &mut self,
        root: Z3_ast,
        anchor: &Ast,
        probe: &Ast,
        independent: &mut HashSet<Z3_ast>,
    ) -> Option<bool> {
        if let Some(&found) = self.dependencies.get(&root) {
            return Some(found);
        }
        let ctx = anchor.ctx;
        let z3 = ctx.z3_ctx;
        // 栈项的子项数为零时访问节点，非零时合并已完成的子项结果。
        // 归并阶段消费布尔结果，无需重新分类原生节点或再次读取子项。
        let mut pending = vec![(root, 0)];
        let mut results = Vec::new();
        while let Some((node, children)) = pending.pop() {
            if stopping() {
                return None;
            }
            let found = if children != 0 {
                let start = results.len() - children;
                let found = results[start..].contains(&true);
                results.truncate(start);
                found
            } else if independent.contains(&node) {
                results.push(false);
                continue;
            } else if self.affected.contains(&node) {
                results.push(true);
                continue;
            } else if node == anchor.z3_ast {
                true
            } else {
                unsafe {
                    match ast_children(z3, node) {
                        AstChildren::Leaf => false,
                        AstChildren::Application(app, arity) => {
                            pending.push((node, arity as usize));
                            pending.extend((0..arity).map(|i| (Z3_get_app_arg(z3, app, i), 0)));
                            continue;
                        }
                        // 带绑定器的子树由 Z3 处理绑定深度及量词模式。
                        AstChildren::Opaque(_) => {
                            Z3_inc_ref(z3, node);
                            (Ast { ctx, z3_ast: node }).substitute(anchor, probe)?.z3_ast != node
                        }
                    }
                }
            };
            if found {
                self.affected.insert(node);
            } else {
                independent.insert(node);
            }
            results.push(found);
        }
        let found = results.pop().unwrap();
        self.dependencies.insert(root, found);
        Some(found)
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
    ) -> Option<ProjectedFact> {
        let replacement = [(anchor.z3_ast, value.z3_ast)];
        let replacements = if value.z3_ast == anchor.z3_ast { &replacement[..0] } else { &replacement };
        if let Some((truth, changed)) = ground::AstEvaluator::new(asts.ctx).evaluate(root, replacements) {
            return Some(ProjectedFact { truth: Some(truth), literal: None, unchanged: !changed });
        }
        let (mut residual, folded) = if value.z3_ast == anchor.z3_ast {
            (asts.get(root), None)
        } else {
            self.rebuild(root, anchor, value, rebuilt)?
        };
        let unchanged = residual.z3_ast == root;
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
        let mut stack = RebuildStack::new(root);
        while let Some((node, application)) = stack.pending.pop() {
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
                let (raw, folded) = if let Some(application) = application {
                    stack.finish(z3, node, application, true, |child| {
                        rebuilt.get(&child).map_or((child, None), |(ast, truth)| (ast.z3_ast, *truth))
                    })
                } else if let AstChildren::Application(app, arity) = ast_children(z3, node) {
                    stack.expand(z3, node, app, arity, |child| self.affected.contains(child));
                    continue;
                } else {
                    Z3_inc_ref(z3, node);
                    let residual = (Ast { ctx, z3_ast: node }).substitute(anchor, value)?;
                    rebuilt.insert(node, (residual, None));
                    continue;
                };
                Z3_inc_ref(z3, raw);
                rebuilt.insert(node, (Ast { ctx, z3_ast: raw }, folded));
            }
        }
        Some(rebuilt[&root].clone())
    }

    pub(super) fn heap_bytes(&self) -> usize {
        use crate::executor::stats::memory_stats::map_bytes;
        map_bytes::<Z3_ast, bool>(self.dependencies.capacity()) + map_bytes::<Z3_ast, ()>(self.affected.capacity())
    }
}

pub(super) fn is_literal_shape(ast: &Ast) -> bool {
    unsafe {
        let z3 = ast.ctx.z3_ctx;
        let atom =
            if ast.rewrite_kind(DeclKind::NOT) { Z3_get_app_arg(z3, Z3_to_app(z3, ast.z3_ast), 0) } else { ast.z3_ast };
        Z3_is_app(z3, atom) && Z3_get_app_num_args(z3, Z3_to_app(z3, atom)) == 0
    }
}

pub(super) unsafe fn literal_bool(z3: Z3_context, node: Z3_ast) -> Option<bool> {
    match Z3_get_bool_value(z3, node) {
        Z3_L_TRUE => Some(true),
        Z3_L_FALSE => Some(false),
        _ => None,
    }
}

// 只折叠 Z3 化简器直接消去的常量布尔运算。未判定时保留原始代入式。
unsafe fn fold_bool(
    z3: Z3_context,
    app: Z3_app,
    arity: usize,
    arg: impl Fn(usize) -> Z3_ast,
    child: impl Fn(usize) -> Option<bool>,
) -> Option<bool> {
    let kind = rewrite::decl_kind_raw(z3, Z3_get_app_decl(z3, app));
    if kind == DeclKind::EQ as u32 {
        if arg(0) == arg(1) {
            return Some(true);
        }
        if rewrite::is_bitvector_numeral(z3, arg(0)) && rewrite::is_bitvector_numeral(z3, arg(1)) {
            return Some(false);
        }
    } else if kind == DeclKind::NOT as u32 {
        return child(0).map(|b| !b);
    } else if kind == DeclKind::ITE as u32 {
        return child(if child(0)? { 1 } else { 2 });
    } else if kind == DeclKind::AND as u32 || kind == DeclKind::OR as u32 {
        let absorbing = kind == DeclKind::OR as u32;
        let mut all_constant = true;
        for i in 0..arity {
            match child(i) {
                Some(b) if b == absorbing => return Some(b),
                None => all_constant = false,
                _ => (),
            }
        }
        return all_constant.then_some(!absorbing);
    }
    None
}
