//! 在整个布尔残余中共享值臂的等式，避免原生化简逐条扫描同一选择子图。
use super::*;
use crate::smt::finite_domain::ground;
use crate::smt::finite_domain::projection::{fold_bool, FoldOp};
use crate::smt::witness_shadow::owned_ast;
use ahash::AHashMap;

#[cfg(test)]
thread_local! {
    static VISITED_NODES: Cell<usize> = const { Cell::new(0) };
    pub(in crate::smt) static CHOICE_COMPARISONS: Cell<usize> = const { Cell::new(0) };
}

// 只复用分配等式这一步。键是本上下文中不可变的原生子式，不含符号编号、
// 活动臂或路径事实。整根保活所有输入，避免给内部 ITE 逐个加引用影响原生化简。
#[derive(Default)]
pub(in crate::smt) struct ChoiceFolds {
    entries: AHashMap<Z3_ast, Z3_ast>,
    roots: VecDeque<(Z3_ast, Vec<Z3_ast>)>,
}

impl ChoiceFolds {
    fn evict(&mut self, z3: Z3_context) {
        let (root, nodes) = self.roots.pop_front().unwrap();
        for node in nodes {
            let output = self.entries.remove(&node).unwrap();
            if node != output {
                unsafe { Z3_dec_ref(z3, output) };
            }
        }
        unsafe { Z3_dec_ref(z3, root) };
    }

    pub(in crate::smt) fn clear(&mut self, z3: Z3_context) {
        while !self.roots.is_empty() {
            self.evict(z3);
        }
    }
}

impl<'ctx> Ast<'ctx> {
    // 单根与批量包装共用同一入口。中断时既不替换输入，也不发布中间结果。
    pub(in crate::smt) fn simplify_structural(&mut self) -> bool {
        let Some(mut result) = (unsafe { self.fold_choice_equalities() }) else { return false };
        if result.get_bool_value().is_none() && !result.simplify() {
            return false;
        }
        *self = result;
        true
    }

    unsafe fn fold_choice_equalities(&self) -> Option<Self> {
        #[cfg(test)]
        {
            CHOICE_COMPARISONS.set(0);
            VISITED_NODES.set(0);
        }
        let ctx = self.ctx;
        let z3 = ctx.z3_ctx;
        let interruptible = crate::executor::program_control::active() || z3_timeout::partition_active();
        // 输入、改写结果和折叠后的具体值共同保活等式表键中的节点。
        let mut outputs = AHashMap::<Z3_ast, Option<Self>>::new();
        let mut folded_targets = AHashMap::new();
        let mut equalities = AHashMap::new();
        let mut cache = ctx.choice_folds.borrow_mut();
        let mut completed = Vec::new();
        let mut pending = vec![(self.z3_ast, None)];
        let mut children = Vec::new();
        let mut args = Vec::new();
        let literal = |node| {
            is_bitvector_numeral(z3, node) || is_enum_member_raw(z3, node) || Z3_get_bool_value(z3, node) != Z3_L_UNDEF
        };
        let ite = |node| application(z3, node).is_some_and(|(_, kind)| kind == decl_kind::ITE);
        // 只把具体值分配到值臂。先折叠常量运算，让 1 + 2 与 3 共享等式；
        // v = v + 0 等符号比较保留完整结构，交给原生化简。
        let mut concrete_target = |node| {
            if literal(node) {
                return Some(node);
            }
            let (app, kind) = application(z3, node)?;
            if kind == decl_kind::ITE || Z3_get_app_num_args(z3, app) == 0 {
                return None;
            }
            folded_targets
                .entry(node)
                .or_insert_with(|| ground::fold_shallow(&owned_ast(ctx, node)))
                .as_ref()
                .map(|value| value.z3_ast)
        };
        while let Some((node, ready)) = pending.pop() {
            if interruptible && z3_timeout::rewrite_stopped() {
                return None;
            }
            let Some((start, before)) = ready else {
                if outputs.contains_key(&node) {
                    continue;
                }
                if let Some(&output) = cache.entries.get(&node) {
                    outputs.insert(node, (node != output).then(|| owned_ast(ctx, output)));
                    continue;
                }
                if !Z3_is_app(z3, node) {
                    continue;
                }
                let app = ast_as_app_unchecked(z3, node);
                let count = Z3_get_app_num_args(z3, app);
                if count != 0 {
                    let start = children.len();
                    children.extend((0..count).map(|i| Z3_get_app_arg(z3, app, i)));
                    pending.push((node, Some((start, outputs.len()))));
                    pending.extend(children[start..].iter().map(|&child| (child, None)));
                }
                continue;
            };
            #[cfg(test)]
            VISITED_NODES.set(VISITED_NODES.get() + 1);
            // 略过小子树，优先留下能截断深层遍历的节点。
            if outputs.len() - before >= 8 {
                completed.push(node);
            }
            let kind = decl_kind_raw(z3, Z3_get_app_decl(z3, ast_as_app_unchecked(z3, node)));
            let count = (children.len() - start) as u32;
            args.clear();
            let mut changed = false;
            for child in children.drain(start..) {
                let arg = outputs.get(&child).and_then(Option::as_ref).map_or(child, |a| a.z3_ast);
                changed |= arg != child;
                args.push(arg);
            }
            if matches!(kind, decl_kind::EQ | decl_kind::DISTINCT) && count == 2 {
                let (left, right) = (args[0], args[1]);
                let comparison = if ite(left) {
                    concrete_target(right).map(|target| (left, target))
                } else if ite(right) {
                    concrete_target(left).map(|target| (right, target))
                } else {
                    None
                };
                if let Some((value, target)) = comparison {
                    let eq = distribute_equality(
                        ctx,
                        value,
                        target,
                        &mut equalities,
                        z3_timeout::rewrite_stopped,
                        |leaf, target| {
                            if literal(leaf) {
                                Ast::mk_bool(ctx, leaf == target)
                            } else {
                                owned_ast(ctx, Z3_mk_eq(z3, leaf, target))
                            }
                        },
                        |guard, yes, no| {
                            if yes.z3_ast == no.z3_ast {
                                yes.clone()
                            } else {
                                owned_ast(ctx, Z3_mk_ite(z3, guard, yes.z3_ast, no.z3_ast))
                            }
                        },
                    )?;
                    outputs.insert(node, Some(if kind == decl_kind::EQ { eq } else { eq.mk_not() }));
                    continue;
                }
            }
            let result = changed.then(|| {
                // 值臂比较可能化成合取或析取。原生扁平化会拆开正项，先消去互补项。
                if matches!(kind, decl_kind::AND | decl_kind::OR) && count == 2 {
                    let opposite = |a, b| {
                        application(z3, a)
                            .is_some_and(|(app, op)| op == decl_kind::NOT && Z3_get_app_arg(z3, app, 0) == b)
                    };
                    if opposite(args[0], args[1]) || opposite(args[1], args[0]) {
                        return Ast::mk_bool(ctx, kind == decl_kind::OR);
                    }
                }
                let truth = fold_bool(
                    z3,
                    FoldOp::from_kind(kind),
                    count,
                    |i| args[i],
                    |i| match Z3_get_bool_value(z3, args[i]) {
                        Z3_L_TRUE => Some(true),
                        Z3_L_FALSE => Some(false),
                        _ => None,
                    },
                );
                match truth {
                    Some(value) => Ast::mk_bool(ctx, value),
                    None => owned_ast(ctx, Z3_update_term(z3, node, count, args.as_ptr())),
                }
            });
            outputs.insert(node, result);
        }
        // 完整结束才发布。超大输入保留后序末段，靠近根的命中能跳过整个前缀。
        const MAX_ENTRIES: usize = 16_384;
        if !completed.is_empty() {
            if completed.len() > MAX_ENTRIES {
                completed = completed.split_off(completed.len() - MAX_ENTRIES);
            }
            while cache.entries.len() + completed.len() > MAX_ENTRIES {
                cache.evict(z3);
            }
            Z3_inc_ref(z3, self.z3_ast);
            for &node in &completed {
                let output = outputs[&node].as_ref().map_or(node, |ast| ast.z3_ast);
                if node != output {
                    Z3_inc_ref(z3, output);
                }
                assert!(cache.entries.insert(node, output).is_none());
            }
            cache.roots.push_back((self.z3_ast, completed));
        }
        Some(outputs.remove(&self.z3_ast).flatten().unwrap_or_else(|| self.clone()))
    }
}

#[cfg(test)]
#[test]
fn choice_fold_evicts_whole_roots_and_skips_unchanged_subtrees() {
    let ctx = Context::new(Config::new());
    let truth = Ast::mk_bool(&ctx, true);
    let mut chain = truth.clone();
    for _ in 0..16_400 {
        chain = chain.mk_and(&truth);
    }
    let fold = |term: &Ast| unsafe { term.fold_choice_equalities().map(|result| result.z3_ast) };
    assert_eq!(fold(&chain), Some(chain.z3_ast));
    assert_eq!(ctx.choice_folds.borrow().entries.len(), 16_384);
    let next = chain.mk_and(&truth);
    assert_eq!(fold(&next), Some(next.z3_ast));
    assert_eq!(VISITED_NODES.get(), 1);

    let mut other = Ast::mk_bool(&ctx, false);
    for _ in 0..12 {
        other = other.mk_and(&truth);
    }
    assert_eq!(fold(&other), Some(other.z3_ast));
    assert_eq!(ctx.choice_folds.borrow().entries.len(), 4);
    assert_eq!(fold(&next), Some(next.z3_ast));
    assert_eq!(VISITED_NODES.get(), 16_401);
}
