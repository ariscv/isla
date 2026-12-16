//! 在整个布尔残余中共享值臂的等式，避免原生化简逐条扫描同一选择子图。
use super::*;
use crate::smt::finite_domain::ground;
use crate::smt::finite_domain::projection::{fold_bool, FoldOp};
use crate::smt::witness_shadow::owned_ast;
use ahash::AHashMap;

#[cfg(test)]
thread_local! {
    pub(in crate::smt) static CHOICE_COMPARISONS: Cell<usize> = const { Cell::new(0) };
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
        CHOICE_COMPARISONS.set(0);
        let ctx = self.ctx;
        let z3 = ctx.z3_ctx;
        let interruptible = crate::executor::program_control::active() || z3_timeout::partition_active();
        // 输入、改写结果和折叠后的具体值共同保活等式表键中的节点。
        let mut outputs = AHashMap::<Z3_ast, Option<Self>>::new();
        let mut folded_targets = AHashMap::new();
        let mut equalities = AHashMap::new();
        let mut pending = vec![(self.z3_ast, false)];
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
            if !ready && outputs.contains_key(&node) {
                continue;
            }
            let Some((app, kind)) = application(z3, node) else { continue };
            let count = Z3_get_app_num_args(z3, app);
            if count == 0 {
                continue;
            }
            let children = (0..count).map(|i| Z3_get_app_arg(z3, app, i));
            if !ready {
                pending.push((node, true));
                pending.extend(children.map(|child| (child, false)));
                continue;
            }
            args.clear();
            let mut changed = false;
            for child in children {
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
        Some(outputs.remove(&self.z3_ast).flatten().unwrap_or_else(|| self.clone()))
    }
}
