//! 有限域枚举完成赋值后，分别读取各布尔表达式的真值。
use super::*;

#[cfg(test)]
thread_local! {
    pub(super) static BEFORE_RESIDUAL_CACHE_WRITE: Cell<Option<fn()>> = const { Cell::new(None) };
}

pub(super) fn assigned_bools(roots: &[&Ast<'_>]) -> Option<Vec<bool>> {
    // 这里的节点已经得到本次枚举的全部输入。只取布尔值，残余 AST 不进入缓存或前缀。
    let mut result = Vec::with_capacity(roots.len());
    for group in roots.chunks(32) {
        if stopping() {
            return None;
        }
        let ctx = group[0].ctx;
        if !ctx.has_unbounded_rewriting() {
            for root in group {
                result.push(assigned_bool(root)?);
            }
            continue;
        }
        let mut pending = Vec::new();
        for root in group {
            let truth = root.get_bool_value();
            if truth.is_none() {
                pending.push((result.len(), *root));
            }
            result.push(truth.unwrap_or(false));
        }
        if pending.len() == 1 {
            let (index, root) = pending[0];
            result[index] = assigned_bool(root)?;
        } else if !pending.is_empty() {
            let residuals = simplify_group(ctx, pending.iter().map(|(_, root)| *root))?;
            for ((index, root), residual) in pending.into_iter().zip(residuals) {
                // 原入口还可用位向量范围证明已赋值谓词，保留这次判定。
                result[index] = match residual.get_bool_value() {
                    Some(truth) => truth,
                    None => assigned_bool(root)?,
                };
            }
        }
    }
    (!stopping()).then_some(result)
}

pub(super) fn simplify_bools<'ctx>(roots: &[Ast<'ctx>]) -> Option<Vec<(Option<bool>, Ast<'ctx>)>> {
    if stopping() {
        return None;
    }
    let Some(first) = roots.first() else { return Some(Vec::new()) };
    let ctx = first.ctx;
    if !ctx.has_unbounded_rewriting() {
        let mut result = Vec::with_capacity(roots.len());
        for root in roots {
            let mut residual = root.clone();
            let truth = residual.structural_bool();
            if stopping() {
                return None;
            }
            result.push((truth, residual));
        }
        return Some(result);
    }

    let mut result = Vec::with_capacity(roots.len());
    let mut pending = Vec::new();
    let mut cache_inputs = Vec::new();
    for (index, root) in roots.iter().enumerate() {
        if stopping() {
            return None;
        }
        if let Some(entry) = root.cached_structural_bool() {
            result.push(Some(entry));
            continue;
        }
        let mut residual = root.clone();
        let truth = residual.structural_bool_fast();
        if truth.is_none() {
            pending.push(index);
        }
        result.push(truth.map(|value| (Some(value), residual)));
        cache_inputs.push(index);
    }
    for group in pending.chunks(32) {
        if stopping() {
            return None;
        }
        if let [index] = *group {
            let mut residual = roots[index].clone();
            // 单根也在批次成功后统一登记精确输入。
            let truth = residual.structural_bool_uncached()?;
            result[index] = Some((truth, residual));
        } else {
            let simplified = simplify_group(ctx, group.iter().map(|&index| &roots[index]))?;
            for (&index, residual) in group.iter().zip(simplified) {
                result[index] = Some((residual.simplified_bool(), residual));
            }
        }
    }
    #[cfg(test)]
    if let Some(before_write) = BEFORE_RESIDUAL_CACHE_WRITE.take() {
        before_write();
    }
    if stopping() {
        return None;
    }
    for index in cache_inputs {
        let (truth, residual) = result[index].as_ref().unwrap();
        roots[index].clone().cache_structural_bool(*truth, residual);
    }
    Some(result.into_iter().map(Option::unwrap).collect())
}

// 新鲜的未解释声明固定参数顺序。返回项在释放包装 AST 前分别保活。
fn simplify_group<'a, 'ctx: 'a>(
    ctx: &'ctx Context,
    roots: impl Iterator<Item = &'a Ast<'ctx>>,
) -> Option<Vec<Ast<'ctx>>> {
    let z3 = ctx.z3_ctx;
    let args: Vec<_> = roots.map(|root| root.z3_ast).collect();
    unsafe {
        let boolean = Z3_get_sort(z3, args[0]);
        let sorts = vec![boolean; args.len()];
        let arity = args.len() as u32;
        let decl = Z3_mk_fresh_func_decl(z3, c"f_batch".as_ptr(), arity, sorts.as_ptr(), boolean);
        let wrapper = Z3_mk_app(z3, decl, arity, args.as_ptr());
        Z3_inc_ref(z3, wrapper);
        let mut batch = Ast { ctx, z3_ast: wrapper };
        if !batch.simplify_structural() || stopping() {
            return None;
        }
        let app = Z3_to_app(z3, batch.z3_ast);
        assert_eq!(Z3_get_app_decl(z3, app), decl, "化简必须保留未解释的批量包装");
        Some(
            (0..arity)
                .map(|index| {
                    let z3_ast = Z3_get_app_arg(z3, app, index);
                    Z3_inc_ref(z3, z3_ast);
                    Ast { ctx, z3_ast }
                })
                .collect(),
        )
    }
}

fn assigned_bool(root: &Ast<'_>) -> Option<bool> {
    if stopping() {
        return None;
    }
    required_constant(root.clone().structural_bool(), "已求值的布尔节点必须为常量")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn residual_booleans_batch_preserves_order_shape_and_cache() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let [a, flag] = std::array::from_fn(|_| {
            let sym = solver.declare_const(Ty::Bool, info);
            solver.translate_exp(&Exp::Var(sym))
        });
        let [x, y, z, w] = std::array::from_fn(|_| {
            let sym = solver.declare_bitvector(8, info);
            solver.translate_exp(&Exp::Var(sym))
        });
        let shared = (0..48).fold(x, |term, _| term.mk_bvadd(&term).mk_bvadd(&y));
        let roots =
            [Ast::mk_bool(&ctx, false), shared.mk_eq(&shared), a.ite(&flag, &flag), shared.mk_eq(&z), shared.mk_eq(&w)];
        AST_SIMPLIFY_CALLS.set(0);
        let actual = simplify_bools(&roots).unwrap();
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
        assert_eq!(
            actual.iter().map(|(truth, _)| *truth).collect::<Vec<_>>(),
            [Some(false), Some(true), None, None, None]
        );
        assert_eq!(actual[2].1.z3_ast, flag.z3_ast);
        for (original, (truth, actual)) in roots.iter().zip(actual) {
            let mut scalar = original.clone();
            assert_eq!(scalar.structural_bool(), truth);
            assert_eq!(scalar.z3_ast, actual.z3_ast);
            assert_eq!(projection::is_literal_shape(&actual), projection::is_literal_shape(&scalar));
            super::super::super::rewrite_tests::equivalent(&ctx, original, &actual);
        }
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 1, "标量入口应命中批量写入的精确输入缓存");
        let hits = simplify_bools(&roots).unwrap();
        assert_eq!(hits[2].1.z3_ast, flag.z3_ast);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
    }

    #[test]
    fn residual_booleans_batch_matches_cold_scalar_with_and_without_ite_references() {
        configure_tastic(Tactic::Qfaufbv);
        for held in [true, false] {
            for batched in [true, false] {
                let ctx = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&ctx);
                let info = SourceLoc::unknown();
                let [a, b, c, flag] = std::array::from_fn(|_| {
                    let sym = solver.declare_const(Ty::Bool, info);
                    solver.translate_exp(&Exp::Var(sym))
                });
                let [x, y, z, w] = std::array::from_fn(|_| {
                    let sym = solver.declare_bitvector(8, info);
                    solver.translate_exp(&Exp::Var(sym))
                });
                let pins = [a.ite(&x, &y), b.ite(&z, &w)];
                let zero = Ast::mk_bv_u64(&ctx, 3, 0);
                let original = c.ite(&pins[0], &pins[1]).extract(2, 0).mk_eq(&zero);
                let pins = if held {
                    Some(pins)
                } else {
                    drop(pins);
                    None
                };
                let other = a.ite(&flag, &flag);
                assert!(original.cached_structural_bool().is_none());
                AST_SIMPLIFY_CALLS.set(0);
                let (truth, residual) = if batched {
                    simplify_bools(&[original.clone(), other]).unwrap().remove(0)
                } else {
                    let mut residual = original.clone();
                    (residual.structural_bool(), residual)
                };
                assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
                assert_eq!(truth, None);
                assert!(!projection::is_literal_shape(&residual));
                let expected = if held {
                    original.clone()
                } else {
                    let left = a.ite(&x.extract(2, 0), &y.extract(2, 0));
                    let right = b.ite(&z.extract(2, 0), &w.extract(2, 0));
                    c.ite(&left, &right).mk_eq(&zero)
                };
                assert_eq!(residual.z3_ast, expected.z3_ast);
                super::super::super::rewrite_tests::equivalent(&ctx, &original, &residual);
                drop(pins);
            }
        }
    }

    #[test]
    fn residual_boolean_batch_owns_survivors_after_context_cache_eviction() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let flag = solver.translate_exp(&Exp::Var(flag));
        let other = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let other = solver.translate_exp(&Exp::Var(other));
        let original = flag.ite(&other, &Ast::mk_bool(&ctx, false));
        let companion = other.ite(&flag, &flag);
        let roots = [original, companion];
        let mut outputs = simplify_bools(&roots).unwrap();
        let (new_truth, new_residual) = outputs.remove(0);
        assert_ne!(new_residual.z3_ast, roots[0].z3_ast);
        assert!(!roots.iter().any(|input| input.z3_ast == new_residual.z3_ast));
        drop((roots, outputs));
        let mut survivors = Vec::new();
        for _ in 0..520 {
            let roots: Vec<_> = (0..33)
                .map(|_| {
                    let bit = solver.declare_const(Ty::Bool, SourceLoc::unknown());
                    solver.translate_exp(&Exp::Var(bit)).ite(&flag, &flag)
                })
                .collect();
            AST_SIMPLIFY_CALLS.set(0);
            let outputs = simplify_bools(&roots).unwrap();
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 2, "32 项包装和 1 项标量化简");
            survivors.extend(outputs);
        }
        assert_eq!(survivors.len(), 17_160);
        for (truth, ast) in survivors {
            assert_eq!((truth, ast.z3_ast), (None, flag.z3_ast));
        }
        ctx.structural_bools.borrow_mut().clear(ctx.z3_ctx);
        assert_eq!(new_truth, None);
        assert!(!projection::is_literal_shape(&new_residual));
        assert!(new_residual.rewrite_kind(decl_kind::AND));
        let expected = flag.mk_and(&other);
        assert_eq!(new_residual.z3_ast, expected.z3_ast);
        super::super::super::rewrite_tests::equivalent(&ctx, &expected, &new_residual);
    }

    #[test]
    fn assigned_boolean_roots_keep_order_with_one_native_call_per_group() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let proof = Context::new(Config::new());
        let mut rng = 0xf010_9c21_u32;
        for _ in 0..24 {
            let shared = Ast::mk_bv_u64(&ctx, 32, u64::from(rng)).mk_bvadd(&Ast::mk_bv_u64(&ctx, 32, 7));
            let mut expected = Vec::new();
            let roots: Vec<_> = (0..32)
                .map(|_| {
                    rng ^= rng << 13;
                    rng ^= rng >> 17;
                    rng ^= rng << 5;
                    let n = Ast::mk_bv_u64(&ctx, 32, u64::from(rng));
                    let truth = rng & 1 != 0;
                    expected.push(truth);
                    let lhs = shared.mk_bvadd(&n);
                    let rhs = n.mk_bvadd(&shared);
                    let equal = lhs.mk_eq(&rhs);
                    if truth {
                        equal
                    } else {
                        equal.mk_not()
                    }
                })
                .collect();
            let before = AST_SIMPLIFY_CALLS.get();
            let actual = assigned_bools(&roots.iter().collect::<Vec<_>>()).unwrap();
            let calls = AST_SIMPLIFY_CALLS.get() - before;
            assert_eq!(actual, expected);
            // 逐位置与独立 Context 的原式比较。若任一真值有误，析取即可满足。
            unsafe {
                let z3 = proof.z3_ctx;
                let check = Z3_mk_solver(z3);
                Z3_solver_inc_ref(z3, check);
                let mut mismatch = Ast::mk_bool(&proof, false);
                for (root, truth) in roots.iter().zip(actual) {
                    let copied = Z3_translate(ctx.z3_ctx, root.z3_ast, z3);
                    Z3_inc_ref(z3, copied);
                    let original = Ast { ctx: &proof, z3_ast: copied };
                    mismatch = mismatch.mk_or(&original.mk_eq(&Ast::mk_bool(&proof, truth)).mk_not());
                }
                Z3_solver_assert(z3, check, mismatch.z3_ast);
                let result = Z3_solver_check(z3, check);
                Z3_solver_dec_ref(z3, check);
                assert_eq!(result, Z3_L_FALSE);
            }
            assert_eq!(calls, 1, "32 个尚未折叠的已赋值布尔根应共用一次原生化简");
        }
    }
}
