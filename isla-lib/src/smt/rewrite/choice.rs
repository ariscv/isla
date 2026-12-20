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

const MAX_ENTRIES: usize = 16_384;
const MAX_RETAINED_NODES: usize = 131_072;

// 只复用分配等式这一步。键是本上下文中不可变的原生子式，不含符号编号、
// 活动臂或路径事实。整根保活所有输入，避免给内部 ITE 逐个加引用影响原生化简。
#[derive(Default)]
pub(in crate::smt) struct ChoiceFolds {
    entries: AHashMap<Z3_ast, Z3_ast>,
    roots: Vec<Z3_ast>,
    retained_nodes: usize,
}

impl ChoiceFolds {
    pub(in crate::smt) fn clear(&mut self, z3: Z3_context) {
        for (node, output) in self.entries.drain() {
            if node != output {
                unsafe { Z3_dec_ref(z3, output) };
            }
        }
        for root in self.roots.drain(..) {
            unsafe { Z3_dec_ref(z3, root) };
        }
        self.retained_nodes = 0;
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
        let mut hit = false;
        let mut cacheable = true;
        let mut input_cost = 1;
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
                    hit = true;
                    outputs.insert(node, (node != output).then(|| owned_ast(ctx, output)));
                    continue;
                }
                if !Z3_is_app(z3, node) {
                    // 不展开量词等非应用节点，不能估算其保活成本。
                    cacheable = false;
                    continue;
                }
                let app = ast_as_app_unchecked(z3, node);
                let count = Z3_get_app_num_args(z3, app);
                if count != 0 {
                    input_cost += count as usize;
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
        // 输入按根和遍历过的边计费，包含叶子。三个局部表每项至多新建一个节点，
        // 包括分配到各值臂的等式和 ITE。即使只登记后序末段，也对整批计费。
        let cost = input_cost + outputs.len() + folded_targets.len() + equalities.len();
        let completed = &completed[completed.len().saturating_sub(MAX_ENTRIES)..];
        let mut publish = cacheable && !completed.is_empty() && cost <= MAX_RETAINED_NODES;
        let memory = ctx.config.solver_options.memory;
        if memory.budget_mb != 0
            && (!cache.entries.is_empty() || publish)
            && memory.under_pressure(memory_reclaim::estimated_bytes())
        {
            cache.clear(z3);
            publish = false;
        } else if publish
            && (cache.entries.len() + completed.len() > MAX_ENTRIES || cache.retained_nodes + cost > MAX_RETAINED_NODES)
        {
            cache.clear(z3);
            // 命中时跳过的子图已经计入旧表。清表后不能只按本次增量登记。
            publish = !hit;
        }
        if publish {
            Z3_inc_ref(z3, self.z3_ast);
            for &node in completed {
                let output = outputs[&node].as_ref().map_or(node, |ast| ast.z3_ast);
                if node != output {
                    Z3_inc_ref(z3, output);
                }
                assert!(cache.entries.insert(node, output).is_none());
            }
            cache.roots.push(self.z3_ast);
            cache.retained_nodes += cost;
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

    // 命中旧前缀后又触发淘汰，不能把整根只按新增的八层计费。
    let extended = (0..8).fold(next, |term, _| term.mk_and(&truth));
    assert_eq!(fold(&extended), Some(extended.z3_ast));
    assert_eq!(VISITED_NODES.get(), 8);
    assert_eq!(ctx.choice_folds.borrow().retained_nodes, 0);
    assert_eq!(fold(&extended), Some(extended.z3_ast));
    assert_eq!(VISITED_NODES.get(), 16_409);
    assert_eq!(ctx.choice_folds.borrow().retained_nodes, 49_228);
}

#[cfg(test)]
#[test]
fn choice_fold_bounds_retained_nodes_across_many_targets() {
    use crate::bitvector::b64::B64;

    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let yes = Ast::mk_bool(&ctx, true);
    let no = Ast::mk_bool(&ctx, false);
    // 两批小图合计超预算，中间的超大图应整批跳过，不能挤掉已有结果。
    for depth in [192, 512, 192] {
        let mut chain = Ast::mk_bv_u64(&ctx, 16, 0);
        let mut guards = Vec::new();
        for i in 1..=depth {
            let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let guard = solver.translate_exp(&Exp::Var(sym));
            chain = guard.ite(&Ast::mk_bv_u64(&ctx, 16, i), &chain);
            guards.push(guard);
        }
        // 只有第 i 个守卫成立且所有更外层守卫不成立时才选中 i。
        let (input, expected) = guards
            .iter()
            .enumerate()
            .map(|(i, guard)| {
                let eq = chain.mk_eq(&Ast::mk_bv_u64(&ctx, 16, i as u64 + 1));
                let selected = guards[i + 1..].iter().fold(guard.ite(&yes, &no), |tail, outer| outer.ite(&no, &tail));
                (eq, selected)
            })
            .reduce(|(a, b), (c, d)| (a.mk_or(&c), b.mk_or(&d)))
            .unwrap();
        let result = unsafe { input.fold_choice_equalities() }.unwrap();
        assert_eq!(result.z3_ast, expected.z3_ast);
        let cache = ctx.choice_folds.borrow();
        assert_eq!(cache.retained_nodes, 75_838);
        assert_eq!(cache.entries.contains_key(&input.z3_ast), depth == 192);
        let retained = cache.roots.iter().chain(cache.entries.values()).copied().collect();
        // 输入 5D 个节点，输出新增 D(D+1)/2 个 ITE、D-1 个析取和两个布尔常量。
        assert_eq!(unsafe { solver.bounded_ast_nodes(retained, MAX_RETAINED_NODES + 1) }, (19_681, false));
    }
}

#[cfg(test)]
#[test]
fn choice_fold_releases_cached_roots_under_memory_pressure() {
    use memory_reclaim::TEST_ESTIMATED_BYTES;

    let mut config = Config::new();
    config.solver_options.memory.budget_mb = 1;
    let ctx = Context::new(config);
    let truth = Ast::mk_bool(&ctx, true);
    let chain = (0..12).fold(truth.clone(), |term, _| term.mk_and(&truth));
    for (bytes, entries) in [(0, 4), (1 << 20, 0), (1 << 20, 0), (0, 4)] {
        TEST_ESTIMATED_BYTES.set(Some(bytes));
        assert_eq!(unsafe { chain.fold_choice_equalities() }.unwrap().z3_ast, chain.z3_ast);
        let cache = ctx.choice_folds.borrow();
        assert_eq!(cache.entries.len(), entries);
        assert_eq!(cache.retained_nodes, if entries == 0 { 0 } else { 37 });
    }
    TEST_ESTIMATED_BYTES.set(None);
}
