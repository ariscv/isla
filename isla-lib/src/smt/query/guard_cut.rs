//! 从合取前提证明共享守卫的真值。每次切断依赖只放宽公式，只有不可满足结论可交付。
use super::*;

/// 复用整式降低中消去等式之前的步骤，展开同一守卫在不同断言中的临时别名。
/// 到自由数组转换为函数之前为止，结果仍在原有的布尔、位向量和数组片段中。
pub(super) unsafe fn preprocess<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    terms: &[Z3_ast],
) -> Result<Ast<'ctx>, SmtError> {
    let z3 = ctx.z3_ctx;
    let narrowed = rewrite::narrow::lower_with_prefix(ctx, terms, std::iter::empty());
    let goal = Z3_mk_goal(z3, false, false, false);
    Z3_goal_inc_ref(z3, goal);
    for (i, &term) in terms.iter().enumerate() {
        if stopping() {
            Z3_goal_dec_ref(z3, goal);
            return Err(SmtError::ProgramStopped);
        }
        Z3_goal_assert(z3, goal, narrowed.as_ref().map_or(term, |v| v[i].z3_ast));
    }
    let steps = sat_lowering_tactic_names().into_iter().take_while(|&name| name != c"bvarray2uf");
    let tactic = sat_lowering_tactic(z3, fragment, steps);
    let result = z3_timeout::program_call(z3, || Z3_tactic_apply(z3, tactic, goal));
    if let Some(result) = result {
        assert!(!result.is_null(), "等式预处理必须产生子目标");
        Z3_apply_result_inc_ref(z3, result);
    }
    Z3_tactic_dec_ref(z3, tactic);
    Z3_goal_dec_ref(z3, goal);
    let result = result.ok_or(SmtError::ProgramStopped)?;
    assert_eq!(Z3_apply_result_get_num_subgoals(z3, result), 1);
    let normalized = Z3_apply_result_get_subgoal(z3, result, 0);
    assert_eq!(Z3_goal_precision(z3, normalized), GoalPrec::Precise);
    let root = if Z3_goal_is_decided_unsat(z3, normalized) {
        Ast::mk_bool(ctx, false)
    } else {
        let mut assertions = Vec::new();
        for i in 0..Z3_goal_size(z3, normalized) {
            if stopping() {
                Z3_apply_result_dec_ref(z3, result);
                return Err(SmtError::ProgramStopped);
            }
            assertions.push(Z3_goal_formula(z3, normalized, i));
        }
        witness_shadow::owned_ast(ctx, Z3_mk_and(z3, assertions.len().try_into().unwrap(), assertions.as_ptr()))
    };
    Z3_apply_result_dec_ref(z3, result);
    Ok(root)
}

struct Node {
    term: Z3_ast,
    kind: u32,
    args: Vec<usize>,
    positive: bool,
    negative: bool,
    comparison: bool,
    below_guard: bool,
    guard: bool,
}

/// 子节点排在使用者之前。所有裸节点均由调用方持有的根保活。
unsafe fn graph(z3: Z3_context, root: Z3_ast) -> Result<Vec<Node>, SmtError> {
    let mut indices = ahash::AHashMap::new();
    let mut nodes: Vec<Node> = Vec::new();
    let mut pending = vec![(root, false)];
    while let Some((term, ready)) = pending.pop() {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if indices.contains_key(&term) {
            continue;
        }
        let (app, kind) = rewrite::application(z3, term).expect("降低后的节点应为应用项");
        let arity = Z3_get_app_num_args(z3, app);
        if !ready && arity > 0 {
            pending.push((term, true));
            for i in (0..arity).rev() {
                if stopping() {
                    return Err(SmtError::ProgramStopped);
                }
                pending.push((Z3_get_app_arg(z3, app, i), false));
            }
            continue;
        }
        let mut args = Vec::with_capacity(arity as usize);
        for i in 0..arity {
            let child: usize = indices[&Z3_get_app_arg(z3, app, i)];
            nodes[child].positive |= kind == DeclKind::AND as u32;
            nodes[child].negative |= kind == DeclKind::NOT as u32;
            args.push(child);
        }
        indices.insert(term, nodes.len());
        let comparison = kind == DeclKind::ULEQ as u32
            && (0..2).all(|i| !rewrite::is_bitvector_numeral(z3, Z3_get_app_arg(z3, app, i)));
        nodes.push(Node {
            term,
            kind,
            args,
            positive: false,
            negative: false,
            comparison,
            below_guard: false,
            guard: false,
        });
    }
    Ok(nodes)
}

// 从给定的根反向标记可见符号，再向上计算哪些表达式只使用了这些符号。
fn reachable(nodes: &[Node], roots: impl Iterator<Item = usize>) -> Result<Vec<bool>, SmtError> {
    let mut flags = vec![false; nodes.len()];
    for root in roots {
        flags[root] = true;
    }
    for (i, node) in nodes.iter().enumerate().rev() {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if flags[i] {
            for &child in &node.args {
                flags[child] = true;
            }
        }
    }
    Ok(flags)
}

fn supported(nodes: &[Node], mut flags: Vec<bool>, free: u32) -> Result<Vec<bool>, SmtError> {
    for (i, node) in nodes.iter().enumerate() {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if node.kind != free {
            flags[i] = node.args.iter().all(|&child| flags[child]);
        }
    }
    Ok(flags)
}

pub(super) unsafe fn proves_unsat<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    original_comparisons: usize,
    info: SourceLoc,
) -> Result<bool, SmtError> {
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    if root.get_bool_value() == Some(false) {
        return Ok(true);
    }
    let mut formula = root.clone();
    let mut nodes = graph(z3, formula.z3_ast)?;
    // 消去等式可能引入比较，也可能消去整片比较。分别在原式与预处理后的
    // 整式上计数，取较大者作为工作量基准。投影与守卫标记都会改变后续计数。
    let comparison_budget = original_comparisons.max(nodes.iter().filter(|node| node.comparison).count());
    let mut comparisons = Vec::new();
    // 先在守卫影响位向量值处引入同宽自由值，再寻找外层判定中的共享守卫。
    for project in [true, false] {
        let mut cuts = Vec::new();
        for i in 0..nodes.len() {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let (children, tail) = nodes.split_at_mut(i);
            let node = &mut tail[0];
            if node.comparison {
                comparisons.push(i);
            }
            for &j in &node.args {
                node.comparison |= children[j].comparison;
                node.below_guard |= children[j].below_guard || children[j].guard;
            }
            node.guard = !node.below_guard
                && node.comparison
                && node.positive
                && node.negative
                && (node.kind == DeclKind::OR as u32 || node.kind == DeclKind::ITE as u32);
            if project
                && node.below_guard
                && rewrite::sort_kind_raw(z3, Z3_get_sort(z3, node.term)) == SortKind::BV as u32
            {
                cuts.push((owned(node.term), owned(fragment.fresh_const(z3, Z3_get_sort(z3, node.term))?)));
                node.below_guard = false;
                node.comparison = false;
            }
        }
        if project {
            if cuts.is_empty() {
                break;
            }
            comparisons.clear();
            formula = formula.substitute_bindings(&cuts).ok_or(SmtError::ProgramStopped)?;
            nodes = graph(z3, formula.z3_ast)?;
        }
    }
    let top = nodes.last().unwrap();
    if top.kind != DeclKind::AND as u32 {
        return Ok(false);
    }
    let local: Vec<_> = top.args.iter().copied().filter(|&i| !nodes[i].below_guard).collect();
    let used = reachable(&nodes, local.iter().copied())?;
    let local_cost = comparisons.iter().filter(|&&i| used[i]).count();
    let visible = supported(&nodes, used, free)?;
    if comparisons.iter().all(|&i| visible[i]) {
        return Ok(false);
    }
    let shared = reachable(&nodes, (0..nodes.len()).filter(|&i| nodes[i].guard && visible[i]))?;
    let related = supported(&nodes, shared, free)?;
    let candidates: Vec<_> = nodes
        .iter()
        .enumerate()
        .filter(|(i, n)| {
            related[*i]
                && n.negative
                && n.comparison
                && !n.below_guard
                && (n.kind == DeclKind::OR as u32 || n.kind == DeclKind::ITE as u32)
        })
        .map(|(_, n)| owned(n.term))
        .collect();
    if candidates.is_empty() {
        return Ok(false);
    }

    let query = |term| -> Result<_, SmtError> {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let native = new_sat_lowering_solver(z3, fragment);
        set_z3_solver_seed(z3, native, solver.seed.value().map(|seed| (SMT_CONFIG.get().unwrap().seed_param, seed)));
        let q = QuerySolver { ctx, z3_solver: native, independent: true, sat_model: None };
        Z3_solver_assert(z3, native, term);
        let result = q.check_probe(SmtOperation::CheckSat, info, &[])?;
        Ok((q, result))
    };
    if local_cost.saturating_mul(candidates.len() + 1) >= comparison_budget {
        // 反复检查整个局部前提代价过高时，只证明放宽式的不可满足核实际用到的守卫。
        // 至少要有两条带比较的局部前提，才有按守卫区分相关前提的余地。
        if local.iter().filter(|&&i| nodes[i].comparison).nth(1).is_none() {
            return Ok(false);
        }
        let mut bindings = Vec::new();
        let mut assumptions = Vec::new();
        let mut guards = Vec::new();
        for (i, node) in nodes.iter().enumerate() {
            if node.guard && visible[i] {
                let atom = owned(fragment.fresh_const(z3, Z3_get_sort(z3, node.term))?);
                assumptions.push(atom.z3_ast);
                bindings.push((owned(node.term), atom));
                guards.push(i);
            }
        }
        // 守卫和非常量比较均被放宽。原式的每个模型都能用对应子式的值填充新变量。
        for &i in &comparisons {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let term = nodes[i].term;
            bindings.push((owned(term), owned(fragment.fresh_const(z3, Z3_get_sort(z3, term))?)));
        }
        let relaxed = formula.substitute_bindings(&bindings).ok_or(SmtError::ProgramStopped)?;
        let probe = solver.query_from_assertions(&[relaxed.z3_ast]);
        if probe.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions)? != Z3_L_FALSE {
            return Ok(false);
        }
        let core = assumption_core(z3, probe.z3_solver);
        let required: Vec<_> =
            guards.into_iter().zip(assumptions).filter_map(|(i, atom)| core.contains(&atom).then_some(i)).collect();
        assert_eq!(required.len(), core.len(), "不可满足核只能包含本次的守卫假设");
        drop(probe);
        // 全部守卫共享的输入不能区分局部前提。先选公共比较和共用局部输入的比较，
        // 再补充只涉及已选输入及公共符号的其他前提。丢掉合取项只会削弱前提。
        let mut common = vec![true; nodes.len()];
        for &i in &required {
            let used = reachable(&nodes, std::iter::once(i))?;
            for (same, used) in common.iter_mut().zip(used) {
                *same &= used;
            }
        }
        let general = supported(&nodes, (0..nodes.len()).map(|i| common[i] || !related[i]).collect(), free)?;
        // 仅在本次核内复用已证矛盾。完整的声明身份保留提取范围等参数，
        // 局部自由常量按排序和首次出现次序编号，不能合并同一问题里的不同常量。
        #[derive(Hash, PartialEq, Eq)]
        enum Shape {
            Local(Z3_sort, usize),
            Fixed(Z3_ast),
            App(Z3_func_decl, Vec<usize>),
        }
        let mut shapes = ahash::AHashMap::new();
        let mut proven = ahash::AHashSet::new();
        let mut cost = 0usize;
        for i in required {
            let used = reachable(&nodes, std::iter::once(i))?;
            let separate = supported(&nodes, (0..nodes.len()).map(|j| general[j] || !used[j]).collect(), free)?;
            let mut facts: Vec<_> =
                local.iter().copied().filter(|&j| nodes[j].comparison && (general[j] || !separate[j])).collect();
            let active = reachable(&nodes, facts.iter().copied().chain(std::iter::once(i)))?;
            let relevant = supported(&nodes, (0..nodes.len()).map(|j| general[j] || active[j]).collect(), free)?;
            facts.extend(local.iter().copied().filter(|&j| !nodes[j].comparison && relevant[j]));
            let included = reachable(&nodes, facts.iter().copied().chain(std::iter::once(i)))?;
            let mut numbers = ahash::AHashMap::new();
            let mut ids = vec![0; nodes.len()];
            for (j, node) in nodes.iter().enumerate() {
                if !included[j] {
                    continue;
                }
                if stopping() {
                    return Err(SmtError::ProgramStopped);
                }
                let shape = if node.kind == free && node.args.is_empty() && !general[j] {
                    let sort = Z3_get_sort(z3, node.term);
                    let index = numbers.entry(sort).or_insert(0);
                    *index += 1;
                    Shape::Local(sort, *index)
                } else if node.args.is_empty() {
                    Shape::Fixed(node.term)
                } else {
                    let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, node.term));
                    let mut args: Vec<_> = node.args.iter().map(|&k| ids[k]).collect();
                    if node.kind == DeclKind::AND as u32
                        || node.kind == DeclKind::OR as u32
                        || node.kind == DeclKind::EQ as u32
                    {
                        args.sort_unstable();
                    }
                    Shape::App(decl, args)
                };
                let next = shapes.len();
                ids[j] = *shapes.entry(shape).or_insert(next);
            }
            let mut premises: Vec<_> = facts.iter().map(|&j| ids[j]).collect();
            premises.sort_unstable();
            let key = (ids[i], premises);
            if proven.contains(&key) {
                continue;
            }
            cost = cost.saturating_add(comparisons.iter().filter(|&&j| active[j]).count());
            if cost >= comparison_budget {
                return Ok(false);
            }
            let mut terms: Vec<_> = facts.iter().map(|&j| nodes[j].term).collect();
            let opposite = owned(nodes[i].term).mk_not();
            terms.push(opposite.z3_ast);
            let premise = owned(Z3_mk_and(z3, terms.len().try_into().unwrap(), terms.as_ptr()));
            if query(premise.z3_ast)?.1 != Z3_L_FALSE {
                return Ok(false);
            }
            proven.insert(key);
        }
        return Ok(true);
    }
    let terms: Vec<_> = local.iter().map(|&i| nodes[i].term).collect();
    let premise = owned(Z3_mk_and(z3, terms.len().try_into().unwrap(), terms.as_ptr()));
    let (base, res) = query(premise.z3_ast)?;
    if res != Z3_L_TRUE {
        return Ok(res == Z3_L_FALSE);
    }
    let guesses = witness_shadow::verify_query_formulas(ctx, base.z3_solver, &candidates);
    drop(base);
    if let Some(error) = z3_timeout::verification_error() {
        return Err(error);
    }
    // 局部前提只装一次。单个猜测的反面只在本次检查有效，不能成为后续检查的前提。
    let local_query = solver.query_from_assertions(&[premise.z3_ast]);
    let mut pending = Vec::new();
    let mut opposites = Vec::new();
    for (guard, guess) in candidates.into_iter().zip(guesses) {
        let value = Ast::mk_bool(ctx, guess);
        opposites.push(if guess { guard.mk_not() } else { guard.clone() });
        pending.push((guard, value));
    }
    let mut bindings = Vec::new();
    while let Some(binding) = pending.pop() {
        let opposite = opposites.pop().unwrap();
        let result = local_query.check_probe(SmtOperation::CheckSatAssuming, info, &[opposite.z3_ast])?;
        if result == Z3_L_FALSE {
            bindings.push(binding);
        } else if result == Z3_L_TRUE && !opposites.is_empty() {
            // 同一反例可以推翻多个猜测。这一步只减少待证项，不能添加引理。
            let disproved = witness_shadow::verify_query_formulas(ctx, local_query.z3_solver, &opposites);
            if let Some(error) = z3_timeout::verification_error() {
                return Err(error);
            }
            for (i, skip) in disproved.into_iter().enumerate().rev() {
                if skip {
                    pending.swap_remove(i);
                    opposites.swap_remove(i);
                }
            }
        }
    }
    drop(local_query);
    if bindings.is_empty() {
        return Ok(false);
    }
    let reduced = formula.substitute_bindings(&bindings).ok_or(SmtError::ProgramStopped)?;
    bindings.clear();
    for i in comparisons {
        if !visible[i] {
            let term = nodes[i].term;
            bindings.push((owned(term), owned(fragment.fresh_const(z3, Z3_get_sort(z3, term))?)));
        }
    }
    let relaxed = reduced.substitute_bindings(&bindings).ok_or(SmtError::ProgramStopped)?;
    Ok(query(relaxed.z3_ast)?.1 == Z3_L_FALSE)
}
