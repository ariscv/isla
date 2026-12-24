//! 从合取前提证明共享守卫的真值。每次切断依赖只放宽公式，只有不可满足结论可交付。
use super::*;
use z3_timeout::continue_probe;

// 逐节点代入和原生改写均可中途取消。只在试探仍有效时使用结果。
pub(super) fn probe_rewrite<T>(result: Option<T>) -> Result<Option<T>, SmtError> {
    if !continue_probe()? {
        return Ok(None);
    }
    Ok(Some(result.expect("未取消的守卫改写必须返回结果")))
}

/// 复用整式降低中消去等式之前的步骤，展开同一守卫在不同断言中的临时别名。
/// 到自由数组转换为函数之前为止，结果仍在原有的布尔、位向量和数组片段中。
pub(super) unsafe fn preprocess<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    terms: &[Z3_ast],
) -> Result<Option<Ast<'ctx>>, SmtError> {
    if !continue_probe()? {
        return Ok(None);
    }
    let narrowed = rewrite::narrow::lower_with_prefix(ctx, terms, std::iter::empty());
    if !continue_probe()? {
        return Ok(None);
    }
    let steps = sat_lowering_tactic_names(SMT_CONFIG.get().unwrap().backend)
        .into_iter()
        .take_while(|&name| name != c"bvarray2uf");
    apply_steps(ctx, fragment, terms, narrowed.as_deref(), steps)
}

pub(super) unsafe fn apply_steps<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    terms: &[Z3_ast],
    narrowed: Option<&[Ast<'ctx>]>,
    steps: impl IntoIterator<Item = &'static CStr>,
) -> Result<Option<Ast<'ctx>>, SmtError> {
    let z3 = ctx.z3_ctx;
    let goal = sat::Goal::retain(z3, Z3_mk_goal(z3, false, false, false));
    for (i, &term) in terms.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        Z3_goal_assert(z3, goal.1, narrowed.map_or(term, |v| v[i].z3_ast));
    }
    if !continue_probe()? {
        return Ok(None);
    }
    let tactic = sat_pipeline(z3, fragment.ackermann_pairs, steps);
    let Some(result) = z3_timeout::preprocess(ctx, terms, || sat::Applied::apply(z3, tactic.1, goal.1))? else {
        return Ok(None);
    };
    if !continue_probe()? {
        return Ok(None);
    }
    let result = result.expect("等式预处理必须产生子目标");
    assert_eq!(Z3_apply_result_get_num_subgoals(z3, result.1), 1);
    let normalized = Z3_apply_result_get_subgoal(z3, result.1, 0);
    assert_eq!(Z3_goal_precision(z3, normalized), GoalPrec::Precise);
    let root = if Z3_goal_is_decided_unsat(z3, normalized) {
        Ast::mk_bool(ctx, false)
    } else {
        let mut assertions = Vec::new();
        for i in 0..Z3_goal_size(z3, normalized) {
            if !continue_probe()? {
                return Ok(None);
            }
            assertions.push(Z3_goal_formula(z3, normalized, i));
        }
        witness_shadow::owned_ast(ctx, Z3_mk_and(z3, assertions.len().try_into().unwrap(), assertions.as_ptr()))
    };
    Ok(Some(root))
}

pub(super) struct Node {
    pub(super) term: Z3_ast,
    pub(super) kind: u32,
    pub(super) args: Vec<usize>,
    positive: bool,
    negative: bool,
    pub(super) comparison: bool,
    below_guard: bool,
    guard: bool,
}

/// 子节点排在使用者之前。所有裸节点均由调用方持有的根保活。
pub(super) unsafe fn graph(z3: Z3_context, root: Z3_ast) -> Result<Option<Vec<Node>>, SmtError> {
    let mut indices = ahash::AHashMap::new();
    let mut nodes: Vec<Node> = Vec::new();
    let mut pending = vec![(root, false)];
    while let Some((term, ready)) = pending.pop() {
        if !continue_probe()? {
            return Ok(None);
        }
        if indices.contains_key(&term) {
            continue;
        }
        let (app, kind) = rewrite::application(z3, term).expect("降低后的节点应为应用项");
        let arity = Z3_get_app_num_args(z3, app);
        if !ready && arity > 0 {
            pending.push((term, true));
            for i in (0..arity).rev() {
                if !continue_probe()? {
                    return Ok(None);
                }
                pending.push((Z3_get_app_arg(z3, app, i), false));
            }
            continue;
        }
        let mut args = Vec::with_capacity(arity as usize);
        for i in 0..arity {
            if !continue_probe()? {
                return Ok(None);
            }
            let child: usize = indices[&Z3_get_app_arg(z3, app, i)];
            nodes[child].positive |= kind == decl_kind::AND;
            nodes[child].negative |= kind == decl_kind::NOT;
            args.push(child);
        }
        indices.insert(term, nodes.len());
        let comparison = matches!(kind, decl_kind::ULEQ | decl_kind::ULT)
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
    Ok(Some(nodes))
}

// 从给定的根反向标记可见符号，再向上计算哪些表达式只使用了这些符号。
pub(super) fn reachable(nodes: &[Node], roots: impl Iterator<Item = usize>) -> Result<Vec<bool>, SmtError> {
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

pub(super) fn supported(nodes: &[Node], mut flags: Vec<bool>, free: u32) -> Result<Vec<bool>, SmtError> {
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

fn assumption_core(
    probe: &QuerySolver<'_>,
    assumptions: &[Z3_ast],
    info: SourceLoc,
) -> Result<Option<ahash::AHashSet<Z3_ast>>, SmtError> {
    let started = Instant::now();
    let z3 = probe.ctx.z3_ctx;
    z3_timeout::assumption_core(z3, probe.z3_solver, assumptions, info).map_err(|error| {
        z3_timeout::probe_error(
            SmtOperation::CheckSatAssuming,
            info,
            z3,
            probe.z3_solver,
            assumptions,
            started.elapsed(),
            error,
        )
    })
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
    let free = decl_kind::UNINTERPRETED;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    if stopping() {
        return Err(SmtError::ProgramStopped);
    }
    if root.get_bool_value() == Some(false) {
        return Ok(true);
    }
    let mut formula = root.clone();
    let Some(mut nodes) = graph(z3, formula.z3_ast)? else { return Ok(false) };
    // 消去等式可能引入比较，也可能消去整片比较。分别在原式与预处理后的
    // 整式上计数，取较大者作为工作量基准。投影与守卫标记都会改变后续计数。
    let original: Vec<_> = nodes
        .iter()
        .filter(|n| n.comparison)
        .map(|n| (n.term, [nodes[n.args[0]].term, nodes[n.args[1]].term]))
        .collect();
    let comparison_budget = original_comparisons.max(original.len());
    let mut comparisons = Vec::new();
    // 先在守卫影响位向量值处引入同宽自由值，再寻找外层判定中的共享守卫。
    let mut cuts = Vec::new();
    for project in [true, false] {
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
                && (node.kind == decl_kind::OR || node.kind == decl_kind::ITE);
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
            let Some(projected) = probe_rewrite(formula.substitute_bindings(&cuts))? else { return Ok(false) };
            formula = projected;
            let Some(projected) = graph(z3, formula.z3_ast)? else { return Ok(false) };
            nodes = projected;
        }
    }
    let top = nodes.last().unwrap();
    if top.kind != decl_kind::AND {
        return Ok(false);
    }
    let local: Vec<_> = top.args.iter().copied().filter(|&i| !nodes[i].below_guard).collect();
    let used = reachable(&nodes, local.iter().copied())?;
    let local_cost = comparisons.iter().filter(|&&i| used[i]).count();
    let visible = supported(&nodes, used.clone(), free)?;
    let hidden = comparisons.iter().filter(|&&i| !visible[i]).count();
    let shared = reachable(&nodes, (0..nodes.len()).filter(|&i| nodes[i].guard && visible[i]))?;
    let shared_local = comparisons.iter().any(|&i| used[i] && shared[i]);
    if hidden == 0 && !shared_local {
        return Ok(false);
    }
    let related = supported(&nodes, shared, free)?;
    let candidates: Vec<_> = nodes
        .iter()
        .enumerate()
        .filter(|(i, n)| {
            related[*i]
                && n.negative
                && n.comparison
                && !n.below_guard
                && (n.kind == decl_kind::OR || n.kind == decl_kind::ITE)
        })
        .map(|(_, n)| owned(n.term))
        .collect();
    let query = |term| -> Result<_, SmtError> {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let q =
            QuerySolver::lowered(ctx, fragment.ackermann_pairs, SMT_CONFIG.get().unwrap().backend, solver.seed.value());
        Z3_solver_assert(z3, q.z3_solver, term);
        let result = q.check_probe(SmtOperation::CheckSat, info, &[])?;
        Ok((q, result))
    };
    let expensive = local_cost.saturating_mul(candidates.len() + 1) >= comparison_budget;
    let joint = hidden > comparisons.len() / 2;
    // 少数可见守卫不一定能决定放宽式。逐项检查成本低、不可见比较占多数时，
    // 先找跨越可见与不可见输入的成对关系，未证明时仍可独立检查局部前提。
    if (candidates.is_empty() || (joint && !expensive)) && paired_guards(solver, fragment, &nodes, info)? {
        return Ok(true);
    }
    let check_congruence = || -> Result<bool, SmtError> {
        if z3_timeout::probe_canceled() {
            return Ok(false);
        }
        let Some(relaxed) = comparison_congruence(ctx, fragment, root, &original, |_| true)? else {
            return Ok(false);
        };
        Ok(query(relaxed.z3_ast)?.1 == Z3_L_FALSE)
    };
    if candidates.is_empty() {
        return check_congruence();
    }
    let check_visible = |reduced: &Ast<'ctx>| -> Result<bool, SmtError> {
        if z3_timeout::probe_canceled() {
            return Ok(false);
        }
        let mut bindings = Vec::new();
        for &i in &comparisons {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if !visible[i] {
                let term = nodes[i].term;
                bindings.push((owned(term), owned(fragment.fresh_const(z3, Z3_get_sort(z3, term))?)));
            }
        }
        let Some(relaxed) = probe_rewrite(reduced.substitute_bindings(&bindings))? else { return Ok(false) };
        if relaxed.z3_ast == root.z3_ast {
            return Ok(false);
        }
        if query(relaxed.z3_ast)?.1 == Z3_L_FALSE {
            return Ok(true);
        }
        // 联合反证也可能需要跨层条件值。把同一批替换直接应用于投影前的整式，
        // 只有投影后结构未变的比较会被放宽。每个新命题仍可取原比较的真值。
        if !joint || !expensive || formula.z3_ast == root.z3_ast {
            return Ok(false);
        }
        // 跨越条件值的比较在投影后改变了结构。恢复它们的原操作数，保留同一比较族中
        // 可见侧的位向量语义。只有被替换的一侧需要引入新命题。
        let independent: ahash::AHashSet<_> = bindings.iter().map(|(term, _)| term.z3_ast).collect();
        let remaining: Vec<_> = original.iter().copied().filter(|(term, _)| !independent.contains(term)).collect();
        let changed = hidden - (original.len() - remaining.len());
        if changed > local_cost {
            let hidden_terms: Vec<_> = bindings.iter().map(|(term, _)| term.z3_ast).collect();
            let restore: Vec<_> = cuts.iter().map(|(term, atom)| (atom.clone(), term.clone())).collect();
            let hidden = owned(Z3_mk_and(z3, hidden_terms.len().try_into().unwrap(), hidden_terms.as_ptr()));
            let Some(restored) = probe_rewrite(hidden.substitute_bindings(&restore))? else { return Ok(false) };
            let Some(terms) = probe_rewrite(flatten_connective(z3, &[restored.z3_ast], decl_kind::AND))? else {
                return Ok(false);
            };
            let hidden_terms: ahash::AHashSet<_> = terms.into_iter().collect();
            if let Some(mixed) = comparison_congruence(ctx, fragment, root, &remaining, |t| hidden_terms.contains(&t))?
            {
                let Some(mixed) = probe_rewrite(mixed.substitute_bindings(&bindings))? else { return Ok(false) };
                if query(mixed.z3_ast)?.1 == Z3_L_FALSE {
                    return Ok(true);
                }
            }
        }
        let Some(intact) = probe_rewrite(root.substitute_bindings(&bindings))? else { return Ok(false) };
        if intact.z3_ast != root.z3_ast && intact.z3_ast != relaxed.z3_ast && query(intact.z3_ast)?.1 == Z3_L_FALSE {
            return Ok(true);
        }
        // 不可见比较各自独立时会丢失相等操作数之间的关系。重新从原式出发，
        // 尝试按比较族保留同余性，不带入取核时的任何假设。
        check_congruence()
    };
    if expensive {
        // 可见守卫与局部前提复用同一比较时，先在布尔放宽式上寻找需要单独证明的守卫。
        // 若布尔结构不足以反证，再联合检查可见守卫之间的关系。
        if joint && !shared_local {
            return check_visible(&formula);
        }
        // 反复检查整个局部前提代价过高时，只证明放宽式的不可满足核实际用到的守卫。
        // 至少要有两条带比较的局部前提，才有按守卫区分相关前提的余地。
        if local.iter().filter(|&&i| nodes[i].comparison).nth(1).is_none() {
            return Ok(false);
        }
        let mut bindings = Vec::new();
        let mut assumptions = Vec::new();
        let mut guards = Vec::new();
        for (i, node) in nodes.iter().enumerate() {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if node.guard && visible[i] {
                let atom = owned(fragment.fresh_const(z3, Z3_get_sort(z3, node.term))?);
                assumptions.push(atom.z3_ast);
                bindings.push((owned(node.term), atom));
                guards.push(i);
            }
        }
        // 取核只依赖布尔结构。即使不可见比较很少，残留的数组读和位向量等式也可能
        // 让原生求解器反复展开整条前缀。核内证明仍使用未放宽的局部前提。
        abstract_predicates(ctx, fragment, &nodes, &mut bindings)?;
        let Some(relaxed) = probe_rewrite(formula.substitute_bindings(&bindings))? else { return Ok(false) };
        // 只有提取假设核需要 Z3 的原生接口。核内各守卫的反证仍由所选后端执行。
        let Some(probe) = probe_rewrite(solver.query_from_assertions_in(ctx, &[relaxed.z3_ast]))? else {
            return Ok(false);
        };
        let mut cost = 0usize;
        // 撤回只改变假设核。局部反证只用原式前提，图中同一守卫的结论仍成立。
        // 形状编号依赖本轮的公共输入划分，不能带到下一个核。
        let mut proved_guards = ahash::AHashSet::new();
        'cores: loop {
            if probe.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions)? != Z3_L_FALSE {
                break;
            }
            let Some(core) = assumption_core(&probe, &assumptions, info)? else {
                return Ok(false);
            };
            let required: Vec<_> = guards
                .iter()
                .copied()
                .zip(assumptions.iter().copied())
                .filter_map(|(i, atom)| core.contains(&atom).then_some(i))
                .collect();
            assert_eq!(required.len(), core.len(), "不可满足核只能包含本次的守卫假设");
            // 核可同时包含多组守卫。一组共用的输入未必出现在另一组里，不宜据此
            // 把整组前提重复装入每个局部问题。按共享输入关联前提会产生平方次配对，
            // 超过核大小时将它当作公共输入。只丢弃合取项，仍须反证每个必要守卫。
            let mut uses = vec![0usize; nodes.len()];
            for &i in &required {
                let used = reachable(&nodes, std::iter::once(i))?;
                for (count, used) in uses.iter_mut().zip(used) {
                    *count += usize::from(used);
                }
            }
            let general = supported(
                &nodes,
                uses.into_iter()
                    .zip(&related)
                    .map(|(n, related)| !related || n == required.len() || n.saturating_mul(n) > required.len())
                    .collect(),
                free,
            )?;
            let mut shapes = ahash::AHashMap::new();
            let mut proven = ahash::AHashSet::new();
            for i in required {
                if z3_timeout::probe_canceled() {
                    return Ok(false);
                }
                if proved_guards.contains(&i) {
                    continue;
                }
                let used = reachable(&nodes, std::iter::once(i))?;
                let separate = supported(&nodes, (0..nodes.len()).map(|j| general[j] || !used[j]).collect(), free)?;
                let mut facts: Vec<_> =
                    local.iter().copied().filter(|&j| nodes[j].comparison && (general[j] || !separate[j])).collect();
                let active = reachable(&nodes, facts.iter().copied().chain(std::iter::once(i)))?;
                let relevant = supported(&nodes, (0..nodes.len()).map(|j| general[j] || active[j]).collect(), free)?;
                facts.extend(local.iter().copied().filter(|&j| !nodes[j].comparison && relevant[j]));
                let included = reachable(&nodes, facts.iter().copied().chain(std::iter::once(i)))?;
                let ids = shape_ids(z3, &nodes, &included, &general, &mut shapes)?;
                let mut premises: Vec<_> = facts.iter().map(|&j| ids[j]).collect();
                premises.sort_unstable();
                let key = (ids[i], premises);
                if proven.contains(&key) {
                    proved_guards.insert(i);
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
                #[cfg(test)]
                TEST_LOCAL_GUARDS.with_borrow_mut(|guards| {
                    if let Some(guards) = guards {
                        guards.push(nodes[i].term);
                    }
                });
                if query(premise.z3_ast)?.1 != Z3_L_FALSE {
                    // 反例只说明当前局部前提不足。撤回这一项正假设，不把它的否定加入公式。
                    // 核外仍有候选时才重新取核，全部尝试共享同一比较预算和查询截止时间。
                    if core.len() == assumptions.len() {
                        break 'cores;
                    }
                    let index = guards.iter().position(|&guard| guard == i).unwrap();
                    guards.remove(index);
                    assumptions.remove(index);
                    continue 'cores;
                }
                proven.insert(key);
                proved_guards.insert(i);
            }
            return Ok(true);
        }
        // 逐个守卫未能证明时，它们之间仍可能存在足够强的关系。此处不保留任何猜测。
        drop(probe);
        return if joint { check_visible(&formula) } else { Ok(false) };
    }
    if hidden == 0 {
        return Ok(false);
    }
    // 即使逐项检查便宜，投影也可能切断决定守卫的条件值。不可见比较占多数时，
    // 先在投影前的原式上放宽结构未变的比较，不要求局部前提能独立固定守卫。
    if joint && formula.z3_ast != root.z3_ast && check_visible(root)? {
        return Ok(true);
    }
    let terms: Vec<_> = local.iter().map(|&i| nodes[i].term).collect();
    let premise = owned(Z3_mk_and(z3, terms.len().try_into().unwrap(), terms.as_ptr()));
    let (base, res) = query(premise.z3_ast)?;
    if res != Z3_L_TRUE {
        return Ok(res == Z3_L_FALSE);
    }
    let guesses = witness_shadow::verify_model_formulas(ctx, base.model(), &candidates);
    if let Some(error) = z3_timeout::verification_error() {
        return Err(error);
    }
    // 局部前提只装一次。单个猜测的反面只在本次检查有效，不能成为后续检查的前提。
    let mut pending = Vec::new();
    let mut opposites = Vec::new();
    for (guard, guess) in candidates.into_iter().zip(guesses) {
        let value = Ast::mk_bool(ctx, guess);
        opposites.push(if guess { guard.mk_not() } else { guard.clone() });
        pending.push((guard, value));
    }
    let mut bindings = Vec::new();
    while let Some(binding) = pending.pop() {
        if z3_timeout::probe_canceled() {
            return Ok(false);
        }
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let opposite = opposites.pop().unwrap();
        let result = base.check_probe(SmtOperation::CheckSatAssuming, info, &[opposite.z3_ast])?;
        if result == Z3_L_FALSE {
            bindings.push(binding);
        } else if result == Z3_L_TRUE && !opposites.is_empty() {
            // 同一反例可以推翻多个猜测。这一步只减少待证项，不能添加引理。
            let disproved = witness_shadow::verify_model_formulas(ctx, base.model(), &opposites);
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
    drop(base);
    if !bindings.is_empty() {
        let Some(reduced) = probe_rewrite(formula.substitute_bindings(&bindings))? else { return Ok(false) };
        if check_visible(&reduced)? {
            return Ok(true);
        }
    }
    // 固定部分守卫仍可能丢失跨层关系。不可见比较占多数且未证成时，
    // 从投影前的原式独立进行同余反证，不带入任何局部绑定。
    if joint {
        check_congruence()
    } else {
        Ok(false)
    }
}

// 仅在本次核内复用已证矛盾。完整的声明身份保留提取范围等参数，
// 局部自由常量按排序和首次出现次序编号，不能合并同一问题里的不同常量。
#[derive(Hash, PartialEq, Eq)]
enum Shape {
    Local(Z3_sort, usize),
    Fixed(Z3_ast),
    App(Z3_func_decl, Vec<usize>),
}

unsafe fn shape_ids(
    z3: Z3_context,
    nodes: &[Node],
    included: &[bool],
    general: &[bool],
    shapes: &mut ahash::AHashMap<Shape, usize>,
) -> Result<Vec<usize>, SmtError> {
    let free = decl_kind::UNINTERPRETED;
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
            if node.kind == decl_kind::AND || node.kind == decl_kind::OR || node.kind == decl_kind::EQ {
                args.sort_unstable();
            }
            Shape::App(decl, args)
        };
        let next = shapes.len();
        ids[j] = *shapes.entry(shape).or_insert(next);
    }

    Ok(ids)
}

unsafe fn abstract_predicates<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    nodes: &[Node],
    bindings: &mut Vec<(Ast<'ctx>, Ast<'ctx>)>,
) -> Result<(), SmtError> {
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    // 将每个接收非布尔参数的布尔项换成独立命题。整式和所有引理同时替换，
    // 共享项始终对应同一命题，原模型给这些命题赋原项真值即可满足放宽式。
    for n in nodes {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let sort = Z3_get_sort(z3, n.term);
        if rewrite::sort_kind_raw(z3, sort) == SortKind::Bool as u32
            && n.args
                .iter()
                .any(|&j| rewrite::sort_kind_raw(z3, Z3_get_sort(z3, nodes[j].term)) != SortKind::Bool as u32)
        {
            bindings.push((owned(n.term), owned(fragment.fresh_const(z3, sort)?)));
        }
    }
    Ok(())
}

// 两个守卫可在同一前驱下等价，即使局部前提不能单独决定任一守卫的真值。
// 同输入和共享子项只用来猜测等式。先在布尔放宽式上提取假设核，再逐条证明。
unsafe fn paired_guards<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    nodes: &[Node],
    info: SourceLoc,
) -> Result<bool, SmtError> {
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    // 原式的布尔放宽已矛盾时，无需分组或构造任何等价假设。后续子句沿用同一套命题。
    let mut bindings = Vec::new();
    abstract_predicates(ctx, fragment, nodes, &mut bindings)?;
    let Some(relaxed) = probe_rewrite(owned(nodes.last().unwrap().term).substitute_bindings(&bindings))? else {
        return Ok(false);
    };
    let Some(probe) = probe_rewrite(solver.query_from_assertions_in(ctx, &[relaxed.z3_ast]))? else {
        return Ok(false);
    };
    match probe.check_probe(SmtOperation::CheckSat, info, &[])? {
        Z3_L_FALSE => return Ok(true),
        Z3_L_TRUE => (),
        _ => return Ok(false),
    }
    let deadline = z3_timeout::query_deadline();
    let check_running = || {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if let Some(deadline) = deadline {
            if Instant::now() >= deadline.until {
                return Err(z3_timeout::probe_error(
                    SmtOperation::CheckSat,
                    info,
                    z3,
                    probe.z3_solver,
                    &[],
                    deadline.started.elapsed(),
                    Z3TimeoutError::Interrupted(deadline.limit),
                ));
            }
        }
        Ok(())
    };
    let mut inputs = vec![Vec::new(); nodes.len()];
    let mut groups = ahash::AHashMap::new();
    let mut members: Vec<Vec<usize>> = Vec::new();
    for (i, n) in nodes.iter().enumerate() {
        check_running()?;
        if n.below_guard {
            continue;
        }
        if n.kind == decl_kind::UNINTERPRETED {
            inputs[i].push(i);
        } else {
            let mut symbols: Vec<_> = n.args.iter().flat_map(|&j| inputs[j].iter().copied()).collect();
            symbols.sort_unstable();
            symbols.dedup();
            inputs[i] = symbols;
        }
        if n.comparison && (n.positive || n.negative) && (n.kind == decl_kind::OR || n.kind == decl_kind::ITE) {
            let group = *groups.entry(inputs[i].clone()).or_insert_with(|| {
                members.push(Vec::new());
                members.len() - 1
            });
            members[group].push(i);
        }
    }
    // 先按同组候选数计入所有配对尝试（包括最终没有共享子项的对）。
    // 每对至多产生一条引理和一条子句，总尝试数不超过原式的 DAG 节点数。
    let mut remaining = fragment.nodes;
    for indices in &members {
        check_running()?;
        if indices.iter().any(|&i| nodes[i].guard) {
            let pairs = indices.len().saturating_mul(indices.len() - 1) / 2;
            let Some(rest) = remaining.checked_sub(pairs) else {
                return Ok(false);
            };
            remaining = rest;
        }
    }
    if remaining == fragment.nodes {
        return Ok(false);
    }
    // 共用输入涉及的组越少，越能区分同一合取中的前驱。可见性不影响前驱下的等价关系。
    // 排除本组以免把待证明的等式一侧选作前驱。选择只用于猜测，每条核内蕴含都须反证。
    let mut counts = vec![0usize; nodes.len()];
    for symbols in groups.keys() {
        check_running()?;
        for &sym in symbols {
            counts[sym] += 1;
        }
    }
    let mut predecessors = vec![None; members.len()];
    let mut scores = vec![usize::MAX; members.len()];
    for n in nodes.iter().filter(|n| n.kind == decl_kind::AND) {
        check_running()?;
        for &j in &n.args {
            if nodes[j].kind != decl_kind::NOT {
                continue;
            }
            let i = nodes[j].args[0];
            if !nodes[i].guard {
                continue;
            }
            let group = groups[&inputs[i]];
            for &p in &n.args {
                check_running()?;
                if !nodes[p].guard || inputs[p] == inputs[i] {
                    continue;
                }
                for &x in &inputs[p] {
                    if counts[x] < scores[group] && inputs[i].binary_search(&x).is_ok() {
                        scores[group] = counts[x];
                        predecessors[group] = Some(p);
                    }
                }
            }
        }
    }
    let mut lemmas = Vec::new();
    let mut pairs = Vec::new();
    for (group, indices) in members.iter().enumerate() {
        check_running()?;
        if !indices.iter().any(|&i| nodes[i].guard) {
            continue;
        }
        for (k, &i) in indices.iter().enumerate() {
            for &j in &indices[..k] {
                check_running()?;
                if !nodes[i].args.iter().any(|x| nodes[j].args.contains(x)) {
                    continue;
                }
                let eq = owned(nodes[i].term).mk_eq(&owned(nodes[j].term));
                let condition = predecessors[group];
                let lemma = match condition {
                    Some(p) => owned(nodes[p].term).mk_not().mk_or(&eq),
                    None => eq,
                };
                #[cfg(test)]
                TEST_PAIRED_LEMMAS.set(TEST_PAIRED_LEMMAS.get() + 1);
                pairs.push((i, j, condition));
                lemmas.push(lemma);
            }
        }
    }
    if pairs.is_empty() {
        return Ok(false);
    }
    let mut assumptions = Vec::with_capacity(lemmas.len());
    let mut terms = Vec::with_capacity(lemmas.len());
    let mut clauses = Vec::with_capacity(lemmas.len());
    for lemma in &lemmas {
        check_running()?;
        let atom = owned(fragment.fresh_const(z3, Z3_mk_bool_sort(z3))?);
        let clause = atom.mk_not().mk_or(lemma);
        assumptions.push(atom.z3_ast);
        terms.push(clause.z3_ast);
        clauses.push(clause);
    }
    check_running()?;
    let clauses = owned(Z3_mk_and(z3, terms.len().try_into().unwrap(), terms.as_ptr()));
    let Some(relaxed) = probe_rewrite(clauses.substitute_bindings(&bindings))? else { return Ok(false) };
    check_running()?;
    Z3_solver_assert(z3, probe.z3_solver, relaxed.z3_ast);
    if probe.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions)? != Z3_L_FALSE {
        return Ok(false);
    }
    let Some(core) = assumption_core(&probe, &assumptions, info)? else {
        return Ok(false);
    };
    drop(probe);
    let mut shapes = ahash::AHashMap::new();
    let mut proven = ahash::AHashSet::new();
    // 只复用包含前驱和等式两端的完整反证。前驱仅出现在蕴含内部，不加入全局前提。
    let mut checked = 0;
    let fixed = vec![false; nodes.len()];
    for ((i, j, condition), (lemma, atom)) in pairs.into_iter().zip(lemmas.iter().zip(assumptions)) {
        if !core.contains(&atom) {
            continue;
        }
        checked += 1;
        let included = reachable(nodes, [i, j].into_iter().chain(condition))?;
        let ids = shape_ids(z3, nodes, &included, &fixed, &mut shapes)?;
        let key = (ids[i].min(ids[j]), ids[i].max(ids[j]), condition.map(|p| ids[p]));
        if proven.contains(&key) {
            continue;
        }
        let query =
            QuerySolver::lowered(ctx, fragment.ackermann_pairs, SMT_CONFIG.get().unwrap().backend, solver.seed.value());
        Z3_solver_assert(z3, query.z3_solver, lemma.mk_not().z3_ast);
        if query.check_probe(SmtOperation::CheckSat, info, &[])? != Z3_L_FALSE {
            return Ok(false);
        }
        proven.insert(key);
    }
    assert_eq!(checked, core.len(), "不可满足核只能包含本次的等价假设");
    Ok(true)
}

// 保留跨层条件值，只放宽两侧都反复出现的比较。例：以命题 p、q 代替
// x <= a、y <= a 时，保留 x = y ⇒ p = q。每个原模型均可用原比较结果扩展。
unsafe fn comparison_congruence<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    comparisons: &[(Z3_ast, [Z3_ast; 2])],
    relax: impl Fn(Z3_ast) -> bool,
) -> Result<Option<Ast<'ctx>>, SmtError> {
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let mut uses = ahash::AHashMap::new();
    for (_, args) in comparisons {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        for arg in args {
            *uses.entry(*arg).or_insert(0usize) += 1;
        }
    }
    let mut groups = ahash::AHashMap::<_, Vec<(Z3_ast, Ast<'ctx>, bool)>>::new();
    let mut bindings: Vec<(Ast<'ctx>, Ast<'ctx>)> = Vec::new();
    let mut clauses = Vec::new();
    let mut cost = 0usize;
    let mut saved = 0usize;
    for &(term, args) in comparisons {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        // 把使用次数较多的一侧作为自变量，另一侧及其位置共同确定比较族。
        let side = usize::from(uses[&args[0]] < uses[&args[1]]);
        let fixed = args[1 - side];
        if uses[&fixed] < 2 {
            continue;
        }
        let varying = args[side];
        // 等值点上 < 和 ≤ 的真值不同，只有同一算子可以共享同余约束。
        let (_, kind) = rewrite::application(z3, term).unwrap();
        let group = groups.entry((kind, side, fixed)).or_default();
        let replace = relax(term);
        let atom = if replace {
            let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, varying)) as usize;
            saved = saved.saturating_add(width);
            let fresh = owned(fragment.fresh_const(z3, Z3_mk_bool_sort(z3))?);
            bindings.push((owned(term), fresh.clone()));
            fresh
        } else {
            owned(term)
        };
        // 所有尝试配对都计入预算。保留的比较可能先出现，允许先扫描一遍比较表，
        // 最终仍要求移去的比较位数大于整张表和配对次数。
        cost = cost.saturating_add(group.len());
        if cost >= saved.max(comparisons.len()) {
            return Ok(None);
        }
        for (other, peer, replaced) in group.iter() {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if !replace && !replaced {
                continue;
            }
            let equal = owned(varying).mk_eq(&owned(*other));
            let agree = atom.mk_eq(peer);
            clauses.push(equal.mk_not().mk_or(&agree));
        }
        group.push((varying, atom, replace));
    }
    if clauses.is_empty() || saved <= comparisons.len() {
        return Ok(None);
    }
    let mut terms = vec![root.z3_ast];
    terms.extend(clauses.iter().map(|a| a.z3_ast));
    let formula = owned(Z3_mk_and(z3, terms.len().try_into().unwrap(), terms.as_ptr()));
    probe_rewrite(formula.substitute_bindings(&bindings))
}

#[test]
fn guard_cut_compares_hidden_predicates_with_visible_ones() {
    if !super::tests::backend_child("smt::query::guard_cut::guard_cut_compares_hidden_predicates_with_visible_ones") {
        return;
    }
    let ctx = Context::new(Config::new());
    // x 为零，故可见的 x ≤ u 恒成立。只把 y ≤ u 替换成命题时，需用 x = y 把这个事实传给它。
    // 两侧都替换成命题则可同时取假，无法反证。x 与 y 不同时不能传递这一事实。
    // 即使 x = y，x ≤ u 也不蕴含 y < u。
    for (relation, op, expected) in
        [("=", "bvule", Z3_L_FALSE), ("distinct", "bvule", Z3_L_TRUE), ("=", "bvult", Z3_L_TRUE)]
    {
        let text = CString::new(format!(
            "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
             (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
             (assert (and (= x #x00) ({relation} x y) (not ({op} y u))
                 (or (bvule x u) (not (bvule x u))) (or ({op} x v) ({op} y v))))"
        ))
        .unwrap();
        unsafe {
            let root = super::tests::parse_assertion(&ctx, &text);
            let solver = Solver::<B64>::new(&ctx);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let nodes = graph(ctx.z3_ctx, root.z3_ast).unwrap().unwrap();
            let comparisons: Vec<_> = nodes
                .iter()
                .filter(|n| n.comparison)
                .map(|n| (n.term, [nodes[n.args[0]].term, nodes[n.args[1]].term]))
                .collect();
            assert_eq!(comparisons.len(), 4);
            let hidden = comparisons[0].1[0];
            let mixed = comparison_congruence(&ctx, &fragment, &root, &comparisons, |t| {
                let (app, _) = rewrite::application(ctx.z3_ctx, t).unwrap();
                Z3_get_app_arg(ctx.z3_ctx, app, 0) == hidden
            })
            .unwrap()
            .unwrap();
            let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
            assert_eq!(Z3_solver_check(ctx.z3_ctx, original.z3_solver), expected);
            let q = QuerySolver::lowered(&ctx, 0, SMT_CONFIG.get().unwrap().backend, None);
            Z3_solver_assert(ctx.z3_ctx, q.z3_solver, mixed.z3_ast);
            assert_eq!(q.check_probe(SmtOperation::CheckSat, SourceLoc::unknown(), &[]).unwrap(), expected);
        }
    }
}
