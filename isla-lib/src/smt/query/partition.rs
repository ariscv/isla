//! 按低位进位、共享移位和有限域守卫分区，反证或提取候选输入。
//! 分区覆盖原式的所有模型，表只保留一致性，不能把表的模型当成原式见证。
mod carry;
mod tables;
use super::*;
use decl_kind::{AND, BADD, BMUL, BNUM, EQ, ITE, OR, ULEQ, ULT};
use z3_timeout::continue_probe;

pub(in crate::smt) enum Outcome<'ctx> {
    Unsat,
    Candidate(Vec<Ast<'ctx>>),
    Unknown,
}

#[cfg(test)]
thread_local! {
    pub(super) static TEST_GRID: Cell<(usize,usize)> = const { Cell::new((0,0)) };
}

pub(super) unsafe fn carry<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
    permit: QueryPermit<'static>,
) -> Result<Outcome<'ctx>, SmtError> {
    let Some(deadline) = z3_timeout::query_deadline() else { return Ok(Outcome::Unknown) };
    if !continue_probe()? || !root.rewrite_kind(AND) || sat::interrupted(Some(deadline.until)) {
        return Ok(Outcome::Unknown);
    }
    let Some(carry::Grid { all_boundaries_proven, rows, field, values }) = carry::prepare(ctx, fragment, root, info)?
    else {
        return Ok(Outcome::Unknown);
    };
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    #[cfg(test)]
    TEST_GRID.set((rows.len(), values.len()));
    let mut cells = Vec::new();
    for row in rows {
        for &v in &values {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            let Some(cell) = row.substitute_many(&[field], &[v]) else { return Ok(Outcome::Unknown) };
            let guard = owned(field).mk_eq(&owned(v));
            let steps =
                [c"propagate-values", c"solve-eqs", c"simplify", c"propagate-values", c"solve-eqs", c"simplify"];
            let Some(formula) = guard_cut::apply_steps(ctx, fragment, &[cell.z3_ast, guard.z3_ast], None, steps)?
            else {
                return Ok(Outcome::Unknown);
            };
            let Some(graph) = guard_cut::graph(z3, formula.z3_ast)? else { return Ok(Outcome::Unknown) };
            let reads = graph.iter().filter(|n| n.kind == decl_kind::SELECT).count();
            let choices = graph.iter().filter(|n| n.kind == ITE).count();
            cells.push(((reads, choices), formula));
        }
    }
    // 先完成整个网格，避免新鲜表影响后续子格的化简。排序仍用原格代价。
    if all_boundaries_proven {
        for ((reads, _), formula) in &mut cells {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if *reads > 0 {
                let Some(relaxed) = tables::relax(ctx, fragment, formula, info)? else {
                    return Ok(Outcome::Unknown);
                };
                *formula = relaxed;
            }
        }
    }
    cells.sort_by_key(|(cost, _)| std::cmp::Reverse(*cost));
    #[cfg(test)]
    eprintln!("网格 {:?} 耗时 {:?}", cells.iter().map(|c| c.0).collect::<Vec<_>>(), deadline.started.elapsed());
    let cells: Vec<_> = cells.into_iter().map(|(_, cell)| cell).collect();
    let result = bitwuzla::refute_grid(ctx, &cells, deadline.until, info, permit);
    if !continue_probe()? || Instant::now() >= deadline.until {
        return Ok(Outcome::Unknown);
    }
    Ok(result)
}

pub(super) unsafe fn solve<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
    budget: &z3_timeout::ProbeBudget,
) -> Result<Outcome<'ctx>, SmtError> {
    if !continue_probe()? || !root.rewrite_kind(AND) {
        return Ok(Outcome::Unknown);
    }
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let Some(nodes) = guard_cut::graph(z3, root.z3_ast)? else { return Ok(Outcome::Unknown) };
    // 局部合取只用于枚举控制量。排除依赖数组读和符号比较的项，
    // 使枚举不必先展开由这些控制量决定的整个计算。
    let mut local = vec![false; nodes.len()];
    let mut divisors = vec![0usize; nodes.len()];
    let mut shifts = vec![false; nodes.len()];
    let mut pivot = None;
    for (i, node) in nodes.iter().enumerate() {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let mut simple = !node.comparison && node.kind != decl_kind::SELECT;
        let mut shifted = matches!(node.kind, decl_kind::BSHL | decl_kind::BLSHR | decl_kind::BASHR);
        for &arg in &node.args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            simple &= local[arg];
            shifted |= shifts[arg];
        }
        shifts[i] = shifted;
        local[i] = simple;
        if matches!(node.kind, decl_kind::BSREM | decl_kind::BSREM_I | decl_kind::BUREM | decl_kind::BUREM_I) {
            let d = node.args[1];
            if local[d] && shifts[d] {
                let uses = &mut divisors[d];
                *uses += 1;
                if *uses > 1 && pivot.is_none_or(|(_, count)| *uses > count) {
                    pivot = Some((d, *uses));
                }
            }
        }
    }
    let Some((d, _)) = pivot else {
        return prove_cases(solver, fragment, root, &nodes, false, info);
    };
    // 选择复用次数最多的除数。只阻塞已经整组反证的取值，不预设枚举上限。
    let enumeration = QuerySolver::lowered(ctx, fragment.ackermann_pairs, Z3Backend::Bitwuzla, solver.seed.value());
    for &i in &nodes.last().unwrap().args {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        if local[i] {
            Z3_solver_assert(z3, enumeration.z3_solver, nodes[i].term);
        }
    }
    // 把除数、其拼接分量和内部移位量作为同一组取值枚举。显式命名确保
    // 即使局部前提没有引用某个输入，也能直接从求解模型读出整组值。
    let mut selected = vec![false; nodes.len()];
    let mut below = vec![false; nodes.len()];
    selected[d] = true;
    below[d] = true;
    let mut controls = Vec::new();
    for (i, node) in nodes.iter().enumerate().rev() {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        if !below[i] {
            continue;
        }
        for &child in &node.args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            below[child] = true;
            if selected[i] && (node.kind == decl_kind::CONCAT || (node.kind == ITE && child == node.args[0])) {
                selected[child] = true;
            }
        }
        if matches!(node.kind, decl_kind::BSHL | decl_kind::BLSHR | decl_kind::BASHR) {
            selected[node.args[1]] = true;
        }
        if selected[i] && !matches!(node.kind, BNUM | decl_kind::TRUE | decl_kind::FALSE) {
            let term = owned(node.term);
            let name = owned(fragment.fresh_const(z3, Z3_get_sort(z3, node.term))?);
            Z3_solver_assert(z3, enumeration.z3_solver, name.mk_eq(&term).z3_ast);
            controls.push((term, name));
        }
    }
    let mut first_group = true;
    loop {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        match enumeration.check_probe(SmtOperation::CheckSat, info, &[])? {
            Z3_L_FALSE => return Ok(if continue_probe()? { Outcome::Unsat } else { Outcome::Unknown }),
            Z3_L_UNDEF => return Ok(Outcome::Unknown),
            Z3_L_TRUE => (),
            _ => unreachable!(),
        }
        // 同一组的所有守卫分支共用一个局部截止时间。下一组仅使用当时剩余时间的一半。
        if !first_group && !budget.next_group(Instant::now())? {
            return Ok(Outcome::Unknown);
        }
        first_group = false;
        let mut bindings = Vec::new();
        let mut guard = Ast::mk_bool(ctx, true);
        for (term, name) in &controls {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, name.z3_ast));
            let value = Z3_model_get_const_interp(z3, enumeration.model(), decl);
            assert!(!value.is_null(), "局部控制量缺少求解模型解释");
            let value = owned(value);
            guard = guard.mk_and(&term.mk_eq(&value));
            bindings.push((term.clone(), value));
        }
        let body = root.substitute_bindings(&bindings);
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let branch = body.ok_or(SmtError::ProgramStopped)?;
        // 同时代入可能消去限制控制量的前提，必须把原等式保留在分支中。
        let mut formula = branch.mk_and(&guard);
        let simplified = formula.simplify_native();
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        if !simplified {
            return Err(SmtError::ProgramStopped);
        }
        let Some(graph) = guard_cut::graph(z3, formula.z3_ast)? else { return Ok(Outcome::Unknown) };
        match prove_cases(solver, fragment, &formula, &graph, true, info)? {
            Outcome::Unsat => Z3_solver_assert(z3, enumeration.z3_solver, guard.mk_not().z3_ast),
            result => return Ok(result),
        }
    }
}

// 只有高位相等时才使用表中的低位比较。
fn compare_high<'ctx>(left: &Ast<'ctx>, right: &Ast<'ctx>, width: u32, common: u32, low: Ast<'ctx>) -> Ast<'ctx> {
    if common == width {
        return low;
    }
    let a = left.extract(width - 1, common);
    let b = right.extract(width - 1, common);
    a.mk_bvult(&b).mk_or(&a.mk_eq(&b).mk_and(&low))
}

unsafe fn rebuild<'ctx>(
    ctx: &'ctx Context,
    node: &guard_cut::Node,
    graph: &[guard_cut::Node],
    rewritten: &[Ast<'ctx>],
    args: &mut Vec<Z3_ast>,
) -> Result<Option<Ast<'ctx>>, SmtError> {
    args.clear();
    let mut changed = false;
    for &child in &node.args {
        if !continue_probe()? {
            return Ok(None);
        }
        let term = rewritten[child].z3_ast;
        changed |= term != graph[child].term;
        args.push(term);
    }
    let term = if changed {
        Z3_update_term(ctx.z3_ctx, node.term, args.len().try_into().unwrap(), args.as_ptr())
    } else {
        node.term
    };
    Ok(Some(witness_shadow::owned_ast(ctx, term)))
}

unsafe fn prove_cases<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    nodes: &[guard_cut::Node],
    specialized: bool,
    info: SourceLoc,
) -> Result<Outcome<'ctx>, SmtError> {
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let mut domains = ahash::AHashMap::new();
    // 代入后合取可能折叠为单项，只有顶层合取的子项才是无条件前提。
    let clauses = if root.rewrite_kind(AND) { nodes.last().unwrap().args.as_slice() } else { &[] };
    'clauses: for &index in clauses {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let clause = &nodes[index];
        if clause.kind != OR || clause.args.len() < 2 {
            continue;
        }
        let first = &nodes[clause.args[0]];
        for &arm in &clause.args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            let atom = &nodes[arm];
            if atom.kind != EQ || nodes[atom.args[1]].kind != BNUM || atom.args[0] != first.args[0] {
                continue 'clauses;
            }
        }
        for &arm in &clause.args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            domains.insert(arm, index);
        }
    }
    if !specialized && domains.is_empty() {
        return Ok(Outcome::Unknown);
    }
    let mut uses = vec![0usize; nodes.len()];
    for node in nodes {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        for &arg in &node.args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            uses[arg] += 1;
        }
    }
    let mut best: Option<(usize, usize, usize, usize)> = None;
    for node in nodes {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        if node.kind == ITE {
            let guard = &nodes[node.args[0]];
            if guard.kind == OR && guard.args.len() == 2 {
                for side in [0, 1] {
                    if let Some(&domain) = domains.get(&guard.args[side]) {
                        let choice = guard.args[side];
                        let peer = guard.args[1 - side];
                        let score = uses[choice] + uses[peer];
                        if best.is_none_or(|(previous, ..)| score >= previous) {
                            best = Some((score, domain, choice, peer));
                        }
                    }
                }
            }
        }
    }
    let cases = if let Some((_, domain, choice, peer)) = best {
        let mut cases = vec![(Some(choice), None), (None, Some((peer, true)))];
        for &arm in &nodes[domain].args {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if arm != choice {
                cases.push((Some(arm), Some((peer, false))));
            }
        }
        if specialized {
            // 已知控制量时先查同时固定位域和另一守卫的分支，便于补全见证。
            cases.rotate_left(2);
        }
        cases
    } else if specialized {
        vec![(None, None)]
    } else {
        return Ok(Outcome::Unknown);
    };
    for (case, condition) in cases {
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let mut branch = if let Some(arm) = case {
            let field = nodes[nodes[arm].args[0]].term;
            let value = nodes[nodes[arm].args[1]].term;
            let replaced = root.substitute_many(&[field], &[value]);
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            let mut branch = replaced.ok_or(SmtError::ProgramStopped)?;
            let simplified = branch.simplify_native();
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if !simplified {
                return Err(SmtError::ProgramStopped);
            }
            branch.mk_and(&owned(nodes[arm].term))
        } else {
            root.clone()
        };
        if let Some((peer, positive)) = condition {
            let peer = owned(nodes[peer].term);
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            let truth = Ast::mk_bool(ctx, positive);
            let replaced = branch.substitute_many(&[peer.z3_ast], &[truth.z3_ast]);
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            branch = replaced.ok_or(SmtError::ProgramStopped)?.mk_and(&peer.mk_eq(&truth));
        }
        let Some(graph) = guard_cut::graph(z3, branch.z3_ast)? else { return Ok(Outcome::Unknown) };
        let mut dependent = vec![false; graph.len()];
        let mut heights = vec![0usize; graph.len()];
        let mut counts = vec![0usize; graph.len()];
        for (index, node) in graph.iter().enumerate() {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            dependent[index] = node.kind == decl_kind::SELECT || matches!(node.kind, ULEQ | ULT);
            for &arg in &node.args {
                if !continue_probe()? {
                    return Ok(Outcome::Unknown);
                }
                dependent[index] |= dependent[arg];
                heights[index] = heights[index].max(heights[arg] + 1);
                if matches!(node.kind, ULEQ | ULT) {
                    counts[arg] += 1;
                }
            }
        }
        // 先确定哪些边界可用，再按对齐位数选公共低位宽度。先取低位再化简，
        // 可让被截断的同一边界在不同位宽下得到相同的表项。
        let mut widths = ahash::AHashMap::<u32, u32>::new();
        let mut aligned = vec![0; graph.len()];
        for (i, node) in graph.iter().enumerate() {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if !dependent[i] && counts[i] > 1 && matches!(node.kind, BADD | BMUL) {
                let width = rewrite::bitvector_width(z3, node.term);
                let bits = bitwuzla::alignment(ctx, node.term);
                if bits > 0 && bits < width {
                    aligned[i] = bits;
                    let common = widths.entry(bits).or_insert(width);
                    *common = (*common).min(width);
                }
            }
        }
        let mut columns = ahash::AHashMap::<u32, ahash::AHashMap<Z3_ast, u32>>::new();
        let mut indices = vec![0; graph.len()];
        // 保活化简后作为列键的 AST。
        let mut projections = Vec::new();
        for (i, &bits) in aligned.iter().enumerate() {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if bits == 0 {
                continue;
            }
            let mut low = owned(graph[i].term).extract(widths[&bits] - 1, 0);
            let ok = low.simplify_native();
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if !ok {
                return Err(SmtError::ProgramStopped);
            }
            let group = columns.entry(bits).or_default();
            let next = group.len().try_into().unwrap();
            indices[i] = *group.entry(low.z3_ast).or_insert(next);
            projections.push(low);
        }
        let mut abstracted = vec![false; graph.len()];
        let mut tables = ahash::AHashMap::new();
        let mut rewritten: Vec<Ast<'ctx>> = Vec::with_capacity(graph.len());
        let mut args = Vec::new();
        for node in &graph {
            if !continue_probe()? {
                return Ok(Outcome::Unknown);
            }
            if node.comparison {
                let [left, right] = [node.args[0], node.args[1]];
                let side = usize::from(aligned[left] == 0 || (aligned[right] != 0 && heights[right] < heights[left]));
                let bound = node.args[side];
                let bits = aligned[bound];
                if bits != 0 {
                    abstracted[bound] = true;
                    let width = rewrite::bitvector_width(z3, graph[bound].term);
                    let common = widths[&bits];
                    let varying = &rewritten[node.args[1 - side]];
                    let low = varying.extract(common - 1, 0);
                    // 对齐边界 b 的一列表示 b ≤ x。反方向 x ≤ b 等价于
                    // x 为零或 b ≤ x-1 不成立。零须单独处理，以免减法回绕。
                    // a < b 先按 b ≤ a 查表，再取反。高位比较仍使用原操作数顺序。
                    let strict = node.kind == ULT;
                    let reversed = (side == 1) ^ strict;
                    let key = if !reversed {
                        low.extract(common - 1, bits)
                    } else {
                        low.mk_bvsub(&Ast::mk_bv_u64(ctx, common, 1)).extract(common - 1, bits)
                    };
                    let table = match tables.entry(bits) {
                        std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            let range = Sort::bitvec(ctx, columns[&bits].len().try_into().unwrap());
                            let sort = Z3_mk_array_sort(z3, Z3_get_sort(z3, key.z3_ast), range.z3_sort);
                            entry.insert(owned(fragment.fresh_const(z3, sort)?))
                        }
                    };
                    let bit = indices[bound];
                    let mut value = table.mk_select(&key).extract(bit, bit).mk_eq(&Ast::mk_bv_u64(ctx, 1, 1));
                    if reversed {
                        value = low.mk_eq(&Ast::mk_bv_u64(ctx, common, 0)).mk_or(&value.mk_not());
                    }
                    if strict {
                        value = value.mk_not();
                    }
                    rewritten.push(compare_high(&rewritten[left], &rewritten[right], width, common, value));
                    continue;
                }
            }
            let Some(term) = rebuild(ctx, node, &graph, &rewritten, &mut args)? else {
                return Ok(Outcome::Unknown);
            };
            rewritten.push(term);
        }
        if tables.is_empty() && !specialized {
            return Ok(Outcome::Unknown);
        }
        let Some(formula) = guard_cut::preprocess(ctx, fragment, &[rewritten.last().unwrap().z3_ast])? else {
            return Ok(Outcome::Unknown);
        };
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let probe = QuerySolver::lowered(ctx, fragment.ackermann_pairs, Z3Backend::Bitwuzla, solver.seed.value());
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        Z3_solver_assert(z3, probe.z3_solver, formula.z3_ast);
        if !continue_probe()? {
            return Ok(Outcome::Unknown);
        }
        let answer = probe.check_probe(SmtOperation::CheckSat, info, &[])?;
        if answer == Z3_L_TRUE && specialized {
            let mut locks = Vec::new();
            // 表中没有约束边界的实际大小。仅固定其依赖之外的标量，
            // 由带原始比较和数组的完整试片求出剩余输入。
            for (i, node) in graph.iter().enumerate().rev() {
                if !continue_probe()? {
                    return Ok(Outcome::Unknown);
                }
                if abstracted[i] {
                    for &child in &node.args {
                        if !continue_probe()? {
                            return Ok(Outcome::Unknown);
                        }
                        abstracted[child] = true;
                    }
                } else if node.kind == decl_kind::UNINTERPRETED
                    && node.args.is_empty()
                    && rewrite::sort_kind_raw(z3, Z3_get_sort(z3, node.term)) == SortKind::BV as u32
                {
                    let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, node.term));
                    let value = Z3_model_get_const_interp(z3, probe.model(), decl);
                    if !value.is_null() {
                        locks.push(owned(node.term).mk_eq(&owned(value)));
                    }
                }
            }
            if !locks.is_empty() && continue_probe()? {
                return Ok(Outcome::Candidate(locks));
            }
        }
        if answer != Z3_L_FALSE {
            return Ok(Outcome::Unknown);
        }
    }
    Ok(if continue_probe()? { Outcome::Unsat } else { Outcome::Unknown })
}
