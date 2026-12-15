use super::*;
use decl_kind::{AND, BADD, BMUL, BNUM, EQ, ITE, OR, ULEQ};

pub(super) unsafe fn proves_unsat<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
) -> Result<bool, SmtError> {
    if bitwuzla::exact_done() || !root.rewrite_kind(AND) {
        return Ok(false);
    }
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let nodes = guard_cut::graph(z3, root.z3_ast)?;
    let mut domains = ahash::AHashMap::new();
    for &index in &nodes.last().unwrap().args {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let clause = &nodes[index];
        if clause.kind != OR || !(2..=8).contains(&clause.args.len()) {
            continue;
        }
        let first = &nodes[clause.args[0]];
        if clause.args.iter().all(|&arm| {
            let atom = &nodes[arm];
            atom.kind == EQ && nodes[atom.args[1]].kind == BNUM && atom.args[0] == first.args[0]
        }) {
            for &arm in &clause.args {
                domains.insert(arm, index);
            }
        }
    }
    if domains.is_empty() {
        return Ok(false);
    }
    let mut uses = vec![0usize; nodes.len()];
    let mut candidates = Vec::new();
    for node in &nodes {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        for &arg in &node.args {
            uses[arg] += 1;
        }
        if node.kind == ITE {
            let guard = &nodes[node.args[0]];
            if guard.kind == OR && guard.args.len() == 2 {
                for side in [0, 1] {
                    if let Some(&domain) = domains.get(&guard.args[side]) {
                        candidates.push((domain, guard.args[side], guard.args[1 - side]));
                    }
                }
            }
        }
    }
    let Some((domain, choice, peer)) = candidates.into_iter().max_by_key(|&(_, arm, other)| uses[arm] + uses[other])
    else {
        return Ok(false);
    };
    let until = z3_timeout::query_deadline().map(|deadline| {
        let now = Instant::now();
        now + deadline.until.saturating_duration_since(now) / 2
    });
    let peer = owned(nodes[peer].term);
    let field = nodes[nodes[choice].args[0]].term;
    let arms = &nodes[domain].args;
    let cases = [Some(choice), None].into_iter().chain(arms.iter().copied().filter(|&arm| arm != choice).map(Some));
    for case in cases {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if bitwuzla::exact_done() || until.is_some_and(|limit| Instant::now() >= limit) {
            return Ok(false);
        }
        let mut branch = root.clone();
        if let Some(arm) = case {
            let value = nodes[nodes[arm].args[1]].term;
            branch = root.substitute_many(&[field], &[value]).ok_or(SmtError::ProgramStopped)?;
            if !branch.simplify_native() {
                return Err(SmtError::ProgramStopped);
            }
            branch = branch.mk_and(&owned(nodes[arm].term));
        }
        if case != Some(choice) {
            let truth = Ast::mk_bool(ctx, case.is_none());
            branch = branch
                .substitute_many(&[peer.z3_ast], &[truth.z3_ast])
                .ok_or(SmtError::ProgramStopped)?
                .mk_and(&peer.mk_eq(&truth));
        }
        let graph = guard_cut::graph(z3, branch.z3_ast)?;
        let mut heights = vec![0usize; graph.len()];
        let mut counts = vec![0usize; graph.len()];
        for (index, node) in graph.iter().enumerate() {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            for &arg in &node.args {
                heights[index] = heights[index].max(heights[arg] + 1);
                if node.kind == ULEQ {
                    counts[arg] += 1;
                }
            }
        }
        let mut alignment = ahash::AHashMap::new();
        let mut tables = ahash::AHashMap::new();
        let mut rewritten: Vec<Ast<'ctx>> = Vec::with_capacity(graph.len());
        let mut args = Vec::new();
        for node in &graph {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if bitwuzla::exact_done() {
                return Ok(false);
            }
            if node.comparison {
                let side = usize::from(heights[node.args[1]] < heights[node.args[0]]);
                let bound = node.args[side];
                let varying = node.args[1 - side];
                if heights[bound] < heights[varying] && counts[bound] > 1 && matches!(graph[bound].kind, BADD | BMUL) {
                    let width = rewrite::bitvector_width(z3, graph[bound].term);
                    let bits = *alignment.entry(bound).or_insert_with(|| bitwuzla::alignment(ctx, graph[bound].term));
                    if bits > 0 && bits < width {
                        let key = bitwuzla::comparison_key(&rewritten[varying], width, bits, side);
                        let table = match tables.entry((bound, side)) {
                            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                            std::collections::hash_map::Entry::Vacant(entry) => {
                                let sort =
                                    Z3_mk_array_sort(z3, Z3_get_sort(z3, key.z3_ast), Z3_get_sort(z3, node.term));
                                entry.insert(owned(fragment.fresh_const(z3, sort)?))
                            }
                        };
                        rewritten.push(table.mk_select(&key));
                        continue;
                    }
                }
            }
            let term = if node.args.iter().any(|&child| rewritten[child].z3_ast != graph[child].term) {
                args.clear();
                args.extend(node.args.iter().map(|&child| rewritten[child].z3_ast));
                Z3_update_term(z3, node.term, args.len().try_into().unwrap(), args.as_ptr())
            } else {
                node.term
            };
            rewritten.push(owned(term));
        }
        if tables.is_empty() {
            return Ok(false);
        }
        let Some(formula) = guard_cut::preprocess(ctx, fragment, &[rewritten.last().unwrap().z3_ast])? else {
            return Ok(false);
        };
        let probe = QuerySolver::lowered(ctx, fragment.ackermann_pairs, Z3Backend::Bitwuzla, solver.seed.value());
        Z3_solver_assert(z3, probe.z3_solver, formula.z3_ast);
        if let Some(limit) = until {
            let remaining = limit.saturating_duration_since(Instant::now()).as_millis();
            if remaining == 0 {
                return Ok(false);
            }
            probe.set_timeout_ms(remaining.min(u128::from(u32::MAX)) as u32);
        }
        if probe.check_probe(SmtOperation::CheckSat, info, &[])? != Z3_L_FALSE {
            return Ok(false);
        }
    }
    Ok(true)
}
