use super::*;
use decl_kind::{AND, BADD, BMUL, BNUM, EQ, ITE, OR, ULEQ};
use z3_timeout::continue_probe;

pub(super) unsafe fn proves_unsat<'ctx, B: BV>(
    solver: &Solver<'ctx, B>,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
) -> Result<bool, SmtError> {
    let _budget = z3_timeout::ProbeBudget::half_remaining();
    if !continue_probe()? || !root.rewrite_kind(AND) {
        return Ok(false);
    }
    let ctx = solver.ctx;
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let Some(nodes) = guard_cut::graph(z3, root.z3_ast)? else { return Ok(false) };
    let mut domains = ahash::AHashMap::new();
    'clauses: for &index in &nodes.last().unwrap().args {
        if !continue_probe()? {
            return Ok(false);
        }
        let clause = &nodes[index];
        if clause.kind != OR || clause.args.len() < 2 {
            continue;
        }
        let first = &nodes[clause.args[0]];
        for &arm in &clause.args {
            if !continue_probe()? {
                return Ok(false);
            }
            let atom = &nodes[arm];
            if atom.kind != EQ || nodes[atom.args[1]].kind != BNUM || atom.args[0] != first.args[0] {
                continue 'clauses;
            }
        }
        for &arm in &clause.args {
            if !continue_probe()? {
                return Ok(false);
            }
            domains.insert(arm, index);
        }
    }
    if domains.is_empty() {
        return Ok(false);
    }
    let mut uses = vec![0usize; nodes.len()];
    for node in &nodes {
        if !continue_probe()? {
            return Ok(false);
        }
        for &arg in &node.args {
            if !continue_probe()? {
                return Ok(false);
            }
            uses[arg] += 1;
        }
    }
    let mut best: Option<(usize, usize, usize, usize)> = None;
    for node in &nodes {
        if !continue_probe()? {
            return Ok(false);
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
    let Some((_, domain, choice, peer)) = best else { return Ok(false) };
    let peer = owned(nodes[peer].term);
    let field = nodes[nodes[choice].args[0]].term;
    let arms = &nodes[domain].args;
    let cases = [Some(choice), None].into_iter().chain(arms.iter().copied().filter(|&arm| arm != choice).map(Some));
    for case in cases {
        if !continue_probe()? {
            return Ok(false);
        }
        let mut branch = if let Some(arm) = case {
            let value = nodes[nodes[arm].args[1]].term;
            let replaced = root.substitute_many(&[field], &[value]);
            if !continue_probe()? {
                return Ok(false);
            }
            let mut branch = replaced.ok_or(SmtError::ProgramStopped)?;
            let simplified = branch.simplify_native();
            if !continue_probe()? {
                return Ok(false);
            }
            if !simplified {
                return Err(SmtError::ProgramStopped);
            }
            branch.mk_and(&owned(nodes[arm].term))
        } else {
            root.clone()
        };
        if case != Some(choice) {
            if !continue_probe()? {
                return Ok(false);
            }
            let truth = Ast::mk_bool(ctx, case.is_none());
            let replaced = branch.substitute_many(&[peer.z3_ast], &[truth.z3_ast]);
            if !continue_probe()? {
                return Ok(false);
            }
            branch = replaced.ok_or(SmtError::ProgramStopped)?.mk_and(&peer.mk_eq(&truth));
        }
        let Some(graph) = guard_cut::graph(z3, branch.z3_ast)? else { return Ok(false) };
        let mut heights = vec![0usize; graph.len()];
        let mut counts = vec![0usize; graph.len()];
        for (index, node) in graph.iter().enumerate() {
            if !continue_probe()? {
                return Ok(false);
            }
            for &arg in &node.args {
                if !continue_probe()? {
                    return Ok(false);
                }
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
            if !continue_probe()? {
                return Ok(false);
            }
            if node.comparison {
                let side = usize::from(heights[node.args[1]] < heights[node.args[0]]);
                let bound = node.args[side];
                let varying = node.args[1 - side];
                if heights[bound] < heights[varying] && counts[bound] > 1 && matches!(graph[bound].kind, BADD | BMUL) {
                    let width = rewrite::bitvector_width(z3, graph[bound].term);
                    let bits = *alignment.entry(bound).or_insert_with(|| bitwuzla::alignment(ctx, graph[bound].term));
                    if !continue_probe()? {
                        return Ok(false);
                    }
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
            args.clear();
            let mut changed = false;
            for &child in &node.args {
                if !continue_probe()? {
                    return Ok(false);
                }
                let term = rewritten[child].z3_ast;
                changed |= term != graph[child].term;
                args.push(term);
            }
            let term = if changed {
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
        if !continue_probe()? {
            return Ok(false);
        }
        let probe = QuerySolver::lowered(ctx, fragment.ackermann_pairs, Z3Backend::Bitwuzla, solver.seed.value());
        if !continue_probe()? {
            return Ok(false);
        }
        Z3_solver_assert(z3, probe.z3_solver, formula.z3_ast);
        if !continue_probe()? || probe.check_probe(SmtOperation::CheckSat, info, &[])? != Z3_L_FALSE {
            return Ok(false);
        }
    }
    continue_probe()
}
