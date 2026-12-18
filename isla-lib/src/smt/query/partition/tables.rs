//! 每格独立建立两张表。给每列填入原谓词的真值即可扩展原格的任一求解模型。
//! 查表只要求同键同值，因此放宽格的可满足结果仍需回到完整原式验真。
use super::*;
use ahash::AHashMap;
use decl_kind::{BNOT, BOR, BXOR, CONCAT, EXTRACT};
use std::collections::hash_map::Entry;

#[cfg(test)]
mod tests;

fn simplified(mut term: Ast<'_>) -> Result<Option<Ast<'_>>, SmtError> {
    guard_cut::probe_rewrite(term.simplify_native().then_some(term))
}

pub(super) unsafe fn relax<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
) -> Result<Option<Ast<'ctx>>, SmtError> {
    let z3 = ctx.z3_ctx;
    let Some(graph) = guard_cut::graph(z3, root.z3_ast)? else { return Ok(None) };
    let at = |i: usize| witness_shadow::owned_ast(ctx, graph[i].term);
    let width = |i: usize| rewrite::bitvector_width(z3, graph[i].term);
    let one = Ast::mk_bv_u64(ctx, 1, 1);
    let mut counts = vec![0usize; graph.len()];
    let mut common = None;
    let mut masks = AHashMap::new();
    let mut patterns = AHashMap::new();
    let mut mask_width = None;
    let mut claims = Vec::new();
    let mut slices = AHashMap::new();

    'nodes: for (i, node) in graph.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        if node.kind == ULEQ {
            let left = node.args[0];
            if graph[left].kind == EXTRACT {
                counts[left] += 1;
                if counts[left] == 2 {
                    let w = width(left);
                    common = Some(common.map_or(w, |prev: u32| prev.min(w)));
                }
            }
            continue;
        }
        // ~(M | ~(X xor Y)) = 0。分片形式从掩码的首个异或操作数取得 X，
        // 逐片核对取反前的值。仅出现 X 的切片时，Y 的对应片为零。
        if node.kind != EQ || graph[node.args[0]].kind != BNOT || !rewrite::is_zero(z3, graph[node.args[1]].term) {
            continue;
        }
        let or = &graph[graph[node.args[0]].args[0]];
        let &[m, rhs] = or.args.as_slice() else { continue };
        if or.kind != BOR {
            continue;
        }
        let (x, pieces) = match graph[rhs].kind {
            CONCAT if graph[m].kind == BXOR => (graph[m].args[0], graph[rhs].args.as_slice()),
            BNOT => {
                let xor = &graph[graph[rhs].args[0]];
                if xor.kind != BXOR || xor.args.len() != 2 {
                    continue;
                }
                let x = if graph[m].kind == BXOR && xor.args.contains(&graph[m].args[0]) {
                    graph[m].args[0]
                } else {
                    xor.args[0]
                };
                (x, std::slice::from_ref(&rhs))
            }
            _ => continue,
        };
        let mut pos = width(x);
        let mut parts = Vec::with_capacity(pieces.len());
        for &piece in pieces {
            if !continue_probe()? {
                return Ok(None);
            }
            if graph[piece].kind != BNOT {
                continue 'nodes;
            }
            let u = graph[piece].args[0];
            let w = width(u);
            let slice = match slices.entry((x, pos, w)) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let Some(slice) = simplified(at(x).extract(pos - 1, pos - w))? else { return Ok(None) };
                    entry.insert(slice)
                }
            };
            pos -= w;
            let other = match graph[u].args.as_slice() {
                _ if graph[u].term == slice.z3_ast => None,
                &[a, b] if graph[u].kind == BXOR && graph[a].term == slice.z3_ast => Some(b),
                &[a, b] if graph[u].kind == BXOR && graph[b].term == slice.z3_ast => Some(a),
                _ => continue 'nodes,
            };
            parts.push((other, w));
        }
        assert_eq!(pos, 0);
        if mask_width.replace(width(x)).is_some_and(|w| w != width(x)) {
            return Ok(None);
        }
        // 整体异或的 X 不一定来自 M。同一列必须同时固定 M 和 X。
        let next = masks.len().try_into().unwrap();
        let column = *masks.entry((m, x)).or_insert_with(|| {
            claims.push(at(m).extract(0, 0).mk_eq(&one));
            next
        });
        patterns.insert(i, (column, parts));
    }

    let (Some(mw), Some(common)) = (mask_width, common) else { return Ok(None) };
    // 联合反证存在一列最低位不为一。没有证书时保留完整键。
    let terms: Vec<_> = claims.iter().map(|a| a.z3_ast).collect();
    let bad = witness_shadow::owned_ast(ctx, sat::conjunction(z3, &terms)).mk_not();
    let skip = u32::from(
        mw > 1
            && carry::certificate(ctx).check_probe(SmtOperation::CheckSatAssuming, info, &[bad.z3_ast])? == Z3_L_FALSE,
    );
    let mut columns = AHashMap::new();
    let mut projections = Vec::new();
    let mut indices = vec![0; graph.len()];
    for (i, &count) in counts.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        if count > 1 {
            let Some(low) = simplified(at(i).extract(common - 1, 0))? else { return Ok(None) };
            let next = columns.len().try_into().unwrap();
            indices[i] = *columns.entry(low.z3_ast).or_insert(next);
            projections.push(low);
        }
    }

    let table = |width, size: usize| {
        let domain = Sort::bitvec(ctx, width);
        let range = Sort::bitvec(ctx, size.try_into().unwrap());
        let sort = Z3_mk_array_sort(z3, domain.z3_sort, range.z3_sort);
        fragment.fresh_const(z3, sort).map(|a| witness_shadow::owned_ast(ctx, a))
    };
    let mask = table(mw - skip, masks.len())?;
    let comparison = table(common, columns.len())?;
    let mut keys = AHashMap::new();
    let mut lookup = |table: &Ast<'ctx>, raw: Ast<'ctx>, column| -> Result<_, SmtError> {
        // 缓存同时保活原键和化简结果，避免裸指针在下一次分配时被复用。
        let entry = match keys.entry(raw.z3_ast) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let Some(key) = simplified(raw.clone())? else { return Ok(None) };
                entry.insert((raw, key))
            }
        };
        Ok(Some(table.mk_select(&entry.1).extract(column, column).mk_eq(&one)))
    };
    // graph 已按依赖排序。键和高位都必须取自同一轮已改写的子项。
    let mut out: Vec<Ast<'ctx>> = Vec::with_capacity(graph.len());
    let mut args = Vec::new();
    for (i, node) in graph.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        let value = if let Some(&(column, ref parts)) = patterns.get(&i) {
            let mut full: Option<Ast<'ctx>> = None;
            for &(source, w) in parts {
                if !continue_probe()? {
                    return Ok(None);
                }
                let piece = match source {
                    Some(j) => out[j].clone(),
                    None => Ast::mk_bv_u64(ctx, w, 0),
                };
                full = Some(match full {
                    Some(prefix) => prefix.mk_concat(&piece),
                    None => piece,
                });
            }
            let key = full.unwrap().extract(mw - 1, skip);
            let Some(value) = lookup(&mask, key, column)? else { return Ok(None) };
            value
        } else if node.kind == ULEQ && counts[node.args[0]] > 1 {
            let [left, right] = [node.args[0], node.args[1]];
            let key = out[right].extract(common - 1, 0);
            let Some(low) = lookup(&comparison, key, indices[left])? else { return Ok(None) };
            compare_high(&out[left], &out[right], width(left), common, low)
        } else {
            let Some(term) = rebuild(ctx, node, &graph, &out, &mut args)? else { return Ok(None) };
            term
        };
        out.push(value);
    }
    simplified(out.pop().unwrap())
}
