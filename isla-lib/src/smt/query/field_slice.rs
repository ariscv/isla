//! 按输入的直接用途生成见证试片。相同的使用方式并不蕴含输入相等。
use super::*;

pub(super) unsafe fn equalities<'ctx>(
    ctx: &'ctx Context,
    terms: &[Z3_ast],
) -> Result<(Vec<Ast<'ctx>>, usize), SmtError> {
    let z3 = ctx.z3_ctx;
    let free = decl_kind::UNINTERPRETED;
    let mut pending = VecDeque::from(terms.to_vec());
    let mut visited = ahash::AHashSet::new();
    let mut uses = ahash::AHashMap::<_, Vec<_>>::new();
    let mut inputs = Vec::new();
    let mut comparisons = 0;
    while let Some(node) = pending.pop_front() {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if !visited.insert(node) {
            continue;
        }
        let (app, kind) = rewrite::application(z3, node).expect("整式降低只接受应用项");
        if kind == decl_kind::ULEQ
            && (0..2).all(|index| !rewrite::is_bitvector_numeral(z3, Z3_get_app_arg(z3, app, index)))
        {
            comparisons += 1;
        }
        let field = rewrite::extract_bitfield(z3, node).map(|(_, lo, hi)| (lo, hi));
        for i in 0..Z3_get_app_num_args(z3, app) {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let child = Z3_get_app_arg(z3, app, i);
            pending.push_back(child);
            let Some((input, op)) = rewrite::application(z3, child) else { continue };
            if op == free
                && Z3_get_app_num_args(z3, input) == 0
                && rewrite::sort_kind_raw(z3, Z3_get_sort(z3, child)) == SortKind::BV as u32
            {
                let users = uses.entry(child).or_default();
                if users.is_empty() {
                    inputs.push(child);
                }
                users.push((kind, field));
            }
        }
    }
    let mut equalities = Vec::new();
    if comparisons != 0 {
        let mut groups = ahash::AHashMap::new();
        for input in inputs {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let mut users = uses.remove(&input).unwrap();
            if !users.iter().any(|(_, field)| field.is_some()) {
                continue;
            }
            users.sort_unstable();
            // 二元比较的两侧可能必须取不同值。同一用途按首次出现顺序交替复用两个代表。
            let pair = groups.entry((Z3_get_sort(z3, input), users)).or_insert([None, None]);
            if let Some(first) = pair[0] {
                equalities.push(witness_shadow::owned_ast(ctx, Z3_mk_eq(z3, input, first)));
            } else {
                pair[0] = Some(input);
            }
            pair.swap(0, 1);
        }
    }
    Ok((equalities, comparisons))
}
