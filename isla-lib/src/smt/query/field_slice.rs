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
        if matches!(kind, decl_kind::ULEQ | decl_kind::ULT)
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

/// 若一个位域取值能满足过半含候选的析取子句，优先尝试它。预处理仅用于
/// 挑选候选，不能用消去等式后的公式代替完整查询来恢复求解模型。
pub(super) unsafe fn shared_choice(root: &Ast<'_>) -> Result<Option<Z3_ast>, SmtError> {
    let z3 = root.ctx.z3_ctx;
    let mut counts = ahash::AHashMap::new();
    let mut clauses = 0;
    let mut best = None;
    let mut most = 0;
    for term in flatten_connective(z3, &[root.z3_ast], decl_kind::AND).ok_or(SmtError::ProgramStopped)? {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if !rewrite::application(z3, term).is_some_and(|(_, kind)| kind == decl_kind::OR) {
            continue;
        }
        let mut has_choice = false;
        for arm in flatten_connective(z3, &[term], decl_kind::OR).ok_or(SmtError::ProgramStopped)? {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let Some((app, decl_kind::EQ)) = rewrite::application(z3, arm) else { continue };
            let lhs = Z3_get_app_arg(z3, app, 0);
            let rhs = Z3_get_app_arg(z3, app, 1);
            let (field, value) = if rewrite::is_bitvector_numeral(z3, lhs) { (rhs, lhs) } else { (lhs, rhs) };
            let Some((input, ..)) = rewrite::extract_bitfield(z3, field) else { continue };
            if !rewrite::is_bitvector_numeral(z3, value)
                || !rewrite::application(z3, input).is_some_and(|(_, kind)| kind == decl_kind::UNINTERPRETED)
            {
                continue;
            }
            has_choice = true;
            let count = counts.entry(arm).or_insert(0usize);
            *count += 1;
            if *count > most {
                most = *count;
                best = Some(arm);
            }
        }
        clauses += usize::from(has_choice);
    }
    Ok(best.filter(|_| most > 1 && most > clauses / 2))
}
