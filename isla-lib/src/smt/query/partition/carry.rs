//! 由局部前提证明边界等式，再按低位进位和显式有限域覆盖原式。
use super::*;
use ahash::{AHashMap, AHashSet};
use decl_kind::{BASHR, BLSHR, BSHL, NOT, UNINTERPRETED};

type Bindings<'ctx> = Vec<(Ast<'ctx>, Ast<'ctx>)>;

pub(super) unsafe fn certificate(ctx: &Context) -> QuerySolver<'_> {
    let mut query = QuerySolver::lowered(ctx, 0, Z3Backend::Bitwuzla, None);
    query.lowering.as_mut().unwrap().bitwuzla_abstraction = false;
    query
}

// 求解模型只能推翻猜测。每次删去反例违反的等式后，必须重新反证剩下的整组。
unsafe fn prove<'ctx>(
    query: &QuerySolver<'ctx>,
    bindings: &mut Bindings<'ctx>,
    info: SourceLoc,
) -> Result<bool, SmtError> {
    let ctx = query.ctx;
    while !bindings.is_empty() && continue_probe()? {
        let equal: Vec<_> = bindings.iter().map(|(x, y)| x.mk_eq(y)).collect();
        let terms: Vec<_> = equal.iter().map(|eq| eq.z3_ast).collect();
        let wrong = witness_shadow::owned_ast(ctx, sat::conjunction(ctx.z3_ctx, &terms)).mk_not();
        match query.check_probe(SmtOperation::CheckSatAssuming, info, &[wrong.z3_ast])? {
            Z3_L_FALSE => return continue_probe(),
            Z3_L_TRUE => {
                let mut valid = witness_shadow::verify_model_formulas(ctx, query.model(), &equal).into_iter();
                if let Some(error) = z3_timeout::verification_error() {
                    return Err(error);
                }
                let size = bindings.len();
                bindings.retain(|_| valid.next().unwrap());
                if bindings.len() == size {
                    return Ok(false);
                }
            }
            Z3_L_UNDEF => return Ok(false),
            _ => unreachable!(),
        }
    }
    Ok(false)
}

pub(super) struct Grid<'ctx> {
    pub(super) all_boundaries_proven: bool,
    pub(super) rows: Vec<Ast<'ctx>>,
    pub(super) field: Z3_ast,
    pub(super) values: Vec<Z3_ast>,
}

// field 和 values 都是 root 中的项，由外层调用保活。
pub(super) unsafe fn prepare<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
) -> Result<Option<Grid<'ctx>>, SmtError> {
    let grid = prepare_group(ctx, fragment, root, info, None, None)?;
    // 代入和化简中止时也要区分试探取消与整场停止。
    Ok(if continue_probe()? { grid } else { None })
}

// 只有取样时加数消失或最低位未固定时才扩展。每个维度至多展开一次。
unsafe fn prepare_group<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    root: &Ast<'ctx>,
    info: SourceLoc,
    parity: Option<u64>,
    sample: Option<&Ast<'ctx>>,
) -> Result<Option<Grid<'ctx>>, SmtError> {
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let Some(nodes) = guard_cut::graph(z3, root.z3_ast)? else { return Ok(None) };
    let clauses = &nodes.last().unwrap().args;
    // 同一父节点的多次引用只计一次。先排除包含数组、布尔输入或未解释函数的支撑集。
    let mut uses = vec![0usize; nodes.len()];
    let mut parent = vec![None; nodes.len()];
    let mut pure = vec![false; nodes.len()];
    let mut ground = vec![false; nodes.len()];
    for (i, n) in nodes.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        pure[i] = if n.kind == UNINTERPRETED {
            n.args.is_empty() && owned(n.term).bv_width().is_some()
        } else {
            n.args.iter().all(|&j| pure[j])
        };
        ground[i] = n.kind != UNINTERPRETED && n.args.iter().all(|&j| ground[j]);
        for &j in &n.args {
            if parent[j].replace(i) != Some(i) {
                uses[j] += 1;
            }
        }
    }
    let mut domain: Option<(usize, Z3_ast, Vec<Z3_ast>, Z3_ast)> = None;
    let mut support = Vec::new();
    let mut size = 0;
    let indices: AHashMap<_, _> = nodes.iter().enumerate().map(|(i, n)| (n.term, i)).collect();
    'clause: for &i in clauses {
        if !continue_probe()? {
            return Ok(None);
        }
        if nodes[i].kind == NOT && pure[i] {
            let used = guard_cut::reachable(&nodes, std::iter::once(i))?;
            let count = nodes.iter().enumerate().filter(|(j, n)| used[*j] && n.kind == UNINTERPRETED).count();
            if count > size {
                size = count;
                support = used;
            }
        }
        if nodes[i].kind != OR {
            continue;
        }
        let arms = flatten_connective(z3, &[nodes[i].term], OR).ok_or(SmtError::ProgramStopped)?;
        let mut field = None;
        let mut score = 0usize;
        let mut values = Vec::new();
        for arm in arms {
            let j = indices[&arm];
            if nodes[j].kind != EQ {
                continue 'clause;
            }
            let Some((x, v, _)) = arithmetic::bitvector_constant_operand(z3, rewrite::ast_as_app_unchecked(z3, arm))
            else {
                continue 'clause;
            };
            if field.replace(x).is_some_and(|prev| prev != x) {
                continue 'clause;
            }
            values.push(v);
            score += uses[j];
        }
        if values.len() > 1 && domain.as_ref().is_none_or(|(prev, _, old, _)| score * old.len() > prev * values.len()) {
            domain = Some((score, field.unwrap(), values, nodes[i].term));
        }
    }
    let Some((_, field, values, clause)) = domain else { return Ok(None) };
    if support.is_empty() {
        return Ok(None);
    }
    let local = guard_cut::supported(&nodes, support, UNINTERPRETED)?;
    let Some(base) = (0..nodes.len()).rev().filter(|&i| local[i] && nodes[i].kind == BADD).max_by_key(|&i| uses[i])
    else {
        return Ok(None);
    };
    let a = owned(nodes[base].term);
    let width = a.bv_width().unwrap();
    let fresh = |w| fragment.fresh_const(z3, Sort::bitvec(ctx, w).z3_sort).map(owned);
    let name = fresh(width)?;
    let definition = name.mk_eq(&a);
    let inside = guard_cut::reachable(&nodes, std::iter::once(base))?;
    let mut boundary = vec![false; nodes.len()];
    let mut constants = vec![false; nodes.len()];
    for (i, n) in nodes.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        if !local[i] {
            for &child in &n.args {
                if local[child] && !ground[child] {
                    boundary[child] = true;
                }
            }
        } else if matches!(n.kind, BASHR | BLSHR | BSHL) && !ground[n.args[1]] {
            constants[n.args[1]] = true;
        }
    }
    let query = certificate(ctx);
    let mut outer = Vec::new();
    let mut premises = Vec::new();
    for &i in clauses {
        if local[i] {
            Z3_solver_assert(z3, query.z3_solver, nodes[i].term);
            premises.push(nodes[i].term);
        } else {
            outer.push(nodes[i].term);
        }
    }
    let guard = parity.map(|value| a.extract(0, 0).mk_eq(&Ast::mk_bv_u64(ctx, 1, value)));
    if let Some(g) = &guard {
        Z3_solver_assert(z3, query.z3_solver, g.z3_ast);
        premises.push(g.z3_ast);
    }
    // 换样条件只传给本次检查，不加入局部前提或后续反证。
    let status = match sample {
        Some(changed) => query.check_probe(SmtOperation::CheckSatAssuming, info, &[changed.z3_ast])?,
        None => query.check_probe(SmtOperation::CheckSat, info, &[])?,
    };
    if status != Z3_L_TRUE || !continue_probe()? {
        return Ok(None);
    }
    let model = query.model();
    let bit = a.extract(0, 0);

    let mut known = Vec::new();
    let mut bindings = Vec::new();
    let mut inputs = AHashSet::new();
    for (i, n) in nodes.iter().enumerate() {
        if !continue_probe()? {
            return Ok(None);
        }
        if boundary[i] && Z3_get_sort_kind(z3, Z3_get_sort(z3, n.term)) == SortKind::Bool {
            constants[i] = true;
        }
        if local[i] && n.kind == UNINTERPRETED {
            let x = owned(n.term);
            if inside[i] && x.bv_width() == Some(width) {
                inputs.insert(n.term);
            } else {
                let Some(v) =
                    z3_timeout::verify_model_eval(z3, model, n.term, z3_timeout::ModelEvalMode::RequireValue)?
                else {
                    return Ok(None);
                };
                bindings.push((x, owned(v)));
            }
        }
    }
    for term in std::iter::once(bit.z3_ast)
        .chain(nodes.iter().enumerate().filter(|(i, n)| constants[*i] && n.term != bit.z3_ast).map(|(_, n)| n.term))
    {
        if !continue_probe()? {
            return Ok(None);
        }
        let Some(v) = z3_timeout::verify_model_eval(z3, model, term, z3_timeout::ModelEvalMode::RequireValue)? else {
            return Ok(None);
        };
        known.push((owned(term), owned(v)));
    }
    // 仅把求解模型用于猜测。选择一个同宽加数 x，反解 x = A - sum[x := 0]。
    // 如果 x 重复出现或选择器并非常量，后续联合反证会筛掉无效等式。
    let Some(mut sum) = a.substitute_bindings(&bindings) else { return Ok(None) };
    if !sum.simplify_native() || !continue_probe()? {
        return Ok(None);
    }
    if sample.is_none() && !inputs.is_empty() && sum.rewrite_kind(BNUM) {
        let zero = Ast::mk_bv_u64(ctx, width, 0);
        let mut zeroed = Vec::with_capacity(inputs.len());
        for &input in &inputs {
            if !continue_probe()? {
                return Ok(None);
            }
            zeroed.push((owned(input), zero.clone()));
        }
        let Some(reference) = a.substitute_bindings(&zeroed) else { return Ok(None) };
        let changed = a.mk_eq(&reference).mk_not();
        return prepare_group(ctx, fragment, root, info, parity, Some(&changed));
    }
    let x = if inputs.contains(&sum.z3_ast) {
        sum.clone()
    } else if sum.rewrite_kind(BADD) {
        let Some(x) = sum.rewrite_args().into_iter().find(|x| inputs.contains(&x.z3_ast)) else {
            return Ok(None);
        };
        x
    } else {
        return Ok(None);
    };
    let Some(rest) = sum.substitute_bindings(&[(x.clone(), Ast::mk_bv_u64(ctx, width, 0))]) else {
        return Ok(None);
    };
    bindings.push((x, name.mk_bvsub(&rest)));
    Z3_solver_assert(z3, query.z3_solver, definition.z3_ast);
    let proven = prove(&query, &mut known, info)?;
    let Some((_, odd)) = known.iter().find(|(x, _)| x.z3_ast == bit.z3_ast) else {
        // 最低位猜测可能是最后一个被反例剔除的等式，此时 prove 也返回 false。
        if parity.is_some() || !continue_probe()? {
            return Ok(None);
        }
        let Some(mut even) = prepare_group(ctx, fragment, root, info, Some(0), sample)? else { return Ok(None) };
        let Some(odd) = prepare_group(ctx, fragment, root, info, Some(1), sample)? else { return Ok(None) };
        assert_eq!(even.field, odd.field);
        assert_eq!(even.values, odd.values);
        even.rows.extend(odd.rows);
        return Ok(Some(even));
    };
    if !proven {
        return Ok(None);
    }
    let mut replacements = Vec::new();
    for (i, n) in nodes.iter().enumerate() {
        if !boundary[i] {
            continue;
        }
        if !continue_probe()? {
            return Ok(None);
        }
        let term = owned(n.term);
        let Some(mut rhs) = term.substitute_bindings(&known).and_then(|e| e.substitute_bindings(&bindings)) else {
            return Ok(None);
        };
        if !rhs.simplify_native() {
            return Ok(None);
        }
        replacements.push((term, rhs));
    }
    let proposed = replacements.len();
    if !prove(&query, &mut replacements, info)? {
        return Ok(None);
    }
    // 奇偶两组都必须证明全部边界，才能合并行并允许双表放宽。
    let all_boundaries_proven = replacements.len() == proposed;
    if parity.is_some() && !all_boundaries_proven {
        return Ok(None);
    }
    // 若有未证的边界，原输入仍可能流出。保留前提及定义，避免丢失它与基项的关系。
    let Some(mut body) = owned(sat::conjunction(z3, &outer)).substitute_bindings(&replacements) else {
        return Ok(None);
    };
    if !all_boundaries_proven {
        body = body.mk_and(&owned(sat::conjunction(z3, &premises))).mk_and(&definition);
    }
    #[cfg(test)]
    eprintln!(
        "支撑 {size} 前提 {} 边界 {}/{} 常量 {} 耗时 {:?}",
        premises.len(),
        replacements.len(),
        proposed,
        known.len(),
        z3_timeout::query_deadline().unwrap().started.elapsed()
    );
    let local_query = parity.map(|_| query);
    let Some(rows) = split(ctx, fragment, &name, odd, &replacements, &body, info, local_query.as_ref())? else {
        return Ok(None);
    };
    // 有限域来自无条件的顶层析取。用实际将代入的值再检查一次，防止遗漏嵌套析取臂。
    let cert = certificate(ctx);
    Z3_solver_assert(z3, cert.z3_solver, clause);
    for &value in &values {
        if !continue_probe()? {
            return Ok(None);
        }
        Z3_solver_assert(z3, cert.z3_solver, owned(field).mk_eq(&owned(value)).mk_not().z3_ast);
    }
    if cert.check_probe(SmtOperation::CheckSat, info, &[])? != Z3_L_FALSE || !continue_probe()? {
        return Ok(None);
    }
    Ok(Some(Grid { all_boundaries_proven, rows, field, values }))
}

// 只统计已证明的右侧共享子图。每个不同的偏移都贡献一个进位临界点。
unsafe fn split<'ctx>(
    ctx: &'ctx Context,
    fragment: &SatLoweringFragment<'_>,
    name: &Ast<'ctx>,
    odd: &Ast<'ctx>,
    replacements: &Bindings<'ctx>,
    body: &Ast<'ctx>,
    info: SourceLoc,
    local_query: Option<&QuerySolver<'ctx>>,
) -> Result<Option<Vec<Ast<'ctx>>>, SmtError> {
    let z3 = ctx.z3_ctx;
    let owned = |term| witness_shadow::owned_ast(ctx, term);
    let width = name.bv_width().unwrap();
    let mut pending: VecDeque<_> = replacements.iter().map(|(_, rhs)| rhs.z3_ast).collect();
    let mut seen = AHashSet::new();
    let mut counts = AHashMap::new();
    let mut best = (0, 0);
    let mut offsets = Vec::new();
    while let Some(term) = pending.pop_front() {
        if !continue_probe()? {
            return Ok(None);
        }
        if !seen.insert(term) {
            continue;
        }
        let (app, kind) = rewrite::application(z3, term).unwrap();
        let arity = Z3_get_app_num_args(z3, app);
        pending.extend((0..arity).map(|i| Z3_get_app_arg(z3, app, i)));
        if let Some((_, low, _)) = rewrite::extract_bitfield(z3, term) {
            if low > 0 {
                let count = counts.entry(low).or_insert(0usize);
                *count += 1;
                if *count > best.0 {
                    best = (*count, low);
                }
            }
        }
        if kind == BADD && arity == 2 {
            if let Some((b, d, _)) = arithmetic::bitvector_constant_operand(z3, app) {
                if b == name.z3_ast || matches!(rewrite::extract_bitfield(z3, b), Some((x, 0, _)) if x == name.z3_ast) {
                    let Some(delta) = rewrite::bitvector_numeral_u128(z3, d).and_then(|v| u64::try_from(v).ok()) else {
                        return Ok(None);
                    };
                    offsets.push((owned(term), delta));
                }
            }
        }
    }
    let k = best.1;
    let Some(limit) = 1u64.checked_shl(k) else { return Ok(None) };
    if k <= 1 || k >= width || offsets.is_empty() || offsets.iter().any(|(_, d)| *d >= limit) {
        return Ok(None);
    }
    let mut bounds = vec![0, limit];
    bounds.extend(offsets.iter().map(|(_, d)| limit - d));
    bounds.sort_unstable();
    bounds.dedup();
    let hi = owned(fragment.fresh_const(z3, Sort::bitvec(ctx, width - k).z3_sort)?);
    let lo = owned(fragment.fresh_const(z3, Sort::bitvec(ctx, k - 1).z3_sort)?);
    let parity = odd.get_numeral_u64().unwrap();
    let low = name.extract(k - 1, 0);
    let definitions = hi.mk_eq(&name.extract(width - 1, k)).mk_and(&lo.mk_eq(&name.extract(k - 1, 1)));
    let bv = |v| Ast::mk_bv_u64(ctx, k, v);
    let mut rows = Vec::new();
    let mut covered = Ast::mk_bool(ctx, false);
    let mut correct = Ast::mk_bool(ctx, true);
    for pair in bounds.windows(2) {
        if !continue_probe()? {
            return Ok(None);
        }
        let first = pair[0] + ((pair[0] ^ parity) & 1);
        if first >= pair[1] {
            continue;
        }
        let last = pair[1] - 1 - (((pair[1] - 1) ^ parity) & 1);
        let bits = if first == last { bv(first) } else { lo.mk_concat(odd) };
        let range = |x: &Ast<'ctx>| bv(first).mk_bvule(x).mk_and(&x.mk_bvule(&bv(last)));
        let condition = range(&low);
        covered = covered.mk_or(&condition);
        let mut piece = vec![(name.clone(), hi.mk_concat(&bits))];
        for (e, d) in &offsets {
            let carry = u64::from(first >= limit - d);
            let upper = hi.mk_bvadd(&Ast::mk_bv_u64(ctx, width - k, carry));
            let mut sum = upper.mk_concat(&bits.mk_bvadd(&bv(*d))).extract(e.bv_width().unwrap() - 1, 0);
            if !sum.simplify_native() {
                return Ok(None);
            }
            piece.push((e.clone(), sum));
        }
        let guard = range(&bits);
        let valid = piece.iter().fold(guard.clone(), |ok, (x, y)| ok.mk_and(&x.mk_eq(y)));
        correct = correct.mk_and(&condition.mk_not().mk_or(&valid));
        // 完整进位证书仍覆盖全部区间。只有局部前提和基项定义排除了整行，才跳过该行。
        if let Some(query) = local_query {
            if !continue_probe()? {
                return Ok(None);
            }
            match query.check_probe(SmtOperation::CheckSatAssuming, info, &[condition.z3_ast])? {
                Z3_L_FALSE => continue,
                Z3_L_TRUE => (),
                Z3_L_UNDEF => return Ok(None),
                _ => unreachable!(),
            }
        }
        let Some(row) = body.substitute_bindings(&piece) else { return Ok(None) };
        rows.push(guard.mk_and(&row));
    }
    // 高低位变量有唯一的定义。一次反证同时检查区间遗漏、范围和每个截断加法。
    let wrong = name.extract(0, 0).mk_eq(odd).mk_and(&definitions).mk_and(&covered.mk_and(&correct).mk_not());
    let cert = certificate(ctx);
    Z3_solver_assert(z3, cert.z3_solver, wrong.z3_ast);
    if rows.len() < 2 || cert.check_probe(SmtOperation::CheckSat, info, &[])? != Z3_L_FALSE || !continue_probe()? {
        return Ok(None);
    }
    Ok(Some(rows))
}
