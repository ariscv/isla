//! 从条件不相交断言排除严格夹逼的必要守卫。
use super::*;

const AND_MASK: u32 = DeclKind::BAND as u32;
const COMPLEMENT: u32 = DeclKind::BNOT as u32;
const ADD: u32 = DeclKind::BADD as u32;

impl Overlap {
    pub(super) unsafe fn guard_excluded(
        &self,
        context: &Context,
        aligned: &Ast<'_>,
        guarded_leaves: &mut Option<&[Z3_app]>,
    ) -> bool {
        let ctx = context.z3_ctx;
        let Some(leaves) = *guarded_leaves else { return false };
        let Some((not, NOT)) = application(ctx, aligned.z3_ast) else { return false };
        let guard = Z3_get_app_arg(ctx, not, 0);
        let Some((fact, EQ)) = application(ctx, guard) else { return false };
        if bitvector_constant_operand(ctx, fact).is_none() {
            return false;
        }
        let Some((middle, scale)) = scaled(ctx, self.middle) else { return false };
        let Some(middle) = selected_value(context, middle, fact) else { return false };
        *guarded_leaves = None;
        let width = bitvector_width(ctx, self.end);
        let mut expected_start = None;
        for &leaf in leaves {
            if stopping() {
                return false;
            }
            let Some((lhs, rhs)) = disjoint_comparisons(ctx, Z3_app_to_ast(ctx, leaf), fact, self.signed) else {
                continue;
            };
            for ((end, lower), (upper, start)) in [(lhs, rhs), (rhs, lhs)] {
                if stopping() {
                    return false;
                }
                if !mask_interval_contains(context, lower, upper, &middle, scale, self.signed, fact) {
                    continue;
                }
                if bitvector_width(ctx, start) != width || bitvector_width(ctx, end) != width {
                    continue;
                }
                if end != self.end {
                    let Some((sum, ADD)) = application(ctx, end) else { continue };
                    if Z3_get_app_num_args(ctx, sum) != 2 {
                        continue;
                    }
                    let lhs = Z3_get_app_arg(ctx, sum, 0);
                    let rhs = Z3_get_app_arg(ctx, sum, 1);
                    if ![(lhs, rhs), (rhs, lhs)]
                        .into_iter()
                        .any(|(base, step)| base == start && zero_base(ctx, step) == zero_base(ctx, self.step))
                    {
                        continue;
                    }
                }
                if zero_base(ctx, start) == self.start {
                    return true;
                }
                if expected_start.is_none() {
                    expected_start = simplified(context, self.start);
                }
                if let Some(expected) = &expected_start {
                    if simplified(context, start)
                        .is_some_and(|start| zero_base(ctx, start.z3_ast) == zero_base(ctx, expected.z3_ast))
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
}

unsafe fn simplified(context: &Context, term: Z3_ast) -> Option<Ast<'_>> {
    let mut value = owned_ast(context, term);
    (value.simplify_small() && !stopping()).then_some(value)
}

unsafe fn scaled(ctx: Z3_context, term: Z3_ast) -> Option<(Z3_ast, u32)> {
    let (app, op) = application(ctx, term)?;
    if op == DeclKind::BMUL as u32 && Z3_get_app_num_args(ctx, app) == 2 {
        let (operand, factor, _) = bitvector_constant_operand(ctx, app)?;
        Some((zero_base(ctx, operand), literal_power(ctx, factor)?))
    } else {
        Some((zero_base(ctx, term), 0))
    }
}

/// 只展开短布尔守卫。断言仍可能含大型数据分支，沿已确定的臂下降。
unsafe fn truth_under(ctx: Z3_context, term: Z3_ast, fact: Z3_app, remaining: &mut u8) -> Option<bool> {
    if *remaining == 0 || stopping() {
        return None;
    }
    *remaining -= 1;
    if let Some(value) = guard_value(ctx, term, fact, EQ) {
        return Some(value);
    }
    let (app, op) = application(ctx, term)?;
    let arg = |i| Z3_get_app_arg(ctx, app, i);
    match op {
        NOT => Some(!truth_under(ctx, arg(0), fact, remaining)?),
        ITE => {
            let condition = truth_under(ctx, arg(0), fact, remaining)?;
            truth_under(ctx, arg(if condition { 1 } else { 2 }), fact, remaining)
        }
        _ => match Z3_get_bool_value(ctx, term) {
            Z3_L_TRUE => Some(true),
            Z3_L_FALSE => Some(false),
            _ => None,
        },
    }
}

unsafe fn disjoint_comparisons(
    ctx: Z3_context,
    mut term: Z3_ast,
    fact: Z3_app,
    signed: bool,
) -> Option<((Z3_ast, Z3_ast), (Z3_ast, Z3_ast))> {
    let comparison = |term| {
        use DeclKind::*;
        let (app, op) = application(ctx, term)?;
        let (le, ge) = if signed { (SLEQ, SGEQ) } else { (ULEQ, UGEQ) };
        if op != le as u32 && op != ge as u32 {
            return None;
        }
        let index = u32::from(op == ge as u32);
        Some((Z3_get_app_arg(ctx, app, index), Z3_get_app_arg(ctx, app, 1 - index)))
    };
    let mut remaining = 32;
    while remaining != 0 && !stopping() {
        remaining -= 1;
        let (app, op) = application(ctx, term)?;
        let arg = |i| Z3_get_app_arg(ctx, app, i);
        if op == OR && Z3_get_app_num_args(ctx, app) == 2 {
            return Some((comparison(arg(0))?, comparison(arg(1))?));
        }
        if op != ITE {
            return None;
        }
        if let Some(truth) = truth_under(ctx, arg(0), fact, &mut remaining) {
            term = arg(if truth { 1 } else { 2 });
        } else if Z3_get_bool_value(ctx, arg(1)) == Z3_L_TRUE {
            if Z3_get_bool_value(ctx, arg(2)) == Z3_L_FALSE {
                term = arg(0);
            } else {
                return Some((comparison(arg(0))?, comparison(arg(2))?));
            }
        } else {
            return None;
        }
    }
    None
}

unsafe fn selected_value<'ctx>(context: &'ctx Context, term: Z3_ast, fact: Z3_app) -> Option<Ast<'ctx>> {
    let ctx = context.z3_ctx;
    let value = simplified(context, term)?;
    if let Some((app, ITE)) = application(ctx, value.z3_ast) {
        let truth = truth_under(ctx, Z3_get_app_arg(ctx, app, 0), fact, &mut 8)?;
        Some(value.rewrite_child(app, if truth { 1 } else { 2 }))
    } else {
        Some(value)
    }
}

/// 若 l = x & ~m，且 u = l + m + 1，则 l <= x < u。
/// l 与 m 的置位互不相交，其和等于 x | m。扩宽后再缩放，保证比较不回绕。
unsafe fn mask_interval_contains(
    context: &Context,
    lower: Z3_ast,
    upper: Z3_ast,
    middle: &Ast<'_>,
    scale: u32,
    signed: bool,
    fact: Z3_app,
) -> bool {
    let ctx = context.z3_ctx;
    let width = bitvector_width(ctx, upper);
    let (Some((lower, low_scale)), Some((upper, high_scale))) = (scaled(ctx, lower), scaled(ctx, upper)) else {
        return false;
    };
    if low_scale != scale || high_scale != scale {
        return false;
    }
    let Some((app, AND_MASK)) = application(ctx, lower) else { return false };
    if Z3_get_app_num_args(ctx, app) != 2 {
        return false;
    }
    let a = Z3_get_app_arg(ctx, app, 0);
    let b = Z3_get_app_arg(ctx, app, 1);
    let (x, mask) = match (application(ctx, a), application(ctx, b)) {
        (Some((not, COMPLEMENT)), _) => (b, Z3_get_app_arg(ctx, not, 0)),
        (_, Some((not, COMPLEMENT))) => (a, Z3_get_app_arg(ctx, not, 0)),
        _ => return false,
    };
    let source_width = bitvector_width(ctx, x);
    // 缩放前，右端点最大可达 2^source_width。
    if source_width.saturating_add(scale) >= width - u32::from(signed) {
        return false;
    }
    let sum_width = bitvector_width(ctx, upper);
    if sum_width <= source_width {
        return false;
    }
    let mut todo = vec![upper];
    let mut count = 0;
    let mut has_lower = false;
    let mut has_mask = false;
    let mut has_one = false;
    while let Some(term) = todo.pop() {
        if stopping() {
            return false;
        }
        if let Some((app, ADD)) = application(ctx, term) {
            let arity = Z3_get_app_num_args(ctx, app);
            if count + todo.len() + arity as usize > 3 {
                return false;
            }
            todo.extend((0..arity).map(|i| Z3_get_app_arg(ctx, app, i)));
            continue;
        }
        count += 1;
        let base = zero_base(ctx, term);
        if base == lower && !has_lower {
            has_lower = true;
        } else if base == mask && !has_mask {
            has_mask = true;
        } else if !has_one
            && (literal_power(ctx, base) == Some(0)
                || extract_bitfield(ctx, base).is_some_and(|(inner, _, _)| is_bitvector_numeral(ctx, inner))
                    && simplified(context, base).is_some_and(|value| literal_power(ctx, value.z3_ast) == Some(0)))
        {
            has_one = true;
        } else {
            return false;
        }
    }
    has_lower && has_mask && has_one && selected_value(context, x, fact).is_some_and(|x| x.z3_ast == middle.z3_ast)
}
