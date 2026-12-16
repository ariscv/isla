//! 原生提交前按固定形状改写区间。逻辑前缀仍保留原比较，供路径分析使用。
use super::*;
use crate::smt::arithmetic::bitvector_constant_operand;
use crate::smt::witness_shadow::owned_ast;
use decl_kind::{
    AND, BADD, BAND, BMUL, BNOT, BNUM, BSHL, BXOR, CONCAT, NOT, SGEQ, SGT, SLEQ, UGEQ, UGT, ULEQ, ULT, ZERO_EXT,
};

unsafe fn binary(z3: Z3_context, node: Z3_ast, op: u32) -> Option<[Z3_ast; 2]> {
    let (app, kind) = application(z3, node)?;
    (kind == op && Z3_get_app_num_args(z3, app) == 2).then(|| [0, 1].map(|i| Z3_get_app_arg(z3, app, i)))
}

unsafe fn zero_extended(z3: Z3_context, node: Z3_ast) -> Option<Z3_ast> {
    let (app, kind) = application(z3, node)?;
    match kind {
        ZERO_EXT => Some(Z3_get_app_arg(z3, app, 0)),
        CONCAT if Z3_get_app_num_args(z3, app) == 2 && is_zero(z3, Z3_get_app_arg(z3, app, 0)) => {
            Some(Z3_get_app_arg(z3, app, 1))
        }
        _ => None,
    }
}

// 返回完整的商和缩放位数。乘法和左移必须有足够的零扩展位吸收进位。
unsafe fn scaled(ctx: &Context, node: Z3_ast) -> Option<(Ast<'_>, u32)> {
    let z3 = ctx.z3_ctx;
    let (app, kind) = application(z3, node)?;
    let arg = |i| Z3_get_app_arg(z3, app, i);
    let (value, bits) = match kind {
        CONCAT if Z3_get_app_num_args(z3, app) == 2 && is_zero(z3, arg(1)) => {
            return Some((owned_ast(ctx, arg(0)), bitvector_width(z3, arg(1))));
        }
        ZERO_EXT => {
            let [hi, lo] = binary(z3, arg(0), CONCAT)?;
            if !is_zero(z3, lo) {
                return None;
            }
            let extra = bitvector_width(z3, node) - bitvector_width(z3, arg(0));
            return Some((owned_ast(ctx, hi).zero_extend(extra), bitvector_width(z3, lo)));
        }
        BMUL if Z3_get_app_num_args(z3, app) == 2 => {
            let (value, factor, _) = bitvector_constant_operand(z3, app)?;
            (value, literal_power(z3, factor)?)
        }
        BSHL if is_bitvector_numeral(z3, arg(1)) => {
            let mut shift = 0;
            if !Z3_get_numeral_uint64(z3, arg(1), &mut shift) {
                return None;
            }
            (arg(0), u32::try_from(shift).ok()?)
        }
        _ => return None,
    };
    let base = zero_extended(z3, value)?;
    let extra = bitvector_width(z3, value) - bitvector_width(z3, base);
    if bits == 0 || bits > extra {
        return None;
    }
    let base = owned_ast(ctx, base);
    Some((if bits == extra { base } else { base.zero_extend(extra - bits) }, bits))
}

pub(super) unsafe fn rewrite(ctx: &Context, app: Z3_app, kind: u32) -> Option<Ast<'_>> {
    let z3 = ctx.z3_ctx;
    let arg = |i| Z3_get_app_arg(z3, app, i);
    match kind {
        AND if Z3_get_app_num_args(z3, app) == 2 => return masked_interval(ctx, arg(0), arg(1)),
        NOT => {
            let (inner, NOT) = application(z3, arg(0))? else { return None };
            return Some(owned_ast(ctx, Z3_get_app_arg(z3, inner, 0)));
        }
        ULT | ULEQ | UGT | UGEQ | SLEQ | SGT | SGEQ => (),
        _ => return None,
    }
    let reverse = matches!(kind, ULEQ | UGT | SLEQ | SGT);
    let negate = matches!(kind, ULEQ | UGEQ | SLEQ | SGEQ);
    let (left, right) = if reverse { (arg(1), arg(0)) } else { (arg(0), arg(1)) };
    let result = if matches!(kind, SLEQ | SGT | SGEQ) {
        owned_ast(ctx, left).mk_bvslt(&owned_ast(ctx, right))
    } else if let Some((bound, bits)) = scaled(ctx, right) {
        // x < b·2^k 当且仅当 floor(x/2^k) < b。反方向若只对齐左侧则不能舍去余数。
        let high = bitvector_width(z3, left) - 1;
        let value = match scaled(ctx, left) {
            Some((value, n)) if n == bits => value,
            Some((value, n)) if n < bits => value.extract(high - n, bits - n),
            Some((value, n)) => value.mk_concat(&Ast::mk_bv_u64(ctx, n - bits, 0)),
            None => owned_ast(ctx, left).extract(high, bits),
        };
        value.mk_bvult(&bound)
    } else if kind == ULT {
        return None;
    } else {
        owned_ast(ctx, left).mk_bvult(&owned_ast(ctx, right))
    };
    Some(if negate { result.mk_not() } else { result })
}

// 加法只匹配两个或三个加数，允许交换、重新结合和三元加法。
unsafe fn other_addend(z3: Z3_context, sum: Z3_ast, term: Z3_ast) -> Option<Z3_ast> {
    let [a, b] = binary(z3, sum, BADD)?;
    if a == term {
        Some(b)
    } else if b == term {
        Some(a)
    } else {
        None
    }
}

unsafe fn low_mask(z3: Z3_context, mask: Z3_ast) -> bool {
    if is_bitvector_numeral(z3, mask) {
        let bits = CStr::from_ptr(Z3_get_numeral_binary_string(z3, mask)).to_bytes();
        return bits == b"0" || bits.iter().all(|&b| b == b'1');
    }
    // 加一只翻转最低的连续 1 和紧邻的 0。全 1 时所有位都翻转。
    let Some([a, b]) = binary(z3, mask, BXOR) else { return false };
    [(a, b), (b, a)]
        .into_iter()
        .any(|(x, next)| other_addend(z3, next, x).is_some_and(|n| literal_power(z3, n) == Some(0)))
}

unsafe fn masked_interval<'ctx>(ctx: &'ctx Context, first: Z3_ast, second: Z3_ast) -> Option<Ast<'ctx>> {
    let z3 = ctx.z3_ctx;
    let (negated, upper) = match (application(z3, first)?, application(z3, second)?) {
        ((not, NOT), (cmp, ULT)) | ((cmp, ULT), (not, NOT)) => (not, cmp),
        _ => return None,
    };
    let [x, base] = binary(z3, Z3_get_app_arg(z3, negated, 0), ULT)?;
    if x != Z3_get_app_arg(z3, upper, 0) {
        return None;
    }
    let end = Z3_get_app_arg(z3, upper, 1);
    let (sum, BADD) = application(z3, end)? else { return None };
    let source = zero_extended(z3, base).unwrap_or(base);
    let [a, b] = binary(z3, source, BAND)?;
    let width = bitvector_width(z3, x);
    let source_width = bitvector_width(z3, source);
    let extra = width - source_width;
    let extend = |term: Ast<'ctx>| if extra == 0 { term } else { term.zero_extend(extra) };
    let one = Ast::mk_bv_u64(ctx, width, 1);
    let agrees = |mask| {
        let mut terms = [base, mask, one.z3_ast];
        if Z3_get_app_num_args(z3, sum) == 3 {
            let mut args = [0, 1, 2].map(|i| Z3_get_app_arg(z3, sum, i));
            terms.sort_unstable();
            args.sort_unstable();
            args == terms
        } else {
            [(base, mask, one.z3_ast), (mask, base, one.z3_ast), (one.z3_ast, base, mask)]
                .into_iter()
                .any(|(p, q, r)| other_addend(z3, end, p).and_then(|inner| other_addend(z3, inner, q)) == Some(r))
        }
    };
    for (value, keep) in [(a, b), (b, a)] {
        let (app, op) = application(z3, keep)?;
        let mask = match op {
            BNOT => {
                let m = Z3_get_app_arg(z3, app, 0);
                if !low_mask(z3, m) {
                    continue;
                }
                let mask = extend(owned_ast(ctx, m));
                if !agrees(mask.z3_ast) {
                    continue;
                }
                mask
            }
            BNUM => {
                // 常量折叠后的 a & 11…100…0 和 base + 2^k 必须严格对应。
                let Some(bits) = other_addend(z3, end, base).and_then(|n| literal_power(z3, n)) else { continue };
                let binary = CStr::from_ptr(Z3_get_numeral_binary_string(z3, keep)).to_bytes();
                if binary.len() != source_width as usize || bits >= source_width {
                    continue;
                }
                let (high, low) = binary.split_at((source_width - bits) as usize);
                if !high.iter().all(|&b| b == b'1') || !low.iter().all(|&b| b == b'0') {
                    continue;
                }
                extend(owned_ast(ctx, keep).mk_bvnot())
            }
            _ => continue,
        };
        let value = extend(owned_ast(ctx, value));
        let zero = Ast::mk_bv_u64(ctx, width, 0);
        let keep = if extra == 0 { owned_ast(ctx, keep) } else { mask.mk_bvnot() };
        let same = owned_ast(ctx, x).mk_bvxor(&value).mk_bvand(&keep).mk_eq(&zero);
        // 先扩宽再加时，最大上界 2^source_width 能完整表示。高位也必须参与相等判断。
        if extra != 0 {
            return Some(same);
        }
        // base + m = a | m。最后一块的上界回绕为零，半开区间为空，包括 m 全为 1。
        let no_wrap = value.mk_bvor(&mask).mk_eq(&zero.mk_bvnot()).mk_not();
        return Some(same.mk_and(&no_wrap));
    }
    None
}
