//! 纯 Rust 无锁 Z3 模型求值器，避免热路径频繁进入 `Z3_model_eval` 触发 Z3 全局 `memory::get_allocation_size()` 互斥锁争抢。
//! 仅对已绑定的标量（Bool / 1..=128 位 BV / 零元枚举构造子）执行精确 SMT-LIB2 语义求值；
//! 遇未绑定变量、数组、浮点或超宽位向量时返回 `EvalVal::Unknown`，交由调用方走原生 `Z3_model_eval`。
use super::*;
use ahash::AHashMap;
use std::cell::RefCell;
use std::ffi::CString;

thread_local! {
    static EVAL_MEMO: RefCell<AHashMap<Z3_ast, EvalVal>> = RefCell::new(AHashMap::with_capacity(256));
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EvalVal {
    Bool(bool),
    Bv { width: u32, val: u128 },
    Enum(Z3_func_decl),
    Unknown,
}

#[inline]
fn mask(width: u32) -> u128 {
    debug_assert!((1..=128).contains(&width));
    if width == 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

#[inline]
fn sign_bit(val: u128, width: u32) -> bool {
    ((val >> (width - 1)) & 1) != 0
}

#[inline]
fn to_signed(val: u128, width: u32) -> i128 {
    let shift = 128 - width;
    ((val << shift) as i128) >> shift
}

unsafe fn parse_constant_z3(z3: Z3_context, node: Z3_ast) -> EvalVal {
    match Z3_get_bool_value(z3, node) {
        Z3_L_TRUE => return EvalVal::Bool(true),
        Z3_L_FALSE => return EvalVal::Bool(false),
        _ => {}
    }
    if let Some(val) = bitvector_numeral_u128(z3, node) {
        let width = rewrite::bitvector_width(z3, node);
        if (1..=128).contains(&width) {
            return EvalVal::Bv { width, val: val & mask(width) };
        }
        return EvalVal::Unknown;
    }
    if let Some((app, kind)) = application(z3, node) {
        if kind == decl_kind::DT_CONSTRUCTOR && Z3_get_app_num_args(z3, app) == 0 {
            return EvalVal::Enum(Z3_get_app_decl(z3, app));
        }
    }
    EvalVal::Unknown
}

struct FastEvaluator<'m> {
    z3: Z3_context,
    model: Z3_model,
    memo: &'m mut AHashMap<Z3_ast, EvalVal>,
    definitions: Option<&'m AHashMap<Z3_func_decl, Option<Z3_ast>>>,
    stop_on_probe: bool,
    aborted: bool,
}

impl<'m> FastEvaluator<'m> {
    unsafe fn new(ctx: &Context, model: Z3_model, memo: &'m mut AHashMap<Z3_ast, EvalVal>) -> Self {
        let z3 = ctx.z3_ctx;
        memo.clear();
        Self { z3, model, memo, definitions: None, stop_on_probe: false, aborted: false }
    }

    unsafe fn new_for_complete_query(ctx: &Context, model: Z3_model, memo: &'m mut AHashMap<Z3_ast, EvalVal>) -> Self {
        let z3 = ctx.z3_ctx;
        memo.clear();
        Self { z3, model, memo, definitions: None, stop_on_probe: true, aborted: false }
    }

    /// 递归惰性求值（按 `stacker::maybe_grow` 防止深层 DAG 栈溢出），`ITE`/`AND`/`OR`/`IMPLIES` 仅求值活动分支。
    unsafe fn eval(&mut self, node: Z3_ast) -> EvalVal {
        if self.aborted {
            return EvalVal::Unknown;
        }
        if let Some(&cached) = self.memo.get(&node) {
            return cached;
        }
        let stopped =
            if self.stop_on_probe { z3_timeout::rewrite_stopped() } else { z3_timeout::check_query().is_err() };
        if stopped {
            self.aborted = true;
            return EvalVal::Unknown;
        }
        let val = stacker::maybe_grow(64 * 1024, 2 * 1024 * 1024, || self.eval_inner(node));
        if self.aborted {
            return EvalVal::Unknown;
        }
        self.memo.insert(node, val);
        val
    }

    unsafe fn eval_inner(&mut self, node: Z3_ast) -> EvalVal {
        let z3 = self.z3;
        let Some((app, kind)) = application(z3, node) else {
            return EvalVal::Unknown;
        };
        let arity = Z3_get_app_num_args(z3, app);
        let arg = |i: u32| Z3_get_app_arg(z3, app, i);

        match kind {
            decl_kind::TRUE => EvalVal::Bool(true),
            decl_kind::FALSE => EvalVal::Bool(false),
            decl_kind::BNUM => match bitvector_numeral_u128(z3, node) {
                Some(val) => {
                    let width = rewrite::bitvector_width(z3, node);
                    if (1..=128).contains(&width) {
                        EvalVal::Bv { width, val: val & mask(width) }
                    } else {
                        EvalVal::Unknown
                    }
                }
                None => EvalVal::Unknown,
            },
            decl_kind::DT_CONSTRUCTOR if arity == 0 => EvalVal::Enum(Z3_get_app_decl(z3, app)),
            decl_kind::UNINTERPRETED if arity == 0 => {
                let decl = Z3_get_app_decl(z3, app);
                if let Some(&Some(expr)) = self.definitions.and_then(|defs| defs.get(&decl)) {
                    // 临时占位使循环依赖保持未知。外层 eval 只在右式返回后记入实际试值。
                    self.memo.insert(node, EvalVal::Unknown);
                    return self.eval(expr);
                }
                let interp = Z3_model_get_const_interp(z3, self.model, decl);
                if interp.is_null() {
                    EvalVal::Unknown
                } else {
                    parse_constant_z3(z3, interp)
                }
            }
            decl_kind::NOT if arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bool(b) => EvalVal::Bool(!b),
                _ => EvalVal::Unknown,
            },
            decl_kind::AND => {
                let mut unknown = false;
                for i in 0..arity {
                    match self.eval(arg(i)) {
                        EvalVal::Bool(false) => return EvalVal::Bool(false),
                        EvalVal::Bool(true) => {}
                        _ => unknown = true,
                    }
                }
                if unknown {
                    EvalVal::Unknown
                } else {
                    EvalVal::Bool(true)
                }
            }
            decl_kind::OR => {
                let mut unknown = false;
                for i in 0..arity {
                    match self.eval(arg(i)) {
                        EvalVal::Bool(true) => return EvalVal::Bool(true),
                        EvalVal::Bool(false) => {}
                        _ => unknown = true,
                    }
                }
                if unknown {
                    EvalVal::Unknown
                } else {
                    EvalVal::Bool(false)
                }
            }
            decl_kind::IMPLIES if arity == 2 => match self.eval(arg(0)) {
                EvalVal::Bool(false) => EvalVal::Bool(true),
                EvalVal::Bool(true) => self.eval(arg(1)),
                _ => match self.eval(arg(1)) {
                    EvalVal::Bool(true) => EvalVal::Bool(true),
                    _ => EvalVal::Unknown,
                },
            },
            decl_kind::XOR => {
                let mut acc = false;
                for i in 0..arity {
                    match self.eval(arg(i)) {
                        EvalVal::Bool(b) => acc ^= b,
                        _ => return EvalVal::Unknown,
                    }
                }
                EvalVal::Bool(acc)
            }
            decl_kind::ITE if arity == 3 => match self.eval(arg(0)) {
                EvalVal::Bool(true) => self.eval(arg(1)),
                EvalVal::Bool(false) => self.eval(arg(2)),
                _ => {
                    let t = self.eval(arg(1));
                    if t != EvalVal::Unknown && t == self.eval(arg(2)) {
                        t
                    } else {
                        EvalVal::Unknown
                    }
                }
            },
            decl_kind::EQ | decl_kind::IFF if arity == 2 => {
                let a = self.eval(arg(0));
                let b = self.eval(arg(1));
                match (a, b) {
                    (EvalVal::Bool(x), EvalVal::Bool(y)) => EvalVal::Bool(x == y),
                    (EvalVal::Bv { width: w1, val: x }, EvalVal::Bv { width: w2, val: y }) if w1 == w2 => {
                        EvalVal::Bool(x == y)
                    }
                    (EvalVal::Enum(x), EvalVal::Enum(y)) => EvalVal::Bool(x == y),
                    _ => EvalVal::Unknown,
                }
            }
            decl_kind::DISTINCT => {
                let mut vals = Vec::with_capacity(arity as usize);
                for i in 0..arity {
                    let v = self.eval(arg(i));
                    if v == EvalVal::Unknown {
                        return EvalVal::Unknown;
                    }
                    if vals.contains(&v) {
                        return EvalVal::Bool(false);
                    }
                    vals.push(v);
                }
                EvalVal::Bool(true)
            }
            decl_kind::DT_IS if arity == 1 => {
                let EvalVal::Enum(actual) = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                let decl = Z3_get_app_decl(z3, app);
                if Z3_get_decl_num_parameters(z3, decl) >= 1 {
                    let expected = Z3_get_decl_func_decl_parameter(z3, decl, 0);
                    EvalVal::Bool(actual == expected)
                } else {
                    EvalVal::Unknown
                }
            }
            decl_kind::CONCAT => {
                let mut total_w = 0u32;
                let mut acc = 0u128;
                for i in 0..arity {
                    let EvalVal::Bv { width, val } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if total_w + width > 128 {
                        return EvalVal::Unknown;
                    }
                    acc = if width == 128 { val } else { (acc << width) | val };
                    total_w += width;
                }
                if (1..=128).contains(&total_w) {
                    EvalVal::Bv { width: total_w, val: acc & mask(total_w) }
                } else {
                    EvalVal::Unknown
                }
            }
            decl_kind::EXTRACT if arity == 1 => {
                let EvalVal::Bv { val, .. } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                let decl = Z3_get_app_decl(z3, app);
                let hi = Z3_get_decl_int_parameter(z3, decl, 0) as u32;
                let lo = Z3_get_decl_int_parameter(z3, decl, 1) as u32;
                let out_w = hi - lo + 1;
                if out_w > 128 {
                    return EvalVal::Unknown;
                }
                EvalVal::Bv { width: out_w, val: (val >> lo) & mask(out_w) }
            }
            decl_kind::ZERO_EXT if arity == 1 => {
                let EvalVal::Bv { width, val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                let ext = Z3_get_decl_int_parameter(z3, Z3_get_app_decl(z3, app), 0) as u32;
                let out_w = width + ext;
                if out_w > 128 {
                    return EvalVal::Unknown;
                }
                EvalVal::Bv { width: out_w, val }
            }
            decl_kind::SIGN_EXT if arity == 1 => {
                let EvalVal::Bv { width, val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                let ext = Z3_get_decl_int_parameter(z3, Z3_get_app_decl(z3, app), 0) as u32;
                let out_w = width + ext;
                if out_w > 128 {
                    return EvalVal::Unknown;
                }
                let signed = to_signed(val, width) as u128;
                EvalVal::Bv { width: out_w, val: signed & mask(out_w) }
            }
            decl_kind::REPEAT if arity == 1 => {
                let EvalVal::Bv { width, val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                let times = Z3_get_decl_int_parameter(z3, Z3_get_app_decl(z3, app), 0) as u32;
                let Some(out_w) = width.checked_mul(times) else {
                    return EvalVal::Unknown;
                };
                if out_w == 0 || out_w > 128 {
                    return EvalVal::Unknown;
                }
                let mut acc = 0u128;
                for _ in 0..times {
                    acc = if width == 128 { val } else { (acc << width) | val };
                }
                EvalVal::Bv { width: out_w, val: acc & mask(out_w) }
            }
            decl_kind::BNOT if arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bv { width, val } => EvalVal::Bv { width, val: (!val) & mask(width) },
                _ => EvalVal::Unknown,
            },
            decl_kind::BNEG if arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bv { width, val } => EvalVal::Bv { width, val: val.wrapping_neg() & mask(width) },
                _ => EvalVal::Unknown,
            },
            decl_kind::BADD if arity >= 1 => {
                let EvalVal::Bv { width, mut val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                for i in 1..arity {
                    let EvalVal::Bv { width: w2, val: v2 } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if w2 != width {
                        return EvalVal::Unknown;
                    }
                    val = val.wrapping_add(v2);
                }
                EvalVal::Bv { width, val: val & mask(width) }
            }
            decl_kind::BSUB if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    EvalVal::Bv { width, val: a.wrapping_sub(b) & mask(width) }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BMUL if arity >= 1 => {
                let EvalVal::Bv { width, mut val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                for i in 1..arity {
                    let EvalVal::Bv { width: w2, val: v2 } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if w2 != width {
                        return EvalVal::Unknown;
                    }
                    val = val.wrapping_mul(v2);
                }
                EvalVal::Bv { width, val: val & mask(width) }
            }
            decl_kind::BAND if arity >= 1 => {
                let EvalVal::Bv { width, mut val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                for i in 1..arity {
                    let EvalVal::Bv { width: w2, val: v2 } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if w2 != width {
                        return EvalVal::Unknown;
                    }
                    val &= v2;
                }
                EvalVal::Bv { width, val: val & mask(width) }
            }
            decl_kind::BOR if arity >= 1 => {
                let EvalVal::Bv { width, mut val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                for i in 1..arity {
                    let EvalVal::Bv { width: w2, val: v2 } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if w2 != width {
                        return EvalVal::Unknown;
                    }
                    val |= v2;
                }
                EvalVal::Bv { width, val: val & mask(width) }
            }
            decl_kind::BXOR if arity >= 1 => {
                let EvalVal::Bv { width, mut val } = self.eval(arg(0)) else {
                    return EvalVal::Unknown;
                };
                for i in 1..arity {
                    let EvalVal::Bv { width: w2, val: v2 } = self.eval(arg(i)) else {
                        return EvalVal::Unknown;
                    };
                    if w2 != width {
                        return EvalVal::Unknown;
                    }
                    val ^= v2;
                }
                EvalVal::Bv { width, val: val & mask(width) }
            }
            decl_kind::BSHL if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b >= u128::from(width) { 0 } else { (a << (b as u32)) & mask(width) };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BLSHR if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b >= u128::from(width) { 0 } else { (a >> (b as u32)) & mask(width) };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BASHR if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b >= u128::from(width) {
                        if sign_bit(a, width) {
                            mask(width)
                        } else {
                            0
                        }
                    } else {
                        ((to_signed(a, width) >> (b as u32)) as u128) & mask(width)
                    };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BUDIV | decl_kind::BUDIV_I if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b == 0 { mask(width) } else { a / b };
                    EvalVal::Bv { width, val: out & mask(width) }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BUREM | decl_kind::BUREM_I if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b == 0 { a } else { a % b };
                    EvalVal::Bv { width, val: out & mask(width) }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BSDIV | decl_kind::BSDIV_I if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let sa = to_signed(a, width);
                    let sb = to_signed(b, width);
                    let out = if sb == 0 {
                        if sa >= 0 {
                            mask(width)
                        } else {
                            1
                        }
                    } else {
                        (sa.wrapping_div(sb) as u128) & mask(width)
                    };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::BSREM | decl_kind::BSREM_I if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let sa = to_signed(a, width);
                    let sb = to_signed(b, width);
                    let out = if sb == 0 { a } else { (sa.wrapping_rem(sb) as u128) & mask(width) };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::ULEQ if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a <= b)
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::ULT if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a < b)
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::UGEQ if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a >= b)
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::UGT if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a > b)
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::SLEQ if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) <= to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::SLT if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) < to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::SGEQ if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) >= to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            decl_kind::SGT if arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) > to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            _ => EvalVal::Unknown,
        }
    }
}

pub(super) unsafe fn eval_bool_fast(ctx: &Context, model: Z3_model, ast: Z3_ast) -> Option<bool> {
    EVAL_MEMO.with(|cell| {
        let mut memo = cell.borrow_mut();
        let mut evaluator = FastEvaluator::new(ctx, model, &mut memo);
        match evaluator.eval(ast) {
            EvalVal::Bool(b) => Some(b),
            _ => None,
        }
    })
}

/// 单会话共享 `EVAL_MEMO` 批量无锁求值完整查询断言：
/// - 任一项在任意模型补全下必为 `Bool(false)`（或途中触发 `rewrite_stopped` 中断）时返回 `None`；
/// - 必为 `Bool(true)` 的项直接放行；
/// - 仅将无法在已绑定标量子集上决断的 `Unknown` 项收集返回，交由原生补全求值。
pub(super) unsafe fn filter_unknown_complete_query(
    ctx: &Context,
    model: Z3_model,
    roots: impl IntoIterator<Item = Z3_ast>,
) -> Option<Vec<Z3_ast>> {
    #[cfg(test)]
    if z3_timeout::model_eval_test_hook_armed() {
        return Some(roots.into_iter().collect());
    }
    EVAL_MEMO.with(|cell| {
        let mut memo = cell.borrow_mut();
        let mut evaluator = FastEvaluator::new_for_complete_query(ctx, model, &mut memo);
        let mut unknowns = Vec::new();
        for root in roots {
            if z3_timeout::rewrite_stopped() {
                return None;
            }
            let val = evaluator.eval(root);
            if evaluator.aborted || z3_timeout::rewrite_stopped() {
                return None;
            }
            match val {
                EvalVal::Bool(true) => {}
                EvalVal::Bool(false) => return None,
                _ => unknowns.push(root),
            }
        }
        Some(unknowns)
    })
}

pub(super) unsafe fn eval_bv_fast<'ctx>(ctx: &'ctx Context, model: Z3_model, ast: Z3_ast) -> Option<Ast<'ctx>> {
    let EvalVal::Bv { width, val } = EVAL_MEMO.with(|cell| {
        let mut memo = cell.borrow_mut();
        let mut evaluator = FastEvaluator::new(ctx, model, &mut memo);
        evaluator.eval(ast)
    }) else {
        return None;
    };
    Some(bv_literal(ctx, width, val))
}

unsafe fn bv_literal(ctx: &Context, width: u32, val: u128) -> Ast<'_> {
    if width <= 64 {
        Ast::mk_bv_u64(ctx, width, val as u64)
    } else {
        let decimal = CString::new(val.to_string()).unwrap();
        let sort = Sort::bitvec(ctx, width);
        owned_ast(ctx, Z3_mk_numeral(ctx.z3_ctx, decimal.as_ptr(), sort.z3_sort))
    }
}

/// 同一份候选下按依赖惰性重算标量，避免反复扫描逆序定义链。仅完整原式验真可以交付。
pub(super) unsafe fn recompute_witness<'ctx>(
    root: &Ast<'ctx>,
    source: Z3_model,
    premises: &[Z3_ast],
) -> Option<ModelCopy<'ctx>> {
    let ctx = root.ctx;
    let z3 = ctx.z3_ctx;
    let mut definitions = AHashMap::new();
    for &term in premises {
        z3_timeout::check_query().ok()?;
        if let Some((decl, expr)) = scalar_definition(ctx, term) {
            // 多条等式可能约束同一个输入，不从中任选一条作为定义。
            definitions.entry(decl).and_modify(|binding| *binding = None).or_insert(Some(expr));
        }
    }
    if definitions.is_empty() {
        return None;
    }
    let candidate = EVAL_MEMO.with(|cell| {
        let mut memo = cell.borrow_mut();
        let mut evaluator = FastEvaluator::new(ctx, source, &mut memo);
        evaluator.definitions = Some(&definitions);
        if evaluator.eval(root.z3_ast) == EvalVal::Bool(false) {
            return None;
        }
        let mut candidate = None;
        for (&decl, expr) in &definitions {
            z3_timeout::check_query().ok()?;
            let Some(expr) = *expr else { continue };
            let value = evaluator.eval(expr);
            let old = Z3_model_get_const_interp(z3, source, decl);
            if !old.is_null() && parse_constant_z3(z3, old) == value {
                continue;
            }
            let concrete = match value {
                EvalVal::Bool(b) => Ast::mk_bool(ctx, b),
                EvalVal::Bv { width, val } => bv_literal(ctx, width, val),
                _ => continue,
            };
            if candidate.is_none() {
                candidate = Some(copy_witness_model(ctx, source)?);
            }
            let trial = candidate.as_ref().unwrap();
            Z3_add_const_interp(z3, trial.model, decl, concrete.z3_ast);
        }
        candidate
    })?;
    verify_or_complete_array_reads(ctx, candidate, root.z3_ast)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn z3_decl_kind_fast_div_rem() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let positive = solver.declare_bitvector(8, SourceLoc::unknown());
        let negative = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(positive));
        let y = solver.translate_exp(&Exp::Var(negative));
        solver.remember_witness_inputs(&[
            (positive, ConstantValue::Bv64(8, 10)),
            (negative, ConstantValue::Bv64(8, 0xf6)),
        ]);
        let model = *solver.shadow_witnesses.models.last().unwrap();
        let terms = division_tests::simplified_div_rem(&x, &y);
        let comparisons = [1, 3].map(|v| {
            let eq = terms[0].mk_eq(&Ast::mk_bv_u64(&ctx, 8, v));
            unsafe { eval_bool_fast(&ctx, model, eq.z3_ast) }
        });
        assert_eq!(comparisons, [Some(false), Some(true)]);
        let values = terms.map(|term| unsafe {
            let value = eval_bv_fast(&ctx, model, term.z3_ast).unwrap();
            assert_eq!(value.bv_width(), Some(8));
            value.get_numeral_u64().unwrap()
        });
        assert_eq!(values, [3, 0xfd, 0xff, 1]);
    }

    #[test]
    fn z3_decl_kind_mul_no_underflow_is_not_a_bitvector() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(symbol));
        solver.remember_witness_inputs(&[(symbol, ConstantValue::Bv64(8, 10))]);
        let model = *solver.shadow_witnesses.models.last().unwrap();
        let three = Ast::mk_bv_u64(&ctx, 8, 3);
        unsafe {
            let predicate = owned_ast(&ctx, Z3_mk_bvmul_no_underflow(ctx.z3_ctx, x.z3_ast, three.z3_ast));
            assert!(predicate.rewrite_kind(decl_kind::BSMUL_NO_UDFL));
            assert!(eval_bv_fast(&ctx, model, predicate.z3_ast).is_none());
            assert_eq!(eval_bool_fast(&ctx, model, predicate.z3_ast), None);
        }
    }

    #[test]
    fn fast_eval_matches_z3_model_eval_across_bv_bool_enum_and_lazy_ite() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let a = solver.declare_const(Ty::BitVec(64), info);
        let b = solver.declare_const(Ty::BitVec(64), info);
        let c = solver.declare_const(Ty::Bool, info);
        let unassigned = solver.declare_const(Ty::BitVec(64), info);
        let a_ast = solver.translate_exp(&Exp::Var(a));
        let b_ast = solver.translate_exp(&Exp::Var(b));
        let c_ast = solver.translate_exp(&Exp::Var(c));
        let u_ast = solver.translate_exp(&Exp::Var(unassigned));

        solver.remember_witness_inputs(&[
            (a, ConstantValue::Bv64(64, 0x8000_0000_0000_0007)),
            (b, ConstantValue::Bv64(64, 0x0000_0000_0000_0003)),
            (c, ConstantValue::Bool(true)),
        ]);
        let model = solver.shadow_witnesses.models.last().copied().unwrap();

        let bv64 = |v| Ast::mk_bv_u64(&ctx, 64, v);
        let bool_exprs = [
            c_ast.ite(&a_ast, &u_ast).mk_bvule(&bv64(0x8000_0000_0000_0007)),
            a_ast.mk_bvsle(&b_ast),
            a_ast.mk_bvslt(&b_ast),
            a_ast.mk_bvsge(&b_ast),
            a_ast.mk_bvsgt(&b_ast),
            a_ast.mk_bvule(&b_ast),
            a_ast.mk_bvult(&b_ast),
            a_ast.mk_bvuge(&b_ast),
            a_ast.mk_bvugt(&b_ast),
            a_ast.zero_extend(64).mk_bvadd(&b_ast.zero_extend(64)).mk_bvugt(&bv64(0).zero_extend(64)),
            c_ast.mk_not().mk_and(&u_ast.mk_eq(&bv64(0))),
            c_ast.mk_or(&u_ast.mk_eq(&bv64(0))),
        ];
        unsafe {
            for expr in &bool_exprs {
                let fast = eval_bool_fast(&ctx, model, expr.z3_ast);
                let z3_ref = evaluate_ast(&ctx, model, expr.z3_ast, false).and_then(|r| {
                    match Z3_get_bool_value(ctx.z3_ctx, r) {
                        Z3_L_TRUE => Some(true),
                        Z3_L_FALSE => Some(false),
                        _ => None,
                    }
                });
                assert_eq!(fast, z3_ref);
                assert!(fast.is_some());
            }
            // 未绑定变量单独求值必须返回 None（不猜测默认值）
            assert_eq!(eval_bool_fast(&ctx, model, u_ast.mk_eq(&bv64(0)).z3_ast), None);
        }
    }

    #[test]
    fn verify_complete_query_共享无锁求值缓存并仅对未决项回退模型补全() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let a = solver.declare_const(Ty::BitVec(64), info);
        let b = solver.declare_const(Ty::BitVec(64), info);
        let flag = solver.declare_const(Ty::Bool, info);
        let unassigned = solver.declare_const(Ty::BitVec(64), info);

        let a_ast = solver.translate_exp(&Exp::Var(a));
        let b_ast = solver.translate_exp(&Exp::Var(b));
        let flag_ast = solver.translate_exp(&Exp::Var(flag));
        let u_ast = solver.translate_exp(&Exp::Var(unassigned));

        solver.remember_witness_inputs(&[
            (a, ConstantValue::Bv64(64, 0x1234_5678_9abc_def0)),
            (b, ConstantValue::Bv64(64, 0x0000_0000_0000_000f)),
            (flag, ConstantValue::Bool(true)),
        ]);
        let model = *solver.shadow_witnesses.models.last().unwrap();

        let bv64 = |v| Ast::mk_bv_u64(&ctx, 64, v);
        let shared = a_ast.mk_bvand(&b_ast).mk_bvadd(&bv64(1));
        let t_eq = shared.mk_eq(&bv64(1));
        let t_short_circuit = flag_ast.mk_or(&u_ast.mk_eq(&bv64(0xff)));
        let target_ite = flag_ast.ite(&shared, &u_ast).mk_eq(&bv64(1));
        let f_bad = shared.mk_eq(&bv64(2));
        let u_taut = u_ast.mk_bvule(&bv64(u64::MAX));
        let u_eq_1 = u_ast.mk_eq(&bv64(1));
        let u_eq_2 = u_ast.mk_eq(&bv64(2));

        // 1. 全部根在任意补全下均为 Bool(true)：共享单次 EVAL_MEMO，零 copy_model、零 Z3_model_eval。
        let copies_before = TEST_MODEL_COPIES.get();
        assert!(verify_complete_query(&ctx, model, &[t_eq.z3_ast, t_short_circuit.z3_ast], Some(&target_ite)));
        assert_eq!(TEST_MODEL_COPIES.get() - copies_before, 0);
        let memo_shared = EVAL_MEMO.with(|cell| {
            let memo = cell.borrow();
            [t_eq.z3_ast, t_short_circuit.z3_ast, target_ite.z3_ast, shared.z3_ast]
                .into_iter()
                .all(|node| memo.contains_key(&node))
        });
        assert!(memo_shared, "同一轮 verify_complete_query 必须共享单次 EVAL_MEMO 而非逐项清空");

        // 2. 即使前序存在 Unknown 项，后续出现必假的 Bool(false) 项也必须立即返回 false，零 copy_model。
        let copies_before = TEST_MODEL_COPIES.get();
        assert!(!verify_complete_query(&ctx, model, &[t_eq.z3_ast, u_taut.z3_ast, f_bad.z3_ast], None));
        assert_eq!(TEST_MODEL_COPIES.get() - copies_before, 0);

        // 3. 含未赋值自由常量的 Unknown 项：仅复制一次模型并回退原生 Z3_model_eval(..., true) 精确补全判定，且不篡改源模型。
        let copies_before = TEST_MODEL_COPIES.get();
        assert!(verify_complete_query(&ctx, model, &[t_eq.z3_ast, u_taut.z3_ast], Some(&target_ite)));
        assert_eq!(TEST_MODEL_COPIES.get() - copies_before, 1);

        let copies_before = TEST_MODEL_COPIES.get();
        assert!(!verify_complete_query(&ctx, model, &[t_eq.z3_ast, u_eq_1.z3_ast, u_eq_2.z3_ast], None));
        assert_eq!(TEST_MODEL_COPIES.get() - copies_before, 1);

        unsafe {
            let u_decl = Z3_get_app_decl(ctx.z3_ctx, Z3_to_app(ctx.z3_ctx, u_ast.z3_ast));
            assert!(Z3_model_get_const_interp(ctx.z3_ctx, model, u_decl).is_null());
        }
    }
}
