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
        if kind == DeclKind::DT_CONSTRUCTOR as u32 && Z3_get_app_num_args(z3, app) == 0 {
            return EvalVal::Enum(Z3_get_app_decl(z3, app));
        }
    }
    EvalVal::Unknown
}

struct FastEvaluator<'m> {
    z3: Z3_context,
    model: Z3_model,
    free_kind: u32,
    memo: &'m mut AHashMap<Z3_ast, EvalVal>,
    aborted: bool,
}

impl<'m> FastEvaluator<'m> {
    unsafe fn new(ctx: &Context, model: Z3_model, memo: &'m mut AHashMap<Z3_ast, EvalVal>) -> Self {
        let z3 = ctx.z3_ctx;
        let free_kind = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
        memo.clear();
        Self { z3, model, free_kind, memo, aborted: false }
    }

    /// 递归惰性求值（按 `stacker::maybe_grow` 防止深层 DAG 栈溢出），`ITE`/`AND`/`OR`/`IMPLIES` 仅求值活动分支。
    unsafe fn eval(&mut self, node: Z3_ast) -> EvalVal {
        if self.aborted {
            return EvalVal::Unknown;
        }
        if let Some(&cached) = self.memo.get(&node) {
            return cached;
        }
        if program_control::stopping() {
            self.aborted = true;
            return EvalVal::Unknown;
        }
        let val = stacker::maybe_grow(64 * 1024, 2 * 1024 * 1024, || self.eval_inner(node));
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
            k if k == DeclKind::TRUE as u32 => EvalVal::Bool(true),
            k if k == DeclKind::FALSE as u32 => EvalVal::Bool(false),
            k if k == DeclKind::BNUM as u32 => match bitvector_numeral_u128(z3, node) {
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
            k if k == DeclKind::DT_CONSTRUCTOR as u32 && arity == 0 => EvalVal::Enum(Z3_get_app_decl(z3, app)),
            k if k == self.free_kind && arity == 0 => {
                let decl = Z3_get_app_decl(z3, app);
                let interp = Z3_model_get_const_interp(z3, self.model, decl);
                if interp.is_null() {
                    EvalVal::Unknown
                } else {
                    parse_constant_z3(z3, interp)
                }
            }
            k if k == DeclKind::NOT as u32 && arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bool(b) => EvalVal::Bool(!b),
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::AND as u32 => {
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
            k if k == DeclKind::OR as u32 => {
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
            k if k == DeclKind::IMPLIES as u32 && arity == 2 => match self.eval(arg(0)) {
                EvalVal::Bool(false) => EvalVal::Bool(true),
                EvalVal::Bool(true) => self.eval(arg(1)),
                _ => match self.eval(arg(1)) {
                    EvalVal::Bool(true) => EvalVal::Bool(true),
                    _ => EvalVal::Unknown,
                },
            },
            k if k == DeclKind::XOR as u32 => {
                let mut acc = false;
                for i in 0..arity {
                    match self.eval(arg(i)) {
                        EvalVal::Bool(b) => acc ^= b,
                        _ => return EvalVal::Unknown,
                    }
                }
                EvalVal::Bool(acc)
            }
            k if k == DeclKind::ITE as u32 && arity == 3 => match self.eval(arg(0)) {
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
            k if (k == DeclKind::EQ as u32 || k == DeclKind::IFF as u32) && arity == 2 => {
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
            k if k == DeclKind::DISTINCT as u32 => {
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
            k if k == DeclKind::DT_IS as u32 && arity == 1 => {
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
            k if k == DeclKind::CONCAT as u32 => {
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
            k if k == DeclKind::EXTRACT as u32 && arity == 1 => {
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
            k if k == DeclKind::ZERO_EXT as u32 && arity == 1 => {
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
            k if k == DeclKind::SIGN_EXT as u32 && arity == 1 => {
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
            k if k == DeclKind::REPEAT as u32 && arity == 1 => {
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
            k if k == DeclKind::BNOT as u32 && arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bv { width, val } => EvalVal::Bv { width, val: (!val) & mask(width) },
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::BNEG as u32 && arity == 1 => match self.eval(arg(0)) {
                EvalVal::Bv { width, val } => EvalVal::Bv { width, val: val.wrapping_neg() & mask(width) },
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::BADD as u32 && arity >= 1 => {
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
            k if k == DeclKind::BSUB as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    EvalVal::Bv { width, val: a.wrapping_sub(b) & mask(width) }
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::BMUL as u32 && arity >= 1 => {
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
            k if k == DeclKind::BAND as u32 && arity >= 1 => {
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
            k if k == DeclKind::BOR as u32 && arity >= 1 => {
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
            k if k == DeclKind::BXOR as u32 && arity >= 1 => {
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
            k if k == DeclKind::BSHL as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b >= u128::from(width) { 0 } else { (a << (b as u32)) & mask(width) };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::BLSHR as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                    let out = if b >= u128::from(width) { 0 } else { (a >> (b as u32)) & mask(width) };
                    EvalVal::Bv { width, val: out }
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::BASHR as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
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
            k if (k == DeclKind::BUDIV as u32 || k == DeclKind::BUDIV_I as u32) && arity == 2 => {
                match (self.eval(arg(0)), self.eval(arg(1))) {
                    (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                        let out = if b == 0 { mask(width) } else { a / b };
                        EvalVal::Bv { width, val: out & mask(width) }
                    }
                    _ => EvalVal::Unknown,
                }
            }
            k if (k == DeclKind::BUREM as u32 || k == DeclKind::BUREM_I as u32) && arity == 2 => {
                match (self.eval(arg(0)), self.eval(arg(1))) {
                    (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                        let out = if b == 0 { a } else { a % b };
                        EvalVal::Bv { width, val: out & mask(width) }
                    }
                    _ => EvalVal::Unknown,
                }
            }
            k if (k == DeclKind::BSDIV as u32 || k == DeclKind::BSDIV_I as u32) && arity == 2 => {
                match (self.eval(arg(0)), self.eval(arg(1))) {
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
                }
            }
            k if (k == DeclKind::BSREM as u32 || k == DeclKind::BSREM_I as u32) && arity == 2 => {
                match (self.eval(arg(0)), self.eval(arg(1))) {
                    (EvalVal::Bv { width, val: a }, EvalVal::Bv { width: w2, val: b }) if width == w2 => {
                        let sa = to_signed(a, width);
                        let sb = to_signed(b, width);
                        let out = if sb == 0 { a } else { (sa.wrapping_rem(sb) as u128) & mask(width) };
                        EvalVal::Bv { width, val: out }
                    }
                    _ => EvalVal::Unknown,
                }
            }
            k if k == DeclKind::ULEQ as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a <= b)
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::ULT as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a < b)
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::UGEQ as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a >= b)
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::UGT as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(a > b)
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::SLEQ as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) <= to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::SLT as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) < to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::SGEQ as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
                (EvalVal::Bv { width: w1, val: a }, EvalVal::Bv { width: w2, val: b }) if w1 == w2 => {
                    EvalVal::Bool(to_signed(a, w1) >= to_signed(b, w2))
                }
                _ => EvalVal::Unknown,
            },
            k if k == DeclKind::SGT as u32 && arity == 2 => match (self.eval(arg(0)), self.eval(arg(1))) {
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

pub(super) unsafe fn eval_bv_fast<'ctx>(ctx: &'ctx Context, model: Z3_model, ast: Z3_ast) -> Option<Ast<'ctx>> {
    let EvalVal::Bv { width, val } = EVAL_MEMO.with(|cell| {
        let mut memo = cell.borrow_mut();
        let mut evaluator = FastEvaluator::new(ctx, model, &mut memo);
        evaluator.eval(ast)
    }) else {
        return None;
    };
    if width <= 64 {
        Some(Ast::mk_bv_u64(ctx, width, val as u64))
    } else {
        let decimal = CString::new(val.to_string()).unwrap();
        let sort = Sort::bitvec(ctx, width);
        Some(owned_ast(ctx, Z3_mk_numeral(ctx.z3_ctx, decimal.as_ptr(), sort.z3_sort)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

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
}
