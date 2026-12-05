// BSD 2-Clause License
//
// Copyright (c) 2019, 2020 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright
// notice, this list of conditions and the following disclaimer in the
// documentation and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

//! This module is a big set of primitive operations and builtins
//! which are implemented over the [crate::ir::Val] type. Most are not
//! exported directly but instead are exposed via the [Primops] struct
//! which contains all the primops (and is created using it's Default
//! instance). During initialization (via the [crate::init] module)
//! textual references to primops in the IR are replaced with direct
//! function pointers to their implementation in this module. The
//! [Unary], [Binary], and [Variadic] types are function pointers to
//! unary, binary, and other primops, which are contained within
//! [Primops].

#![allow(clippy::comparison_chain)]
#![allow(clippy::cognitive_complexity)]

use std::cmp::min;
use std::collections::HashMap;
use std::convert::{TryFrom, TryInto};
use std::ops::{Not, Shl, Shr};
use std::str::FromStr;

use crate::bitvector::b64::B64;
use crate::bitvector::BV;
use crate::error::ExecError;
use crate::executor::LocalFrame;
use crate::ir::{BitsSegment, Reset, UVal, Val, ELF_ENTRY};
use crate::primop_util::*;
use crate::smt::smtlib::*;
use crate::smt::*;
use crate::source_loc::SourceLoc;

pub mod float;
pub mod memory;
mod stable_pack;
pub(crate) mod sym_bits;
pub(crate) mod text;
mod vector_bits;
pub(crate) use vector_bits::lookup_bits;
pub(crate) mod vector_prefix;

#[cfg(test)]
mod primitive_operator_tests;
#[cfg(test)]
mod vector_bits_tests;

pub type Unary<B> = fn(Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError>;
pub type Binary<B> = fn(Val<B>, Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError>;

pub use effects::{binary_effect, const_primop_effect, effect, reset_effect, unary_effect, variadic_effect, Effect};
pub(crate) use effects::{binary_effect_name, unary_effect_name, variadic_effect_name};
mod effects;

/// 保留执行器使用的函数指针接口；纯度只由副作用分类表决定。
pub fn is_pure_unary<B: BV>(f: Unary<B>) -> bool {
    unary_effect(f) == Some(Effect::Pure)
}

/// 保留执行器使用的函数指针接口；未知函数仍不接受为纯原语。
pub fn is_pure_binary<B: BV>(f: Binary<B>) -> bool {
    binary_effect(f) == Some(Effect::Pure)
}
pub type Variadic<B> =
    fn(Vec<Val<B>>, solver: &mut Solver<B>, frame: &mut LocalFrame<B>, info: SourceLoc) -> Result<Val<B>, ExecError>;

#[allow(clippy::needless_range_loop)]
fn smt_mask_lower<V>(len: usize, mask_width: usize) -> Exp<V> {
    if len <= 64 {
        Exp::Bits64(B64::new(u64::MAX >> (64 - mask_width), len as u32))
    } else {
        let mut bitvec = vec![false; len];
        for i in 0..mask_width {
            bitvec[i] = true
        }
        Exp::Bits(bitvec)
    }
}

pub fn smt_zeros<V>(i: i128) -> Exp<V> {
    if i <= 64 {
        Exp::Bits64(B64::zeros(i as u32))
    } else {
        Exp::Bits(vec![false; i as usize])
    }
}

/* pub fn smt_zeros_sym<V>(i: Sym) -> Exp<V> {
    Exp::Bits(vec![false; i as usize])
} */

pub fn smt_ones<V>(i: i128) -> Exp<V> {
    if i <= 64 {
        Exp::Bits64(B64::ones(i as u32))
    } else {
        Exp::Bits(vec![true; i as usize])
    }
}

pub(crate) fn smt_u64_width<V>(value: u64, width: u32) -> Exp<V> {
    if width <= 64 {
        bits64(value, width)
    } else {
        Exp::ZeroExtend(width - 64, Box::new(bits64(value, 64)))
    }
}

// 用当前路径约束尝试把布尔表达式具体化为 true/false。
//
// 这里处理的是“条件”本身，而不是证明某个符号值等于唯一常数：
// one-of 约束下的 `num_elem <= vlen` 可能可证明为 true，
// 但 `num_elem == 2` 仍会保留为 symbolic，避免错误具体化。
//
// 返回值：
// - `Val::Bool(true)`：当前约束能证明 exp 恒真。
// - `Val::Bool(false)`：当前约束能证明 exp 恒假。
// - `Val::Symbolic(_)`：exp 仍可能真也可能假，或 solver 无法证明，保留为符号布尔值。
//
// 例：若已有 assert(num_elem == 1 | num_elem == 2 | num_elem == 4)，
// `0 < num_elem` 会返回 true，而 `num_elem == 2` 仍返回 symbolic。
fn try_concretize_bool_exp<B: BV>(exp: Exp<Sym>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let mut both = false;
    let value = if let Some(value) = solver.cached_bool_value(&exp)? {
        let opposite = if value { Exp::Not(Box::new(exp.clone())) } else { exp.clone() };
        match solver.check_sat_with_for_bool(&opposite, info) {
            SmtResult::Unsat => return Ok(Val::Bool(value)),
            SmtResult::Sat => {
                both = true;
                solver.define_const(exp, info)
            }
            SmtResult::Unproven(_) => solver.define_const(exp, info),
            SmtResult::Error(error) => return Err(ExecError::Smt(error)),
        }
    } else {
        match solver.check_sat_with_for_bool(&Exp::Not(Box::new(exp.clone())), info) {
            SmtResult::Unsat => return Ok(Val::Bool(true)),
            SmtResult::Sat => (),
            SmtResult::Unproven(crate::error::SmtError::DeferredQuery { .. }) if solver.region_queries_deferred() => (),
            SmtResult::Unproven(_) => {
                let sym = solver.define_const(exp, info);
                solver.note_bool_proof(sym, false);
                return Ok(Val::Symbolic(sym));
            }
            SmtResult::Error(error) => return Err(ExecError::Smt(error)),
        }
        match solver.check_sat_with_for_bool(&exp, info) {
            SmtResult::Unsat => return Ok(Val::Bool(false)),
            SmtResult::Sat => {
                both = true;
                solver.define_const(exp, info)
            }
            SmtResult::Unproven(_) => solver.define_const(exp, info),
            SmtResult::Error(error) => return Err(ExecError::Smt(error)),
        }
    };
    solver.note_bool_proof(value, both);
    Ok(Val::Symbolic(value))
}

pub(crate) fn concretize_proven_i128<B: BV>(
    value: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match value {
        Val::Symbolic(sym) => match proven_symbolic_i128(sym, solver, info) {
            Ok(Some(value)) => Ok(Val::I128(value)),
            Ok(None) => Ok(Val::Symbolic(sym)),
            Err(error) => Err(error),
        },
        value => Ok(value),
    }
}

fn panic_negative_nat_invariant(op: &str, value: i128) -> ! {
    panic!(
        "nat invariant violated in {}: current path proves a nat-like value equals {}. \
请与用户讨论：1) 上游是否漏加了 `>= 0` 约束；2) 该 primop 是否被错误地用于 signed int；\
3) proven_symbolic_i128 是否不该在这里具体化。",
        op, value
    )
}

// 这个 helper 故意只做一件事：
// nat-like 参数在 concretize_proven_i128 之后如果已经落成负数常量，就立刻 fail-stop。
// 还保持 symbolic 的情况继续走原调用点自己的 SymbolicLength / symbolic 分支。
fn panic_if_negative_concretized_nat<B: BV>(op: &str, value: &Val<B>) {
    match value {
        Val::I64(value) if *value < 0 => panic_negative_nat_invariant(op, i128::from(*value)),
        Val::I128(value) if *value < 0 => panic_negative_nat_invariant(op, *value),
        _ => (),
    }
}

macro_rules! unary_primop_copy {
    ($f:ident, $name:expr, $unwrap:path, $wrap:path, $concrete_op:path, $smt_op:path) => {
        unary_primop_copy!($f, $name, $unwrap, $wrap, $concrete_op, $smt_op, define_const);
    };
    ($f:ident, $name:expr, $unwrap:path, $wrap:path, $concrete_op:path, $smt_op:path, $define:ident) => {
        pub fn $f<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
            match replace_mixed_bits(x, solver, info)? {
                Val::Symbolic(x) => solver.$define($smt_op(Box::new(Exp::Var(x))), info).into(),
                $unwrap(x) => Ok($wrap($concrete_op(x))),
                _ => Err(ExecError::Type($name, info)),
            }
        }
    };
}

/// 表达式的位宽；位宽未知（例如非位向量）时返回 None。
fn exp_bit_width<B: BV>(exp: &Exp<Sym>, solver: &Solver<B>) -> Option<u32> {
    match exp {
        Exp::Var(sym) => solver.length(*sym),
        Exp::Bits(bits) => Some(bits.len() as u32),
        Exp::Bits64(bits) => Some(bits.len()),
        _ => None,
    }
}

/// 两个操作数位宽已知却不一致时返回类型错误，并带上算子名和 Sail 站点。
/// 区域内按具体值拆分的不可行臂会带来这种组合（例如 Sv48 的 36 位 vpn 对 Sv39 的 27 位掩码）；
/// 返回错误使该臂被拒绝并回到按守卫拆分，不把排序错误留给 Z3 的 C 错误处理（它直接结束进程）。
/// 翻译入口另有同样核对，作为绕过原语时的兜底。
fn check_same_width<B: BV>(
    op: &str,
    lhs: &Exp<Sym>,
    rhs: &Exp<Sym>,
    solver: &Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    if let (Some(left), Some(right)) = (exp_bit_width(lhs, solver), exp_bit_width(rhs, solver)) {
        if left != right {
            return Err(ExecError::Type(
                format!("{op} 的操作数位宽不一致：左 {left}，右 {right}；左 {lhs:?}，右 {rhs:?}"),
                info,
            ));
        }
    }
    Ok(())
}

macro_rules! binary_primop_copy {
    ($f:ident, $name:expr, $unwrap:path, $wrap:path, $concrete_op:path, $smt_op:path, $to_symbolic:path) => {
        binary_primop_copy!($f, $name, $unwrap, $wrap, $concrete_op, $smt_op, $to_symbolic, define_const);
    };
    ($f:ident, $name:expr, $unwrap:path, $wrap:path, $concrete_op:path, $smt_op:path, $to_symbolic:path, $define:ident) => {
        pub fn $f<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
            match (replace_mixed_bits(x, solver, info)?, replace_mixed_bits(y, solver, info)?) {
                (Val::Symbolic(x), Val::Symbolic(y)) => {
                    let (lhs, rhs) = (Exp::Var(x), Exp::Var(y));
                    check_same_width(&$name, &lhs, &rhs, solver, info)?;
                    solver.$define($smt_op(Box::new(lhs), Box::new(rhs)), info).into()
                }
                (Val::Symbolic(x), $unwrap(y)) => {
                    let (lhs, rhs) = (Exp::Var(x), $to_symbolic(y));
                    check_same_width(&$name, &lhs, &rhs, solver, info)?;
                    solver.$define($smt_op(Box::new(lhs), Box::new(rhs)), info).into()
                }
                ($unwrap(x), Val::Symbolic(y)) => {
                    let (lhs, rhs) = ($to_symbolic(x), Exp::Var(y));
                    check_same_width(&$name, &lhs, &rhs, solver, info)?;
                    solver.$define($smt_op(Box::new(lhs), Box::new(rhs)), info).into()
                }
                ($unwrap(x), $unwrap(y)) => Ok($wrap($concrete_op(x, y))),
                (_, _) => Err(ExecError::Type($name, info)),
            }
        }
    };
}

macro_rules! binary_primop {
    ($f:ident, $name:expr, $unwrap:path, $wrap:path, $concrete_op:path, $smt_op:path, $to_symbolic:path) => {
        pub fn $f<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
            match (replace_mixed_bits(x, solver, info)?, replace_mixed_bits(y, solver, info)?) {
                (Val::Symbolic(x), Val::Symbolic(y)) => {
                    try_concretize_bool_exp($smt_op(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), solver, info)
                }
                (Val::Symbolic(x), $unwrap(y)) => {
                    try_concretize_bool_exp($smt_op(Box::new(Exp::Var(x)), Box::new($to_symbolic(y))), solver, info)
                }
                ($unwrap(x), Val::Symbolic(y)) => {
                    try_concretize_bool_exp($smt_op(Box::new($to_symbolic(x)), Box::new(Exp::Var(y))), solver, info)
                }
                ($unwrap(x), $unwrap(y)) => Ok($wrap($concrete_op(&x, &y))),
                (_, _) => Err(ExecError::Type($name, info)),
            }
        }
    };
}

pub(crate) fn assume<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match x {
        Val::Symbolic(v) => {
            solver.add(Def::Assert(Exp::Var(v)));
            Ok(Val::Unit)
        }
        Val::Bool(b) => {
            if b {
                Ok(Val::Unit)
            } else {
                solver.add(Def::Assert(Exp::Bool(false)));
                Ok(Val::Unit)
            }
        }
        _ => Err(ExecError::Type(format!("assert {:?}", &x), info)),
    }
}

// If the assertion can succeed, it will
pub(crate) fn is_assertion<B: BV>(f: Binary<B>) -> bool {
    [optimistic_assert::<B> as Binary<B>, pessimistic_assert::<B> as Binary<B>]
        .iter()
        .any(|assertion| std::ptr::fn_addr_eq(f, *assertion))
}

pub(crate) fn optimistic_assert<B: BV>(
    x: Val<B>,
    message: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let _scope = crate::executor::stats::region_progress::QueryScope::enter("assertion");
    let message = match message {
        Val::String(message) => Some(message),
        _ => None,
    };
    if let Val::Symbolic(v) = &x {
        if solver.defer_symbolic_assertion(Exp::Var(*v), info) {
            return Ok(Val::Unit);
        }
    }

    match x {
        Val::Symbolic(v) => {
            let test_true = Box::new(Exp::Var(v));
            let can_be_true = solver.check_sat_with(&test_true, info).is_sat()?;
            if can_be_true {
                solver.add(Def::Assert(Exp::Var(v)));
                Ok(Val::Unit)
            } else {
                Err(ExecError::AssertionFailure(message, info))
            }
        }
        Val::Bool(b) => {
            if b {
                Ok(Val::Unit)
            } else {
                Err(ExecError::AssertionFailure(message, info))
            }
        }
        _ => Err(ExecError::Type(format!("optimistic_assert {:?}", &x), info)),
    }
}

// If the assertion can fail, it will
pub(crate) fn pessimistic_assert<B: BV>(
    x: Val<B>,
    message: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let _scope = crate::executor::stats::region_progress::QueryScope::enter("assertion");
    let message = match message {
        Val::String(message) => Some(message),
        _ => None,
    };
    if let Val::Symbolic(v) = &x {
        if solver.defer_symbolic_assertion(Exp::Var(*v), info) {
            return Ok(Val::Unit);
        }
    }

    match x {
        Val::Symbolic(v) => {
            let test_false = Exp::Not(Box::new(Exp::Var(v)));
            let can_be_false = solver.check_sat_with(&test_false, info).is_sat()?;
            if can_be_false {
                Err(ExecError::AssertionFailure(message, info))
            } else {
                Ok(Val::Unit)
            }
        }
        Val::Bool(b) => {
            if b {
                Ok(Val::Unit)
            } else {
                Err(ExecError::AssertionFailure(message, info))
            }
        }
        _ => Err(ExecError::Type(format!("pessimistic_assert {:?}", &x), info)),
    }
}

// Conversion functions

fn i64_to_i128<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match x {
        Val::I64(x) => Ok(Val::I128(i128::from(x))),
        Val::Bits(x) if x.len() == 64 => Ok(Val::I128(x.signed())),
        Val::Symbolic(x) => solver.define_const(Exp::SignExtend(64, Box::new(Exp::Var(x))), info).into(),
        _ => Err(ExecError::Type(format!("%i64->%i {:?}", &x), info)),
    }
}

/// 返回整数转换的可表示条件；执行器在转换前据此保留溢出路径。
pub(crate) fn integer_conversion_in_range<B: BV>(
    f: Unary<B>,
    value: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<Exp<Sym>>, ExecError> {
    let narrow = std::ptr::fn_addr_eq(f, i128_to_i64::<B> as Unary<B>);
    let signed = std::ptr::fn_addr_eq(f, sail_signed::<B> as Unary<B>);
    let unsigned = std::ptr::fn_addr_eq(f, sail_unsigned::<B> as Unary<B>);
    let op_u = std::ptr::fn_addr_eq(f, op_unsigned::<B> as Unary<B>);
    let op_s = std::ptr::fn_addr_eq(f, op_signed::<B> as Unary<B>);
    if !narrow && !signed && !unsigned && !op_u && !op_s {
        return Ok(None);
    }
    let value = replace_mixed_bits(value.clone(), solver, info)?;
    let Val::Symbolic(sym) = value else { return Ok(None) };
    let Some(width) = solver.length(sym) else { return Ok(None) };
    if narrow && width == 128 && solver.scalar_fits_i64(sym) {
        return Ok(None);
    }
    if narrow && solver.scalar_domain_within_i64(sym, info) {
        // `%i` 到 `%i64` 的窄化前先检查可表示性。精确有限域的每个值都能放入 i64 时，
        // 该检查已由结构化枚举证明，不能在延后区域退回到通用求解器。
        solver.note_finite_domain_use("finite_domain_i128_to_i64", info);
        return Ok(None);
    }
    let range = if narrow {
        assert_eq!(width, 128, "整数窄化的输入必须是 128 位");
        if !crate::config::RegionOptions::current().symbolic_scalar_resolver && solver.structural_fits_i64(sym) {
            return Ok(None);
        }
        Exp::Eq(
            Box::new(Exp::Var(sym)),
            Box::new(Exp::SignExtend(64, Box::new(Exp::Extract(63, 0, Box::new(Exp::Var(sym)))))),
        )
    } else if op_u && width > 64 {
        // 无符号机器整数允许全部 64 位模式，高位必须为零。
        Exp::Eq(
            Box::new(Exp::Extract(width - 1, 64, Box::new(Exp::Var(sym)))),
            Box::new(smt_zeros(i128::from(width - 64))),
        )
    } else if op_s && width > 64 {
        Exp::Eq(
            Box::new(Exp::SignExtend(width - 64, Box::new(Exp::Extract(63, 0, Box::new(Exp::Var(sym)))))),
            Box::new(Exp::Var(sym)),
        )
    } else if unsigned && width >= 128 {
        // i128 的无符号可表示值最大为 2^127 - 1。
        Exp::Eq(
            Box::new(Exp::Extract(width - 1, 127, Box::new(Exp::Var(sym)))),
            Box::new(smt_zeros(i128::from(width - 127))),
        )
    } else if signed && width > 128 {
        Exp::Eq(
            Box::new(Exp::Var(sym)),
            Box::new(Exp::SignExtend(width - 128, Box::new(Exp::Extract(127, 0, Box::new(Exp::Var(sym)))))),
        )
    } else {
        return Ok(None);
    };
    Ok(Some(range))
}

fn check_integer_conversion<B: BV>(
    f: Unary<B>,
    value: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    if let Some(in_range) = integer_conversion_in_range(f, value, solver, info)? {
        if !solver.range_check_handled(&in_range, info)
            && solver.check_sat_with_for_range(&Exp::Not(Box::new(in_range.clone())), info).is_sat()?
        {
            if !solver.check_sat_with_for_range(&in_range, info).is_sat()? {
                return Err(ExecError::Overflow);
            }
            return Err(ExecError::IntegerConversion(in_range, info));
        }
    }
    Ok(())
}

fn i128_to_i64<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    check_integer_conversion(i128_to_i64::<B>, &x, solver, info)?;
    match x {
        Val::I128(x) => match i64::try_from(x) {
            Ok(y) => Ok(Val::I64(y)),
            Err(_) => Err(ExecError::Overflow),
        },
        Val::Symbolic(x) => solver.define_const(Exp::Extract(63, 0, Box::new(Exp::Var(x))), info).into(),
        _ => Err(ExecError::Type(format!("%i->%i64 {:?}", &x), info)),
    }
}

// FIXME: The Sail->C compilation uses xs == NULL to check if a list
// is empty, so we replicate that here for now, but we should
// introduce a separate @is_empty operator instead.
pub(crate) fn op_eq<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (x, y) {
        (Val::List(xs), Val::List(ys)) => {
            if xs.len() != ys.len() {
                Ok(Val::Bool(false))
            } else if xs.is_empty() && ys.is_empty() {
                Ok(Val::Bool(true))
            } else {
                Err(ExecError::Type(format!("op_eq {:?} {:?}", &xs, &ys), info))
            }
        }
        (x, y) => eq_anything(x, y, solver, info),
    }
}

pub(crate) fn op_neq<B: BV>(
    x: Val<B>,
    y: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match (x, y) {
        (Val::List(xs), Val::List(ys)) => {
            if xs.len() != ys.len() {
                Ok(Val::Bool(true))
            } else if xs.is_empty() && ys.is_empty() {
                Ok(Val::Bool(false))
            } else {
                Err(ExecError::Type(format!("op_neq {:?} {:?}", &xs, &ys), info))
            }
        }
        (x, y) => neq_anything(x, y, solver, info),
    }
}

pub(crate) fn op_head<B: BV>(xs: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match xs {
        Val::List(mut xs) => match xs.pop() {
            Some(x) => Ok(x),
            None => Err(ExecError::Type(format!("op_head (list empty) {:?}", &xs), info)),
        },
        _ => Err(ExecError::Type(format!("op_head {:?}", &xs), info)),
    }
}

pub(crate) fn op_tail<B: BV>(xs: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match xs {
        Val::List(mut xs) => {
            xs.pop();
            Ok(Val::List(xs))
        }
        _ => Err(ExecError::Type(format!("op_tail {:?}", &xs), info)),
    }
}

pub(crate) fn op_is_empty<B: BV>(xs: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match xs {
        Val::List(xs) => Ok(Val::Bool(xs.is_empty())),
        _ => Err(ExecError::Type(format!("op_tail {:?}", &xs), info)),
    }
}

binary_primop!(op_lt, "op_lt".to_string(), Val::I64, Val::Bool, i64::lt, Exp::Bvslt, smt_i64);
binary_primop!(op_gt, "op_gt".to_string(), Val::I64, Val::Bool, i64::gt, Exp::Bvsgt, smt_i64);
binary_primop!(op_lteq, "op_lteq".to_string(), Val::I64, Val::Bool, i64::le, Exp::Bvsle, smt_i64);
binary_primop!(op_gteq, "op_gteq".to_string(), Val::I64, Val::Bool, i64::ge, Exp::Bvsge, smt_i64);
binary_primop_copy!(op_add, "op_add".to_string(), Val::I64, Val::I64, i64::wrapping_add, Exp::Bvadd, smt_i64);
binary_primop_copy!(op_sub, "op_sub".to_string(), Val::I64, Val::I64, i64::wrapping_sub, Exp::Bvsub, smt_i64);

pub(crate) fn bit_to_bool<B: BV>(bit: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match bit {
        Val::Bits(bit) => Ok(Val::Bool(bit == B::BIT_ONE)),
        Val::Symbolic(bit) => {
            solver.define_const(Exp::Eq(Box::new(Exp::Bits([true].to_vec())), Box::new(Exp::Var(bit))), info).into()
        }
        _ => Err(ExecError::Type(format!("bit_to_bool {:?}", &bit), info)),
    }
}

pub(crate) fn bool_to_bit<B: BV>(value: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match value {
        Val::Bool(true) => Ok(Val::Bits(B::BIT_ONE)),
        Val::Bool(false) => Ok(Val::Bits(B::BIT_ZERO)),
        Val::Symbolic(value) => solver
            .define_bitvector(
                Exp::Ite(
                    Box::new(Exp::Var(value)),
                    Box::new(Exp::Bits64(B64::BIT_ONE)),
                    Box::new(Exp::Bits64(B64::BIT_ZERO)),
                ),
                info,
            )
            .into(),
        _ => Err(ExecError::Type(format!("bool_to_bit {:?}", &value), info)),
    }
}

pub(crate) fn op_unsigned<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    check_integer_conversion(op_unsigned::<B>, &bits, solver, info)?;
    match bits {
        Val::Bits(bits) if bits.len() <= 64 => Ok(Val::I64(bits.unsigned() as i64)),
        Val::Bits(bits) => {
            if bits.len() - bits.leading_zeros() > 64 {
                return Err(ExecError::Overflow);
            }
            Ok(Val::I64(bits.slice(0, 64).unwrap().unsigned() as i64))
        }
        Val::Symbolic(bits) => match solver.length(bits) {
            Some(length) if length < 64 => {
                solver.define_const(Exp::ZeroExtend(64 - length, Box::new(Exp::Var(bits))), info).into()
            }
            Some(64) => Ok(Val::Symbolic(bits)),
            Some(_) => solver.define_const(Exp::Extract(63, 0, Box::new(Exp::Var(bits))), info).into(),
            None => Err(ExecError::Type(format!("op_unsigned {:?}", &bits), info)),
        },
        _ => Err(ExecError::Type(format!("op_unsigned {:?}", &bits), info)),
    }
}

pub(crate) fn op_signed<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    check_integer_conversion(op_signed::<B>, &bits, solver, info)?;
    match bits {
        Val::Bits(bits) if bits.len() <= 64 => Ok(Val::I64(bits.signed() as i64)),
        Val::Bits(bits) => {
            let low = bits.slice(0, 64).unwrap();
            if low.sign_extend(bits.len()) != bits {
                return Err(ExecError::Overflow);
            }
            Ok(Val::I64(low.signed() as i64))
        }
        Val::Symbolic(bits) => match solver.length(bits) {
            Some(length) if length < 64 => {
                solver.define_const(Exp::SignExtend(64 - length, Box::new(Exp::Var(bits))), info).into()
            }
            Some(64) => Ok(Val::Symbolic(bits)),
            Some(_) => solver.define_const(Exp::Extract(63, 0, Box::new(Exp::Var(bits))), info).into(),
            None => Err(ExecError::Type(format!("op_signed {:?}", &bits), info)),
        },
        _ => Err(ExecError::Type(format!("op_signed {:?}", &bits), info)),
    }
}

// Basic comparisons

unary_primop_copy!(not_bool, "not".to_string(), Val::Bool, Val::Bool, bool::not, Exp::Not);
binary_primop!(eq_int, "eq_int".to_string(), Val::I128, Val::Bool, i128::eq, Exp::Eq, smt_i128);
binary_primop!(eq_bool, "eq_bool".to_string(), Val::Bool, Val::Bool, bool::eq, Exp::Eq, Exp::Bool);
binary_primop!(lteq_int, "lteq".to_string(), Val::I128, Val::Bool, i128::le, Exp::Bvsle, smt_i128);
binary_primop!(gteq_int, "gteq".to_string(), Val::I128, Val::Bool, i128::ge, Exp::Bvsge, smt_i128);
binary_primop!(lt_int, "lt".to_string(), Val::I128, Val::Bool, i128::lt, Exp::Bvslt, smt_i128);
binary_primop!(gt_int, "gt".to_string(), Val::I128, Val::Bool, i128::gt, Exp::Bvsgt, smt_i128);

/// `<_u`/`<=_u`/`>_u`/`>=_u`/`<_s`/`<=_s`/`>_s`/`>=_s` 的位向量比较内核。
///
/// Sail 把这些算子编译为 `unsigned(x) op unsigned(y)`（IR 函数
/// `zz8operatorz0zI_uz9` 等），经 `sail_unsigned`/`sail_signed` 转成 %i（i128）
/// 再用整数比较。但无符号 128 位值无法用 i128 表示（`sail_unsigned` 对
/// length >= 128 直接断言失败），AMOCAS.Q 路径的 AMOMINU/AMOMAXU 因此必然 panic。
///
/// 修复方式是同宽位向量的比较不经 %i 往返，直接在原宽位向量上发
/// `Bvult/Bvule/Bvugt/Bvuge`（无符号）或 `Bvslt/Bvsle/Bvsgt/Bvsge`（有符号），
/// 与旧实现严格等价：
/// - 无符号：旧实现零扩展到 128 位后做 `Bvslt`，扩展后两值均落在 [0, 2^n)
///   的非负区间，有符号比较与无符号比较一致，即等于 n 位 `Bvult`；
/// - 有符号：符号扩展保序，128 位 `Bvslt` 上的序与 n 位 `Bvslt` 相同。
/// n < 128 时与旧实现逐一致；n >= 128 时旧实现必 panic（无符号）或表示受限，
/// 新实现给出唯一正确的位向量语义。
#[derive(Clone, Copy)]
enum BitsCmp {
    LtU,
    LeU,
    GtU,
    GeU,
    LtS,
    LeS,
    GtS,
    GeS,
}

impl BitsCmp {
    fn name(self) -> &'static str {
        match self {
            BitsCmp::LtU => "<_u",
            BitsCmp::LeU => "<=_u",
            BitsCmp::GtU => ">_u",
            BitsCmp::GeU => ">=_u",
            BitsCmp::LtS => "<_s",
            BitsCmp::LeS => "<=_s",
            BitsCmp::GtS => ">_s",
            BitsCmp::GeS => ">=_s",
        }
    }

    fn exp(self, lhs: Box<Exp<Sym>>, rhs: Box<Exp<Sym>>) -> Exp<Sym> {
        match self {
            BitsCmp::LtU => Exp::Bvult(lhs, rhs),
            BitsCmp::LeU => Exp::Bvule(lhs, rhs),
            BitsCmp::GtU => Exp::Bvugt(lhs, rhs),
            BitsCmp::GeU => Exp::Bvuge(lhs, rhs),
            BitsCmp::LtS => Exp::Bvslt(lhs, rhs),
            BitsCmp::LeS => Exp::Bvsle(lhs, rhs),
            BitsCmp::GtS => Exp::Bvsgt(lhs, rhs),
            BitsCmp::GeS => Exp::Bvsge(lhs, rhs),
        }
    }

    fn unsigned(self) -> bool {
        matches!(self, BitsCmp::LtU | BitsCmp::LeU | BitsCmp::GtU | BitsCmp::GeU)
    }

    fn holds(self, ordering: std::cmp::Ordering) -> bool {
        match self {
            BitsCmp::LtU | BitsCmp::LtS => ordering == std::cmp::Ordering::Less,
            BitsCmp::LeU | BitsCmp::LeS => ordering != std::cmp::Ordering::Greater,
            BitsCmp::GtU | BitsCmp::GtS => ordering == std::cmp::Ordering::Greater,
            BitsCmp::GeU | BitsCmp::GeS => ordering != std::cmp::Ordering::Less,
        }
    }
}

fn bits_compare<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    cmp: BitsCmp,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let lhs = replace_mixed_bits(lhs, solver, info)?;
    let rhs = replace_mixed_bits(rhs, solver, info)?;
    match (lhs, rhs) {
        (Val::Bits(lhs), Val::Bits(rhs)) => {
            if lhs.len() != rhs.len() {
                return Err(ExecError::Type(
                    format!("bits_compare {} (length mismatch) {} {}", cmp.name(), lhs.len(), rhs.len()),
                    info,
                ));
            }
            let ordering = if cmp.unsigned() { lhs.unsigned_cmp(rhs) } else { lhs.signed().cmp(&rhs.signed()) };
            Ok(Val::Bool(cmp.holds(ordering)))
        }
        (Val::Symbolic(lhs), Val::Symbolic(rhs)) => match (solver.length(lhs), solver.length(rhs)) {
            (Some(lhs_len), Some(rhs_len)) if lhs_len == rhs_len => {
                try_concretize_bool_exp(cmp.exp(Box::new(Exp::Var(lhs)), Box::new(Exp::Var(rhs))), solver, info)
            }
            (lhs_len, rhs_len) => Err(ExecError::Type(
                format!("bits_compare {} (length mismatch) {:?} {:?}", cmp.name(), &lhs_len, &rhs_len),
                info,
            )),
        },
        (Val::Bits(lhs), Val::Symbolic(rhs)) => match solver.length(rhs) {
            Some(rhs_len) if rhs_len == lhs.len() => {
                try_concretize_bool_exp(cmp.exp(Box::new(smt_sbits(lhs)), Box::new(Exp::Var(rhs))), solver, info)
            }
            rhs_len => Err(ExecError::Type(
                format!("bits_compare {} (length mismatch) {:?} {:?}", cmp.name(), &Some(lhs.len()), &rhs_len),
                info,
            )),
        },
        (Val::Symbolic(lhs), Val::Bits(rhs)) => match solver.length(lhs) {
            Some(lhs_len) if lhs_len == rhs.len() => {
                try_concretize_bool_exp(cmp.exp(Box::new(Exp::Var(lhs)), Box::new(smt_sbits(rhs))), solver, info)
            }
            lhs_len => Err(ExecError::Type(
                format!("bits_compare {} (length mismatch) {:?} {:?}", cmp.name(), &lhs_len, &Some(rhs.len())),
                info,
            )),
        },
        (lhs, rhs) => Err(ExecError::Type(format!("bits_compare {} {:?} {:?}", cmp.name(), &lhs, &rhs), info)),
    }
}

pub fn lt_bits_u<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::LtU, solver, info)
}

pub fn lteq_bits_u<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::LeU, solver, info)
}

pub fn gt_bits_u<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::GtU, solver, info)
}

pub fn gteq_bits_u<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::GeU, solver, info)
}

pub fn lt_bits_s<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::LtS, solver, info)
}

pub fn lteq_bits_s<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::LeS, solver, info)
}

pub fn gt_bits_s<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::GtS, solver, info)
}

pub fn gteq_bits_s<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    bits_compare(lhs, rhs, BitsCmp::GeS, solver, info)
}

pub fn and_bool<B: BV>(lhs: Val<B>, rhs: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (lhs, rhs) {
        (Val::Bool(false), _) => Ok(Val::Bool(false)),
        (_, Val::Bool(false)) => Ok(Val::Bool(false)),
        (Val::Bool(true), rhs) => Ok(rhs),
        (lhs, Val::Bool(true)) => Ok(lhs),
        (Val::Symbolic(x), Val::Symbolic(y)) => {
            solver.define_const(Exp::And(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), info).into()
        }
        (lhs, rhs) => Err(ExecError::Type(format!("and_bool {:?} {:?}", lhs, rhs), info)),
    }
}

pub fn or_bool<B: BV>(lhs: Val<B>, rhs: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (lhs, rhs) {
        (Val::Bool(true), _) => Ok(Val::Bool(true)),
        (_, Val::Bool(true)) => Ok(Val::Bool(true)),
        (Val::Bool(false), rhs) => Ok(rhs),
        (lhs, Val::Bool(false)) => Ok(lhs),
        (Val::Symbolic(x), Val::Symbolic(y)) => {
            solver.define_const(Exp::Or(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), info).into()
        }
        (lhs, rhs) => Err(ExecError::Type(format!("or_bool {:?} {:?}", lhs, rhs), info)),
    }
}

fn abs_int<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match x {
        Val::I128(x) => match x.checked_abs() {
            Some(x) => Ok(Val::I128(x)),
            None => Err(ExecError::Overflow),
        },
        Val::Symbolic(x) => {
            let y = solver.fresh();
            solver.add(Def::DefineConst(
                y,
                Exp::Ite(
                    Box::new(Exp::Bvslt(Box::new(Exp::Var(x)), Box::new(smt_i128(0)))),
                    Box::new(Exp::Bvneg(Box::new(Exp::Var(x)))),
                    Box::new(Exp::Var(x)),
                ),
            ));
            Ok(Val::Symbolic(y))
        }
        _ => Err(ExecError::Type(format!("abs_int {:?}", &x), info)),
    }
}

// Arithmetic operations

fn ediv_i128<V: Clone>(x: Box<Exp<V>>, y: Box<Exp<V>>) -> Exp<V> {
    Exp::Ite(
        Box::new(Exp::Bvslt(Box::new(Exp::Bvsrem(x.clone(), y.clone())), Box::new(smt_i128(0)))),
        Box::new(Exp::Ite(
            Box::new(Exp::Bvsgt(y.clone(), Box::new(smt_i128(0)))),
            Box::new(Exp::Bvsub(Box::new(Exp::Bvsdiv(x.clone(), y.clone())), Box::new(smt_i128(1)))),
            Box::new(Exp::Bvadd(Box::new(Exp::Bvsdiv(x.clone(), y.clone())), Box::new(smt_i128(1)))),
        )),
        Box::new(Exp::Bvsdiv(x, y)),
    )
}

fn emod_i128<V: Clone>(x: Box<Exp<V>>, y: Box<Exp<V>>) -> Exp<V> {
    let srem = Box::new(Exp::Bvsrem(x, y.clone()));
    Exp::Ite(
        Box::new(Exp::Bvslt(srem.clone(), Box::new(smt_i128(0)))),
        Box::new(Exp::Ite(
            Box::new(Exp::Bvslt(y.clone(), Box::new(smt_i128(0)))),
            Box::new(Exp::Bvsub(srem.clone(), y.clone())),
            Box::new(Exp::Bvadd(srem.clone(), y)),
        )),
        srem,
    )
}

binary_primop_copy!(sub_int, "sub_int".to_string(), Val::I128, Val::I128, i128::wrapping_sub, Exp::Bvsub, smt_i128);
binary_primop_copy!(mult_int, "mult_int".to_string(), Val::I128, Val::I128, i128::wrapping_mul, Exp::Bvmul, smt_i128);
unary_primop_copy!(neg_int, "neg_int".to_string(), Val::I128, Val::I128, i128::wrapping_neg, Exp::Bvneg);
binary_primop_copy!(tdiv_int, "tdiv_int".to_string(), Val::I128, Val::I128, i128::wrapping_div, Exp::Bvsdiv, smt_i128);
binary_primop_copy!(
    ediv_int,
    "ediv_int".to_string(),
    Val::I128,
    Val::I128,
    i128::wrapping_div_euclid,
    ediv_i128,
    smt_i128
);
binary_primop_copy!(tmod_int, "tmod_int".to_string(), Val::I128, Val::I128, i128::wrapping_rem, Exp::Bvsrem, smt_i128);
binary_primop_copy!(
    emod_int,
    "emod_int".to_string(),
    Val::I128,
    Val::I128,
    i128::wrapping_rem_euclid,
    emod_i128,
    smt_i128
);
binary_primop_copy!(shl_int, "shl_int".to_string(), Val::I128, Val::I128, i128::shl, Exp::Bvshl, smt_i128);
binary_primop_copy!(shr_int, "shr_int".to_string(), Val::I128, Val::I128, i128::shr, Exp::Bvashr, smt_i128);
binary_primop_copy!(shl_mach_int, "shl_mach_int".to_string(), Val::I64, Val::I64, i64::shl, Exp::Bvshl, smt_i64);
binary_primop_copy!(shr_mach_int, "shr_mach_int".to_string(), Val::I64, Val::I64, i64::shr, Exp::Bvashr, smt_i64);
binary_primop_copy!(udiv_int, "udiv_int".to_string(), Val::I128, Val::I128, i128::wrapping_div, Exp::Bvudiv, smt_i128);

pub(crate) fn add_int<B: BV>(
    x: Val<B>,
    y: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match (x, y) {
        (Val::Symbolic(x), Val::Symbolic(y)) => {
            solver.define_const(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), info).into()
        }
        (Val::Symbolic(x), Val::I128(y)) => {
            if y != 0 {
                solver.define_const(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(smt_i128(y))), info).into()
            } else {
                Ok(Val::Symbolic(x))
            }
        }
        (Val::I128(x), Val::Symbolic(y)) => {
            if x != 0 {
                solver.define_const(Exp::Bvadd(Box::new(smt_i128(x)), Box::new(Exp::Var(y))), info).into()
            } else {
                Ok(Val::Symbolic(y))
            }
        }
        (Val::I128(x), Val::I128(y)) => Ok(Val::I128(i128::wrapping_add(x, y))),
        (x, y) => Err(ExecError::Type(format!("add_int {:?} {:?}", &x, &y), info)),
    }
}

macro_rules! symbolic_compare {
    ($op: path, $x: expr, $y: expr, $solver: ident) => {{
        let z = $solver.fresh();
        $solver
            .add(Def::DefineConst(z, Exp::Ite(Box::new($op(Box::new($x), Box::new($y))), Box::new($x), Box::new($y))));
        Ok(Val::Symbolic(z))
    }};
}

fn max_int<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let x = concretize_proven_i128(x, solver, info)?;
    let y = concretize_proven_i128(y, solver, info)?;
    match (x, y) {
        (Val::I128(x), Val::I128(y)) => Ok(Val::I128(i128::max(x, y))),
        (Val::I128(x), Val::Symbolic(y)) => symbolic_compare!(Exp::Bvsgt, smt_i128(x), Exp::Var(y), solver),
        (Val::Symbolic(x), Val::I128(y)) => symbolic_compare!(Exp::Bvsgt, Exp::Var(x), smt_i128(y), solver),
        (Val::Symbolic(x), Val::Symbolic(y)) => symbolic_compare!(Exp::Bvsgt, Exp::Var(x), Exp::Var(y), solver),
        (x, y) => Err(ExecError::Type(format!("max_int {:?} {:?}", &x, &y), info)),
    }
}

fn min_int<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let x = concretize_proven_i128(x, solver, info)?;
    let y = concretize_proven_i128(y, solver, info)?;
    match (x, y) {
        (Val::I128(x), Val::I128(y)) => Ok(Val::I128(i128::min(x, y))),
        (Val::I128(x), Val::Symbolic(y)) => symbolic_compare!(Exp::Bvslt, smt_i128(x), Exp::Var(y), solver),
        (Val::Symbolic(x), Val::I128(y)) => symbolic_compare!(Exp::Bvslt, Exp::Var(x), smt_i128(y), solver),
        (Val::Symbolic(x), Val::Symbolic(y)) => symbolic_compare!(Exp::Bvslt, Exp::Var(x), Exp::Var(y), solver),
        (x, y) => Err(ExecError::Type(format!("max_int {:?} {:?}", &x, &y), info)),
    }
}

fn pow2<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let x = concretize_proven_i128(x, solver, info)?;
    panic_if_negative_concretized_nat("pow2", &x);
    match x {
        Val::I128(x) => Ok(Val::I128(1 << x)),
        Val::Symbolic(x) => solver.define_const(Exp::Bvshl(Box::new(smt_i128(1)), Box::new(Exp::Var(x))), info).into(),
        _ => Err(ExecError::Type(format!("pow2 {:?}", &x), info)),
    }
}

fn pow_int<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let y = concretize_proven_i128(y, solver, info)?;
    match (x, y) {
        (_, Val::Symbolic(_)) => Err(ExecError::SymbolicLength("pow_int", info)),
        (Val::I128(x), Val::I128(y)) => Ok(Val::I128(x.pow(y.try_into().map_err(|_| ExecError::Overflow)?))),
        (Val::Symbolic(base), Val::I128(exp)) => {
            let exp = u32::try_from(exp).map_err(|_| ExecError::Overflow)?;
            if exp == 0 {
                return Ok(Val::I128(1));
            }
            let mut exponent = exp;
            // 使用声明与等式保持 Z3 中间乘积共享，不能用会被内联化简的 DefineConst。
            // 推演保存点提交时给等式补臂条件；记录输出按纯计算区间展开依赖。
            let mut power = base;
            let mut acc = None;
            while exponent > 0 {
                if exponent & 1 == 1 {
                    acc = Some(match acc {
                        Some(value) => {
                            let product = solver.declare_const(smtlib::Ty::BitVec(128), info);
                            solver.assert(Exp::Eq(
                                Box::new(Exp::Var(product)),
                                Box::new(Exp::Bvmul(Box::new(Exp::Var(value)), Box::new(Exp::Var(power)))),
                            ));
                            product
                        }
                        None => power,
                    });
                }
                exponent >>= 1;
                if exponent > 0 {
                    let square = solver.declare_const(smtlib::Ty::BitVec(128), info);
                    solver.assert(Exp::Eq(
                        Box::new(Exp::Var(square)),
                        Box::new(Exp::Bvmul(Box::new(Exp::Var(power)), Box::new(Exp::Var(power)))),
                    ));
                    power = square;
                }
            }
            Ok(Val::Symbolic(acc.unwrap()))
        }
        (x, y) => Err(ExecError::Type(format!("pow_int {:?} {:?}", &x, &y), info)),
    }
}

fn sub_nat<B: BV>(x: Val<B>, y: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let x = concretize_proven_i128(x, solver, info)?;
    let y = concretize_proven_i128(y, solver, info)?;
    match (x, y) {
        (Val::I128(x), Val::I128(y)) => Ok(Val::I128(i128::max(x - y, 0))),
        (Val::I128(x), Val::Symbolic(y)) => {
            symbolic_compare!(Exp::Bvsgt, Exp::Bvsub(Box::new(smt_i128(x)), Box::new(Exp::Var(y))), smt_i128(0), solver)
        }
        (Val::Symbolic(x), Val::I128(y)) => {
            symbolic_compare!(Exp::Bvsgt, Exp::Bvsub(Box::new(Exp::Var(x)), Box::new(smt_i128(y))), smt_i128(0), solver)
        }
        (Val::Symbolic(x), Val::Symbolic(y)) => {
            symbolic_compare!(Exp::Bvsgt, Exp::Bvsub(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), smt_i128(0), solver)
        }
        (x, y) => Err(ExecError::Type(format!("sub_nat {:?} {:?}", &x, &y), info)),
    }
}

// Bitvector operations

pub(crate) fn length<B: BV>(x: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match x {
        Val::SymBits { len, .. } | Val::VectorPrefix { len, .. } => Ok(Val::Symbolic(len)),
        Val::Guarded(guard, values) => {
            let yes = guarded_comparison_arm(guard, length(values.0, solver, info), info)?;
            let no = guarded_comparison_arm(guard, length(values.1, solver, info), info)?;
            crate::primop_util::build_ite(guard, &yes, &no, solver, info)
        }
        Val::Symbolic(v) => match solver.length(v) {
            Some(len) => Ok(Val::I128(i128::from(len))),
            None => Err(ExecError::Type(format!("length (solver cannot determine length) {:?}", &v), info)),
        },
        Val::Bits(bv) => Ok(Val::I128(bv.len_i128())),
        Val::MixedBits(segments) => Ok(Val::I128(
            segments.iter().try_fold(0, |n, segment| Ok(n + i128::from(segment_length(segment, solver, info)?)))?,
        )),
        Val::Vector(v) => Ok(Val::I128(v.len() as i128)),
        Val::OverlayVector(v) => Ok(Val::I128(v.base.len() as i128)),
        _ => Err(ExecError::Type(format!("length {:?}", &x), info)),
    }
}

pub(crate) fn eq_bits<B: BV>(
    x: Val<B>,
    y: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if matches!(x, Val::Guarded(..)) || matches!(y, Val::Guarded(..)) {
        return compare_guarded(x, y, solver, info, eq_bits);
    }
    equal_bits(x, y, "eq_bits", true, solver, info)
}

fn equal_bits<B: BV>(
    x: Val<B>,
    y: Val<B>,
    operation: &str,
    prove: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&x) || sym_bits::is_dynamic(&y) {
        return sym_bits::compare(&x, &y, Some(operation), solver, info);
    }
    check_fixed_bit_widths(&x, &y, operation, solver, info)?;
    let x = replace_mixed_bits(x, solver, info)?;
    let y = replace_mixed_bits(y, solver, info)?;
    if let (Val::Bits(x), Val::Bits(y)) = (&x, &y) {
        return Ok(Val::Bool(x == y));
    }
    let exp = Exp::Eq(Box::new(smt_value(&x, info)?), Box::new(smt_value(&y, info)?));
    if prove {
        try_concretize_bool_exp(exp, solver, info)
    } else if let Some(value) = solver.structural_bool(&exp) {
        Ok(Val::Bool(value))
    } else {
        Ok(Val::Symbolic(solver.define_const(exp, info)))
    }
}

pub(crate) fn neq_bits<B: BV>(
    x: Val<B>,
    y: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if matches!(x, Val::Guarded(..)) || matches!(y, Val::Guarded(..)) {
        return compare_guarded(x, y, solver, info, neq_bits);
    }
    not_bool(equal_bits(x, y, "neq_bits", true, solver, info)?, solver, info)
}

pub(crate) fn bits_comparison_guard<B: BV>(
    x: Val<B>,
    y: Val<B>,
    unequal: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let value = equal_bits(x, y, if unequal { "neq_bits" } else { "eq_bits" }, false, solver, info)?;
    if unequal {
        not_bool(value, solver, info)
    } else {
        Ok(value)
    }
}
unary_primop_copy!(not_fixed_bits, "not_bits".to_string(), Val::Bits, Val::Bits, B::not, Exp::Bvnot, define_bitvector);
pub fn not_bits<B: BV>(value: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&value) {
        sym_bits::bit_not(&value, solver, info)
    } else {
        not_fixed_bits(value, solver, info)
    }
}

fn check_fixed_bit_widths<B: BV>(
    left: &Val<B>,
    right: &Val<B>,
    operation: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    if length_bits(left, solver, info)? != length_bits(right, solver, info)? {
        return Err(sym_bits::length_or_range_error(operation, info));
    }
    Ok(())
}

macro_rules! sym_bit_binop {
    ($name:ident, $fixed:ident, $op:ident, $modular:expr) => {
        pub fn $name<B: BV>(
            x: Val<B>,
            y: Val<B>,
            solver: &mut Solver<B>,
            info: SourceLoc,
        ) -> Result<Val<B>, ExecError> {
            if sym_bits::is_dynamic(&x) || sym_bits::is_dynamic(&y) {
                sym_bits::bit_binary(&x, &y, Exp::$op, $modular, stringify!($name), solver, info)
            } else {
                check_fixed_bit_widths(&x, &y, stringify!($name), solver, info)?;
                $fixed(x, y, solver, info)
            }
        }
    };
}

sym_bit_binop!(xor_bits, xor_fixed_bits, Bvxor, false);
sym_bit_binop!(or_bits, or_fixed_bits, Bvor, false);
sym_bit_binop!(and_bits, and_fixed_bits, Bvand, false);
sym_bit_binop!(add_bits, add_fixed_bits, Bvadd, true);
sym_bit_binop!(sub_bits, sub_fixed_bits, Bvsub, true);
sym_bit_binop!(mul_bits, mul_fixed_bits, Bvmul, true);

fn concrete_mul_bits<B: BV>(x: B, y: B) -> B {
    // 乘积按位宽截断。符号位的解释不影响低位乘积。
    let width = x.len();
    if width <= 128 {
        return B::zeros(width).add_i128(x.signed().wrapping_mul(y.signed()));
    }
    let to_unsigned = |bv: B| {
        let mut bytes = vec![0_u8; (width as usize).div_ceil(8)];
        for (index, bit) in bv.to_vec().into_iter().enumerate() {
            bytes[index / 8] |= u8::from(bit) << (index % 8);
        }
        num_bigint::BigUint::from_bytes_le(&bytes)
    };
    let product = to_unsigned(x) * to_unsigned(y);
    let bits: Vec<_> = (0..width).map(|index| product.bit(u64::from(index))).collect();
    model_bits_to_bv(&bits).expect("乘积截断位宽必须能用操作数的位向量类型表示")
}

binary_primop_copy!(
    mul_fixed_bits,
    "mul_bits".to_string(),
    Val::Bits,
    Val::Bits,
    concrete_mul_bits,
    Exp::Bvmul,
    smt_sbits,
    define_bitvector
);

binary_primop_copy!(
    xor_fixed_bits,
    "xor_bits".to_string(),
    Val::Bits,
    Val::Bits,
    B::bitxor,
    Exp::Bvxor,
    smt_sbits,
    define_bitvector
);
binary_primop_copy!(
    or_fixed_bits,
    "or_bits".to_string(),
    Val::Bits,
    Val::Bits,
    B::bitor,
    Exp::Bvor,
    smt_sbits,
    define_bitvector
);
binary_primop_copy!(
    and_fixed_bits,
    "and_bits".to_string(),
    Val::Bits,
    Val::Bits,
    B::bitand,
    Exp::Bvand,
    smt_sbits,
    define_bitvector
);
binary_primop_copy!(
    add_fixed_bits,
    "add_bits".to_string(),
    Val::Bits,
    Val::Bits,
    B::add,
    Exp::Bvadd,
    smt_sbits,
    define_bitvector
);
binary_primop_copy!(
    sub_fixed_bits,
    "sub_bits".to_string(),
    Val::Bits,
    Val::Bits,
    B::sub,
    Exp::Bvsub,
    smt_sbits,
    define_bitvector
);

fn add_bits_int<B: BV>(bits: Val<B>, n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) {
        return sym_bits::add_int(&bits, &n, Exp::Bvadd, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    if length_bits(&bits, solver, info)? == 0 {
        return Ok(bits);
    }
    match (bits, n) {
        (Val::Bits(bits), Val::I128(n)) => Ok(Val::Bits(bits.add_i128(n))),
        (Val::Symbolic(bits), Val::I128(n)) => {
            let result = solver.fresh();
            let len = match solver.length(bits) {
                Some(len) => len,
                None => {
                    return Err(ExecError::Type(
                        format!("add_bits_int (solver cannot determine length) {:?} {:?}", &bits, &n),
                        info,
                    ))
                }
            };
            solver.add(Def::DefineConst(
                result,
                Exp::Bvadd(Box::new(Exp::Var(bits)), Box::new(smt_int_to_bits(smt_i128(n), len))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (Val::Bits(bits), Val::Symbolic(n)) => {
            let result = solver.fresh();
            solver.add(Def::DefineConst(
                result,
                Exp::Bvadd(Box::new(smt_sbits(bits)), Box::new(smt_int_to_bits(Exp::Var(n), bits.len()))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (Val::Symbolic(bits), Val::Symbolic(n)) => {
            let result = solver.fresh();
            let len = match solver.length(bits) {
                Some(len) => len,
                None => {
                    return Err(ExecError::Type(
                        format!("add_bits_int (solver cannot determine length) {:?} {:?}", &bits, &n),
                        info,
                    ))
                }
            };
            solver.add(Def::DefineConst(
                result,
                Exp::Bvadd(Box::new(Exp::Var(bits)), Box::new(smt_int_to_bits(Exp::Var(n), len))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (bits, n) => Err(ExecError::Type(format!("add_bits_int {:?} {:?}", &bits, &n), info)),
    }
}

fn sub_bits_int<B: BV>(bits: Val<B>, n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) {
        return sym_bits::add_int(&bits, &n, Exp::Bvsub, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    if length_bits(&bits, solver, info)? == 0 {
        return Ok(bits);
    }
    match (bits, n) {
        (Val::Bits(bits), Val::I128(n)) => Ok(Val::Bits(bits.sub_i128(n))),
        (Val::Symbolic(bits), Val::I128(n)) => {
            let result = solver.fresh();
            let len = match solver.length(bits) {
                Some(len) => len,
                None => {
                    return Err(ExecError::Type(
                        format!("sub_bits_int (solver cannot determine length) {:?} {:?}", &bits, &n),
                        info,
                    ))
                }
            };
            solver.add(Def::DefineConst(
                result,
                Exp::Bvsub(Box::new(Exp::Var(bits)), Box::new(smt_int_to_bits(smt_i128(n), len))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (Val::Bits(bits), Val::Symbolic(n)) => {
            let result = solver.fresh();
            solver.add(Def::DefineConst(
                result,
                Exp::Bvsub(Box::new(smt_sbits(bits)), Box::new(smt_int_to_bits(Exp::Var(n), bits.len()))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (Val::Symbolic(bits), Val::Symbolic(n)) => {
            let result = solver.fresh();
            let len = match solver.length(bits) {
                Some(len) => len,
                None => {
                    return Err(ExecError::Type(
                        format!("sub_bits_int (solver cannot determine length) {:?} {:?}", &bits, &n),
                        info,
                    ))
                }
            };
            solver.add(Def::DefineConst(
                result,
                Exp::Bvsub(Box::new(Exp::Var(bits)), Box::new(smt_int_to_bits(Exp::Var(n), len))),
            ));
            solver.mark_bitvector(result);
            Ok(Val::Symbolic(result))
        }
        (bits, n) => Err(ExecError::Type(format!("sub_bits_int {:?} {:?}", &bits, &n), info)),
    }
}

fn smt_i128_width<V>(value: i128, width: u32) -> Option<Exp<V>> {
    if width == 0 {
        return None;
    }
    if width < 128 && value >= 0 && value >= (1_i128 << width) {
        return None;
    }

    if width <= 64 {
        Some(Exp::Bits64(B64::get_slice_int(width, value, 0)))
    } else {
        let mut bits = vec![false; width as usize];
        for i in 0..width {
            if (value >> i & 1) == 1 {
                bits[i as usize] = true;
            }
        }
        Some(Exp::Bits(bits))
    }
}

/// 把模型里的位向量按二进制补码还原成 i128，是 `smt_i128_width` 的逆运算。
pub(crate) fn i128_from_model_bits(bits: &[bool]) -> Option<i128> {
    let width = bits.len();
    if width == 0 || width > 128 {
        return None;
    }
    let mut value: i128 = 0;
    for (index, bit) in bits.iter().enumerate() {
        if *bit {
            value |= 1_i128 << index
        }
    }
    // 位宽不足 128 时最高位是符号位，需要手工符号扩展。
    if width < 128 && bits[width - 1] {
        value |= -1_i128 << width
    }
    Some(value)
}

/// 只有当前路径约束已经把 `sym` 钉成唯一常量时，才把它具体化成 i128。
///
/// 判定方式是"取一个模型值 `v`，再问 solver `sym != v` 是否不可满足"：不可满足说明所有
/// 可行模型都必须让 `sym == v`，可以安全具体化；可满足说明还存在别的取值，必须保持符号量。
/// 整个判定固定只用 1 次 check-sat + 1 次模型求值 + 1 次 check-sat-assuming。
///
/// 历史实现是逐个枚举候选常量（72 个常用值再加上 `0..=512` 的全部整数）各问一次 solver。
/// 对向量元素这类永远证明不出唯一值的符号量，那 515 次查询全部落空；而 `max_int`/`min_int`
/// 要对两个参数各做一次，于是逐 lane 的 `max(signed(a), signed(b))` 一次就是上千次 check-sat，
/// 实测让 VMIN/VMAX 这几条指令的路径撞满 30m 单路径预算。改成模型法后不再受候选集合限制，
/// 超过 512 或很大的负数同样能被证明。
pub(crate) fn proven_symbolic_i128<B: BV>(
    sym: Sym,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<i128>, ExecError> {
    proven_symbolic_i128_in_scope(sym, solver, info, false)
}

fn proven_symbolic_i128_in_scope<B: BV>(
    sym: Sym,
    solver: &mut Solver<B>,
    info: SourceLoc,
    persist: bool,
) -> Result<Option<i128>, ExecError> {
    let Some(width) = solver.length(sym) else { return Ok(None) };
    use crate::smt::FiniteDomain;
    let domain = solver.resolve_scalar_in_scope(sym, info, persist);
    match &domain {
        FiniteDomain::Known(values) | FiniteDomain::Bounded(values) if values.len() == 1 => {
            if matches!(&domain, FiniteDomain::Bounded(_)) && !solver.region_queries_deferred() {
                // 单值上界只证明取值。可查询的普通路径仍沿用前缀可行性检查。
                match solver.check_candidate_sat(info) {
                    None | Some(SmtResult::Sat) => (),
                    Some(SmtResult::Unsat | SmtResult::Unproven(_)) => return Ok(None),
                    Some(SmtResult::Error(error)) => return Err(ExecError::Smt(error)),
                }
            }
            let concrete = match &values[0] {
                Exp::Bits64(value) => Some(value.signed()),
                Exp::Bits(bits) => i128_from_model_bits(bits),
                _ => unreachable!("已知有限域必须只包含位向量常量"),
            };
            if concrete.is_some() {
                solver.note_finite_domain_use("finite_domain_concrete_i128", info);
            }
            return Ok(concrete);
        }
        FiniteDomain::Known(_) => return Ok(None),
        FiniteDomain::Bounded(_) | FiniteDomain::Unknown => (),
    }
    if solver.no_smt() {
        return Ok(solver.structural_i128(sym));
    }
    if solver.region_queries_deferred()
        && (crate::config::RegionOptions::current().symbolic_scalar_resolver
            || matches!(domain, FiniteDomain::Bounded(_)))
    {
        // 多值上界不能证明唯一，延后区域也无法取模型。把原符号交给消费者按守卫重试。
        return Ok(None);
    }

    // 取模型前必须先 check-sat；路径已经不可满足时没有模型可取，保持符号量交给调用方。
    match solver.check_sat(info) {
        SmtResult::Sat => (),
        SmtResult::Unsat | SmtResult::Unproven(_) => return Ok(None),
        SmtResult::Error(error) => return Err(ExecError::Smt(error)),
    }

    let candidate = {
        let mut model = Model::new(solver);
        model.set_complete_model(true);
        match model.get_var(sym)? {
            ModelVal::Exp(Exp::Bits64(bv)) => bv.signed(),
            ModelVal::Exp(Exp::Bits(ref bits)) => match i128_from_model_bits(bits) {
                Some(value) => value,
                None => return Ok(None),
            },
            // 模型没有给它赋值，说明当前约束根本没限制它，不可能唯一。
            ModelVal::Arbitrary(_) => return Ok(None),
            // 非位向量的模型值不属于 i128 具体化的范畴。
            ModelVal::Exp(_) => return Ok(None),
        }
    };

    let Some(candidate_exp) = smt_i128_width(candidate, width) else { return Ok(None) };
    // Unsat 表示 sym 不可能取别的值；Sat 表示还有别的取值，Unknown 同样不能安全具体化。
    match solver.check_sat_with(&Exp::Neq(Box::new(Exp::Var(sym)), Box::new(candidate_exp)), info) {
        SmtResult::Unsat => Ok(Some(candidate)),
        SmtResult::Sat | SmtResult::Unproven(_) => Ok(None),
        SmtResult::Error(error) => Err(ExecError::Smt(error)),
    }
}

fn zeros<B: BV>(len: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::fill(&len, false, solver, info)? {
        return Ok(value);
    }
    let len = concretize_proven_i128(len, solver, info)?;
    panic_if_negative_concretized_nat("zeros", &len);
    match len {
        Val::I128(len) => {
            if len <= B::MAX_WIDTH as i128 {
                Ok(Val::Bits(B::zeros(len as u32)))
            } else {
                solver.define_bitvector(smt_zeros(len), info).into()
            }
        }
        Val::Symbolic(_) => Err(ExecError::SymbolicLength("zeros", info)),
        _ => Err(ExecError::Type(format!("zeros {:?}", &len), info)),
    }
}

fn ones<B: BV>(len: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::fill(&len, true, solver, info)? {
        return Ok(value);
    }
    let len = concretize_proven_i128(len, solver, info)?;
    panic_if_negative_concretized_nat("ones", &len);
    match len {
        Val::I128(len) => {
            if len <= B::MAX_WIDTH as i128 {
                Ok(Val::Bits(B::ones(len as u32)))
            } else {
                solver.define_bitvector(smt_ones(len), info).into()
            }
        }
        Val::Symbolic(_) => Err(ExecError::SymbolicLength("ones", info)),
        _ => Err(ExecError::Type(format!("ones {:?}", &len), info)),
    }
}

/// The zero_extend and sign_extend functions are essentially the
/// same, so use a macro to define both.
macro_rules! extension {
    ($id: ident, $name: expr, $smt_extension: path, $concrete_extension: path, $signed:expr) => {
        pub fn $id<B: BV>(
            bits: Val<B>,
            len: Val<B>,
            solver: &mut Solver<B>,
            info: SourceLoc,
        ) -> Result<Val<B>, ExecError> {
            if let Some(value) = sym_bits::extend(&bits, &len, $signed, solver, info)? {
                return Ok(value);
            }
            let mut bits = bits;
            sym_bits::concretize(&mut bits, solver, info)?;
            let len = concretize_proven_i128(len, solver, info)?;
            panic_if_negative_concretized_nat("extension", &len);
            let len = match len {
                Val::I128(len) => len,
                Val::Symbolic(_) => return Err(ExecError::SymbolicLength("extension", info)),
                _ => return Err(ExecError::Type($name, info)),
            };
            let len = u32::try_from(len).map_err(|_| ExecError::Overflow)?;

            match replace_mixed_bits(bits, solver, info)? {
                Val::Bits(bits) => {
                    if len < bits.len() {
                        return Err(ExecError::Type($name, info));
                    }
                    if len > B::MAX_WIDTH {
                        let ext = len - bits.len();
                        solver.define_bitvector($smt_extension(ext, Box::new(smt_sbits(bits))), info).into()
                    } else {
                        Ok(Val::Bits($concrete_extension(bits, len)))
                    }
                }
                Val::Symbolic(bits) => {
                    let ext = match solver.length(bits) {
                        Some(orig_len) if len >= orig_len => len - orig_len,
                        None => return Err(ExecError::Type($name, info)),
                        Some(_) => return Err(ExecError::Type($name, info)),
                    };
                    solver.define_bitvector($smt_extension(ext, Box::new(Exp::Var(bits))), info).into()
                }
                _ => Err(ExecError::Type($name, info)),
            }
        }
    };
}

extension!(zero_extend, "zero_extend".to_string(), Exp::ZeroExtend, B::zero_extend, false);
extension!(sign_extend, "sign_extend".to_string(), Exp::SignExtend, B::sign_extend, true);

pub(crate) fn op_zero_extend<B: BV>(
    bits: Val<B>,
    len: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) {
        return zero_extend(bits, Val::I128(i128::from(len)), solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    match bits {
        Val::Bits(bits) => {
            if len > 64 {
                let ext = len - bits.len();
                solver.define_bitvector(Exp::ZeroExtend(ext, Box::new(smt_sbits(bits))), info).into()
            } else {
                Ok(Val::Bits(B::zero_extend(bits, len)))
            }
        }
        Val::Symbolic(bits) => {
            let ext = match solver.length(bits) {
                Some(orig_len) => len - orig_len,
                None => {
                    return Err(ExecError::Type(
                        format!("op_zero_extend (solver cannot determine length) {:?}", &bits),
                        info,
                    ))
                }
            };
            solver.define_bitvector(Exp::ZeroExtend(ext, Box::new(Exp::Var(bits))), info).into()
        }
        _ => Err(ExecError::Type(format!("op_zero_extend {:?}", &bits), info)),
    }
}

fn replicate_exp<V: Clone>(bits: Exp<V>, times: i128) -> Exp<V> {
    if times == 0 {
        bits64(0, 0)
    } else if times == 1 {
        bits
    } else {
        Exp::Concat(Box::new(bits.clone()), Box::new(replicate_exp(bits, times - 1)))
    }
}

fn replicate_bits<B: BV>(
    bits: Val<B>,
    times: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    let times = concretize_proven_i128(times, solver, info)?;
    panic_if_negative_concretized_nat("replicate_bits", &times);

    match (bits, times) {
        (Val::Bits(bits), Val::I128(times)) => match bits.replicate(times) {
            Some(replicated) => Ok(Val::Bits(replicated)),
            None => solver.define_bitvector(replicate_exp(smt_sbits(bits), times), info).into(),
        },
        (Val::Symbolic(bits), Val::I128(times)) => {
            if times == 0 {
                Ok(Val::Bits(B::zeros(0)))
            } else {
                solver.define_bitvector(replicate_exp(Exp::Var(bits), times), info).into()
            }
        }
        (_, Val::Symbolic(_)) => Err(ExecError::SymbolicLength("replicate_bits", info)),
        (bits, times) => Err(ExecError::Type(format!("replicate_bits {:?} {:?}", &bits, &times), info)),
    }
}

/// This macro implements the symbolic slice operation for anything
/// that is implemented as a bitvector in the SMT solver, so it can be
/// used for slice, get_slice_int, etc.
macro_rules! slice {
    ($bits_length: expr, $bits: expr, $from: expr, $slice_length: expr, $solver: ident, $info: ident) => {{
        let length = u32::try_from($slice_length).map_err(|_| ExecError::Overflow)?;
        match $from {
            _ if length == 0 || $bits_length == 0 => Ok(Val::Bits(B::zeros(length))),

            Val::Symbolic(from) => {
                let sliced = $solver.fresh();
                // As from is symbolic we need to use bvlshr to do a
                // left shift before extracting between length - 1 to
                // 0. We therefore need to make from the correct
                // length so the bvlshr is type-correct.
                let from_width = $solver.length(from).expect("切片索引必须是位向量");
                assert!(matches!(from_width, 64 | 128), "切片索引必须是机器整数或整数");
                let shifted = smt_shift(
                    $bits,
                    $bits_length,
                    Exp::Var(from),
                    from_width,
                    Exp::Bvlshr,
                    smt_zeros(i128::from($bits_length)),
                );
                let valid_length = length.min($bits_length);
                let extracted = Exp::Extract(valid_length - 1, 0, Box::new(shifted));
                let result = if length > valid_length {
                    Exp::ZeroExtend(length - valid_length, Box::new(extracted))
                } else {
                    extracted
                };
                $solver.add(Def::DefineConst(sliced, result));
                $solver.mark_bitvector(sliced);
                Ok(Val::Symbolic(sliced))
            }

            from @ (Val::I128(_) | Val::I64(_)) => {
                let from = match from {
                    Val::I128(from) => from,
                    Val::I64(from) => i128::from(from),
                    _ => unreachable!(),
                };
                if from < 0 || from >= i128::from($bits_length) {
                    Ok(Val::Bits(B::zeros(length)))
                } else {
                    let from = u32::try_from(from).unwrap();
                    let valid_length = length.min($bits_length - from);
                    let extracted = Exp::Extract(from + valid_length - 1, from, Box::new($bits));
                    let value = if valid_length < length {
                        Exp::ZeroExtend(length - valid_length, Box::new(extracted))
                    } else {
                        extracted
                    };
                    $solver.define_bitvector(value, $info).into()
                }
            }

            _ => Err(ExecError::Type(format!("slice! {:?}", &$from), $info)),
        }
    }};
}

fn mixed_bits_slice<B: BV>(
    segments: &[BitsSegment<B>],
    bits_length: u32,
    from: u32,
    length: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if length == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }
    assert!(from <= bits_length && length <= bits_length - from, "mixed_bits_slice out of bounds");
    let mut remaining = bits_length;
    let mut new_segments = vec![];
    let to = from + length;
    for segment in segments {
        let segment_length = segment_length(segment, solver, info)?;
        let segment_bottom = remaining - segment_length;
        if to > segment_bottom {
            if from >= remaining {
                break;
            }
            if to >= remaining && segment_bottom >= from {
                new_segments.push(segment.clone());
            } else {
                let segment_to = min(segment_length, to - segment_bottom) - 1;
                let segment_from = from.saturating_sub(segment_bottom);
                let new_segment = match segment {
                    BitsSegment::Symbolic(v) => BitsSegment::Symbolic(
                        solver.define_bitvector(Exp::Extract(segment_to, segment_from, Box::new(Exp::Var(*v))), info),
                    ),
                    BitsSegment::Concrete(bv) => BitsSegment::Concrete(
                        bv.extract(segment_to, segment_from)
                            .ok_or_else(|| ExecError::Unreachable("op_slice MixedBits Concrete extract".to_string()))?,
                    ),
                };
                new_segments.push(new_segment);
            }
        }
        remaining -= segment_length;
    }
    match new_segments[..] {
        [BitsSegment::Symbolic(v)] => Ok(Val::Symbolic(v)),
        [BitsSegment::Concrete(bv)] => Ok(Val::Bits(bv)),
        _ => Ok(Val::MixedBits(new_segments)),
    }
}

pub(crate) fn op_slice<B: BV>(
    bits: Val<B>,
    from: Val<B>,
    length: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::slice(&bits, &from, &Val::I128(i128::from(length)), solver, info)? {
        return Ok(value);
    }
    let bits_length = length_bits(&bits, solver, info)?;
    if length == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }
    let concrete_from = match from {
        Val::I64(from) => Some(i128::from(from)),
        Val::I128(from) => Some(from),
        _ => None,
    };
    let from = if let Some(from) = concrete_from {
        // 先检查原始整数，不能先窄化索引再检查，否则巨大索引会发生截断。
        if from < 0 || from >= i128::from(bits_length) {
            return zeros(Val::I128(i128::from(length)), solver, info);
        }
        let from = u32::try_from(from).unwrap();
        let available = bits_length - from;
        if length > available {
            let valid = op_slice(bits, Val::I64(i64::from(from)), available, solver, info)?;
            let padding = zeros(Val::I128(i128::from(length - available)), solver, info)?;
            return append(padding, valid, solver, info);
        }
        Val::I64(i64::from(from))
    } else {
        from
    };
    match bits {
        Val::Symbolic(bits) => slice!(bits_length, Exp::Var(bits), from, length as i128, solver, info),
        Val::Bits(bits) => match from {
            Val::I64(from) => match bits.slice(from as u32, length) {
                Some(bits) => Ok(Val::Bits(bits)),
                None => Err(ExecError::Type("op_slice (can't slice)".to_string(), info)),
            },
            _ if bits.is_zero() => zeros(Val::I128(i128::from(length)), solver, info),
            _ => slice!(bits_length, smt_sbits(bits), from, length as i128, solver, info),
        },
        Val::MixedBits(_) if length == 0 => Ok(Val::Bits(B::zeros(0))),
        Val::MixedBits(ref segments) => match from {
            Val::I64(from) => mixed_bits_slice(
                segments,
                bits_length,
                u32::try_from(from).expect("op_slice MixedBits invalid index"),
                length,
                solver,
                info,
            ),
            _ => op_slice(replace_mixed_bits(bits, solver, info)?, from, length, solver, info),
        },
        _ => Err(ExecError::Type(format!("op_slice {:?}", &bits), info)),
    }
}

fn slice_internal<B: BV>(
    bits: Val<B>,
    from: Val<B>,
    length: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::slice(&bits, &from, &length, solver, info)? {
        return Ok(value);
    }
    let length = concretize_proven_i128(length, solver, info)?;
    panic_if_negative_concretized_nat("slice_internal", &length);
    match length {
        Val::Symbolic(_) => Err(ExecError::SymbolicLength("slice_internal", info)),
        Val::I128(length) => {
            op_slice(bits, from, u32::try_from(length).map_err(|_| ExecError::Overflow)?, solver, info)
        }
        _ => Err(ExecError::Type(format!("slice_internal {:?}", &length), info)),
    }
}

fn slice<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    slice_internal(args[0].clone(), args[1].clone(), args[2].clone(), solver, info)
}

/// Sail 切片用高低端点的差决定结果位宽。
pub(crate) fn subrange_width(high: Sym, low: Sym) -> Exp<Sym> {
    Exp::Bvadd(Box::new(Exp::Bvsub(Box::new(Exp::Var(high)), Box::new(Exp::Var(low)))), Box::new(smt_i128(1)))
}

pub fn subrange_internal<B: BV>(
    bits: Val<B>,
    high: Val<B>,
    low: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::subrange(&bits, &high, &low, solver, info)? {
        return Ok(value);
    }
    // 同一有限域输入派生的两个端点可能各自只有保守的 Bounded 集合；分别用模型法
    // 具体化会在延后区域制造强制查询。保留相关性，随后由 high - low + 1 联合推导长度。
    let preserve_correlated_bounded_endpoints = solver.region_queries_deferred()
        && matches!(&high, Val::Symbolic(sym) if matches!(solver.resolve_scalar(*sym, info), FiniteDomain::Bounded(values) if values.len() > 1))
        && matches!(&low, Val::Symbolic(sym) if matches!(solver.resolve_scalar(*sym, info), FiniteDomain::Bounded(values) if values.len() > 1));
    let high = if preserve_correlated_bounded_endpoints { high } else { concretize_proven_i128(high, solver, info)? };
    let low = if preserve_correlated_bounded_endpoints { low } else { concretize_proven_i128(low, solver, info)? };
    let symbolic_width = match (&high, &low) {
        (Val::Symbolic(high), Val::Symbolic(low)) => Some(solver.define_const(subrange_width(*high, *low), info)),
        _ => None,
    };
    let finite_width = if preserve_correlated_bounded_endpoints {
        let width = symbolic_width.expect("相关端点必须有符号切片长度");
        match solver.resolve_scalar(width, info) {
            FiniteDomain::Known(values) | FiniteDomain::Bounded(values) if values.len() == 1 => {
                Some(concretize_proven_i128(Val::Symbolic(width), solver, info)?)
            }
            _ => Some(Val::Symbolic(width)),
        }
    } else {
        None
    };
    if let (Val::I128(high), Val::I128(low)) = (&high, &low) {
        let width = length_bits(&bits, solver, info)?;
        if *low < 0 || high < low || *high >= i128::from(width) {
            return Err(ExecError::Type("vector_subrange out of bounds".to_string(), info));
        }
    } else if matches!(high, Val::Symbolic(_)) || matches!(low, Val::Symbolic(_)) {
        let source_width = length_bits(&bits, solver, info)?;
        let high = smt_value(&high, info)?;
        let low = smt_value(&low, info)?;
        let finite_candidates_satisfy = |sym, predicate: &dyn Fn(i128) -> bool| match solver.resolve_scalar(sym, info) {
            FiniteDomain::Known(values) | FiniteDomain::Bounded(values) if !values.is_empty() => {
                values.iter().all(|value| {
                    let value = match value {
                        Exp::Bits64(value) => Some(i128::from(value.signed())),
                        Exp::Bits(bits) => i128_from_model_bits(bits),
                        _ => None,
                    };
                    value.is_some_and(predicate)
                })
            }
            _ => false,
        };
        let correlated_bounds_proven = match (&high, &low, &finite_width) {
            (Exp::Var(high), Exp::Var(low), Some(Val::I128(width))) if *width > 0 => {
                finite_candidates_satisfy(*high, &|value| value < i128::from(source_width))
                    && finite_candidates_satisfy(*low, &|value| value >= 0)
            }
            _ => false,
        };
        let out_of_bounds = Exp::Or(
            Box::new(Exp::Bvsge(Box::new(high.clone()), Box::new(smt_i128(i128::from(source_width))))),
            Box::new(Exp::Or(
                Box::new(Exp::Bvslt(Box::new(low.clone()), Box::new(smt_i128(0)))),
                Box::new(Exp::Bvsgt(Box::new(low), Box::new(high))),
            )),
        );
        if !correlated_bounds_proven
            && solver.finite_domain_predicate(&out_of_bounds) != Some(false)
            && !solver.range_check_handled(&Exp::Not(Box::new(out_of_bounds.clone())), info)
            && !solver.no_smt_safety(&Exp::Not(Box::new(out_of_bounds.clone())), info)
            && !solver.check_sat_with(&out_of_bounds, info).is_unsat()?
        {
            if solver.check_sat_with(&Exp::Not(Box::new(out_of_bounds)), info).is_unsat()? {
                return Err(ExecError::Type("vector_subrange bounds out of range".to_string(), info));
            }
            return Err(ExecError::SymbolicLength("vector_subrange", info));
        }
    }
    match (bits, high, low) {
        (Val::Symbolic(bits), Val::I128(high), Val::I128(low)) => {
            solver.define_bitvector(Exp::Extract(high as u32, low as u32, Box::new(Exp::Var(bits))), info).into()
        }
        (Val::Bits(bits), Val::I128(high), Val::I128(low)) => match bits.extract(high as u32, low as u32) {
            Some(bits) => Ok(Val::Bits(bits)),
            None => Err(ExecError::Type(
                format!("subrange_internal (cannot extract) {:?} {:?} {:?}", &bits, &high, &low),
                info,
            )),
        },
        (Val::MixedBits(ref segments), Val::I128(high), Val::I128(low)) => {
            assert!(high >= low, "subrange MixedBits invalid range");
            let bits_length = segments_length(segments, solver, info)?;
            let length =
                high.checked_sub(low).and_then(|width| width.checked_add(1)).expect("subrange MixedBits invalid width");
            mixed_bits_slice(
                segments,
                bits_length,
                u32::try_from(low).expect("subrange MixedBits invalid low index"),
                u32::try_from(length).expect("subrange MixedBits invalid width"),
                solver,
                info,
            )
        }
        (bits, Val::Symbolic(high), Val::Symbolic(low)) => {
            let width = match finite_width {
                Some(width) => width,
                None => {
                    let width = symbolic_width.unwrap_or_else(|| solver.define_const(subrange_width(high, low), info));
                    concretize_proven_i128(Val::Symbolic(width), solver, info)?
                }
            };
            panic_if_negative_concretized_nat("subrange_internal", &width);

            match width {
                Val::I128(width) => {
                    let bits_length = length_bits(&bits, solver, info)?;
                    if 0 <= width && width <= i128::from(bits_length) {
                        slice_internal(bits, Val::Symbolic(low), Val::I128(width), solver, info)
                    } else {
                        Err(ExecError::SymbolicLength("subrange_internal", info))
                    }
                }
                Val::Symbolic(_) => Err(ExecError::SymbolicLength("subrange_internal", info)),
                _ => Err(ExecError::SymbolicLength("subrange_internal", info)),
            }
        }
        (_, Val::Symbolic(_), _) | (_, _, Val::Symbolic(_)) => {
            Err(ExecError::SymbolicLength("subrange_internal", info))
        }
        (bits, high, low) => {
            Err(ExecError::Type(format!("subrange_internal {:?} {:?} {:?}", &bits, &high, &low), info))
        }
    }
}

fn subrange<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    subrange_internal(args[0].clone(), args[1].clone(), args[2].clone(), solver, info)
}

fn sail_truncate<B: BV>(
    bits: Val<B>,
    len: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match slice_internal(bits, Val::I128(0), len, solver, info) {
        Err(ExecError::SymbolicLength("slice_internal", info)) => Err(ExecError::SymbolicLength("sail_truncate", info)),
        result => result,
    }
}

fn sail_truncate_lsb<B: BV>(
    bits: Val<B>,
    len: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let Some(value) = sym_bits::truncate_lsb(&bits, &len, solver, info)? {
        return Ok(value);
    }
    let len = concretize_proven_i128(len, solver, info)?;
    panic_if_negative_concretized_nat("sail_truncateLSB", &len);
    if let Val::I128(n) = &len {
        if matches!(&bits, Val::Bits(_) | Val::Symbolic(_) | Val::MixedBits(_)) {
            let source_len = length_bits(&bits, solver, info)?;
            if *n > i128::from(source_len) {
                return Err(ExecError::Type(format!("truncateLSB length {} > width {}", n, source_len), info));
            }
        }
    }
    match (bits, len) {
        (Val::Bits(bits), Val::I128(len)) => match bits.truncate_lsb(len) {
            Some(truncated) => Ok(Val::Bits(truncated)),
            None => Err(ExecError::Type(format!("sail_truncateLSB (cannot truncate) {:?} {:?}", &bits, &len), info)),
        },
        (Val::Symbolic(bits), Val::I128(len)) => {
            if len == 0 {
                Ok(Val::Bits(B::new(0, 0)))
            } else if let Some(orig_len) = solver.length(bits) {
                let low = orig_len - (len as u32);
                solver.define_bitvector(Exp::Extract(orig_len - 1, low, Box::new(Exp::Var(bits))), info).into()
            } else {
                Err(ExecError::Type(format!("sail_truncateLSB (invalid length) {:?} {:?}", &bits, &len), info))
            }
        }
        (Val::MixedBits(ref segments), Val::I128(len)) => {
            let bits_length = segments_length(segments, solver, info)?;
            let len = u32::try_from(len).expect("sail_truncateLSB MixedBits invalid length");
            assert!(len <= bits_length, "sail_truncateLSB MixedBits out of bounds");
            mixed_bits_slice(segments, bits_length, bits_length - len, len, solver, info)
        }
        (_, Val::Symbolic(_)) => Err(ExecError::SymbolicLength("sail_truncateLSB", info)),
        (bits, len) => Err(ExecError::Type(format!("sail_truncateLSB {:?} {:?}", &bits, &len), info)),
    }
}

fn sail_unsigned<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) {
        return sym_bits::to_int(&bits, false, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    check_integer_conversion(sail_unsigned::<B>, &bits, solver, info)?;
    match bits {
        Val::Bits(bits) => {
            if bits.len() - bits.leading_zeros() > 127 {
                return Err(ExecError::Overflow);
            }
            Ok(Val::I128(bits.unsigned()))
        }
        Val::Symbolic(bits) => match solver.length(bits) {
            Some(length) => {
                if length == 128 && !solver.is_sail_bitvector(bits) {
                    return Ok(Val::Symbolic(bits));
                }
                let exp = if length > 128 {
                    Exp::Extract(127, 0, Box::new(Exp::Var(bits)))
                } else if length < 128 {
                    Exp::ZeroExtend(128 - length, Box::new(Exp::Var(bits)))
                } else {
                    Exp::Var(bits)
                };
                solver.define_const(exp, info).into()
            }
            None => Err(ExecError::Type(format!("sail_unsigned (solver cannot determine length) {:?}", &bits), info)),
        },
        _ => Err(ExecError::Type(format!("sail_unsigned {:?}", &bits), info)),
    }
}

fn sail_signed<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) {
        return sym_bits::to_int(&bits, true, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    check_integer_conversion(sail_signed::<B>, &bits, solver, info)?;
    match bits {
        Val::Bits(bits) => {
            if bits.len() > 128 {
                let low = bits.slice(0, 128).unwrap();
                if low.sign_extend(bits.len()) != bits {
                    return Err(ExecError::Overflow);
                }
                return Ok(Val::I128(low.signed()));
            }
            Ok(Val::I128(bits.signed()))
        }
        Val::Symbolic(bits) => match solver.length(bits) {
            Some(length) => {
                if length == 128 && !solver.is_sail_bitvector(bits) {
                    return Ok(Val::Symbolic(bits));
                }
                let exp = if length > 128 {
                    Exp::Extract(127, 0, Box::new(Exp::Var(bits)))
                } else if length < 128 {
                    Exp::SignExtend(128 - length, Box::new(Exp::Var(bits)))
                } else {
                    Exp::Var(bits)
                };
                solver.define_const(exp, info).into()
            }
            None => Err(ExecError::Type(format!("sail_signed (solver cannot determine length) {:?}", &bits), info)),
        },
        _ => Err(ExecError::Type(format!("sail_signed {:?}", &bits), info)),
    }
}

// 三种整数移位和两种位向量移位共用宽度转换；截断移位量前必须检查越界。
fn smt_shift(
    bits: Exp<Sym>,
    bits_len: u32,
    shift: Exp<Sym>,
    shift_len: u32,
    op: fn(Box<Exp<Sym>>, Box<Exp<Sym>>) -> Exp<Sym>,
    saturated: Exp<Sym>,
) -> Exp<Sym> {
    assert!(bits_len > 0, "SMT 移位数据必须具有正位宽");
    if shift_len == 0 {
        return bits;
    }
    let amount = if bits_len < shift_len {
        Exp::Extract(bits_len - 1, 0, Box::new(shift.clone()))
    } else if bits_len > shift_len {
        Exp::ZeroExtend(bits_len - shift_len, Box::new(shift.clone()))
    } else {
        shift.clone()
    };
    let shifted = op(Box::new(bits), Box::new(amount));
    if bits_len < shift_len {
        Exp::Ite(
            Box::new(Exp::Bvuge(Box::new(shift), Box::new(smt_u64_width(u64::from(bits_len), shift_len)))),
            Box::new(saturated),
            Box::new(shifted),
        )
    } else {
        shifted
    }
}

fn shiftr<B: BV>(bits: Val<B>, shift: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) || sym_bits::is_dynamic(&shift) {
        return sym_bits::shift(&bits, &shift, sym_bits::Shift::Right, false, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    if matches!(&shift, Val::Bits(amount) if amount.len() == 0) {
        return Ok(bits);
    }
    match (bits, shift) {
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::Symbolic(y)) => {
            let length = length_bits(&bits, solver, info)?;
            if length == 0 {
                return Ok(bits);
            }
            assert_eq!(solver.length(y).expect("整数移位量必须是位向量"), 128, "整数移位量必须是 128 位");
            let bits_exp = smt_value(&bits, info)?;
            let saturated = smt_zeros(i128::from(length));
            let positive = smt_shift(bits_exp.clone(), length, Exp::Var(y), 128, Exp::Bvlshr, saturated);
            // 负移位量反转方向；在 128 位无符号域中取绝对值也涵盖 i128::MIN。
            let negative = smt_shift(
                bits_exp,
                length,
                Exp::Bvneg(Box::new(Exp::Var(y))),
                128,
                Exp::Bvshl,
                smt_zeros(i128::from(length)),
            );
            solver
                .define_bitvector(
                    Exp::Ite(
                        Box::new(Exp::Bvslt(Box::new(Exp::Var(y)), Box::new(smt_i128(0)))),
                        Box::new(negative),
                        Box::new(positive),
                    ),
                    info,
                )
                .into()
        }
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::I128(y)) if y < 0 => {
            if y == i128::MIN {
                let length = length_bits(&bits, solver, info)?;
                return match bits {
                    Val::Bits(_) => Ok(Val::Bits(B::zeros(length))),
                    _ => solver.define_bitvector(smt_zeros(i128::from(length)), info).into(),
                };
            }
            shiftl(bits, Val::I128(y.abs()), solver, info)
        }
        (Val::Symbolic(x), Val::I128(0)) => Ok(Val::Symbolic(x)),
        (Val::Symbolic(x), Val::I128(y)) => {
            let length = solver.length(x).expect("移位数据必须是位向量");
            let bits_exp = Exp::Var(x);
            let saturated = smt_zeros(i128::from(length));
            if y >= i128::from(length) {
                return solver.define_bitvector(saturated, info).into();
            }
            solver.define_bitvector(smt_shift(bits_exp, length, smt_i128(y), 128, Exp::Bvlshr, saturated), info).into()
        }
        (Val::Bits(x), Val::I128(y)) => Ok(Val::Bits(x.shiftr(y))),
        (bits, shift) => Err(ExecError::Type(format!("shiftr {:?} {:?}", &bits, &shift), info)),
    }
}

fn arith_shiftr<B: BV>(
    bits: Val<B>,
    shift: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) || sym_bits::is_dynamic(&shift) {
        return sym_bits::shift(&bits, &shift, sym_bits::Shift::ArithmeticRight, false, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    match (bits, shift) {
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::Symbolic(y)) => {
            let length = length_bits(&bits, solver, info)?;
            if length == 0 {
                return Ok(bits);
            }
            let y_len = solver.length(y).expect("移位量必须是位向量");
            let bits_exp = smt_value(&bits, info)?;
            let saturated = Exp::Ite(
                Box::new(Exp::Bvslt(Box::new(bits_exp.clone()), Box::new(smt_zeros(i128::from(length))))),
                Box::new(smt_ones(i128::from(length))),
                Box::new(smt_zeros(i128::from(length))),
            );
            let positive = smt_shift(bits_exp.clone(), length, Exp::Var(y), y_len, Exp::Bvashr, saturated);
            if y_len != 128 || solver.is_sail_bitvector(y) {
                return solver.define_bitvector(positive, info).into();
            }
            // 负移位量反转方向；在 128 位无符号域中取绝对值也涵盖 i128::MIN。
            let negative = smt_shift(
                bits_exp,
                length,
                Exp::Bvneg(Box::new(Exp::Var(y))),
                128,
                Exp::Bvshl,
                smt_zeros(i128::from(length)),
            );
            solver
                .define_bitvector(
                    Exp::Ite(
                        Box::new(Exp::Bvslt(Box::new(Exp::Var(y)), Box::new(smt_i128(0)))),
                        Box::new(negative),
                        Box::new(positive),
                    ),
                    info,
                )
                .into()
        }
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::I128(y)) if y < 0 => {
            if y == i128::MIN {
                let length = length_bits(&bits, solver, info)?;
                return match bits {
                    Val::Bits(_) => Ok(Val::Bits(B::zeros(length))),
                    _ => solver.define_bitvector(smt_zeros(i128::from(length)), info).into(),
                };
            }
            shiftl(bits, Val::I128(y.abs()), solver, info)
        }
        (Val::Symbolic(x), Val::I128(0)) => Ok(Val::Symbolic(x)),
        (Val::Symbolic(x), Val::I128(y)) => {
            let length = solver.length(x).expect("移位数据必须是位向量");
            let bits_exp = Exp::Var(x);
            let saturated = Exp::Ite(
                Box::new(Exp::Bvslt(Box::new(bits_exp.clone()), Box::new(smt_zeros(i128::from(length))))),
                Box::new(smt_ones(i128::from(length))),
                Box::new(smt_zeros(i128::from(length))),
            );
            if y >= i128::from(length) {
                return solver.define_bitvector(saturated, info).into();
            }
            solver.define_bitvector(smt_shift(bits_exp, length, smt_i128(y), 128, Exp::Bvashr, saturated), info).into()
        }
        (Val::Bits(x), Val::I128(y)) => Ok(Val::Bits(x.arith_shiftr(y))),
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), shift @ (Val::Bits(_) | Val::MixedBits(_))) => {
            let shift = replace_mixed_bits(shift, solver, info)?;
            let length = length_bits(&bits, solver, info)?;
            if length == 0 {
                return Ok(bits);
            }
            let shift_len = length_bits(&shift, solver, info)?;
            if shift_len == 0 {
                return Ok(bits);
            }
            let bits_exp = smt_value(&bits, info)?;
            let saturated = Exp::Ite(
                Box::new(Exp::Bvslt(Box::new(bits_exp.clone()), Box::new(smt_zeros(i128::from(length))))),
                Box::new(smt_ones(i128::from(length))),
                Box::new(smt_zeros(i128::from(length))),
            );
            if let (Val::Bits(x), Val::Bits(y)) = (&bits, &shift) {
                if y.leading_zeros() == y.len() || y.len() - y.leading_zeros() <= 32 {
                    return Ok(Val::Bits(x.arith_shiftr(i128::from(y.lower_u64()))));
                }
                return Ok(Val::Bits(if x.leading_zeros() > 0 { B::zeros(length) } else { B::ones(length) }));
            }
            solver
                .define_bitvector(
                    smt_shift(bits_exp, length, smt_value(&shift, info)?, shift_len, Exp::Bvashr, saturated),
                    info,
                )
                .into()
        }
        (bits, shift) => Err(ExecError::Type(format!("arith_shiftr {:?} {:?}", &bits, &shift), info)),
    }
}

fn shiftl<B: BV>(bits: Val<B>, shift: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) || sym_bits::is_dynamic(&shift) {
        return sym_bits::shift(&bits, &shift, sym_bits::Shift::Left, false, solver, info);
    }
    let bits = replace_mixed_bits(bits, solver, info)?;
    if matches!(&shift, Val::Bits(amount) if amount.len() == 0) {
        return Ok(bits);
    }
    match (bits, shift) {
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::Symbolic(y)) => {
            let length = length_bits(&bits, solver, info)?;
            if length == 0 {
                return Ok(bits);
            }
            assert_eq!(solver.length(y).expect("整数移位量必须是位向量"), 128, "整数移位量必须是 128 位");
            let bits_exp = smt_value(&bits, info)?;
            let saturated = smt_zeros(i128::from(length));
            let positive = smt_shift(bits_exp.clone(), length, Exp::Var(y), 128, Exp::Bvshl, saturated);
            // 负移位量反转方向；在 128 位无符号域中取绝对值也涵盖 i128::MIN。
            let negative = smt_shift(
                bits_exp,
                length,
                Exp::Bvneg(Box::new(Exp::Var(y))),
                128,
                Exp::Bvlshr,
                smt_zeros(i128::from(length)),
            );
            solver
                .define_bitvector(
                    Exp::Ite(
                        Box::new(Exp::Bvslt(Box::new(Exp::Var(y)), Box::new(smt_i128(0)))),
                        Box::new(negative),
                        Box::new(positive),
                    ),
                    info,
                )
                .into()
        }
        (bits @ (Val::Bits(_) | Val::Symbolic(_)), Val::I128(y)) if y < 0 => {
            if y == i128::MIN {
                let length = length_bits(&bits, solver, info)?;
                return match bits {
                    Val::Bits(_) => Ok(Val::Bits(B::zeros(length))),
                    _ => solver.define_bitvector(smt_zeros(i128::from(length)), info).into(),
                };
            }
            shiftr(bits, Val::I128(y.abs()), solver, info)
        }
        (Val::Symbolic(x), Val::I128(0)) => Ok(Val::Symbolic(x)),
        (Val::Symbolic(x), Val::I128(y)) => {
            let length = solver.length(x).expect("移位数据必须是位向量");
            let bits_exp = Exp::Var(x);
            let saturated = smt_zeros(i128::from(length));
            if y >= i128::from(length) {
                return solver.define_bitvector(saturated, info).into();
            }
            solver.define_bitvector(smt_shift(bits_exp, length, smt_i128(y), 128, Exp::Bvshl, saturated), info).into()
        }
        (Val::Bits(x), Val::I128(y)) => Ok(Val::Bits(x.shiftl(y))),
        (bits, shift) => Err(ExecError::Type(format!("shiftl {:?} {:?}", &bits, &shift), info)),
    }
}

pub fn shift_bits_right<B: BV>(
    bits: Val<B>,
    shift: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) || sym_bits::is_dynamic(&shift) {
        return sym_bits::shift(&bits, &shift, sym_bits::Shift::Right, true, solver, info);
    }
    // We could support (MixedBits, Bits) explicitly, if necessary
    let bits = replace_mixed_bits(bits, solver, info)?;
    let bits_len = length_bits(&bits, solver, info)?;
    let shift = replace_mixed_bits(shift, solver, info)?;
    let shift_len = length_bits(&shift, solver, info)?;
    if bits_len == 0 || shift_len == 0 {
        return Ok(bits);
    }
    match (&bits, &shift) {
        (Val::Symbolic(_), Val::Symbolic(_)) | (Val::Bits(_), Val::Symbolic(_)) | (Val::Symbolic(_), Val::Bits(_)) => {
            if bits_len == 0 {
                return Ok(bits);
            }
            solver
                .define_bitvector(
                    smt_shift(
                        smt_value(&bits, info)?,
                        bits_len,
                        smt_value(&shift, info)?,
                        shift_len,
                        Exp::Bvlshr,
                        smt_zeros(i128::from(bits_len)),
                    ),
                    info,
                )
                .into()
        }
        (Val::Bits(x), Val::Bits(y)) => {
            if y.len() - y.leading_zeros() > 32 {
                return Ok(Val::Bits(B::zeros(bits_len)));
            }
            Ok(Val::Bits(x.shiftr(i128::from(y.lower_u64()))))
        }
        (_, _) => Err(ExecError::Type(format!("shift_bits_right {:?} {:?}", &bits, &shift), info)),
    }
}

pub fn shift_bits_left<B: BV>(
    bits: Val<B>,
    shift: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&bits) || sym_bits::is_dynamic(&shift) {
        return sym_bits::shift(&bits, &shift, sym_bits::Shift::Left, true, solver, info);
    }
    // We could support (MixedBits, Bits) explicitly, if necessary
    let bits = replace_mixed_bits(bits, solver, info)?;
    let bits_len = length_bits(&bits, solver, info)?;
    let shift = replace_mixed_bits(shift, solver, info)?;
    let shift_len = length_bits(&shift, solver, info)?;
    if bits_len == 0 || shift_len == 0 {
        return Ok(bits);
    }
    match (&bits, &shift) {
        (Val::Symbolic(_), Val::Symbolic(_)) | (Val::Bits(_), Val::Symbolic(_)) | (Val::Symbolic(_), Val::Bits(_)) => {
            if bits_len == 0 {
                return Ok(bits);
            }
            solver
                .define_bitvector(
                    smt_shift(
                        smt_value(&bits, info)?,
                        bits_len,
                        smt_value(&shift, info)?,
                        shift_len,
                        Exp::Bvshl,
                        smt_zeros(i128::from(bits_len)),
                    ),
                    info,
                )
                .into()
        }
        (Val::Bits(x), Val::Bits(y)) => {
            if y.len() - y.leading_zeros() > 32 {
                return Ok(Val::Bits(B::zeros(bits_len)));
            }
            Ok(Val::Bits(x.shiftl(i128::from(y.lower_u64()))))
        }
        (_, _) => Err(ExecError::Type(format!("shift_bits_left {:?} {:?}", &bits, &shift), info)),
    }
}

pub(crate) fn append<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::is_dynamic(&lhs) || sym_bits::is_dynamic(&rhs) {
        return sym_bits::concat(&lhs, &rhs, solver, info);
    }
    match (lhs, rhs) {
        (Val::Symbolic(x), Val::Symbolic(y)) => {
            solver.define_bitvector(Exp::Concat(Box::new(Exp::Var(x)), Box::new(Exp::Var(y))), info).into()
        }
        (Val::Symbolic(x), Val::Bits(y)) => {
            if y.len() == 0 {
                solver.define_bitvector(Exp::Var(x), info).into()
            } else {
                Ok(Val::MixedBits(vec![BitsSegment::Symbolic(x), BitsSegment::Concrete(y)]))
            }
        }
        (Val::Bits(x), Val::Symbolic(y)) => {
            if x.len() == 0 {
                solver.define_bitvector(Exp::Var(y), info).into()
            } else {
                Ok(Val::MixedBits(vec![BitsSegment::Concrete(x), BitsSegment::Symbolic(y)]))
            }
        }
        (Val::Bits(x), Val::Bits(y)) => match x.append(y) {
            Some(z) => Ok(Val::Bits(z)),
            None => solver.define_bitvector(Exp::Concat(Box::new(smt_sbits(x)), Box::new(smt_sbits(y))), info).into(),
        },
        (Val::MixedBits(mut segments), Val::Symbolic(v)) => {
            segments.push(BitsSegment::Symbolic(v));
            Ok(Val::MixedBits(segments))
        }
        (Val::MixedBits(mut segments), Val::Bits(bv)) => {
            if bv.len() != 0 {
                segments.push(BitsSegment::Concrete(bv));
            }
            Ok(Val::MixedBits(segments))
        }
        (Val::MixedBits(mut segments_l), Val::MixedBits(mut segments_r)) => {
            segments_l.append(&mut segments_r);
            Ok(Val::MixedBits(segments_l))
        }
        (Val::Symbolic(v), Val::MixedBits(mut segments)) => {
            segments.insert(0, BitsSegment::Symbolic(v));
            Ok(Val::MixedBits(segments))
        }
        (Val::Bits(bv), Val::MixedBits(mut segments)) => {
            if bv.len() != 0 {
                segments.insert(0, BitsSegment::Concrete(bv));
            }
            Ok(Val::MixedBits(segments))
        }
        (lhs, rhs) => Err(ExecError::Type(format!("append {:?} {:?}", &lhs, &rhs), info)),
    }
}

fn segment_for_bit<B: BV>(
    segments: &[BitsSegment<B>],
    index: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(Val<B>, Val<B>), ExecError> {
    let mut segment_from = segments_length(segments, solver, info)?;
    for segment in segments {
        let segment_length = segment_length(segment, solver, info)?;
        segment_from -= segment_length;
        if index >= segment_from {
            return Ok((segment.into(), Val::I128((index - segment_from) as i128)));
        }
    }
    Err(ExecError::OutOfBounds("vector_access"))
}

pub(crate) fn vector_access<B: BV>(
    vec: Val<B>,
    n: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    vector_access_with_choices(vec, n, false, solver, info)
}

pub(crate) fn vector_access_with_choices<B: BV>(
    vec: Val<B>,
    n: Val<B>,
    keep_choices: bool,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let Some((data, index)) = sym_bits::proven_bit_index(&vec, &n, solver) {
        return solver.define_bitvector(Exp::Extract(index, index, Box::new(Exp::Var(data))), info).into();
    }
    if let Val::VectorPrefix { len, slots } = vec {
        return vector_prefix::access(len, slots, n, None, solver, info);
    }
    if let Val::SymBits { data, len, cap } = vec {
        let (index, width) = vector_prefix::checked_index(len, &n, "vector_access", solver, info)?;
        let shifted = smt_shift(Exp::Var(data), cap, index, width, Exp::Bvlshr, smt_zeros(i128::from(cap)));
        return solver.define_bitvector(Exp::Extract(0, 0, Box::new(shifted)), info).into();
    }
    if matches!(&vec, Val::Bits(_) | Val::MixedBits(_) | Val::Symbolic(_)) {
        let length = length_bits(&vec, solver, info)?;
        if length == 0 {
            return Err(ExecError::OutOfBounds("vector_access"));
        }
        match &n {
            Val::I128(index) if *index < 0 || *index >= i128::from(length) => {
                return Err(ExecError::OutOfBounds("vector_access"));
            }
            Val::Symbolic(index) => {
                let width = solver.length(*index).expect("位向量索引必须具有位宽");
                let in_bounds = if width < 32 && u64::from(length) >= (1u64 << width) {
                    Exp::Bool(true)
                } else {
                    Exp::Bvult(Box::new(Exp::Var(*index)), Box::new(smt_u64_width(u64::from(length), width)))
                };
                if !solver.range_check_handled(&in_bounds, info)
                    && solver.check_sat_with_for_range(&Exp::Not(Box::new(in_bounds.clone())), info).is_sat()?
                {
                    if !solver.check_sat_with_for_range(&in_bounds, info).is_sat()? {
                        return Err(ExecError::OutOfBounds("vector_access"));
                    }
                    return Err(ExecError::SymbolicLength("vector_access", info));
                }
            }
            _ => (),
        }
    }
    let (vec, n) = match (vec, n) {
        (Val::MixedBits(segments), Val::I128(n)) => segment_for_bit(&segments, n as u32, solver, info)?,
        (vec, n) => (replace_mixed_bits(vec, solver, info)?, n),
    };

    match (vec, n) {
        (Val::Symbolic(bits), Val::Symbolic(n)) => match solver.length(bits) {
            Some(length) => {
                let n_len = solver.length(n).expect("vector_access 索引必须具有位宽");
                let shift = if length < n_len {
                    Exp::Extract(length - 1, 0, Box::new(Exp::Var(n)))
                } else if length > n_len {
                    Exp::ZeroExtend(length - n_len, Box::new(Exp::Var(n)))
                } else {
                    Exp::Var(n)
                };
                solver
                    .define_bitvector(
                        Exp::Extract(0, 0, Box::new(Exp::Bvlshr(Box::new(Exp::Var(bits)), Box::new(shift)))),
                        info,
                    )
                    .into()
            }
            None => Err(ExecError::Type(format!("vector_access {:?} {:?}", &bits, &n), info)),
        },
        (Val::Symbolic(bits), Val::I128(n)) => match solver.length(bits) {
            Some(length) => {
                let shift = if length < 128 {
                    Exp::Extract(length - 1, 0, Box::new(smt_i128(n)))
                } else if length > 128 {
                    Exp::ZeroExtend(length - 128, Box::new(smt_i128(n)))
                } else {
                    smt_i128(n)
                };
                solver
                    .define_bitvector(
                        Exp::Extract(0, 0, Box::new(Exp::Bvlshr(Box::new(Exp::Var(bits)), Box::new(shift)))),
                        info,
                    )
                    .into()
            }
            None => Err(ExecError::Type(format!("vector_access {:?} {:?}", &bits, &n), info)),
        },
        (Val::Bits(bits), Val::Symbolic(n)) => {
            let n_len = solver.length(n).expect("vector_access 索引必须具有位宽");
            let shift = if n_len < bits.len() {
                Exp::ZeroExtend(bits.len() - n_len, Box::new(Exp::Var(n)))
            } else if n_len > bits.len() {
                Exp::Extract(bits.len() - 1, 0, Box::new(Exp::Var(n)))
            } else {
                Exp::Var(n)
            };
            solver
                .define_bitvector(
                    Exp::Extract(0, 0, Box::new(Exp::Bvlshr(Box::new(smt_sbits(bits)), Box::new(shift)))),
                    info,
                )
                .into()
        }
        (Val::Bits(bits), Val::I128(n)) => match bits.slice(n as u32, 1) {
            Some(bit) => Ok(Val::Bits(bit)),
            None => Err(ExecError::Type(format!("vector_access {:?} {:?}", &bits, &n), info)),
        },
        (v @ (Val::Vector(_) | Val::OverlayVector(_)), n) => overlay_vector::read(v, n, keep_choices, solver, info),
        (vec, n) => Err(ExecError::Type(format!("vector_access {:?} {:?}", &vec, &n), info)),
    }
}

/// 在原始索引位宽上检查整个更新范围，禁止移位截断掩盖越界。
fn check_slice_update_bounds<B: BV>(
    bits_length: u32,
    update_length: u32,
    index: Exp<Sym>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    let Some(max_index) = bits_length.checked_sub(update_length) else {
        return Err(ExecError::OutOfBounds("vector_update"));
    };
    let width = match &index {
        Exp::Var(n) => solver.length(*n).expect("更新索引必须是位向量"),
        Exp::Bits(bits) => u32::try_from(bits.len()).unwrap(),
        Exp::Bits64(bits) => bits.len(),
        _ => panic!("更新索引必须是整数常量或符号量"),
    };
    assert!(matches!(width, 64 | 128), "更新索引必须是机器整数或整数");
    let in_bounds = Exp::Bvule(Box::new(index), Box::new(smt_u64_width(u64::from(max_index), width)));
    check_vector_range(in_bounds, "vector_update", solver, info)
}

fn check_vector_range<B: BV>(
    in_bounds: Exp<Sym>,
    operation: &'static str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<(), ExecError> {
    if !solver.range_check_handled(&in_bounds, info)
        && solver.check_sat_with_for_range(&Exp::Not(Box::new(in_bounds.clone())), info).is_sat()?
    {
        if !solver.check_sat_with_for_range(&in_bounds, info).is_sat()? {
            return Err(ExecError::OutOfBounds(operation));
        }
        return Err(ExecError::RetryCondition(in_bounds, info));
    }
    Ok(())
}

/// The set_slice! macro implements the Sail set_slice builtin for any
/// combination of symbolic or concrete operands, with the result
/// always being symbolic. The argument order is the same as the Sail
/// function it implements, plus the solver as a final argument.
macro_rules! set_slice {
    ($bits_length: expr, $update_length: ident, $bits: expr, $n: expr, $update: expr, $solver: ident, $info: ident) => {
        set_slice!($bits_length, $update_length, $bits, $n, $update, $solver, $info, true)
    };
    ($bits_length: expr, $update_length: ident, $bits: expr, $n: expr, $update: expr, $solver: ident, $info: ident, $mark:expr) => {{
        check_slice_update_bounds($bits_length, $update_length, $n, $solver, $info)?;
        if $bits_length == 0 {
            Ok(Val::Bits(B::zeros(0)))
        } else if $update_length == 0 {
            {
                let result = $solver.define_const($bits, $info);
                if $mark {
                    $solver.mark_bitvector(result);
                }
                Ok(Val::Symbolic(result))
            }
        } else {
            let mask_lower = smt_mask_lower($bits_length as usize, $update_length as usize);
            let update = if $bits_length == $update_length {
                $update
            } else {
                Exp::ZeroExtend($bits_length - $update_length, Box::new($update))
            };
            let index = $n;
            let index_width = match &index {
                Exp::Var(n) => $solver.length(*n).expect("更新索引必须是位向量"),
                Exp::Bits(bits) => bits.len() as u32,
                Exp::Bits64(bits) => bits.len(),
                _ => panic!("更新索引必须是整数常量或符号量"),
            };
            assert!(matches!(index_width, 64 | 128), "更新索引必须是机器整数或整数");
            let shifted_mask = smt_shift(
                mask_lower,
                $bits_length,
                index.clone(),
                index_width,
                Exp::Bvshl,
                smt_zeros(i128::from($bits_length)),
            );
            let shifted_update =
                smt_shift(update, $bits_length, index, index_width, Exp::Bvshl, smt_zeros(i128::from($bits_length)));
            let sliced = $solver.fresh();
            $solver.add(Def::DefineConst(
                sliced,
                Exp::Bvor(
                    Box::new(Exp::Bvand(Box::new($bits), Box::new(Exp::Bvnot(Box::new(shifted_mask))))),
                    Box::new(shifted_update),
                ),
            ));
            if $mark {
                $solver.mark_bitvector(sliced);
            }
            Ok(Val::Symbolic(sliced))
        }
    }};
}

/// A special case of set_slice! for when $n == 0, and therefore no shift needs to be applied.
macro_rules! set_slice_n0 {
    ($bits_length: expr, $update_length: ident, $bits: expr, $update: expr, $solver: ident, $info: ident) => {
        set_slice_n0!($bits_length, $update_length, $bits, $update, $solver, $info, true)
    };
    ($bits_length: expr, $update_length: ident, $bits: expr, $update: expr, $solver: ident, $info: ident, $mark:expr) => {{
        check_slice_update_bounds($bits_length, $update_length, smt_i128(0), $solver, $info)?;
        if $bits_length == 0 {
            Ok(Val::Bits(B::zeros(0)))
        } else if $update_length == 0 {
            {
                let result = $solver.define_const($bits, $info);
                if $mark {
                    $solver.mark_bitvector(result);
                }
                Ok(Val::Symbolic(result))
            }
        } else {
            let mask_lower = smt_mask_lower($bits_length as usize, $update_length as usize);
            let update = if $bits_length == $update_length {
                $update
            } else {
                Exp::ZeroExtend($bits_length - $update_length, Box::new($update))
            };
            let sliced = $solver.fresh();
            $solver.add(Def::DefineConst(
                sliced,
                Exp::Bvor(
                    Box::new(Exp::Bvand(Box::new($bits), Box::new(Exp::Bvnot(Box::new(mask_lower))))),
                    Box::new(update),
                ),
            ));
            if $mark {
                $solver.mark_bitvector(sliced);
            }
            Ok(Val::Symbolic(sliced))
        }
    }};
}

pub fn set_slice_internal<B: BV>(
    bits: Val<B>,
    n: Val<B>,
    update: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    // We could support (MixedBits, I128, _) if necessary
    let bits = replace_mixed_bits(bits, solver, info)?;
    let update = replace_mixed_bits(update, solver, info)?;
    let bits_length = length_bits(&bits, solver, info)?;
    let update_length = length_bits(&update, solver, info)?;
    match (bits, n, update) {
        (Val::Symbolic(bits), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(bits_length, update_length, Exp::Var(bits), Exp::Var(n), Exp::Var(update), solver, info)
        }
        (Val::Symbolic(bits), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(bits_length, update_length, Exp::Var(bits), Exp::Var(n), smt_sbits(update), solver, info)
        }
        (Val::Symbolic(bits), Val::I128(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(bits_length, update_length, Exp::Var(bits), Exp::Var(update), solver, info)
            } else {
                set_slice!(bits_length, update_length, Exp::Var(bits), smt_i128(n), Exp::Var(update), solver, info)
            }
        }
        (Val::Symbolic(bits), Val::I128(n), Val::Bits(update)) => {
            if n == 0 {
                if bits_length == update_length {
                    Ok(Val::Bits(update))
                } else {
                    set_slice_n0!(bits_length, update_length, Exp::Var(bits), smt_sbits(update), solver, info)
                }
            } else {
                set_slice!(bits_length, update_length, Exp::Var(bits), smt_i128(n), smt_sbits(update), solver, info)
            }
        }
        (Val::Bits(bits), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(bits_length, update_length, smt_sbits(bits), Exp::Var(n), Exp::Var(update), solver, info)
        }
        (Val::Bits(bits), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(bits_length, update_length, smt_sbits(bits), Exp::Var(n), smt_sbits(update), solver, info)
        }
        (Val::Bits(bits), Val::I128(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(bits_length, update_length, smt_sbits(bits), Exp::Var(update), solver, info)
            } else {
                set_slice!(bits_length, update_length, smt_sbits(bits), smt_i128(n), Exp::Var(update), solver, info)
            }
        }
        (Val::Bits(bits), Val::I128(n), Val::Bits(update)) => {
            check_slice_update_bounds(bits_length, update_length, smt_i128(n), solver, info)?;
            if update_length == 0 {
                Ok(Val::Bits(bits))
            } else {
                Ok(Val::Bits(bits.set_slice(u32::try_from(n).unwrap(), update)))
            }
        }
        (bits, n, update) => Err(ExecError::Type(format!("set_slice {:?} {:?} {:?}", &bits, &n, &update), info)),
    }
}

fn set_slice<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    // set_slice Sail builtin takes 2 additional integer parameters
    // for the bitvector lengths, which we can ignore.
    set_slice_internal(args[2].clone(), args[3].clone(), args[4].clone(), solver, info)
}

fn set_slice_int_internal<B: BV>(
    int: Val<B>,
    n: Val<B>,
    update: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let update = replace_mixed_bits(update, solver, info)?;
    let update_length = length_bits(&update, solver, info)?;
    match (int, n, update) {
        (Val::Symbolic(int), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(128, update_length, Exp::Var(int), Exp::Var(n), Exp::Var(update), solver, info, false)
        }
        (Val::Symbolic(int), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(128, update_length, Exp::Var(int), Exp::Var(n), smt_sbits(update), solver, info, false)
        }
        (Val::Symbolic(int), Val::I128(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(128, update_length, Exp::Var(int), Exp::Var(update), solver, info, false)
            } else {
                set_slice!(128, update_length, Exp::Var(int), smt_i128(n), Exp::Var(update), solver, info, false)
            }
        }
        (Val::Symbolic(int), Val::I128(n), Val::Bits(update)) => {
            if n == 0 {
                set_slice_n0!(128, update_length, Exp::Var(int), smt_sbits(update), solver, info, false)
            } else {
                set_slice!(128, update_length, Exp::Var(int), smt_i128(n), smt_sbits(update), solver, info, false)
            }
        }
        (Val::I128(int), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(128, update_length, smt_i128(int), Exp::Var(n), Exp::Var(update), solver, info, false)
        }
        (Val::I128(int), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(128, update_length, smt_i128(int), Exp::Var(n), smt_sbits(update), solver, info, false)
        }
        (Val::I128(int), Val::I128(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(128, update_length, smt_i128(int), Exp::Var(update), solver, info, false)
            } else {
                set_slice!(128, update_length, smt_i128(int), smt_i128(n), Exp::Var(update), solver, info, false)
            }
        }
        (Val::I128(int), Val::I128(n), Val::Bits(update)) => {
            check_slice_update_bounds(128, update_length, smt_i128(n), solver, info)?;
            if update_length == 0 {
                Ok(Val::I128(int))
            } else {
                Ok(Val::I128(B::set_slice_int(int, u32::try_from(n).unwrap(), update)))
            }
        }
        (int, n, update) => Err(ExecError::Type(format!("set_slice_int {:?} {:?} {:?}", &int, &n, &update), info)),
    }
}

fn set_slice_int<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    // set_slice_int Sail builtin takes 1 additional integer parameter for the bitvector length,
    // which we can ignore.
    set_slice_int_internal(args[1].clone(), args[2].clone(), args[3].clone(), solver, info)
}

/// op_set_slice is just set_slice_internal with 64-bit integers rather than 128-bit.
pub(crate) fn op_set_slice<B: BV>(
    bits: Val<B>,
    n: Val<B>,
    update: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    // We could support (MixedBits, I64, _) directly if necessary
    let bits = replace_mixed_bits(bits, solver, info)?;
    let update = replace_mixed_bits(update, solver, info)?;
    let bits_length = length_bits(&bits, solver, info)?;
    let update_length = length_bits(&update, solver, info)?;
    match (bits, n, update) {
        (Val::Symbolic(bits), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(bits_length, update_length, Exp::Var(bits), Exp::Var(n), Exp::Var(update), solver, info)
        }
        (Val::Symbolic(bits), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(bits_length, update_length, Exp::Var(bits), Exp::Var(n), smt_sbits(update), solver, info)
        }
        (Val::Symbolic(bits), Val::I64(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(bits_length, update_length, Exp::Var(bits), Exp::Var(update), solver, info)
            } else {
                set_slice!(bits_length, update_length, Exp::Var(bits), smt_i64(n), Exp::Var(update), solver, info)
            }
        }
        (Val::Symbolic(bits), Val::I64(n), Val::Bits(update)) => {
            if n == 0 {
                set_slice_n0!(bits_length, update_length, Exp::Var(bits), smt_sbits(update), solver, info)
            } else {
                set_slice!(bits_length, update_length, Exp::Var(bits), smt_i64(n), smt_sbits(update), solver, info)
            }
        }
        (Val::Bits(bits), Val::Symbolic(n), Val::Symbolic(update)) => {
            set_slice!(bits_length, update_length, smt_sbits(bits), Exp::Var(n), Exp::Var(update), solver, info)
        }
        (Val::Bits(bits), Val::Symbolic(n), Val::Bits(update)) => {
            set_slice!(bits_length, update_length, smt_sbits(bits), Exp::Var(n), smt_sbits(update), solver, info)
        }
        (Val::Bits(bits), Val::I64(n), Val::Symbolic(update)) => {
            if n == 0 {
                set_slice_n0!(bits_length, update_length, smt_sbits(bits), Exp::Var(update), solver, info)
            } else {
                set_slice!(bits_length, update_length, smt_sbits(bits), smt_i64(n), Exp::Var(update), solver, info)
            }
        }
        (Val::Bits(bits), Val::I64(n), Val::Bits(update)) => {
            check_slice_update_bounds(bits_length, update_length, smt_i64(n), solver, info)?;
            if update_length == 0 {
                Ok(Val::Bits(bits))
            } else {
                Ok(Val::Bits(bits.set_slice(u32::try_from(n).unwrap(), update)))
            }
        }
        (bits, n, update) => Err(ExecError::Type(format!("set_slice {:?} {:?} {:?}", &bits, &n, &update), info)),
    }
}

/// `vector_update` is a special case of `set_slice` where the update
/// is a bitvector of length 1. It can also update ordinary (non bit-)
/// vectors.
pub fn vector_update<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if matches!(args[0], Val::VectorPrefix { .. }) {
        let mut args = args.into_iter();
        let Val::VectorPrefix { len, slots } = args.next().unwrap() else { unreachable!() };
        return vector_prefix::access(len, slots, args.next().unwrap(), args.next(), solver, info);
    }
    if sym_bits::is_dynamic(&args[0]) {
        return sym_bits::update_subrange(&args[0], &args[1], &args[2], solver, info);
    }
    // We could support some MixedBits cases directly, if necessary
    if matches!(args[0], Val::Vector(_) | Val::OverlayVector(_)) {
        if !matches!(args[1], Val::I64(_) | Val::I128(_) | Val::Symbolic(_)) {
            return Err(ExecError::Type(format!("vector_update (index) {:?}; args {:?}", &args[1], &args), info));
        }
        let mut args = args.into_iter();
        let v = args.next().unwrap();
        let index = args.next().unwrap();
        return overlay_vector::update(v, &index, args.next().unwrap(), solver, info);
    }
    let arg0 = replace_mixed_bits(args[0].clone(), solver, info)?;
    match arg0 {
        Val::Bits(_) => {
            // If the argument is a bitvector then `vector_update` is a special case of `set_slice`
            // where the update is a bitvector of length 1
            set_slice_internal(arg0, args[1].clone(), args[2].clone(), solver, info)
        }
        Val::Symbolic(v) if solver.is_bitvector(v) => {
            set_slice_internal(arg0, args[1].clone(), args[2].clone(), solver, info)
        }
        _ => Err(ExecError::Type(format!("vector_update {:?}", &arg0), info)),
    }
}

fn vector_update_subrange<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if sym_bits::supports_update_subrange(&args, solver) {
        return sym_bits::update_subrange(&args[0], &args[2], &args[3], solver, info);
    }
    set_slice_internal(args[0].clone(), args[2].clone(), args[3].clone(), solver, info)
}

fn undefined_vector<B: BV>(
    len: Val<B>,
    elem: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let len = concretize_proven_i128(len, solver, info)?;
    panic_if_negative_concretized_nat("undefined_vector", &len);
    if let Val::I128(len) = len {
        if let Ok(len) = usize::try_from(len) {
            Ok(Val::Vector(vec![elem; len]))
        } else {
            Err(ExecError::Overflow)
        }
    } else {
        Err(ExecError::SymbolicLength("undefined_vector", info))
    }
}

fn bitvector_update<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    op_set_slice(args[0].clone(), args[1].clone(), args[2].clone(), solver, info)
}

fn get_slice_int_internal<B: BV>(
    length: Val<B>,
    n: Val<B>,
    from: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let length = concretize_proven_i128(length, solver, info)?;
    panic_if_negative_concretized_nat("get_slice_int", &length);
    let (cap, dynamic_width) = match length {
        Val::I128(length) => {
            if let (Val::I128(n), Val::I128(from @ 0..=127)) = (&n, &from) {
                if length <= B::MAX_WIDTH as i128 {
                    return Ok(Val::Bits(B::get_slice_int(length as u32, *n, *from as u32)));
                }
            }
            (u32::try_from(length).map_err(|_| ExecError::Overflow)?, None)
        }
        Val::Symbolic(_) => {
            let width = int_exp_128(&length, solver, "get_slice_int", info)?;
            let Some(cap) = sym_bits::output_width_cap(&width, 0, "get_slice_int", solver, info)? else {
                return Err(ExecError::SymbolicLength("get_slice_int", info));
            };
            (cap, Some(width))
        }
        _ => return Err(ExecError::Type(format!("get_slice_int length is {length:?}"), info)),
    };
    if !matches!(n, Val::Symbolic(_) | Val::I128(_)) {
        return Err(ExecError::Type(format!("get_slice_int integer is {n:?}"), info));
    }
    if cap == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }
    let bits = smt_value(&n, info)?;
    // 整数右移必须保留符号位，包括起点已超出 127 的情况。
    let shifted = match from {
        Val::I64(from) => Exp::Bvashr(Box::new(bits), Box::new(smt_i128(i128::from(from)))),
        Val::I128(from) => Exp::Bvashr(Box::new(bits), Box::new(smt_i128(from))),
        Val::Symbolic(from) => smt_shift(
            bits.clone(),
            128,
            Exp::Var(from),
            solver.length(from).expect("整数切片索引必须是位向量"),
            Exp::Bvashr,
            Exp::SignExtend(127, Box::new(Exp::Extract(127, 127, Box::new(bits)))),
        ),
        value => return Err(ExecError::Type(format!("get_slice_int from {value:?}"), info)),
    };
    let data = match cap.cmp(&128) {
        std::cmp::Ordering::Less => Exp::Extract(cap - 1, 0, Box::new(shifted)),
        std::cmp::Ordering::Equal => shifted,
        std::cmp::Ordering::Greater => Exp::SignExtend(cap - 128, Box::new(shifted)),
    };
    match dynamic_width {
        Some(width) => sym_bits::with_output_width(data, width, cap, solver, info),
        None => solver.define_bitvector(data, info).into(),
    }
}

fn get_slice_int<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    get_slice_int_internal(args[0].clone(), args[1].clone(), args[2].clone(), solver, info)
}

fn unit_noop<B: BV>(
    _: Vec<Val<B>>,
    _: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn unimplemented<B: BV>(
    _: Vec<Val<B>>,
    _: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    Err(ExecError::Unimplemented)
}

pub(crate) fn eq_string<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    fn compare<B: BV>(
        lhs: &Val<B>,
        rhs: &Val<B>,
        solver: &mut Solver<B>,
        info: SourceLoc,
    ) -> Result<Val<B>, ExecError> {
        let (guard, yes, no) = match (lhs, rhs) {
            (Val::String(lhs), Val::String(rhs)) => return Ok(Val::Bool(lhs == rhs)),
            (Val::Guarded(left_guard, left), Val::Guarded(right_guard, right)) if left_guard == right_guard => {
                (left_guard, (&left.0, &right.0), (&left.1, &right.1))
            }
            (Val::Guarded(guard, values), rhs) => (guard, (&values.0, rhs), (&values.1, rhs)),
            (lhs, Val::Guarded(guard, values)) => (guard, (lhs, &values.0), (lhs, &values.1)),
            (a, b) if text::is_string(a) && text::is_string(b) => return text::equal(a, b, solver, info),
            _ => return Err(ExecError::Type(format!("eq_string {lhs:?} {rhs:?}"), info)),
        };
        let yes = compare(yes.0, yes.1, solver, info)?;
        let no = compare(no.0, no.1, solver, info)?;
        crate::primop_util::build_ite(*guard, &yes, &no, solver, info)
    }
    compare(&lhs, &rhs, solver, info)
}

fn concat_str<B: BV>(lhs: Val<B>, rhs: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (lhs, rhs) {
        (Val::String(lhs), Val::String(rhs)) => Ok(Val::String(format!("{}{}", lhs, rhs))),
        (lhs, rhs) if text::is_string(&lhs) && text::is_string(&rhs) => Ok(Val::StringConcat(Box::new((lhs, rhs)))),
        (lhs, rhs) => Err(ExecError::Type(format!("concat_str {:?} {:?}", &lhs, &rhs), info)),
    }
}

fn hex_str<B: BV>(n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    text::format(n, crate::ir::TextFormat::Hex, solver, info)
}

fn dec_str<B: BV>(n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    text::format(n, crate::ir::TextFormat::Decimal, solver, info)
}

// Strings can never be symbolic
fn undefined_string<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Poison)
}

fn string_to_i128<B: BV>(s: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if let Val::String(s) = s {
        if let Ok(n) = i128::from_str(&s) {
            Ok(Val::I128(n))
        } else {
            Err(ExecError::Overflow)
        }
    } else {
        Err(ExecError::Type(format!("%string->%int {:?}", &s), info))
    }
}

// 如果某个备选比较会失败，交给当前指令的候选事务保存错误叶。
fn guarded_comparison_arm<B: BV>(
    guard: Sym,
    result: Result<Val<B>, ExecError>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    result.map_err(|error| match error {
        ExecError::Type(..) | ExecError::SymbolicLength(..) | ExecError::ConcreteChoice(..) => {
            ExecError::ConcreteChoice(guard, info)
        }
        _ => error,
    })
}

fn compare_guarded<B: BV>(
    left: Val<B>,
    right: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
    compare: Binary<B>,
) -> Result<Val<B>, ExecError> {
    let (guard, yes, no) = match (left, right) {
        (Val::Guarded(a, left), Val::Guarded(b, right)) if a == b => (a, (left.0, right.0), (left.1, right.1)),
        (Val::Guarded(guard, values), right) => (guard, (values.0, right.clone()), (values.1, right)),
        (left, Val::Guarded(guard, values)) => (guard, (left.clone(), values.0), (left, values.1)),
        _ => unreachable!("比较的至少一个操作数必须有守卫"),
    };
    match solver.structural_bool(&Exp::Var(guard)) {
        Some(true) => compare(yes.0, yes.1, solver, info),
        Some(false) => compare(no.0, no.1, solver, info),
        None => {
            let yes = guarded_comparison_arm(guard, compare(yes.0, yes.1, solver, info), info)?;
            let no = guarded_comparison_arm(guard, compare(no.0, no.1, solver, info), info)?;
            crate::primop_util::build_ite(guard, &yes, &no, solver, info)
        }
    }
}

pub fn eq_anything<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if matches!(lhs, Val::FormattedString(..) | Val::StringConcat(_))
        || matches!(rhs, Val::FormattedString(..) | Val::StringConcat(_))
    {
        return eq_string(lhs, rhs, solver, info);
    }
    if matches!(lhs, Val::Guarded(..)) || matches!(rhs, Val::Guarded(..)) {
        return compare_guarded(lhs, rhs, solver, info, eq_anything);
    }
    if (sym_bits::is_dynamic(&lhs) || sym_bits::is_dynamic(&rhs))
        && guarded_bits::is_bits(&lhs, solver)
        && guarded_bits::is_bits(&rhs, solver)
    {
        return sym_bits::compare(&lhs, &rhs, None, solver, info);
    }
    let (mut lhs, mut rhs) = (lhs, rhs);
    materialize_overlays(&mut lhs, solver, info)?;
    materialize_overlays(&mut rhs, solver, info)?;
    sym_bits::concretize(&mut lhs, solver, info)?;
    sym_bits::concretize(&mut rhs, solver, info)?;
    if let (Some(left), Some(right)) = (merge_bit_width(&lhs, solver, info)?, merge_bit_width(&rhs, solver, info)?) {
        if left != right {
            return Ok(Val::Bool(false));
        }
    }
    match (replace_mixed_bits(lhs, solver, info)?, replace_mixed_bits(rhs, solver, info)?) {
        (Val::Symbolic(lhs), Val::Symbolic(rhs)) => {
            solver.define_const(Exp::Eq(Box::new(Exp::Var(lhs)), Box::new(Exp::Var(rhs))), info).into()
        }
        (lhs, Val::Symbolic(rhs)) => {
            solver.define_const(Exp::Eq(Box::new(smt_value(&lhs, info)?), Box::new(Exp::Var(rhs))), info).into()
        }
        (Val::Symbolic(lhs), rhs) => {
            solver.define_const(Exp::Eq(Box::new(Exp::Var(lhs)), Box::new(smt_value(&rhs, info)?)), info).into()
        }

        (Val::Bits(lhs), Val::Bits(rhs)) => Ok(Val::Bool(lhs == rhs)),
        (Val::Enum(lhs), Val::Enum(rhs)) => Ok(Val::Bool(lhs == rhs)),
        (Val::Bool(lhs), Val::Bool(rhs)) => Ok(Val::Bool(lhs == rhs)),
        (Val::I128(lhs), Val::I128(rhs)) => Ok(Val::Bool(lhs == rhs)),
        (Val::I64(lhs), Val::I64(rhs)) => Ok(Val::Bool(lhs == rhs)),
        // 整数具体化可能保留同宽 BV 表示，须与上面的符号等式保持一致。
        (Val::Bits(bits), Val::I64(integer)) | (Val::I64(integer), Val::Bits(bits)) if bits.len() == 64 => {
            Ok(Val::Bool(bits.signed() == i128::from(integer)))
        }
        (Val::Bits(bits), Val::I128(integer)) | (Val::I128(integer), Val::Bits(bits)) if bits.len() == 128 => {
            Ok(Val::Bool(bits.signed() == integer))
        }
        (Val::Struct(lhs), Val::Struct(rhs)) => {
            let mut vars = vec![];
            for (k, lhs_v) in lhs {
                let rhs_v = match rhs.get(&k) {
                    Some(v) => v,
                    None => return Err(ExecError::Type("eq_anything None".to_string(), info)),
                };
                let result = eq_anything(lhs_v, rhs_v.clone(), solver, info)?;
                match result {
                    Val::Bool(true) => (),
                    Val::Bool(false) => return Ok(Val::Bool(false)),
                    Val::Symbolic(r) => vars.push(r),
                    _ => return Err(ExecError::Type(format!("eq_anything {:?}", &result), info)),
                }
            }
            match vars.pop() {
                None => Ok(Val::Bool(true)),
                Some(init) => {
                    let exp = vars
                        .iter()
                        .map(|v| Exp::Var(*v))
                        .fold(Exp::Var(init), |e1, e2| Exp::And(Box::new(e1), Box::new(e2)));
                    solver.define_const(exp, info).into()
                }
            }
        }
        (Val::Ctor(lhs_name, lhs_val), Val::Ctor(rhs_name, rhs_val)) => {
            if lhs_name == rhs_name {
                eq_anything(*lhs_val, *rhs_val, solver, info)
            } else {
                Ok(Val::Bool(false))
            }
        }
        (Val::SymbolicCtor(l_sym, l_ctors), Val::SymbolicCtor(r_sym, r_ctors)) => {
            let mut equal_payload = Exp::Bool(false);
            let mut common = false;
            for (id, left) in l_ctors {
                let Some(right) = r_ctors.get(&id) else { continue };
                let both_tags = Exp::And(
                    Box::new(Exp::Eq(Box::new(Exp::Var(l_sym)), Box::new(id.to_smt()))),
                    Box::new(Exp::Eq(Box::new(Exp::Var(r_sym)), Box::new(id.to_smt()))),
                );
                if solver
                    .check_candidate_sat_with(&both_tags, info)
                    .map(|result| result.is_unsat())
                    .transpose()?
                    .unwrap_or(false)
                {
                    continue;
                }
                common = true;
                let payload = match eq_anything(left, right.clone(), solver, info) {
                    Ok(payload) => payload,
                    Err(ExecError::Type(..))
                        if solver
                            .check_candidate_sat_with(&Exp::Not(Box::new(both_tags)), info)
                            .map(|result| result.is_sat())
                            .transpose()?
                            .unwrap_or(true) =>
                    {
                        return Err(ExecError::SymbolicLength("eq_anything", info));
                    }
                    Err(error) => return Err(error),
                };
                let payload = match payload {
                    Val::Bool(value) => Exp::Bool(value),
                    Val::Symbolic(sym) => Exp::Var(sym),
                    value => panic!("载荷相等比较必须返回布尔值：{value:?}"),
                };
                equal_payload = Exp::Ite(
                    Box::new(Exp::Eq(Box::new(Exp::Var(l_sym)), Box::new(id.to_smt()))),
                    Box::new(payload),
                    Box::new(equal_payload),
                );
            }
            if !common {
                return Ok(Val::Bool(false));
            }
            solver
                .define_const(
                    Exp::And(
                        Box::new(Exp::Eq(Box::new(Exp::Var(l_sym)), Box::new(Exp::Var(r_sym)))),
                        Box::new(equal_payload),
                    ),
                    info,
                )
                .into()
        }
        (Val::SymbolicCtor(sym, constructors), Val::Ctor(id, payload))
        | (Val::Ctor(id, payload), Val::SymbolicCtor(sym, constructors)) => {
            let Some(value) = constructors.get(&id) else { return Ok(Val::Bool(false)) };
            let equal_tag = Exp::Eq(Box::new(Exp::Var(sym)), Box::new(id.to_smt()));
            if solver
                .check_candidate_sat_with(&equal_tag, info)
                .map(|result| result.is_unsat())
                .transpose()?
                .unwrap_or(false)
            {
                return Ok(Val::Bool(false));
            }
            let equal_payload = match eq_anything(value.clone(), *payload, solver, info) {
                Ok(payload) => payload,
                Err(ExecError::Type(..))
                    if solver
                        .check_candidate_sat_with(&Exp::Not(Box::new(equal_tag.clone())), info)
                        .map(|result| result.is_sat())
                        .transpose()?
                        .unwrap_or(true) =>
                {
                    return Err(ExecError::SymbolicLength("eq_anything", info));
                }
                Err(error) => return Err(error),
            };
            match equal_payload {
                Val::Bool(false) => Ok(Val::Bool(false)),
                Val::Bool(true) => solver.define_const(equal_tag, info).into(),
                Val::Symbolic(payload) => {
                    solver.define_const(Exp::And(Box::new(equal_tag), Box::new(Exp::Var(payload))), info).into()
                }
                value => panic!("载荷相等比较必须返回布尔值：{value:?}"),
            }
        }
        (Val::Unit, Val::Unit) => Ok(Val::Bool(true)),

        // TODO: hack because C backend uses null for nil
        (Val::List(lhs), Val::Poison) => Ok(Val::Bool(lhs.is_empty())),
        (Val::Poison, Val::List(rhs)) => Ok(Val::Bool(rhs.is_empty())),

        (lhs, rhs) => Err(ExecError::Type(format!("eq_anything {:?} {:?}", &lhs, &rhs), info)),
    }
}

pub(crate) fn neq_anything<B: BV>(
    lhs: Val<B>,
    rhs: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if let (Some(left), Some(right)) = (merge_bit_width(&lhs, solver, info)?, merge_bit_width(&rhs, solver, info)?) {
        if left != right {
            return Ok(Val::Bool(true));
        }
    }
    match (replace_mixed_bits(lhs, solver, info)?, replace_mixed_bits(rhs, solver, info)?) {
        (Val::Symbolic(lhs), Val::Symbolic(rhs)) => {
            solver.define_const(Exp::Neq(Box::new(Exp::Var(lhs)), Box::new(Exp::Var(rhs))), info).into()
        }
        (lhs, Val::Symbolic(rhs)) => {
            solver.define_const(Exp::Neq(Box::new(smt_value(&lhs, info)?), Box::new(Exp::Var(rhs))), info).into()
        }
        (Val::Symbolic(lhs), rhs) => {
            solver.define_const(Exp::Neq(Box::new(Exp::Var(lhs)), Box::new(smt_value(&rhs, info)?)), info).into()
        }

        (lhs, rhs) => not_bool(eq_anything(lhs, rhs, solver, info)?, solver, info),
    }
}

fn string_startswith<B: BV>(
    s: Val<B>,
    prefix: Val<B>,
    _: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match (s, prefix) {
        (Val::String(s), Val::String(prefix)) => Ok(Val::Bool(s.starts_with(&prefix))),
        other => Err(ExecError::Type(format!("string_startswith {:?}", &other), info)),
    }
}

fn string_length<B: BV>(s: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    if let Val::String(s) = s {
        Ok(Val::I128(s.len() as i128))
    } else {
        Err(ExecError::Type(format!("string_length {:?}", &s), info))
    }
}

fn string_drop<B: BV>(s: Val<B>, n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let n = concretize_proven_i128(n, solver, info)?;
    match (s, n) {
        (Val::String(s), Val::I128(n)) => Ok(Val::String(s.get((n as usize)..).unwrap_or("").to_string())),
        (Val::String(_), Val::Symbolic(_)) => Err(ExecError::SymbolicLength("string_drop", info)),
        other => Err(ExecError::Type(format!("string_drop {:?}", &other), info)),
    }
}

fn string_take<B: BV>(s: Val<B>, n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let n = concretize_proven_i128(n, solver, info)?;
    match (s, n) {
        (Val::String(s), Val::I128(n)) => Ok(Val::String(s.get(..(n as usize)).unwrap_or(&s).to_string())),
        (Val::String(_), Val::Symbolic(_)) => Err(ExecError::SymbolicLength("string_take", info)),
        other => Err(ExecError::Type(format!("string_take {:?}", &other), info)),
    }
}

fn string_of_bits<B: BV>(v: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    text::format(v, crate::ir::TextFormat::Bits, solver, info)
}

fn decimal_string_of_bits<B: BV>(v: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    text::format(v, crate::ir::TextFormat::Decimal, solver, info)
}

fn string_of_int<B: BV>(n: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    dec_str(n, solver, info)
}

fn putchar<B: BV>(_c: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    //if let Val::I128(c) = c {
    //    eprintln!("Stdout: {}", char::from(c as u8))
    //}
    Ok(Val::Unit)
}

fn print<B: BV>(message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if text::is_string(&message) && !matches!(message, Val::String(_)) {
        eprintln!("{message:?}");
    }
    Ok(Val::Unit)
}

fn prerr<B: BV>(message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if text::is_string(&message) && !matches!(message, Val::String(_)) {
        eprintln!("{message:?}");
    }
    Ok(Val::Unit)
}

fn print_string<B: BV>(prefix: Val<B>, message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if !matches!((&prefix, &message), (Val::String(_), Val::String(_))) {
        eprintln!("{prefix:?} {message:?}");
    }
    Ok(Val::Unit)
}

fn prerr_string<B: BV>(prefix: Val<B>, message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if !matches!((&prefix, &message), (Val::String(_), Val::String(_))) {
        eprintln!("{prefix:?} {message:?}");
    }
    Ok(Val::Unit)
}

fn print_int<B: BV>(_prefix: Val<B>, _n: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn prerr_int<B: BV>(_prefix: Val<B>, _n: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn print_endline<B: BV>(message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if text::is_string(&message) && !matches!(message, Val::String(_)) {
        eprintln!("{message:?}");
    }
    Ok(Val::Unit)
}

fn prerr_endline<B: BV>(message: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    if text::is_string(&message) && !matches!(message, Val::String(_)) {
        eprintln!("{message:?}");
    }
    Ok(Val::Unit)
}

fn print_bits<B: BV>(_message: Val<B>, _bits: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    //if let Val::String(message) = message {
    //    eprintln!("Stdout: {}{:?}", message, bits)
    //}
    Ok(Val::Unit)
}

fn prerr_bits<B: BV>(_message: Val<B>, _bits: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    //if let Val::String(message) = message {
    //    eprintln!("Stderr: {}{:?}", message, bits)
    //}
    Ok(Val::Unit)
}

fn undefined_bitvector<B: BV>(sz: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let sz = concretize_proven_i128(sz, solver, info)?;
    panic_if_negative_concretized_nat("undefined_bitvector", &sz);
    match sz {
        Val::I128(0) => Ok(Val::Bits(B::zeros(0))),
        Val::I128(sz) => solver.declare_bitvector(sz.try_into().map_err(|_| ExecError::Overflow)?, info).into(),
        Val::Symbolic(_) => Err(ExecError::SymbolicLength("undefined_bitvector", info)),
        sz => Err(ExecError::Type(format!("undefined_bitvector {:?}", &sz), info)),
    }
}

fn undefined_bit<B: BV>(_: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    solver.declare_bitvector(1, info).into()
}

fn undefined_bool<B: BV>(_: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    solver.declare_const(Ty::Bool, info).into()
}

fn undefined_int<B: BV>(_: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    solver.declare_const(Ty::BitVec(128), info).into()
}

fn undefined_nat<B: BV>(_: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let sym = solver.declare_const(Ty::BitVec(128), info);
    solver.add(Def::Assert(Exp::Bvsge(Box::new(Exp::Var(sym)), Box::new(smt_i128(0)))));
    Ok(Val::Symbolic(sym))
}

fn undefined_range<B: BV>(
    lo: Val<B>,
    hi: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let sym = solver.declare_const(Ty::BitVec(128), info);
    solver.add(Def::Assert(Exp::Bvsle(Box::new(smt_value(&lo, info)?), Box::new(Exp::Var(sym)))));
    solver.add(Def::Assert(Exp::Bvsle(Box::new(Exp::Var(sym)), Box::new(smt_value(&hi, info)?))));
    Ok(Val::Symbolic(sym))
}

fn undefined_unit<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn one_if<B: BV>(condition: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match condition {
        Val::Bool(true) => Ok(Val::Bits(B::BIT_ONE)),
        Val::Bool(false) => Ok(Val::Bits(B::BIT_ZERO)),
        Val::Symbolic(v) => solver
            .define_bitvector(
                Exp::Ite(Box::new(Exp::Var(v)), Box::new(smt_sbits(B::BIT_ONE)), Box::new(smt_sbits(B::BIT_ZERO))),
                info,
            )
            .into(),
        _ => Err(ExecError::Type(format!("one_if {:?}", &condition), info)),
    }
}

fn zero_if<B: BV>(condition: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match condition {
        Val::Bool(true) => Ok(Val::Bits(B::BIT_ZERO)),
        Val::Bool(false) => Ok(Val::Bits(B::BIT_ONE)),
        Val::Symbolic(v) => solver
            .define_bitvector(
                Exp::Ite(Box::new(Exp::Var(v)), Box::new(smt_sbits(B::BIT_ZERO)), Box::new(smt_sbits(B::BIT_ONE))),
                info,
            )
            .into(),
        other => Err(ExecError::Type(format!("one_if {:?}", &other), info)),
    }
}

fn cons<B: BV>(x: Val<B>, xs: Val<B>, _: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match xs {
        /* TODO: Make this not a hack */
        Val::Poison => Ok(Val::List(vec![x])),
        Val::List(mut xs) => {
            xs.push(x);
            Ok(Val::List(xs))
        }
        _ => Err(ExecError::Type(format!("cons {:?}", &xs), info)),
    }
}

fn vector_init<B: BV>(len: Val<B>, init: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let len = concretize_proven_i128(len, solver, info)?;
    panic_if_negative_concretized_nat("vector_init", &len);
    match len {
        Val::I128(n) => Ok(Val::Vector(vec![init; n as usize])),
        Val::Symbolic(_) => Err(ExecError::SymbolicLength("vector_init", info)),
        _ => Err(ExecError::SymbolicLength("vector_init", info)),
    }
}

fn expect_i128_arg<B: BV>(
    value: &Val<B>,
    name: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<i128, ExecError> {
    match value {
        Val::I128(value) => Ok(*value),
        Val::I64(value) => Ok(i128::from(*value)),
        Val::Symbolic(sym) => proven_symbolic_i128(*sym, solver, info)?
            .ok_or_else(|| ExecError::Type(format!("{} {:?}", name, value), info)),
        _ => Err(ExecError::Type(format!("{} {:?}", name, value), info)),
    }
}

fn expect_bits_arg<B: BV>(
    value: Val<B>,
    name: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match replace_mixed_bits(value, solver, info)? {
        bits @ (Val::Bits(_) | Val::Symbolic(_)) => Ok(bits),
        value => Err(ExecError::Type(format!("{} {:?}", name, value), info)),
    }
}

fn vreg_element<B: BV>(
    reg: Val<B>,
    offset: u32,
    sew: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match reg {
        Val::Bits(bits) => match bits.slice(offset, sew) {
            Some(element) => Ok(Val::Bits(element)),
            None => Err(ExecError::Type(format!("isla_read_vreg concrete slice {} {}", offset, sew), info)),
        },
        Val::Symbolic(reg) => {
            solver.define_bitvector(Exp::Extract(offset + sew - 1, offset, Box::new(Exp::Var(reg))), info).into()
        }
        value => Err(ExecError::Type(format!("isla_read_vreg element {:?}", value), info)),
    }
}

fn isla_read_vreg_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 11 {
        return Err(ExecError::Type(format!("isla_read_vreg expected 11 arguments, got {}", args.len()), info));
    }

    let [num_elem_arg, sew_arg, vrid_arg] = std::array::from_fn(|i| args[i].clone());
    let regs = args
        .into_iter()
        .skip(3)
        .map(|arg| expect_bits_arg(arg, "isla_read_vreg register", solver, info))
        .collect::<Result<Vec<_>, _>>()?;

    let vlen = length_bits(&regs[0], solver, info)?;
    for reg in &regs[1..] {
        if length_bits(reg, solver, info)? != vlen {
            return Err(ExecError::Type("isla_read_vreg register width mismatch".to_string(), info));
        }
    }

    if solver.region_queries_deferred()
        && [&num_elem_arg, &sew_arg, &vrid_arg].iter().any(|v| matches!(v, Val::Symbolic(_)))
    {
        return vector_bits::read_symbolic_layout(num_elem_arg, sew_arg, vrid_arg, &regs, vlen, solver, info);
    }
    let sew = expect_concrete_len(sew_arg, "isla_read_vreg", solver, info)?;
    let sew = u32::try_from(sew).map_err(|_| ExecError::Overflow)?;
    let vrid = concretize_proven_i128(vrid_arg, solver, info)?;
    if matches!(vrid, Val::Symbolic(_)) {
        return Err(ExecError::SymbolicLength("isla_read_vreg", info));
    }
    let vrid = usize::try_from(expect_i128_arg(&vrid, "isla_read_vreg vrid", solver, info)?)
        .map_err(|_| ExecError::Overflow)?;

    if !matches!(sew, 8 | 16 | 32 | 64) {
        return Err(ExecError::Type(format!("isla_read_vreg invalid SEW {}", sew), info));
    }

    if vlen == 0 || vlen % sew != 0 {
        return Err(ExecError::Type(format!("isla_read_vreg invalid VLEN {} for SEW {}", vlen, sew), info));
    }
    let elem_per_reg = (vlen / sew) as usize;
    let max_num_elem = elem_per_reg * regs.len();
    let num_elem = expect_concrete_len(num_elem_arg, "isla_read_vreg", solver, info)?;
    if num_elem > max_num_elem || vrid >= 32 {
        return Err(ExecError::Type(format!("isla_read_vreg out of range num_elem={} vrid={}", num_elem, vrid), info));
    }

    let mut result = Vec::with_capacity(num_elem);
    for i in 0..num_elem {
        let reg_index = i / elem_per_reg;
        let elem_index = i % elem_per_reg;
        result.push(vreg_element(regs[reg_index].clone(), (elem_index as u32) * sew, sew, solver, info)?);
    }

    Ok(Val::Vector(result))
}

fn isla_read_vreg<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_read_vreg_internal(args, solver, info)
}

fn int_exp_128<B: BV>(
    value: &Val<B>,
    solver: &mut Solver<B>,
    name: &str,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    match value {
        Val::I128(value) => Ok(smt_i128(*value)),
        Val::I64(value) => Ok(smt_i128(i128::from(*value))),
        Val::Symbolic(sym) => match solver.length(*sym) {
            Some(128) => Ok(Exp::Var(*sym)),
            Some(width) if width < 128 => Ok(Exp::SignExtend(128 - width, Box::new(Exp::Var(*sym)))),
            Some(width) => Err(ExecError::Type(format!("{} unsupported integer width {}", name, width), info)),
            None => Err(ExecError::Type(format!("{} unknown symbolic integer width", name), info)),
        },
        value => Err(ExecError::Type(format!("{} {:?}", name, value), info)),
    }
}

fn concrete_i128_arg<B: BV>(value: &Val<B>) -> Option<i128> {
    match value {
        Val::I128(value) => Some(*value),
        Val::I64(value) => Some(i128::from(*value)),
        _ => None,
    }
}

fn isla_select_int_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("isla_select_int expected 3 arguments, got {}", args.len()), info));
    }

    let condition = args[0].clone();
    let true_value = args[1].clone();
    let false_value = args[2].clone();

    match condition {
        Val::Bool(true) => Ok(true_value),
        Val::Bool(false) => Ok(false_value),
        Val::Symbolic(condition) => {
            let true_exp = int_exp_128(&true_value, solver, "isla_select_int true value", info)?;
            let false_exp = int_exp_128(&false_value, solver, "isla_select_int false value", info)?;
            solver
                .define_const(Exp::Ite(Box::new(Exp::Var(condition)), Box::new(true_exp), Box::new(false_exp)), info)
                .into()
        }
        value => Err(ExecError::Type(format!("isla_select_int condition {:?}", value), info)),
    }
}

fn isla_select_int<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_select_int_internal(args, solver, info)
}

fn concrete_bit<B: BV>(bits: B, bit: u32) -> Result<bool, ExecError> {
    bits.slice(bit, 1).map(|bit| bit == B::BIT_ONE).ok_or(ExecError::Overflow)
}

fn symbolic_bit<B: BV>(bits: &Val<B>, bit: u32, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    match bits {
        Val::Bits(bits) => Ok(Exp::Bits64(if concrete_bit(*bits, bit)? { B64::BIT_ONE } else { B64::BIT_ZERO })),
        Val::Symbolic(sym) => Ok(Exp::Extract(bit, bit, Box::new(Exp::Var(*sym)))),
        value => Err(ExecError::Type(format!("isla_init_mask vm bit {:?}", value), info)),
    }
}

fn bool_bit_exp(cond: Exp<Sym>) -> Exp<Sym> {
    Exp::Ite(Box::new(cond), Box::new(Exp::Bits64(B64::BIT_ONE)), Box::new(Exp::Bits64(B64::BIT_ZERO)))
}

fn bits_nonzero_exp<B: BV>(bits: &Val<B>, high: u32, low: u32, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    if high < low {
        return Ok(Exp::Bool(false));
    }
    let width = high - low + 1;
    let slice = if high == low {
        symbolic_bit(bits, low, info)?
    } else {
        Exp::Extract(high, low, Box::new(smt_value(bits, info)?))
    };
    Ok(Exp::Neq(Box::new(slice), Box::new(smt_zeros(i128::from(width)))))
}

fn bits_eq_u64<B: BV>(
    bits: &Val<B>,
    expected: u64,
    width: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    let actual_width = length_bits(bits, solver, info)?;
    if actual_width != width {
        return Err(ExecError::Type(format!("bits_eq_u64 width {} != {}", actual_width, width), info));
    }
    Ok(Exp::Eq(Box::new(smt_value(bits, info)?), Box::new(bits64(expected, width))))
}

fn fixed_rounding_incr_for_shift<B: BV>(
    vec_elem: &Val<B>,
    shift: u32,
    rounding_mode: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    if shift == 0 {
        return Ok(Exp::Bits64(B64::BIT_ZERO));
    }

    let round_bit = symbolic_bit(vec_elem, shift - 1, info)?;
    let sticky_before_round = if shift == 1 {
        Exp::Bits64(B64::BIT_ZERO)
    } else {
        bool_bit_exp(bits_nonzero_exp(vec_elem, shift - 2, 0, info)?)
    };
    let sticky_through_round = bool_bit_exp(bits_nonzero_exp(vec_elem, shift - 1, 0, info)?);
    let next_bit = symbolic_bit(vec_elem, shift, info)?;

    let rnu = round_bit.clone();
    let rne =
        Exp::Bvand(Box::new(round_bit), Box::new(Exp::Bvor(Box::new(sticky_before_round), Box::new(next_bit.clone()))));
    let rtz = Exp::Bits64(B64::BIT_ZERO);
    let rod = Exp::Bvand(Box::new(Exp::Bvnot(Box::new(next_bit))), Box::new(sticky_through_round));

    Ok(Exp::Ite(
        Box::new(bits_eq_u64(rounding_mode, 0, 2, solver, info)?),
        Box::new(rnu),
        Box::new(Exp::Ite(
            Box::new(bits_eq_u64(rounding_mode, 1, 2, solver, info)?),
            Box::new(rne),
            Box::new(Exp::Ite(Box::new(bits_eq_u64(rounding_mode, 2, 2, solver, info)?), Box::new(rtz), Box::new(rod))),
        )),
    ))
}

fn concrete_low_nonzero<B: BV>(bits: B, high: u32) -> Result<bool, ExecError> {
    for bit in 0..=high {
        if concrete_bit(bits, bit)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn fixed_rounding_incr_concrete<B: BV>(vec_elem: B, shift: i128, rounding_mode: B) -> Result<Val<B>, ExecError> {
    if shift < 0 || shift >= i128::from(vec_elem.len()) {
        return Err(ExecError::Overflow);
    }
    if shift == 0 {
        return Ok(Val::Bits(B::BIT_ZERO));
    }

    let shift = u32::try_from(shift).map_err(|_| ExecError::Overflow)?;
    let increment = match rounding_mode.unsigned() {
        0 => concrete_bit(vec_elem, shift - 1)?,
        1 => {
            concrete_bit(vec_elem, shift - 1)?
                && ((shift != 1 && concrete_low_nonzero(vec_elem, shift - 2)?) || concrete_bit(vec_elem, shift)?)
        }
        2 => false,
        3 => !concrete_bit(vec_elem, shift)? && concrete_low_nonzero(vec_elem, shift - 1)?,
        _ => return Err(ExecError::Overflow),
    };

    Ok(Val::Bits(if increment { B::BIT_ONE } else { B::BIT_ZERO }))
}

fn isla_fixed_rounding_incr_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(
            format!("isla_fixed_rounding_incr expected 3 arguments, got {}", args.len()),
            info,
        ));
    }

    let vec_elem = expect_bits_arg(args[0].clone(), "isla_fixed_rounding_incr vec_elem", solver, info)?;
    let shift_amount = concretize_proven_i128(args[1].clone(), solver, info)?;
    let rounding_mode = expect_bits_arg(args[2].clone(), "isla_fixed_rounding_incr rounding_mode", solver, info)?;
    let len = length_bits(&vec_elem, solver, info)?;
    if len == 0 {
        return Err(ExecError::Type("isla_fixed_rounding_incr empty vec_elem".to_string(), info));
    }

    if let (Val::Bits(vec_elem_bits), Some(shift), Val::Bits(rounding_mode_bits)) =
        (&vec_elem, concrete_i128_arg(&shift_amount), &rounding_mode)
    {
        return fixed_rounding_incr_concrete(*vec_elem_bits, shift, *rounding_mode_bits);
    }

    let shift_exp = int_exp_128(&shift_amount, solver, "isla_fixed_rounding_incr shift_amount", info)?;
    solver.add(Def::Assert(Exp::Bvsge(Box::new(shift_exp.clone()), Box::new(smt_i128(0)))));
    solver.add(Def::Assert(Exp::Bvslt(Box::new(shift_exp.clone()), Box::new(smt_i128(i128::from(len))))));

    let mut exp = Exp::Bits64(B64::BIT_ZERO);
    for shift in (0..len).rev() {
        exp = Exp::Ite(
            Box::new(Exp::Eq(Box::new(shift_exp.clone()), Box::new(smt_i128(i128::from(shift))))),
            Box::new(fixed_rounding_incr_for_shift(&vec_elem, shift, &rounding_mode, solver, info)?),
            Box::new(exp),
        );
    }

    solver.define_bitvector(exp, info).into()
}

fn isla_fixed_rounding_incr<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_fixed_rounding_incr_internal(args, solver, info)
}

fn isla_init_mask_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 5 {
        return Err(ExecError::Type(format!("isla_init_mask expected 5 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let start_element = concrete_i128_arg(&args[1]);
    let end_element = concrete_i128_arg(&args[2]);
    let real_num_elem = concrete_i128_arg(&args[3]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_init_mask vm", solver, info)?;
    let len = length_bits(&vm_val, solver, info)?;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as u32 != len {
            return Err(ExecError::Type(format!("isla_init_mask num_elem {} != mask length {}", num_elem, len), info));
        }
    }

    if len == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }

    if let (Some(start_element), Some(end_element), Some(real_num_elem), Val::Bits(vm_bits)) =
        (start_element, end_element, real_num_elem, &vm_val)
    {
        let mut bits = vec![false; len as usize];
        for i in 0..len {
            let index = i128::from(i);
            bits[i as usize] =
                start_element <= index && index <= end_element && index < real_num_elem && concrete_bit(*vm_bits, i)?;
        }

        if len <= B::MAX_WIDTH {
            let mut value = B::zeros(len);
            for (i, bit) in bits.iter().enumerate() {
                if *bit {
                    value = value.set_slice(i as u32, B::BIT_ONE);
                }
            }
            return Ok(Val::Bits(value));
        }

        return solver.define_bitvector(Exp::Bits(bits), info).into();
    }

    let start_element = int_exp_128(&args[1], solver, "isla_init_mask start", info)?;
    let end_element = int_exp_128(&args[2], solver, "isla_init_mask end", info)?;
    let real_num_elem = int_exp_128(&args[3], solver, "isla_init_mask real_num_elem", info)?;

    let mut exp = None;
    for i in (0..len).rev() {
        let index = smt_i128(i128::from(i));
        let active = Exp::And(
            Box::new(Exp::And(
                Box::new(Exp::Bvsle(Box::new(start_element.clone()), Box::new(index.clone()))),
                Box::new(Exp::Bvsle(Box::new(index.clone()), Box::new(end_element.clone()))),
            )),
            Box::new(Exp::And(
                Box::new(Exp::Bvslt(Box::new(index), Box::new(real_num_elem.clone()))),
                Box::new(Exp::Eq(Box::new(symbolic_bit(&vm_val, i, info)?), Box::new(Exp::Bits64(B64::BIT_ONE)))),
            )),
        );
        let bit = Exp::Ite(Box::new(active), Box::new(Exp::Bits64(B64::BIT_ONE)), Box::new(Exp::Bits64(B64::BIT_ZERO)));
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(bit)),
            None => bit,
        });
    }

    solver.define_bitvector(exp.expect("non-empty mask expression"), info).into()
}

fn isla_init_mask<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_init_mask_internal(args, solver, info)
}

fn isla_mask_from_low_bits_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 4 && args.len() != 5 {
        return Err(ExecError::Type(
            format!("isla_mask_from_low_bits expected 4 or 5 arguments, got {}", args.len()),
            info,
        ));
    }

    let num_elem_arg = concretize_proven_i128(args[0].clone(), solver, info)?;
    let num_elem_concrete = concrete_i128_arg(&num_elem_arg);
    let num_elem = int_exp_128(&num_elem_arg, solver, "isla_mask_from_low_bits num_elem", info)?;
    let vm = expect_bits_arg(args[1].clone(), "isla_mask_from_low_bits vm", solver, info)?;
    let fill = expect_bits_arg(args[2].clone(), "isla_mask_from_low_bits fill", solver, info)?;
    let source = expect_bits_arg(args[3].clone(), "isla_mask_from_low_bits source", solver, info)?;
    let source_len = length_bits(&source, solver, info)?;
    let len = if args.len() == 5 {
        let width_template = expect_bits_arg(args[4].clone(), "isla_mask_from_low_bits width_template", solver, info)?;
        length_bits(&width_template, solver, info)?
    } else if let Some(num_elem) = num_elem_concrete {
        if num_elem < 0 {
            return Err(ExecError::Type(
                format!("isla_mask_from_low_bits num_elem {} out of width {}", num_elem, source_len),
                info,
            ));
        }
        u32::try_from(num_elem).map_err(|_| ExecError::Overflow)?
    } else {
        return Err(ExecError::SymbolicLength("isla_mask_from_low_bits", info));
    };

    if length_bits(&vm, solver, info)? != 1 {
        return Err(ExecError::Type("isla_mask_from_low_bits vm must be one bit".to_string(), info));
    }
    if length_bits(&fill, solver, info)? != 1 {
        return Err(ExecError::Type("isla_mask_from_low_bits fill must be one bit".to_string(), info));
    }
    if len == 0 {
        return Ok(Val::Bits(B::zeros(0)));
    }

    if source_len < len {
        return Err(ExecError::Type(
            format!("isla_mask_from_low_bits source width {} < result width {}", source_len, len),
            info,
        ));
    }

    if let (Some(num_elem), Val::Bits(vm_bits), Val::Bits(fill_bits), Val::Bits(source_bits)) =
        (num_elem_concrete, &vm, &fill, &source)
    {
        if num_elem < 0 || num_elem > i128::from(len) {
            return Err(ExecError::Type(
                format!("isla_mask_from_low_bits num_elem {} out of width {}", num_elem, len),
                info,
            ));
        }
        let fill_is_one = concrete_bit(*fill_bits, 0)?;
        let vm_enabled = concrete_bit(*vm_bits, 0)?;
        let mut bits = B::zeros(len);
        for i in 0..len {
            let use_fill = vm_enabled || i128::from(i) >= num_elem;
            let bit_is_one = if use_fill { fill_is_one } else { concrete_bit(*source_bits, i)? };
            if bit_is_one {
                bits = bits.set_slice(i, B::BIT_ONE);
            }
        }
        return Ok(Val::Bits(bits));
    }

    solver.add(Def::Assert(Exp::Bvsge(Box::new(num_elem.clone()), Box::new(smt_i128(0)))));
    solver.add(Def::Assert(Exp::Bvsle(Box::new(num_elem.clone()), Box::new(smt_i128(i128::from(len))))));

    let vm_enabled = Exp::Eq(Box::new(symbolic_bit(&vm, 0, info)?), Box::new(Exp::Bits64(B64::BIT_ONE)));
    let fill_bit = symbolic_bit(&fill, 0, info)?;

    let mut exp = None;
    for i in (0..len).rev() {
        let outside_low_bits = Exp::Bvsle(Box::new(num_elem.clone()), Box::new(smt_i128(i128::from(i))));
        let use_fill = Exp::Or(Box::new(vm_enabled.clone()), Box::new(outside_low_bits));
        let bit = Exp::Ite(Box::new(use_fill), Box::new(fill_bit.clone()), Box::new(symbolic_bit(&source, i, info)?));
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(bit)),
            None => bit,
        });
    }

    solver.define_bitvector(exp.expect("non-empty mask expression"), info).into()
}

fn isla_mask_from_low_bits<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_mask_from_low_bits_internal(args, solver, info)
}

enum Condition {
    Concrete(bool),
    Symbolic(Exp<Sym>),
}

fn mask_bit_condition<B: BV>(
    mask: &Val<B>,
    bit: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Condition, ExecError> {
    match mask {
        Val::Bits(bits) => Ok(Condition::Concrete(concrete_bit(*bits, bit)?)),
        Val::Symbolic(_) => Ok(Condition::Symbolic(Exp::Eq(
            Box::new(symbolic_bit(mask, bit, info)?),
            Box::new(Exp::Bits64(B64::BIT_ONE)),
        ))),
        Val::MixedBits(_) => {
            let symbolic = replace_mixed_bits(mask.clone(), solver, info)?;
            mask_bit_condition(&symbolic, bit, solver, info)
        }
        value => Err(ExecError::Type(format!("isla mask bit condition {:?}", value), info)),
    }
}

fn select_value<B: BV>(
    condition: Condition,
    true_value: &Val<B>,
    false_value: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match condition {
        Condition::Concrete(true) => Ok(true_value.clone()),
        Condition::Concrete(false) => Ok(false_value.clone()),
        Condition::Symbolic(condition) => {
            let condition = solver.define_const(condition, info);
            build_ite(condition, true_value, false_value, solver, info)
        }
    }
}

fn expect_vector_arg<B: BV>(
    value: Val<B>,
    name: &str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Vec<Val<B>>, ExecError> {
    match value {
        Val::Vector(values) => Ok(values),
        Val::OverlayVector(v) => overlay_vector::materialize(&v, solver, info),
        value => Err(ExecError::Type(format!("{} {:?}", name, value), info)),
    }
}

fn expect_concrete_len<B: BV>(
    value: Val<B>,
    name: &'static str,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<usize, ExecError> {
    let value = concretize_proven_i128(value, solver, info)?;
    concrete_len(value, name, info)
}

fn concrete_len<B: BV>(value: Val<B>, name: &'static str, info: SourceLoc) -> Result<usize, ExecError> {
    panic_if_negative_concretized_nat(name, &value);
    match value {
        Val::I128(value) => usize::try_from(value).map_err(|_| ExecError::Overflow),
        Val::I64(value) => usize::try_from(value).map_err(|_| ExecError::Overflow),
        Val::Symbolic(_) => Err(ExecError::SymbolicLength(name, info)),
        value => Err(ExecError::Type(format!("{} must be concrete, got {:?}", name, value), info)),
    }
}

pub(crate) fn bitvec_value_count(width: u32) -> Option<usize> {
    if width >= usize::BITS {
        None
    } else {
        Some(1usize << width)
    }
}

fn bitvec_index_in_range_exp<B: BV>(
    index: &Val<B>,
    valid_len: usize,
    index_width: u32,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    if valid_len == 0 {
        return Ok(Exp::Bool(false));
    }
    if let Some(value_count) = bitvec_value_count(index_width) {
        if valid_len >= value_count {
            return Ok(Exp::Bool(true));
        }
    }
    let valid_len = u64::try_from(valid_len).map_err(|_| ExecError::Overflow)?;
    Ok(Exp::Bvult(Box::new(smt_value(index, info)?), Box::new(smt_u64_width(valid_len, index_width))))
}

fn vector_array_access_or_default_exp<B: BV>(
    valid_len: usize,
    value_exps: &[Exp<Sym>],
    index: &Val<B>,
    element_width: u32,
    default: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Exp<Sym>, ExecError> {
    let index_width = length_bits(index, solver, info)?;
    if index_width == 0 {
        return Err(ExecError::Type("isla_vector_access_or_default index must be non-empty".to_string(), info));
    }
    if element_width == 0 {
        return smt_value(default, info);
    }

    let store_len = bitvec_value_count(index_width).map(|value_count| min(valid_len, value_count)).unwrap_or(valid_len);
    let array =
        solver.declare_const(Ty::Array(Box::new(Ty::BitVec(index_width)), Box::new(Ty::BitVec(element_width))), info);
    let mut array_exp = Exp::Var(array);
    for (i, value_exp) in value_exps.iter().take(store_len).enumerate() {
        let i = u64::try_from(i).map_err(|_| ExecError::Overflow)?;
        array_exp =
            Exp::Store(Box::new(array_exp), Box::new(smt_u64_width(i, index_width)), Box::new(value_exp.clone()));
    }

    let selected = Exp::Select(Box::new(array_exp), Box::new(smt_value(index, info)?));
    Ok(Exp::Ite(
        Box::new(bitvec_index_in_range_exp(index, valid_len, index_width, info)?),
        Box::new(selected),
        Box::new(smt_value(default, info)?),
    ))
}

fn isla_vector_access_or_default_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 4 {
        return Err(ExecError::Type(
            format!("isla_vector_access_or_default expected 4 arguments, got {}", args.len()),
            info,
        ));
    }

    let valid_len = expect_concrete_len(args[0].clone(), "isla_vector_access_or_default", solver, info)?;
    let values = expect_vector_arg(args[1].clone(), "isla_vector_access_or_default vector", solver, info)?;
    let index = expect_bits_arg(args[2].clone(), "isla_vector_access_or_default index", solver, info)?;
    let default = expect_bits_arg(args[3].clone(), "isla_vector_access_or_default default", solver, info)?;

    if valid_len > values.len() {
        return Err(ExecError::Type(
            format!("isla_vector_access_or_default valid_len {} > vector length {}", valid_len, values.len()),
            info,
        ));
    }

    let default_len = length_bits(&default, solver, info)?;
    let mut value_exps = Vec::with_capacity(valid_len);
    for value in values.iter().take(valid_len) {
        let value_bits = expect_bits_arg(value.clone(), "isla_vector_access_or_default element", solver, info)?;
        let value_len = length_bits(&value_bits, solver, info)?;
        if value_len != default_len {
            return Err(ExecError::Type(
                format!("isla_vector_access_or_default element width {} != default width {}", value_len, default_len),
                info,
            ));
        }
        value_exps.push(smt_value(&value_bits, info)?);
    }

    if let Val::Bits(bits) = index {
        let index = bits.unsigned();
        if index >= 0 {
            if let Ok(index) = usize::try_from(index) {
                if index < valid_len {
                    return Ok(values[index].clone());
                }
            }
        }
        return Ok(default);
    }

    if valid_len == 0 || default_len == 0 {
        return Ok(default);
    }

    let index_width = length_bits(&index, solver, info)?;
    let exp = vector_array_access_or_default_exp(valid_len, &value_exps, &index, default_len, &default, solver, info)?;
    debug_assert!(index_width > 0);
    solver.define_bitvector(exp, info).into()
}

fn isla_vector_access_or_default<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_vector_access_or_default_internal(args, solver, info)
}

fn isla_vector_select_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("isla_vector_select expected 3 arguments, got {}", args.len()), info));
    }

    let mask = expect_bits_arg(args[0].clone(), "isla_vector_select mask", solver, info)?;
    let false_values = expect_vector_arg(args[1].clone(), "isla_vector_select false vector", solver, info)?;
    let true_values = expect_vector_arg(args[2].clone(), "isla_vector_select true vector", solver, info)?;
    let len = length_bits(&mask, solver, info)? as usize;

    if false_values.len() != len || true_values.len() != len {
        return Err(ExecError::Type(
            format!(
                "isla_vector_select length mismatch mask={} false={} true={}",
                len,
                false_values.len(),
                true_values.len()
            ),
            info,
        ));
    }

    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        result.push(select_value(
            mask_bit_condition(&mask, i as u32, solver, info)?,
            &true_values[i],
            &false_values[i],
            solver,
            info,
        )?);
    }

    Ok(Val::Vector(result))
}

fn isla_vector_select<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_vector_select_internal(args, solver, info)
}

fn isla_mux2_internal<B: BV>(
    selector: Val<B>,
    false_value: Val<B>,
    true_value: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let selector = expect_bits_arg(selector, "isla_mux2 selector", solver, info)?;
    let false_value = expect_bits_arg(false_value, "isla_mux2 false value", solver, info)?;
    let true_value = expect_bits_arg(true_value, "isla_mux2 true value", solver, info)?;

    if length_bits(&selector, solver, info)? != 1 {
        return Err(ExecError::Type("isla_mux2 selector must be bits(1)".to_string(), info));
    }

    let false_len = length_bits(&false_value, solver, info)?;
    let true_len = length_bits(&true_value, solver, info)?;
    if false_len != true_len {
        return Err(ExecError::Type(format!("isla_mux2 length mismatch false={} true={}", false_len, true_len), info));
    }

    select_value(mask_bit_condition(&selector, 0, solver, info)?, &true_value, &false_value, solver, info)
}

fn isla_mux2<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("isla_mux2 expected 3 arguments, got {}", args.len()), info));
    }

    isla_mux2_internal(args[0].clone(), args[1].clone(), args[2].clone(), solver, info)
}

fn active_body_condition<B: BV>(
    index: u32,
    start_element: &Val<B>,
    end_element: &Val<B>,
    real_num_elem: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Condition, ExecError> {
    if let (Some(start_element), Some(end_element), Some(real_num_elem)) =
        (concrete_i128_arg(start_element), concrete_i128_arg(end_element), concrete_i128_arg(real_num_elem))
    {
        let index = i128::from(index);
        return Ok(Condition::Concrete(start_element <= index && index <= end_element && index < real_num_elem));
    }

    let index = smt_i128(i128::from(index));
    Ok(Condition::Symbolic(Exp::And(
        Box::new(Exp::And(
            Box::new(Exp::Bvsle(
                Box::new(int_exp_128(start_element, solver, "isla_masktypei_result start", info)?),
                Box::new(index.clone()),
            )),
            Box::new(Exp::Bvsle(
                Box::new(index.clone()),
                Box::new(int_exp_128(end_element, solver, "isla_masktypei_result end", info)?),
            )),
        )),
        Box::new(Exp::Bvslt(
            Box::new(index),
            Box::new(int_exp_128(real_num_elem, solver, "isla_masktypei_result real_num_elem", info)?),
        )),
    )))
}

fn isla_masktypei_result_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 8 {
        return Err(ExecError::Type(format!("isla_masktypei_result expected 8 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_masktypei_result vm", solver, info)?;
    let imm_val = expect_bits_arg(args[5].clone(), "isla_masktypei_result imm", solver, info)?;
    let vs2_val = expect_vector_arg(args[6].clone(), "isla_masktypei_result vs2", solver, info)?;
    let vd_val = expect_vector_arg(args[7].clone(), "isla_masktypei_result vd", solver, info)?;
    let len = length_bits(&vm_val, solver, info)? as usize;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as usize != len {
            return Err(ExecError::Type(
                format!("isla_masktypei_result num_elem {} != mask length {}", num_elem, len),
                info,
            ));
        }
    }
    if vs2_val.len() != len || vd_val.len() != len {
        return Err(ExecError::Type(
            format!("isla_masktypei_result length mismatch mask={} vs2={} vd={}", len, vs2_val.len(), vd_val.len()),
            info,
        ));
    }

    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let body = active_body_condition(i as u32, &args[1], &args[2], &args[3], solver, info)?;
        let body_value = match body {
            Condition::Concrete(false) => vd_val[i].clone(),
            Condition::Concrete(true) => {
                select_value(mask_bit_condition(&vm_val, i as u32, solver, info)?, &imm_val, &vs2_val[i], solver, info)?
            }
            condition @ Condition::Symbolic(_) => {
                let merged = select_value(
                    mask_bit_condition(&vm_val, i as u32, solver, info)?,
                    &imm_val,
                    &vs2_val[i],
                    solver,
                    info,
                )?;
                select_value(condition, &merged, &vd_val[i], solver, info)?
            }
        };
        result.push(body_value);
    }

    Ok(Val::Vector(result))
}

fn isla_masktypei_result<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_masktypei_result_internal(args, solver, info)
}

fn isla_masktypev_result_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 8 {
        return Err(ExecError::Type(format!("isla_masktypev_result expected 8 arguments, got {}", args.len()), info));
    }

    let num_elem = concrete_i128_arg(&args[0]);
    let vm_val = expect_bits_arg(args[4].clone(), "isla_masktypev_result vm", solver, info)?;
    let vs1_val = expect_vector_arg(args[5].clone(), "isla_masktypev_result vs1", solver, info)?;
    let vs2_val = expect_vector_arg(args[6].clone(), "isla_masktypev_result vs2", solver, info)?;
    let vd_val = expect_vector_arg(args[7].clone(), "isla_masktypev_result vd", solver, info)?;
    let len = length_bits(&vm_val, solver, info)? as usize;

    if let Some(num_elem) = num_elem {
        if num_elem < 0 || num_elem as usize != len {
            return Err(ExecError::Type(
                format!("isla_masktypev_result num_elem {} != mask length {}", num_elem, len),
                info,
            ));
        }
    }
    if vs1_val.len() != len || vs2_val.len() != len || vd_val.len() != len {
        return Err(ExecError::Type(
            format!(
                "isla_masktypev_result length mismatch mask={} vs1={} vs2={} vd={}",
                len,
                vs1_val.len(),
                vs2_val.len(),
                vd_val.len()
            ),
            info,
        ));
    }

    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let body = active_body_condition(i as u32, &args[1], &args[2], &args[3], solver, info)?;
        let body_value = match body {
            Condition::Concrete(false) => vd_val[i].clone(),
            Condition::Concrete(true) => select_value(
                mask_bit_condition(&vm_val, i as u32, solver, info)?,
                &vs1_val[i],
                &vs2_val[i],
                solver,
                info,
            )?,
            condition @ Condition::Symbolic(_) => {
                let merged = select_value(
                    mask_bit_condition(&vm_val, i as u32, solver, info)?,
                    &vs1_val[i],
                    &vs2_val[i],
                    solver,
                    info,
                )?;
                select_value(condition, &merged, &vd_val[i], solver, info)?
            }
        };
        result.push(body_value);
    }

    Ok(Val::Vector(result))
}

fn isla_masktypev_result<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_masktypev_result_internal(args, solver, info)
}

fn pack_vreg_bits<B: BV>(elements: &[Val<B>], solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let mut concrete = Some(B::zeros(0));
    let mut exp = None;

    for element in elements.iter().rev() {
        let element_bits = expect_bits_arg(element.clone(), "isla_pack_vreg element", solver, info)?;
        if let (Some(acc), Val::Bits(bits)) = (concrete, &element_bits) {
            concrete = acc.append(*bits);
        } else {
            concrete = None;
        }

        let element_exp = smt_value(&element_bits, info)?;
        exp = Some(match exp {
            Some(acc) => Exp::Concat(Box::new(acc), Box::new(element_exp)),
            None => element_exp,
        });
    }

    match concrete {
        Some(bits) => Ok(Val::Bits(bits)),
        None => solver.define_bitvector(exp.expect("packed vreg has at least one element"), info).into(),
    }
}

fn pack_vreg_values<B: BV>(
    sew: u32,
    vlen: u32,
    values: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if !matches!(sew, 8 | 16 | 32 | 64) || vlen == 0 || vlen % sew != 0 {
        return Err(ExecError::Type(format!("isla_pack_vreg invalid SEW/VLEN {}/{}", sew, vlen), info));
    }

    let elem_per_reg = (vlen / sew) as usize;
    let zero = Val::Bits(B::zeros(sew));
    let mut registers = Vec::with_capacity(8);

    for reg in 0..8 {
        let mut elements = Vec::with_capacity(elem_per_reg);
        for i in 0..elem_per_reg {
            let index = reg * elem_per_reg + i;
            elements.push(values.get(index).cloned().unwrap_or_else(|| zero.clone()));
        }
        registers.push(pack_vreg_bits(&elements, solver, info)?);
    }

    Ok(Val::Vector(registers))
}

fn isla_pack_vreg_internal<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("isla_pack_vreg expected 3 arguments, got {}", args.len()), info));
    }

    let sew = expect_concrete_len(args[0].clone(), "isla_pack_vreg", solver, info)?;
    let sew = u32::try_from(sew).map_err(|_| ExecError::Overflow)?;
    let vlen = expect_concrete_len(args[1].clone(), "isla_pack_vreg", solver, info)?;
    let vlen = u32::try_from(vlen).map_err(|_| ExecError::Overflow)?;
    let values = expect_vector_arg(args[2].clone(), "isla_pack_vreg vector", solver, info)?;

    pack_vreg_values(sew, vlen, values, solver, info)
}

fn isla_pack_vreg<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_pack_vreg_internal(args, solver, info)
}

fn choice<B: BV>(xs: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match xs {
        Val::List(mut xs) if !xs.is_empty() => {
            let x = xs.pop().unwrap();
            ite_choice(&x, &xs, solver, info)
        }
        _ => Err(ExecError::Type(format!("choice {:?}", &xs), info)),
    }
}

fn read_mem_byte_count<B: BV>(
    value: Val<B>,
    operation: &'static str,
    minimum: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<i128, ExecError> {
    let value = match value {
        Val::Symbolic(symbol) => {
            proven_symbolic_i128_in_scope(symbol, solver, info, true)?.map_or(Val::Symbolic(symbol), Val::I128)
        }
        value => value,
    };
    if let Val::Symbolic(symbol) = value {
        // 按字节展开后的位宽须能用 u32 表示。
        return Err(ExecError::SymbolicNatural { symbol, minimum, maximum: u32::MAX / 8, operation, location: info });
    }
    let bytes = i128::try_from(concrete_len(value, operation, info)?).unwrap();
    if crate::config::RegionOptions::current().symbolic_scalar_resolver
        && !(i128::from(minimum)..=i128::from(u32::MAX / 8)).contains(&bytes)
    {
        return Err(ExecError::Overflow);
    }
    Ok(bytes)
}

fn read_mem<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bytes = read_mem_byte_count(args[3].clone(), "read_mem", 0, solver, info)?;
    frame.memory().read(args[0].clone(), args[2].clone(), Val::I128(bytes), solver, false, ReadOpts::default())
}

fn read_mem_ifetch<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bytes = read_mem_byte_count(args[3].clone(), "read_mem_ifetch", 1, solver, info)?;
    frame.memory().read(args[0].clone(), args[2].clone(), Val::I128(bytes), solver, false, ReadOpts::ifetch())
}

fn read_mem_exclusive<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bytes = read_mem_byte_count(args[3].clone(), "read_mem_exclusive", 0, solver, info)?;
    frame.memory().read(args[0].clone(), args[2].clone(), Val::I128(bytes), solver, false, ReadOpts::exclusive())
}

fn read_memt<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bytes = read_mem_byte_count(args[2].clone(), "platform_read_memt", 1, solver, info)?;
    frame.memory().read(args[0].clone(), args[1].clone(), Val::I128(bytes), solver, true, ReadOpts::default())
}

fn bad_read<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Err(ExecError::BadRead("spec-defined bad read"))
}

pub(crate) fn write_mem<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    frame.write_memory(args[0].clone(), args[2].clone(), args[4].clone(), None, solver, WriteOpts::default())
}

pub(crate) fn write_mem_exclusive<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    frame.write_memory(args[0].clone(), args[2].clone(), args[4].clone(), None, solver, WriteOpts::exclusive())
}

fn write_memt<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    frame.write_memory(
        args[0].clone(),
        args[1].clone(),
        args[3].clone(),
        Some(args[4].clone()),
        solver,
        WriteOpts::default(),
    )
}

fn write_tag<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    frame.write_memory(
        args[0].clone(),
        args[1].clone(),
        Val::Bits(B::zero_width()),
        Some(args[2].clone()),
        solver,
        WriteOpts::default(),
    )
}

fn bad_write<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Err(ExecError::BadWrite("spec-defined bad write"))
}

#[derive(Clone, Copy)]
pub(crate) enum CyclePrimitive {
    Tick,
    Read,
}

pub(crate) fn cycle_primitive<B: BV>(f: Unary<B>) -> Option<CyclePrimitive> {
    if std::ptr::fn_addr_eq(f, cycle_count::<B> as Unary<B>) {
        Some(CyclePrimitive::Tick)
    } else if std::ptr::fn_addr_eq(f, get_cycle_count::<B> as Unary<B>) {
        Some(CyclePrimitive::Read)
    } else {
        None
    }
}

fn cycle_count<B: BV>(_: Val<B>, solver: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    solver.cycle_count();
    Ok(Val::Unit)
}

fn get_cycle_count<B: BV>(_: Val<B>, solver: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::I128(solver.get_cycle_count()))
}

fn get_verbosity<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Bits(B::zeros(64)))
}

fn sleeping<B: BV>(_: Val<B>, _solver: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    // let sym = solver.fresh();
    // solver.add(Def::DeclareConst(sym, Ty::Bool));
    // solver.add_event(Event::Sleeping(sym));
    // Ok(Val::Symbolic(sym))
    Ok(Val::Bool(false))
}

fn wakeup_request<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn sleep_request<B: BV>(_: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(Val::Unit)
}

fn branch_announce<B: BV>(
    _: Val<B>,
    target: Val<B>,
    solver: &mut Solver<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    solver.add_event(Event::Branch { address: target });
    Ok(Val::Unit)
}

fn address_announce<B: BV>(
    _: Val<B>,
    address: Val<B>,
    solver: &mut Solver<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    solver.add_event(Event::AddressAnnounce { address });
    Ok(Val::Unit)
}

fn synchronize_registers<B: BV>(
    _: Vec<Val<B>>,
    _: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    frame.synchronize_registers();
    Ok(Val::Unit)
}

fn elf_entry<B: BV>(
    _: Vec<Val<B>>,
    _: &mut Solver<B>,
    frame: &mut LocalFrame<B>,
    _: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match frame.lets().get(&ELF_ENTRY) {
        Some(UVal::Init(value)) => Ok(value.clone()),
        _ => Err(ExecError::NoElfEntry),
    }
}

fn monomorphize<B: BV>(val: Val<B>, _: &mut Solver<B>, _: SourceLoc) -> Result<Val<B>, ExecError> {
    Ok(val)
}

fn mark_register<B: BV>(r: Val<B>, mark: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (r, mark) {
        (Val::Ref(r), Val::String(mark)) => {
            solver.add_event(Event::MarkReg { regs: vec![r], mark });
            Ok(Val::Unit)
        }
        (r, mark) => Err(ExecError::Type(format!("mark_register {:?} {:?}", &r, &mark), info)),
    }
}

fn mark_register_pair_internal<B: BV>(
    r1: Val<B>,
    r2: Val<B>,
    mark: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match (r1, r2, mark) {
        (Val::Ref(r1), Val::Ref(r2), Val::String(mark)) => {
            solver.add_event(Event::MarkReg { regs: vec![r1, r2], mark });
            Ok(Val::Unit)
        }
        (r1, r2, mark) => Err(ExecError::Type(format!("mark_register_pair {:?} {:?} {:?}", &r1, &r2, &mark), info)),
    }
}

fn mark_register_pair<B: BV>(
    mut args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() == 3 {
        let mark = args.pop().unwrap();
        let r2 = args.pop().unwrap();
        let r1 = args.pop().unwrap();
        mark_register_pair_internal(r1, r2, mark, solver, info)
    } else {
        Err(ExecError::Type("Incorrect number of arguments for mark_register_pair".to_string(), info))
    }
}

fn align_bits<B: BV>(
    bv: Val<B>,
    alignment: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bv_len = length_bits(&bv, solver, info)?;
    match (bv, alignment) {
        // Fast path for small bitvectors with power of two alignments
        (Val::Symbolic(bv), Val::I128(alignment))
            if bv_len <= 64 && alignment > 0 && (alignment & (alignment - 1)) == 0 =>
        {
            if alignment as u128 >= (1u128 << bv_len) {
                return Ok(Val::Bits(B::zeros(bv_len)));
            }
            let mask = !B::new((alignment as u64) - 1, bv_len);
            solver.define_bitvector(Exp::Bvand(Box::new(Exp::Var(bv)), Box::new(smt_sbits(mask))), info).into()
        }
        (bv, alignment) => {
            let x = sail_unsigned(bv, solver, info)?;
            let aligned_x = mult_int(alignment.clone(), udiv_int(x, alignment, solver, info)?, solver, info)?;
            get_slice_int_internal(Val::I128(bv_len as i128), aligned_x, Val::I128(0), solver, info)
        }
    }
}

/// Implement count leading zeros (clz) in the SMT solver as a binary
/// search, splitting on the midpoint of the bitvector.
fn smt_clz<B: BV>(bv: Sym, len: u32, solver: &mut Solver<B>, info: SourceLoc) -> Sym {
    if len == 1 {
        solver.define_const(
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(bv)), Box::new(smt_zeros(1)))),
                Box::new(smt_i128(1)),
                Box::new(smt_i128(0)),
            ),
            info,
        )
    } else {
        let low_len = len / 2;
        let top_len = len - low_len;

        let top = solver.define_bitvector(Exp::Extract(len - 1, low_len, Box::new(Exp::Var(bv))), info);
        let low = solver.define_bitvector(Exp::Extract(low_len - 1, 0, Box::new(Exp::Var(bv))), info);

        let top_bits_are_zero = Exp::Eq(Box::new(Exp::Var(top)), Box::new(smt_zeros(top_len as i128)));

        let top_clz = smt_clz(top, top_len, solver, info);
        let low_clz = smt_clz(low, low_len, solver, info);

        solver.define_const(
            Exp::Ite(
                Box::new(top_bits_are_zero),
                Box::new(Exp::Bvadd(Box::new(smt_i128(top_len as i128)), Box::new(Exp::Var(low_clz)))),
                Box::new(Exp::Var(top_clz)),
            ),
            info,
        )
    }
}

/// 在 SMT solver 中实现 count trailing zeros (ctz)，从低半部分开始递归检查。
fn smt_ctz<B: BV>(bv: Sym, len: u32, solver: &mut Solver<B>, info: SourceLoc) -> Sym {
    if len == 1 {
        solver.define_const(
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(bv)), Box::new(smt_zeros(1)))),
                Box::new(smt_i128(1)),
                Box::new(smt_i128(0)),
            ),
            info,
        )
    } else {
        let low_len = len / 2;
        let top_len = len - low_len;

        let top = solver.define_bitvector(Exp::Extract(len - 1, low_len, Box::new(Exp::Var(bv))), info);
        let low = solver.define_bitvector(Exp::Extract(low_len - 1, 0, Box::new(Exp::Var(bv))), info);

        let low_bits_are_zero = Exp::Eq(Box::new(Exp::Var(low)), Box::new(smt_zeros(low_len as i128)));

        let top_ctz = smt_ctz(top, top_len, solver, info);
        let low_ctz = smt_ctz(low, low_len, solver, info);

        solver.define_const(
            Exp::Ite(
                Box::new(low_bits_are_zero),
                Box::new(Exp::Bvadd(Box::new(smt_i128(low_len as i128)), Box::new(Exp::Var(top_ctz)))),
                Box::new(Exp::Var(low_ctz)),
            ),
            info,
        )
    }
}

fn count_leading_zeros<B: BV>(bv: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bv = replace_mixed_bits(bv, solver, info)?;
    match bv {
        Val::Bits(bv) => Ok(Val::I128(bv.leading_zeros() as i128)),
        Val::Symbolic(bv) => {
            if let Some(len) = solver.length(bv) {
                smt_clz(bv, len, solver, info).into()
            } else {
                Err(ExecError::Type("count_leading_zeros (solver could not determine length)".to_string(), info))
            }
        }
        _ => Err(ExecError::Type(format!("count_leading_zeros {:?}", &bv), info)),
    }
}

fn count_trailing_zeros<B: BV>(bv: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bv = replace_mixed_bits(bv, solver, info)?;
    match bv {
        Val::Bits(bv) => Ok(Val::I128(bv.trailing_zeros() as i128)),
        Val::Symbolic(bv) => {
            if let Some(len) = solver.length(bv) {
                smt_ctz(bv, len, solver, info).into()
            } else {
                Err(ExecError::Type("count_trailing_zeros (solver could not determine length)".to_string(), info))
            }
        }
        _ => Err(ExecError::Type(format!("count_trailing_zeros {:?}", &bv), info)),
    }
}

/// 生成 carry-less multiplication 的 SMT 表达式，直接用位运算构造符号路径。
fn smt_carryless_mul<V>(a: Sym, b: Sym, len: u32, solver: &mut Solver<impl BV>, info: SourceLoc) -> Sym {
    let result_len = len * 2;

    // Zero extend b to result_len
    let b_extended = solver.define_bitvector(Exp::ZeroExtend(len, Box::new(Exp::Var(b))), info);

    // Initialize result to zeros
    let mut result = solver.define_bitvector(smt_zeros(result_len as i128), info);

    // For each bit position i in a:
    // - Extract bit a[i]
    // - If a[i] = 1, XOR (b << i) into result
    // - If a[i] = 0, XOR nothing (zeros)
    //
    // We implement this without branching by using:
    //   term = (a[i] * (b << i))  where * is bitwise AND with replicated bit
    //   result = result ^ term
    for i in 0..len {
        // Extract bit i from a
        let bit_i = solver.define_bitvector(
            Exp::Extract(0, 0, Box::new(Exp::Bvlshr(Box::new(Exp::Var(a)), Box::new(smt_u64_width(i as u64, len))))),
            info,
        );

        // Replicate bit_i to result_len bits
        // If bit_i = 1, mask = all_ones, else mask = all_zeros
        let mask = solver.define_bitvector(
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(bit_i)), Box::new(bits64(1, 1)))),
                Box::new(smt_ones(result_len as i128)),
                Box::new(smt_zeros(result_len as i128)),
            ),
            info,
        );

        // Shift b_extended by i positions
        let shifted = solver.define_bitvector(
            Exp::Bvshl(Box::new(Exp::Var(b_extended)), Box::new(smt_u64_width(i as u64, result_len))),
            info,
        );

        // Mask the shifted value: if bit_i = 1, we get (b << i), else 0
        let term = solver.define_bitvector(Exp::Bvand(Box::new(Exp::Var(shifted)), Box::new(Exp::Var(mask))), info);

        // XOR into result
        result = solver.define_bitvector(Exp::Bvxor(Box::new(Exp::Var(result)), Box::new(Exp::Var(term))), info);
    }

    result
}

/// Carry-less multiplication (GF(2) polynomial multiplication).
/// For two bitvectors a and b, computes the polynomial product in GF(2).
/// This is used by the RISC-V CLMUL instruction.
fn carryless_mul<B: BV>(a: Val<B>, b: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    match (replace_mixed_bits(a, solver, info)?, replace_mixed_bits(b, solver, info)?) {
        (Val::Bits(a), Val::Bits(b)) => {
            // Concrete case: compute carry-less multiplication directly
            let len = a.len();
            assert_eq!(len, b.len(), "carryless_mul: operands must have same length");
            let result_len = len * 2;

            // Check if result fits in BV::MAX_WIDTH
            if result_len > B::MAX_WIDTH {
                // Fallback to symbolic computation for large results
                let a_sym = solver.define_bitvector(smt_sbits(a), info);
                let b_sym = solver.define_bitvector(smt_sbits(b), info);
                return smt_carryless_mul::<Sym>(a_sym, b_sym, len, solver, info).into();
            }

            // Perform carry-less multiplication using BV operations
            let mut result = B::zeros(result_len);
            for i in 0..len {
                // Extract bit i from a
                let bit_set = (a.shiftr(i as i128).lower_u64() & 1) == 1;
                if bit_set {
                    // Shift b by i and XOR into result
                    let b_extended = b.zero_extend(result_len);
                    let shifted = b_extended.shiftl(i as i128);
                    result = result ^ shifted;
                }
            }
            Ok(Val::Bits(result))
        }
        (Val::Symbolic(a), Val::Symbolic(b)) => {
            // Symbolic case: generate SMT expression without branching
            if let Some(len) = solver.length(a) {
                smt_carryless_mul::<Sym>(a, b, len, solver, info).into()
            } else {
                Err(ExecError::Type("carryless_mul (solver could not determine length)".to_string(), info))
            }
        }
        (Val::Bits(a), Val::Symbolic(b)) => {
            // Mixed case: if a is all zeros, result is zeros
            if a.is_zero() {
                let len = a.len() * 2;
                Ok(Val::Symbolic(solver.define_bitvector(smt_zeros(len as i128), info)))
            } else if a.to_vec().iter().filter(|&&x| x).count() == 1 {
                // If a has only one bit set, we just need to shift b
                let bit_pos = a.trailing_zeros();
                let operand_len = a.len();
                let result_len = operand_len * 2;
                let b_extended = solver.define_bitvector(Exp::ZeroExtend(operand_len, Box::new(Exp::Var(b))), info);
                let result = solver.define_bitvector(
                    Exp::Bvshl(Box::new(Exp::Var(b_extended)), Box::new(smt_u64_width(bit_pos as u64, result_len))),
                    info,
                );
                Ok(Val::Symbolic(result))
            } else {
                // Fallback: treat both as symbolic
                if let Some(len) = solver.length(b) {
                    let a_sym = solver.define_bitvector(smt_sbits(a), info);
                    smt_carryless_mul::<Sym>(a_sym, b, len, solver, info).into()
                } else {
                    Err(ExecError::Type("carryless_mul (solver could not determine length)".to_string(), info))
                }
            }
        }
        (Val::Symbolic(a), Val::Bits(b)) => {
            // Mixed case (symmetric to above)
            if b.is_zero() {
                let len = b.len() * 2;
                Ok(Val::Symbolic(solver.define_bitvector(smt_zeros(len as i128), info)))
            } else if b.to_vec().iter().filter(|&&x| x).count() == 1 {
                let bit_pos = b.trailing_zeros();
                let operand_len = b.len();
                let result_len = operand_len * 2;
                let a_extended = solver.define_bitvector(Exp::ZeroExtend(operand_len, Box::new(Exp::Var(a))), info);
                let result = solver.define_bitvector(
                    Exp::Bvshl(Box::new(Exp::Var(a_extended)), Box::new(smt_u64_width(bit_pos as u64, result_len))),
                    info,
                );
                Ok(Val::Symbolic(result))
            } else {
                if let Some(len) = solver.length(a) {
                    let b_sym = solver.define_bitvector(smt_sbits(b), info);
                    smt_carryless_mul::<Sym>(a, b_sym, len, solver, info).into()
                } else {
                    Err(ExecError::Type("carryless_mul (solver could not determine length)".to_string(), info))
                }
            }
        }
        _ => Err(ExecError::Type("carryless_mul: invalid value types".to_string(), info)),
    }
}

fn isla_clmul<B: BV>(rs1: Val<B>, rs2: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let xlen = length_bits(&replace_mixed_bits(rs1.clone(), solver, info)?, solver, info)?;
    let product = carryless_mul(rs1, rs2, solver, info)?;
    subrange_internal(product, Val::I128(i128::from(xlen - 1)), Val::I128(0), solver, info)
}

fn isla_clmulh<B: BV>(rs1: Val<B>, rs2: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let xlen = length_bits(&replace_mixed_bits(rs1.clone(), solver, info)?, solver, info)?;
    let product = carryless_mul(rs1, rs2, solver, info)?;
    subrange_internal(product, Val::I128(i128::from(2 * xlen - 1)), Val::I128(i128::from(xlen)), solver, info)
}

fn isla_clmulr<B: BV>(rs1: Val<B>, rs2: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let xlen = length_bits(&replace_mixed_bits(rs1.clone(), solver, info)?, solver, info)?;
    let product = carryless_mul(rs1, rs2, solver, info)?;
    subrange_internal(product, Val::I128(i128::from(2 * xlen - 2)), Val::I128(i128::from(xlen - 1)), solver, info)
}

fn isla_carryless_mul<B: BV>(
    rs1: Val<B>,
    rs2: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    carryless_mul(rs1, rs2, solver, info)
}

fn isla_carryless_mulr<B: BV>(
    rs1: Val<B>,
    rs2: Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    isla_clmulr(rs1, rs2, solver, info)
}

fn isla_count_ones<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    let len = length_bits(&bits, solver, info)?;

    match bits {
        Val::Bits(bits) => Ok(Val::I128(bits.to_vec().iter().filter(|bit| **bit).count() as i128)),
        bits @ (Val::Symbolic(_) | Val::MixedBits(_)) => {
            fn sum_bits(input: &Exp<Sym>, start: u32, end: u32, width: u32) -> Exp<Sym> {
                match end - start {
                    0 => smt_zeros(i128::from(width)),
                    1 => Exp::ZeroExtend(width - 1, Box::new(Exp::Extract(start, start, Box::new(input.clone())))),
                    _ => {
                        let mid = start + (end - start) / 2;
                        Exp::Bvadd(
                            Box::new(sum_bits(input, start, mid, width)),
                            Box::new(sum_bits(input, mid, end, width)),
                        )
                    }
                }
            }

            let bits_exp = smt_value(&bits, info)?;
            // 计数和任意前缀和均在 0..=len 内，按此范围累加不会溢出。
            // 先扩成 128 位再相加会让含枚举状态的求解器证明大量不可达进位。
            let count_width = (u32::BITS - len.leading_zeros()).max(1);
            // 平衡加法树给递归翻译和化简保留对数深度。
            let count = sum_bits(&bits_exp, 0, len, count_width);
            solver.define_const(Exp::ZeroExtend(128 - count_width, Box::new(count)), info).into()
        }
        value => Err(ExecError::Type(format!("isla_count_ones {:?}", value), info)),
    }
}

fn isla_cpop_width<B: BV>(
    bits: Val<B>,
    count_width: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    let result_width = length_bits(&bits, solver, info)?;
    if count_width > result_width || result_width == 0 {
        return Err(ExecError::Type(format!("isla_cpop invalid widths {}/{}", count_width, result_width), info));
    }

    match bits {
        Val::Bits(bits) => {
            let count =
                bits.slice(0, count_width).ok_or(ExecError::Overflow)?.to_vec().iter().filter(|bit| **bit).count();
            Ok(Val::Bits(B::new(count as u64, result_width)))
        }
        bits @ (Val::Symbolic(_) | Val::MixedBits(_)) => {
            let bits_exp = smt_value(&bits, info)?;
            let mut count = smt_zeros(i128::from(result_width));
            for bit in 0..count_width {
                let bit_value =
                    Exp::ZeroExtend(result_width - 1, Box::new(Exp::Extract(bit, bit, Box::new(bits_exp.clone()))));
                count = Exp::Bvadd(Box::new(count), Box::new(bit_value));
            }
            solver.define_bitvector(count, info).into()
        }
        value => Err(ExecError::Type(format!("isla_cpop {:?}", value), info)),
    }
}

fn isla_cpop<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let count_width = length_bits(&replace_mixed_bits(bits.clone(), solver, info)?, solver, info)?;
    isla_cpop_width(bits, count_width, solver, info)
}

fn isla_cpopw<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    isla_cpop_width(bits, 32, solver, info)
}

/// 全位宽反转，区别于字节内反转和字节换序。支持任意正位宽。
fn isla_reverse_bits<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = expect_bits_arg(bits, "isla_reverse_bits", solver, info)?;
    let len = length_bits(&bits, solver, info)?;
    if len == 0 {
        return Err(ExecError::Type("isla_reverse_bits requires a positive width".to_string(), info));
    }
    match bits {
        Val::Bits(bits) => {
            let mut result = B::zeros(len);
            for output in 0..len {
                result = result.set_slice(output, bits.slice(len - 1 - output, 1).expect("已检查反转位宽"));
            }
            Ok(Val::Bits(result))
        }
        bits => {
            let input = smt_value(&bits, info)?;
            let result = (0..len)
                .map(|bit| Exp::Extract(bit, bit, Box::new(input.clone())))
                .reduce(|result, bit| Exp::Concat(Box::new(result), Box::new(bit)))
                .expect("已检查反转位宽非零");
            solver.define_bitvector(result, info).into()
        }
    }
}

/// GF(2)[X]/(X^W+r)中的乘法；三个同宽实参，1<=W<=128，r须为具体常量。
/// 模数只要求单首，不要求不可约。每步只生成表达式，不分叉执行路径。
fn gf2_poly_mul_mod<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if args.len() != 3 {
        return Err(ExecError::Type(format!("gf2_poly_mul_mod expected 3 arguments, got {}", args.len()), info));
    }
    let mut a = expect_bits_arg(args[0].clone(), "gf2_poly_mul_mod", solver, info)?;
    let mut b = expect_bits_arg(args[1].clone(), "gf2_poly_mul_mod", solver, info)?;
    let r = expect_bits_arg(args[2].clone(), "gf2_poly_mul_mod", solver, info)?;
    let width = length_bits(&a, solver, info)?;
    if !(1..=128).contains(&width) || length_bits(&b, solver, info)? != width || length_bits(&r, solver, info)? != width
    {
        return Err(ExecError::Type("gf2_poly_mul_mod requires equal widths in 1..=128".to_string(), info));
    }
    let Val::Bits(r) = r else {
        return Err(ExecError::Type("gf2_poly_mul_mod requires a concrete modulus".to_string(), info));
    };
    if let (Val::Bits(a), Val::Bits(b)) = (&a, &b) {
        let mut z = B::zeros(width);
        let mut h = *b;
        for bit in 0..width {
            if a.slice(bit, 1).expect("已检查乘法位宽").lower_u64() != 0 {
                z = z ^ h;
            }
            let reduce = h.slice(width - 1, 1).expect("已检查乘法位宽").lower_u64() != 0;
            h = h.shiftl(1);
            if reduce {
                h = h ^ r;
            }
        }
        return Ok(Val::Bits(z));
    }
    // 常系数作为选择位，省去已知为零的项；两输入的数学角色对称。
    if matches!(b, Val::Bits(_)) {
        std::mem::swap(&mut a, &mut b);
    }
    let a_exp = smt_value(&a, info)?;
    let mut h = solver.define_bitvector(smt_value(&b, info)?, info);
    let mut z = solver.define_bitvector(smt_zeros(width.into()), info);
    let rounds = match &a {
        Val::Bits(a) => width - a.leading_zeros(),
        _ => width,
    };
    for bit in 0..rounds {
        let term = match &a {
            Val::Bits(a) if a.slice(bit, 1).expect("已检查乘法位宽").is_zero() => None,
            Val::Bits(_) => Some(Exp::Var(h)),
            _ => Some(Exp::Bvand(
                Box::new(Exp::SignExtend(width - 1, Box::new(Exp::Extract(bit, bit, Box::new(a_exp.clone()))))),
                Box::new(Exp::Var(h)),
            )),
        };
        if let Some(term) = term {
            z = solver.define_bitvector(Exp::Bvxor(Box::new(Exp::Var(z)), Box::new(term)), info);
        }
        if bit + 1 < rounds {
            let reduction = Exp::Bvand(
                Box::new(Exp::SignExtend(
                    width - 1,
                    Box::new(Exp::Extract(width - 1, width - 1, Box::new(Exp::Var(h)))),
                )),
                Box::new(smt_sbits(r)),
            );
            h = solver.define_bitvector(
                Exp::Bvxor(
                    Box::new(Exp::Bvshl(Box::new(Exp::Var(h)), Box::new(smt_u64_width(1, width)))),
                    Box::new(reduction),
                ),
                info,
            );
        }
    }
    Ok(Val::Symbolic(z))
}

fn isla_brev8<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    let len = length_bits(&bits, solver, info)?;
    if len % 8 != 0 {
        return Err(ExecError::Type(format!("isla_brev8 invalid width {}", len), info));
    }

    match bits {
        Val::Bits(bits) => {
            let mut result = B::zeros(len);
            for byte in 0..(len / 8) {
                for bit in 0..8 {
                    let input_bit = byte * 8 + (7 - bit);
                    let output_bit = byte * 8 + bit;
                    result = result.set_slice(output_bit, bits.slice(input_bit, 1).ok_or(ExecError::Overflow)?);
                }
            }
            Ok(Val::Bits(result))
        }
        Val::Symbolic(_) | Val::MixedBits(_) if len == 0 => Ok(Val::Bits(B::zeros(0))),
        bits @ (Val::Symbolic(_) | Val::MixedBits(_)) => {
            let bits_exp = smt_value(&bits, info)?;
            let mut result = None;
            for output_bit in (0..len).rev() {
                let byte = output_bit / 8;
                let bit = output_bit % 8;
                let input_bit = byte * 8 + (7 - bit);
                let bit_exp = Exp::Extract(input_bit, input_bit, Box::new(bits_exp.clone()));
                result = Some(match result {
                    Some(acc) => Exp::Concat(Box::new(acc), Box::new(bit_exp)),
                    None => bit_exp,
                });
            }
            solver.define_bitvector(result.expect("non-empty brev8 expression"), info).into()
        }
        value => Err(ExecError::Type(format!("isla_brev8 {:?}", value), info)),
    }
}

fn isla_rev8<B: BV>(bits: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let bits = replace_mixed_bits(bits, solver, info)?;
    let len = length_bits(&bits, solver, info)?;
    if len % 8 != 0 {
        return Err(ExecError::Type(format!("isla_rev8 invalid width {}", len), info));
    }

    match bits {
        Val::Bits(bits) => {
            let mut result = B::zeros(len);
            let byte_count = len / 8;
            for output_byte in 0..byte_count {
                let input_byte = byte_count - output_byte - 1;
                let byte = bits.slice(input_byte * 8, 8).ok_or(ExecError::Overflow)?;
                result = result.set_slice(output_byte * 8, byte);
            }
            Ok(Val::Bits(result))
        }
        Val::Symbolic(_) | Val::MixedBits(_) if len == 0 => Ok(Val::Bits(B::zeros(0))),
        bits @ (Val::Symbolic(_) | Val::MixedBits(_)) => {
            let bits_exp = smt_value(&bits, info)?;
            let byte_count = len / 8;
            let mut result = None;
            for output_byte in (0..byte_count).rev() {
                let input_byte = byte_count - output_byte - 1;
                let low = input_byte * 8;
                let byte_exp = Exp::Extract(low + 7, low, Box::new(bits_exp.clone()));
                result = Some(match result {
                    Some(acc) => Exp::Concat(Box::new(acc), Box::new(byte_exp)),
                    None => byte_exp,
                });
            }
            solver.define_bitvector(result.expect("non-empty rev8 expression"), info).into()
        }
        value => Err(ExecError::Type(format!("isla_rev8 {:?}", value), info)),
    }
}

fn isla_vector_rev8<B: BV>(input: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    expect_vector_arg(input, "isla_vector_rev8", solver, info)?
        .into_iter()
        .map(|value| isla_rev8(value, solver, info))
        .collect::<Result<Vec<_>, _>>()
        .map(Val::Vector)
}

fn xperm_concrete<B: BV>(rs1: B, rs2: B, elem_width: u32) -> Result<B, ExecError> {
    let xlen = rs1.len();
    if rs2.len() != xlen || xlen % elem_width != 0 || xlen > B::MAX_WIDTH {
        return Err(ExecError::Type(format!("isla_xperm{}: invalid operand widths", elem_width), SourceLoc::unknown()));
    }

    let elem_count = xlen / elem_width;
    let mut result = B::zeros(xlen);
    for i in 0..elem_count {
        let index = rs2.slice(i * elem_width, elem_width).ok_or(ExecError::Overflow)?.lower_u64() as u32;
        let element = if index < elem_count {
            rs1.slice(index * elem_width, elem_width).ok_or(ExecError::Overflow)?
        } else {
            B::zeros(elem_width)
        };
        result = result.set_slice(i * elem_width, element);
    }

    Ok(result)
}

fn xperm_lookup_exp(rs1: Exp<Sym>, index: Exp<Sym>, elem_width: u32, elem_count: u32) -> Exp<Sym> {
    let mut result = smt_zeros(elem_width as i128);
    for element_index in (0..elem_count).rev() {
        let low = element_index * elem_width;
        let high = low + elem_width - 1;
        result = Exp::Ite(
            Box::new(Exp::Eq(
                Box::new(index.clone()),
                Box::new(Exp::Bits64(B64::new(element_index as u64, elem_width))),
            )),
            Box::new(Exp::Extract(high, low, Box::new(rs1.clone()))),
            Box::new(result),
        );
    }
    result
}

fn xperm_symbolic_exp(rs1: Exp<Sym>, rs2: Exp<Sym>, xlen: u32, elem_width: u32) -> Exp<Sym> {
    let elem_count = xlen / elem_width;
    let mut result = xperm_lookup_exp(
        rs1.clone(),
        Exp::Extract(xlen - 1, xlen - elem_width, Box::new(rs2.clone())),
        elem_width,
        elem_count,
    );

    for element_index in (0..(elem_count - 1)).rev() {
        let low = element_index * elem_width;
        let high = low + elem_width - 1;
        let element =
            xperm_lookup_exp(rs1.clone(), Exp::Extract(high, low, Box::new(rs2.clone())), elem_width, elem_count);
        result = Exp::Concat(Box::new(result), Box::new(element));
    }

    result
}

fn xperm<B: BV>(
    rs1: Val<B>,
    rs2: Val<B>,
    elem_width: u32,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let rs1 = replace_mixed_bits(rs1, solver, info)?;
    let rs2 = replace_mixed_bits(rs2, solver, info)?;
    let xlen = length_bits(&rs1, solver, info)?;
    if length_bits(&rs2, solver, info)? != xlen || xlen % elem_width != 0 {
        return Err(ExecError::Type(format!("isla_xperm{} {:?}", elem_width, (&rs1, &rs2)), info));
    }

    match (rs1, rs2) {
        (Val::Bits(rs1), Val::Bits(rs2)) => Ok(Val::Bits(xperm_concrete(rs1, rs2, elem_width)?)),
        (rs1, rs2) => {
            let rs1_exp = smt_value(&rs1, info)?;
            let rs2_exp = smt_value(&rs2, info)?;
            solver.define_bitvector(xperm_symbolic_exp(rs1_exp, rs2_exp, xlen, elem_width), info).into()
        }
    }
}

fn isla_xperm4<B: BV>(rs1: Val<B>, rs2: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    xperm(rs1, rs2, 4, solver, info)
}

fn isla_xperm8<B: BV>(rs1: Val<B>, rs2: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    xperm(rs1, rs2, 8, solver, info)
}

fn primop_ite<B: BV>(
    args: Vec<Val<B>>,
    solver: &mut Solver<B>,
    _: &mut LocalFrame<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    ite(&args[0], &args[1], &args[2], solver, info)
}

pub fn unary_primops<B: BV>() -> HashMap<String, Unary<B>> {
    let mut primops = HashMap::new();
    primops.insert("%i64->%i".to_string(), i64_to_i128 as Unary<B>);
    primops.insert("%i->%i64".to_string(), i128_to_i64 as Unary<B>);
    primops.insert("%string->%i".to_string(), string_to_i128 as Unary<B>);
    primops.insert("bit_to_bool".to_string(), bit_to_bool as Unary<B>);
    primops.insert("isla_bool_to_bit".to_string(), bool_to_bit as Unary<B>);
    primops.insert("assume".to_string(), assume as Unary<B>);
    primops.insert("not".to_string(), not_bool as Unary<B>);
    primops.insert("neg_int".to_string(), neg_int as Unary<B>);
    primops.insert("abs_int".to_string(), abs_int as Unary<B>);
    primops.insert("pow2".to_string(), pow2 as Unary<B>);
    primops.insert("not_bits".to_string(), not_bits as Unary<B>);
    primops.insert("length".to_string(), length as Unary<B>);
    primops.insert("zeros".to_string(), zeros as Unary<B>);
    primops.insert("ones".to_string(), ones as Unary<B>);
    primops.insert("sail_unsigned".to_string(), sail_unsigned as Unary<B>);
    primops.insert("sail_signed".to_string(), sail_signed as Unary<B>);
    primops.insert("sail_putchar".to_string(), putchar as Unary<B>);
    primops.insert("print".to_string(), print as Unary<B>);
    primops.insert("prerr".to_string(), prerr as Unary<B>);
    primops.insert("print_endline".to_string(), print_endline as Unary<B>);
    primops.insert("prerr_endline".to_string(), prerr_endline as Unary<B>);
    primops.insert("count_leading_zeros".to_string(), count_leading_zeros as Unary<B>);
    primops.insert("count_trailing_zeros".to_string(), count_trailing_zeros as Unary<B>);
    primops.insert("isla_count_ones".to_string(), isla_count_ones as Unary<B>);
    primops.insert("isla_cpop".to_string(), isla_cpop as Unary<B>);
    primops.insert("isla_cpopw".to_string(), isla_cpopw as Unary<B>);
    primops.insert("isla_reverse_bits".to_string(), isla_reverse_bits as Unary<B>);
    primops.insert("isla_brev8".to_string(), isla_brev8 as Unary<B>);
    primops.insert("isla_rev8".to_string(), isla_rev8 as Unary<B>);
    primops.insert("isla_vector_rev8".to_string(), isla_vector_rev8 as Unary<B>);
    primops.insert("undefined_bitvector".to_string(), undefined_bitvector as Unary<B>);
    primops.insert("undefined_bit".to_string(), undefined_bit as Unary<B>);
    primops.insert("undefined_bool".to_string(), undefined_bool as Unary<B>);
    primops.insert("undefined_int".to_string(), undefined_int as Unary<B>);
    primops.insert("undefined_nat".to_string(), undefined_nat as Unary<B>);
    primops.insert("undefined_unit".to_string(), undefined_unit as Unary<B>);
    primops.insert("undefined_string".to_string(), undefined_string as Unary<B>);
    primops.insert("one_if".to_string(), one_if as Unary<B>);
    primops.insert("zero_if".to_string(), zero_if as Unary<B>);
    primops.insert("internal_pick".to_string(), choice as Unary<B>);
    primops.insert("bad_read".to_string(), bad_read as Unary<B>);
    primops.insert("bad_write".to_string(), bad_write as Unary<B>);
    primops.insert("hex_str".to_string(), hex_str as Unary<B>);
    primops.insert("dec_str".to_string(), dec_str as Unary<B>);
    primops.insert("string_length".to_string(), string_length as Unary<B>);
    primops.insert("string_of_bits".to_string(), string_of_bits as Unary<B>);
    primops.insert("decimal_string_of_bits".to_string(), decimal_string_of_bits as Unary<B>);
    primops.insert("string_of_int".to_string(), string_of_int as Unary<B>);
    primops.insert("cycle_count".to_string(), cycle_count as Unary<B>);
    primops.insert("get_cycle_count".to_string(), get_cycle_count as Unary<B>);
    primops.insert("sail_get_verbosity".to_string(), get_verbosity as Unary<B>);
    primops.insert("sleeping".to_string(), sleeping as Unary<B>);
    primops.insert("sleep_request".to_string(), sleep_request as Unary<B>);
    primops.insert("wakeup_request".to_string(), wakeup_request as Unary<B>);
    primops.insert("monomorphize".to_string(), monomorphize as Unary<B>);
    primops.extend(float::unary_primops());
    primops
}

pub fn binary_primops<B: BV>() -> HashMap<String, Binary<B>> {
    let mut primops = HashMap::new();
    primops.insert("optimistic_assert".to_string(), optimistic_assert as Binary<B>);
    primops.insert("pessimistic_assert".to_string(), pessimistic_assert as Binary<B>);
    primops.insert("and_bool".to_string(), and_bool as Binary<B>);
    primops.insert("strict_and_bool".to_string(), and_bool as Binary<B>);
    primops.insert("or_bool".to_string(), or_bool as Binary<B>);
    primops.insert("strict_or_bool".to_string(), or_bool as Binary<B>);
    primops.insert("eq_int".to_string(), eq_int as Binary<B>);
    primops.insert("eq_bool".to_string(), eq_bool as Binary<B>);
    primops.insert("lteq".to_string(), lteq_int as Binary<B>);
    primops.insert("gteq".to_string(), gteq_int as Binary<B>);
    primops.insert("lt".to_string(), lt_int as Binary<B>);
    primops.insert("gt".to_string(), gt_int as Binary<B>);
    primops.insert("add_int".to_string(), add_int as Binary<B>);
    primops.insert("sub_int".to_string(), sub_int as Binary<B>);
    primops.insert("sub_nat".to_string(), sub_nat as Binary<B>);
    primops.insert("mult_int".to_string(), mult_int as Binary<B>);
    primops.insert("tdiv_int".to_string(), tdiv_int as Binary<B>);
    primops.insert("tmod_int".to_string(), tmod_int as Binary<B>);
    primops.insert("ediv_int".to_string(), ediv_int as Binary<B>);
    primops.insert("emod_int".to_string(), emod_int as Binary<B>);
    primops.insert("pow_int".to_string(), pow_int as Binary<B>);
    primops.insert("shl_int".to_string(), shl_int as Binary<B>);
    primops.insert("shr_int".to_string(), shr_int as Binary<B>);
    primops.insert("shl_mach_int".to_string(), shl_mach_int as Binary<B>);
    primops.insert("shr_mach_int".to_string(), shr_mach_int as Binary<B>);
    primops.insert("max_int".to_string(), max_int as Binary<B>);
    primops.insert("min_int".to_string(), min_int as Binary<B>);
    primops.insert("eq_bit".to_string(), eq_bits as Binary<B>);
    primops.insert("eq_bits".to_string(), eq_bits as Binary<B>);
    primops.insert("neq_bits".to_string(), neq_bits as Binary<B>);
    primops.insert("xor_bits".to_string(), xor_bits as Binary<B>);
    primops.insert("or_bits".to_string(), or_bits as Binary<B>);
    primops.insert("and_bits".to_string(), and_bits as Binary<B>);
    primops.insert("add_bits".to_string(), add_bits as Binary<B>);
    primops.insert("sub_bits".to_string(), sub_bits as Binary<B>);
    primops.insert("add_bits_int".to_string(), add_bits_int as Binary<B>);
    primops.insert("sub_bits_int".to_string(), sub_bits_int as Binary<B>);
    primops.insert("align_bits".to_string(), align_bits as Binary<B>);
    primops.insert("undefined_range".to_string(), undefined_range as Binary<B>);
    primops.insert("zero_extend".to_string(), zero_extend as Binary<B>);
    primops.insert("sign_extend".to_string(), sign_extend as Binary<B>);
    primops.insert("sail_truncate".to_string(), sail_truncate as Binary<B>);
    primops.insert("sail_truncateLSB".to_string(), sail_truncate_lsb as Binary<B>);
    primops.insert("replicate_bits".to_string(), replicate_bits as Binary<B>);
    primops.insert("shiftr".to_string(), shiftr as Binary<B>);
    primops.insert("shiftl".to_string(), shiftl as Binary<B>);
    primops.insert("arith_shiftr".to_string(), arith_shiftr as Binary<B>);
    primops.insert("shift_bits_right".to_string(), shift_bits_right as Binary<B>);
    primops.insert("shift_bits_left".to_string(), shift_bits_left as Binary<B>);
    primops.insert("append".to_string(), append as Binary<B>);
    primops.insert("append_64".to_string(), append as Binary<B>);
    primops.insert("vector_access".to_string(), vector_access as Binary<B>);
    primops.insert("lookup_bits".to_string(), vector_bits::lookup_bits as Binary<B>);
    primops.insert("prefix_popcount".to_string(), vector_bits::prefix_popcount as Binary<B>);
    primops.insert("eq_anything".to_string(), eq_anything as Binary<B>);
    primops.insert("eq_string".to_string(), eq_string as Binary<B>);
    primops.insert("concat_str".to_string(), concat_str as Binary<B>);
    primops.insert("string_startswith".to_string(), string_startswith as Binary<B>);
    primops.insert("string_drop".to_string(), string_drop as Binary<B>);
    primops.insert("string_take".to_string(), string_take as Binary<B>);
    primops.insert("cons".to_string(), cons as Binary<B>);
    primops.insert("undefined_vector".to_string(), undefined_vector as Binary<B>);
    primops.insert("print_string".to_string(), print_string as Binary<B>);
    primops.insert("prerr_string".to_string(), prerr_string as Binary<B>);
    primops.insert("print_int".to_string(), print_int as Binary<B>);
    primops.insert("prerr_int".to_string(), prerr_int as Binary<B>);
    primops.insert("print_bits".to_string(), print_bits as Binary<B>);
    primops.insert("prerr_bits".to_string(), prerr_bits as Binary<B>);
    primops.insert("platform_branch_announce".to_string(), branch_announce as Binary<B>);
    primops.insert("branch_announce".to_string(), branch_announce as Binary<B>);
    primops.insert("address_announce".to_string(), address_announce as Binary<B>);
    primops.insert("mark_register".to_string(), mark_register as Binary<B>);
    primops.insert("vector_init".to_string(), vector_init as Binary<B>);
    primops.insert("carryless_mul".to_string(), carryless_mul as Binary<B>);
    primops.insert("isla_carryless_mul".to_string(), isla_carryless_mul as Binary<B>);
    primops.insert("isla_carryless_mulr".to_string(), isla_carryless_mulr as Binary<B>);
    primops.insert("isla_clmul".to_string(), isla_clmul as Binary<B>);
    primops.insert("isla_clmulh".to_string(), isla_clmulh as Binary<B>);
    primops.insert("isla_clmulr".to_string(), isla_clmulr as Binary<B>);
    primops.insert("isla_xperm4".to_string(), isla_xperm4 as Binary<B>);
    primops.insert("isla_xperm8".to_string(), isla_xperm8 as Binary<B>);
    // ir.rs 的 Sail 比较算子重写直接引用这些函数；也注册其名字供统一查询。
    primops.insert("lt_bits_u".to_string(), lt_bits_u as Binary<B>);
    primops.insert("lteq_bits_u".to_string(), lteq_bits_u as Binary<B>);
    primops.insert("gt_bits_u".to_string(), gt_bits_u as Binary<B>);
    primops.insert("gteq_bits_u".to_string(), gteq_bits_u as Binary<B>);
    primops.insert("lt_bits_s".to_string(), lt_bits_s as Binary<B>);
    primops.insert("lteq_bits_s".to_string(), lteq_bits_s as Binary<B>);
    primops.insert("gt_bits_s".to_string(), gt_bits_s as Binary<B>);
    primops.insert("gteq_bits_s".to_string(), gteq_bits_s as Binary<B>);
    primops.extend(float::binary_primops());
    primops
}

pub fn variadic_primops<B: BV>() -> HashMap<String, Variadic<B>> {
    let mut primops = HashMap::new();
    primops.insert("slice".to_string(), slice as Variadic<B>);
    primops.insert("vector_subrange".to_string(), subrange as Variadic<B>);
    primops.insert("vector_update".to_string(), vector_update as Variadic<B>);
    primops.insert("vector_update_subrange".to_string(), vector_update_subrange as Variadic<B>);
    primops.insert("bitvector_update".to_string(), bitvector_update as Variadic<B>);
    primops.insert("set_slice".to_string(), set_slice as Variadic<B>);
    primops.insert("get_slice_int".to_string(), get_slice_int as Variadic<B>);
    primops.insert("set_slice_int".to_string(), set_slice_int as Variadic<B>);
    primops.insert("platform_read_mem".to_string(), read_mem as Variadic<B>);
    primops.insert("platform_read_mem_ifetch".to_string(), read_mem_ifetch as Variadic<B>);
    primops.insert("platform_read_mem_exclusive".to_string(), read_mem_exclusive as Variadic<B>);
    primops.insert("platform_read_memt".to_string(), read_memt as Variadic<B>);
    primops.insert("platform_write_mem".to_string(), write_mem as Variadic<B>);
    primops.insert("platform_write_mem_exclusive".to_string(), write_mem_exclusive as Variadic<B>);
    primops.insert("platform_write_memt".to_string(), write_memt as Variadic<B>);
    primops.insert("platform_write_tag".to_string(), write_tag as Variadic<B>);
    primops.insert("platform_synchronize_registers".to_string(), synchronize_registers as Variadic<B>);
    primops.insert("platform_barrier".to_string(), unit_noop as Variadic<B>);
    primops.insert("elf_entry".to_string(), elf_entry as Variadic<B>);
    primops.insert("ite".to_string(), primop_ite as Variadic<B>);
    primops.insert("mark_register_pair".to_string(), mark_register_pair as Variadic<B>);
    primops.insert("isla_read_vreg".to_string(), isla_read_vreg as Variadic<B>);
    primops.insert("isla_init_mask".to_string(), isla_init_mask as Variadic<B>);
    primops.insert("isla_select_int".to_string(), isla_select_int as Variadic<B>);
    primops.insert("isla_fixed_rounding_incr".to_string(), isla_fixed_rounding_incr as Variadic<B>);
    primops.insert("isla_mask_from_low_bits".to_string(), isla_mask_from_low_bits as Variadic<B>);
    primops.insert("isla_vector_access_or_default".to_string(), isla_vector_access_or_default as Variadic<B>);
    primops.insert("isla_vector_select".to_string(), isla_vector_select as Variadic<B>);
    primops.insert("isla_mux2".to_string(), isla_mux2 as Variadic<B>);
    primops.insert("gf2_poly_mul_mod".to_string(), gf2_poly_mul_mod as Variadic<B>);
    primops.insert("stable_pack".to_string(), stable_pack::stable_pack as Variadic<B>);
    primops.insert("isla_masktypei_result".to_string(), isla_masktypei_result as Variadic<B>);
    primops.insert("isla_masktypev_result".to_string(), isla_masktypev_result as Variadic<B>);
    primops.insert("isla_pack_vreg".to_string(), isla_pack_vreg as Variadic<B>);
    // We explicitly don't handle anything real number related right now
    primops.insert("%string->%real".to_string(), unimplemented as Variadic<B>);
    primops.insert("neg_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("mult_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("sub_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("add_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("div_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("sqrt_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("abs_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("round_down".to_string(), unimplemented as Variadic<B>);
    primops.insert("round_up".to_string(), unimplemented as Variadic<B>);
    primops.insert("to_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("eq_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("lt_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("gt_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("lteq_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("gteq_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("real_power".to_string(), unimplemented as Variadic<B>);
    primops.insert("print_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("prerr_real".to_string(), unimplemented as Variadic<B>);
    primops.insert("undefined_real".to_string(), unimplemented as Variadic<B>);
    primops.extend(float::variadic_primops());
    primops.extend(memory::variadic_primops());
    primops
}

pub struct Primops<B> {
    pub unary: HashMap<String, Unary<B>>,
    pub binary: HashMap<String, Binary<B>>,
    pub variadic: HashMap<String, Variadic<B>>,
    pub consts: HashMap<String, (Reset<B>, Effect)>,
}

impl<B: BV> Default for Primops<B> {
    fn default() -> Self {
        Primops {
            unary: unary_primops(),
            binary: binary_primops(),
            variadic: variadic_primops(),
            consts: HashMap::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b129::B129;
    use crate::bitvector::b64::B64;
    use crate::error::ExecError;
    use crate::ir::{BitsSegment, Val};
    use crate::smt::smtlib::Ty;
    use crate::smt::Model;
    use crate::smt::{Config, Context, SmtResult, Solver};
    use crate::source_loc::SourceLoc;

    #[test]
    fn deferred_boolean_proof_uses_finite_widths_without_a_solver_query() {
        configure_tastic(Tactic::Qfaufbv);
        let mut config = Config::new();
        config.solver_options.finite_domain_enumeration = true;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let mode = solver.declare_bitvector(2, info);
        let width = [32, 39, 48].into_iter().enumerate().rev().fold(smtlib::bits64(57, 64), |rest, (index, width)| {
            let matches_mode = Exp::Eq(Box::new(Exp::Var(mode)), Box::new(smtlib::bits64(index as u64, 2)));
            Exp::Ite(Box::new(matches_mode), Box::new(smtlib::bits64(width, 64)), Box::new(rest))
        });
        let width = solver.define_bitvector(width, info);
        let width = solver.define_bitvector(Exp::SignExtend(64, Box::new(Exp::Var(width))), info);
        let limit = smtlib::bits64(64, 128);
        let comparison = Exp::Bvsle(Box::new(Exp::Var(width)), Box::new(limit));
        let split = Exp::Bvsle(Box::new(Exp::Var(width)), Box::new(smtlib::bits64(39, 128)));
        crate::smt::reset_path_smt_stats();
        solver.with_deferred_region_queries(|solver| {
            assert_eq!(try_concretize_bool_exp(comparison.clone(), solver, info).unwrap(), Val::Bool(true));
            assert_eq!(
                try_concretize_bool_exp(Exp::Not(Box::new(comparison)), solver, info).unwrap(),
                Val::Bool(false)
            );
            assert!(matches!(try_concretize_bool_exp(split, solver, info).unwrap(), Val::Symbolic(_)));
        });
        assert_eq!(crate::smt::path_smt_stats().calls, 0);
    }

    #[test]
    fn boolean_proof_reuses_existing_witness_for_one_side() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let bit = solver.declare_const(Ty::Bool, info);
        assert_eq!(solver.check_sat_with(&Exp::Var(bit), info), SmtResult::Sat);
        crate::smt::reset_path_smt_stats();
        let value = try_concretize_bool_exp(Exp::Var(bit), &mut solver, info).unwrap();
        assert!(matches!(value, Val::Symbolic(_)), "单个见证不能把自由条件具体化");
        assert_eq!(
            crate::smt::path_smt_stats().calls,
            3,
            "已有正见证时只需证明反面：一次取值、一次原查询取值及一次SMT查询"
        );
        assert_eq!(solver.check_sat_with(&Exp::Var(bit), info), SmtResult::Sat);
        assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(bit))), info), SmtResult::Sat);
        for truth in [false, true] {
            let tx = solver.start_transaction();
            let premise = if truth { Exp::Var(bit) } else { Exp::Not(Box::new(Exp::Var(bit))) };
            solver.assert(premise);
            assert_eq!(solver.check_sat(info), SmtResult::Sat);
            assert_eq!(try_concretize_bool_exp(Exp::Var(bit), &mut solver, info).unwrap(), Val::Bool(truth));
            solver.rollback_transaction(tx);
        }
    }

    #[test]
    fn decimal_preserves_full_signed_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let info = SourceLoc::unknown();
        for width in [129, 256] {
            for negative in [false, true] {
                let mut bits = vec![false; width];
                bits[width - 2] = true;
                bits[width - 1] = negative;
                let magnitude = num_bigint::BigInt::from(1) << (width - 2);
                let expected = if negative { -magnitude } else { magnitude }.to_string();
                let sym = solver.define_bitvector(Exp::Bits(bits), info);
                assert_eq!(decimal_string_of_bits(Val::Symbolic(sym), &mut solver, info)?, Val::String(expected));
            }
        }
        for bits in [B129::zeros(129), B129::ones(129), B129::zeros(129).set_slice(128, B129::new(1, 1))] {
            let concrete = decimal_string_of_bits(Val::Bits(bits), &mut solver, info)?;
            let sym = solver.define_bitvector(smt_sbits(bits), info);
            assert_eq!(decimal_string_of_bits(Val::Symbolic(sym), &mut solver, info)?, concrete);
        }
        Ok(())
    }

    #[test]
    fn wide_out_of_bounds_slices_are_zero() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        for from in [-1, 64, i128::MAX] {
            let result = op_slice(Val::Bits(B64::ones(64)), Val::I128(from), 256, &mut solver, info)?;
            assert!(solver
                .check_sat_with(&Exp::Neq(Box::new(smt_value(&result, info)?), Box::new(smt_zeros(256))), info,)
                .is_unsat()?);
        }
        Ok(())
    }

    #[test]
    fn integer_slices_sign_extend_beyond_integer_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        for value in [-2, 2] {
            for from in [96, 127, 128, 160, i128::MAX] {
                for symbolic in [false, true] {
                    let n = if symbolic {
                        let sym = solver.declare_const(Ty::BitVec(128), info);
                        solver.assert_eq(Exp::Var(sym), smt_i128(value));
                        Val::Symbolic(sym)
                    } else {
                        Val::I128(value)
                    };
                    let result = get_slice_int_internal(Val::I128(64), n, Val::I128(from), &mut solver, info)?;
                    let expected = if value < 0 { smt_ones(64) } else { smt_zeros(64) };
                    assert!(
                        solver
                            .check_sat_with(&Exp::Neq(Box::new(smt_value(&result, info)?), Box::new(expected)), info)
                            .is_unsat()?,
                        "整数={value}，起点={from}，符号={symbolic}"
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn unique_symbolic_strings_preserve_format_and_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        for width in [7, 8, 64, 128] {
            let sym = solver.declare_const(Ty::BitVec(width), info);
            solver.assert_eq(Exp::Var(sym), smt_ones(i128::from(width)));
            let expected = if width % 4 == 0 {
                format!("0x{}", "F".repeat((width / 4) as usize))
            } else {
                format!("0b{}", "1".repeat(width as usize))
            };
            for (f, expected) in
                [(string_of_bits::<B64> as Unary<B64>, expected), (decimal_string_of_bits, "-1".into())]
            {
                let text = f(Val::Symbolic(sym), &mut solver, info)?;
                assert!(solver.check_sat(info).is_sat()?);
                assert_eq!(Model::new(&mut solver).get_val(&text)?, Val::String(expected));
            }
        }
        Ok(())
    }

    #[test]
    fn symbolic_integer_compare_uses_asserted_bounds_without_picking_candidate() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert(Exp::Or(
            Box::new(Exp::Eq(Box::new(Exp::Var(len)), Box::new(smt_i128(1)))),
            Box::new(Exp::Or(
                Box::new(Exp::Eq(Box::new(Exp::Var(len)), Box::new(smt_i128(2)))),
                Box::new(Exp::Eq(Box::new(Exp::Var(len)), Box::new(smt_i128(4)))),
            )),
        ));

        assert_eq!(lt_int(Val::I128(0), Val::Symbolic(len), &mut solver, SourceLoc::unknown())?, Val::Bool(true));
        assert_eq!(lt_int(Val::Symbolic(len), Val::I128(0), &mut solver, SourceLoc::unknown())?, Val::Bool(false));
        assert_eq!(proven_symbolic_i128(len, &mut solver, SourceLoc::unknown())?, None);

        match eq_int(Val::Symbolic(len), Val::I128(2), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(_) => Ok(()),
            value => panic!("expected non-constant equality under one-of constraint, got {:?}", value),
        }
    }

    fn b129_128(value: &str) -> B129 {
        B129::from_str(value).unwrap()
    }

    /// 128 位无符号比较的边界值：2^127-1 与 2^127、全 1 与 0、相等。
    /// 旧的 `<_u` 实现经 `sail_unsigned` 转 %i（i128），128 位无符号值装不下，
    /// 具体（B129::unsigned 的 try_from unwrap）与符号（assert length < 128）两条路都失败。
    #[test]
    fn bits_compare_u_128_boundary_values() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B129>::new(&ctx);
        let max_pos = Val::Bits(b129_128("0x7fffffffffffffffffffffffffffffff"));
        let two_pow_127 = Val::Bits(b129_128("0x80000000000000000000000000000000"));
        let all_ones = Val::Bits(b129_128("0xffffffffffffffffffffffffffffffff"));
        let zero = Val::Bits(B129::zeros(128));
        let loc = SourceLoc::unknown();

        // 无符号下 2^127-1 < 2^127，全 1 是最大值
        assert_eq!(lt_bits_u(max_pos.clone(), two_pow_127.clone(), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(lt_bits_u(all_ones.clone(), zero.clone(), &mut solver, loc)?, Val::Bool(false));
        assert_eq!(gt_bits_u(all_ones.clone(), zero.clone(), &mut solver, loc)?, Val::Bool(true));
        // 相等
        assert_eq!(lt_bits_u(two_pow_127.clone(), two_pow_127.clone(), &mut solver, loc)?, Val::Bool(false));
        assert_eq!(lteq_bits_u(two_pow_127.clone(), two_pow_127.clone(), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(gteq_bits_u(two_pow_127.clone(), two_pow_127.clone(), &mut solver, loc)?, Val::Bool(true));
        Ok(())
    }

    /// 128 位有符号比较跨符号位：0x7F..F 是 i128 最大正数，0x80..0 是 i128 最小负数，
    /// 0xFF..F 是 -1。
    #[test]
    fn bits_compare_s_128_cross_sign_boundary() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B129>::new(&ctx);
        let max_pos = Val::Bits(b129_128("0x7fffffffffffffffffffffffffffffff"));
        let min_neg = Val::Bits(b129_128("0x80000000000000000000000000000000"));
        let minus_one = Val::Bits(b129_128("0xffffffffffffffffffffffffffffffff"));
        let zero = Val::Bits(B129::zeros(128));
        let loc = SourceLoc::unknown();

        assert_eq!(lt_bits_s(min_neg.clone(), max_pos.clone(), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(lt_bits_s(max_pos.clone(), min_neg.clone(), &mut solver, loc)?, Val::Bool(false));
        assert_eq!(gt_bits_s(max_pos.clone(), min_neg.clone(), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(lt_bits_s(minus_one.clone(), zero.clone(), &mut solver, loc)?, Val::Bool(true));
        // -2^127 < -1
        assert_eq!(lt_bits_s(min_neg.clone(), minus_one.clone(), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(gteq_bits_s(minus_one.clone(), zero.clone(), &mut solver, loc)?, Val::Bool(false));
        Ok(())
    }

    /// 符号化 128 位操作数（AMOCAS.Q 的 X_pair 读出值/内存值）
    /// 走 `<_u`/`<_s` 不得再 panic；路径约束钉死后应能具体化。
    #[test]
    fn bits_compare_symbolic_128_no_panic_and_concretizes() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let y = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let loc = SourceLoc::unknown();

        // 未约束时应保持符号化而不是 panic
        match lt_bits_u(Val::Symbolic(x), Val::Symbolic(y), &mut solver, loc)? {
            Val::Symbolic(_) => (),
            value => panic!("expected symbolic unsigned comparison, got {:?}", value),
        }
        match lt_bits_s(Val::Symbolic(x), Val::Symbolic(y), &mut solver, loc)? {
            Val::Symbolic(_) => (),
            value => panic!("expected symbolic signed comparison, got {:?}", value),
        }

        // x = 0，y = 2^127-1：无符号下 x < y 恒真；有符号下同为非负，仍恒真
        let ones_below_top: Vec<bool> = (0..128).map(|i| i < 127).collect();
        solver.assert(Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits(vec![false; 128]))));
        solver.assert(Exp::Eq(Box::new(Exp::Var(y)), Box::new(Exp::Bits(ones_below_top))));
        assert_eq!(lt_bits_u(Val::Symbolic(x), Val::Symbolic(y), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(lt_bits_s(Val::Symbolic(x), Val::Symbolic(y), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(gteq_bits_u(Val::Symbolic(x), Val::Symbolic(y), &mut solver, loc)?, Val::Bool(false));
        Ok(())
    }

    /// AMOMINU/AMOMIN 形状：`if a <_op b then a else b` 的比较分支在 128 位
    /// 符号操作数（X_pair 读出值 a 与内存读出值 b）上按各自语义分叉——
    /// 无符号 a=2^127 > b=2^127-1，有符号 a 为负数 < b。
    #[test]
    fn bits_compare_amo_min_shape_128_symbolic() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let a = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let b = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let loc = SourceLoc::unknown();

        // Exp::Bits 为低位在前：a = 2^127（最高位 1），b = 2^127-1（低 127 位全 1）
        let a_value: Vec<bool> = (0..128).map(|i| i == 127).collect();
        let b_value: Vec<bool> = (0..128).map(|i| i < 127).collect();
        solver.assert(Exp::Eq(Box::new(Exp::Var(a)), Box::new(Exp::Bits(a_value))));
        solver.assert(Exp::Eq(Box::new(Exp::Var(b)), Box::new(Exp::Bits(b_value))));

        // AMOMINU 选 b，AMOMIN 选 a
        assert_eq!(lt_bits_u(Val::Symbolic(a), Val::Symbolic(b), &mut solver, loc)?, Val::Bool(false));
        assert_eq!(lt_bits_s(Val::Symbolic(a), Val::Symbolic(b), &mut solver, loc)?, Val::Bool(true));
        Ok(())
    }

    /// 既有宽度回归：64 位及以下与旧实现（sail_unsigned/sail_signed + lt_int）语义一致。
    #[test]
    fn bits_compare_64_equivalent_to_int_roundtrip() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();

        let operands = [
            (B64::ones(64), B64::zeros(64)),
            (B64::new(0xff, 8), B64::new(0x01, 8)),
            (B64::new(0x80, 8), B64::new(0x7f, 8)),
            (B64::new(5, 16), B64::new(5, 16)),
        ];
        for (x, y) in operands {
            let (xv, yv) = (Val::Bits(x), Val::Bits(y));
            let expected_u = lt_int(
                sail_unsigned(xv.clone(), &mut solver, loc)?,
                sail_unsigned(yv.clone(), &mut solver, loc)?,
                &mut solver,
                loc,
            )?;
            let expected_s = lt_int(
                sail_signed(xv.clone(), &mut solver, loc)?,
                sail_signed(yv.clone(), &mut solver, loc)?,
                &mut solver,
                loc,
            )?;
            assert_eq!(lt_bits_u(xv.clone(), yv.clone(), &mut solver, loc)?, expected_u, "unsigned {:?} {:?}", x, y);
            assert_eq!(lt_bits_s(xv.clone(), yv.clone(), &mut solver, loc)?, expected_s, "signed {:?} {:?}", x, y);
        }
        Ok(())
    }

    /// 具体与符号化操作数混合时仍按位向量宽度直接比较。
    #[test]
    fn bits_compare_mixed_concrete_symbolic() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let loc = SourceLoc::unknown();
        solver.assert(Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8)))));

        assert_eq!(lt_bits_u(Val::Symbolic(x), Val::Bits(B64::new(5, 8)), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(gt_bits_u(Val::Symbolic(x), Val::Bits(B64::new(2, 8)), &mut solver, loc)?, Val::Bool(true));
        assert_eq!(lteq_bits_s(Val::Bits(B64::new(4, 8)), Val::Symbolic(x), &mut solver, loc)?, Val::Bool(false));
        Ok(())
    }

    /// 非位向量或宽度不一致的比较是类型错误（Sail 类型系统保证同宽，此处防御）。
    #[test]
    fn bits_compare_length_mismatch_is_type_error() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();

        let narrow = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let wide = solver.declare_const(Ty::BitVec(16), SourceLoc::unknown());
        assert!(lt_bits_u(Val::Bits(B64::new(1, 8)), Val::Bits(B64::new(1, 16)), &mut solver, loc).is_err());
        assert!(lt_bits_u(Val::Symbolic(narrow), Val::Symbolic(wide), &mut solver, loc).is_err());
        assert!(lt_bits_u(Val::Bits(B64::new(1, 8)), Val::Symbolic(wide), &mut solver, loc).is_err());
        assert!(lt_bits_u(Val::I128(1), Val::I128(2), &mut solver, loc).is_err());
    }

    /// 128 位符号量已具有 %i 的 SMT 位宽，unsigned 转换保留符号并约束非负。
    #[test]
    fn sail_unsigned_symbolic_128_is_identity() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert(Exp::Bvsge(Box::new(Exp::Var(x)), Box::new(smt_i128(0))));
        assert_eq!(sail_unsigned(Val::Symbolic(x), &mut solver, SourceLoc::unknown()).unwrap(), Val::Symbolic(x));
    }

    /// sail_signed 放宽到 128 位：有符号解释恰好可由 i128 表示，符号化 128 位
    /// 位向量本身就是 %i 的 SMT 表示（128 位位向量），直接恒等返回。
    #[test]
    fn sail_signed_symbolic_128_is_identity() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let loc = SourceLoc::unknown();

        match sail_signed(Val::Symbolic(x), &mut solver, loc)? {
            Val::Symbolic(sym) => assert_eq!(sym, x),
            value => panic!("expected identity symbolic value, got {:?}", value),
        }
        // 具体 128 位：0x80..0 的有符号解释是 i128 最小值
        let mut b129_solver = Solver::<B129>::new(&ctx);
        assert_eq!(
            sail_signed(Val::Bits(b129_128("0x80000000000000000000000000000000")), &mut b129_solver, loc)?,
            Val::I128(i128::MIN)
        );
        Ok(())
    }

    /// 模型法不再受候选常量集合限制：以前只枚举 0..=512 等值，超出范围或很大的负数
    /// 即使已经被路径约束钉死也证明不出来。
    #[test]
    fn proven_symbolic_i128_concretizes_values_outside_the_old_candidate_range() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let large = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let negative = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let narrow = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(large), smt_i128(70_000));
        solver.assert_eq(Exp::Var(negative), smt_i128(-4_096));
        solver.assert_eq(Exp::Var(narrow), Exp::Bits64(B64::new(-7_i64 as u64, 64)));

        assert_eq!(proven_symbolic_i128(large, &mut solver, SourceLoc::unknown())?, Some(70_000));
        assert_eq!(proven_symbolic_i128(negative, &mut solver, SourceLoc::unknown())?, Some(-4_096));
        assert_eq!(proven_symbolic_i128(narrow, &mut solver, SourceLoc::unknown())?, Some(-7));

        Ok(())
    }

    /// 只要还存在第二个可行取值就必须保持符号量；完全没有约束的符号量同理。
    #[test]
    fn proven_symbolic_i128_keeps_values_that_are_not_pinned_down() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let two_valued = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let free = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert(Exp::Or(
            Box::new(Exp::Eq(Box::new(Exp::Var(two_valued)), Box::new(smt_i128(70_000)))),
            Box::new(Exp::Eq(Box::new(Exp::Var(two_valued)), Box::new(smt_i128(70_001)))),
        ));

        assert_eq!(proven_symbolic_i128(two_valued, &mut solver, SourceLoc::unknown())?, None);
        assert_eq!(proven_symbolic_i128(free, &mut solver, SourceLoc::unknown())?, None);

        Ok(())
    }

    /// 证明不出唯一值时的查询次数必须是常数级：这正是逐 lane 的 `min`/`max` 会不会
    /// 把单路径预算耗光的关键。
    #[test]
    fn proven_symbolic_i128_uses_a_constant_number_of_queries() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vs1 = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let vs2 = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());

        crate::smt::reset_path_smt_stats();
        assert_eq!(proven_symbolic_i128(vs1, &mut solver, SourceLoc::unknown())?, None);
        let one_proof = crate::smt::path_smt_stats().calls;
        // 完整模型求值包含一次整体求值和两次64位分块求值，再加两次可满足性查询。
        // 查询入口还会求值已有模型上的新增条件；统计把这一次模型操作也计入calls。
        assert!(one_proof <= 6, "证明失败时用了 {} 次SMT操作", one_proof);

        // max_int 会对两个参数各做一次具体化，逐 lane 调用时这里的常数就是路径预算的关键。
        crate::smt::reset_path_smt_stats();
        let _ = max_int(Val::Symbolic(vs1), Val::Symbolic(vs2), &mut solver, SourceLoc::unknown())?;
        let max_calls = crate::smt::path_smt_stats().calls;
        assert!(max_calls <= 12, "一次 max_int 用了 {} 次SMT操作", max_calls);

        Ok(())
    }

    #[test]
    fn zeros_accepts_proven_symbolic_length() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(8));

        match zeros(Val::Symbolic(len), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::zeros(8)),
            value => panic!("expected concrete zero bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn zeros_rejects_unconstrained_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());

        let error = zeros(Val::Symbolic(len), &mut solver, SourceLoc::unknown()).expect_err("expected symbolic length");
        assert!(matches!(error, ExecError::SymbolicLength("zeros", _)));
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in zeros")]
    fn zeros_panics_on_negative_proven_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(-1));

        let _ = zeros(Val::Symbolic(len), &mut solver, SourceLoc::unknown());
    }

    #[test]
    fn ones_accepts_proven_symbolic_length() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(8));

        match ones(Val::Symbolic(len), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::ones(8)),
            value => panic!("expected concrete one bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn ones_rejects_unconstrained_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());

        let error = ones(Val::Symbolic(len), &mut solver, SourceLoc::unknown()).expect_err("expected symbolic length");
        assert!(matches!(error, ExecError::SymbolicLength("ones", _)));
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in ones")]
    fn ones_panics_on_negative_proven_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(-1));

        let _ = ones(Val::Symbolic(len), &mut solver, SourceLoc::unknown());
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in pow2")]
    fn pow2_panics_on_negative_proven_symbolic_exponent() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let exponent = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(exponent), smt_i128(-1));

        let _ = pow2(Val::Symbolic(exponent), &mut solver, SourceLoc::unknown());
    }

    #[test]
    fn replicate_bits_accepts_proven_symbolic_count() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let count = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(count), smt_i128(3));

        match replicate_bits(Val::Bits(B64::new(0b10, 2)), Val::Symbolic(count), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0b101010, 6)),
            value => panic!("expected concrete replicated bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn replicate_bits_accepts_symbolic_bits_with_proven_symbolic_count() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let bit = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());
        let count = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(count), smt_i128(8));

        match replicate_bits(Val::Symbolic(bit), Val::Symbolic(count), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(bits) => assert_eq!(solver.length(bits), Some(8)),
            value => panic!("expected symbolic replicated bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn replicate_bits_rejects_unconstrained_symbolic_count() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let count = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());

        let error =
            replicate_bits(Val::Bits(B64::new(0b10, 2)), Val::Symbolic(count), &mut solver, SourceLoc::unknown())
                .expect_err("expected symbolic count");
        assert!(matches!(error, ExecError::SymbolicLength("replicate_bits", _)));
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in replicate_bits")]
    fn replicate_bits_panics_on_negative_proven_symbolic_count() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let count = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(count), smt_i128(-1));

        let _ = replicate_bits(Val::Bits(B64::new(0b10, 2)), Val::Symbolic(count), &mut solver, SourceLoc::unknown());
    }

    #[test]
    fn vector_init_accepts_proven_symbolic_length() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(3));

        match vector_init(Val::Symbolic(len), Val::Bits(B64::new(0b1010, 4)), &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values.len(), 3);
                assert!(values.iter().all(|value| *value == Val::Bits(B64::new(0b1010, 4))));
            }
            value => panic!("expected concrete vector, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn vector_init_rejects_unconstrained_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());

        let error = vector_init(Val::Symbolic(len), Val::Bits(B64::new(0b1010, 4)), &mut solver, SourceLoc::unknown())
            .expect_err("expected symbolic length");
        assert!(matches!(error, ExecError::SymbolicLength("vector_init", _)));
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in vector_init")]
    fn vector_init_panics_on_negative_proven_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(-1));

        let _ = vector_init(Val::Symbolic(len), Val::Bits(B64::new(0b1010, 4)), &mut solver, SourceLoc::unknown());
    }

    #[test]
    fn subrange_rejects_negative_proven_symbolic_bounds() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let high = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let low = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(high), smt_i128(-1));
        solver.assert_eq(Exp::Var(low), smt_i128(-4));

        let error = subrange_internal(
            Val::Bits(B64::new(0b1011_0010, 8)),
            Val::Symbolic(high),
            Val::Symbolic(low),
            &mut solver,
            SourceLoc::unknown(),
        )
        .expect_err("负索引必须返回越界错误");
        assert!(matches!(error, ExecError::Type(message, _) if message == "subrange 的长度或范围无效"));
    }

    #[test]
    fn subrange_accepts_proven_symbolic_bounds() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let high = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let low = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(high), smt_i128(7));
        solver.assert_eq(Exp::Var(low), smt_i128(4));

        let info = SourceLoc::unknown();
        let mut slice = subrange_internal(
            Val::Bits(B64::new(0b1011_0010, 8)),
            Val::Symbolic(high),
            Val::Symbolic(low),
            &mut solver,
            info,
        )?;
        sym_bits::concretize(&mut slice, &mut solver, info)?;
        assert_eq!(length_bits(&slice, &mut solver, info)?, 4);
        let mismatch = Exp::Neq(Box::new(smt_value(&slice, info)?), Box::new(bits64(0b1011, 4)));
        assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat);

        Ok(())
    }

    #[test]
    fn subrange_accepts_symbolic_bounds_with_proven_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let high = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let low = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Bvsub(Box::new(Exp::Var(high)), Box::new(Exp::Var(low))), smt_i128(7));

        assert!(matches!(
            subrange_internal(
                Val::Bits(B64::zeros(64)),
                Val::Symbolic(high),
                Val::Symbolic(low),
                &mut solver,
                SourceLoc::unknown(),
            ),
            Err(ExecError::RetryCondition(..))
        ));
        solver.assert(Exp::Bvsge(Box::new(Exp::Var(low)), Box::new(smt_i128(0))));
        solver.assert(Exp::Bvsle(Box::new(Exp::Var(low)), Box::new(Exp::Var(high))));
        solver.assert(Exp::Bvslt(Box::new(Exp::Var(high)), Box::new(smt_i128(64))));

        let info = SourceLoc::unknown();
        let symbolic = solver.declare_bitvector(64, info);
        let args = (Val::Symbolic(high), Val::Symbolic(low));
        let slice = subrange_internal(Val::Symbolic(symbolic), args.0.clone(), args.1.clone(), &mut solver, info)?;
        assert_eq!(length_bits(&slice, &mut solver, info)?, 8);

        let mut slice = subrange_internal(Val::Bits(B64::zeros(64)), args.0, args.1, &mut solver, info)?;
        sym_bits::concretize(&mut slice, &mut solver, info)?;
        assert_eq!(length_bits(&slice, &mut solver, info)?, 8);
        let mismatch = Exp::Neq(Box::new(smt_value(&slice, info)?), Box::new(smt_zeros(8)));
        assert_eq!(solver.check_sat_with(&mismatch, info), SmtResult::Unsat);

        Ok(())
    }

    /// 页表 walker 的 level 同时决定两个端点。残余路径条件使单个端点只能得到 Bounded，
    /// 但它们的差仍精确为 8，因此切片长度可在延后区域中结构化具体化为 9。端点的保守
    /// 联集含有超出 27 位来源的值，故边界检查必须登记为出口义务，不能退回强制查询。
    #[test]
    fn subrange_uses_correlated_bounded_endpoints_in_deferred_region() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut config = Config::new();
        config.solver_options.finite_domain_enumeration = true;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let level = solver.declare_bitvector(8, info);
        solver.assert(
            [2, 3, 4]
                .into_iter()
                .map(|value| Exp::Eq(Box::new(Exp::Var(level)), Box::new(Exp::Bits64(B64::new(value, 8)))))
                .reduce(|lhs, rhs| Exp::Or(Box::new(lhs), Box::new(rhs)))
                .unwrap(),
        );
        let level = solver.define_const(Exp::ZeroExtend(120, Box::new(Exp::Var(level))), info);
        let size = solver.define_const(smt_i128(9), info);
        let next = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(level)), Box::new(smt_i128(1))), info);
        let high = solver.define_const(
            Exp::Bvsub(Box::new(Exp::Bvmul(Box::new(Exp::Var(next)), Box::new(Exp::Var(size)))), Box::new(smt_i128(1))),
            info,
        );
        let low = solver.define_const(Exp::Bvmul(Box::new(Exp::Var(level)), Box::new(Exp::Var(size))), info);
        let unrelated = solver.declare_bitvector(128, info);
        solver.assert(Exp::Bvuge(Box::new(Exp::Var(unrelated)), Box::new(smt_i128(7))));
        let bits = solver.declare_bitvector(27, info);
        assert!(matches!(solver.finite_domain(high), FiniteDomain::Bounded(values) if values.len() == 3));
        assert!(matches!(solver.finite_domain(low), FiniteDomain::Bounded(values) if values.len() == 3));
        let width = solver.define_const(subrange_width(high, low), info);
        assert!(matches!(solver.finite_domain(width), FiniteDomain::Bounded(values) if values == vec![smt_i128(9)]));

        crate::smt::reset_test_mandatory_query_count();
        let transaction = solver.start_transaction();
        let result = solver.with_deferred_region_queries(|solver| {
            let slice = subrange_internal(Val::Symbolic(bits), Val::Symbolic(high), Val::Symbolic(low), solver, info)?;
            assert_eq!(length_bits(&slice, solver, info)?, 9);
            Ok(())
        });
        solver.rollback_transaction(transaction);
        result?;
        assert_eq!(
            crate::smt::test_mandatory_query_count(),
            0,
            "相关端点的有限域长度推导及保守边界检查不得在延后区域请求模型"
        );
        Ok(())
    }

    #[test]
    fn integer_equality_matches_concretized_bitvector_representation() -> Result<(), ExecError> {
        use crate::bitvector::b129::B129;
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&context);
        for (width, values) in [
            (64, vec![i128::from(i64::MIN), -1, 0, 1, 2, 4, 8, i128::from(i64::MAX)]),
            (128, vec![i128::MIN, -1, 0, 1, i128::MAX]),
        ] {
            for value in values {
                let bits = Val::Bits(B129::get_slice_int(width, value, 0));
                let integer = if width == 64 { Val::I64(value as i64) } else { Val::I128(value) };
                assert_eq!(op_eq(bits.clone(), integer.clone(), &mut solver, SourceLoc::unknown())?, Val::Bool(true));
                assert_eq!(op_eq(integer.clone(), bits.clone(), &mut solver, SourceLoc::unknown())?, Val::Bool(true));
                assert_eq!(op_neq(bits.clone(), integer, &mut solver, SourceLoc::unknown())?, Val::Bool(false));
                let other = if width == 64 {
                    Val::I64((value as i64).wrapping_add(1))
                } else {
                    Val::I128(value.wrapping_add(1))
                };
                assert_eq!(op_eq(bits, other, &mut solver, SourceLoc::unknown())?, Val::Bool(false));
            }
        }
        assert_eq!(
            op_eq(Val::Bits(B129::new(1, 32)), Val::I64(1), &mut solver, SourceLoc::unknown())?,
            Val::Bool(false)
        );
        Ok(())
    }

    #[test]
    fn i64_to_i128_accepts_bits_as_signed_i64() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        assert_eq!(i64_to_i128(Val::Bits(B64::new(u64::MAX, 64)), &mut solver, SourceLoc::unknown())?, Val::I128(-1));

        Ok(())
    }

    #[test]
    fn get_slice_int_carries_multiple_widths_and_signed_data() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let wide = solver.declare_const(Ty::Bool, info);
        let len = solver
            .define_const(Exp::Ite(Box::new(Exp::Var(wide)), Box::new(smt_i128(129)), Box::new(smt_i128(4))), info);
        let actual = get_slice_int_internal(Val::Symbolic(len), Val::I128(-39), Val::I128(2), &mut solver, info)?;
        assert!(matches!(actual, Val::SymBits { cap: 129, .. }));
        for (condition, width) in [(Exp::Var(wide), 129), (Exp::Not(Box::new(Exp::Var(wide))), 4)] {
            let transaction = solver.start_transaction();
            solver.assert(condition);
            let mut value = actual.clone();
            sym_bits::concretize(&mut value, &mut solver, info)?;
            let expected = get_slice_int_internal(Val::I128(width), Val::I128(-39), Val::I128(2), &mut solver, info)?;
            assert_eq!(
                solver.check_sat_with(
                    &Exp::Neq(Box::new(smt_value(&value, info)?), Box::new(smt_value(&expected, info)?)),
                    info
                ),
                SmtResult::Unsat
            );
            solver.rollback_transaction(transaction);
        }
        Ok(())
    }

    #[test]
    fn get_slice_int_accepts_proven_symbolic_length() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(8));

        match get_slice_int_internal(
            Val::Symbolic(len),
            Val::I128(0x1234),
            Val::I128(0),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x34, 8)),
            value => panic!("expected concrete get_slice_int result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in get_slice_int")]
    fn get_slice_int_panics_on_negative_proven_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(-1));

        let _ = get_slice_int_internal(
            Val::Symbolic(len),
            Val::I128(0x1234),
            Val::I128(0),
            &mut solver,
            SourceLoc::unknown(),
        );
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in get_slice_int")]
    fn get_slice_int_panics_on_negative_concrete_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let _ =
            get_slice_int_internal(Val::I128(-1), Val::I128(0x1234), Val::I128(0), &mut solver, SourceLoc::unknown());
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in expect_concrete_len test")]
    fn expect_concrete_len_panics_on_negative_proven_symbolic_value() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let value = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(value), smt_i128(-1));

        let _ =
            expect_concrete_len(Val::Symbolic(value), "expect_concrete_len test", &mut solver, SourceLoc::unknown());
    }

    // long5 的报错形态：36 位符号值与 27 位全零常量相与（Sv48 的 vpn 对 Sv39 宽度的掩码）。
    #[test]
    fn and_bits_rejects_symbolic_and_constant_width_mismatch() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vpn = solver.declare_const(Ty::BitVec(36), SourceLoc::unknown());
        let result = and_bits(Val::Symbolic(vpn), Val::Bits(B64::zeros(27)), &mut solver, SourceLoc::unknown());
        match result {
            Err(ExecError::Type(message, _)) => assert_eq!(message, "and_bits 的长度或范围无效"),
            other => panic!("位宽不一致应返回类型错误：{other:?}"),
        }
    }

    #[test]
    fn and_bits_accepts_matching_widths() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vpn = solver.declare_const(Ty::BitVec(36), SourceLoc::unknown());
        let mask = solver.declare_const(Ty::BitVec(36), SourceLoc::unknown());
        and_bits(Val::Symbolic(vpn), Val::Symbolic(mask), &mut solver, SourceLoc::unknown())?;
        and_bits(Val::Symbolic(vpn), Val::Bits(B64::zeros(36)), &mut solver, SourceLoc::unknown())?;
        Ok(())
    }

    // 翻译入口的兜底检查：绕过原语直接构造不一致的表达式也在交给 Z3 前 panic。
    #[test]
    #[should_panic(expected = "位向量操作数位宽不一致：bvand 的左操作数位宽 Some(36)，右操作数位宽 Some(27)")]
    fn translation_panics_on_bvand_width_mismatch() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vpn = solver.declare_const(Ty::BitVec(36), SourceLoc::unknown());
        solver.assert(Exp::Eq(
            Box::new(Exp::Bvand(Box::new(Exp::Var(vpn)), Box::new(smt_zeros(27)))),
            Box::new(smt_zeros(36)),
        ));
    }

    #[test]
    fn extension_accepts_proven_symbolic_length() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(16));

        match zero_extend(Val::Bits(B64::new(0x12, 8)), Val::Symbolic(len), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x12, 16)),
            value => panic!("expected concrete zero_extend result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn extension_accepts_proven_symbolic_length_from_fallback_candidate() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B129>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(65));

        match zero_extend(Val::Bits(B129::new(0x12, 8)), Val::Symbolic(len), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B129::new(0x12, 65)),
            value => panic!("expected concrete zero_extend result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    #[should_panic(expected = "nat invariant violated in extension")]
    fn extension_panics_on_negative_proven_symbolic_length() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let len = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        solver.assert_eq(Exp::Var(len), smt_i128(-1));

        let _ = zero_extend(Val::Bits(B64::new(0x12, 8)), Val::Symbolic(len), &mut solver, SourceLoc::unknown());
    }

    #[test]
    fn isla_brev8_reverses_bits_inside_each_byte() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        match isla_brev8(Val::Bits(B64::new(0x8012, 16)), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x0148, 16)),
            value => panic!("expected concrete brev8 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_rev8_reverses_byte_order() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        match isla_rev8(Val::Bits(B64::new(0x1234, 16)), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x3412, 16)),
            value => panic!("expected concrete rev8 result, got {:?}", value),
        }

        match isla_rev8(Val::Bits(B64::new(0x1122_3344_5566_7788, 64)), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x8877_6655_4433_2211, 64)),
            value => panic!("expected concrete rev8 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_rev8_symbolic_path_preserves_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());

        match isla_rev8(Val::Symbolic(bits), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(64)),
            value => panic!("expected symbolic rev8 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_vector_rev8_maps_each_element() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let input = Val::Vector(vec![Val::Bits(B64::new(0x1122_3344, 32)), Val::Bits(B64::new(0xaabb_ccdd, 32))]);

        match isla_vector_rev8(input, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values[0], Val::Bits(B64::new(0x4433_2211, 32)));
                assert_eq!(values[1], Val::Bits(B64::new(0xddcc_bbaa, 32)));
            }
            value => panic!("expected vector rev8 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn count_ones_symbolic_narrowing_proves_bounds_without_wide_carries() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut cfg = Config::new();
        // 窄化只需确认计数范围；不应为不可达的高位进位消耗长时求解。
        cfg.set_param_value("timeout", "1000");
        let ctx = Context::new(cfg);
        for width in [32, 64] {
            let mut solver = Solver::<B129>::new_seeded(&ctx, 0);
            let enum_id = solver.get_enum(crate::ir::Name::from_u32(2000 + width), 5);
            let mode = solver.declare_const(Ty::Enum(enum_id), SourceLoc::unknown());
            solver.assert(
                [0, 2, 4]
                    .into_iter()
                    .map(|member| {
                        Exp::Eq(
                            Box::new(Exp::Var(mode)),
                            Box::new(Exp::Enum(crate::smt::EnumMember { enum_id, member })),
                        )
                    })
                    .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
                    .unwrap(),
            );
            let index = solver.declare_bitvector(5, SourceLoc::unknown());
            let mut selected = smt_zeros(i128::from(width));
            for register in 1..32 {
                let value = solver.declare_bitvector(width, SourceLoc::unknown());
                selected = Exp::Ite(
                    Box::new(Exp::Eq(Box::new(Exp::Var(index)), Box::new(smtlib::bits64(register, 5)))),
                    Box::new(Exp::Var(value)),
                    Box::new(selected),
                );
            }
            let input = solver.define_const(selected, SourceLoc::unknown());
            // 真实执行在计数前已有可满足性查询，须覆盖增量求解状态。
            assert!(solver
                .check_sat_with(
                    &Exp::Not(Box::new(Exp::Eq(Box::new(Exp::Var(index)), Box::new(smtlib::bits64(0, 5))))),
                    SourceLoc::unknown()
                )
                .is_sat()?);
            let count = isla_count_ones(Val::Symbolic(input), &mut solver, SourceLoc::unknown())?;
            i128_to_i64(count, &mut solver, SourceLoc::unknown())?;
        }
        Ok(())
    }

    #[test]
    fn i128_to_i64_keeps_previous_range_decisions() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        for finite in [false, true] {
            let mut config = Config::new();
            config.solver_options.finite_domain_enumeration = finite;
            let ctx = Context::new(config);
            for values in [
                vec![],
                vec![i64::MIN as i128, i64::MAX as i128],
                vec![8, i64::MAX as i128 + 1],
                vec![i64::MIN as i128 - 1],
                vec![i128::MAX, i128::MIN],
            ] {
                let mut solver = Solver::<B64>::new(&ctx);
                let sym = solver.declare_bitvector(128, info);
                if let Some(domain) = values
                    .iter()
                    .map(|value| Exp::Eq(Box::new(Exp::Var(sym)), Box::new(smt_i128(*value))))
                    .reduce(|a, b| Exp::Or(Box::new(a), Box::new(b)))
                {
                    solver.assert(domain);
                }
                // 当前输入是自由的 128 位声明，位宽本身不能排除溢出。
                // 原判定仅在精确有限域已证明全体可表示时省去守卫。
                let expected_guard =
                    !(finite && !values.is_empty() && values.iter().all(|v| i64::try_from(*v).is_ok()));
                let guard = integer_conversion_in_range(i128_to_i64::<B64>, &Val::Symbolic(sym), &mut solver, info)?;
                assert_eq!(guard.is_some(), expected_guard, "finite={finite}, values={values:?}");
                if let Some(guard) = guard {
                    let signed_roundtrip = Exp::SignExtend(64, Box::new(Exp::Extract(63, 0, Box::new(Exp::Var(sym)))));
                    assert_eq!(guard, Exp::Eq(Box::new(Exp::Var(sym)), Box::new(signed_roundtrip)));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn i128_to_i64_uses_known_arithmetic_domain_without_a_solver_check() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut config = Config::new();
        config.solver_options.finite_domain_enumeration = true;
        let context = Context::new(config);
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let level = solver.declare_bitvector(64, info);
        let sv_width = solver.declare_bitvector(64, info);
        for (symbol, values) in [(level, &[0, 1, 2, 3][..]), (sv_width, &[32, 39, 48, 57][..])] {
            solver.assert(
                values
                    .iter()
                    .map(|value| Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(smtlib::bits64(*value, 64))))
                    .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
                    .unwrap(),
            );
        }
        let level = solver.define_const(Exp::SignExtend(64, Box::new(Exp::Var(level))), info);
        let width = solver.define_const(Exp::SignExtend(64, Box::new(Exp::Var(sv_width))), info);
        let vpn_i_size = solver.define_const(
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(width)), Box::new(smt_i128(32)))),
                Box::new(smt_i128(9)),
                Box::new(smt_i128(10)),
            ),
            info,
        );
        let next_level = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(level)), Box::new(smt_i128(1))), info);
        let previous_level = solver.define_const(Exp::Bvsub(Box::new(Exp::Var(level)), Box::new(smt_i128(1))), info);
        let high = solver.define_const(
            Exp::Bvsub(
                Box::new(Exp::Bvmul(Box::new(Exp::Var(next_level)), Box::new(Exp::Var(vpn_i_size)))),
                Box::new(smt_i128(1)),
            ),
            info,
        );
        assert!(matches!(solver.finite_domain(previous_level), crate::smt::FiniteDomain::Known(_)));
        assert!(matches!(solver.finite_domain(high), crate::smt::FiniteDomain::Known(_)));
        let before = crate::smt::test_query_count();
        let Val::Symbolic(narrow) = i128_to_i64(Val::Symbolic(high), &mut solver, info)? else {
            panic!("符号 %i 窄化必须保持符号表示")
        };
        assert_eq!(crate::smt::test_query_count() - before, 0);
        assert!(matches!(solver.finite_domain(narrow), crate::smt::FiniteDomain::Known(_)));
        let Val::Symbolic(roundtrip) = i64_to_i128(Val::Symbolic(narrow), &mut solver, info)? else {
            panic!("符号 %i64 扩展必须保持符号表示")
        };
        assert!(matches!(solver.finite_domain(roundtrip), crate::smt::FiniteDomain::Known(_)));
        Ok(())
    }

    #[test]
    fn count_ones_preserves_values_and_power_of_two_boundaries() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for width in [1, 2, 3, 7, 8, 31, 32, 63, 64, 127, 128, 129, 256] {
            let mut solver = Solver::<B129>::new(&ctx);
            let input = solver.declare_bitvector(width, info);
            let count = isla_count_ones(Val::Symbolic(input), &mut solver, info)?;
            let Val::Symbolic(result) = count else { panic!("符号位计数必须返回符号整数") };
            assert_eq!(solver.length(result), Some(128));
            i128_to_i64(Val::Symbolic(result), &mut solver, info)?;
            for period in [0, 1, 2, width + 1] {
                let bits: Vec<bool> = (0..width).map(|bit| period != 0 && bit % period == 0).collect();
                let expected = bits.iter().filter(|bit| **bit).count() as i128;
                let input_matches = Exp::Eq(Box::new(Exp::Var(input)), Box::new(Exp::Bits(bits)));
                let wrong_count = Exp::Neq(Box::new(Exp::Var(result)), Box::new(smt_i128(expected)));
                assert_eq!(
                    solver.check_sat_with(&Exp::And(Box::new(input_matches), Box::new(wrong_count)), info),
                    SmtResult::Unsat
                );
            }
            if width <= 8 {
                // 独立的逐位整数求和，对小位宽证明全部输入等价。
                let mut reference = smt_i128(0);
                for bit in 0..width {
                    reference = Exp::Bvadd(
                        Box::new(reference),
                        Box::new(Exp::Ite(
                            Box::new(Exp::Eq(
                                Box::new(Exp::Extract(bit, bit, Box::new(Exp::Var(input)))),
                                Box::new(smtlib::bits64(1, 1)),
                            )),
                            Box::new(smt_i128(1)),
                            Box::new(smt_i128(0)),
                        )),
                    );
                }
                assert_eq!(
                    solver.check_sat_with(&Exp::Neq(Box::new(Exp::Var(result)), Box::new(reference)), info),
                    SmtResult::Unsat
                );
            }
        }
        Ok(())
    }

    #[test]
    fn isla_cpop_counts_full_register_or_low_word() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        match isla_count_ones(Val::Bits(B64::new(0xF0F1, 64)), &mut solver, SourceLoc::unknown())? {
            Val::I128(count) => assert_eq!(count, 9),
            value => panic!("expected concrete count_ones result, got {:?}", value),
        }

        match isla_cpop(Val::Bits(B64::new(0xF0F1, 64)), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(9, 64)),
            value => panic!("expected concrete cpop result, got {:?}", value),
        }

        match isla_cpopw(Val::Bits(B64::new(0xFFFF_FFFF_0000_F00F, 64)), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(8, 64)),
            value => panic!("expected concrete cpopw result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_cpop_symbolic_path_has_register_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let rs1 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());

        match isla_count_ones(Val::Symbolic(rs1), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(128)),
            value => panic!("expected symbolic count_ones result, got {:?}", value),
        }

        match isla_cpop(Val::Symbolic(rs1), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(64)),
            value => panic!("expected symbolic cpop result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn count_trailing_zeros_symbolic_counts_from_low_bits() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let bits = solver.declare_const(Ty::BitVec(4), SourceLoc::unknown());

        let result = count_trailing_zeros(Val::Symbolic(bits), &mut solver, SourceLoc::unknown())?;
        let Val::Symbolic(result) = result else {
            panic!("expected symbolic trailing-zero count, got {:?}", result);
        };

        solver.assert_eq(Exp::Var(bits), Exp::Bits64(B64::new(0b0010, 4)));
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(Exp::Var(result)), Box::new(smt_i128(1))), SourceLoc::unknown()),
            SmtResult::Unsat
        );

        Ok(())
    }

    #[test]
    fn isla_clmul_variants_extract_expected_product_bits() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        match isla_carryless_mul(
            Val::Bits(B64::new(0b1011, 8)),
            Val::Bits(B64::new(0b0110, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0b0011_1010, 16)),
            value => panic!("expected concrete carryless_mul result, got {:?}", value),
        }

        match isla_clmul(
            Val::Bits(B64::new(0b1011, 8)),
            Val::Bits(B64::new(0b0110, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0b0011_1010, 8)),
            value => panic!("expected concrete clmul result, got {:?}", value),
        }

        match isla_clmulh(
            Val::Bits(B64::new(0x80, 8)),
            Val::Bits(B64::new(0x80, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x40, 8)),
            value => panic!("expected concrete clmulh result, got {:?}", value),
        }

        match isla_clmulr(
            Val::Bits(B64::new(0x80, 8)),
            Val::Bits(B64::new(0x80, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x80, 8)),
            value => panic!("expected concrete clmulr result, got {:?}", value),
        }

        match isla_carryless_mulr(
            Val::Bits(B64::new(0x80, 8)),
            Val::Bits(B64::new(0x80, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x80, 8)),
            value => panic!("expected concrete carryless_mulr result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_carryless_mul_symbolic_paths_have_double_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let rs1 = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let rs2 = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());

        match isla_carryless_mul(Val::Symbolic(rs1), Val::Symbolic(rs2), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(product) => assert_eq!(solver.length(product), Some(16)),
            value => panic!("expected symbolic carryless_mul result, got {:?}", value),
        }

        match isla_carryless_mul(Val::Bits(B64::new(0b1000, 8)), Val::Symbolic(rs2), &mut solver, SourceLoc::unknown())?
        {
            Val::Symbolic(product) => assert_eq!(solver.length(product), Some(16)),
            value => panic!("expected mixed carryless_mul result, got {:?}", value),
        }

        match isla_carryless_mul(Val::Symbolic(rs1), Val::Bits(B64::new(0b1000, 8)), &mut solver, SourceLoc::unknown())?
        {
            Val::Symbolic(product) => assert_eq!(solver.length(product), Some(16)),
            value => panic!("expected mixed carryless_mul result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_xperm4_handles_concrete_operands() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let rs1 = Val::Bits(B64::new(0xFEDC_BA98_7654_3210, 64));
        let rs2 = Val::Bits(B64::new(0x0123_4567_89AB_CDEF, 64));

        match isla_xperm4(rs1, rs2, &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x0123_4567_89AB_CDEF, 64)),
            value => panic!("expected concrete xperm4 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_xperm8_handles_concrete_operands() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let rs1 = Val::Bits(B64::new(0x1122_3344_5566_7788, 64));
        let rs2 = Val::Bits(B64::new(0x0706_0504_0302_0100, 64));

        match isla_xperm8(rs1, rs2, &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0x1122_3344_5566_7788, 64)),
            value => panic!("expected concrete xperm8 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_xperm4_symbolic_path_has_input_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let rs2 = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());

        match isla_xperm4(
            Val::Bits(B64::new(0xFEDC_BA98_7654_3210, 64)),
            Val::Symbolic(rs2),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(64)),
            value => panic!("expected symbolic xperm4 result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_read_vreg_splits_concrete_registers() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let zero = Val::Bits(B64::zeros(64));
        let args = vec![
            Val::I128(4),
            Val::I128(16),
            Val::I128(0),
            Val::Bits(B64::new(0x1122_3344_5566_7788, 64)),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero,
        ];

        match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values[0], Val::Bits(B64::new(0x7788, 16)));
                assert_eq!(values[1], Val::Bits(B64::new(0x5566, 16)));
                assert_eq!(values[2], Val::Bits(B64::new(0x3344, 16)));
                assert_eq!(values[3], Val::Bits(B64::new(0x1122, 16)));
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_read_vreg_splits_symbolic_registers() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vreg = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let zero = Val::Bits(B64::zeros(64));
        let args = vec![
            Val::I128(8),
            Val::I128(8),
            Val::I128(0),
            Val::Symbolic(vreg),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero,
        ];

        match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values.len(), 8);
                for value in values {
                    match value {
                        Val::Symbolic(sym) => assert_eq!(solver.length(sym), Some(8)),
                        value => panic!("expected symbolic 8-bit element, got {:?}", value),
                    }
                }
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn read_vreg_deferred_keeps_count_width_and_register_data() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let count = solver.declare_const(Ty::BitVec(128), info);
        let wide = solver.declare_const(Ty::Bool, info);
        let sew = solver
            .define_const(Exp::Ite(Box::new(Exp::Var(wide)), Box::new(smt_i128(16)), Box::new(smt_i128(8))), info);
        let reg = solver.declare_bitvector(32, info);
        solver.assert(Exp::Bvule(Box::new(Exp::Var(count)), Box::new(smt_i128(3))));
        let mut args = vec![Val::Symbolic(count), Val::Symbolic(sew), Val::I128(0), Val::Symbolic(reg)];
        args.extend((1..8).map(|_| Val::Bits(B64::new(0x12345678, 32))));
        solver.start_transaction();
        let result = solver.with_deferred_region_queries(|solver| {
            let result = isla_read_vreg_internal(args, solver, info)?;
            assert!(matches!(solver.check_deferred_assertions(info), None | Some(SmtResult::Unsat)));
            Ok::<_, ExecError>(result)
        })?;
        solver.commit_transaction();
        for (wide_value, n, expected) in
            [(false, 0, vec![]), (false, 3, vec![0x44, 0x33, 0x22]), (true, 3, vec![0x3344, 0x1122, 0x5678])]
        {
            let arm = solver.start_transaction();
            solver.assert_eq(Exp::Var(reg), bits64(0x11223344, 32));
            solver.assert_eq(Exp::Var(wide), Exp::Bool(wide_value));
            solver.assert_eq(Exp::Var(count), smt_i128(n));
            assert_eq!(solver.check_sat(info), SmtResult::Sat);
            let width = if wide_value { 16 } else { 8 };
            let expected: Vec<_> = expected.into_iter().map(|v| Val::Bits(B64::new(v, width))).collect();
            assert_eq!(Model::new(&solver).get_val(&result)?, Val::Vector(expected.clone()));
            assert_eq!(length(result.clone(), &mut solver, info)?, Val::Symbolic(count));
            if n == 0 {
                assert!(matches!(
                    vector_access(result.clone(), Val::I128(0), &mut solver, info),
                    Err(ExecError::OutOfBounds("vector_access"))
                ));
            } else {
                let idx = solver.declare_const(Ty::BitVec(1), info);
                let lane = vector_access(result.clone(), Val::Symbolic(idx), &mut solver, info)?;
                let mut frame = LocalFrame::new(crate::ir::RETURN, &[], &crate::ir::Ty::Unit, None, &[]);
                let updated = vector_update(
                    vec![result.clone(), Val::Symbolic(idx), Val::Bits(B64::zeros(width))],
                    &mut solver,
                    &mut frame,
                    info,
                )?;
                for selected in 0..2 {
                    let branch = solver.start_transaction();
                    solver.assert_eq(Exp::Var(idx), bits64(selected, 1));
                    assert_eq!(solver.check_sat(info), SmtResult::Sat);
                    assert_eq!(Model::new(&solver).get_val(&lane)?, expected[selected as usize]);
                    let mut after = expected.clone();
                    after[selected as usize] = Val::Bits(B64::zeros(width));
                    assert_eq!(Model::new(&solver).get_val(&updated)?, Val::Vector(after));
                    solver.rollback_transaction(branch);
                }
            }
            solver.rollback_transaction(arm);
        }
        Ok(())
    }

    #[test]
    fn read_vreg_deferred_invalid_layout_has_an_exit_counterexample() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        for control in 0..3 {
            let mut solver = Solver::<B64>::new(&ctx);
            let invalid = solver.declare_const(Ty::Bool, info);
            let mut controls = vec![Val::I128(1), Val::I128(16), Val::I128(31)];
            let bad = [17, 9, 32][control];
            let good = concrete_i128_arg(&controls[control]).unwrap();
            controls[control] = Val::Symbolic(solver.define_const(
                Exp::Ite(Box::new(Exp::Var(invalid)), Box::new(smt_i128(bad)), Box::new(smt_i128(good))),
                info,
            ));
            controls.extend((0..8).map(|_| Val::Bits(B64::zeros(32))));
            let arm = solver.start_transaction();
            solver.with_deferred_region_queries(|solver| -> Result<(), ExecError> {
                isla_read_vreg_internal(controls, solver, info)?;
                assert_eq!(solver.check_deferred_assertions(info), Some(SmtResult::Sat));
                Ok(())
            })?;
            solver.rollback_transaction(arm);
        }
        Ok(())
    }

    #[test]
    fn isla_read_vreg_requires_unique_symbolic_num_elem() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let zero = Val::Bits(B64::zeros(64));
        let args = vec![
            Val::Symbolic(num_elem),
            Val::I128(32),
            Val::I128(0),
            Val::Bits(B64::new(0x1122_3344_5566_7788, 64)),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            zero,
        ];

        assert!(matches!(
            isla_read_vreg_internal(args.clone(), &mut solver, SourceLoc::unknown()),
            Err(ExecError::SymbolicLength("isla_read_vreg", _))
        ));
        solver.assert_eq(Exp::Var(num_elem), smt_i128(2));
        match isla_read_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values.len(), 2);
                assert_eq!(values[0], Val::Bits(B64::new(0x5566_7788, 32)));
                assert_eq!(values[1], Val::Bits(B64::new(0x1122_3344, 32)));
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_init_mask_builds_concrete_active_mask() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let args = vec![Val::I128(8), Val::I128(2), Val::I128(5), Val::I128(6), Val::Bits(B64::new(0b1111_0001, 8))];

        match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, B64::new(0b0011_0000, 8)),
            value => panic!("expected concrete mask bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_init_mask_builds_concrete_b129_high_mask() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B129>::new(&ctx);
        let vm = B129::zeros(128).set_slice(127, B129::BIT_ONE);
        let args = vec![Val::I128(128), Val::I128(127), Val::I128(127), Val::I128(128), Val::Bits(vm)];

        match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert_eq!(bits, vm),
            value => panic!("expected concrete mask bits, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_init_mask_builds_symbolic_mask_with_fixed_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let start = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let end = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let real_num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let args = vec![
            Val::I128(4),
            Val::Symbolic(start),
            Val::Symbolic(end),
            Val::Symbolic(real_num_elem),
            Val::Bits(B64::new(0b1111, 4)),
        ];

        match isla_init_mask_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(4)),
            value => panic!("expected symbolic mask, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn bool_to_bit_builds_one_bit_result() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        assert_eq!(bool_to_bit(Val::Bool(true), &mut solver, SourceLoc::unknown())?, Val::Bits(B64::BIT_ONE));
        assert_eq!(bool_to_bit(Val::Bool(false), &mut solver, SourceLoc::unknown())?, Val::Bits(B64::BIT_ZERO));

        let condition = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        match bool_to_bit(Val::Symbolic(condition), &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(1)),
            value => panic!("expected symbolic bit result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_fixed_rounding_incr_handles_concrete_modes() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let elem = Val::Bits(B64::new(0b10110, 5));

        assert_eq!(
            isla_fixed_rounding_incr_internal(
                vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b00, 2))],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::BIT_ONE)
        );
        assert_eq!(
            isla_fixed_rounding_incr_internal(
                vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b01, 2))],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::BIT_ONE)
        );
        assert_eq!(
            isla_fixed_rounding_incr_internal(
                vec![elem.clone(), Val::I128(2), Val::Bits(B64::new(0b10, 2))],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::BIT_ZERO)
        );
        assert_eq!(
            isla_fixed_rounding_incr_internal(
                vec![elem, Val::I128(2), Val::Bits(B64::new(0b11, 2))],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::BIT_ZERO)
        );

        Ok(())
    }

    #[test]
    fn isla_fixed_rounding_incr_builds_symbolic_bit() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let shift = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let mode = solver.declare_const(Ty::BitVec(2), SourceLoc::unknown());

        match isla_fixed_rounding_incr_internal(
            vec![Val::Bits(B64::new(0b10110, 5)), Val::Symbolic(shift), Val::Symbolic(mode)],
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(1)),
            value => panic!("expected symbolic rounding increment, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_select_int_selects_concrete_and_symbolic_values() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        assert_eq!(
            isla_select_int_internal(
                vec![Val::Bool(true), Val::I128(7), Val::I128(-3)],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::I128(7)
        );
        assert_eq!(
            isla_select_int_internal(
                vec![Val::Bool(false), Val::I128(7), Val::I128(-3)],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::I128(-3)
        );

        let condition = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        match isla_select_int_internal(
            vec![Val::Symbolic(condition), Val::I128(7), Val::I128(-3)],
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(128)),
            value => panic!("expected symbolic integer select result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_mask_from_low_bits_handles_concrete_fill_and_source() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let masked = isla_mask_from_low_bits_internal(
            vec![
                Val::I128(3),
                Val::Bits(B64::BIT_ZERO),
                Val::Bits(B64::BIT_ONE),
                Val::Bits(B64::new(0b10101, 8)),
                Val::Bits(B64::new(0, 5)),
            ],
            &mut solver,
            SourceLoc::unknown(),
        )?;
        assert_eq!(masked, Val::Bits(B64::new(0b11101, 5)));

        let unmasked = isla_mask_from_low_bits_internal(
            vec![
                Val::I128(3),
                Val::Bits(B64::BIT_ONE),
                Val::Bits(B64::BIT_ZERO),
                Val::Bits(B64::new(0b10101, 8)),
                Val::Bits(B64::new(0, 5)),
            ],
            &mut solver,
            SourceLoc::unknown(),
        )?;
        assert_eq!(unmasked, Val::Bits(B64::new(0, 5)));

        Ok(())
    }

    #[test]
    fn isla_mask_from_low_bits_requires_unique_len_without_template() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let vm = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());

        let args =
            vec![Val::Symbolic(num_elem), Val::Symbolic(vm), Val::Bits(B64::BIT_ONE), Val::Bits(B64::new(0b10101, 8))];
        assert!(matches!(
            isla_mask_from_low_bits_internal(args.clone(), &mut solver, SourceLoc::unknown()),
            Err(ExecError::SymbolicLength("isla_mask_from_low_bits", _))
        ));
        solver.assert_eq(Exp::Var(num_elem), smt_i128(3));
        match isla_mask_from_low_bits_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(3)),
            value => panic!("预期三位符号掩码，实际为 {value:?}"),
        }

        Ok(())
    }

    #[test]
    fn isla_mask_from_low_bits_builds_symbolic_width_preserving_mask() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let num_elem = solver.declare_const(Ty::BitVec(128), SourceLoc::unknown());
        let vm = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());

        match isla_mask_from_low_bits_internal(
            vec![
                Val::Symbolic(num_elem),
                Val::Symbolic(vm),
                Val::Bits(B64::BIT_ONE),
                Val::Bits(B64::new(0b10101, 8)),
                Val::Bits(B64::new(0, 5)),
            ],
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(mask) => assert_eq!(solver.length(mask), Some(5)),
            value => panic!("expected symbolic mask, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_vector_select_uses_mask_bits() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let args = vec![
            Val::Bits(B64::new(0b101, 3)),
            Val::Vector(vec![Val::Bits(B64::new(0x10, 8)), Val::Bits(B64::new(0x11, 8)), Val::Bits(B64::new(0x12, 8))]),
            Val::Vector(vec![Val::Bits(B64::new(0x20, 8)), Val::Bits(B64::new(0x21, 8)), Val::Bits(B64::new(0x22, 8))]),
        ];

        match isla_vector_select_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values[0], Val::Bits(B64::new(0x20, 8)));
                assert_eq!(values[1], Val::Bits(B64::new(0x11, 8)));
                assert_eq!(values[2], Val::Bits(B64::new(0x22, 8)));
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_vector_access_or_default_handles_concrete_bounds() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let values =
            Val::Vector(vec![Val::Bits(B64::new(0x10, 8)), Val::Bits(B64::new(0x11, 8)), Val::Bits(B64::new(0x12, 8))]);
        let default = Val::Bits(B64::new(0, 8));

        assert_eq!(
            isla_vector_access_or_default_internal(
                vec![Val::I128(3), values.clone(), Val::Bits(B64::new(1, 8)), default.clone()],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::new(0x11, 8))
        );
        assert_eq!(
            isla_vector_access_or_default_internal(
                vec![Val::I128(3), values, Val::Bits(B64::new(5, 8)), default.clone()],
                &mut solver,
                SourceLoc::unknown(),
            )?,
            default
        );

        Ok(())
    }

    #[test]
    fn isla_vector_access_or_default_builds_smt_array_select() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let index = solver.declare_const(Ty::BitVec(2), SourceLoc::unknown());
        let values =
            Val::Vector(vec![Val::Bits(B64::new(0x10, 8)), Val::Bits(B64::new(0x11, 8)), Val::Bits(B64::new(0x12, 8))]);
        let default = Val::Bits(B64::new(0, 8));

        let array_exp = vector_array_access_or_default_exp(
            3,
            &[bits64(0x10, 8), bits64(0x11, 8), bits64(0x12, 8)],
            &Val::Symbolic(index),
            8,
            &default,
            &mut solver,
            SourceLoc::unknown(),
        )?;
        let array_exp_debug = format!("{:?}", array_exp);
        assert!(array_exp_debug.contains("Select("));
        assert!(array_exp_debug.contains("Store("));

        match isla_vector_access_or_default_internal(
            vec![Val::I128(3), values, Val::Symbolic(index), default],
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(result) => {
                assert_eq!(solver.length(result), Some(8));
                assert_eq!(
                    solver.check_sat_with(
                        &Exp::And(
                            Box::new(Exp::Eq(Box::new(Exp::Var(index)), Box::new(bits64(1, 2)))),
                            Box::new(Exp::Neq(Box::new(Exp::Var(result)), Box::new(bits64(0x11, 8)))),
                        ),
                        SourceLoc::unknown(),
                    ),
                    SmtResult::Unsat
                );
                assert_eq!(
                    solver.check_sat_with(
                        &Exp::And(
                            Box::new(Exp::Eq(Box::new(Exp::Var(index)), Box::new(bits64(3, 2)))),
                            Box::new(Exp::Neq(Box::new(Exp::Var(result)), Box::new(bits64(0, 8)))),
                        ),
                        SourceLoc::unknown(),
                    ),
                    SmtResult::Unsat
                );
            }
            value => panic!("expected symbolic vector access result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_masktypei_result_merges_body_elements() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vs2 = Val::Vector(vec![
            Val::Bits(B64::new(0x10, 8)),
            Val::Bits(B64::new(0x11, 8)),
            Val::Bits(B64::new(0x12, 8)),
            Val::Bits(B64::new(0x13, 8)),
            Val::Bits(B64::new(0x14, 8)),
            Val::Bits(B64::new(0x15, 8)),
        ]);
        let vd = Val::Vector(vec![
            Val::Bits(B64::new(0x30, 8)),
            Val::Bits(B64::new(0x31, 8)),
            Val::Bits(B64::new(0x32, 8)),
            Val::Bits(B64::new(0x33, 8)),
            Val::Bits(B64::new(0x34, 8)),
            Val::Bits(B64::new(0x35, 8)),
        ]);
        let args = vec![
            Val::I128(6),
            Val::I128(1),
            Val::I128(4),
            Val::I128(5),
            Val::Bits(B64::new(0b010100, 6)),
            Val::Bits(B64::new(0xaa, 8)),
            vs2,
            vd,
        ];

        match isla_masktypei_result_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values[0], Val::Bits(B64::new(0x30, 8)));
                assert_eq!(values[1], Val::Bits(B64::new(0x11, 8)));
                assert_eq!(values[2], Val::Bits(B64::new(0xaa, 8)));
                assert_eq!(values[3], Val::Bits(B64::new(0x13, 8)));
                assert_eq!(values[4], Val::Bits(B64::new(0xaa, 8)));
                assert_eq!(values[5], Val::Bits(B64::new(0x35, 8)));
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_masktypev_result_merges_body_elements() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let vs1 = Val::Vector(vec![
            Val::Bits(B64::new(0x20, 8)),
            Val::Bits(B64::new(0x21, 8)),
            Val::Bits(B64::new(0x22, 8)),
            Val::Bits(B64::new(0x23, 8)),
            Val::Bits(B64::new(0x24, 8)),
            Val::Bits(B64::new(0x25, 8)),
        ]);
        let vs2 = Val::Vector(vec![
            Val::Bits(B64::new(0x10, 8)),
            Val::Bits(B64::new(0x11, 8)),
            Val::Bits(B64::new(0x12, 8)),
            Val::Bits(B64::new(0x13, 8)),
            Val::Bits(B64::new(0x14, 8)),
            Val::Bits(B64::new(0x15, 8)),
        ]);
        let vd = Val::Vector(vec![
            Val::Bits(B64::new(0x30, 8)),
            Val::Bits(B64::new(0x31, 8)),
            Val::Bits(B64::new(0x32, 8)),
            Val::Bits(B64::new(0x33, 8)),
            Val::Bits(B64::new(0x34, 8)),
            Val::Bits(B64::new(0x35, 8)),
        ]);
        let args = vec![
            Val::I128(6),
            Val::I128(1),
            Val::I128(4),
            Val::I128(5),
            Val::Bits(B64::new(0b010100, 6)),
            vs1,
            vs2,
            vd,
        ];

        match isla_masktypev_result_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(values) => {
                assert_eq!(values[0], Val::Bits(B64::new(0x30, 8)));
                assert_eq!(values[1], Val::Bits(B64::new(0x11, 8)));
                assert_eq!(values[2], Val::Bits(B64::new(0x22, 8)));
                assert_eq!(values[3], Val::Bits(B64::new(0x13, 8)));
                assert_eq!(values[4], Val::Bits(B64::new(0x24, 8)));
                assert_eq!(values[5], Val::Bits(B64::new(0x35, 8)));
            }
            value => panic!("expected vector result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_pack_vreg_packs_elements_little_endian_per_register() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let values = (0x11u64..=0x18).map(|value| Val::Bits(B64::new(value, 8))).collect::<Vec<_>>();
        let args = vec![Val::I128(8), Val::I128(32), Val::Vector(values)];

        match isla_pack_vreg_internal(args, &mut solver, SourceLoc::unknown())? {
            Val::Vector(registers) => {
                assert_eq!(registers[0], Val::Bits(B64::new(0x1413_1211, 32)));
                assert_eq!(registers[1], Val::Bits(B64::new(0x1817_1615, 32)));
                assert_eq!(registers[2], Val::Bits(B64::new(0, 32)));
            }
            value => panic!("expected packed register vector, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn isla_mux2_selects_bitvector_operand() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let false_value = Val::Bits(B64::new(0xaa, 8));
        let true_value = Val::Bits(B64::new(0x55, 8));

        assert_eq!(
            isla_mux2_internal(
                Val::Bits(B64::BIT_ZERO),
                false_value.clone(),
                true_value.clone(),
                &mut solver,
                SourceLoc::unknown(),
            )?,
            false_value
        );
        assert_eq!(
            isla_mux2_internal(
                Val::Bits(B64::BIT_ONE),
                Val::Bits(B64::new(0xaa, 8)),
                true_value,
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::Bits(B64::new(0x55, 8))
        );

        let selector = solver.declare_const(Ty::BitVec(1), SourceLoc::unknown());
        match isla_mux2_internal(
            Val::Symbolic(selector),
            Val::Bits(B64::new(0xaa, 8)),
            Val::Bits(B64::new(0x55, 8)),
            &mut solver,
            SourceLoc::unknown(),
        )? {
            Val::Symbolic(result) => assert_eq!(solver.length(result), Some(8)),
            value => panic!("expected symbolic mux result, got {:?}", value),
        }

        Ok(())
    }

    #[test]
    fn mixed_bits() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        let b1 = B64::new(0b11, 2);
        let p1 = BitsSegment::Concrete(b1);
        let v2 = solver.declare_const(Ty::BitVec(5), SourceLoc::unknown());
        let p2 = BitsSegment::Symbolic(v2);
        let p3 = BitsSegment::Concrete(B64::new(0b101, 3));
        let p4 = BitsSegment::Symbolic(solver.declare_const(Ty::BitVec(4), SourceLoc::unknown()));
        let val = Val::MixedBits(vec![p4, p3, p2, p1]);
        // Check basic flattening
        let _ = optimistic_assert(
            op_eq(val.clone(), Val::Bits(B64::new(0b0110_101_10011_11, 14)), &mut solver, SourceLoc::unknown())?,
            Val::String("mixed_bits 1".to_string()),
            &mut solver,
            SourceLoc::unknown(),
        )?;
        // Check that we can extract a concrete segment
        match op_slice(val.clone(), Val::I64(0), 2, &mut solver, SourceLoc::unknown())? {
            Val::Bits(bits) => assert!(bits == b1),
            _ => assert!(false),
        };
        // Check that we can extract a symbolic segment
        match op_slice(val.clone(), Val::I64(2), 5, &mut solver, SourceLoc::unknown())? {
            Val::Symbolic(v) => assert!(v == v2),
            _ => assert!(false),
        };
        let _ = pessimistic_assert(
            op_eq(
                op_slice(val.clone(), Val::I64(1), 5, &mut solver, SourceLoc::unknown())?,
                append(
                    Val::Bits(B64::new(1, 1)),
                    op_slice(Val::Symbolic(v2), Val::I64(0), 4, &mut solver, SourceLoc::unknown())?,
                    &mut solver,
                    SourceLoc::unknown(),
                )?,
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::String("mixed_bits 2".to_string()),
            &mut solver,
            SourceLoc::unknown(),
        );
        // vector_access
        match vector_access(val.clone(), Val::I128(1), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bit) => assert!(bit == B64::BIT_ONE),
            _ => assert!(false),
        };
        match vector_access(val.clone(), Val::I128(8), &mut solver, SourceLoc::unknown())? {
            Val::Bits(bit) => assert!(bit == B64::BIT_ZERO),
            _ => assert!(false),
        };
        let _ = pessimistic_assert(
            op_eq(
                vector_access(val.clone(), Val::I128(5), &mut solver, SourceLoc::unknown())?,
                op_slice(val, Val::I64(0), 1, &mut solver, SourceLoc::unknown())?,
                &mut solver,
                SourceLoc::unknown(),
            )?,
            Val::String("mixed bits 3".to_string()),
            &mut solver,
            SourceLoc::unknown(),
        );

        assert!(solver.check_sat(SourceLoc::unknown()) == SmtResult::Sat);
        Ok(())
    }

    #[test]
    fn append_keeps_concrete_segments_and_empty_slices() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(9), info);
        let low = B64::new(0x57, 7);
        let high = B64::new(0x2d, 6);
        let lhs = append(Val::Symbolic(sym), Val::Bits(low), &mut solver, info)?;
        let rhs = append(Val::Bits(high), Val::Symbolic(sym), &mut solver, info)?;
        assert_eq!(lhs, Val::MixedBits(vec![BitsSegment::Symbolic(sym), BitsSegment::Concrete(low)]));
        assert_eq!(rhs, Val::MixedBits(vec![BitsSegment::Concrete(high), BitsSegment::Symbolic(sym)]));
        assert_eq!(op_slice(lhs.clone(), Val::I64(0), 7, &mut solver, info)?, Val::Bits(low));
        assert_eq!(op_slice(rhs.clone(), Val::I64(9), 6, &mut solver, info)?, Val::Bits(high));
        assert_eq!(op_slice(lhs.clone(), Val::I64(16), 0, &mut solver, info)?, Val::Bits(B64::zeros(0)));
        assert_eq!(
            slice_internal(rhs.clone(), Val::I128(15), Val::I128(0), &mut solver, info)?,
            Val::Bits(B64::zeros(0))
        );
        assert_eq!(vector_access(lhs.clone(), Val::I128(0), &mut solver, info)?, Val::Bits(B64::BIT_ONE));

        let joined = append(rhs, Val::Bits(low), &mut solver, info)?;
        assert_eq!(op_slice(joined.clone(), Val::I64(0), 7, &mut solver, info)?, Val::Bits(low));
        assert_eq!(op_slice(joined.clone(), Val::I64(7), 9, &mut solver, info)?, Val::Symbolic(sym));
        assert_eq!(op_slice(joined.clone(), Val::I64(16), 6, &mut solver, info)?, Val::Bits(high));
        assert!(matches!(op_slice(joined.clone(), Val::I64(5), 13, &mut solver, info)?, Val::MixedBits(_)));
        assert_eq!(length_bits(&joined, &mut solver, info)?, 22);
        assert_eq!(append(joined.clone(), Val::Bits(B64::zeros(0)), &mut solver, info)?, joined);
        assert_eq!(append(Val::Bits(B64::zeros(0)), joined.clone(), &mut solver, info)?, joined);
        let rhs_mixed = append(Val::Symbolic(sym), Val::Bits(low), &mut solver, info)?;
        let combined = append(joined.clone(), rhs_mixed, &mut solver, info)?;
        assert_eq!(length_bits(&combined, &mut solver, info)?, 38);
        assert_eq!(op_slice(combined.clone(), Val::I64(0), 7, &mut solver, info)?, Val::Bits(low));
        assert_eq!(op_slice(combined.clone(), Val::I64(7), 9, &mut solver, info)?, Val::Symbolic(sym));
        assert_eq!(op_slice(combined.clone(), Val::I64(32), 6, &mut solver, info)?, Val::Bits(high));
        assert_eq!(op_slice(combined, Val::I64(0), 38, &mut solver, info)?.is_symbolic(), true);
        assert_eq!(append(Val::Symbolic(sym), Val::Bits(B64::zeros(0)), &mut solver, info)?.is_symbolic(), true);
        assert_eq!(append(Val::Bits(B64::zeros(0)), Val::Symbolic(sym), &mut solver, info)?.is_symbolic(), true);
        assert!(matches!(append(Val::Symbolic(sym), Val::Symbolic(sym), &mut solver, info)?, Val::Symbolic(_)));
        assert!(matches!(append(Val::Bits(high), Val::Bits(low), &mut solver, info)?, Val::Bits(_)));
        Ok(())
    }

    #[test]
    fn mixed_append_matches_concat_for_unknown_inputs() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(25), info);
        let opcode = B64::new(0x57, 7);
        let new = append(Val::Symbolic(sym), Val::Bits(opcode), &mut solver, info)?;
        let old = Exp::Concat(Box::new(Exp::Var(sym)), Box::new(smt_sbits(opcode)));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(smt_value(&new, info)?), Box::new(old)), info),
            SmtResult::Unsat
        );

        let new = append(Val::Bits(opcode), Val::Symbolic(sym), &mut solver, info)?;
        let old = Exp::Concat(Box::new(smt_sbits(opcode)), Box::new(Exp::Var(sym)));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(smt_value(&new, info)?), Box::new(old)), info),
            SmtResult::Unsat
        );

        let wide = solver.declare_const(Ty::BitVec(64), info);
        let new = append(Val::Symbolic(wide), Val::Bits(opcode), &mut solver, info)?;
        assert_eq!(length_bits(&new, &mut solver, info)?, 71);
        assert_eq!(op_slice(new.clone(), Val::I64(0), 7, &mut solver, info)?, Val::Bits(opcode));
        let old = Exp::Concat(Box::new(Exp::Var(wide)), Box::new(smt_sbits(opcode)));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(smt_value(&new, info)?), Box::new(old)), info),
            SmtResult::Unsat
        );
        {
            assert_eq!(solver.check_sat(info), SmtResult::Sat);
            let mut model = Model::new(&solver);
            let concrete = model.get_val(&new)?;
            assert!(concrete.is_concrete());
            assert!(matches!(concrete, Val::MixedBits(_)));
            assert!(matches!(model.get_fmtval(&new)?, crate::fmtval::FmtVal::Bits(_)));
        }
        let sym2 = solver.declare_const(Ty::BitVec(9), info);
        let left = append(Val::Symbolic(sym), Val::Bits(opcode), &mut solver, info)?;
        let right = append(Val::Bits(B64::new(5, 3)), Val::Symbolic(sym2), &mut solver, info)?;
        let combined = append(left, right, &mut solver, info)?;
        let expected = Exp::Concat(
            Box::new(Exp::Concat(Box::new(Exp::Var(sym)), Box::new(smt_sbits(opcode)))),
            Box::new(Exp::Concat(Box::new(smt_sbits(B64::new(5, 3))), Box::new(Exp::Var(sym2)))),
        );
        let expected_var = solver.define_const(expected.clone(), info);
        let equality = eq_anything(combined.clone(), Val::Symbolic(expected_var), &mut solver, info)?;
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(&Exp::Neq(Box::new(smt_value(&combined, info)?), Box::new(expected)), info),
            SmtResult::Unsat
        );
        assert_eq!(solver.check_sat_with(&Exp::Not(Box::new(smt_value(&equality, info)?)), info), SmtResult::Unsat);
        Ok(())
    }

    #[test]
    fn mixed_append_exceeds_concrete_host_width() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B129>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(128), info);
        let low = B129::new(0x57, 7);
        let mixed = append(Val::Symbolic(sym), Val::Bits(low), &mut solver, info)?;
        assert_eq!(length_bits(&mixed, &mut solver, info)?, 135);
        assert_eq!(op_slice(mixed.clone(), Val::I64(0), 7, &mut solver, info)?, Val::Bits(low));
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(
                &Exp::Neq(
                    Box::new(smt_value(&mixed, info)?),
                    Box::new(Exp::Concat(Box::new(Exp::Var(sym)), Box::new(smt_sbits(low))))
                ),
                info
            ),
            SmtResult::Unsat
        );
        Ok(())
    }

    #[test]
    fn mixed_append_dynamic_index_and_cross_segment_slices() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(9), info);
        let index = solver.declare_const(Ty::BitVec(128), info);
        solver.assert(Exp::Bvsge(Box::new(Exp::Var(index)), Box::new(smt_i128(0))));
        solver.assert(Exp::Bvsle(Box::new(Exp::Var(index)), Box::new(smt_i128(12))));
        let high = B64::new(0b101, 3);
        let low = B64::new(0x57, 7);
        let mixed =
            append(append(Val::Bits(high), Val::Symbolic(sym), &mut solver, info)?, Val::Bits(low), &mut solver, info)?;
        let old = solver.define_const(
            Exp::Concat(
                Box::new(Exp::Concat(Box::new(smt_sbits(high)), Box::new(Exp::Var(sym)))),
                Box::new(smt_sbits(low)),
            ),
            info,
        );
        for (from, length) in [(0, 19), (7, 9), (5, 8), (14, 5), (19, 0)] {
            let actual = op_slice(mixed.clone(), Val::I64(from), length, &mut solver, info)?;
            if length != 0 {
                let expected = op_slice(Val::Symbolic(old), Val::I64(from), length, &mut solver, info)?;
                assert_eq!(solver.check_sat(info), SmtResult::Sat);
                assert_eq!(
                    solver.check_sat_with(
                        &Exp::Neq(Box::new(smt_value(&actual, info)?), Box::new(smt_value(&expected, info)?)),
                        info,
                    ),
                    SmtResult::Unsat,
                    "slice from={} length={}",
                    from,
                    length
                );
            } else {
                assert_eq!(actual, Val::Bits(B64::zeros(0)));
            }
        }
        let mixed_dynamic = op_slice(mixed, Val::Symbolic(index), 7, &mut solver, info)?;
        let old_dynamic = op_slice(Val::Symbolic(old), Val::Symbolic(index), 7, &mut solver, info)?;
        assert_eq!(solver.check_sat(info), SmtResult::Sat);
        assert_eq!(
            solver.check_sat_with(
                &Exp::Neq(Box::new(smt_value(&mixed_dynamic, info)?), Box::new(smt_value(&old_dynamic, info)?)),
                info,
            ),
            SmtResult::Unsat
        );
        Ok(())
    }

    #[test]
    fn mixed_append_fixed_slices_match_symbolic_bounds() -> Result<(), ExecError> {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::BitVec(9), info);
        let mixed = append(Val::Symbolic(sym), Val::Bits(B64::new(0x57, 7)), &mut solver, info)?;
        let combined = replace_mixed_bits(mixed.clone(), &mut solver, info)?;
        for (from, length) in [(-1, 1), (17, 1), (15, 2), (1_i64 << 32, 1), (-(1_i64 << 32), 1)] {
            let actual = op_slice(mixed.clone(), Val::I64(from), length, &mut solver, info)?;
            let expected = op_slice(combined.clone(), Val::I64(from), length, &mut solver, info)?;
            assert_eq!(
                solver.check_sat_with(
                    &Exp::Neq(Box::new(smt_value(&actual, info)?), Box::new(smt_value(&expected, info)?)),
                    info
                ),
                SmtResult::Unsat
            );
        }
        for from in [-1, 17, 1_i64 << 32, -(1_i64 << 32)] {
            assert_eq!(op_slice(mixed.clone(), Val::I64(from), 0, &mut solver, info)?, Val::Bits(B64::zeros(0)));
        }
        for from in [-1, 1_i128 << 32] {
            assert_eq!(
                slice_internal(mixed.clone(), Val::I128(from), Val::I128(1), &mut solver, info)?,
                Val::Bits(B64::zeros(1))
            );
        }
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            slice_internal(mixed.clone(), Val::I128(0), Val::I128(-(1_i128 << 32)), &mut solver, info).unwrap()
        }))
        .is_err());
        for from in [-1, 17, 1_i128 << 32, -(1_i128 << 32)] {
            assert_eq!(
                slice_internal(mixed.clone(), Val::I128(from), Val::I128(0), &mut solver, info)?,
                Val::Bits(B64::zeros(0))
            );
        }
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            subrange_internal(mixed.clone(), Val::I128(2), Val::I128(3), &mut solver, info).unwrap()
        }))
        .is_err());
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            subrange_internal(mixed.clone(), Val::I128(1_i128 << 32), Val::I128(0), &mut solver, info).unwrap()
        }))
        .is_err());
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            sail_truncate_lsb(mixed.clone(), Val::I128(1_i128 << 32), &mut solver, info).unwrap()
        }))
        .is_err());
        assert_eq!(op_slice(mixed, Val::I64(16), 0, &mut solver, info)?, Val::Bits(B64::zeros(0)));
        Ok(())
    }
}

#[cfg(test)]
#[path = "primop/effects_tests.rs"]
mod effects_tests;

#[cfg(test)]
mod no_smt_stage1_tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{configure_tastic, path_smt_stats, reset_path_smt_stats, Config, Context, Tactic};

    #[test]
    fn no_smt_stage1_bool_skip_preserves_symbolic_expression() {
        configure_tastic(Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        let mut cfg = Config::new();
        cfg.solver_options.skip_bool_proofs = true;
        let context = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&context);
        let bit = solver.declare_const(smtlib::Ty::Bool, info);
        solver.assert(Exp::Var(bit));
        reset_path_smt_stats();
        let value = try_concretize_bool_exp(Exp::Var(bit), &mut solver, info).unwrap();
        assert!(matches!(value, Val::Symbolic(_)));
        assert_eq!(path_smt_stats().calls, 0);
        assert_eq!(
            solver.check_sat_with(&Exp::Not(Box::new(smt_value(&value, info).unwrap())), info),
            SmtResult::Unsat
        );
    }
}
