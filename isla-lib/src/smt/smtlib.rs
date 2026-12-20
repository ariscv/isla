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

//! This module defines a subset of the SMTLIB format we use to
//! interact with the SMT solver, which mostly corresponds to the
//! theory of quantifier-free bitvectors and arrays.

use ahash;

use std::collections::{HashMap, HashSet};
use std::ops::{Add, BitAnd, BitOr, BitXor, Deref, Shr, Sub};

use super::{EnumId, EnumMember, Sym};
use crate::bitvector::b64::B64;
use crate::bitvector::{ParsedBits, BV};
use crate::ir::Name;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    BitVec(u32),
    Enum(EnumId),
    Array(Box<Ty>, Box<Ty>),
    Float(u32, u32),
    RoundingMode,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPRoundingMode {
    RoundNearestTiesToEven,
    RoundNearestTiesToAway,
    RoundTowardPositive,
    RoundTowardNegative,
    RoundTowardZero,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPConstant {
    NaN,
    /// If negative is true, then -∞ rather than +∞, and similarly for the Zero constructor
    Inf {
        negative: bool,
    },
    Zero {
        negative: bool,
    },
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPUnary {
    Abs,
    Neg,
    IsNormal,
    IsSubnormal,
    IsZero,
    IsInfinite,
    IsNaN,
    IsNegative,
    IsPositive,
    /// Create a floating point number from a bitvector in IEEE 754-2008 interchange format
    FromIEEE(u32, u32),
    /// Convert a floating point number to its IEEE 754-2008 interchange format bitvector
    ToIEEE(u32, u32),
}

impl FPUnary {
    fn result_ty(self) -> Option<Ty> {
        use FPUnary::*;
        match self {
            FromIEEE(ebits, sbits) => Some(Ty::Float(ebits, sbits)),
            ToIEEE(ebits, sbits) => Some(Ty::BitVec(ebits + sbits)),
            IsNormal | IsSubnormal | IsZero | IsInfinite | IsNaN | IsNegative | IsPositive => Some(Ty::Bool),
            Abs | Neg => None,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPRoundingUnary {
    Sqrt,
    RoundToIntegral,
    Convert(u32, u32),
    FromSigned(u32, u32),
    FromUnsigned(u32, u32),
    ToSigned(u32),
    ToUnsigned(u32),
}

impl FPRoundingUnary {
    fn result_ty(self) -> Option<Ty> {
        use FPRoundingUnary::*;
        match self {
            Convert(ebits, sbits) | FromSigned(ebits, sbits) | FromUnsigned(ebits, sbits) => {
                Some(Ty::Float(ebits, sbits))
            }
            ToSigned(sz) | ToUnsigned(sz) => Some(Ty::BitVec(sz)),
            Sqrt | RoundToIntegral => None,
        }
    }
}

/// Note that SMTLIB is slightly inconsistent w.r.t. whether it uses
/// le or leq as a suffix for less than or equal to between bitvectors
/// and floating point. We follow SMTLIB exactly here.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPBinary {
    Rem,
    Min,
    Max,
    Leq,
    Lt,
    Geq,
    Gt,
    /// IEEE 754-2008 equality, which differs from regular SMTLIB equality
    Eq,
}

impl FPBinary {
    fn is_predicate(self) -> bool {
        use FPBinary::*;
        matches!(self, Leq | Lt | Geq | Gt | Eq)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FPRoundingBinary {
    Add,
    Sub,
    Mul,
    Div,
}

pub(crate) mod tree;

pub enum Exp<V> {
    Var(V),
    Bits(Vec<bool>),
    Bits64(B64),
    Enum(EnumMember),
    Bool(bool),
    Eq(Box<Exp<V>>, Box<Exp<V>>),
    Neq(Box<Exp<V>>, Box<Exp<V>>),
    And(Box<Exp<V>>, Box<Exp<V>>),
    Or(Box<Exp<V>>, Box<Exp<V>>),
    Not(Box<Exp<V>>),
    Bvnot(Box<Exp<V>>),
    Bvand(Box<Exp<V>>, Box<Exp<V>>),
    Bvor(Box<Exp<V>>, Box<Exp<V>>),
    Bvxor(Box<Exp<V>>, Box<Exp<V>>),
    Bvnand(Box<Exp<V>>, Box<Exp<V>>),
    Bvnor(Box<Exp<V>>, Box<Exp<V>>),
    Bvxnor(Box<Exp<V>>, Box<Exp<V>>),
    Bvneg(Box<Exp<V>>),
    Bvadd(Box<Exp<V>>, Box<Exp<V>>),
    Bvsub(Box<Exp<V>>, Box<Exp<V>>),
    Bvmul(Box<Exp<V>>, Box<Exp<V>>),
    Bvudiv(Box<Exp<V>>, Box<Exp<V>>),
    Bvsdiv(Box<Exp<V>>, Box<Exp<V>>),
    Bvurem(Box<Exp<V>>, Box<Exp<V>>),
    Bvsrem(Box<Exp<V>>, Box<Exp<V>>),
    Bvsmod(Box<Exp<V>>, Box<Exp<V>>),
    Bvult(Box<Exp<V>>, Box<Exp<V>>),
    Bvslt(Box<Exp<V>>, Box<Exp<V>>),
    Bvule(Box<Exp<V>>, Box<Exp<V>>),
    Bvsle(Box<Exp<V>>, Box<Exp<V>>),
    Bvuge(Box<Exp<V>>, Box<Exp<V>>),
    Bvsge(Box<Exp<V>>, Box<Exp<V>>),
    Bvugt(Box<Exp<V>>, Box<Exp<V>>),
    Bvsgt(Box<Exp<V>>, Box<Exp<V>>),
    Extract(u32, u32, Box<Exp<V>>),
    ZeroExtend(u32, Box<Exp<V>>),
    SignExtend(u32, Box<Exp<V>>),
    Bvshl(Box<Exp<V>>, Box<Exp<V>>),
    Bvlshr(Box<Exp<V>>, Box<Exp<V>>),
    Bvashr(Box<Exp<V>>, Box<Exp<V>>),
    Concat(Box<Exp<V>>, Box<Exp<V>>),
    Ite(Box<Exp<V>>, Box<Exp<V>>, Box<Exp<V>>),
    App(Sym, Vec<Exp<V>>),
    Select(Box<Exp<V>>, Box<Exp<V>>),
    Store(Box<Exp<V>>, Box<Exp<V>>, Box<Exp<V>>),
    Distinct(Vec<Exp<V>>),
    FPConstant(FPConstant, u32, u32),
    FPRoundingMode(FPRoundingMode),
    FPUnary(FPUnary, Box<Exp<V>>),
    FPRoundingUnary(FPRoundingUnary, Box<Exp<V>>, Box<Exp<V>>),
    FPBinary(FPBinary, Box<Exp<V>>, Box<Exp<V>>),
    FPRoundingBinary(FPRoundingBinary, Box<Exp<V>>, Box<Exp<V>>, Box<Exp<V>>),
    FPfma(Box<Exp<V>>, Box<Exp<V>>, Box<Exp<V>>, Box<Exp<V>>),
}

impl<V: std::fmt::Debug> std::fmt::Debug for Exp<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use tree::{debug_tree, expression_variants, DebugField};

        macro_rules! fields {
            ([] $($tag:literal $variant:ident ($($field:ident: $ty:ty),*) [$($child:ident),*] $(($list:ident))?;)*) => {
                debug_tree(self, f, |node, fields| match node {
                    $(Self::$variant($($field,)* $($child,)* $($list,)?) => {
                        $(fields.push(DebugField::Value($field));)*
                        $(fields.push(DebugField::Node($child.as_ref()));)*
                        $(fields.push(DebugField::List($list));)?
                        stringify!($variant)
                    })*
                })
            }
        }

        expression_variants!(fields [], V, Sym, EnumMember)
    }
}

#[cfg(test)]
mod debug_depth_tests {
    use super::Exp;

    #[test]
    fn rec94_core_debug() {
        let expr = (0..10_001).fold(Exp::<u32>::Bool(true), |node, _| Exp::Not(Box::new(node)));
        assert_eq!(format!("{expr:?}"), "Not(".repeat(10_001) + "Bool(true)" + &")".repeat(10_001));
    }

    #[test]
    #[allow(dead_code)]
    fn rec94_core_shallow_debug() {
        #[derive(Debug)]
        enum Derived {
            App(crate::smt::Sym, Vec<Derived>),
            Not(Box<Derived>),
            Var(u32),
            Bool(bool),
        }
        let symbol = crate::smt::Sym::from_u32(7);
        let derived = Derived::App(symbol, vec![Derived::Var(0x3a), Derived::Not(Box::new(Derived::Bool(true)))]);
        let expr = Exp::App(symbol, vec![Exp::Var(0x3au32), Exp::Not(Box::new(Exp::Bool(true)))]);
        assert_eq!(format!("{expr:?}"), format!("{derived:?}"));
        assert_eq!(format!("{expr:#?}"), format!("{derived:#?}"));
        assert_eq!(format!("{expr:04x?}"), format!("{derived:04x?}"));
    }
}

#[allow(clippy::needless_range_loop)]
pub fn bits64<V>(bits: u64, size: u32) -> Exp<V> {
    if size <= 64 {
        Exp::Bits64(B64::new(bits, size))
    } else {
        let size = size as usize;
        let mut bitvec = vec![false; size];
        for n in 0..size {
            if n < 64 && (bits >> n & 1) == 1 {
                bitvec[n] = true
            }
        }
        Exp::Bits(bitvec)
    }
}

pub fn smt_bits_from_str<V>(s: &str) -> Option<Exp<V>> {
    Some(match B64::from_str_long(s)? {
        ParsedBits::Short(bv) => bits64(bv.lower_u64(), bv.len()),
        ParsedBits::Long(bv) => Exp::Bits(bv),
    })
}

fn is_bits64<V>(exp: &Exp<V>) -> bool {
    matches!(exp, Exp::Bits64(_))
}

fn is_bits<V>(exp: &Exp<V>) -> bool {
    matches!(exp, Exp::Bits(_))
}

fn extract_bits64<V>(exp: &Exp<V>) -> B64 {
    match *exp {
        Exp::Bits64(bv) => bv,
        _ => unreachable!(),
    }
}

fn extract_bits<V>(mut exp: Exp<V>) -> Vec<bool> {
    match exp {
        Exp::Bits(ref mut bv) => std::mem::take(bv),
        _ => unreachable!(),
    }
}

fn extract_bool<V>(exp: &Exp<V>) -> Option<bool> {
    match exp {
        Exp::Bool(b) => Some(*b),
        _ => None,
    }
}

fn eval_extract<V>(hi: u32, lo: u32, exp: Box<Exp<V>>) -> Exp<V> {
    if is_bits64(&exp) {
        Exp::Bits64(extract_bits64(&exp).extract(hi, lo).unwrap())
    } else if is_bits(&exp) {
        let orig_vec = extract_bits(*exp);
        let len = (hi - lo) + 1;
        if len <= 64 {
            let mut bv = B64::zeros(len);
            for n in 0..len {
                if orig_vec[(n + lo) as usize] {
                    bv = bv.set_slice(n, B64::ones(1))
                }
            }
            Exp::Bits64(bv)
        } else {
            let mut vec = vec![false; len as usize];
            for n in 0..len {
                if orig_vec[(n + lo) as usize] {
                    vec[n as usize] = true
                }
            }
            Exp::Bits(vec)
        }
    } else {
        Exp::Extract(hi, lo, exp)
    }
}

fn eval_zero_extend<V>(len: u32, exp: Box<Exp<V>>) -> Exp<V> {
    if is_bits64(&exp) {
        let bv = extract_bits64(&exp);
        if bv.len() + len <= 64 {
            Exp::Bits64(bv.zero_extend(bv.len() + len))
        } else {
            let mut bits = bv.to_vec();
            bits.resize((bv.len() + len) as usize, false);
            Exp::Bits(bits)
        }
    } else if is_bits(&exp) {
        let mut bits = extract_bits(*exp).clone();
        bits.resize(bits.len() + len as usize, false);
        Exp::Bits(bits)
    } else {
        Exp::ZeroExtend(len, exp)
    }
}

fn eval_sign_extend<V>(len: u32, exp: Box<Exp<V>>) -> Exp<V> {
    if is_bits64(&exp) {
        let bv = extract_bits64(&exp);
        if bv.len() + len <= 64 {
            Exp::Bits64(bv.sign_extend(bv.len() + len))
        } else {
            let mut bits = bv.to_vec();
            bits.resize((bv.len() + len) as usize, *bits.last().unwrap_or(&false));
            Exp::Bits(bits)
        }
    } else if is_bits(&exp) {
        let mut bits = extract_bits(*exp).clone();
        bits.resize(bits.len() + len as usize, *bits.last().unwrap_or(&false));
        Exp::Bits(bits)
    } else {
        Exp::SignExtend(len, exp)
    }
}

fn bits_to_i128(bits: &[bool]) -> Option<i128> {
    let mut v: u128 = 0;
    let mut len = bits.len();
    if len > 128 {
        for i in 128..len {
            if bits[i] {
                return None;
            }
        }
        len = 128
    };
    for i in (0..len).rev() {
        v = (v << 1) + if bits[i] { 1 } else { 0 };
    }
    Some(v as i128)
}

fn eval_bvshl<V>(lhs: Box<Exp<V>>, rhs: Box<Exp<V>>) -> Exp<V> {
    let shift = match rhs.deref() {
        Exp::Bits64(bv) => bv.unsigned(),
        Exp::Bits(bits) => match bits_to_i128(bits) {
            None => return Exp::Bvshl(lhs, rhs),
            Some(v) => v,
        },
        _ => return Exp::Bvshl(lhs, rhs),
    };
    match lhs.deref() {
        Exp::Bits64(bv) => Exp::Bits64(bv.shiftl(shift)),
        Exp::Bits(bits) => {
            let shift = match usize::try_from(shift) {
                Ok(v) => v,
                Err(_) => return Exp::Bvshl(lhs, rhs),
            };
            let mut r = vec![false; bits.len()];
            for i in shift..bits.len() {
                r[i] = bits[i - shift];
            }
            Exp::Bits(r)
        }
        _ => Exp::Bvshl(lhs, rhs),
    }
}

fn opposite_literals<V: PartialEq>(a: &Exp<V>, b: &Exp<V>) -> bool {
    match (a, b) {
        (Exp::Var(x), Exp::Not(neg)) | (Exp::Not(neg), Exp::Var(x)) => matches!(&**neg, Exp::Var(y) if x == y),
        _ => false,
    }
}

impl<V: PartialEq> Exp<V> {
    pub fn eval(mut self) -> Self {
        use Exp::*;
        self.modify_when(
            |node| {
                !matches!(
                    node,
                    App(..)
                        | Select(..)
                        | Store(..)
                        | Distinct(..)
                        | FPUnary(..)
                        | FPBinary(..)
                        | FPRoundingUnary(..)
                        | FPRoundingBinary(..)
                        | FPfma(..)
                )
            },
            &mut |node| {
                let result = match node {
                    Bvnot(inner) => match inner.as_mut() {
                        Bits64(bv) => Bits64(!*bv),
                        Bits(bits) => Bits(std::mem::take(bits).into_iter().map(|bit| !bit).collect()),
                        _ => return,
                    },
                    And(lhs, rhs) => match (extract_bool(lhs), extract_bool(rhs)) {
                        (Some(false), _) | (_, Some(false)) => Bool(false),
                        (Some(true), _) => rhs.take(),
                        (_, Some(true)) => lhs.take(),
                        _ if opposite_literals(lhs, rhs) => Bool(false),
                        _ => return,
                    },
                    Or(lhs, rhs) => match (extract_bool(lhs), extract_bool(rhs)) {
                        (Some(true), _) | (_, Some(true)) => Bool(true),
                        (Some(false), _) => rhs.take(),
                        (_, Some(false)) => lhs.take(),
                        _ if opposite_literals(lhs, rhs) => Bool(true),
                        _ => return,
                    },
                    Not(inner) => match extract_bool(inner) {
                        Some(value) => Bool(!value),
                        None => return,
                    },
                    Bvand(lhs, rhs)
                    | Bvor(lhs, rhs)
                    | Bvxor(lhs, rhs)
                    | Bvadd(lhs, rhs)
                    | Bvsub(lhs, rhs)
                    | Bvlshr(lhs, rhs)
                        if is_bits64(lhs) && is_bits64(rhs) =>
                    {
                        match node {
                            Bvand(lhs, rhs) => Bits64(extract_bits64(lhs).bitand(extract_bits64(rhs))),
                            Bvor(lhs, rhs) => Bits64(extract_bits64(lhs).bitor(extract_bits64(rhs))),
                            Bvxor(lhs, rhs) => Bits64(extract_bits64(lhs).bitxor(extract_bits64(rhs))),
                            Bvadd(lhs, rhs) => Bits64(extract_bits64(lhs).add(extract_bits64(rhs))),
                            Bvsub(lhs, rhs) => Bits64(extract_bits64(lhs).sub(extract_bits64(rhs))),
                            Bvlshr(lhs, rhs) => Bits64(extract_bits64(lhs).shr(extract_bits64(rhs))),
                            _ => unreachable!(),
                        }
                    }
                    Bvand(lhs, rhs) | Bvor(lhs, rhs) => {
                        let zero = |arg: &Self| match arg {
                            Bits64(bits) => bits.is_zero(),
                            Bits(bits) => bits.iter().all(|b| !b),
                            _ => false,
                        };
                        let left = zero(lhs);
                        if !left && !zero(rhs) {
                            return;
                        }
                        match node {
                            Bvor(a, b) => {
                                if left {
                                    b.take()
                                } else {
                                    a.take()
                                }
                            }
                            Bvand(a, b) => match if left { a.as_ref() } else { b.as_ref() } {
                                Bits64(bits) => Bits64(B64::zeros(bits.len())),
                                Bits(bits) => bits64(0, bits.len() as u32),
                                _ => unreachable!(),
                            },
                            _ => unreachable!(),
                        }
                    }
                    Extract(hi, lo, value) => eval_extract(*hi, *lo, Box::new(value.take())),
                    ZeroExtend(n, value) => eval_zero_extend(*n, Box::new(value.take())),
                    SignExtend(n, value) => eval_sign_extend(*n, Box::new(value.take())),
                    Bvshl(a, b) => eval_bvshl(Box::new(a.take()), Box::new(b.take())),
                    Concat(a, b) if is_bits64(a) && is_bits64(b) => match extract_bits64(a).append(extract_bits64(b)) {
                        Some(bits) => Bits64(bits),
                        None => return,
                    },
                    Ite(guard, yes, no) => match extract_bool(guard) {
                        Some(true) => yes.take(),
                        Some(false) => no.take(),
                        None if yes == no => yes.take(),
                        None => return,
                    },
                    _ => return,
                };
                *node = result;
            },
        );
        self
    }

    /// 从左到右后序修改，每次回调都能看到已处理的子项。
    pub fn modify<F: FnMut(&mut Self)>(&mut self, f: &mut F) {
        self.modify_when(|_| true, f);
    }

    fn modify_when(&mut self, descend: impl Fn(&Self) -> bool, f: &mut impl FnMut(&mut Self)) {
        let mut pending = vec![(self as *mut Self, false)];
        while let Some((ptr, finished)) = pending.pop() {
            // 安全性：调用者独占整棵树。处理子树期间，祖先只在栈上等待。
            // 回调可以替换当前节点，此时工作栈中已没有指向其后代的指针。
            let node = unsafe { &mut *ptr };
            if finished || node.leaf() || !descend(node) {
                f(node);
            } else {
                pending.push((ptr, true));
                node.for_each_child_mut_rev(|child| pending.push((child, false)));
            }
        }
    }

    /// 先修改根，再按原有后序依次处理替换后的各棵子树。
    pub fn modify_top_down<F: FnMut(&mut Self)>(&mut self, f: &mut F) {
        f(self);
        let mut children = Vec::new();
        self.for_each_child_mut_rev(|child| children.push(child));
        for child in children.into_iter().rev() {
            child.modify(f);
        }
    }

    #[allow(clippy::type_complexity)]
    fn binary_commute_extract(
        mut self,
        lo: u32,
    ) -> Result<(fn(Box<Self>, Box<Self>) -> Self, Box<Self>, Box<Self>), Self> {
        use Exp::*;
        match &mut self {
            Bvand(lhs, rhs) => Ok((Bvand, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvor(lhs, rhs) => Ok((Bvor, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvxor(lhs, rhs) => Ok((Bvxor, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvnand(lhs, rhs) => Ok((Bvnand, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvnor(lhs, rhs) => Ok((Bvnor, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvxnor(lhs, rhs) => Ok((Bvxnor, Box::new(lhs.take()), Box::new(rhs.take()))),
            // 下推高位切片会丢掉低位产生的进位或借位。
            Bvadd(lhs, rhs) if lo == 0 => Ok((Bvadd, Box::new(lhs.take()), Box::new(rhs.take()))),
            Bvsub(lhs, rhs) if lo == 0 => Ok((Bvsub, Box::new(lhs.take()), Box::new(rhs.take()))),
            _ => Err(self),
        }
    }

    pub fn commute_extract(&mut self) {
        use Exp::*;
        if let Extract(hi, lo, exp) = self {
            match std::mem::replace(&mut **exp, Bool(false)).binary_commute_extract(*lo) {
                Ok((op, lhs, rhs)) => *self = op(Box::new(Extract(*hi, *lo, lhs)), Box::new(Extract(*hi, *lo, rhs))),
                Err(mut orig_exp) => {
                    std::mem::swap(&mut **exp, &mut orig_exp);
                }
            }
        }
    }
}

// 各变体的直接子项按逆序入栈，使弹栈次序与操作数次序一致。
macro_rules! visit_children_rev {
    ($node:expr, $visit:expr) => {{
        use Exp::*;
        match $node {
            Not(a) | Bvnot(a) | Bvneg(a) | Extract(_, _, a) | ZeroExtend(_, a) | SignExtend(_, a) | FPUnary(_, a) => {
                ($visit)(a)
            }
            Eq(a, b)
            | Neq(a, b)
            | And(a, b)
            | Or(a, b)
            | Bvand(a, b)
            | Bvor(a, b)
            | Bvxor(a, b)
            | Bvnand(a, b)
            | Bvnor(a, b)
            | Bvxnor(a, b)
            | Bvadd(a, b)
            | Bvsub(a, b)
            | Bvmul(a, b)
            | Bvudiv(a, b)
            | Bvsdiv(a, b)
            | Bvurem(a, b)
            | Bvsrem(a, b)
            | Bvsmod(a, b)
            | Bvult(a, b)
            | Bvslt(a, b)
            | Bvule(a, b)
            | Bvsle(a, b)
            | Bvuge(a, b)
            | Bvsge(a, b)
            | Bvugt(a, b)
            | Bvsgt(a, b)
            | Bvshl(a, b)
            | Bvlshr(a, b)
            | Bvashr(a, b)
            | Concat(a, b)
            | Select(a, b)
            | FPBinary(_, a, b)
            | FPRoundingUnary(_, a, b) => {
                ($visit)(b);
                ($visit)(a);
            }
            Ite(a, b, c) | Store(a, b, c) | FPRoundingBinary(_, a, b, c) => {
                ($visit)(c);
                ($visit)(b);
                ($visit)(a);
            }
            FPfma(a, b, c, d) => {
                ($visit)(d);
                ($visit)(c);
                ($visit)(b);
                ($visit)(a);
            }
            App(_, args) | Distinct(args) => args.into_iter().rev().for_each($visit),
            Var(_) | Bits(_) | Bits64(_) | Enum(_) | Bool(_) | FPConstant(..) | FPRoundingMode(_) => (),
        }
    }};
}
impl<V> Exp<V> {
    pub(crate) fn for_each_child_rev<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
        visit_children_rev!(self, &mut visit)
    }

    fn for_each_child_mut_rev<'a>(&'a mut self, mut visit: impl FnMut(&'a mut Self)) {
        visit_children_rev!(self, &mut visit)
    }

    pub fn subexpressions(&self) -> impl Iterator<Item = &Self> {
        let mut root = Some(self);
        let mut pending = Vec::new();
        std::iter::from_fn(move || {
            let node = root.take().or_else(|| pending.pop())?;
            node.for_each_child_rev(|child| pending.push(child));
            Some(node)
        })
    }

    pub(crate) fn is_floating_point_operation(&self) -> bool {
        use Exp::*;
        matches!(
            self,
            FPConstant(..)
                | FPRoundingMode(..)
                | FPUnary(..)
                | FPRoundingUnary(..)
                | FPBinary(..)
                | FPRoundingBinary(..)
                | FPfma(..)
        )
    }

    /// 子项结果依次放在同一结果栈的末尾，父节点可以直接取走这些值。
    pub(crate) fn try_fold<'a, T, E>(
        &'a self,
        finish: impl FnMut(&'a Self, std::vec::Drain<'_, T>) -> Result<T, E>,
    ) -> Result<T, E> {
        self.try_fold_resolving(|node| node, finish)
    }

    fn try_fold_resolving<'a, T, E>(
        &'a self,
        resolve: impl Fn(&'a Self) -> &'a Self,
        finish: impl FnMut(&'a Self, std::vec::Drain<'_, T>) -> Result<T, E>,
    ) -> Result<T, E> {
        tree::try_fold(self, resolve, |node, visit| node.for_each_child_rev(|child| visit.push(child)), finish)
    }

    pub fn map_var<'a, F, Err, V2>(&'a self, f: &mut F) -> Result<Exp<V2>, Err>
    where
        F: FnMut(&'a V) -> Result<Exp<V2>, Err>,
    {
        use crate::executor::stats::region_cost::{self, Category, Scope};
        let scope = Scope::enter(Category::Traverse);
        let _ = &scope;
        self.try_fold(|node, args| {
            region_cost::count(Category::Traverse, 1, 0);
            node.rebuild(args, f)
        })
    }

    fn rebuild<'a, V2, Err>(
        &'a self,
        mut args: impl Iterator<Item = Exp<V2>>,
        f: &mut impl FnMut(&'a V) -> Result<Exp<V2>, Err>,
    ) -> Result<Exp<V2>, Err> {
        use Exp::*;
        match self {
            Var(v) => f(v),
            Bits(bv) => Ok(Bits(bv.clone())),
            Bits64(bs) => Ok(Bits64(*bs)),
            Enum(mem) => Ok(Enum(*mem)),
            Bool(b) => Ok(Bool(*b)),
            Not(_) => Ok(Not(Box::new(args.next().unwrap()))),
            Bvnot(_) => Ok(Bvnot(Box::new(args.next().unwrap()))),
            Bvneg(_) => Ok(Bvneg(Box::new(args.next().unwrap()))),
            Extract(hi, lo, _) => Ok(Extract(*hi, *lo, Box::new(args.next().unwrap()))),
            ZeroExtend(n, _) => Ok(ZeroExtend(*n, Box::new(args.next().unwrap()))),
            SignExtend(n, _) => Ok(SignExtend(*n, Box::new(args.next().unwrap()))),
            Eq(_, _) => Ok(Eq(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Neq(_, _) => Ok(Neq(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            And(_, _) => Ok(And(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Or(_, _) => Ok(Or(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvand(_, _) => Ok(Bvand(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvor(_, _) => Ok(Bvor(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvxor(_, _) => Ok(Bvxor(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvnand(_, _) => Ok(Bvnand(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvnor(_, _) => Ok(Bvnor(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvxnor(_, _) => Ok(Bvxnor(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvadd(_, _) => Ok(Bvadd(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsub(_, _) => Ok(Bvsub(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvmul(_, _) => Ok(Bvmul(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvudiv(_, _) => Ok(Bvudiv(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsdiv(_, _) => Ok(Bvsdiv(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvurem(_, _) => Ok(Bvurem(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsrem(_, _) => Ok(Bvsrem(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsmod(_, _) => Ok(Bvsmod(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvult(_, _) => Ok(Bvult(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvslt(_, _) => Ok(Bvslt(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvule(_, _) => Ok(Bvule(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsle(_, _) => Ok(Bvsle(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvuge(_, _) => Ok(Bvuge(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsge(_, _) => Ok(Bvsge(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvugt(_, _) => Ok(Bvugt(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvsgt(_, _) => Ok(Bvsgt(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvshl(_, _) => Ok(Bvshl(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvlshr(_, _) => Ok(Bvlshr(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Bvashr(_, _) => Ok(Bvashr(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Concat(_, _) => Ok(Concat(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Ite(_, _, _) => {
                Ok(Ite(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()), Box::new(args.next().unwrap())))
            }
            App(name, _) => Ok(App(*name, args.collect())),
            Select(_, _) => Ok(Select(Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            Store(_, _, _) => Ok(Store(
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
            )),
            Distinct(_) => Ok(Distinct(args.collect())),
            FPConstant(c, sbits, ebits) => Ok(FPConstant(*c, *sbits, *ebits)),
            FPRoundingMode(rm) => Ok(FPRoundingMode(*rm)),
            FPUnary(op, _) => Ok(FPUnary(*op, Box::new(args.next().unwrap()))),
            FPRoundingUnary(op, _, _) => {
                Ok(FPRoundingUnary(*op, Box::new(args.next().unwrap()), Box::new(args.next().unwrap())))
            }
            FPBinary(op, _, _) => Ok(FPBinary(*op, Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))),
            FPRoundingBinary(op, _, _, _) => Ok(FPRoundingBinary(
                *op,
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
            )),
            FPfma(_, _, _, _) => Ok(FPfma(
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
                Box::new(args.next().unwrap()),
            )),
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static EXP_CLONES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<V: Clone> Clone for Exp<V> {
    fn clone(&self) -> Self {
        #[cfg(test)]
        EXP_CLONES.set(EXP_CLONES.get() + 1);
        self.try_fold(|node, args| node.rebuild(args, &mut |v| Ok::<_, std::convert::Infallible>(Exp::Var(v.clone()))))
            .unwrap()
    }
}

impl<V> Exp<V> {
    pub(crate) fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Bool(false))
    }

    fn leaf(&self) -> bool {
        use Exp::*;
        matches!(self, Var(..) | Bits(..) | Bits64(..) | Enum(..) | Bool(..) | FPConstant(..) | FPRoundingMode(..))
    }
}

impl<V> Drop for Exp<V> {
    fn drop(&mut self) {
        if self.leaf() {
            return;
        }
        let mut pending = Vec::new();
        let detach = |node: &mut Self, pending: &mut Vec<Self>| {
            let mut nested = false;
            node.for_each_child_rev(|child| nested |= !child.leaf());
            if nested {
                node.for_each_child_mut_rev(|child| pending.push(child.take()));
            }
        };
        detach(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            detach(&mut node, &mut pending);
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static EXP_EQUALITY_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<V: PartialEq> PartialEq for Exp<V> {
    fn eq(&self, other: &Self) -> bool {
        #[cfg(test)]
        EXP_EQUALITY_CHECKS.set(EXP_EQUALITY_CHECKS.get() + 1);
        use Exp::*;
        let mut left = self.subexpressions();
        let mut right = other.subexpressions();
        loop {
            let (a, b) = match (left.next(), right.next()) {
                (Some(a), Some(b)) => (a, b),
                (None, None) => return true,
                _ => return false,
            };
            let equal = match (a, b) {
                (Var(a0), Var(b0)) => a0 == b0,
                (Bits(a0), Bits(b0)) => a0 == b0,
                (Bits64(a0), Bits64(b0)) => a0 == b0,
                (Enum(a0), Enum(b0)) => a0 == b0,
                (Bool(a0), Bool(b0)) => a0 == b0,
                (Extract(a0, a1, _), Extract(b0, b1, _)) => a0 == b0 && a1 == b1,
                (ZeroExtend(a0, _), ZeroExtend(b0, _)) => a0 == b0,
                (SignExtend(a0, _), SignExtend(b0, _)) => a0 == b0,
                (App(a0, a1), App(b0, b1)) => a0 == b0 && a1.len() == b1.len(),
                (Distinct(a0), Distinct(b0)) => a0.len() == b0.len(),
                (FPConstant(a0, a1, a2), FPConstant(b0, b1, b2)) => a0 == b0 && a1 == b1 && a2 == b2,
                (FPRoundingMode(a0), FPRoundingMode(b0)) => a0 == b0,
                (FPUnary(a0, _), FPUnary(b0, _)) => a0 == b0,
                (FPRoundingUnary(a0, _, _), FPRoundingUnary(b0, _, _)) => a0 == b0,
                (FPBinary(a0, _, _), FPBinary(b0, _, _)) => a0 == b0,
                (FPRoundingBinary(a0, _, _, _), FPRoundingBinary(b0, _, _, _)) => a0 == b0,
                _ => std::mem::discriminant(a) == std::mem::discriminant(b),
            };
            if !equal {
                return false;
            }
        }
    }
}
impl Exp<Sym> {
    pub fn clone_expand(&self, defs: &HashMap<Sym, &Exp<Sym>>) -> Self {
        use crate::executor::stats::region_cost::{self, Category, Scope};
        let scope = Scope::enter(Category::Traverse);
        let _ = &scope;
        self.try_fold_resolving(
            |mut node| {
                region_cost::count(Category::Traverse, 1, 0);
                while let Exp::Var(sym) = node {
                    let Some(definition) = defs.get(sym) else { break };
                    region_cost::count(Category::Traverse, 1, 0);
                    node = definition;
                }
                node
            },
            |node, args| node.rebuild(args, &mut |v| Ok::<_, std::convert::Infallible>(Exp::Var(*v))),
        )
        .unwrap()
    }

    pub fn collect_variables(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        use crate::executor::stats::region_cost::{Category, Scope};
        let cost_scope = Scope::enter(Category::Traverse);
        let _ = &cost_scope;
        self.collect_variables_in_scope(vars);
    }

    pub(super) fn collect_variables_in_scope(&self, vars: &mut HashSet<Sym, ahash::RandomState>) {
        use crate::executor::stats::region_cost::{self, Category};
        for exp in self.subexpressions() {
            region_cost::count(Category::Traverse, 1, 0);
            if let Exp::Var(var) = exp {
                vars.insert(*var);
            }
        }
    }

    pub fn variables(&self) -> HashSet<Sym, ahash::RandomState> {
        let mut vars = HashSet::default();
        self.collect_variables(&mut vars);
        vars
    }

    pub fn subst_once_in_place(&mut self, substs: &mut HashMap<Sym, Option<Self>>) {
        let cost_scope =
            crate::executor::stats::region_cost::Scope::enter(crate::executor::stats::region_cost::Category::Traverse);
        let _ = &cost_scope;
        self.modify(&mut |node| {
            crate::executor::stats::region_cost::count(crate::executor::stats::region_cost::Category::Traverse, 1, 0);
            if let Exp::Var(v) = node {
                if let Some(slot) = substs.get_mut(v) {
                    *node = slot
                        .take()
                        .unwrap_or_else(|| panic!("Tried to substitute {:?} twice in subst_once_in_place", v));
                }
            }
        });
    }

    /// Infer the type of an already well-formed SMTLIB expression
    pub fn infer(&self, tcx: &HashMap<Sym, Ty>, ftcx: &HashMap<Sym, (Vec<Ty>, Ty)>) -> Option<Ty> {
        self.infer_with(&|symbol| tcx.get(&symbol).cloned(), &|symbol| ftcx.get(&symbol).map(|entry| entry.1.clone()))
    }

    pub(crate) fn infer_with(
        &self,
        constant: &impl Fn(Sym) -> Option<Ty>,
        function: &impl Fn(Sym) -> Option<Ty>,
    ) -> Option<Ty> {
        use Exp::*;
        enum Step<'a> {
            Extend(u32),
            Concat(&'a Exp<Sym>),
            Select,
        }
        let mut current = self;
        let mut pending = Vec::new();
        loop {
            let ty = match current {
                Var(v) => constant(*v),
                Bits(bv) => Some(Ty::BitVec(bv.len() as u32)),
                Bits64(bv) => Some(Ty::BitVec(bv.len())),
                Enum(e) => Some(Ty::Enum(e.enum_id)),
                Bool(_)
                | Not(_)
                | Eq(_, _)
                | Neq(_, _)
                | And(_, _)
                | Or(_, _)
                | Bvult(_, _)
                | Bvslt(_, _)
                | Bvule(_, _)
                | Bvsle(_, _)
                | Bvuge(_, _)
                | Bvsge(_, _)
                | Bvugt(_, _)
                | Bvsgt(_, _)
                | Distinct(_) => Some(Ty::Bool),
                Bvnot(exp) | Bvneg(exp) => {
                    current = exp;
                    continue;
                }
                Extract(i, j, _) => Some(Ty::BitVec((i - j) + 1)),
                ZeroExtend(ext, exp) | SignExtend(ext, exp) => {
                    pending.push(Step::Extend(*ext));
                    current = exp;
                    continue;
                }
                Bvand(lhs, _)
                | Bvor(lhs, _)
                | Bvxor(lhs, _)
                | Bvnand(lhs, _)
                | Bvnor(lhs, _)
                | Bvxnor(lhs, _)
                | Bvadd(lhs, _)
                | Bvsub(lhs, _)
                | Bvmul(lhs, _)
                | Bvudiv(lhs, _)
                | Bvsdiv(lhs, _)
                | Bvurem(lhs, _)
                | Bvsrem(lhs, _)
                | Bvsmod(lhs, _)
                | Bvshl(lhs, _)
                | Bvlshr(lhs, _)
                | Bvashr(lhs, _) => {
                    current = lhs;
                    continue;
                }
                Concat(lhs, rhs) => {
                    pending.push(Step::Concat(rhs));
                    current = lhs;
                    continue;
                }
                Ite(_, then_exp, _) => {
                    current = then_exp;
                    continue;
                }
                App(f, _) => function(*f),
                Select(array, _) => {
                    pending.push(Step::Select);
                    current = array;
                    continue;
                }
                Store(array, _, _) => {
                    current = array;
                    continue;
                }
                FPConstant(_, ebits, sbits) => Some(Ty::Float(*ebits, *sbits)),
                FPRoundingMode(_) => Some(Ty::RoundingMode),
                FPUnary(op, exp) => {
                    if let Some(ty) = op.result_ty() {
                        Some(ty)
                    } else {
                        {
                            current = exp;
                            continue;
                        }
                    }
                }
                FPRoundingUnary(op, _, exp) => {
                    if let Some(ty) = op.result_ty() {
                        Some(ty)
                    } else {
                        {
                            current = exp;
                            continue;
                        }
                    }
                }
                FPBinary(op, lhs, _) => {
                    if op.is_predicate() {
                        Some(Ty::Bool)
                    } else {
                        {
                            current = lhs;
                            continue;
                        }
                    }
                }
                FPRoundingBinary(_, _, lhs, _) => {
                    current = lhs;
                    continue;
                }
                FPfma(_, x, _, _) => {
                    current = x;
                    continue;
                }
            };
            let mut ty = ty?;
            loop {
                match pending.pop() {
                    None => return Some(ty),
                    Some(Step::Extend(extra)) => match ty {
                        Ty::BitVec(width) => ty = Ty::BitVec(width + extra),
                        _ => return None,
                    },
                    Some(Step::Concat(rhs)) => {
                        let Ty::BitVec(width) = ty else { return None };
                        pending.push(Step::Extend(width));
                        current = rhs;
                        break;
                    }
                    Some(Step::Select) => match ty {
                        Ty::Array(_, element) => ty = *element,
                        _ => return None,
                    },
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum Def {
    DeclareConst(Sym, Ty),
    DeclareFun(Sym, Vec<Ty>, Ty),
    DefineConst(Sym, Exp<Sym>),
    DefineEnum(Name, usize),
    Assert(Exp<Sym>),
}

#[cfg(test)]
mod tests {
    use super::Def::*;
    use super::Exp::*;
    use super::*;
    use crate::smt::{Config, Context, Solver, Unsat};
    use crate::source_loc::SourceLoc;

    #[test]
    fn commute_extract_preserves_add_sub_semantics() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let lhs = Box::new(Var(solver.declare_const(Ty::BitVec(16), loc)));
        let rhs = Box::new(Var(solver.declare_const(Ty::BitVec(16), loc)));

        for (op, hi, lo, expected_to_commute) in [
            (Bvadd as fn(_, _) -> _, 8, 1, false),
            (Bvsub, 8, 8, false),
            (Bvadd, 3, 0, true),
            (Bvsub, 3, 0, true),
            (Bvxor, 8, 1, true),
        ] {
            let original = Extract(hi, lo, Box::new(op(lhs.clone(), rhs.clone())));
            let mut rewritten = original.clone();
            rewritten.commute_extract();
            let different = Neq(Box::new(original.clone()), Box::new(rewritten.clone()));
            assert_eq!(solver.check_sat_with(&different, loc), Unsat, "切片下推改变了语义：{original:?}");

            let expected = if expected_to_commute {
                op(Box::new(Extract(hi, lo, lhs.clone())), Box::new(Extract(hi, lo, rhs.clone())))
            } else {
                original
            };
            assert_eq!(rewritten, expected);
        }
    }

    #[test]
    fn map_var_preserves_deep_ite_arms_and_variable_order() {
        const DEPTH: u32 = 10_001;
        let mut source = Bool(false);
        for i in (0..DEPTH).rev() {
            source = Ite(Box::new(Var(i)), Box::new(Bool(true)), Box::new(source));
        }
        let mut visits = 0;
        let mut mapped = source
            .map_var(&mut |v| {
                assert_eq!(*v, visits);
                visits += 1;
                Ok::<_, ()>(Var(u64::from(*v) + 1))
            })
            .unwrap();
        assert_eq!(visits, DEPTH);
        // 逐层拆开两棵树，独立验证每个操作数及映射结果。
        for i in 0..DEPTH {
            let Ite(condition, yes, no) = &mut source else { panic!("源表达式缺少选择节点") };
            assert_eq!((condition.take(), yes.take()), (Var(i), Bool(true)));
            source = no.take();
            let Ite(condition, yes, no) = &mut mapped else { panic!("映射结果缺少选择节点") };
            assert_eq!((condition.take(), yes.take()), (Var(u64::from(i) + 1), Bool(true)));
            mapped = no.take();
        }
        assert_eq!((source, mapped), (Bool(false), Bool(false)));
    }

    #[test]
    fn deep_definition_chain_expands_to_its_terminal_value() {
        let definitions: Vec<_> = (0..10_001).map(|i| (Sym::from_u32(i), Var(Sym::from_u32(i + 1)))).collect();
        let defs = definitions.iter().map(|(sym, exp)| (*sym, exp)).collect();
        assert_eq!(Var(Sym::from_u32(0)).clone_expand(&defs), Var(Sym::from_u32(10_001)));
    }

    #[test]
    fn map_var_stops_at_first_error_in_argument_order() {
        let expr = Distinct(vec![Var(3), App(Sym::from_u32(0), vec![Var(1), Var(4)]), Var(2)]);
        let mut seen = Vec::new();
        let result = expr.map_var(&mut |v| {
            seen.push(*v);
            if *v == 4 {
                Err(*v)
            } else {
                Ok(Var(*v))
            }
        });
        assert_eq!(result, Err(4));
        assert_eq!(seen, [3, 1, 4]);
    }

    #[test]
    fn deep_boolean_expressions_preserve_structure_and_value() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let config = Config::new();
        let ctx = Context::new(config);
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        for choice in [false, true] {
            let mut source = Var(symbol);
            for _ in 0..10_001 {
                source = if choice {
                    Ite(Box::new(Bool(true)), Box::new(source), Box::new(Bool(false)))
                } else {
                    Or(Box::new(source), Box::new(Bool(false)))
                };
            }
            let mut copy = source.clone();
            assert!(copy == source);
            let mut types = HashMap::new();
            types.insert(symbol, Ty::Bool);
            assert_eq!(copy.infer(&types, &HashMap::new()), Some(Ty::Bool));
            assert_eq!(copy.variables().len(), 1);
            let mut visited = 0;
            copy.modify(&mut |_| visited += 1);
            assert_eq!(visited, 1 + 10_001 * if choice { 3 } else { 2 });
            let mut visited_top = 0;
            copy.modify_top_down(&mut |_| visited_top += 1);
            assert_eq!(visited, visited_top);
            copy.subst_once_in_place(&mut HashMap::from([(symbol, Some(Bool(true)))]));
            assert!(copy != source);
            assert_eq!(copy.eval(), Bool(true));
            let different = Neq(Box::new(source), Box::new(Var(symbol)));
            assert_eq!(solver.check_sat_with(&different, SourceLoc::unknown()), Unsat);
        }
    }

    #[test]
    fn deep_infer_with_uses_constant_and_function_sorts() {
        const DEPTH: u32 = 10_001;
        let value = Sym::from_u32(0);
        let function = Sym::from_u32(1);
        let mut exp = App(function, Vec::new());
        for _ in 0..DEPTH {
            exp = Concat(Box::new(SignExtend(1, Box::new(exp))), Box::new(Var(value)));
        }
        assert_eq!(
            exp.infer_with(&|sym| (sym == value).then_some(Ty::BitVec(1)), &|sym| {
                (sym == function).then_some(Ty::BitVec(8))
            }),
            Some(Ty::BitVec(8 + 2 * DEPTH)),
        );
    }

    #[test]
    fn modify_top_down_visits_root_then_each_child_bottom_up() {
        let mut source = Not(Box::new(Not(Box::new(Var(2)))));
        let mut seen = Vec::new();
        source.modify_top_down(&mut |exp| match exp {
            Not(_) => seen.push(0),
            Var(n) => seen.push(*n),
            _ => unreachable!(),
        });
        assert_eq!(seen, [0, 2, 0]);
    }

    #[test]
    fn bits_to_i128_test() {
        assert_eq!(bits_to_i128(&extract_bits(bits64::<Sym>(123, 128))), Some(123));
    }

    fn exp_eval(syms: &[(Sym, Ty)], exp: Exp<Sym>) {
        let cfg = Config::new();
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);
        for (sym, ty) in syms {
            solver.add(DeclareConst(*sym, ty.clone()));
        }
        let post_eval = exp.clone().eval();
        assert_ne!(exp, post_eval);
        solver.add(Assert(Neq(Box::new(exp.clone()), Box::new(post_eval.clone()))));
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat, "Mismatch {:?} and {:?}", exp, post_eval);
    }

    fn exp_eval_unchanged(exp: Exp<Sym>) {
        assert_eq!(exp, exp.clone().eval());
    }

    #[test]
    fn exp_eval_equal_ite_arms_preserves_solver_semantics() {
        let guard = Sym::from_u32(0);
        let value = Sym::from_u32(1);
        exp_eval(&[(guard, Ty::Bool)], Ite(Box::new(Var(guard)), Box::new(Bool(true)), Box::new(Bool(true))));
        exp_eval(
            &[(guard, Ty::Bool), (value, Ty::BitVec(64))],
            Ite(Box::new(Var(guard)), Box::new(Var(value)), Box::new(Var(value))),
        );
        exp_eval_unchanged(Ite(Box::new(Var(guard)), Box::new(Bool(true)), Box::new(Bool(false))));
    }

    #[test]
    fn exp_eval_tests() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let v0 = Sym::from_u32(0);
        let v1 = Sym::from_u32(1);

        exp_eval(&[(v0, Ty::Bool)], And(Box::new(Var(v0)), Box::new(Not(Box::new(Var(v0))))));
        exp_eval_unchanged(And(Box::new(Var(v0)), Box::new(Not(Box::new(Var(v1))))));
        exp_eval(&[(v0, Ty::Bool)], Or(Box::new(Var(v0)), Box::new(Not(Box::new(Var(v0))))));
        exp_eval_unchanged(Or(Box::new(Var(v0)), Box::new(Not(Box::new(Var(v1))))));
        exp_eval(&[], Concat(Box::new(bits64(0x1234, 16)), Box::new(bits64(0x5678, 16))));
        exp_eval(&[(v0, Ty::BitVec(4))], Bvor(Box::new(bits64(0, 4)), Box::new(Var(v0))));
        exp_eval(&[(v0, Ty::BitVec(4))], Bvand(Box::new(bits64(0, 4)), Box::new(Var(v0))));
        exp_eval(&[(v0, Ty::BitVec(96))], Bvor(Box::new(bits64(0, 96)), Box::new(Var(v0))));
        exp_eval(&[(v0, Ty::BitVec(96))], Bvand(Box::new(bits64(0, 96)), Box::new(Var(v0))));
        exp_eval(&[(v0, Ty::BitVec(4))], Bvor(Box::new(Var(v0)), Box::new(bits64(0, 4))));
        exp_eval(&[(v0, Ty::BitVec(4))], Bvand(Box::new(Var(v0)), Box::new(bits64(0, 4))));
        exp_eval(&[(v0, Ty::BitVec(96))], Bvor(Box::new(Var(v0)), Box::new(bits64(0, 96))));
        exp_eval(&[(v0, Ty::BitVec(96))], Bvand(Box::new(Var(v0)), Box::new(bits64(0, 96))));

        exp_eval(&[], Exp::ZeroExtend(2, Box::new(bits64(123, 32))));
        exp_eval(&[], Exp::ZeroExtend(2, Box::new(bits64(123, 64))));
        exp_eval(&[], Exp::ZeroExtend(2, Box::new(Bits(vec![true; 65]))));
        exp_eval(&[], Exp::SignExtend(2, Box::new(bits64(123, 32))));
        exp_eval(&[], Exp::SignExtend(2, Box::new(bits64(123, 64))));
        {
            let mut bits = vec![true; 65];
            *(bits.last_mut().unwrap()) = false;
            exp_eval(&[], Exp::SignExtend(2, Box::new(Bits(bits))));
        }
        exp_eval(&[], Exp::SignExtend(2, Box::new(bits64(0x80000123, 32))));
        exp_eval(&[], Exp::SignExtend(2, Box::new(bits64(0x8000000000000123, 64))));
        {
            let mut bits = vec![true; 65];
            *(bits.first_mut().unwrap()) = false;
            exp_eval(&[], Exp::SignExtend(2, Box::new(Bits(bits))));
        }

        exp_eval(&[], Bvshl(Box::new(bits64(5, 64)), Box::new(bits64(3, 64))));
        {
            let mut shift = vec![false; 64];
            shift[0] = true;
            shift[2] = true;
            exp_eval(&[], Bvshl(Box::new(bits64(5, 64)), Box::new(Bits(shift))));
        }
        {
            let mut bits = vec![false; 65];
            bits[0] = true;
            exp_eval(&[], Bvshl(Box::new(Bits(bits)), Box::new(bits64(5, 65))));
        }

        exp_eval(&[], Bvshl(Box::new(bits64(0x8000000000000005, 64)), Box::new(bits64(3, 64))));
        {
            let mut shift = vec![false; 64];
            shift[0] = true;
            shift[2] = true;
            exp_eval(&[], Bvshl(Box::new(bits64(0x8000000000000005, 64)), Box::new(Bits(shift))));
        }
        {
            let mut bits = vec![false; 65];
            bits[0] = true;
            bits[64] = true;
            exp_eval(&[], Bvshl(Box::new(Bits(bits)), Box::new(bits64(5, 65))));
        }
    }
}
