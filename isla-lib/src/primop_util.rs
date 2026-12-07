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

//! This module implements utility functions used to construct
//! primitive operations, including converting IR values into SMT
//! equivalents.

use std::collections::{hash_map::Entry, HashMap, HashSet};

use crate::bitvector::b64::B64;
use crate::bitvector::BV;
use crate::error::ExecError;
use crate::ir::{Bindings, BitsSegment, Name, SharedState, Ty, Typedefs, UVal, Val};
use crate::register::RegisterBindings;
use crate::smt::smtlib::{self, bits64, Exp};
use crate::smt::{Solver, Sym};
use crate::source_loc::SourceLoc;

pub(crate) use overlay_vector::{materialize_overlays, prepare_register_event};
pub(crate) mod merge_terms;
pub(crate) mod overlay_vector;
use merge_terms::MergeTerms;

#[allow(clippy::needless_range_loop)]
pub fn smt_i128<V>(i: i128) -> Exp<V> {
    let mut bitvec = [false; 128];
    for n in 0..128 {
        if (i >> n & 1) == 1 {
            bitvec[n] = true
        }
    }
    Exp::Bits(bitvec.to_vec())
}

/// 将 128 位补码整数调整为位向量算术所需的宽度。
pub fn smt_int_to_bits<V>(value: Exp<V>, width: u32) -> Exp<V> {
    assert!(width > 0, "SMT 位向量宽度必须非零");
    if width > 128 {
        Exp::SignExtend(width - 128, Box::new(value))
    } else if width < 128 {
        Exp::Extract(width - 1, 0, Box::new(value))
    } else {
        value
    }
}

pub fn i128_from_bits(bitvec: &[bool]) -> i128 {
    let mut i = 0;
    for n in 0..128 {
        if bitvec[n] {
            i |= 1 << n
        }
    }
    i
}

pub fn smt_i64<V>(i: i64) -> Exp<V> {
    Exp::Bits64(B64::new(i as u64, 64))
}

pub fn smt_u8<V>(i: u8) -> Exp<V> {
    Exp::Bits64(B64::new(i as u64, 8))
}

pub fn smt_sbits<B: BV, V>(bv: B) -> Exp<V> {
    if let Ok(u) = bv.try_into() {
        bits64(u, bv.len())
    } else {
        Exp::Bits(bv.to_vec())
    }
}

/// Return the length of a concrete or symbolic bitvector, or return
/// [ExecError::Type] if the argument value is not a bitvector.
pub fn length_bits<B: BV>(bits: &Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<u32, ExecError> {
    match bits {
        Val::Bits(bits) => Ok(bits.len()),
        Val::SymBits { len, cap, .. } => crate::primop::sym_bits::concrete_length(*len, *cap, solver, info),
        Val::Symbolic(bits) => match solver.length(*bits) {
            Some(len) => Ok(len),
            None => Err(ExecError::Type(format!("length_bits (solver cannot determine length) {:?}", &bits), info)),
        },
        Val::MixedBits(segments) => segments_length(segments, solver, info),
        _ => Err(ExecError::Type(format!("length_bits {:?}", &bits), info)),
    }
}

// If the argument is a mixed bitvector, concatenate neighbouring concrete
// sections, and if the result is a single concrete bitvector then return
// it as a normal bitvector.
pub(crate) fn flatten_mixed_bits<B: BV>(value: Val<B>) -> Val<B> {
    match value {
        Val::MixedBits(mut segments) => {
            let mut new_segments: Vec<BitsSegment<B>> = vec![];
            match segments.drain(..).fold(None, |acc: Option<B>, segment| match (acc, segment) {
                (Some(bv), BitsSegment::Concrete(bv2)) => bv.append(bv2).or_else(|| {
                    new_segments.push(BitsSegment::Concrete(bv));
                    Some(bv2)
                }),
                (None, BitsSegment::Concrete(bv)) => Some(bv),
                (Some(bv), segment) => {
                    new_segments.push(BitsSegment::Concrete(bv));
                    new_segments.push(segment);
                    None
                }
                (None, segment) => {
                    new_segments.push(segment);
                    None
                }
            }) {
                None => Val::MixedBits(new_segments),
                Some(bv) => {
                    if new_segments.is_empty() {
                        Val::Bits(bv)
                    } else {
                        new_segments.push(BitsSegment::Concrete(bv));
                        Val::MixedBits(new_segments)
                    }
                }
            }
        }
        value => value,
    }
}

/// If a value is a mixed symbolic/concrete bitvector, replace it with a
/// symbolic value and a suitable constraint.
pub fn replace_mixed_bits<B: BV>(value: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Val<B>, ExecError> {
    let value = flatten_mixed_bits(value);
    match value {
        Val::MixedBits(segments) => {
            let smt_exp = segments
                .iter()
                .map(|segment| match segment {
                    BitsSegment::Symbolic(v) => Exp::Var(*v),
                    BitsSegment::Concrete(bs) => smt_sbits(*bs),
                })
                .fold(None, |acc, next_exp| match (next_exp, acc) {
                    (Exp::Bits64(bv2), Some(Exp::Bits64(bv1))) => Some(
                        bv1.append(bv2)
                            .map(Exp::Bits64)
                            .unwrap_or_else(|| Exp::Concat(Box::new(Exp::Bits64(bv1)), Box::new(Exp::Bits64(bv2)))),
                    ),
                    (next_exp, Some(exp)) => Some(Exp::Concat(Box::new(exp), Box::new(next_exp))),
                    (next_exp, None) => Some(next_exp),
                })
                .ok_or_else(|| ExecError::Type("empty MixedBits".to_string(), info))?;
            let sym = solver.define_bitvector(smt_exp, info);
            Ok(Val::Symbolic(sym))
        }
        _ => Ok(value),
    }
}

pub fn mixed_bits_to_smt<B: BV>(value: Val<B>, solver: &mut Solver<B>, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    match replace_mixed_bits(value, solver, info)? {
        Val::Symbolic(v) => Ok(Exp::Var(v)),
        Val::Bits(bv) => Ok(smt_sbits(bv)),
        _ => Err(ExecError::Type("mixed_bits_to_smt".to_string(), info)),
    }
}

pub fn segment_length<B: BV>(
    segment: &BitsSegment<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<u32, ExecError> {
    match segment {
        BitsSegment::Symbolic(v) => match solver.length(*v) {
            Some(len) => Ok(len),
            None => Err(ExecError::Type(format!("length (solver cannot determine length) {:?}", &v), info)),
        },
        BitsSegment::Concrete(bv) => Ok(bv.len()),
    }
}

pub fn segments_length<B: BV>(
    segments: &[BitsSegment<B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<u32, ExecError> {
    segments.iter().try_fold(0, |n, segment| Ok(n + segment_length(segment, solver, info)?))
}

/// Convert base values into SMT equivalents.
pub fn smt_value<B: BV>(v: &Val<B>, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    Ok(match v {
        Val::I128(n) => smt_i128(*n),
        Val::I64(n) => smt_i64(*n),
        Val::Bits(bv) => smt_sbits(*bv),
        Val::Bool(b) => Exp::Bool(*b),
        Val::Enum(e) => Exp::Enum(*e),
        Val::Symbolic(v) => Exp::Var(*v),
        Val::MixedBits(segments) => {
            let mut segments = segments.iter();
            let Some(first) = segments.next() else {
                return Err(ExecError::Type("smt_value empty MixedBits".to_string(), info));
            };
            let mut exp = match first {
                BitsSegment::Concrete(bv) => smt_sbits(*bv),
                BitsSegment::Symbolic(v) => Exp::Var(*v),
            };
            for segment in segments {
                let rhs = match segment {
                    BitsSegment::Concrete(bv) => smt_sbits(*bv),
                    BitsSegment::Symbolic(v) => Exp::Var(*v),
                };
                exp = Exp::Concat(Box::new(exp), Box::new(rhs));
            }
            exp
        }
        _ => return Err(ExecError::Type(format!("smt_value {:?}", &v), info)),
    })
}

// 整数在 SMT 中也表示为位向量；非位向量值由后续结构化合并处理。
pub(crate) fn merge_bit_width<B: BV>(
    value: &Val<B>,
    solver: &dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Option<u32>, ExecError> {
    Ok(match value {
        Val::Bits(bits) => Some(bits.len()),
        Val::MixedBits(segments) => Some(segments.iter().try_fold(0, |width, segment| {
            match segment {
                BitsSegment::Concrete(bits) => Ok(width + bits.len()),
                BitsSegment::Symbolic(sym) => solver
                    .length(*sym)
                    .map(|length| width + length)
                    .ok_or_else(|| ExecError::Type(format!("length (solver cannot determine length) {:?}", sym), info)),
            }
        })?),
        Val::I64(_) => Some(64),
        Val::I128(_) => Some(128),
        Val::Symbolic(sym) => solver.length(*sym),
        _ => None,
    })
}

pub fn build_ite<B: BV>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    build_ite_terms(b, lhs, rhs, solver, info)
}

pub(crate) fn build_ite_terms<B: BV>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    build_ite_with::<B, false>(b, lhs, rhs, solver, info, build_ite_terms)
}

// 只检查结构与已有 sort，不声明符号、不查询模型。先检查整组候选，
// 避免更新到一半才发现共享标签的载荷不能用现有表示承载。
pub(crate) fn vector_ite_compatible<B: BV>(values: &[&Val<B>], solver: &Solver<B>) -> bool {
    vector_ite_compatible_mode(values, solver, false)
}

fn vector_ite_compatible_mode<B: BV>(values: &[&Val<B>], solver: &dyn MergeTerms<B>, strict: bool) -> bool {
    fn scalar_sort<B: BV>(value: &Val<B>, solver: &dyn MergeTerms<B>) -> Option<smtlib::Ty> {
        match value {
            Val::Symbolic(sym) => solver.sort(*sym),
            Val::Bool(_) => Some(smtlib::Ty::Bool),
            Val::I64(_) => Some(smtlib::Ty::BitVec(64)),
            Val::I128(_) => Some(smtlib::Ty::BitVec(128)),
            Val::Bits(bits) if bits.len() > 0 => Some(smtlib::Ty::BitVec(bits.len())),
            Val::Enum(member) => Some(smtlib::Ty::Enum(member.enum_id)),
            Val::MixedBits(segments) => {
                let width = segments.iter().try_fold(0u32, |width, segment| {
                    let length = match segment {
                        BitsSegment::Concrete(bits) => bits.len(),
                        BitsSegment::Symbolic(sym) => match solver.sort(*sym) {
                            Some(smtlib::Ty::BitVec(width)) => width,
                            _ => return None,
                        },
                    };
                    width.checked_add(length)
                })?;
                (width > 0).then_some(smtlib::Ty::BitVec(width))
            }
            _ => None,
        }
    }

    let Some(first) = values.first() else { return true };
    if values.iter().all(|value| *value == *first) {
        return true;
    }
    match first {
        Val::Struct(fields) => {
            let Some(structs) = values
                .iter()
                .map(|value| match value {
                    Val::Struct(other)
                        if fields.len() == other.len() && fields.keys().all(|key| other.contains_key(key)) =>
                    {
                        Some(other)
                    }
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            fields.keys().all(|key| {
                vector_ite_compatible_mode(
                    &structs.iter().map(|fields| &fields[key]).collect::<Vec<_>>(),
                    solver,
                    strict,
                )
            })
        }
        Val::Vector(elements) => {
            let Some(vectors) = values
                .iter()
                .map(|value| match value {
                    Val::Vector(other) if elements.len() == other.len() => Some(other),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            (0..elements.len()).all(|index| {
                vector_ite_compatible_mode(
                    &vectors.iter().map(|elements| &elements[index]).collect::<Vec<_>>(),
                    solver,
                    strict,
                )
            })
        }
        Val::Ctor(..) | Val::SymbolicCtor(..) => {
            let mut payloads = std::collections::BTreeMap::<Name, Vec<&Val<B>>>::new();
            for value in values {
                match value {
                    Val::Ctor(tag, payload) => payloads.entry(*tag).or_default().push(payload),
                    Val::SymbolicCtor(tag, cases) if solver.sort(*tag) == Some(Name::smt_ty()) => {
                        for (tag, payload) in cases {
                            payloads.entry(*tag).or_default().push(payload);
                        }
                    }
                    _ => return false,
                }
            }
            // 不同标签的载荷独立保存；只有共享标签才需要同形状 ITE。
            payloads.values().all(|values| vector_ite_compatible_mode(values, solver, strict))
        }
        _ => {
            // 区域汇合保留不同机器整数及混合位串的既有处理方式。
            if strict && values.iter().any(|v| matches!(v, Val::I64(_) | Val::I128(_) | Val::MixedBits(_))) {
                let mut concrete = values.iter().copied().filter(|v| !matches!(v, Val::Symbolic(_)));
                let first = concrete.next().unwrap();
                if concrete.any(|v| v != first) {
                    return false;
                }
            }
            let sort = scalar_sort(first, solver);
            sort.is_some() && values.iter().all(|value| scalar_sort(value, solver) == sort)
        }
    }
}

pub(crate) fn build_vector_ite<B: BV>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if !vector_ite_compatible(&[lhs, rhs], solver) {
        if lhs.contains_overlay_vector() || rhs.contains_overlay_vector() {
            let (mut left, mut right) = (lhs.clone(), rhs.clone());
            materialize_overlays(&mut left, solver, info)?;
            materialize_overlays(&mut right, solver, info)?;
            return build_vector_ite(b, &left, &right, solver, info);
        }
        return Err(ExecError::IncompatibleMerge);
    }
    // 标签仍走既有 Kind / Unwrap 检查；不在此处假定任何标签已匹配。
    build_ite_with::<B, false>(b, lhs, rhs, solver, info, build_ite_terms)
}

pub(crate) fn build_join_ite<B: BV>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    build_ite_with::<B, true>(b, lhs, rhs, solver, info, build_join_ite)
}

fn build_ite_with<B: BV, const JOIN: bool>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
    merge_payload: fn(Sym, &Val<B>, &Val<B>, &mut dyn MergeTerms<B>, SourceLoc) -> Result<Val<B>, ExecError>,
) -> Result<Val<B>, ExecError> {
    let result = build_ite_with_inner::<B, JOIN>(b, lhs, rhs, solver, info, merge_payload);
    if let Err(error) = &result {
        crate::executor::stats::merge_diagnostics::failed(lhs, rhs, solver, error);
    }
    result
}

fn build_ite_with_inner<B: BV, const JOIN: bool>(
    b: Sym,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
    merge_payload: fn(Sym, &Val<B>, &Val<B>, &mut dyn MergeTerms<B>, SourceLoc) -> Result<Val<B>, ExecError>,
) -> Result<Val<B>, ExecError> {
    if merge_bit_width(lhs, solver, info)? != merge_bit_width(rhs, solver, info)? {
        return Err(ExecError::IncompatibleMerge);
    }
    if lhs == rhs {
        return Ok(lhs.clone());
    }
    let define_choice = |solver: &mut dyn MergeTerms<B>, exp, bits| {
        if JOIN {
            solver.define_join(exp, bits, info)
        } else {
            solver.define(exp, bits, info)
        }
    };
    let is_list = matches!(lhs, Val::List(_));
    match (lhs, rhs) {
        (Val::Unit, Val::Unit) => Ok(Val::Unit),
        (Val::OverlayVector(_), Val::Vector(_) | Val::OverlayVector(_)) | (Val::Vector(_), Val::OverlayVector(_)) => {
            overlay_vector::merge(b, lhs, rhs, solver, info, merge_payload, false)
        }
        (Val::Vector(lhs), Val::Vector(rhs)) | (Val::List(lhs), Val::List(rhs)) if lhs.len() == rhs.len() => lhs
            .iter()
            .zip(rhs)
            .enumerate()
            .map(|(index, (l, r))| {
                crate::executor::stats::merge_diagnostics::with_path(
                    crate::executor::stats::merge_diagnostics::PathPart::Index(index),
                    || merge_payload(b, l, r, solver, info),
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .map(|values| if is_list { Val::List(values) } else { Val::Vector(values) }),
        (Val::Vector(_), Val::Vector(_))
        | (Val::String(_), Val::String(_))
        | (Val::Ref(_), Val::Ref(_))
        | (Val::List(_), Val::List(_)) => Err(ExecError::NoSymbolicType),
        (Val::Struct(l_fields), Val::Struct(r_fields)) => {
            let fields: Result<_, _> = l_fields
                .iter()
                .collect::<std::collections::BTreeMap<_, _>>()
                .into_iter()
                .map(|(k, l_val)| match r_fields.get(k) {
                    None => Err(ExecError::Type(format!("build_ite {:?}", &k), info)),
                    Some(r_val) => Ok((
                        *k,
                        crate::executor::stats::merge_diagnostics::with_path(
                            crate::executor::stats::merge_diagnostics::PathPart::Field(*k),
                            || merge_payload(b, l_val, r_val, solver, info),
                        )?,
                    )),
                })
                .collect();
            Ok(Val::Struct(fields?))
        }

        (Val::Ctor(l_id, lhs), Val::Ctor(r_id, rhs)) => {
            if l_id == r_id {
                Ok(Val::Ctor(
                    *l_id,
                    Box::new(crate::executor::stats::merge_diagnostics::with_path(
                        crate::executor::stats::merge_diagnostics::PathPart::Ctor(*l_id),
                        || merge_payload(b, lhs, rhs, solver, info),
                    )?),
                ))
            } else {
                use smtlib::Exp::*;
                let sym_id = define_choice(
                    solver,
                    Ite(Box::new(Var(b)), Box::new(l_id.to_smt()), Box::new(r_id.to_smt())),
                    false,
                );

                let mut possibilities = HashMap::default();
                possibilities.insert(*l_id, lhs.as_ref().clone());
                possibilities.insert(*r_id, rhs.as_ref().clone());
                Ok(Val::SymbolicCtor(sym_id, possibilities))
            }
        }

        (Val::Ctor(l_id, lhs), Val::SymbolicCtor(r_id, rhs)) => {
            use smtlib::Exp::*;
            let sym_id =
                define_choice(solver, Ite(Box::new(Var(b)), Box::new(l_id.to_smt()), Box::new(Var(*r_id))), false);

            let mut possibilities = rhs.clone();
            match possibilities.entry(*l_id) {
                Entry::Occupied(o) => {
                    *o.into_mut() = crate::executor::stats::merge_diagnostics::with_path(
                        crate::executor::stats::merge_diagnostics::PathPart::Ctor(*l_id),
                        || merge_payload(b, lhs, o.get(), solver, info),
                    )?
                }
                Entry::Vacant(v) => {
                    v.insert(lhs.as_ref().clone());
                }
            }

            Ok(Val::SymbolicCtor(sym_id, possibilities))
        }

        (Val::SymbolicCtor(_, _), Val::Ctor(_, _)) => {
            use smtlib::Exp::*;
            let not_b = solver.define_const(Not(Box::new(Var(b))), info);
            crate::executor::stats::merge_diagnostics::with_swapped(|| {
                build_ite_with::<B, JOIN>(not_b, rhs, lhs, solver, info, merge_payload)
            })
        }

        (Val::SymbolicCtor(l_id, lhs), Val::SymbolicCtor(r_id, rhs)) => {
            use smtlib::Exp::*;
            let sym_id =
                define_choice(solver, Ite(Box::new(Var(b)), Box::new(Var(*l_id)), Box::new(Var(*r_id))), false);

            let mut possibilities = lhs.clone();
            for (ctor, rhs_val) in rhs.iter().collect::<std::collections::BTreeMap<_, _>>() {
                match possibilities.entry(*ctor) {
                    Entry::Occupied(o) => {
                        *o.into_mut() = crate::executor::stats::merge_diagnostics::with_path(
                            crate::executor::stats::merge_diagnostics::PathPart::Ctor(*ctor),
                            || merge_payload(b, o.get(), rhs_val, solver, info),
                        )?
                    }
                    Entry::Vacant(v) => {
                        v.insert(rhs_val.clone());
                    }
                }
            }

            Ok(Val::SymbolicCtor(sym_id, possibilities))
        }

        _ => {
            let lhs_exp = smt_value(lhs, info)?;
            let rhs_exp = smt_value(rhs, info)?;
            if solver.expression_sort(&lhs_exp) != solver.expression_sort(&rhs_exp) {
                return Err(ExecError::IncompatibleMerge);
            }
            let exp = Exp::Ite(Box::new(Exp::Var(b)), Box::new(lhs_exp), Box::new(rhs_exp));
            let is_bits = |value: &Val<B>| match value {
                Val::Bits(_) | Val::MixedBits(_) => true,
                Val::Symbolic(sym) => solver.is_sail_bitvector(*sym),
                _ => false,
            };
            let bits = is_bits(lhs) || is_bits(rhs);
            define_choice(solver, exp, bits).into()
        }
    }
}

#[cfg(test)]
mod build_ite_tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::{Config, Context};

    #[test]
    fn different_bit_widths_are_rejected() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let condition = solver.declare_const(smtlib::Ty::Bool, info);
        let values = [
            Val::Bits(B64::new(1, 8)),
            Val::Bits(B64::new(2, 16)),
            Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(8), info)),
            Val::Symbolic(solver.declare_const(smtlib::Ty::BitVec(16), info)),
            Val::MixedBits(vec![BitsSegment::Concrete(B64::new(1, 8))]),
            Val::MixedBits(vec![BitsSegment::Concrete(B64::new(2, 16))]),
        ];
        for lhs in &values {
            for rhs in &values {
                if length_bits(lhs, &mut solver, info).unwrap() == length_bits(rhs, &mut solver, info).unwrap() {
                    continue;
                }
                assert!(matches!(build_ite(condition, lhs, rhs, &mut solver, info), Err(ExecError::IncompatibleMerge)));
                assert!(matches!(merge_val(condition, lhs, rhs, &mut solver, info), Err(ExecError::IncompatibleMerge)));
            }
        }
        for value in [Val::I64(1), Val::I128(1)] {
            assert!(build_ite(condition, &value, &value, &mut solver, info).is_ok());
            assert!(matches!(
                build_ite(condition, &value, &values[2], &mut solver, info),
                Err(ExecError::IncompatibleMerge)
            ));
        }
    }

    #[test]
    fn vector_merge_keeps_element_compatibility() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let condition = solver.declare_const(smtlib::Ty::Bool, info);
        for (left, right) in [
            (Val::Vector(vec![]), Val::Vector(vec![Val::Bool(false)])),
            (Val::Vector(vec![Val::I128(0)]), Val::Vector(vec![Val::I128(1)])),
            (Val::Vector(vec![Val::Bits(B64::new(0, 8))]), Val::Vector(vec![Val::Bits(B64::new(0, 16))])),
            (Val::Vector(vec![Val::Unit]), Val::Vector(vec![Val::Bool(false)])),
            (Val::Vector(vec![Val::Vector(vec![Val::I64(0)])]), Val::Vector(vec![Val::Vector(vec![Val::I64(1)])])),
        ] {
            assert!(merge_val(condition, &left, &right, &mut solver, info).is_err(), "不得把不兼容向量元素强行符号化");
        }
    }

    #[test]
    fn matching_ctor_merges_nested_payload() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let condition = solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown());
        let ctor = Name::from_u32(91);
        let lhs = Val::Ctor(ctor, Box::new(Val::Ctor(ctor, Box::new(Val::Unit))));
        let rhs = lhs.clone();
        assert_eq!(build_ite(condition, &lhs, &rhs, &mut solver, SourceLoc::unknown()).unwrap(), lhs);

        // 路径合流仍拒绝不同整数载荷，通用 ITE 则支持寄存器历史选择。
        let info = SourceLoc::unknown();
        let tag = solver.declare_const(smtlib::Ty::BitVec(32), info);
        let left_payload = Val::I128(8);
        let right_payload = Val::I128(16);
        let left_values = [
            Val::Ctor(ctor, Box::new(left_payload.clone())),
            Val::SymbolicCtor(tag, HashMap::from_iter([(ctor, left_payload)])),
        ];
        let right_values = [
            Val::Ctor(ctor, Box::new(right_payload.clone())),
            Val::SymbolicCtor(tag, HashMap::from_iter([(ctor, right_payload)])),
        ];
        for left in &left_values {
            for right in &right_values {
                assert!(matches!(
                    merge_val(condition, left, right, &mut solver, info),
                    Err(ExecError::IncompatibleUnionPayload)
                ));
                assert!(build_ite(condition, left, right, &mut solver, info).is_ok());
            }
        }

        // 同一标签必须保持载荷类型与位宽，不能借标签 ITE 隐藏不兼容值。
        for (left, right) in [(Val::Unit, Val::Bool(true)), (Val::Bits(B64::new(1, 8)), Val::Bits(B64::new(1, 16)))] {
            assert!(matches!(
                merge_val(
                    condition,
                    &Val::Ctor(ctor, Box::new(left)),
                    &Val::Ctor(ctor, Box::new(right)),
                    &mut solver,
                    info
                ),
                Err(ExecError::IncompatibleUnionPayload)
            ));
        }
        let mut left_fields = ahash::HashMap::default();
        left_fields.insert(ctor, Val::Unit);
        left_fields.insert(Name::from_u32(92), Val::Bool(false));
        let mut right_fields = ahash::HashMap::default();
        right_fields.insert(ctor, Val::Unit);
        right_fields.insert(Name::from_u32(92), Val::Bool(true));
        let left = Val::Ctor(ctor, Box::new(Val::Struct(left_fields)));
        let right = Val::Ctor(ctor, Box::new(Val::Struct(right_fields)));
        let merged = build_ite(condition, &left, &right, &mut solver, SourceLoc::unknown()).unwrap();
        let Val::Ctor(_, payload) = merged else {
            panic!("必须保持构造子");
        };
        let Val::Struct(fields) = *payload else {
            panic!("必须保持结构载荷");
        };
        assert_eq!(fields.get(&ctor), Some(&Val::Unit));
        assert!(matches!(fields.get(&Name::from_u32(92)), Some(Val::Symbolic(_))));
    }

    #[test]
    fn 通用选择与路径合流均支持符号构造子标签() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let condition = solver.declare_const(smtlib::Ty::Bool, info);
        let tag = solver.declare_const(Name::smt_ty(), info);
        let a = Name::from_u32(91);
        let b = Name::from_u32(92);
        let values = [
            Val::Ctor(a, Box::new(Val::Unit)),
            Val::Ctor(b, Box::new(Val::Unit)),
            Val::SymbolicCtor(tag, HashMap::from_iter([(a, Val::Unit), (b, Val::Unit)])),
        ];
        for (i, left) in values.iter().enumerate() {
            for (j, right) in values.iter().enumerate() {
                if i == j && i < 2 {
                    assert_eq!(build_ite(condition, left, right, &mut solver, info).unwrap(), *left);
                    assert_eq!(merge_val(condition, left, right, &mut solver, info).unwrap(), *left);
                } else {
                    assert!(matches!(
                        build_ite(condition, left, right, &mut solver, info).unwrap(),
                        Val::SymbolicCtor(..)
                    ));
                    assert!(matches!(
                        merge_val(condition, left, right, &mut solver, info).unwrap(),
                        Val::SymbolicCtor(..)
                    ));
                }
            }
        }
    }
}

pub fn ite<B: BV>(
    boolean: &Val<B>,
    lhs: &Val<B>,
    rhs: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    match boolean {
        Val::Symbolic(b) => build_ite(*b, lhs, rhs, solver, info),
        Val::Bool(true) => Ok(lhs.clone()),
        Val::Bool(false) => Ok(rhs.clone()),
        _ => Err(ExecError::Type(format!("ite {:?} (expected boolean argument)", boolean), info)),
    }
}

pub fn ite_choice<B: BV>(
    v: &Val<B>,
    vs: &[Val<B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    ite_choice_terms(v, vs, solver, info)
}

pub(crate) fn ite_choice_terms<B: BV>(
    v: &Val<B>,
    vs: &[Val<B>],
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if vs.is_empty() {
        Ok(v.clone())
    } else {
        let vr = ite_choice_terms(&vs[0], &vs[1..], solver, info)?;
        let b = solver.declare_const(smtlib::Ty::Bool, info);
        build_ite_terms(b, v, &vr, solver, info)
    }
}

pub fn ite_phi<B: BV>(
    v: &(Sym, Val<B>),
    vs: &[(Sym, Val<B>)],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if vs.is_empty() {
        Ok(v.1.clone())
    } else {
        let vr = ite_phi(&vs[0], &vs[1..], solver, info)?;
        let b = v.0;
        build_ite(b, &v.1, &vr, solver, info)
    }
}

pub fn symbolic_from_typedefs<B: BV>(
    ty: &Ty<Name>,
    typedefs: Typedefs,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    symbolic_terms(ty, typedefs, solver, info)
}

pub(crate) fn symbolic_terms<B: BV>(
    ty: &Ty<Name>,
    typedefs: Typedefs,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let smt_ty = match ty {
        Ty::Unit => return Ok(Val::Unit),
        Ty::Bits(0) => return Ok(Val::Bits(B::zeros(0))),

        Ty::I64 => smtlib::Ty::BitVec(64),
        Ty::I128 => smtlib::Ty::BitVec(128),
        Ty::Bits(sz) => return solver.declare_bitvector(*sz, info).into(),
        Ty::Bool => smtlib::Ty::Bool,
        Ty::Bit => return solver.declare_bitvector(1, info).into(),

        Ty::Struct(name) => {
            if let Some(field_types) = typedefs.structs.get(name) {
                let field_values = field_types
                    .iter()
                    .map(|(f, ty)| match symbolic_terms(ty, typedefs, solver, info) {
                        Ok(value) => Ok((*f, value)),
                        Err(error) => Err(error),
                    })
                    .collect::<Result<_, _>>()?;
                return Ok(Val::Struct(field_values));
            } else {
                return Err(ExecError::Unreachable(format!("Struct {:?} does not appear to exist!", name)));
            }
        }

        Ty::Enum(name) => {
            let enum_size = typedefs.enums.get(name).unwrap().len();
            let enum_id = solver.get_enum(*name, enum_size);
            return solver.declare_const(smtlib::Ty::Enum(enum_id), info).into();
        }

        Ty::Union(name) => {
            if let Some(ctor_types) = typedefs.unions.get(name) {
                use smtlib::Exp::*;

                let sym = solver.declare_const(Name::smt_ty(), info);
                let mut name_exp = Bool(false);
                let mut possibilities = HashMap::default();

                for (ctor, ty) in ctor_types {
                    name_exp = Or(Box::new(Eq(Box::new(Var(sym)), Box::new(ctor.to_smt()))), Box::new(name_exp));
                    let value = symbolic_terms(ty, typedefs, solver, info)?;
                    possibilities.insert(*ctor, value);
                }

                solver.assert_region_input_fact(name_exp);
                return Ok(Val::SymbolicCtor(sym, possibilities));
            } else {
                return Err(ExecError::Unreachable(format!("Union {:?} does not appear to exist!", name)));
            }
        }

        Ty::FixedVector(sz, ty) => {
            let values = (0..*sz).map(|_| symbolic_terms(ty, typedefs, solver, info)).collect::<Result<_, _>>()?;
            return Ok(Val::Vector(values));
        }

        Ty::Float(f) => f.to_smt(),
        Ty::RoundingMode => smtlib::Ty::RoundingMode,

        // Some things we just can't represent symbolically, but we can continue in the hope that
        // they never actually get used.
        _ => return Ok(Val::Poison),
    };

    solver.declare_const(smt_ty, info).into()
}

/// Create a Symbolic value of a specified type. Can return a concrete value if the type only
/// permits a single value, such as for the unit type or the zero-length bitvector type (which is
/// ideal because SMT solvers don't allow zero-length bitvectors). Compound types like structs will
/// be a concrete structure with symbolic values for each field. Returns the `NoSymbolicType` error
/// if the type cannot be represented in the SMT solver.
pub fn symbolic<B: BV>(
    ty: &Ty<Name>,
    shared_state: &SharedState<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    symbolic_from_typedefs(ty, shared_state.typedefs(), solver, info)
}

pub(crate) mod guarded_bits;

pub fn merge_val<B: BV>(
    cond: Sym,
    val_a: &Val<B>,
    val_b: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    merge_val_mode::<B, false>(cond, val_a, val_b, solver, info)
}

/// 仅区域开关启用时调用；普通合并保持原有严格行为。
pub fn merge_concrete_val<B: BV>(
    cond: Sym,
    a: &Val<B>,
    b: &Val<B>,
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    merge_val_mode::<B, true>(cond, a, b, solver, info)
}

fn concrete_kind<B>(value: &Val<B>) -> Option<bool> {
    crate::smt::smtlib::tree::try_fold(
        value,
        |value| value,
        guarded_children_rev,
        |node, mut children| match node {
            Val::String(_) | Val::FormattedString(..) | Val::StringConcat(_) => Ok(true),
            Val::I64(_) => Ok(false),
            Val::Guarded(..) => {
                let left = children.next().unwrap();
                let right = children.next().unwrap();
                assert_eq!(left, right, "候选具体值必须同类型");
                Ok(left)
            }
            _ => Err(()),
        },
    )
    .ok()
}

/// 将带守卫的整数备选编码为同宽的 SMT 条件表达式。
pub fn guarded_integer_expr<B: BV>(value: &Val<B>, info: SourceLoc) -> Result<Exp<Sym>, ExecError> {
    crate::smt::smtlib::tree::try_fold(
        value,
        |value| value,
        guarded_children_rev,
        |node, mut children| match node {
            Val::Guarded(guard, _) => Ok(Exp::Ite(
                Box::new(Exp::Var(*guard)),
                Box::new(children.next().unwrap()),
                Box::new(children.next().unwrap()),
            )),
            _ => smt_value(node, info),
        },
    )
}

fn guarded_children_rev<'a, B>(node: &'a Val<B>, visit: &mut crate::smt::smtlib::tree::FoldChildren<'_, 'a, Val<B>>) {
    if let Val::Guarded(_, values) = node {
        visit.push(&values.1);
        visit.push(&values.0);
    }
}

pub(crate) fn merge_val_mode<B: BV, const CONCRETE: bool>(
    cond: Sym,
    a: &Val<B>,
    b: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    let result = merge_val_inner_mode::<B, CONCRETE>(cond, a, b, solver, info);
    if let Err(error) = &result {
        crate::executor::stats::merge_diagnostics::failed(a, b, solver, error);
    }
    result
}

fn list_choice<B>(value: &Val<B>) -> bool {
    let mut node = value;
    let mut pending = Vec::new();
    loop {
        match node {
            Val::Guarded(_, choices) => {
                pending.push(&choices.1);
                node = &choices.0;
            }
            Val::List(_) => match pending.pop() {
                Some(next) => node = next,
                None => return true,
            },
            _ => return false,
        }
    }
}

#[cfg(test)]
mod guarded_depth_tests {
    use super::*;
    use crate::{bitvector::b64::B64, smt::SymRemap};

    const DEPTH: usize = 10_001;
    const CHECK_STRESS_DEPTH: usize = 65_537;

    fn guarded(depth: usize, leaf: impl Fn() -> Val<B64>) -> Val<B64> {
        (0..depth).fold(leaf(), |node, _| Val::Guarded(Sym::from_u32(1), Box::new((node, leaf()))))
    }

    fn drop_guarded(mut value: Val<B64>) {
        // 测试只度量目标遍历，逐层拆开仍使用默认 Drop 的 Val。
        while let Val::Guarded(_, values) = value {
            value = values.0;
        }
    }

    #[test]
    fn rec94_concrete_kind() {
        for depth in [DEPTH, CHECK_STRESS_DEPTH] {
            let value = guarded(depth, || Val::I64(7));
            assert_eq!(concrete_kind(&value), Some(false));
            drop_guarded(value);
        }
    }

    #[test]
    fn rec94_list_choice() {
        for depth in [DEPTH, CHECK_STRESS_DEPTH] {
            let value = guarded(depth, || Val::List(Vec::new()));
            assert!(list_choice(&value));
            drop_guarded(value);
        }
    }

    #[test]
    fn rec94_guarded_integer() {
        let value = guarded(DEPTH, || Val::I64(7));
        let expr = guarded_integer_expr(&value, SourceLoc::unknown()).unwrap();
        let mut node = &expr;
        for _ in 0..DEPTH {
            let Exp::Ite(guard, left, right) = node else { panic!("缺少守卫") };
            assert!(matches!(guard.as_ref(), Exp::Var(sym) if *sym == Sym::from_u32(1)));
            assert!(matches!(right.as_ref(), Exp::Bits64(_)));
            node = left;
        }
        assert!(matches!(node, Exp::Bits64(_)));
        drop_guarded(value);
    }

    #[test]
    fn rec94_remap_symbols() {
        let value = guarded(DEPTH, || Val::Symbolic(Sym::from_u32(2)));
        let remap =
            SymRemap::from_pairs([(Sym::from_u32(1), Sym::from_u32(11)), (Sym::from_u32(2), Sym::from_u32(12))]);
        let result = value.remap_symbols(&remap);
        let mut node = &result;
        for _ in 0..DEPTH {
            let Val::Guarded(guard, values) = node else { panic!("缺少守卫") };
            assert_eq!(*guard, Sym::from_u32(11));
            assert!(matches!(values.1, Val::Symbolic(sym) if sym == Sym::from_u32(12)));
            node = &values.0;
        }
        assert!(matches!(node, Val::Symbolic(sym) if *sym == Sym::from_u32(12)));
        drop_guarded(result);
        drop_guarded(value);
    }
}

fn merge_val_inner_mode<B: BV, const CONCRETE: bool>(
    cond: Sym,
    val_a: &Val<B>,
    val_b: &Val<B>,
    solver: &mut dyn MergeTerms<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if CONCRETE && concrete_kind(val_a).is_some() && concrete_kind(val_a) == concrete_kind(val_b) {
        if val_a == val_b {
            return Ok(val_a.clone());
        }
        let guard = solver.define_join(smtlib::Exp::Var(cond), false, info);
        solver.record_guarded_value();
        return Ok(Val::Guarded(guard, Box::new((val_a.clone(), val_b.clone()))));
    }
    if CONCRETE {
        let mixes_guarded_i64 = |guarded: &Val<B>, other: &Val<B>| {
            matches!(guarded, Val::Guarded(..))
                && concrete_kind(guarded) == Some(false)
                && matches!(other, Val::Symbolic(sym) if solver.length(*sym) == Some(64))
        };
        if mixes_guarded_i64(val_a, val_b) || mixes_guarded_i64(val_b, val_a) {
            let expr = Exp::Ite(
                Box::new(Exp::Var(cond)),
                Box::new(guarded_integer_expr(val_a, info)?),
                Box::new(guarded_integer_expr(val_b, info)?),
            );
            return Ok(Val::Symbolic(solver.define_join(expr, false, info)));
        }
    }
    if CONCRETE && list_choice(val_a) && list_choice(val_b) {
        return match (val_a, val_b) {
            _ if val_a == val_b => Ok(val_a.clone()),
            (Val::List(a), Val::List(b)) if a.len() == b.len() => {
                build_ite_with::<B, true>(cond, val_a, val_b, solver, info, merge_val_mode::<B, CONCRETE>)
            }
            _ => {
                let guard = solver.define_join(smtlib::Exp::Var(cond), false, info);
                crate::executor::concrete_values::created();
                Ok(Val::Guarded(guard, Box::new((val_a.clone(), val_b.clone()))))
            }
        };
    }
    if matches!(val_a, Val::VectorPrefix { .. }) || matches!(val_b, Val::VectorPrefix { .. }) {
        return crate::primop::vector_prefix::merge::<B, CONCRETE>(cond, val_a, val_b, solver, info);
    }
    let a_width = merge_bit_width(val_a, solver, info)?;
    let b_width = merge_bit_width(val_b, solver, info)?;
    let dynamic = crate::primop::sym_bits::is_dynamic(val_a) || crate::primop::sym_bits::is_dynamic(val_b);
    if (dynamic
        || (CONCRETE && (a_width != b_width || matches!(val_a, Val::Guarded(..)) || matches!(val_b, Val::Guarded(..)))))
        && guarded_bits::is_bits_with(val_a, solver)
        && guarded_bits::is_bits_with(val_b, solver)
    {
        return crate::primop::sym_bits::merge(cond, val_a, val_b, solver, info);
    }
    if a_width != b_width {
        return Err(ExecError::IncompatibleMerge);
    }
    match (val_a, val_b) {
        (Val::Bool(_), Val::Bool(_)) | (Val::Bits(_), Val::Bits(_)) | (Val::Enum(_), Val::Enum(_)) => {
            if val_a == val_b {
                Ok(val_a.clone())
            } else {
                build_join_ite(cond, val_a, val_b, solver, info)
            }
        }

        (Val::MixedBits(_), Val::MixedBits(_) | Val::Bits(_)) | (Val::Bits(_), Val::MixedBits(_)) if CONCRETE => {
            build_join_ite(cond, val_a, val_b, solver, info)
        }

        (Val::Unit, Val::Unit) => Ok(Val::Unit),
        (Val::Poison, Val::Poison) => Ok(Val::Poison),

        (Val::Struct(a_fields), Val::Struct(b_fields)) => {
            if a_fields.len() != b_fields.len() {
                return Err(ExecError::Type("merge_val struct field mismatch".to_string(), info));
            }
            let fields: Result<_, _> = a_fields
                .iter()
                .collect::<std::collections::BTreeMap<_, _>>()
                .into_iter()
                .map(|(field, a_val)| match b_fields.get(field) {
                    Some(b_val) => Ok((
                        *field,
                        crate::executor::stats::merge_diagnostics::with_path(
                            crate::executor::stats::merge_diagnostics::PathPart::Field(*field),
                            || merge_val_mode::<B, CONCRETE>(cond, a_val, b_val, solver, info),
                        )?,
                    )),
                    None => Err(ExecError::Type(format!("merge_val missing struct field {:?}", field), info)),
                })
                .collect();
            Ok(Val::Struct(fields?))
        }

        (Val::Ctor(_, _), Val::Ctor(_, _))
        | (Val::Ctor(_, _), Val::SymbolicCtor(_, _))
        | (Val::SymbolicCtor(_, _), Val::Ctor(_, _))
        | (Val::SymbolicCtor(_, _), Val::SymbolicCtor(_, _)) => {
            // 沿用联合值的既有标签 ITE 与 possibilities 编码；重叠标签的载荷仍
            // 递归走严格合并，不把不同类型、机器整数等不可表示的载荷强行合并。
            build_ite_with::<B, true>(cond, val_a, val_b, solver, info, merge_val_mode::<B, CONCRETE>).map_err(
                |error| match error {
                    ExecError::Smt(_) | ExecError::Timeout => error,
                    _ => ExecError::IncompatibleUnionPayload,
                },
            )
        }

        // 向量长度保持具体，元素递归沿用路径合流的严格类型与整数限制。
        (Val::OverlayVector(_), Val::Vector(_) | Val::OverlayVector(_)) | (Val::Vector(_), Val::OverlayVector(_)) => {
            if val_a == val_b {
                return Ok(val_a.clone());
            }
            overlay_vector::merge(cond, val_a, val_b, solver, info, merge_val_mode::<B, CONCRETE>, true)
        }
        (Val::Vector(_), Val::Vector(_)) => {
            build_ite_with::<B, true>(cond, val_a, val_b, solver, info, merge_val_mode::<B, CONCRETE>)
        }

        (Val::Symbolic(_), _) | (_, Val::Symbolic(_)) => build_join_ite(cond, val_a, val_b, solver, info),

        // I64 和 I128 都可能用于长度、索引和位宽计算；不同整数必须保留具体值。
        (Val::I64(_), Val::I64(_))
        | (Val::I128(_), Val::I128(_))
        | (Val::MixedBits(_), Val::MixedBits(_))
        | (Val::String(_), Val::String(_))
        | (Val::Ref(_), Val::Ref(_))
        | (Val::List(_), Val::List(_)) => {
            if val_a == val_b {
                Ok(val_a.clone())
            } else {
                Err(ExecError::IncompatibleMerge)
            }
        }

        _ => {
            if val_a == val_b {
                Ok(val_a.clone())
            } else {
                Err(ExecError::IncompatibleMerge)
            }
        }
    }
}

pub fn merge_val_nary<B: BV>(
    conditions: &[Sym],
    values: &[&Val<B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Val<B>, ExecError> {
    if values.is_empty() {
        return Err(ExecError::Type("merge_val_nary requires at least one value".to_string(), info));
    }
    if conditions.len() + 1 != values.len() {
        return Err(ExecError::Type("merge_val_nary condition/value length mismatch".to_string(), info));
    }
    if values.iter().all(|value| *value == values[0]) {
        return Ok(values[0].clone());
    }

    if let Some(fields) = merge_struct_fields_nary(conditions, values, solver, info)? {
        return Ok(Val::Struct(fields));
    }

    let mut merged = values[values.len() - 1].clone();
    for index in (0..conditions.len()).rev() {
        merged = merge_val(conditions[index], values[index], &merged, solver, info)?;
    }
    Ok(merged)
}

fn merge_struct_fields_nary<B: BV>(
    conditions: &[Sym],
    values: &[&Val<B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Option<HashMap<Name, Val<B>, ahash::RandomState>>, ExecError> {
    let mut structs = Vec::with_capacity(values.len());
    for value in values {
        match value {
            Val::Struct(fields) => structs.push(fields),
            _ => return Ok(None),
        }
    }

    let first_fields = structs[0];
    if structs.iter().any(|fields| fields.len() != first_fields.len()) {
        return Err(ExecError::Type("merge_val_nary struct field mismatch".to_string(), info));
    }

    let fields: Result<_, _> = first_fields
        .iter()
        .collect::<std::collections::BTreeMap<_, _>>()
        .into_iter()
        .map(|(field, first_val)| {
            let mut field_values = Vec::with_capacity(structs.len());
            field_values.push(first_val);
            for fields in structs.iter().skip(1) {
                match fields.get(field) {
                    Some(value) => field_values.push(value),
                    None => {
                        return Err(ExecError::Type(format!("merge_val_nary missing struct field {:?}", field), info))
                    }
                }
            }
            Ok((*field, merge_val_nary(conditions, &field_values, solver, info)?))
        })
        .collect();
    Ok(Some(fields?))
}

pub fn merge_bindings_nary<'ir, B: BV>(
    conditions: &[Sym],
    bindings: &[&Bindings<'ir, B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<Bindings<'ir, B>, ExecError> {
    if bindings.is_empty() {
        return Ok(HashMap::default());
    }

    let keys = binding_keys(bindings);
    let mut merged = HashMap::default();
    for key in keys.into_iter().collect::<std::collections::BTreeSet<_>>() {
        let mut values = Vec::with_capacity(bindings.len());
        let mut all_uninit = true;
        let mut uninit = None;

        for binding in bindings {
            match binding.get(&key) {
                Some(UVal::Init(value)) => {
                    all_uninit = false;
                    values.push(value);
                }
                Some(UVal::Uninit(ty)) => uninit = Some(*ty),
                None => return Err(ExecError::Type(format!("merge_bindings_nary missing binding {:?}", key), info)),
            }
        }

        if all_uninit {
            if let Some(ty) = uninit {
                merged.insert(key, UVal::Uninit(ty));
            }
        } else if values.len() == bindings.len() {
            merged.insert(key, UVal::Init(merge_val_nary(conditions, &values, solver, info)?));
        } else {
            return Err(ExecError::Type(format!("merge_bindings_nary mixed init state {:?}", key), info));
        }
    }

    Ok(merged)
}

fn binding_keys<B: BV>(bindings: &[&Bindings<'_, B>]) -> HashSet<Name> {
    let mut keys = HashSet::new();
    for binding in bindings {
        keys.extend(binding.keys().copied());
    }
    keys
}

pub fn merge_register_bindings_nary<'ir, B: BV>(
    conditions: &[Sym],
    reg_bindings: &[&RegisterBindings<'ir, B>],
    solver: &mut Solver<B>,
    info: SourceLoc,
) -> Result<RegisterBindings<'ir, B>, ExecError> {
    if reg_bindings.is_empty() {
        return Ok(RegisterBindings::new());
    }
    if reg_bindings.len() == 1 {
        return Ok((*reg_bindings[0]).clone());
    }
    // 当前值的 ITE 无法保留 relaxed 寄存器的读取语义和历史写入。
    if reg_bindings.iter().any(|regs| regs.iter().any(|(key, _)| regs.is_relaxed(*key) || regs.has_old_writes(*key))) {
        return Err(ExecError::IncompatibleMerge);
    }

    let keys = register_binding_keys(reg_bindings);
    let mut merged = RegisterBindings::new();
    for key in keys.into_iter().collect::<std::collections::BTreeSet<_>>() {
        let mut values = Vec::with_capacity(reg_bindings.len());
        for regs in reg_bindings {
            match regs.get_last_if_initialized(key) {
                Some(value) => values.push(value),
                None => {
                    return Err(ExecError::Type(
                        format!("merge_register_bindings_nary missing initialized register {:?}", key),
                        info,
                    ))
                }
            }
        }
        merged.insert(key, false, UVal::Init(merge_val_nary(conditions, &values, solver, info)?));
    }

    Ok(merged)
}

fn register_binding_keys<B: BV>(reg_bindings: &[&RegisterBindings<'_, B>]) -> HashSet<Name> {
    let mut keys = HashSet::new();
    for regs in reg_bindings {
        keys.extend(regs.iter().map(|(key, _)| *key));
    }
    keys
}
