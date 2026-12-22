//! 从原生布尔查询的必真合取项中提取单值有限域和取余零测试。
use crate::smt::arithmetic::{bitvector_constant_operand, zero_remainder_operands};
use crate::smt::prefix_range::{GuardedLeaves, Overlap, OverlapTarget, RotatedBounds};
use crate::smt::rewrite::{
    application, bitvector_width, extract_bitfield, is_bitvector_numeral, sign_extension_base,
    Z3_get_numeral_binary_string,
};
use crate::smt::witness_shadow::owned_ast;
use crate::smt::z3_timeout::rewrite_stopped as stopping;
use crate::smt::*;
use ahash::{AHashMap, AHashSet};
use num_bigint::BigUint;
use std::cmp::Ordering;

use decl_kind::{AND, EQ, NOT, OR, SGEQ, SGT, SLEQ, SLT, UGEQ, UGT, ULEQ, ULT};

#[derive(Clone)]
struct Candidate {
    numeral: Z3_ast,
    value: BigUint,
}

struct Domain {
    candidates: Vec<Candidate>,
    direct: bool,
}

#[cfg(test)]
mod singleton_tests {
    use super::*;
    use crate::executor::program_control::{interrupted, stop_after_checks};

    #[test]
    fn budget_review_stops_during_candidate_intersection() {
        let candidates = || Domain {
            candidates: (1..=4096)
                .map(|value| Candidate { numeral: value as Z3_ast, value: BigUint::from(value as u32) })
                .collect(),
            direct: false,
        };
        let symbol = std::ptr::null_mut();
        let mut domains = AHashMap::from_iter([(symbol, candidates())]);
        let bound = candidates();
        stop_after_checks(64, || {
            assert_eq!(intersect_domain(&mut domains, symbol, bound), None);
            assert!(interrupted());
        });
        assert_eq!(domains[&symbol].candidates.len(), 4096);
    }
}

/// 一次连续安装所见的必真断言。撤销或更换前缀后重新创建。
#[derive(Default)]
pub(in crate::smt) struct DivisorDomains {
    scanned: usize,
    visited: AHashSet<Z3_ast>,
    bounds: AHashMap<Z3_ast, Domain>,
    contradictory: bool,
}

unsafe fn numeral_value(ctx: Z3_context, numeral: Z3_ast) -> BigUint {
    let bits = CStr::from_ptr(Z3_get_numeral_binary_string(ctx, numeral)).to_bytes();
    BigUint::parse_bytes(bits, 2).expect("位向量字面量必须是二进制整数")
}

unsafe fn domain(ctx: Z3_context, app: Z3_app, kind: u32, allow_expression: bool) -> Option<(Z3_ast, Domain)> {
    let mut pending = vec![(app, kind)];
    let mut seen = AHashSet::new();
    let mut symbol = None;
    let mut numerals = Vec::new();
    while let Some((app, kind)) = pending.pop() {
        if stopping() {
            return None;
        }
        if kind == OR {
            if !seen.insert(app) {
                continue;
            }
            let arity = Z3_get_app_num_args(ctx, app);
            for i in (0..arity).rev() {
                if stopping() {
                    return None;
                }
                pending.push(application(ctx, Z3_get_app_arg(ctx, app, i))?);
            }
        } else if kind == EQ {
            if !seen.insert(app) {
                continue;
            }
            let (mut term, numeral, _) = bitvector_constant_operand(ctx, app)?;
            if let Some((extended, 0, hi)) = extract_bitfield(ctx, term) {
                if let Some((extension, op)) = application(ctx, extended) {
                    if op == decl_kind::SIGN_EXT || op == decl_kind::ZERO_EXT {
                        let source = Z3_get_app_arg(ctx, extension, 0);
                        // 截回原宽度时，比较覆盖了源值的全部位。
                        if hi + 1 == bitvector_width(ctx, source) {
                            term = source;
                        }
                    }
                }
            }
            let (term_app, term_kind) = application(ctx, term)?;
            if (!allow_expression && (term_kind != decl_kind::UNINTERPRETED || Z3_get_app_num_args(ctx, term_app) != 0))
                || is_bitvector_numeral(ctx, term)
                || symbol.is_some_and(|sym| sym != term)
            {
                return None;
            }
            symbol = Some(term);
            numerals.push(numeral);
        } else {
            return None;
        }
    }
    numerals.sort_unstable();
    numerals.dedup();
    let mut candidates = Vec::with_capacity(numerals.len());
    for numeral in numerals {
        if stopping() {
            return None;
        }
        candidates.push(Candidate { numeral, value: numeral_value(ctx, numeral) });
    }
    Some((symbol?, Domain { candidates, direct: kind == EQ }))
}

pub(in crate::smt) unsafe fn partition_shift<'ctx>(target: &Ast<'ctx>, assertions: &[Z3_ast]) -> Option<Ast<'ctx>> {
    let ctx = target.ctx.z3_ctx;
    let mut choices = Vec::new();
    for term in query::flatten_connective(ctx, assertions, AND)? {
        let Some((app, OR)) = application(ctx, term) else { continue };
        if let Some(choice) = domain(ctx, app, OR, true) {
            choices.push(choice);
        }
    }
    if choices.is_empty() {
        return None;
    }
    let mut visited = AHashSet::new();
    let mut pending = vec![(target.z3_ast, false)];
    while let Some((node, control)) = pending.pop() {
        if stopping() {
            return None;
        }
        if !visited.insert((node, control)) {
            continue;
        }
        let Some((app, kind)) = application(ctx, node) else { continue };
        let shift = matches!(kind, decl_kind::BSHL | decl_kind::BLSHR | decl_kind::BASHR);
        for index in 0..Z3_get_app_num_args(ctx, app) {
            pending.push((Z3_get_app_arg(ctx, app, index), control || (shift && index == 1)));
        }
    }
    let (anchor, mut bound) = choices
        .into_iter()
        .filter(|(term, _)| visited.contains(&(*term, true)))
        .min_by_key(|(_, bound)| bound.candidates.len())?;
    bound.candidates.sort_unstable_by(|left, right| left.value.cmp(&right.value));
    let anchor = owned_ast(target.ctx, anchor);
    let mut cases = Vec::with_capacity(bound.candidates.len());
    for candidate in bound.candidates {
        if stopping() {
            return None;
        }
        let value = owned_ast(target.ctx, candidate.numeral);
        let guard = anchor.mk_eq(&value);
        let body = target.substitute_and_simplify(&[(anchor.clone(), value)])?;
        cases.push(guard.mk_and(&body));
    }
    cases.into_iter().reduce(|left, right| left.mk_or(&right))
}

unsafe fn extended_symbol(ctx: Z3_context, term: Z3_ast, domains: &AHashMap<Z3_ast, Domain>) -> (Z3_ast, bool) {
    match application(ctx, term) {
        Some((app, kind)) if kind == decl_kind::SIGN_EXT => (Z3_get_app_arg(ctx, app, 0), true),
        Some((app, kind)) if kind == decl_kind::ZERO_EXT => (Z3_get_app_arg(ctx, app, 0), false),
        Some((app, kind)) if kind == decl_kind::CONCAT => {
            let arity = Z3_get_app_num_args(ctx, app);
            let base = Z3_get_app_arg(ctx, app, arity - 1);
            if !domains.contains_key(&base) {
                return (term, false);
            }
            // Z3 化简把扩展表示成拼接。核对高位是全零或重复的源符号位。
            let prefix = Z3_get_app_arg(ctx, app, 0);
            let mut value = 0;
            if arity == 2
                && is_bitvector_numeral(ctx, prefix)
                && Z3_get_numeral_uint64(ctx, prefix, &mut value)
                && value == 0
            {
                return (base, false);
            }
            if let Some((source, Some(sign))) = sign_extension_base(ctx, term) {
                if let Some((operand, _, hi)) = extract_bitfield(ctx, sign) {
                    if source == base && operand == base && hi == bitvector_width(ctx, base) - 1 {
                        return (base, true);
                    }
                }
            }
            (term, false)
        }
        _ => (term, false),
    }
}

fn intersect_domain(domains: &mut AHashMap<Z3_ast, Domain>, symbol: Z3_ast, bound: Domain) -> Option<bool> {
    use std::collections::hash_map::Entry;
    match domains.entry(symbol) {
        Entry::Occupied(mut entry) => {
            let known = entry.get_mut();
            let (smaller, larger) = if known.candidates.len() <= bound.candidates.len() {
                (&known.candidates, &bound.candidates)
            } else {
                (&bound.candidates, &known.candidates)
            };
            let mut candidates = Vec::with_capacity(smaller.len());
            for candidate in smaller {
                if stopping() {
                    return None;
                }
                if larger.binary_search_by_key(&candidate.numeral, |other| other.numeral).is_ok() {
                    candidates.push(candidate.clone());
                }
            }
            known.candidates = candidates;
            known.direct |= bound.direct;
            Some(!known.candidates.is_empty())
        }
        Entry::Vacant(entry) => Some(!entry.insert(bound).candidates.is_empty()),
    }
}

struct RemainderPower<'ctx> {
    dividend: Ast<'ctx>,
    divisor: Ast<'ctx>,
    low_width: u32,
    singleton: bool,
}

unsafe fn remainder_power<'ctx>(
    context: &'ctx Context,
    (signed, dividend, divisor): (bool, Z3_ast, Z3_ast),
    domains: &AHashMap<Z3_ast, Domain>,
) -> Option<RemainderPower<'ctx>> {
    let ctx = context.z3_ctx;
    let mut divisor = owned_ast(context, divisor);
    // 缩窄余数的低位截取可化简为自由符号或更窄的扩展。
    if divisor.rewrite_kind(decl_kind::EXTRACT) && !divisor.simplify_small() {
        return None;
    }
    let (symbol, sign_extend) = extended_symbol(ctx, divisor.z3_ast, domains);
    let domain = domains.get(&symbol)?;
    let width = bitvector_width(ctx, divisor.z3_ast);
    let symbol_width = bitvector_width(ctx, symbol);
    let power_bits = if sign_extend && width > symbol_width {
        // 源符号位置位时，扩展会增加置位数。
        symbol_width - 1
    } else {
        width - u32::from(signed)
    };
    let mut low_width = 0;
    for candidate in &domain.candidates {
        let bits = candidate.value.bits();
        if stopping() || bits > u64::from(power_bits) || candidate.value.count_ones() != 1 {
            return None;
        }
        low_width = low_width.max(u32::try_from(bits - 1).unwrap());
    }
    assert!(!domain.candidates.is_empty(), "用于改写的除数域必须非空");
    let mut dividend = owned_ast(context, dividend);
    if dividend.rewrite_kind(decl_kind::EXTRACT) && !dividend.simplify_small() {
        return None;
    }
    Some(RemainderPower { dividend, divisor, low_width, singleton: domain.candidates.len() == 1 })
}

/// 从必真的除数域建立本次查询的等价改写。只替换零余数测试，保留提供除数域的断言。
pub(in crate::smt) fn lower_zero_remainders<'ctx>(
    context: &'ctx Context,
    roots: &[Z3_ast],
    prefix: impl IntoIterator<Item = Z3_ast>,
) -> Option<Vec<Ast<'ctx>>> {
    lower_zero_remainders_in_batch(context, roots, &mut DivisorDomains::default(), |_| {
        prefix.into_iter().chain(roots.iter().copied())
    })
}

pub(in crate::smt) fn lower_zero_remainders_in_batch<'ctx, I: IntoIterator<Item = Z3_ast>>(
    context: &'ctx Context,
    roots: &[Z3_ast],
    state: &mut DivisorDomains,
    facts_from: impl FnOnce(usize) -> I,
) -> Option<Vec<Ast<'ctx>>> {
    if roots.is_empty()
        || !context.has_unbounded_rewriting()
        || context.config.proof
        || context.config.unsat_core
        || state.contradictory
        || stopping()
    {
        return None;
    }
    let ctx = context.z3_ctx;
    unsafe {
        let mut pending = Vec::with_capacity(roots.len());
        for &root in roots {
            if stopping() {
                return None;
            }
            pending.push(root);
        }
        let mut visited = AHashSet::new();
        let mut tests = Vec::new();
        while let Some(term) = pending.pop() {
            if stopping() {
                return None;
            }
            if !visited.insert(term) {
                continue;
            }
            let Some((app, kind)) = application(ctx, term) else { continue };
            if kind == EQ {
                if let Some(operands) = zero_remainder_operands(ctx, app) {
                    tests.push((term, operands));
                }
            }
            for i in 0..Z3_get_app_num_args(ctx, app) {
                if stopping() {
                    return None;
                }
                pending.push(Z3_get_app_arg(ctx, app, i));
            }
        }
        if tests.is_empty() {
            return None;
        }
        // 首次遇到零余数测试才读前缀。随后只读上次扫描结束后新增的断言。
        let mut scanned = state.scanned;
        let facts = facts_from(scanned).into_iter().inspect(|_| scanned += 1);
        let scanned_all =
            query::visit_flattened_connective(ctx, facts, decl_kind::AND, &mut state.visited, stopping, |term| {
                if let Some((app, kind)) = application(ctx, term).filter(|(_, kind)| matches!(*kind, EQ | OR)) {
                    let bound = domain(ctx, app, kind, false);
                    if stopping() {
                        return None;
                    }
                    if let Some((symbol, bound)) = bound {
                        state.contradictory = !intersect_domain(&mut state.bounds, symbol, bound)?;
                    }
                }
                (!state.contradictory).then_some(())
            });
        if stopping() {
            // 重试须重读已登记为访问过的合取，其中可能还有尚未处理的分量。
            *state = DivisorDomains::default();
            return None;
        }
        scanned_all?;
        state.scanned = scanned;
        if state.bounds.is_empty() {
            return None;
        }
        let mut replacements = Vec::new();
        for (term, operands) in tests {
            if stopping() {
                return None;
            }
            let Some(RemainderPower { dividend, divisor, low_width, singleton }) =
                remainder_power(context, operands, &state.bounds)
            else {
                continue;
            };
            let test = if low_width == 0 {
                Ast::mk_bool(context, true)
            } else {
                let low = dividend.extract(low_width - 1, 0);
                let zero = Ast::mk_bv_u64(context, low_width, 0);
                if singleton {
                    low.mk_eq(&zero)
                } else {
                    // 截取后，最大的二次幂自身变成零，减一仍给出全一掩码。
                    let one = Ast::mk_bv_u64(context, low_width, 1);
                    let mask = divisor.extract(low_width - 1, 0).mk_bvsub(&one);
                    low.mk_bvand(&mask).mk_eq(&zero)
                }
            };
            replacements.push((owned_ast(context, term), test));
        }
        if replacements.is_empty() || stopping() {
            return None;
        }
        if let [root] = roots {
            return owned_ast(context, *root).substitute_bindings(&replacements).map(|term| vec![term]);
        }
        // 合取仅用于共享一次代入遍历，提交时仍按原始顺序交付各根。
        let conjunction =
            owned_ast(context, Z3_mk_and(ctx, roots.len().try_into().expect("原生断言数超出 Z3 接口"), roots.as_ptr()));
        let conjunction = conjunction.substitute_bindings(&replacements)?;
        let app = rewrite::ast_as_app_unchecked(ctx, conjunction.z3_ast);
        let arity = Z3_get_app_num_args(ctx, app);
        assert_eq!(arity as usize, roots.len(), "代入后的合取必须保留各断言");
        let mut terms = Vec::with_capacity(roots.len());
        for index in 0..arity {
            if stopping() {
                return None;
            }
            terms.push(conjunction.rewrite_child(app, index));
        }
        Some(terms)
    }
}

unsafe fn filter(ctx: Z3_context, mut app: Z3_app, mut kind: u32, domains: &mut AHashMap<Z3_ast, Domain>) {
    let negated = kind == NOT;
    if negated {
        let Some(inner) = application(ctx, Z3_get_app_arg(ctx, app, 0)) else { return };
        (app, kind) = inner;
    }
    if !matches!(kind, EQ | SLT | SLEQ | SGT | SGEQ | ULT | ULEQ | UGT | UGEQ) {
        return;
    }
    let Some((operand, constant, swapped)) = bitvector_constant_operand(ctx, app) else { return };
    let slice = (kind == EQ).then(|| extract_bitfield(ctx, operand)).flatten();
    let operand = slice.map_or(operand, |(source, _, _)| source);
    let (symbol, sign_extend) = extended_symbol(ctx, operand, domains);
    let Some(domain) = domains.get_mut(&symbol) else { return };
    let width = bitvector_width(ctx, operand);
    let symbol_width = bitvector_width(ctx, symbol);
    let rhs = numeral_value(ctx, constant);
    let extension_mask =
        (slice.is_none() && sign_extend).then(|| (BigUint::from(1u8) << width) - (BigUint::from(1u8) << symbol_width));
    let slice = slice.map(|(_, lo, hi)| {
        let slice_width = hi - lo + 1;
        let source_width = symbol_width.saturating_sub(lo).min(slice_width);
        let source_limit = BigUint::from(1u8) << source_width;
        let fill_mask =
            (sign_extend && source_width < slice_width).then(|| (BigUint::from(1u8) << slice_width) - &source_limit);
        (lo, source_limit - 1u8, fill_mask)
    });
    domain.candidates.retain(|candidate| {
        if stopping() {
            return true;
        }
        let msb_is_one = sign_extend && candidate.value.bit(u64::from(symbol_width - 1));
        let order = if let Some((lo, source_mask, fill_mask)) = &slice {
            let mut value = (&candidate.value >> lo) & source_mask;
            if let Some(mask) = fill_mask.as_ref().filter(|_| msb_is_one) {
                value |= mask;
            }
            value.cmp(&rhs)
        } else {
            let extended;
            let lhs = if let Some(mask) = extension_mask.as_ref().filter(|_| msb_is_one) {
                extended = &candidate.value + mask;
                &extended
            } else {
                &candidate.value
            };
            if matches!(kind, SLT | SLEQ | SGT | SGEQ) {
                let sign = u64::from(width - 1);
                rhs.bit(sign).cmp(&lhs.bit(sign)).then_with(|| lhs.cmp(&rhs))
            } else {
                lhs.cmp(&rhs)
            }
        };
        let order = if swapped { order.reverse() } else { order };
        let holds = match kind {
            EQ => order == Ordering::Equal,
            SLT | ULT => order == Ordering::Less,
            SLEQ | ULEQ => order != Ordering::Greater,
            SGT | UGT => order == Ordering::Greater,
            SGEQ | UGEQ => order != Ordering::Less,
            _ => unreachable!(),
        };
        holds != negated
    });
}

pub(in crate::smt) enum SingletonOutcome<'ctx> {
    Assumptions(Vec<Ast<'ctx>>),
    Contradiction,
    Stopped,
}

/// 所有输出都由本次查询的合取式蕴涵，空域表示该合取式已经矛盾。
pub(in crate::smt) fn boolean_proof_assumptions<'ctx>(
    context: &'ctx Context,
    terms: impl IntoIterator<Item = Z3_ast>,
    overlap: Option<&OverlapTarget<'ctx>>,
) -> SingletonOutcome<'ctx> {
    let ctx = context.z3_ctx;
    let mut pending = Vec::new();
    for term in terms {
        if stopping() {
            return SingletonOutcome::Stopped;
        }
        pending.push(term);
    }
    if stopping() {
        return SingletonOutcome::Stopped;
    }
    let mut visited_conjunctions = AHashSet::new();
    let mut visited_disjunctions = AHashSet::new();
    let mut leaves = Vec::new();
    let mut domains = AHashMap::<Z3_ast, Domain>::new();
    let mut pairs = Vec::<Overlap>::new();
    let mut guarded_leaves = Vec::new();
    let mut seen_guarded = AHashSet::new();
    unsafe {
        let split_bound = pending.last().and_then(|&target| prefix_range::negated_split_bound(ctx, target));
        let mut rotated = pending.last().and_then(|&target| RotatedBounds::new(&owned_ast(context, target)));
        let mut required = 0;
        while let Some(term) = pending.pop() {
            if stopping() {
                return SingletonOutcome::Stopped;
            }
            if let Some([high, low]) = split_bound {
                required |= u8::from(high == term) | (u8::from(low == term) << 1);
                if required == 3 {
                    return SingletonOutcome::Contradiction;
                }
            }
            let Some((app, kind)) = application(ctx, term) else { continue };
            if let Some(rotated) = rotated.as_mut() {
                rotated.collect(term, kind);
            }
            if kind == AND {
                if visited_conjunctions.insert(term) {
                    for i in 0..Z3_get_app_num_args(ctx, app) {
                        if stopping() {
                            return SingletonOutcome::Stopped;
                        }
                        pending.push(Z3_get_app_arg(ctx, app, i));
                    }
                }
                continue;
            }
            if let Some(overlap) = overlap {
                overlap.collect(app, kind, &mut visited_disjunctions, &mut pairs);
                if kind == decl_kind::ITE && seen_guarded.insert(app) {
                    guarded_leaves.push(app);
                }
            }
            if matches!(kind, EQ | OR) {
                let bound = domain(ctx, app, kind, false);
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                if let Some((symbol, bound)) = bound {
                    match intersect_domain(&mut domains, symbol, bound) {
                        Some(true) => (),
                        Some(false) => return SingletonOutcome::Contradiction,
                        None => return SingletonOutcome::Stopped,
                    }
                }
            }
            if matches!(kind, EQ | NOT | SLT | SLEQ | SGT | SGEQ | ULT | ULEQ | UGT | UGEQ)
                || overlap.is_some() && kind == decl_kind::ITE
            {
                leaves.push((app, kind));
            }
        }
        if stopping() {
            return SingletonOutcome::Stopped;
        }
        if overlap.is_some_and(|target| {
            target.refutes_unsigned_wrap(&leaves, |term| {
                let domain = domains.get(&term)?;
                u128::try_from(domain.candidates.iter().map(|candidate| &candidate.value).max()?).ok()
            })
        }) {
            return SingletonOutcome::Contradiction;
        }
        if stopping() {
            return SingletonOutcome::Stopped;
        }
        if domains.is_empty() && pairs.is_empty() && rotated.is_none() {
            return SingletonOutcome::Assumptions(Vec::new());
        }
        let mut assumptions = Vec::new();
        let mut seen = AHashSet::new();
        if !domains.is_empty() {
            for &(app, kind) in &leaves {
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                filter(ctx, app, kind, &mut domains);
            }
        }
        if rotated.is_some_and(|bounds| {
            bounds.contradictory(|term, width| {
                let domain = domains.get(&term)?;
                let signed = |candidate: &Candidate| {
                    let value = u128::try_from(&candidate.value).expect("有限域字面量须在原位宽内");
                    ((value << (u128::BITS - width)) as i128) >> (u128::BITS - width)
                };
                Some((domain.candidates.iter().map(signed).min()?, domain.candidates.iter().map(signed).max()?))
            })
        }) {
            return SingletonOutcome::Contradiction;
        }
        if stopping() {
            return SingletonOutcome::Stopped;
        }
        if !domains.is_empty() {
            // 保持假设顺序可复现。字面量已有原生引用，无须重建任意宽度常量。
            let mut fixed = Vec::new();
            for (&symbol, domain) in &domains {
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                match domain.candidates.as_slice() {
                    [] => return SingletonOutcome::Contradiction,
                    [candidate] if !domain.direct => {
                        fixed.push((Z3_get_ast_id(ctx, symbol), symbol, candidate.numeral))
                    }
                    _ => (),
                }
            }
            fixed.sort_unstable_by_key(|&(id, _, _)| id);
            assumptions.reserve(fixed.len());
            for (_, symbol, numeral) in fixed {
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                assumptions.push(owned_ast(context, Z3_mk_eq(ctx, symbol, numeral)));
            }

            for &(app, kind) in &leaves {
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                if kind != EQ {
                    continue;
                }
                let Some(operands) = zero_remainder_operands(ctx, app) else { continue };
                let power = remainder_power(context, operands, &domains);
                if stopping() {
                    return SingletonOutcome::Stopped;
                }
                let Some(RemainderPower { dividend, divisor, low_width, singleton }) = power else { continue };
                if low_width == 0 {
                    continue;
                }
                // 正二次幂的余数为零，当且仅当掩码 d - 1 保留的被除数低位全零。
                let test = if singleton {
                    dividend.extract(low_width - 1, 0).mk_eq(&Ast::mk_bv_u64(context, low_width, 0))
                } else {
                    let width = divisor.bv_width().expect("余数的除数必须是位向量");
                    let one = Ast::mk_bv_u64(context, width, 1);
                    dividend.mk_bvand(&divisor.mk_bvsub(&one)).mk_eq(&Ast::mk_bv_u64(context, width, 0))
                };
                if seen.insert(test.z3_ast) {
                    assumptions.push(test);
                }
            }
        }
        let domain_power = |term| {
            let domain = domains.get(&term)?;
            let mut power = 0;
            for candidate in &domain.candidates {
                if stopping() || candidate.value.count_ones() != 1 {
                    return None;
                }
                power = power.max(u32::try_from(candidate.value.bits() - 1).unwrap());
            }
            Some(power)
        };
        let mut seen_pairs = AHashSet::new();
        let mut guarded_leaves = GuardedLeaves::new(&guarded_leaves);
        for pair in pairs {
            if stopping() {
                return SingletonOutcome::Stopped;
            }
            if !seen_pairs.insert(pair) {
                continue;
            }
            let condition = pair.necessary_condition(context, &leaves, &assumptions, &mut guarded_leaves, domain_power);
            if stopping() {
                return SingletonOutcome::Stopped;
            }
            if let Some(condition) = condition {
                match condition.get_bool_value() {
                    Some(false) => return SingletonOutcome::Contradiction,
                    None if seen.insert(condition.z3_ast) => assumptions.push(condition),
                    _ => (),
                }
            }
        }
        if stopping() {
            return SingletonOutcome::Stopped;
        }
        SingletonOutcome::Assumptions(assumptions)
    }
}
