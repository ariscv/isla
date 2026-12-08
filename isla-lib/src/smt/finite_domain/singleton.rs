//! 从原生布尔查询的必真合取项中提取单值有限域和取余零测试。
use crate::smt::arithmetic::{bitvector_constant_operand, zero_remainder_operands};
use crate::smt::rewrite::{
    application, bitvector_width, is_bitvector_numeral, leading_zeros_lower_bound, sign_extension_base,
    Z3_get_numeral_binary_string,
};
use crate::smt::witness_shadow::owned_ast;
use crate::smt::*;
use ahash::{AHashMap, AHashSet};
use num_bigint::BigUint;
use std::cmp::Ordering;

const EQ: u32 = DeclKind::EQ as u32;
const NOT: u32 = DeclKind::NOT as u32;
const AND: u32 = DeclKind::AND as u32;
const OR: u32 = DeclKind::OR as u32;
const SLT: u32 = DeclKind::SLT as u32;
const SLEQ: u32 = DeclKind::SLEQ as u32;
const SGT: u32 = DeclKind::SGT as u32;
const SGEQ: u32 = DeclKind::SGEQ as u32;
const ULT: u32 = DeclKind::ULT as u32;
const ULEQ: u32 = DeclKind::ULEQ as u32;
const UGT: u32 = DeclKind::UGT as u32;
const UGEQ: u32 = DeclKind::UGEQ as u32;
const DOMAIN_LIMIT: usize = 16;

struct Candidate {
    numeral: Z3_ast,
    value: BigUint,
}

struct Domain {
    candidates: Vec<Candidate>,
    direct: bool,
}

unsafe fn numeral_value(ctx: Z3_context, numeral: Z3_ast) -> BigUint {
    let bits = CStr::from_ptr(Z3_get_numeral_binary_string(ctx, numeral)).to_bytes();
    BigUint::parse_bytes(bits, 2).expect("位向量字面量必须是二进制整数")
}

/// 只有每个析取分支都限制同一个自由符号时，才得到完整的候选上界。
unsafe fn domain(ctx: Z3_context, app: Z3_app, kind: u32, free: u32) -> Option<(Z3_ast, Domain)> {
    let mut pending = vec![(app, kind)];
    let mut symbol = None;
    let mut numerals = Vec::new();
    while let Some((app, kind)) = pending.pop() {
        if kind == OR {
            let arity = Z3_get_app_num_args(ctx, app);
            if numerals.len() + pending.len() + arity as usize > DOMAIN_LIMIT {
                return None;
            }
            for i in (0..arity).rev() {
                pending.push(application(ctx, Z3_get_app_arg(ctx, app, i))?);
            }
        } else if kind == EQ {
            let (term, numeral, _) = bitvector_constant_operand(ctx, app)?;
            let (term_app, term_kind) = application(ctx, term)?;
            if term_kind != free || Z3_get_app_num_args(ctx, term_app) != 0 || symbol.is_some_and(|sym| sym != term) {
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
    let candidates = numerals.into_iter().map(|numeral| Candidate { numeral, value: numeral_value(ctx, numeral) });
    Some((symbol?, Domain { candidates: candidates.collect(), direct: kind == EQ }))
}

unsafe fn extended_symbol(ctx: Z3_context, term: Z3_ast, domains: &AHashMap<Z3_ast, Domain>) -> (Z3_ast, bool) {
    match application(ctx, term) {
        Some((app, kind)) if kind == DeclKind::SIGN_EXT as u32 => (Z3_get_app_arg(ctx, app, 0), true),
        Some((app, kind)) if kind == DeclKind::ZERO_EXT as u32 => (Z3_get_app_arg(ctx, app, 0), false),
        Some((app, kind)) if kind == DeclKind::CONCAT as u32 => {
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
                if let Some((extract, kind)) = application(ctx, sign) {
                    if source == base && kind == DeclKind::EXTRACT as u32 && Z3_get_app_arg(ctx, extract, 0) == base {
                        let decl = Z3_get_app_decl(ctx, extract);
                        // 前导拼接项已经确认为一位，截取上界就是唯一一位的索引。
                        if Z3_get_decl_int_parameter(ctx, decl, 0) as u32 == bitvector_width(ctx, base) - 1 {
                            return (base, true);
                        }
                    }
                }
            }
            (term, false)
        }
        _ => (term, false),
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
    let (symbol, sign_extend) = extended_symbol(ctx, operand, domains);
    let Some(domain) = domains.get_mut(&symbol) else { return };
    let width = bitvector_width(ctx, operand);
    let symbol_width = bitvector_width(ctx, symbol);
    let rhs = numeral_value(ctx, constant);
    let extension_mask = sign_extend.then(|| (BigUint::from(1u8) << width) - (BigUint::from(1u8) << symbol_width));
    domain.candidates.retain(|candidate| {
        let extended;
        let lhs =
            if let Some(mask) = extension_mask.as_ref().filter(|_| candidate.value.bit(u64::from(symbol_width - 1))) {
                extended = &candidate.value + mask;
                &extended
            } else {
                &candidate.value
            };
        let order = if matches!(kind, SLT | SLEQ | SGT | SGEQ) {
            let sign = u64::from(width - 1);
            rhs.bit(sign).cmp(&lhs.bit(sign)).then_with(|| lhs.cmp(&rhs))
        } else {
            lhs.cmp(&rhs)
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
) -> SingletonOutcome<'ctx> {
    if crate::executor::program_control::stopping() {
        return SingletonOutcome::Stopped;
    }
    let ctx = context.z3_ctx;
    let free = context.small_simplifications.borrow_mut().uninterpreted_kind(ctx);
    let mut pending: Vec<_> = terms.into_iter().collect();
    let mut visited_conjunctions = AHashSet::new();
    let mut leaves = Vec::new();
    let mut domains = AHashMap::<Z3_ast, Domain>::new();
    unsafe {
        while let Some(term) = pending.pop() {
            if crate::executor::program_control::stopping() {
                return SingletonOutcome::Stopped;
            }
            let Some((app, kind)) = application(ctx, term) else { continue };
            if kind == AND {
                if visited_conjunctions.insert(term) {
                    pending.extend((0..Z3_get_app_num_args(ctx, app)).map(|i| Z3_get_app_arg(ctx, app, i)));
                }
                continue;
            }
            if matches!(kind, EQ | OR) {
                if let Some((symbol, bound)) = domain(ctx, app, kind, free) {
                    let current = domains
                        .entry(symbol)
                        .and_modify(|known| {
                            known.candidates.retain(|candidate| {
                                bound.candidates.iter().any(|other| candidate.numeral == other.numeral)
                            });
                            known.direct |= bound.direct;
                        })
                        .or_insert(bound);
                    if current.candidates.is_empty() {
                        return SingletonOutcome::Contradiction;
                    }
                }
            }
            if matches!(kind, EQ | NOT | SLT | SLEQ | SGT | SGEQ | ULT | ULEQ | UGT | UGEQ) {
                leaves.push((app, kind));
            }
        }
        if domains.is_empty() {
            return SingletonOutcome::Assumptions(Vec::new());
        }
        for &(app, kind) in &leaves {
            if crate::executor::program_control::stopping() {
                return SingletonOutcome::Stopped;
            }
            filter(ctx, app, kind, &mut domains);
        }
        if domains.values().any(|domain| domain.candidates.is_empty()) {
            return SingletonOutcome::Contradiction;
        }
        domains.retain(|_, domain| domain.candidates.len() == 1);
        if domains.is_empty() {
            return SingletonOutcome::Assumptions(Vec::new());
        }

        // 保持假设顺序可复现。字面量已有原生引用，无须重建任意宽度常量。
        let mut fixed: Vec<_> = domains.iter().filter(|(_, domain)| !domain.direct).collect();
        fixed.sort_unstable_by_key(|(&symbol, _)| Z3_get_ast_id(ctx, symbol));
        let mut assumptions: Vec<_> = fixed
            .into_iter()
            .map(|(&symbol, domain)| owned_ast(context, Z3_mk_eq(ctx, symbol, domain.candidates[0].numeral)))
            .collect();

        let mut seen = AHashSet::new();
        for (app, kind) in leaves {
            if crate::executor::program_control::stopping() {
                return SingletonOutcome::Stopped;
            }
            if kind != EQ {
                continue;
            }
            let Some((true, dividend, divisor)) = zero_remainder_operands(ctx, app) else { continue };
            let mut divisor = owned_ast(context, divisor);
            // 缩窄余数的低位截取可化简为自由符号或更窄的扩展。
            if divisor.rewrite_kind(DeclKind::EXTRACT) && !divisor.simplify_small() {
                return SingletonOutcome::Stopped;
            }
            let (symbol, sign_extend) = extended_symbol(ctx, divisor.z3_ast, &domains);
            let Some(domain) = domains.get(&symbol) else { continue };
            let value = &domain.candidates[0].value;
            let bits = value.bits();
            let width = bitvector_width(ctx, if sign_extend { symbol } else { divisor.z3_ast });
            if bits < 2 || bits >= u64::from(width) || value.count_ones() != 1 {
                continue;
            }
            let mut dividend = owned_ast(context, dividend);
            if dividend.rewrite_kind(DeclKind::EXTRACT) && !dividend.simplify_small() {
                return SingletonOutcome::Stopped;
            }
            if leading_zeros_lower_bound(ctx, dividend.z3_ast, 8) == 0 {
                continue;
            }
            // 正二次幂的有符号余数为零，当且仅当非负被除数的低位全零。
            let low_width = u32::try_from(bits - 1).unwrap();
            let low = dividend.extract(low_width - 1, 0);
            let zero = Ast::mk_bv_u64(context, low_width, 0);
            let test = low.mk_eq(&zero);
            if seen.insert(test.z3_ast) {
                assumptions.push(test);
            }
        }
        SingletonOutcome::Assumptions(assumptions)
    }
}
