//! 大型前缀组的必要算术条件。弱化目标无解即可排除整组。
mod overlap;
mod rotated_bounds;

use super::arithmetic::bitvector_constant_operand;
use super::rewrite::{application, bitvector_width, extract_bitfield};
use super::*;
use crate::smt::z3_timeout::rewrite_stopped as stopping;
#[cfg(has_bitwuzla)]
pub(super) use overlap::structural_suffix_zero;
pub(super) use overlap::{GuardedLeaves, Overlap, OverlapTarget};
pub(super) use rotated_bounds::RotatedBounds;

/// 将高位为零与低位比较还原为完整的无符号上界。
pub(super) fn split_unsigned_bound<'ctx>(goal: &Ast<'ctx>) -> Option<(Ast<'ctx>, Ast<'ctx>, bool)> {
    let ctx = goal.ctx;
    let z3 = ctx.z3_ctx;
    unsafe {
        let (and, op) = application(z3, goal.z3_ast)?;
        if op != decl_kind::AND || Z3_get_app_num_args(z3, and) != 2 {
            return None;
        }
        let left = Z3_get_app_arg(z3, and, 0);
        let right = Z3_get_app_arg(z3, and, 1);
        for (high, low) in [(left, right), (right, left)] {
            let Some((eq, op)) = application(z3, high) else { continue };
            if op != decl_kind::EQ {
                continue;
            }
            let Some((field, prefix, _)) = bitvector_constant_operand(z3, eq) else { continue };
            if !rewrite::bitvector_numeral_u128(z3, prefix).is_some_and(|value| value == 0) {
                continue;
            }
            let Some((word, shift, hi)) = extract_bitfield(z3, field) else { continue };
            if hi + 1 != bitvector_width(z3, word) || shift == 0 {
                continue;
            }
            let Some((cmp, kind)) = application(z3, low) else { continue };
            let strict = kind == decl_kind::ULT;
            if !strict && kind != decl_kind::ULEQ {
                continue;
            }
            let lower_slice = Z3_get_app_arg(z3, cmp, 0);
            if bitvector_width(z3, lower_slice) != shift {
                continue;
            }
            let word = witness_shadow::owned_ast(ctx, word);
            let mut slice = word.extract(shift - 1, 0);
            if slice.z3_ast != lower_slice && (!slice.simplify_native() || slice.z3_ast != lower_slice) {
                continue;
            }
            let suffix = witness_shadow::owned_ast(ctx, Z3_get_app_arg(z3, cmp, 1));
            let bound = suffix.zero_extend(hi + 1 - shift);
            return Some((word, bound, strict));
        }
        None
    }
}

/// 原生化简可将无符号上界拆成高位等式与低位比较。否定整个上界时，
/// 两项均为查询必真前提才构成反证。
pub(super) unsafe fn negated_split_bound(ctx: Z3_context, target: Z3_ast) -> Option<[Z3_ast; 2]> {
    let (not, op) = application(ctx, target)?;
    if op != decl_kind::NOT {
        return None;
    }
    let (and, op) = application(ctx, Z3_get_app_arg(ctx, not, 0))?;
    if op != decl_kind::AND || Z3_get_app_num_args(ctx, and) != 2 {
        return None;
    }
    let left = Z3_get_app_arg(ctx, and, 0);
    let right = Z3_get_app_arg(ctx, and, 1);
    for (high, low) in [(left, right), (right, left)] {
        let (eq, op) = application(ctx, high)?;
        if op == decl_kind::EQ
            && bitvector_constant_operand(ctx, eq).is_some_and(|(field, _, _)| extract_bitfield(ctx, field).is_some())
            && application(ctx, low).is_some_and(|(_, op)| op == decl_kind::ULEQ || op == decl_kind::ULT)
        {
            return Some([high, low]);
        }
    }
    None
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn refute_prefix_arithmetic(
        &self,
        goal: &Ast<'ctx>,
        transaction: &[Z3_ast],
        info: SourceLoc,
    ) -> Option<SmtResult> {
        if !self.ctx.has_unbounded_rewriting() {
            return None;
        }

        let ctx = self.ctx.z3_ctx;
        let mut pending = vec![(goal.clone(), true)];
        let mut seen = HashSet::new();
        let mut conditions = Vec::new();
        let mut has_bound = false;
        let mut has_exclusion = false;
        let mut dividends: HashMap<_, Ast<'ctx>> = HashMap::new();
        let mut divisor_exception = None;
        while let Some((term, required)) = pending.pop() {
            if stopping() {
                return Some(Error(SmtError::ProgramStopped));
            }
            if !seen.insert((term.z3_ast, required)) {
                continue;
            }
            let Some((app, kind)) = (unsafe { application(ctx, term.z3_ast) }) else { continue };
            if kind == decl_kind::NOT {
                pending.push((unsafe { term.rewrite_child(app, 0) }, !required));
                continue;
            }
            let conjunction = kind == decl_kind::AND;
            if (conjunction && required) || (kind == decl_kind::OR && !required) {
                for i in 0..unsafe { Z3_get_app_num_args(ctx, app) } {
                    if stopping() {
                        return Some(Error(SmtError::ProgramStopped));
                    }
                    pending.push((unsafe { term.rewrite_child(app, i) }, required));
                }
                continue;
            }
            if divisor_exception.is_none() {
                if let Some((value, divisor)) = term.divisibility_operands() {
                    if let Some(other) = dividends.get(&(divisor.z3_ast, !required)) {
                        let width = divisor.bv_width().unwrap();
                        // 保留符号位，使正二次幂判据适用于两种余数运算。
                        let mut upper = width.saturating_sub(2);
                        let mut shared = 0;
                        let mut bits = upper;
                        while shared < upper {
                            if stopping() {
                                return Some(Error(SmtError::ProgramStopped));
                            }
                            let mut left = value.extract(bits - 1, 0);
                            let mut right = other.extract(bits - 1, 0);
                            if !left.simplify_native() || !right.simplify_native() {
                                return Some(Error(SmtError::ProgramStopped));
                            }
                            if left.z3_ast == right.z3_ast {
                                shared = bits;
                            } else {
                                upper = bits - 1;
                            }
                            bits = shared + (upper - shared).div_ceil(2);
                        }
                        if shared > 0 {
                            // 对 0 < d = 2^j <= 2^shared，整除性仅取决于共同低位。
                            let zero = Ast::mk_bv_u64(self.ctx, width, 0);
                            let one = Ast::mk_bv_u64(self.ctx, width, 1);
                            let limit = one.mk_bvshl(&Ast::mk_bv_u64(self.ctx, width, u64::from(shared)));
                            let multiple_bits = divisor.mk_bvand(&divisor.mk_bvsub(&one)).mk_eq(&zero).mk_not();
                            divisor_exception =
                                Some(divisor.mk_eq(&zero).mk_or(&multiple_bits).mk_or(&divisor.mk_bvugt(&limit)));
                        }
                    }
                    dividends.entry((divisor.z3_ast, required)).or_insert(value);
                }
            }
            let excluded = conjunction && !required;
            let bound = [
                decl_kind::SLEQ,
                decl_kind::SLT,
                decl_kind::SGEQ,
                decl_kind::SGT,
                decl_kind::ULEQ,
                decl_kind::ULT,
                decl_kind::UGEQ,
                decl_kind::UGT,
            ]
            .contains(&kind)
                || kind == decl_kind::EQ
                    && unsafe {
                        bitvector_constant_operand(ctx, app).is_some_and(|(operand, constant, _)| {
                            let Some((source, _, hi)) = extract_bitfield(ctx, operand) else { return false };
                            // 最高位开始的截取等于零，对应源表达式的无符号上界。
                            let mut value = 0;
                            hi == bitvector_width(ctx, source) - 1
                                && Z3_get_numeral_uint64(ctx, constant, &mut value)
                                && value == 0
                        })
                    };
            if !(excluded || bound) {
                continue;
            }
            // 小项与搜索预算只约束这次反证。完整认证仍接收原守卫和全部前提。
            if unsafe { self.bounded_ast_nodes(vec![term.z3_ast], 1025).1 } {
                continue;
            }
            has_bound |= bound;
            has_exclusion |= excluded;
            conditions.push(if required { term } else { term.mk_not() });
        }
        if stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        let (name, query, assumptions) = if let Some(exception) = &divisor_exception {
            let query = self.with_witness_terms(transaction, |terms| {
                let mut small = Vec::new();
                for &term in terms {
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    if unsafe { !self.bounded_ast_nodes(vec![term], 65).1 } {
                        small.push(term);
                    }
                }
                self.query_from_assertions(&small)
            });
            ("prefix_divisibility_refutation", query, vec![exception.z3_ast])
        } else if has_bound && has_exclusion {
            (
                "prefix_range_refutation",
                self.query_from_assertions(&[]),
                conditions.iter().map(|term| term.z3_ast).collect(),
            )
        } else {
            return None;
        };
        let query = match query {
            Ok(query) => query,
            Err(error) => return Some(Error(error)),
        };
        query.set_timeout_ms(300);
        let _scope = crate::executor::stats::region_progress::QueryScope::enter(name);
        let result = query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions);
        if stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        match result {
            Ok(Z3_L_FALSE) => Some(Unsat),
            Ok(_) => None,
            Err(error) => Some(Error(error)),
        }
    }
}
