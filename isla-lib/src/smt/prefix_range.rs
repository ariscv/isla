//! 大型前缀组的必要算术条件。弱化目标无解即可排除整组。
use super::*;

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn refute_prefix_arithmetic(
        &self,
        goal: &Ast<'ctx>,
        transaction: &[Z3_ast],
        info: SourceLoc,
    ) -> Option<SmtResult> {
        if !self.ctx.has_unbounded_rewriting() || z3_timeout::configured_operation_timeout().is_some() {
            return None;
        }

        let mut pending = vec![(goal.clone(), true)];
        let mut seen = HashSet::new();
        let mut conditions = Vec::new();
        let mut has_bound = false;
        let mut has_exclusion = false;
        let mut dividends: HashMap<_, Ast<'ctx>> = HashMap::new();
        let mut divisor_exception = None;
        while let Some((term, required)) = pending.pop() {
            if !seen.insert((term.z3_ast, required)) {
                continue;
            }
            if crate::executor::program_control::stopping() {
                return Some(Error(SmtError::ProgramStopped));
            }
            let Some(kind) = term.rewrite_decl_kind() else { continue };
            if kind == DeclKind::NOT as u32 {
                pending.push((term.rewrite_args().pop().unwrap(), !required));
                continue;
            }
            let conjunction = kind == DeclKind::AND as u32;
            if (conjunction && required) || (kind == DeclKind::OR as u32 && !required) {
                pending.extend(term.rewrite_args().into_iter().map(|child| (child, required)));
                continue;
            }
            if divisor_exception.is_none() {
                if let Some((value, divisor)) = term.divisibility_operands() {
                    if let Some(other) = dividends.get(&(divisor.z3_ast, !required)) {
                        let width = divisor.bv_width().unwrap();
                        let mut bits = width.saturating_sub(2);
                        while bits > 0 {
                            let mut left = value.extract(bits - 1, 0);
                            let mut right = other.extract(bits - 1, 0);
                            if !left.simplify_native() || !right.simplify_native() {
                                return Some(Error(SmtError::ProgramStopped));
                            }
                            if left.z3_ast == right.z3_ast {
                                // 对 0 < d = 2^j <= 2^bits，整除性仅取决于共同低位。
                                // 保留符号位使正二幂判据对有符号与无符号余数同时有效。
                                let zero = Ast::mk_bv_u64(self.ctx, width, 0);
                                let one = Ast::mk_bv_u64(self.ctx, width, 1);
                                let limit = one.mk_bvshl(&Ast::mk_bv_u64(self.ctx, width, u64::from(bits)));
                                let multiple_bits = divisor.mk_bvand(&divisor.mk_bvsub(&one)).mk_eq(&zero).mk_not();
                                divisor_exception =
                                    Some(divisor.mk_eq(&zero).mk_or(&multiple_bits).mk_or(&divisor.mk_bvugt(&limit)));
                                break;
                            }
                            bits /= 2;
                        }
                    }
                    dividends.entry((divisor.z3_ast, required)).or_insert(value);
                }
            }
            let excluded = conjunction && !required;
            let bound = [
                DeclKind::SLEQ,
                DeclKind::SLT,
                DeclKind::SGEQ,
                DeclKind::SGT,
                DeclKind::ULEQ,
                DeclKind::ULT,
                DeclKind::UGEQ,
                DeclKind::UGT,
            ]
            .iter()
            .any(|&comparison| kind == comparison as u32);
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
        let (name, query, assumptions) = if let Some(exception) = &divisor_exception {
            let query = self.with_witness_terms(self.z3_solver, transaction, |terms| {
                let small: Vec<_> = terms
                    .iter()
                    .copied()
                    .filter(|&term| unsafe { !self.bounded_ast_nodes(vec![term], 65).1 })
                    .collect();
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
        query.set_timeout_ms(300);
        let _scope = crate::executor::stats::region_progress::QueryScope::enter(name);
        let result = timeout_Z3_solver_check_assumptions(self.ctx.z3_ctx, query.z3_solver, &assumptions, info);
        if crate::executor::program_control::stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        matches!(result, Ok(Z3_L_FALSE)).then_some(Unsat)
    }
}
