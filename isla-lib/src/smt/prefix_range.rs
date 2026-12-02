//! 大型前缀组的必要范围条件。弱化目标无解即可排除整组。
use super::*;

impl<B: BV> Solver<'_, B> {
    pub(super) fn refute_prefix_ranges(&self, goal: &Ast<'_>, info: SourceLoc) -> Option<SmtResult> {
        if !self.ctx.has_unbounded_rewriting() || z3_timeout::configured_operation_timeout().is_some() {
            return None;
        }

        let mut pending = vec![(goal.clone(), true)];
        let mut seen = HashSet::new();
        let mut conditions = Vec::new();
        let mut has_bound = false;
        let mut has_exclusion = false;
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
        if !has_bound || !has_exclusion {
            return None;
        }

        let assumptions: Vec<_> = conditions.iter().map(|term| term.z3_ast).collect();
        let query = self.query_from_assertions(&[]);
        query.set_timeout_ms(300);
        let _scope = crate::executor::stats::region_progress::QueryScope::enter("prefix_range_refutation");
        let result = timeout_Z3_solver_check_assumptions(self.ctx.z3_ctx, query.z3_solver, &assumptions, info);
        if crate::executor::program_control::stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        matches!(result, Ok(Z3_L_FALSE)).then_some(Unsat)
    }
}
