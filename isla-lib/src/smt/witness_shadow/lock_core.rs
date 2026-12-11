//! 在现有温增量求解器上附加旧见证中目标以外的标量等式作为假设，借助 Z3 原生不可满足核逐轮松弛。
use super::*;

#[cfg(test)]
mod tests;

/// 根由调用方持有。只按 AST 身份匹配模型声明，量词内的绑定变量没有常量声明。
fn leaves(ctx: &Context, roots: &[Z3_ast]) -> Result<ahash::AHashSet<Z3_ast>, SmtError> {
    let z3 = ctx.z3_ctx;
    let mut stack = roots.to_vec();
    let mut seen = ahash::AHashSet::new();
    let mut leaves = ahash::AHashSet::new();
    while let Some(node) = stack.pop() {
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if !seen.insert(node) {
            continue;
        }
        unsafe {
            if Z3_is_app(z3, node) {
                let app = rewrite::ast_as_app_unchecked(z3, node);
                let arity = Z3_get_app_num_args(z3, app);
                if arity == 0 {
                    leaves.insert(node);
                }
                stack.extend((0..arity).map(|i| Z3_get_app_arg(z3, app, i)));
            } else if Z3_get_ast_kind(z3, node) == AstKind::Quantifier {
                stack.push(Z3_get_quantifier_body(z3, node));
            }
        }
    }
    Ok(leaves)
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 在现有温增量求解器上附加旧见证标量等式作为假设，利用 Z3 原生不可满足核逐轮松弛。
    /// 零冷求解器重建、零代入化简、保留全部增量学习子句；空核时单次温调用直接交付 UNSAT。
    pub(in crate::smt) fn check_assumptions_with_witness_locks(
        &self,
        z3_solver: Z3_solver,
        base_assumptions: &[Z3_ast],
        targets: &[Z3_ast],
        info: SourceLoc,
        is_check_sat: bool,
    ) -> Result<Z3_lbool, Z3TimeoutError> {
        let z3 = self.ctx.z3_ctx;
        let run_base = || {
            if is_check_sat {
                z3_timeout::timeout_Z3_solver_check(z3, z3_solver, base_assumptions, info)
            } else {
                timeout_Z3_solver_check_assumptions(z3, z3_solver, base_assumptions, info)
            }
        };
        if self.incremental_checks
            || self.ctx.config.unsat_core
            || self.ctx.config.proof
            || SMT_CONFIG.get().is_some_and(|cfg| cfg.tactic != Tactic::Default)
        {
            return run_base();
        }
        let Some(seed) = self.stashed_model.or_else(|| self.shadow_witnesses.models.last().copied()) else {
            return run_base();
        };
        let mut locks = unsafe { model_bindings(self.ctx, seed) };
        locks.retain(|(_, value)| {
            value.get_bool_value().is_some() || unsafe { rewrite::is_bitvector_numeral(z3, value.z3_ast) }
        });
        if locks.is_empty() {
            return run_base();
        }
        let Ok(free) = leaves(self.ctx, targets) else {
            return Err(Z3TimeoutError::ProgramStopped);
        };
        locks.retain(|(input, _)| !free.contains(&input.z3_ast));
        if locks.is_empty() {
            return run_base();
        }
        // 布尔锁直接用 `x` / `(not x)`，避免 Z3 将 `(= x true/false)` 规范化后在 unsat core 中指针失配。
        let mut lock_eqs: Vec<Ast<'ctx>> = locks
            .into_iter()
            .map(|(word, value)| match value.get_bool_value() {
                Some(true) => word,
                Some(false) => word.mk_not(),
                None => word.mk_eq(&value),
            })
            .collect();
        let base_set: ahash::AHashSet<Z3_ast> = base_assumptions.iter().copied().collect();
        let mut releases = 0usize;
        let mut all = Vec::with_capacity(base_assumptions.len() + lock_eqs.len());
        loop {
            if program_control::stopping() {
                return Err(Z3TimeoutError::ProgramStopped);
            }
            all.clear();
            all.extend_from_slice(base_assumptions);
            all.extend(lock_eqs.iter().map(|eq| eq.z3_ast));
            let res = if all.is_empty() && is_check_sat {
                z3_timeout::timeout_Z3_solver_check(z3, z3_solver, &[], info)
            } else {
                timeout_Z3_solver_check_assumptions(z3, z3_solver, &all, info)
            };
            match res {
                Ok(Z3_L_TRUE) => {
                    probe_query_event(
                        || serde_json::json!({"type":"witness_lock_core","releases":releases,"result":"sat"}),
                    );
                    return Ok(Z3_L_TRUE);
                }
                Ok(Z3_L_FALSE) => {
                    if lock_eqs.is_empty() {
                        probe_query_event(
                            || serde_json::json!({"type":"witness_lock_core","releases":releases,"result":"unsat"}),
                        );
                        return Ok(Z3_L_FALSE);
                    }
                    let core: ahash::AHashSet<Z3_ast> = unsafe {
                        let vector = Z3_solver_get_unsat_core(z3, z3_solver);
                        Z3_ast_vector_inc_ref(z3, vector);
                        let set =
                            (0..Z3_ast_vector_size(z3, vector)).map(|i| Z3_ast_vector_get(z3, vector, i)).collect();
                        Z3_ast_vector_dec_ref(z3, vector);
                        set
                    };
                    let before = lock_eqs.len();
                    lock_eqs.retain(|eq| !core.contains(&eq.z3_ast));
                    if lock_eqs.len() == before {
                        // 仅当核完全落在 base_assumptions（或为空核）时才说明与锁无关；否则清空锁重检以确保完备。
                        if core.iter().all(|ast| base_set.contains(ast)) {
                            probe_query_event(
                                || serde_json::json!({"type":"witness_lock_core","releases":releases,"result":"unsat"}),
                            );
                            return Ok(Z3_L_FALSE);
                        }
                        lock_eqs.clear();
                    }
                    releases += 1;
                }
                other => return other,
            }
        }
    }
}
