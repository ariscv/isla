//! 锁定旧见证中目标以外的标量。只有原约束的无条件矛盾才能交付反证。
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
    pub(in crate::smt) fn locked_query(
        &mut self,
        premises: &[Z3_ast],
        targets: &[Z3_ast],
        exp: Option<&Exp<Sym>>,
        info: SourceLoc,
        started: Instant,
    ) -> Option<SmtResult> {
        // 显式枚举作用域要求在调用方安装的增量求解器上逐次检查。
        if self.incremental_checks {
            return None;
        }
        let seed = self.stashed_model.or_else(|| self.shadow_witnesses.models.last().copied())?;
        let result = self
            .refine_locked_query(seed, premises, targets, exp, info, started)
            .unwrap_or_else(|error| Some(Error(error)));
        if let Some(outcome) = &result {
            if *outcome != Sat {
                self.record_check_result(outcome, self.z3_solver);
            }
        }
        result
    }

    fn refine_locked_query(
        &mut self,
        seed: Z3_model,
        premises: &[Z3_ast],
        targets: &[Z3_ast],
        exp: Option<&Exp<Sym>>,
        info: SourceLoc,
        started: Instant,
    ) -> Result<Option<SmtResult>, SmtError> {
        let ctx = self.ctx;
        let z3 = ctx.z3_ctx;
        let wrapper_limit = z3_timeout::configured_operation_timeout();
        let native_limit = ctx.config.native_timeout;
        let limit = wrapper_limit.into_iter().chain(native_limit).min();
        let operation = if exp.is_some() { SmtOperation::CheckSatAssuming } else { SmtOperation::CheckSat };
        let timeout = || {
            if wrapper_limit.is_some() && limit == wrapper_limit {
                let request = exp.map_or(SmtDumpRequest::CheckSat, |e| SmtDumpRequest::CheckSatWith(e.clone()));
                z3_timeout_error(
                    operation,
                    info,
                    started.elapsed(),
                    limit.unwrap(),
                    timeout_dump_from_checkpoint(self.checkpoint_snapshot(), request),
                )
            } else {
                z3_query_error(info, started.elapsed(), native_limit, "timeout".into(), false)
            }
        };
        let remaining = || {
            if program_control::stopping() {
                return Err(SmtError::ProgramStopped);
            }
            limit
                .map(|duration| duration.checked_sub(started.elapsed()).filter(|d| !d.is_zero()).ok_or_else(&timeout))
                .transpose()
        };
        remaining()?;
        let mut locks = unsafe { model_bindings(ctx, seed) };
        locks.retain(|(_, value)| {
            value.get_bool_value().is_some() || unsafe { rewrite::is_bitvector_numeral(z3, value.z3_ast) }
        });
        if locks.is_empty() {
            return Ok(None);
        }
        let free = leaves(ctx, targets)?;
        locks.retain(|(input, _)| !free.contains(&input.z3_ast));
        if locks.is_empty() {
            return Ok(None);
        }
        let (mut terms, _) = self.region_query_complete(premises, None);
        let used = leaves(ctx, &terms)?;
        locks.retain(|(input, _)| used.contains(&input.z3_ast));
        if locks.is_empty() {
            return Ok(None);
        }
        terms.extend_from_slice(targets);

        let check = |query: &query::QuerySolver, assumptions: &[Z3_ast]| -> Result<SmtResult, SmtError> {
            if let Some(left) = remaining()? {
                let ms = left.as_millis().max(1).min(u128::from(u32::MAX)) as u32;
                query.set_timeout_ms(ms);
            }
            let budget = query.resource_budget();
            let result = timeout_Z3_solver_check_assumptions(z3, query.z3_solver, assumptions, info);
            remaining()?;
            match result {
                Ok(Z3_L_TRUE) => Ok(Sat),
                Ok(Z3_L_FALSE) => Ok(Unsat),
                Ok(Z3_L_UNDEF) if limit.is_some() && z3_reason_unknown(ctx, query.z3_solver) == "timeout" => {
                    Err(timeout())
                }
                Ok(Z3_L_UNDEF) => Err(query.failure(info, started.elapsed(), budget)),
                Err(Z3TimeoutError::Interrupted(_)) => Err(timeout()),
                Ok(other) => panic!("无效的 Z3 检查结果 {other}"),
            }
        };

        let mut releases = 0;
        loop {
            remaining()?;
            let query = query::QuerySolver::for_core(ctx, self.seed);
            let (from, to): (Vec<_>, Vec<_>) = locks.iter().map(|(word, value)| (word.z3_ast, value.z3_ast)).unzip();
            // 化简式本身即假设标签。两项代入后相同时，任取一条原约束即能重建同一冲突。
            let mut original = ahash::AHashMap::new();
            let mut residuals = Vec::new();
            for &term in &terms {
                remaining()?;
                let mut residual =
                    unsafe { Ast::substitute_many_native(ctx, term, &from, &to) }.ok_or(SmtError::ProgramStopped)?;
                if !residual.simplify_native() {
                    return Err(SmtError::ProgramStopped);
                }
                // 单项恒假已给出本轮的约束核，剩余项不能使本轮变为可满足。
                if residual.get_bool_value() == Some(false) {
                    original.insert(residual.z3_ast, term);
                    residuals.clear();
                    residuals.push(residual);
                    break;
                }
                if residual.get_bool_value() != Some(true) && !original.contains_key(&residual.z3_ast) {
                    original.insert(residual.z3_ast, term);
                    residuals.push(residual);
                }
            }
            let assumptions: Vec<_> = residuals.iter().map(|term| term.z3_ast).collect();
            if check(&query, &assumptions)? == Sat {
                let model = unsafe { query_model(ctx, query.z3_solver) };
                for (word, value) in &locks {
                    unsafe {
                        Z3_add_const_interp(
                            z3,
                            model.model,
                            Z3_get_app_decl(z3, Z3_to_app(z3, word.z3_ast)),
                            value.z3_ast,
                        );
                    }
                }
                // 模型由本次局部查询独占；数组读、函数应用、守卫及未化简目标逐项在同一补全模型中核验。
                for &term in &terms {
                    remaining()?;
                    let truth = unsafe { evaluate_bool(ctx, model.model, term, true) };
                    remaining()?;
                    match truth {
                        Some(true) => (),
                        Some(false) => panic!("补回旧值后的求解模型违反原约束"),
                        None => {
                            return Err(z3_query_error(
                                info,
                                started.elapsed(),
                                native_limit,
                                "求解模型未能判定原约束".into(),
                                false,
                            ))
                        }
                    }
                }
                remaining()?;
                self.install_witness(model);
                probe_query_event(
                    || serde_json::json!({"type":"witness_lock_core","releases":releases,"result":"sat"}),
                );
                return Ok(Some(Sat));
            }

            let core: Vec<_> = query.unsat_core().iter().map(|tag| original[&tag.z3_ast]).collect();
            assert!(!core.is_empty(), "空求解器上的受限反证必须引用原约束");
            let relevant = leaves(ctx, &core)?;
            let explain = query::QuerySolver::for_core(ctx, self.seed);
            for &term in &core {
                unsafe {
                    Z3_solver_assert(z3, explain.z3_solver, term);
                }
            }
            let mut equalities = Vec::new();
            let mut by_equality = ahash::AHashMap::new();
            for (word, value) in &locks {
                if relevant.contains(&word.z3_ast) {
                    let equality = word.mk_eq(value);
                    by_equality.insert(equality.z3_ast, word.z3_ast);
                    equalities.push(equality);
                }
            }
            let assumptions: Vec<_> = equalities.iter().map(|term| term.z3_ast).collect();
            assert_eq!(check(&explain, &assumptions)?, Unsat, "原约束和相关旧值必须重现受限反证");
            let release: ahash::AHashSet<_> = explain.unsat_core().iter().map(|tag| by_equality[&tag.z3_ast]).collect();
            remaining()?;
            if release.is_empty() {
                probe_query_event(
                    || serde_json::json!({"type":"witness_lock_core","releases":releases,"result":"unsat"}),
                );
                return Ok(Some(Unsat));
            }
            locks.retain(|(word, _)| !release.contains(&word.z3_ast));
            releases += 1;
        }
    }
}
