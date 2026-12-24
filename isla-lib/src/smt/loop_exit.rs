//! 按已证明穷尽的循环控制量拆分正常出口前提。
use super::*;

pub(crate) struct LoopExitSlice<'ctx> {
    pub(super) guard: Ast<'ctx>,
    condition: Exp<Sym>,
    pub(crate) reach: Option<Exp<Sym>>,
    equalities: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

/// 已验真出口片的查询前提和取值代换，供续接分支构造另一份候选见证。
pub(super) struct LoopExitWitness<'ctx> {
    guard: Ast<'ctx>,
    reduced: Ast<'ctx>,
    bindings: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

#[cfg(test)]
impl<'ctx> LoopExitWitness<'ctx> {
    pub(super) fn empty_for_test(ctx: &'ctx Context) -> Self {
        Self { guard: Ast::mk_bool(ctx, true), reduced: Ast::mk_bool(ctx, true), bindings: Vec::new() }
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn check_feasibility_query(
        &self,
        query: &query::QuerySolver<'_>,
        condition: &Exp<Sym>,
        info: SourceLoc,
    ) -> SmtResult {
        let budget = query.resource_budget();
        let start = Instant::now();
        match timeout_Z3_solver_check_assumptions(self.ctx.z3_ctx, query.z3_solver, &[], info) {
            Ok(result) => match result {
                Z3_L_TRUE => Sat,
                Z3_L_FALSE => Unsat,
                _ => Error(query.failure(info, start.elapsed(), budget)),
            },
            Err(Z3TimeoutError::ProgramStopped) => Error(SmtError::ProgramStopped),
            Err(Z3TimeoutError::Interrupted(limit)) => {
                let request = SmtDumpRequest::CheckSatWith(condition.clone());
                let dump = timeout_dump_from_checkpoint(self.checkpoint_snapshot(), request);
                Error(z3_timeout_error(SmtOperation::CheckSatAssuming, info, start.elapsed(), limit, dump))
            }
        }
    }

    /// 拆片时冻结绑定。稍后检查出口时仍使用入口的选择表达式。
    pub(crate) fn loop_exit_slice(&self, guard: &Exp<Sym>, choices: &HashMap<Sym, bool>) -> LoopExitSlice<'ctx> {
        let mut equalities: Vec<_> = choices
            .iter()
            .map(|(&sym, &side)| (self.translate_exp(&Exp::Var(sym)), Ast::mk_bool(self.ctx, side)))
            .collect();
        if let Exp::Eq(term, value) = guard {
            equalities.push((self.translate_exp(term), self.translate_exp(value)));
        }
        LoopExitSlice { reach: None, condition: guard.clone(), guard: self.translate_exp(guard), equalities }
    }

    pub(crate) fn check_loop_slice_exit(&mut self, slices: &[LoopExitSlice<'ctx>], info: SourceLoc) -> SmtResult {
        self.run_logical_query(
            info,
            SmtOperation::CheckSat,
            || SmtDumpRequest::CheckSat,
            None,
            |solver, _| solver.check_loop_slice_exit_inner(slices, info),
        )
    }

    fn check_loop_slice_exit_inner(&mut self, slices: &[LoopExitSlice<'ctx>], info: SourceLoc) -> SmtResult {
        assert!(slices.len() > 1);
        if self.has_stashed_model() {
            self.last_check_sat = true;
            self.asserts_since_check = 0;
            return Sat;
        }
        let pending = self.transaction_assertions();
        let assumptions: Vec<_> = pending.iter().map(|a| a.z3_ast).collect();
        if self.witness_fast_sat(&assumptions, false, info, SmtOperation::CheckSat) {
            return Sat;
        }
        let (complete, _) = self.region_query_complete(&assumptions, None);
        let z3 = self.ctx.z3_ctx;
        let original = unsafe {
            witness_shadow::owned_ast(self.ctx, Z3_mk_and(z3, complete.len().try_into().unwrap(), complete.as_ptr()))
        };
        let yes = Ast::mk_bool(self.ctx, true);
        let no = Ast::mk_bool(self.ctx, false);
        for (index, slice) in slices.iter().enumerate() {
            let Some(reach) = &slice.reach else { continue };
            let start = Instant::now();
            let reached = original.mk_and(&self.translate_exp(reach));
            let mut from = Vec::new();
            let mut to = Vec::new();
            for (i, other) in slices.iter().enumerate() {
                from.push(other.guard.z3_ast);
                to.push(if i == index { yes.z3_ast } else { no.z3_ast });
            }
            for (term, literal) in &slice.equalities {
                from.push(term.z3_ast);
                to.push(literal.z3_ast);
            }
            let Some(mut reduced) = reached.substitute_many(&from, &to) else {
                return Error(SmtError::ProgramStopped);
            };
            if !reduced.simplify() {
                return Error(SmtError::ProgramStopped);
            }
            // 保留原选择，使对带选择前提等价的化简也能交付原输入的模型。
            let roots = [slice.guard.z3_ast, reduced.z3_ast];
            let detailed = crate::executor::stats::merge_diagnostics::detail_enabled();
            if detailed {
                let (nodes, truncated) = unsafe { self.profile_ast_nodes(roots.to_vec()) };
                eprintln!(
                    "{}",
                    serde_json::json!({"kind":"loop_exit_slice_begin","index":index,
                    "premises":complete.len(),"nodes":nodes,"truncated":truncated,"prepare_seconds":start.elapsed().as_secs_f64()})
                );
            }
            let checked = if let Some(result) = self.loop_slice_premise_witness(&slice.guard, &reduced, &reached, info)
            {
                result
            } else {
                let query = match self.query_from_assertions(&roots) {
                    Ok(query) => query,
                    Err(error) => return Error(error),
                };
                let result = self.check_feasibility_query(&query, &slice.condition, info);
                match &result {
                    Sat => match self.install_verified_query_model(query.z3_solver, &reached) {
                        Ok(true) => (),
                        Ok(false) => panic!("出口片模型必须满足原整组前提和到达守卫"),
                        Err(error) => return Error(error),
                    },
                    Unsat => (),
                    other => self.record_check_result(other, query.z3_solver),
                }
                result
            };
            if detailed {
                eprintln!(
                    "{}",
                    serde_json::json!({"kind":"loop_exit_slice_end","index":index,
                    "result":format!("{checked:?}"),"seconds":start.elapsed().as_secs_f64()})
                );
            }
            match checked {
                Unsat => continue,
                Sat => {
                    if self.transaction_depth() == 1 {
                        let bindings = from
                            .into_iter()
                            .zip(to)
                            .map(|(term, value)| unsafe {
                                (witness_shadow::owned_ast(self.ctx, term), witness_shadow::owned_ast(self.ctx, value))
                            })
                            .collect();
                        self.loop_exit_witness =
                            Some(LoopExitWitness { guard: slice.guard.clone(), reduced, bindings });
                    }
                    return Sat;
                }
                other => return other,
            }
        }
        self.last_check_sat = false;
        self.asserts_since_check = 0;
        Unsat
    }

    /// 已有模型覆盖另一侧时，先在同一片内找见证。只接受使当前原式为真的模型。
    pub(super) fn check_delivered_branch(
        &mut self,
        target: &Ast<'ctx>,
        assumptions: &[Z3_ast],
        condition: &Exp<Sym>,
        info: SourceLoc,
    ) -> Option<SmtResult> {
        let slice = self.loop_exit_witness.take()?;
        let Some(goal) = target.substitute_and_simplify(&slice.bindings) else {
            return Some(Error(SmtError::ProgramStopped));
        };
        if goal.get_bool_value() == Some(false) {
            return None;
        }

        // 片内目标可露出直接试值的等式；原始分支仍留在 assumptions 中。
        if goal.z3_ast != target.z3_ast {
            let mut trial = assumptions.to_vec();
            trial.push(goal.z3_ast);
            if self.witness_fast_sat(&trial, true, info, SmtOperation::CheckSatAssuming) {
                return Some(Sat);
            }
        }
        let selected = slice.guard.mk_and(&goal);
        let Some((focus, inputs)) = self.shadow_witnesses.compatible_inputs(&selected, None) else {
            return Some(Error(SmtError::ProgramStopped));
        };
        if !inputs.is_empty() && focus.z3_ast != selected.z3_ast {
            let mut trial = assumptions.to_vec();
            trial.push(focus.z3_ast);
            if self.witness_fast_sat(&trial, true, info, SmtOperation::CheckSatAssuming) {
                return Some(Sat);
            }
        }
        let Some(prefix) = slice.reduced.substitute_and_simplify(&inputs) else {
            return Some(Error(SmtError::ProgramStopped));
        };
        if prefix.get_bool_value() == Some(false) {
            return None;
        }
        // 原生查询中保留试用的等式，使返回的模型可直接在原始断言上验真。
        let fixed: Vec<_> = inputs.iter().map(|(x, v)| x.mk_eq(v)).collect();
        let mut roots: Vec<_> = fixed.iter().map(|ast| ast.z3_ast).collect();
        roots.extend([prefix.z3_ast, focus.z3_ast]);
        let query = match self.query_from_assertions(&roots) {
            Ok(query) => query,
            Err(error) => return Some(Error(error)),
        };
        let detail = crate::executor::stats::merge_diagnostics::detail_enabled();
        if detail {
            let (nodes, truncated) = unsafe { self.profile_ast_nodes(roots) };
            eprintln!(
                "{}",
                serde_json::json!({"kind":"loop_exit_branch_begin","source":info,"nodes":nodes,"truncated":truncated,"fixed_inputs":fixed.len()})
            );
        }
        let result = self.check_feasibility_query(&query, condition, info);
        if matches!(result, Error(SmtError::ProgramStopped | SmtError::Z3Timeout(_))) {
            return Some(result);
        }
        let verified = if result == Sat {
            let root = self.witness_formula(assumptions);
            match self.install_verified_query_model(query.z3_solver, &root) {
                Ok(accepted) => accepted,
                Err(error) => return Some(Error(error)),
            }
        } else {
            false
        };
        if detail {
            eprintln!(
                "{}",
                serde_json::json!({"kind":"loop_exit_branch_end","source":info,"result":format!("{result:?}"),"verified":verified})
            );
        }
        if crate::executor::program_control::stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        verified.then_some(Sat)
    }
}
