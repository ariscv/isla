//! 按已证明穷尽的循环控制量拆分正常出口前提。
use super::*;

pub(crate) struct LoopExitSlice<'ctx> {
    guard: Ast<'ctx>,
    condition: Exp<Sym>,
    pub(crate) reach: Option<Exp<Sym>>,
    equalities: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

impl<'ctx, B: BV> Solver<'ctx, B> {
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
        let (complete, _) = self.region_query_complete(&assumptions, false);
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
            let query = self.query_from_assertions(&roots);
            let detailed = crate::executor::stats::merge_diagnostics::detail_enabled();
            if detailed {
                let (nodes, truncated) = unsafe { self.profile_ast_nodes(roots.to_vec()) };
                eprintln!(
                    "{}",
                    serde_json::json!({"kind":"loop_exit_slice_begin","index":index,
                    "premises":complete.len(),"nodes":nodes,"truncated":truncated,"prepare_seconds":start.elapsed().as_secs_f64()})
                );
            }
            let checked = self.check_feasibility_query(&query, Some(&slice.condition), info);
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
                    return self.accept_loop_exit_model(query.z3_solver, &reached);
                }
                other => {
                    self.record_check_result(&other, query.z3_solver);
                    return other;
                }
            }
        }
        self.last_check_sat = false;
        self.asserts_since_check = 0;
        Unsat
    }
}
