//! 有界查询证明记录。定义不增加约束；断言、改绑及臂条件改变证明版本。
use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Knowledge {
    pub version: u64,
    pub constraints: u64,
    pub sat: bool,
    pub both: Option<(Sym, u64)>,
    pub literal: Option<(Sym, bool)>,
}
impl Knowledge {
    pub fn change(&mut self) {
        self.version = self.version.checked_add(1).expect("断言版本溢出");
        self.both = None;
        self.literal = None;
    }
    pub fn constrain(&mut self) {
        self.change();
        self.constraints = self.constraints.checked_add(1).expect("约束版本溢出");
        self.sat = false;
    }
}
pub(super) fn literal(exp: &Exp<Sym>) -> Option<(Sym, bool)> {
    match exp {
        Exp::Var(v) => Some((*v, true)),
        Exp::Not(inner) => match &**inner {
            Exp::Var(v) => Some((*v, false)),
            _ => None,
        },
        _ => None,
    }
}
impl<B: BV> Solver<'_, B> {
    /// 比较布尔常量有时以等式进入前缀，后续跳转只查询被比较的符号。
    pub(super) fn branch_boolean_literal_refuted(&self, target: &Ast<'_>, pending: &[Z3_ast]) -> bool {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let Some((app, kind)) = rewrite::application(z3, target.z3_ast) else { return false };
            let positive = kind != decl_kind::NOT;
            let symbol = if positive { target.z3_ast } else { Z3_get_app_arg(z3, app, 0) };
            if !rewrite::application(z3, symbol)
                .is_some_and(|(app, kind)| kind == decl_kind::UNINTERPRETED && Z3_get_app_num_args(z3, app) == 0)
            {
                return false;
            }
            let symbol = witness_shadow::owned_ast(self.ctx, symbol);
            let matching = Ast::mk_bool(self.ctx, positive);
            let opposite = Ast::mk_bool(self.ctx, !positive);
            let refutations = [
                symbol.mk_eq(&opposite),
                opposite.mk_eq(&symbol),
                symbol.mk_eq(&matching).mk_not(),
                matching.mk_eq(&symbol).mk_not(),
            ];
            let (prefix, _) = self.region_query_complete(pending, None);
            query::flatten_connective(z3, &prefix, decl_kind::AND).is_some_and(|terms| {
                terms.into_iter().any(|term| refutations.iter().any(|opposite| opposite.z3_ast == term))
            })
        }
    }

    /// 任一必需分量与活动前提互为否定，当前查询即可判死。
    pub(super) fn branch_prefix_refutes(&self, targets: &[Z3_ast], pending: &[Z3_ast]) -> bool {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let Some(conjuncts) = query::flatten_connective(z3, targets, decl_kind::AND) else { return false };
            let opposites: Vec<_> = conjuncts
                .into_iter()
                .filter_map(|part| {
                    let (app, kind) = rewrite::application(z3, part)?;
                    let inner = if kind == decl_kind::NOT { Z3_get_app_arg(z3, app, 0) } else { part };
                    let (_, inner_kind) = rewrite::application(z3, inner)?;
                    if !matches!(inner_kind, decl_kind::AND | decl_kind::OR | decl_kind::ITE | decl_kind::EQ) {
                        return None;
                    }
                    let inner = witness_shadow::owned_ast(self.ctx, inner);
                    Some(if kind == decl_kind::NOT { inner } else { inner.mk_not() })
                })
                .collect();
            if opposites.is_empty() {
                return false;
            }
            let (prefix, _) = self.region_query_complete(pending, None);
            if opposites.iter().any(|opposite| prefix.contains(&opposite.z3_ast)) {
                return true;
            }
            query::flatten_connective(z3, &prefix, decl_kind::AND)
                .is_some_and(|premises| opposites.iter().any(|opposite| premises.contains(&opposite.z3_ast)))
        }
    }

    pub fn region_queries_deferred(&self) -> bool {
        self.deferred_region_queries
    }

    /// 用结构或完整前缀传播事实反证一侧；另一侧的可达性仍须独立确认。
    pub(crate) fn refutes_comparison_guard(&self, guard: &Exp<Sym>) -> bool {
        self.structural_bool(guard) == Some(false)
            || (self.knowledge.constraints != 0
                && self.with_witness_terms(&[], |assertions| {
                    let guard = self.translate_exp(guard);
                    let assertions: Vec<_> =
                        assertions.iter().map(|&ast| unsafe { witness_shadow::owned_ast(self.ctx, ast) }).collect();
                    arm_error_proof::proves_dead(&guard, &assertions)
                }))
    }

    fn arm_refutes_enum_comparison(&self, predicate: &Exp<Sym>) -> bool {
        if self.transaction_condition_scopes.is_empty() {
            return false;
        }
        let ctx = self.ctx.z3_ctx;
        let comparison = |mut node| unsafe {
            let mut positive = true;
            loop {
                let (app, kind) = rewrite::application(ctx, node)?;
                match kind {
                    decl_kind::NOT => {
                        node = Z3_get_app_arg(ctx, app, 0);
                        positive = !positive;
                    }
                    decl_kind::EQ => {
                        let left = Z3_get_app_arg(ctx, app, 0);
                        let right = Z3_get_app_arg(ctx, app, 1);
                        return if rewrite::is_enum_member_raw(ctx, left) {
                            Some((right, left, positive))
                        } else if rewrite::is_enum_member_raw(ctx, right) {
                            Some((left, right, positive))
                        } else {
                            None
                        };
                    }
                    _ => return None,
                }
            }
        };
        let target = self.translate_exp_with_replay(predicate, true);
        let Some((value, member, positive)) = comparison(target.z3_ast) else { return false };
        let guards = self.native_arm_guards().iter().chain(self.transaction_condition_scopes.iter().flatten());
        let mut conflict = false;
        unsafe {
            query::visit_flattened_connective(
                ctx,
                guards.map(|guard| guard.z3_ast),
                decl_kind::AND,
                &mut ahash::AHashSet::new(),
                crate::executor::program_control::stopping,
                |term| {
                    conflict = comparison(term).is_some_and(|(other, expected, truth)| {
                        value == other && if member == expected { positive != truth } else { positive && truth }
                    });
                    (!conflict).then_some(())
                },
            );
        }
        conflict
    }

    pub(crate) fn check_sat_with_for_branch(
        &mut self,
        exp: &Exp<Sym>,
        info: SourceLoc,
        speculative: bool,
    ) -> Option<SmtResult> {
        let deferred = self.deferred_region_queries && !self.ordinary_region_resume_queries;
        let skip_query = deferred || self.no_smt();
        // 延后或关闭查询时也要排除表达式恒假的分支。恒真只说明本条件，
        // 当前路径仍须由原有的出口检查或认证入口判定。
        if skip_query && self.branch_structural_bool(exp) == Some(false) {
            return Some(Unsat);
        }
        let projected = if !skip_query && !speculative && self.transaction_depth() == 0 {
            self.project_ctor_branch(exp, info)
        } else {
            None
        };
        let predicate = projected.as_ref().unwrap_or(exp);
        if self.finite_domain_bool(predicate) == Some(false) {
            self.note_finite_domain_use("finite_domain_dead_condition", info);
            return Some(Unsat);
        }
        // 这里只回答可行性，不承诺交付模型。普通查询与最终取值仍用原接口。
        if skip_query {
            if self.arm_refutes_enum_comparison(predicate) || self.arm_error_guard_is_dead(predicate) {
                return Some(Unsat);
            }
            if deferred {
                self.note_deferred_mandatory_query("branch_feasibility", info, false);
            }
            return None;
        }
        if literal(exp).is_some_and(|(sym, _)| self.knowledge.both == Some((sym, self.knowledge.version))) {
            return Some(Sat);
        }
        Some(if speculative {
            // 分支可行性必须完整判定；仅复用复杂查询策略，不复用可选常量证明预算。
            self.check_sat_with_strategy(exp, info, query::QueryPurpose::BranchFeasibility)
        } else if self.transaction_depth() == 0 {
            let original = projected.as_ref().map(|_| exp);
            let result =
                self.check_sat_with_strategy(predicate, info, query::QueryPurpose::EntryBranchFeasibility(original));
            if projected.is_some() && result == Sat {
                self.knowledge.literal = literal(exp);
            }
            result
        } else {
            self.check_sat_with(exp, info)
        })
    }
    pub(crate) fn note_bool_proof(&mut self, sym: Sym, both: bool) {
        self.knowledge.both = both.then_some((sym, self.knowledge.version));
    }
    pub(crate) fn note_jump_results(&mut self, sym: Sym, a: bool, b: bool) {
        if !self.deferred_region_queries && !self.no_smt() && a && b {
            self.knowledge.both = Some((sym, self.knowledge.version));
        }
    }
    pub(super) fn has_proven_complement(&self, condition: Sym) -> bool {
        self.validates_candidates()
            && !self.region_queries_deferred()
            && self.knowledge.both == Some((condition, self.knowledge.version))
    }
    pub(crate) fn check_sat_for_arm(&mut self, info: SourceLoc) -> Option<SmtResult> {
        if self.deferred_region_queries || !self.validates_candidates() {
            return None;
        }
        // 入口已证可行之后，仅新增定义与纯定义提交不会缩小解集。
        // 真正断言、符号改绑与带约束的嵌套提交均清除此标记。
        if self.knowledge.sat {
            return Some(Sat);
        }
        Some(self.check_sat(info))
    }
    pub(super) fn guard_known_sat(&self, guard: &Exp<Sym>) -> bool {
        literal(guard).is_some_and(|lit| {
            self.knowledge.literal == Some(lit) || self.knowledge.both == Some((lit.0, self.knowledge.version))
        })
    }
}

#[cfg(test)]
mod tests;
