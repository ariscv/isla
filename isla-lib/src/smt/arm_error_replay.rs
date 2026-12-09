//! 按原发布顺序认证失败叶。相邻检查点只共享顺序和对象身份都相同的 SMT 前缀。
use super::*;

struct ReplayStep<B> {
    event: *const Event<B>,
    declarations: usize,
    assertions: usize,
    next_var: u32,
}

pub(crate) struct ArmErrorReplay<'ctx, B> {
    verifier: Solver<'ctx, B>,
    steps: Vec<ReplayStep<B>>,
    // 回放 DefineEnum 时分配的成员编号，与失败点已经发布的 next_var 分开。
    replay_next_var: u32,
}

impl<'ctx, B: BV> ArmErrorReplay<'ctx, B> {
    pub(crate) fn new(ctx: &'ctx Context) -> Self {
        let mut verifier = Solver::new(ctx);
        verifier.replay_mode = ReplayMode::ArmEntry;
        verifier.replay_assertions = Some(Vec::new());
        Self { verifier, steps: Vec::new(), replay_next_var: 0 }
    }

    pub(crate) fn proves_dead(&mut self, point: &Checkpoint<B>, guard: Sym) -> bool {
        let verifier = self.restore(point);
        let target = verifier.translate_exp(&Exp::Var(guard));
        arm_error_proof::proves_dead(&target, verifier.replay_assertions.as_ref().unwrap())
    }

    pub(crate) fn sliced_contradiction(&mut self, point: &Checkpoint<B>, guard: Sym, info: SourceLoc) -> bool {
        let verifier = self.restore(point);
        if !verifier.validates_candidates()
            || SMT_CONFIG.get().unwrap().tactic != Tactic::Default
            || dump::dumps_slow_queries()
        {
            return false;
        }
        let target = Exp::Var(guard);
        let goal = verifier.translate_exp(&target);
        let assertions = verifier.replay_assertions.as_ref().unwrap();
        let Some(mut roots) = arm_error_proof::relevant_assertions(&goal, assertions) else {
            return false;
        };
        roots.push(goal.z3_ast);
        let query = verifier.query_from_assertions(&roots);
        let _scope = crate::executor::stats::region_progress::QueryScope::enter("arm_error_dependency_slice");
        matches!(verifier.check_feasibility_query(&query, &target, info), Unsat)
    }

    pub(super) fn restore(&mut self, point: &Checkpoint<B>) -> &Solver<'ctx, B> {
        let verifier = &mut self.verifier;
        // verifier.trace.tail 持有上一叶直到比较结束，两侧地址都来自仍存活的不可变事件。
        let traces: Vec<_> = std::iter::successors(point.trace().as_ref(), |t| t.tail.as_ref().as_ref()).collect();
        assert_eq!(traces.len(), point.num);
        let mut events =
            traces.into_iter().rev().flat_map(Trace::head_events).filter(|e| matches!(e, Event::Smt(..))).peekable();
        let mut common = 0;
        while let Some(old) = self.steps.get(common) {
            if events.next_if(|e| std::ptr::eq(old.event, *e)).is_none() {
                break;
            }
            common += 1;
        }
        if let Some(old) = self.steps.get(common) {
            verifier.rewind_declarations(old.declarations);
            verifier.replay_assertions.as_mut().unwrap().truncate(old.assertions);
            verifier.asserts_since_check = old.assertions;
            self.replay_next_var = old.next_var;
            self.steps.truncate(common);
        }
        verifier.next_var = self.replay_next_var;
        for event in events {
            self.steps.push(ReplayStep {
                event,
                declarations: verifier.declaration_undo.len(),
                assertions: verifier.replay_assertions.as_ref().unwrap().len(),
                next_var: verifier.next_var,
            });
            verifier.add_event_internal(EventInput::Recorded(event));
        }
        self.replay_next_var = verifier.next_var;
        // 查询诊断与超时转储须能从当前叶的完整失败点单独恢复。
        verifier.trace.set_tail(point.trace.clone());
        verifier.trace.checkpoints = point.num;
        verifier.next_var = point.next_var;
        verifier.cycles = point.cycles;
        verifier
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use smtlib::Def::*;
    use smtlib::Exp::*;

    #[test]
    fn arm_error_disjunction_certifies_only_verified_leaves() {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "smt::arm_error_replay::tests::arm_error_disjunction_child", "--ignored", "--nocapture"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[test]
    #[ignore]
    fn arm_error_disjunction_child() {
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let flag = parent.declare_const(Ty::Bool, loc);
        let entry = checkpoint(&mut parent);
        let make_leaf = |premise, binding| {
            let mut solver = Solver::from_checkpoint(&ctx, entry.clone());
            solver.assert(if premise { Var(flag) } else { Not(Box::new(Var(flag))) });
            let guard = solver.define_const(Var(flag), loc);
            solver.add(DefineConst(flag, Bool(binding)));
            (guard, checkpoint(&mut solver))
        };
        // 两个活叶的旧绑定互斥。重绑定之后的 false 也不得替换已翻译的守卫。
        let (guard, left) = make_leaf(true, false);
        let (dead, impossible) = make_leaf(false, true);
        let mut right = Solver::from_checkpoint(&ctx, entry.clone());
        right.assert(Not(Box::new(Var(flag))));
        right.add(DefineConst(flag, Bool(true)));
        let right = checkpoint(&mut right);
        let mut replay = ArmErrorReplay::new(&ctx);
        let both_dead = [(dead, &impossible, loc), (dead, &impossible, loc)];
        let mixed = [(guard, &left, loc), (flag, &right, loc), (dead, &impossible, loc)];
        let before = z3_timeout::test_query_count();
        assert_eq!(parent.check_arm_error_disjunction(&mut replay, &both_dead), Some(vec![Some(Unsat), Some(Unsat)]));
        assert_eq!(z3_timeout::test_query_count() - before, 1);
        let results = parent.check_arm_error_disjunction(&mut replay, &mixed).unwrap();
        assert!(matches!(results.as_slice(), [Some(Sat), None, None] | [None, Some(Sat), None]));
        let restored: Vec<_> = mixed
            .iter()
            .zip(results)
            .map(|(&(guard, point, source), result)| {
                result.or_else(|| parent.check_arm_error(guard, point, source, None))
            })
            .collect();
        assert_eq!(restored, vec![Some(Sat), Some(Sat), Some(Unsat)]);
        test_queries::with_results([Some(Z3_L_UNDEF)], || {
            assert_eq!(parent.check_arm_error_disjunction(&mut replay, &mixed), Some(vec![None; 3]));
        });
        let recovered: Vec<_> =
            mixed.iter().map(|&(guard, point, source)| parent.check_arm_error(guard, point, source, None)).collect();
        assert_eq!(recovered, restored);
    }

    #[test]
    fn arm_error_proves_guarded_bit_sources_before_querying() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        for (validate_right, opaque, expected, calls) in
            [(true, false, Unsat, 0), (false, false, Sat, 1), (true, true, Sat, 1)]
        {
            let mut solver = Solver::<B64>::new(&ctx);
            let left = solver.declare_bitvector(2, loc);
            let right = solver.declare_bitvector(2, loc);
            let select = solver.declare_const(Ty::Bool, loc);
            let invalid = |value| Box::new(Eq(Box::new(Var(value)), Box::new(smtlib::bits64(2, 2))));
            solver.assert(Or(Box::new(Not(Box::new(Var(select)))), Box::new(Not(invalid(left)))));
            if validate_right {
                solver.assert(Or(Box::new(Var(select)), Box::new(Not(invalid(right)))));
            }
            let right = if opaque {
                solver.define_bitvector(Bvadd(Box::new(Var(right)), Box::new(smtlib::bits64(1, 2))), loc)
            } else {
                right
            };
            let value =
                solver.define_bitvector(Ite(Box::new(Var(select)), Box::new(Var(left)), Box::new(Var(right))), loc);
            let is_bit = |bit, value| {
                Box::new(Eq(
                    Box::new(Extract(bit, bit, Box::new(Var(value)))),
                    Box::new(smtlib::bits64(u64::from(bit), 1)),
                ))
            };
            let widened = solver.define_bitvector(ZeroExtend(62, Box::new(Var(value))), loc);
            let alias = solver.declare_bitvector(64, loc);
            solver.assert_eq(Var(alias), Var(widened));
            let value = solver.declare_bitvector(64, loc);
            solver.assert_eq(Var(value), Var(alias));
            let failure = solver.define_const(And(is_bit(1, value), is_bit(0, value)), loc);
            let failed_at = checkpoint(&mut solver);
            let before = z3_timeout::test_query_count();
            assert_eq!(
                if ArmErrorReplay::new(solver.context()).proves_dead(&failed_at, failure) {
                    Some(Unsat)
                } else {
                    solver.check_arm_error(failure, &failed_at, loc, None)
                },
                Some(expected)
            );
            assert_eq!(z3_timeout::test_query_count() - before, calls);
        }
    }

    #[test]
    fn arm_error_replay_restores_rebindings_and_each_failure_formula() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&ctx);
        let guard = parent.declare_const(Ty::Bool, loc);
        let fun = parent.fresh();
        parent.add(DeclareFun(fun, vec![Ty::Bool], Ty::Bool));
        parent.assert(Or(Box::new(Var(guard)), Box::new(Bool(false))));
        parent.assert(Var(guard));
        parent.assert(Var(guard));
        let entry = checkpoint(&mut parent);

        let mut left = Solver::from_checkpoint(&ctx, entry.clone());
        left.add(DefineConst(guard, Bool(false)));
        left.add(DeclareFun(fun, vec![Ty::Bool], Ty::BitVec(8)));
        let tagged = left.define_bitvector(App(fun, vec![Bool(true)]), loc);
        let enumeration = left.get_enum(Name::from_u32(923), 2);
        let value = left.declare_const(Ty::Enum(enumeration), loc);
        left.assert_eq(Var(value), Enum(enumeration.first_member()));
        let left = checkpoint(&mut left);

        let tx = parent.start_transaction();
        let arm = parent.new_logical_arm(None);
        let right = parent.with_logical_arm(arm, |p| {
            p.add_event(Event::Instr(Val::Unit));
            p.assert(App(fun, vec![Var(guard)]));
            p.with_transaction_condition(&Var(guard), |p| p.arm_error_snapshot(arm).0)
        });
        parent.rollback_transaction(tx);

        let mut replay = ArmErrorReplay::new(&ctx);
        for (point, live) in [(&left, false), (&right, true), (&right, true), (&entry, true), (&left, false)] {
            AST_SIMPLIFY_CALLS.set(0);
            let cached = replay.restore(point);
            let restored = cached.translate_exp(&Var(guard));
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 0, "错误叶重放应保留原始公式");
            let mut old = Solver::from_checkpoint(&ctx, point.clone());
            assert!(cached.replay_mode == ReplayMode::ArmEntry);
            let equivalent = |actual: Z3_ast, expected: Z3_ast| unsafe {
                Z3_inc_ref(ctx.z3_ctx, expected);
                let expected = Ast { ctx: &ctx, z3_ast: expected };
                Z3_inc_ref(ctx.z3_ctx, actual);
                let actual = Ast { ctx: &ctx, z3_ast: actual };
                let difference = actual.mk_eq(&expected).mk_not();
                assert_eq!(
                    Z3_solver_check_assumptions(ctx.z3_ctx, cached.z3_solver, 1, &difference.z3_ast),
                    Z3_L_FALSE
                );
            };
            equivalent(restored.z3_ast, old.translate_exp(&Var(guard)).z3_ast);
            assert_eq!(cached.func_decls[&fun].z3_func_decl, old.func_decls[&fun].z3_func_decl);
            assert_eq!(cached.is_sail_bitvector(tagged), old.is_sail_bitvector(tagged));
            assert_eq!(cached.enums.enums.len(), old.enums.enums.len());
            assert_eq!(cached.next_var, point.next_var);
            assert!(Arc::ptr_eq(&cached.trace.tail, &point.trace));
            unsafe {
                let assertions = Z3_solver_get_assertions(ctx.z3_ctx, old.z3_solver);
                Z3_ast_vector_inc_ref(ctx.z3_ctx, assertions);
                let actual = cached.replay_assertions.as_ref().unwrap();
                assert_eq!(actual.len(), Z3_ast_vector_size(ctx.z3_ctx, assertions) as usize);
                for (index, term) in actual.iter().enumerate() {
                    equivalent(term.z3_ast, Z3_ast_vector_get(ctx.z3_ctx, assertions, index as u32));
                }
                Z3_ast_vector_dec_ref(ctx.z3_ctx, assertions);
            }
            assert_eq!(old.check_sat_with(&Var(guard), loc), if live { Sat } else { Unsat });
        }
    }
}
