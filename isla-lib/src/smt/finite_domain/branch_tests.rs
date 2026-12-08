use super::*;

// 4880c857 的分支判定。对照求解器独占自己的正反谓词缓存。
impl<B: BV> Solver<'_, B> {
    fn reference_branch_bool(&self, exp: &Exp<Sym>) -> Option<bool> {
        let prefix = PathConditions::new(self)?;
        let mut subjects = Vec::new();
        prefix.reference_subjects(exp, &mut subjects);
        let predicate = self.translate_exp(exp);
        if subjects.is_empty() {
            return None;
        }

        // 两侧仍分别化简各自的谓词。共享候选及排除结果，空域时两侧均可判死。
        let mut branch_exp = exp;
        while let Exp::Not(inner) = branch_exp {
            branch_exp = inner;
        }
        let mut cache = prefix.index.branch.borrow_mut();
        if cache.as_ref().is_none_or(|entry| &entry.predicate != branch_exp) {
            *cache = Some(BranchCandidates { predicate: branch_exp.clone(), subjects: Vec::new() });
        }
        let prepared = &mut cache.as_mut().unwrap().subjects;
        for (index, subject) in subjects.into_iter().enumerate() {
            if index == prepared.len() {
                prepared.push(prefix.bounds(subject).map(|candidates| {
                    candidates.into_iter().map(|value| Candidate { value, excluded: None }).collect()
                }));
            }
            let Some(candidates) = &mut prepared[index] else { continue };
            let anchor = self.translate_exp(subject);
            let mut result = None;
            let mut undecided = false;
            for candidate in candidates {
                let value = self.translate_exp(&candidate.value);
                if *candidate.excluded.get_or_insert_with(|| {
                    prefix.assertions().any(|fact| {
                        let original = self.translate_projection_assertion(fact);
                        let mut narrowed = original.substitute(&anchor, &value).unwrap();
                        narrowed.z3_ast != original.z3_ast && narrowed.structural_bool() == Some(false)
                    })
                }) {
                    continue;
                }
                match predicate.substitute(&anchor, &value).unwrap().structural_bool() {
                    Some(current) if result.is_none() || result == Some(current) => result = Some(current),
                    _ => {
                        undecided = true;
                        break;
                    }
                }
            }
            if !undecided {
                return result.or(Some(false));
            }
        }
        None
    }
}

fn eq(x: Sym, n: u64) -> Exp<Sym> {
    Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(n, 8)))
}

fn allowed(x: Sym, n: u64) -> Exp<Sym> {
    (0..n).map(|i| eq(x, i)).reduce(|a, b| Exp::Or(Box::new(a), Box::new(b))).unwrap()
}

fn not(exp: Exp<Sym>) -> Exp<Sym> {
    Exp::Not(Box::new(exp))
}

fn measured(f: impl FnOnce() -> Option<bool>) -> (Option<bool>, [usize; 3]) {
    PROJECT_TRANSLATIONS.set(0);
    PROJECT_SUBSTITUTIONS.set(0);
    STRUCTURAL_BOOLS.set(0);
    (f(), [PROJECT_TRANSLATIONS.get(), PROJECT_SUBSTITUTIONS.get(), STRUCTURAL_BOOLS.get()])
}

#[test]
fn branch_prefix_filters_and_reuses_candidate_checks() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = s.declare_bitvector(8, info);
    let y = s.declare_bitvector(8, info);
    s.assert(allowed(x, 16));
    s.assert(allowed(y, 2));
    for _ in 0..256 {
        let b = s.declare_const(Ty::Bool, info);
        s.assert(Exp::Var(b));
    }
    let reference = Solver::from_checkpoint(&ctx, checkpoint(&mut s));
    let run = |s: &Solver<'_, B64>, p: Exp<Sym>| {
        let (old, before) = measured(|| reference.reference_branch_bool(&p));
        let (new, after) = measured(|| s.finite_domain_bool(&p));
        assert_eq!(new, old);
        eprintln!("分支 {new:?} 的翻译、代入、结构判定 {before:?} → {after:?}");
        (new, before, after)
    };
    let (new, before, cold) = run(&s, eq(x, 32));
    assert_eq!(new, Some(false));
    assert_eq!(before, [258 * 16, 259 * 16, 32]);
    assert_eq!(cold, [1, 16, 16]);
    // 不同谓词同一锚点，原有正反谓词缓存本身不能命中。
    assert_eq!(run(&s, eq(x, 33)).2, [0, 16, 16]);
    let (_, _, other_anchor) = run(&s, eq(y, 3));
    assert_eq!(other_anchor[0], 1);
    assert_eq!(run(&s, not(eq(y, 3))).0, Some(true));
    // 新增无关断言只参加逻辑依赖筛选，旧相关断言和候选排除结论可复用。
    s.assert(Exp::Bool(true));
    let (answer, growth) = measured(|| s.finite_domain_bool(&eq(x, 34)));
    assert_eq!(answer, Some(false));
    assert_eq!(growth[0], 0);
    assert_eq!((growth[1], growth[2]), (16, 16), "增量前缀的代入与结构判定次数");
    // 后加相关约束仍须逐候选判断。x=1 被排除后，两侧都与参照一致。
    s.assert(not(eq(x, 1)));
    let point = checkpoint(&mut s);
    let reference = Solver::from_checkpoint(&ctx, point);
    for p in [eq(x, 1), not(eq(x, 1)), eq(x, 0)] {
        assert_eq!(s.finite_domain_bool(&p), reference.reference_branch_bool(&p));
    }
}

#[test]
fn branch_prefix_matches_reference_across_guards_rebind_and_replay() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let ctx2 = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut s = Solver::<B64>::new(&ctx);
    let x = s.declare_bitvector(8, info);
    let y = s.declare_bitvector(8, info);
    let b = s.declare_const(Ty::Bool, info);
    let derived =
        s.define_bitvector(Exp::Ite(Box::new(Exp::Var(b)), Box::new(bits64(0, 8)), Box::new(bits64(1, 8))), info);
    let identity =
        s.define_bitvector(Exp::Ite(Box::new(Exp::Var(b)), Box::new(bits64(2, 8)), Box::new(bits64(2, 8))), info);
    s.assert(allowed(x, 2));
    let mut r = Solver::from_checkpoint(&ctx2, checkpoint(&mut s));
    let compare = |s: &Solver<'_, B64>, r: &Solver<'_, B64>, p: Exp<Sym>, expected| {
        assert_eq!(r.reference_branch_bool(&p), expected);
        assert_eq!(s.finite_domain_bool(&p), expected);
    };
    for solver in [&mut s, &mut r] {
        // 无关断言即使化简成假，旧分支排除也只检查代入改变了的断言。
        solver.assert(Exp::And(Box::new(Exp::Var(b)), Box::new(not(Exp::Var(b)))));
    }
    compare(&s, &r, not(eq(x, 4)), Some(true));
    compare(&s, &r, eq(identity, 2), Some(true));
    compare(&s, &r, eq(derived, 0), None);
    compare(&s, &r, eq(y, 0), None);
    compare(&s, &r, Exp::Or(Box::new(eq(y, 0)), Box::new(not(eq(x, 4)))), Some(true));
    let a = s.start_transaction_with_guard(Some(not(eq(x, 0))));
    let ar = r.start_transaction_with_guard(Some(not(eq(x, 0))));
    compare(&s, &r, eq(x, 1), Some(true));
    for solver in [&mut s, &mut r] {
        solver.assert(not(eq(x, 1)));
    }
    compare(&s, &r, eq(x, 1), Some(false));
    compare(&s, &r, not(eq(x, 1)), Some(false));
    s.rollback_transaction(a);
    r.rollback_transaction(ar);
    compare(&s, &r, eq(x, 0), None);
    let t = s.start_transaction();
    let tr = r.start_transaction();
    for solver in [&mut s, &mut r] {
        solver.add(Def::DefineConst(x, bits64(2, 8)));
    }
    compare(&s, &r, eq(x, 2), None);
    s.rollback_transaction(t);
    r.rollback_transaction(tr);
    for solver in [&mut s, &mut r] {
        solver.start_transaction_with_guard(Some(Exp::Var(b)));
        solver.assert(eq(x, 1));
        solver.commit_transaction();
    }
    compare(&s, &r, eq(x, 1), None);
}

impl<B: BV> PathConditions<'_, B> {
    fn reference_subjects<'a>(&'a self, exp: &'a Exp<Sym>, subjects: &mut Vec<&'a Exp<Sym>>) {
        use Exp::*;
        match resolve(exp, self) {
            Eq(lhs, rhs) | Neq(lhs, rhs) => {
                for (symbolic, concrete) in [(lhs, rhs), (rhs, lhs)] {
                    if constant(resolve(concrete, self)).is_some() && constant(resolve(symbolic, self)).is_none() {
                        subjects.push(symbolic);
                    }
                }
            }
            Not(inner) => self.reference_subjects(inner, subjects),
            And(lhs, rhs) | Or(lhs, rhs) => {
                self.reference_subjects(lhs, subjects);
                self.reference_subjects(rhs, subjects);
            }
            _ => (),
        }
    }
}

#[test]
fn finite_domain_bool_visits_each_shared_comparison_subject_once() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let x = solver.declare_bitvector(8, info);
    let y = solver.declare_bitvector(8, info);
    solver.assert(allowed(x, 2));
    solver.assert(allowed(y, 2));
    let mut shared = solver.define_const(Exp::And(Box::new(eq(x, 0)), Box::new(not(eq(y, 1)))), info);
    for _ in 0..7 {
        shared = solver.define_const(Exp::Or(Box::new(Exp::Var(shared)), Box::new(Exp::Var(shared))), info);
    }
    let reference = Solver::from_checkpoint(&ctx, checkpoint(&mut solver));
    let p = Exp::Var(shared);
    let old = reference.reference_branch_bool(&p);
    assert_eq!(old, None);
    AST_SIMPLIFY_CALLS.set(0);
    BOUND_SEARCHES.set(0);
    let (new, counts) = measured(|| solver.finite_domain_bool(&p));
    assert_eq!(old, new);
    eprintln!("共享比较的上界查询／代入／化简 {}/{}/{}", BOUND_SEARCHES.get(), counts[1], AST_SIMPLIFY_CALLS.get());
    assert_eq!(BOUND_SEARCHES.get(), 2);
    assert_eq!((counts[1], AST_SIMPLIFY_CALLS.get()), (2, 1), "共享比较的代入与原生化简次数");
    assert_eq!(solver.finite_domain_bool(&not(p.clone())), reference.reference_branch_bool(&not(p)));
}

#[test]
fn narrow_slice_branch_exclusions_respect_prefix_and_grain() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for grain in [0, 10] {
        let mut solver = Solver::<B64>::new(&ctx);
        let config = solver.declare_bitvector(8, info);
        let field = || Box::new(Extract(4, 3, Box::new(Var(config))));
        let excluded = not(Eq(field(), Box::new(Bits(vec![false, true]))));
        let grain_allows = Bvslt(Box::new(bits64(grain, 64)), Box::new(bits64(1, 64)));
        solver.assert(Or(Box::new(grain_allows), Box::new(excluded)));
        let entry = checkpoint(&mut solver);
        let mut solver = Solver::from_checkpoint(&ctx, entry);
        let field_alias = solver.define_bitvector(*field(), info);
        let na4 = Eq(Box::new(bits64(2, 2)), Box::new(Var(field_alias)));
        let tor = Eq(Box::new(Var(field_alias)), Box::new(bits64(1, 2)));
        assert_eq!(solver.finite_domain_bool(&na4), (grain == 10).then_some(false));
        assert_eq!(solver.finite_domain_bool(&not(na4.clone())), (grain == 10).then_some(true));
        assert_eq!(solver.finite_domain_bool(&tor), None);
        assert_eq!(solver.check_sat_with(&na4, info), if grain == 10 { Unsat } else { Sat });
        assert_eq!(solver.check_sat_with(&tor, info), Sat);
    }
}

#[test]
fn narrow_slice_branch_exclusions_do_not_escape_guarded_commit() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let config = solver.declare_bitvector(8, info);
    let field = solver.define_bitvector(Extract(4, 3, Box::new(Var(config))), info);
    let na4 = Eq(Box::new(Var(field)), Box::new(bits64(2, 2)));
    let guard = solver.declare_const(Ty::Bool, info);
    solver.start_transaction_with_guard(Some(Var(guard)));
    solver.assert(not(Eq(Box::new(Extract(4, 3, Box::new(Var(config)))), Box::new(bits64(2, 2)))));
    solver.commit_transaction();
    assert_eq!(solver.finite_domain_bool(&na4), None);
    assert_eq!(solver.check_sat_with(&na4, info), Sat);
}

#[test]
fn arm_error_guard_detects_short_circuit_conflict() {
    use Exp::*;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&ctx);
    let pte = solver.declare_bitvector(8, info);
    let bit = |offset| Extract(offset, offset, Box::new(Var(pte)));
    let writable = solver.define_const(Eq(Box::new(bit(2)), Box::new(bits64(1, 1))), info);
    let unreadable = solver.define_const(Eq(Box::new(bit(1)), Box::new(bits64(0, 1))), info);
    let reserved =
        solver.define_const(Ite(Box::new(Var(writable)), Box::new(Var(unreadable)), Box::new(Bool(false))), info);
    let readable = solver.define_const(Eq(Box::new(Bits(vec![true])), Box::new(bit(1))), info);
    let writable = solver.define_const(Eq(Box::new(Bits(vec![true])), Box::new(bit(2))), info);
    let implication =
        solver.define_const(Ite(Box::new(Var(writable)), Box::new(Var(readable)), Box::new(Bool(true))), info);
    let failure = not(Var(implication));
    assert!(!solver.arm_error_guard_is_dead(&failure));
    let tx = solver.start_transaction();
    solver.with_transaction_condition(&not(Var(reserved)), |solver| {
        assert!(solver.arm_error_guard_is_dead(&failure));
        assert!(!solver.arm_error_guard_is_dead(&Var(implication)));
    });
    solver.rollback_transaction(tx);
    assert!(!solver.arm_error_guard_is_dead(&failure));
}

#[test]
fn candidate_exclusion_skips_assertions_with_an_independent_witness() {
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut s = Solver::<B64>::new(&ctx);
    let site = SourceLoc::unknown();
    let x = s.declare_bitvector(8, site);
    let independent = s.declare_const(Ty::Bool, site);
    // 取 independent=false 就能满足整条断言，对 x 的任意候选都成立。
    s.assert(not(Exp::And(Box::new(Exp::Var(independent)), Box::new(eq(x, 1)))));
    let anchor = s.translate_exp(&Exp::Var(x));
    let query = |s: &Solver<B64>, v| {
        let p = PathConditions::new(s).unwrap();
        p.excludes_branch_candidate(s, &p.branch_anchor(s, &anchor), &Ast::mk_bv_u64(&ctx, 8, v))
    };
    let before = STRUCTURAL_BOOLS.get();
    for v in 0..32 {
        assert!(!query(&s, v));
    }
    assert_eq!(STRUCTURAL_BOOLS.get() - before, 0, "单条断言的独立见证适用于全部候选");
    // 这份见证只属于首条断言。另一条活动守卫仍能排除某个候选。
    let arm = s.start_transaction_with_guard(Some(not(eq(x, 1))));
    assert!(query(&s, 1));
    assert!(!query(&s, 2));
    s.rollback_transaction(arm);
    assert!(!query(&s, 1));
}
