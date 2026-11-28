use super::*;
use crate::bitvector::b64::B64;
use crate::smt::{Config, Context};

#[test]
fn loop_control_domains_group_equal_values_and_filter_by_parent() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let a = solver.declare_const(smtlib::Ty::Bool, info);
    let b = solver.declare_const(smtlib::Ty::Bool, info);
    let c = solver.declare_const(smtlib::Ty::Bool, info);
    let guard = |sym, x, y| Val::Guarded(sym, Box::new((x, y)));
    let count = guard(a, guard(b, Val::I64(1), Val::I64(4)), guard(c, Val::I64(4), Val::I64(2)));
    let candidates = domain(&count, &Ty::I64, &mut solver, info).unwrap().unwrap();
    assert_eq!(candidates.iter().map(|v| v.value.clone()).collect::<Vec<_>>(), [Val::I64(1), Val::I64(2), Val::I64(4)]);
    for (index, x) in candidates.iter().enumerate() {
        for y in &candidates[index + 1..] {
            let intersection = smtlib::Exp::And(Box::new(x.guard.clone()), Box::new(y.guard.clone()));
            assert_eq!(solver.check_sat_with(&intersection, info), SmtResult::Unsat);
        }
    }
    let missing = candidates.into_iter().fold(smtlib::Exp::Bool(true), |remaining, part| {
        smtlib::Exp::And(Box::new(remaining), Box::new(smtlib::Exp::Not(Box::new(part.guard))))
    });
    assert_eq!(solver.check_sat_with(&missing, info), SmtResult::Unsat);
    solver.assert(smtlib::Exp::Var(a));
    let candidates = domain(&count, &Ty::I64, &mut solver, info).unwrap().unwrap();
    assert_eq!(candidates.iter().map(|v| v.value.clone()).collect::<Vec<_>>(), [Val::I64(1), Val::I64(4)]);
    solver.assert(smtlib::Exp::Not(Box::new(smtlib::Exp::Var(b))));
    let candidates = domain(&count, &Ty::I64, &mut solver, info).unwrap().unwrap();
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].value, Val::I64(4));
}

#[test]
fn loop_control_domains_keep_signed_integer_and_bitvector_types() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let cfg = Config::new();
    let ctx = Context::new(cfg);
    let mut solver = Solver::<B64>::new(&ctx);
    let info = SourceLoc::unknown();
    let flag = solver.declare_const(smtlib::Ty::Bool, info);
    let free = solver.declare_const(smtlib::Ty::BitVec(64), info);
    assert!(domain(&Val::Symbolic(free), &Ty::I64, &mut solver, info).unwrap().is_none());
    let both = Val::Guarded(flag, Box::new((Val::I128(-1), Val::I128(1))));
    let found = domain(&both, &Ty::I128, &mut solver, info).unwrap().unwrap();
    assert!(found.iter().any(|part| part.value == Val::I128(-1)));
    for width in [2, 32, 64] {
        let symbol = solver.define_const(
            smtlib::Exp::Ite(
                Box::new(smtlib::Exp::Var(flag)),
                Box::new(smtlib::Exp::Bits64(B64::new(1, width))),
                Box::new(smtlib::Exp::Bits64(B64::new(2, width))),
            ),
            info,
        );
        let found = domain(&Val::Symbolic(symbol), &Ty::Bits(width), &mut solver, info).unwrap().unwrap();
        assert_eq!(
            found.iter().map(|part| part.value.clone()).collect::<Vec<_>>(),
            [Val::Bits(B64::new(1, width)), Val::Bits(B64::new(2, width))]
        );
    }
}

#[test]
fn loop_control_retry_keeps_the_last_value_after_symbol_rename() {
    let a = Sym::from_u32(9);
    let b = Sym::from_u32(10);
    let candidates = vec![
        Candidate { value: Val::<B64>::I64(1), guard: Var(a), choices: HashMap::new() },
        Candidate { value: Val::I64(2), guard: Var(b), choices: HashMap::from([(b, true)]) },
        Candidate { value: Val::I64(4), guard: Not(Box::new(Var(b))), choices: HashMap::from([(b, false)]) },
    ];
    let mut retry = Retry {
        function: Name::from_u32(100),
        pc: 4,
        depth: 2,
        target: Target::Local(Name::from_u32(101)),
        info: SourceLoc::unknown(),
        first: 0,
        end: candidates.len(),
        candidates: candidates.into(),
    };
    retry.restrict(false);
    assert_eq!(retry.guard(), Var(b));
    let renamed = Sym::from_u32(30);
    retry.remap(&crate::smt::SymRemap::from_pairs([(b, renamed)]));
    assert_eq!(retry.guard(), Var(renamed));
    let mut selected = retry.clone();
    selected.restrict(true);
    retry.restrict(false);
    assert_eq!(retry.end - retry.first, 1);
    assert_eq!(retry.candidates[retry.first].value, Val::I64(4));
    assert_eq!(selected.candidates[selected.first].value, Val::I64(2));
}
