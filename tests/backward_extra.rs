//! 补充覆盖第一期安装权限和不可满足证明边界。
#![cfg(feature = "fuzz-shadow")]
#[allow(dead_code)]
#[path = "backward_p1/fixture.rs"]
mod fixture;
use fixture::*;
use isla::isarch::{
    fuzz::{backward::BackwardChainOutcome, Classification},
    path_cache::ResidentCache,
    resident::{ClauseCoverage, ClausePositionCoverage, PathPositionSemantics},
};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::samples::{CertifyOutcome, JudgeReject, UnknownReason},
    ir::Val,
};
use std::collections::BTreeMap;

#[test]
fn 只读区域禁止同值纯标签写() {
    let mut dag = Dag::new();
    dag.isa.platform.regions[1].attributes.writable = false;
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        write(solver, path, A, 0, 0, Some(Val::Bits(B64::new(1, 1))));
    })]);
    let mut input = sample("P", 101, P);
    input.pre_tags.insert(A, true);
    input.post_tags.insert(A, true);
    for mode in [Classification::Certified, Classification::Fast] {
        assert!(matches!(
            dag.query().certify(&input, mode),
            Ok(CertifyOutcome::Rejected(JudgeReject::UninstallableLayout))
        ));
    }
}

#[test]
fn 前导无解时仍核对后缀空子句覆盖() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x10)]);
    let mut coverage = ClauseCoverage::complete(0);
    coverage.position = PathPositionSemantics::Fixed { pc: PC };
    let entry = BTreeMap::from([("PC".into(), bv(PC)), ("nextPC".into(), bv(PC + 4))]);
    dag.caches.push(ResidentCache::from_clause(
        "old".into(),
        ClausePositionCoverage { coverage, entry },
        vec![],
        vec![],
    ));
    assert!(matches!(
        dag.query().prepend("P", &q, None),
        BackwardChainOutcome::Unknown(UnknownReason::IncompleteCoverage)
    ));
}

#[test]
fn 零字节标签写缺失提交条件寄存器时不能使用快档证明() {
    use isla_lib::smt::smtlib::{Exp, Ty};
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let g = solver.declare_const(Ty::Bool, loc());
        path.pre.insert("x1".into(), Val::Symbolic(g));
        write(solver, path, A, 0, 0, Some(Val::Bits(B64::new(1, 1))));
        path.memory_guards.insert(0, Exp::Var(g));
    })]);
    let input = sample("P", 101, P);
    for mode in [Classification::Fast, Classification::Certified] {
        assert!(matches!(dag.query().certify(&input, mode), Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput))));
    }
}
