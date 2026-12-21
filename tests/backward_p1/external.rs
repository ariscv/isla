use super::fixture::*;
use isla::isarch::fuzz::{backward::BackwardChainOutcome::*, certify_corpus_parallel, Classification};
use isla_lib::{
    error::{ExecError, SmtError, Z3QueryFailure, Z3Timeout},
    executor::{
        path_cache::Facts,
        samples::{CertifyFatal, CertifyOutcome, JudgeReject, UnknownReason},
    },
    smt::{Config, Context, Model, SmtResult, Solver},
    source_loc::SourceLoc,
};
use std::{collections::BTreeMap, time::Duration};

#[test]
fn r06_内部求解器错误不隔离外部链() {
    let mut corpus = vec![chain(1)];
    let mut rejected = BTreeMap::new();
    let result = certify_corpus_parallel::<(), _, _, _>(
        &mut corpus,
        true,
        &mut rejected,
        1,
        || (),
        |_, _| CertifyOutcome::from_error(ExecError::Z3Error("求解器内部错误".into())),
    );
    assert!(
        matches!(result,CancelledOrError(CertifyFatal::Internal(ExecError::Z3Error(msg))) if msg=="求解器内部错误")
    );
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [1]);
}

#[test]
fn r16_原地认证回调产生的类型错误必须原样上报() {
    let dag = Dag::new();
    let p = dag.path("P", 101, P, |_, _| {});
    let mut corpus = vec![chain(16)];
    let mut rejected = BTreeMap::new();
    let at = SourceLoc::new(3, 17, 4, 17, 9);
    let shared = &dag.shared;
    let outcome = certify_corpus_parallel(
        &mut corpus,
        true,
        &mut rejected,
        2,
        || Context::new(Config::for_model()),
        |ctx, input| {
            let mut solver = Solver::from_checkpoint(ctx, p.checkpoint.clone());
            assert!(matches!(solver.check_sat(loc()), SmtResult::Sat));
            let mut witness = p.path.materialize(&mut Model::new(&solver), shared, "fork", 101, Some(9)).unwrap();
            witness.sample_id = input.sample_id;
            witness.clause_id.clone_from(&input.clause_id);
            let facts =
                Facts { proof_version: None, guard_unique: false, post_unique: false, simple_pre: false }.into();
            p.path.certify_materialized_typed(
                &mut solver,
                shared,
                witness,
                String::new(),
                &p.records,
                101,
                Some(&facts),
                |_, _| Err(ExecError::Type("内部状态类型不匹配".into(), at)),
            )
        },
    );
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [16]);
    assert!(
        matches!(outcome,CancelledOrError(CertifyFatal::Internal(ExecError::Type(msg,actual))) if msg=="内部状态类型不匹配" && actual==at)
    );
}

#[test]
fn r23_软超时未决且不隔离样本() {
    let mut corpus = vec![chain(1)];
    let mut rejected = BTreeMap::new();
    let outcome = certify_corpus_parallel::<(), _, _, _>(
        &mut corpus,
        true,
        &mut rejected,
        1,
        || (),
        |_, _| {
            CertifyOutcome::from_error(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(Z3QueryFailure {
                reason: "timeout".into(),
                purpose: "外部语料认证",
                source_loc: loc(),
                wall: Duration::from_millis(1),
                limit: Some(Duration::from_millis(1)),
            }))))
        },
    );
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [1]);
    assert!(matches!(outcome, Unknown(UnknownReason::SoftTimeout)));
}

#[test]
fn 明确拒绝只隔离对应的外部链() {
    let mut corpus = vec![chain(41), chain(42)];
    let mut rejected = BTreeMap::new();
    let outcome = certify_corpus_parallel(
        &mut corpus,
        true,
        &mut rejected,
        2,
        || {
            let mut dag = Dag::new();
            dag.add(vec![dag.path("P", 101, P, |_, _| {})]);
            dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
            dag
        },
        |dag, input| match input.sample_id {
            41 => dag.query().certify(input, Classification::ExternalCorpus),
            42 => Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch)),
            _ => unreachable!(),
        },
    );
    let Sat(rows) = outcome else { panic!("明确拒绝不应中止其他条目，隔离记录为 {rejected:?}") };
    assert_eq!(rows.iter().map(|row| row.sample_id).collect::<Vec<_>>(), [41]);
    assert!(rows[0].sample.shadow.as_ref().unwrap().chain_is_certified());
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [41]);
    assert_eq!(rejected.keys().copied().collect::<Vec<_>>(), [42]);
    assert_eq!(rejected[&42]["sample_id"], 42);
}
