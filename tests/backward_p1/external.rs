use super::fixture::*;
use isla::isarch::fuzz::backward::{certify_corpus, BackwardChainOutcome::*};
use isla_lib::{
    error::{ExecError, SmtError, Z3QueryFailure, Z3Timeout},
    executor::{
        path_cache::Facts,
        samples::{CertifyFatal, Sample, ShadowSpec, UnknownReason},
    },
    smt::{Model, SmtResult, Solver},
};
use std::{collections::BTreeMap, time::Duration};

fn chain(id: u64) -> Sample {
    let mut input = sample("P", 101, P);
    input.sample_id = id;
    input.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![Q.to_le_bytes().to_vec()],
        ..Default::default()
    });
    input.post_registers.insert("PC".into(), bits(PC + 4));
    input.post_registers.insert("nextPC".into(), bits(PC + 8));
    input
}

#[test]
fn r06_内部求解器错误不隔离外部链() {
    let mut corpus = vec![chain(1)];
    let mut rejected = BTreeMap::new();
    let result = certify_corpus(&mut corpus, &mut rejected, 1, |_| Err(ExecError::Z3Error("求解器内部错误".into())));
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
    let mut solver = Solver::from_checkpoint(&dag.context, p.checkpoint.clone());
    assert!(matches!(solver.check_sat(loc()), SmtResult::Sat));
    let input = p.path.materialize(&mut Model::new(&solver), &dag.shared, "fork", 101, Some(9)).unwrap();
    // 无可用的快速证明，必须进入包含回调的完整认证。
    let facts = Facts { guard_unique: false, post_unique: false, simple_pre: false }.into();
    let result = p.path.certify_materialized_typed(
        &mut solver,
        &dag.shared,
        input,
        String::new(),
        &p.records,
        101,
        &facts,
        |_, _| Err(ExecError::Type("内部状态类型不匹配".into(), loc())),
    );
    let Err(CertifyFatal::Internal(error)) = result else { panic!("原地认证须保留内部类型错误") };
    assert!(matches!(&error, ExecError::Type(msg, at) if msg == "内部状态类型不匹配" && *at == loc()));
    let outcome = certify_corpus(&mut vec![chain(1)], &mut BTreeMap::new(), 1, |_| Err(error.clone()));
    assert!(
        matches!(outcome,CancelledOrError(CertifyFatal::Internal(ExecError::Type(msg,at))) if msg=="内部状态类型不匹配" && at==loc())
    );
}

#[test]
fn r23_软超时未决且不隔离样本() {
    let mut corpus = vec![chain(1)];
    let mut rejected = BTreeMap::new();
    let outcome = certify_corpus(&mut corpus, &mut rejected, 1, |_| {
        Err(ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(Z3QueryFailure {
            reason: "timeout".into(),
            purpose: "外部语料认证",
            source_loc: loc(),
            wall: Duration::from_millis(1),
            limit: Some(Duration::from_millis(1)),
        }))))
    });
    assert!(matches!(outcome, Unknown(UnknownReason::SoftTimeout)));
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [1]);
}

#[test]
fn r24_并行收集时排在前面的停止不得掩盖原始错误() {
    let mut corpus = vec![chain(1), chain(2)];
    let mut rejected = BTreeMap::new();
    // 通过通道固定先后关系，不用睡眠模拟线程调度。
    let (stop, stopped) = crossbeam::channel::bounded(1);
    let outcome = certify_corpus(&mut corpus, &mut rejected, 2, |input| match input.sample_id {
        1 => {
            stopped.recv_timeout(Duration::from_secs(2)).expect("第二个任务应触发停止");
            Err(ExecError::ProgramStopped)
        }
        2 => {
            let error = ExecError::Z3Error("第二个任务的原始错误".into());
            stop.send(()).unwrap();
            Err(error)
        }
        _ => unreachable!(),
    });
    assert!(
        matches!(outcome,CancelledOrError(CertifyFatal::Internal(ExecError::Z3Error(msg))) if msg=="第二个任务的原始错误")
    );
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [1, 2]);
}
