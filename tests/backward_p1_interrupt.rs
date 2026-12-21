//! 进程停止信号影响所有线程，单独运行以免中断其他夹具的求解器。
use isla::isarch::fuzz::{backward::BackwardChainOutcome::*, certify_corpus_parallel};
use isla_lib::executor::samples::{CertifyFatal, CertifyOutcome};
use std::{collections::BTreeMap, sync::Mutex};
#[path = "backward_p1/fixture.rs"]
#[allow(dead_code)]
mod fixture;
use isla_lib::{
    error::ExecError,
    executor::program_control::{self, CheckScope, ProgramControl},
    smt::with_interruptible_query,
};
use std::time::Duration;

// 每次安装均独占进程级信号。断言失败前释放控制器和锁。
static CONTROL: Mutex<()> = Mutex::new(());
#[test]
fn r24_查询退出时停止信号不得改写已产生的内部错误() {
    let lock = CONTROL.lock().unwrap();
    let control = ProgramControl::install();
    let scope = CheckScope::enter(true);
    let actual = with_interruptible_query::<()>(Duration::from_secs(1), || {
        let original = ExecError::Z3Error("查询的原始错误".into());
        program_control::cancel_internal();
        assert_eq!(program_control::stopping(), true);
        Err(original)
    });
    drop(scope);
    drop(control);
    drop(lock);
    assert!(matches!(&actual, Err(ExecError::Z3Error(msg)) if msg == "查询的原始错误"), "收到 {actual:?}");
}

#[test]
fn r24_并行停止不得掩盖第二个任务的原始错误() {
    let lock = CONTROL.lock().unwrap();
    let control = ProgramControl::install();
    let mut corpus = vec![fixture::chain(1), fixture::chain(2)];
    let mut rejected = BTreeMap::new();
    let (entered, ready) = crossbeam::channel::bounded(1);
    let (stop, stopped) = crossbeam::channel::bounded(1);
    let outcome = certify_corpus_parallel::<(), _, _, _>(
        &mut corpus,
        true,
        &mut rejected,
        2,
        || (),
        |_, input| match input.sample_id {
            1 => {
                entered.send(()).unwrap();
                stopped.recv_timeout(Duration::from_secs(90)).expect("等待第二个任务取消");
                assert!(program_control::stopping());
                Err(CertifyFatal::Stopped)
            }
            2 => {
                ready.recv_timeout(Duration::from_secs(90)).expect("等待第一个任务进入认证");
                let original = ExecError::Z3Error("第二个任务的原始错误".into());
                program_control::cancel_internal();
                assert_eq!(program_control::reason(), Some("internal-error"));
                stop.send(()).unwrap();
                Err(CertifyFatal::Internal(original))
            }
            _ => unreachable!(),
        },
    );
    drop(control);
    drop(lock);
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus.iter().map(|s| s.sample_id).collect::<Vec<_>>(), [1, 2]);
    assert!(
        matches!(outcome, CancelledOrError(CertifyFatal::Internal(ExecError::Z3Error(msg))) if msg=="第二个任务的原始错误")
    );
}

#[test]
fn 单独全局停止不隔离条目() {
    let lock = CONTROL.lock().unwrap();
    let control = ProgramControl::install();
    let mut corpus = vec![fixture::chain(24)];
    let mut rejected = BTreeMap::new();
    let outcome = certify_corpus_parallel(
        &mut corpus,
        true,
        &mut rejected,
        1,
        || (),
        |_, input| {
            program_control::cancel_internal();
            assert!(program_control::stopping());
            Ok(CertifyOutcome::Accepted(input.sample_id))
        },
    );
    drop(control);
    drop(lock);
    assert_eq!(rejected.len(), 0);
    assert_eq!(corpus[0].sample_id, 24);
    assert!(matches!(outcome, CancelledOrError(CertifyFatal::Stopped)));
}

#[test]
fn 全局停止优先于尚有候选时的零预算() {
    let lock = CONTROL.lock().unwrap();
    let mut dag = fixture::Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    let mut query = dag.query();
    let control = ProgramControl::install();
    let scope = CheckScope::enter(true);
    program_control::cancel_internal();
    assert!(program_control::stopping());
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| query.prepend("P", &q, Some(0))));
    drop(scope);
    drop(control);
    drop(lock);
    let outcome = outcome.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
    assert!(matches!(outcome, CancelledOrError(CertifyFatal::Stopped)));
}
