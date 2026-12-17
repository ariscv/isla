//! 只对未加强的完整查询延迟启动 Z3。原上下文和模型始终归调用线程所有。
mod isolated;

use super::*;
use crate::executor::program_control;
use crate::smt::{dump, query::HEAVY_QUERIES};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;

pub(super) const DELAY: Duration = Duration::from_secs(5);

// 返回值的第二项表示增量会话能否继续使用。被取消的会话连同目标层一起释放。
pub(super) unsafe fn search(
    query: &sat::Lowering<'_>,
    session: &mut Session,
    complete: bool,
    roots: impl Iterator<Item = Z3_ast>,
) -> (Z3_lbool, bool) {
    let until = session.interrupt.until;
    #[cfg(test)]
    let force = TEST_RACE_NOW.take();
    let delay = DELAY;
    #[cfg(test)]
    let delay = if force { Duration::ZERO } else { delay };
    if !complete || until.is_some_and(|end| end.saturating_duration_since(Instant::now()) <= delay) {
        return (finish(query, session, bitwuzla_check_sat(session.solver), &session.interrupt), true);
    }

    let cancel = match &session.interrupt.cancel {
        Some(flag) => flag.clone(),
        None => {
            let flag = Arc::new(AtomicBool::new(false));
            session.interrupt = Interrupt { until, cancel: Some(flag.clone()) }.register(session.solver);
            flag
        }
    };
    let checks = program_control::checks_enabled();
    let search = Search(&mut session.solver);
    let (result, proof) = std::thread::scope(|scope| {
        let (finished, wait) = mpsc::channel();
        #[cfg(test)]
        let (release, gate) = mpsc::channel();
        #[cfg(test)]
        let started = TEST_RACE_STARTED.with_borrow(Clone::clone);
        // 原上下文上的准备工作若异常展开，也必须让作用域内的搜索退出。
        let guard = CancelOnDrop(&cancel);
        let worker = scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            #[cfg(test)]
            if force {
                TEST_RACE_STARTED.replace(started);
                TEST_WAIT_FOR_Z3.set(Some(gate));
            }
            let result = search.solve();
            drop(finished);
            result
        });
        let proof = refute(query.ctx, roots, until, &cancel, wait, delay);
        #[cfg(test)]
        let _ = release.send(());
        let result = worker.join().expect("Bitwuzla 查询线程异常退出");
        std::mem::forget(guard);
        (result, proof)
    });
    #[cfg(test)]
    if let Some(proof) = proof {
        let mut results = TEST_Z3_RESULTS.take();
        results.push((proof, result == BITWUZLA_UNKNOWN));
        TEST_Z3_RESULTS.set(results);
    }
    if proof == Some(Z3_L_FALSE) {
        assert_ne!(result, BITWUZLA_SAT, "完整查询的 Bitwuzla 见证与 Z3 反证冲突");
        return (finish(query, session, BITWUZLA_UNSAT, &Interrupt { until, cancel: None }), false);
    }
    (finish(query, session, result, &session.interrupt), true)
}

pub(super) unsafe fn refute(
    source: &Context,
    roots: impl Iterator<Item = Z3_ast>,
    until: Option<Instant>,
    cancel: &AtomicBool,
    wait: mpsc::Receiver<()>,
    delay: Duration,
) -> Option<Z3_lbool> {
    if until.is_some_and(|end| end.saturating_duration_since(Instant::now()) <= delay) {
        return None;
    }
    let mut interval = delay;
    let _permit = loop {
        if wait.recv_timeout(interval) != Err(RecvTimeoutError::Timeout)
            || cancel.load(Ordering::Acquire)
            || sat::interrupted(until)
        {
            return None;
        }
        if let Some(permit) = HEAVY_QUERIES.try_acquire() {
            break permit;
        }
        #[cfg(test)]
        if let Some(waiting) = crate::smt::query::TEST_ADMISSION_WAITING.take() {
            waiting.send(()).unwrap();
        }
        // 额度暂满时仍由原式完成通知唤醒，重试不得越过本次查询的截止时间。
        interval = Duration::from_millis(100);
        if let Some(end) = until {
            interval = interval.min(end.saturating_duration_since(Instant::now()));
        }
    };
    let canceled = || {
        cancel.load(Ordering::Acquire) || sat::interrupted(until) || wait.try_recv() != Err(mpsc::TryRecvError::Empty)
    };
    // roots 已按顺序包含整式断言和本次假设。导出期间只有调用线程访问原上下文。
    let roots: Vec<_> = roots.collect();
    if canceled() {
        return None;
    }
    let text = dump::benchmark_to_smt2(source.z3_ctx, &roots, &[]);
    #[cfg(test)]
    if let Some(after_export) = TEST_AFTER_EXPORT.take() {
        after_export();
    }
    if canceled() {
        return None;
    }
    let isolated = isolated::Context::new();
    if canceled() {
        return None;
    }

    // 外层调用的看门线程仍守护原上下文。这里只允许向新上下文发出中断，
    // 直至原生检查退出，防止进入资源作用域时清掉先到的取消信号。
    let interrupt = isolated.interrupt_handle();
    let checks = program_control::checks_enabled();
    let stopped = AtomicBool::new(false);
    let done = &stopped;
    let mut interrupted = false;
    let aborted = &mut interrupted;
    let answer = std::thread::scope(|scope| {
        let _stop = CancelOnDrop(done);
        scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            while !done.load(Ordering::Acquire) {
                if cancel.load(Ordering::Acquire)
                    || sat::interrupted(until)
                    || wait.recv_timeout(Duration::from_millis(1)) != Err(RecvTimeoutError::Timeout)
                {
                    *aborted = true;
                    interrupt.interrupt();
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
        });
        z3_timeout::count_native_check();
        #[cfg(test)]
        if let Some(started) = TEST_RACE_STARTED.take() {
            started.send(()).unwrap();
        }
        isolated.eval(&text)
    });
    if interrupted || cancel.load(Ordering::Acquire) || sat::interrupted(until) {
        return Some(Z3_L_UNDEF);
    }
    if answer == Z3_L_FALSE {
        cancel.store(true, Ordering::Release);
    }
    Some(answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::{query::tests::parse_assertion, Config};

    #[test]
    fn export_preserves_arrays_functions_and_indexed_operators() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::export_preserves_arrays_functions_and_indexed_operators"
        )) {
            return;
        }
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(
                &ctx,
                c"
                (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
                (declare-fun f ((_ BitVec 8)) (_ BitVec 128))
                (assert (and (= (f #x03) #x123456789abcdef0123456789abcdef0)
                    (= ((_ extract 15 8) (f (select (store a #x01 #x03) #x01))) #xde)
                    (distinct #x01 #x02 #x03)))",
            );
            let (finished, wait) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            assert_eq!(refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO), Some(Z3_L_TRUE));
            assert!(!cancel.load(Ordering::Acquire));
            drop(finished);
        }
    }

    #[test]
    fn eval_requires_one_exact_result() {
        for (script, expected) in [
            ("(assert false)(check-sat)", Z3_L_FALSE),
            ("(check-sat)", Z3_L_TRUE),
            ("(assert false)(check-sat)(check-sat)", Z3_L_UNDEF),
            ("(echo \"unknown\")", Z3_L_UNDEF),
            ("(echo \"unsat extra\")", Z3_L_UNDEF),
            ("(assert missing)(assert false)(check-sat)", Z3_L_UNDEF),
            ("", Z3_L_UNDEF),
        ] {
            assert_eq!(isolated::Context::new().eval(script), expected, "{script:?}");
        }
    }

    #[test]
    fn concurrent_eval_leaves_host_parameters_unchanged() {
        if !crate::run_in_test_process(concat!(module_path!(), "::concurrent_eval_leaves_host_parameters_unchanged")) {
            return;
        }
        let check_host = || {
            let _lock = crate::smt::Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
            unsafe {
                assert!(crate::smt::z3_global_bool(c"ctrl_c"));
                assert!(!crate::smt::z3_global_bool(c"rewriter.blast_select_store"));
            }
        };
        check_host();
        let gate = std::sync::Barrier::new(crate::smt::query::HEAVY_QUERY_CAPACITY);
        std::thread::scope(|scope| {
            for _ in 0..crate::smt::query::HEAVY_QUERY_CAPACITY {
                scope.spawn(|| {
                    gate.wait();
                    for _ in 0..16 {
                        let ctx = isolated::Context::new();
                        check_host();
                        assert_eq!(
                            ctx.eval(
                                "(declare-const x (_ BitVec 8))
                                 (assert (= (bvmul x x) #x03))(check-sat)"
                            ),
                            Z3_L_FALSE
                        );
                    }
                });
            }
        });
        check_host();
    }

    #[test]
    fn peer_finishes_during_export_or_eval() {
        if !crate::run_in_test_process(concat!(module_path!(), "::peer_finishes_during_export_or_eval")) {
            return;
        }
        let ctx = Context::new(Config::new());
        unsafe {
            libc::alarm(15);
            let root = parse_assertion(
                &ctx,
                c"(declare-const x (_ BitVec 128)) (declare-const y (_ BitVec 128))
                (assert (and (bvugt x (_ bv1 128)) (bvugt y (_ bv1 128))
                (= (bvmul ((_ zero_extend 128) x) ((_ zero_extend 128) y))
                   (_ bv170141183460469231731687303715884105727 256))))",
            );
            let cancel = AtomicBool::new(false);
            let (finished, wait) = mpsc::channel();
            TEST_AFTER_EXPORT.set(Some(Box::new(move || drop(finished))));
            assert_eq!(refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO), None);

            let (finished, wait) = mpsc::channel();
            let (started, ready) = mpsc::channel();
            TEST_RACE_STARTED.replace(Some(started));
            std::thread::scope(|scope| {
                let peer = scope.spawn(move || {
                    ready.recv().unwrap();
                    std::thread::sleep(Duration::from_millis(50));
                    drop(finished);
                    Instant::now()
                });
                assert_eq!(
                    refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO),
                    Some(Z3_L_UNDEF)
                );
                assert!(peer.join().unwrap().elapsed() < Duration::from_secs(2));
            });
            assert!(!cancel.load(Ordering::Acquire));
            libc::alarm(0);
        }
    }
}
