//! 只对未加强的完整查询延迟启动 Z3。原上下文和模型始终归调用线程所有。
use super::*;
use crate::executor::program_control;
use crate::smt::{query::HEAVY_QUERIES, sat::Pipeline, Config};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;

pub(super) const DELAY: Duration = Duration::from_secs(5);

struct CancelOnDrop<'a>(&'a AtomicBool);
impl Drop for CancelOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

// 返回值的第二项表示增量会话能否继续使用。被取消的会话连同目标层一起释放。
pub(super) unsafe fn search(
    query: &sat::Lowering<'_>,
    session: &mut Session,
    complete: bool,
    roots: impl FnOnce() -> Vec<Z3_ast>,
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
        let worker = scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            #[cfg(test)]
            if force {
                TEST_WAIT_FOR_Z3.set(Some(gate));
            }
            let result = search.solve();
            drop(finished);
            result
        });
        // 原上下文上的准备工作若异常展开，也必须让作用域内的搜索退出。
        let guard = CancelOnDrop(&cancel);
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
    roots: impl FnOnce() -> Vec<Z3_ast>,
    until: Option<Instant>,
    cancel: &AtomicBool,
    wait: mpsc::Receiver<()>,
    delay: Duration,
) -> Option<Z3_lbool> {
    if until.is_some_and(|end| end.saturating_duration_since(Instant::now()) <= delay)
        || wait.recv_timeout(delay) != Err(RecvTimeoutError::Timeout)
        || cancel.load(Ordering::Acquire)
        || sat::interrupted(until)
    {
        return None;
    }
    let _permit = HEAVY_QUERIES.try_acquire()?;
    let isolated = Context::new(Config::new());
    let ctx = isolated.z3_ctx;
    let root = sat::conjunction(source.z3_ctx, &roots());
    let copied = Z3_translate(source.z3_ctx, root, ctx);
    if sat::interrupted(until) {
        return None;
    }
    assert!(!copied.is_null(), "复制完整查询失败");
    let formula = witness_shadow::owned_ast(&isolated, copied);
    // QF_ABV 在 Z3 中使用 qfaufbv。把读写展开直接绑定到前置化简，避免修改进程全局配置。
    let simplify = Pipeline::retain(ctx, Z3_mk_tactic(ctx, c"simplify".as_ptr()));
    let params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    for name in [c"blast_select_store", c"expand_select_ite", c"elim_and", c"local_ctx", c"pull_cheap_ite"] {
        Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, name.as_ptr()), true);
    }
    let simplify = Pipeline::retain(ctx, Z3_tactic_using_params(ctx, simplify.1, params));
    Z3_params_dec_ref(ctx, params);
    let solve = Pipeline::retain(ctx, Z3_mk_tactic(ctx, c"qfaufbv".as_ptr()));
    let pipeline = Pipeline::retain(ctx, Z3_tactic_and_then(ctx, simplify.1, solve.1));
    let solver = Z3_mk_solver_from_tactic(ctx, pipeline.1);
    Z3_solver_inc_ref(ctx, solver);
    let solver = witness_shadow::LocalSolver { ctx: &isolated, solver };
    Z3_solver_assert(ctx, solver.solver, formula.z3_ast);
    if wait.try_recv() != Err(mpsc::TryRecvError::Empty) || cancel.load(Ordering::Acquire) || sat::interrupted(until) {
        return None;
    }

    // 外层调用的看门线程仍守护原上下文。这里只允许向新上下文发出中断，
    // 直至原生检查退出，防止进入资源作用域时清掉先到的取消信号。
    let interrupt = z3_timeout::Z3InterruptHandle::from_context(ctx);
    let checks = program_control::checks_enabled();
    let stopped = AtomicBool::new(false);
    let done = &stopped;
    let answer = std::thread::scope(|scope| {
        scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            while !done.load(Ordering::Acquire) {
                if cancel.load(Ordering::Acquire)
                    || sat::interrupted(until)
                    || wait.recv_timeout(Duration::from_millis(1)) != Err(RecvTimeoutError::Timeout)
                {
                    interrupt.interrupt();
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
        });
        let _stop = CancelOnDrop(done);
        z3_timeout::count_native_check();
        let answer = Z3_solver_check(ctx, solver.solver);
        if answer == Z3_L_FALSE {
            cancel.store(true, Ordering::Release);
        }
        answer
    });
    Some(answer)
}
