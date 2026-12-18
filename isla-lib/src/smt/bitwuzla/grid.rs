//! 只在调用线程直译子目标。各工作线程独占一次原生检查，不访问 Z3 上下文。
use super::*;
use crate::executor::program_control;
use crate::smt::query::{partition::Outcome, QueryPermit, HEAVY_QUERIES};
use std::sync::mpsc;
use std::time::Duration;

#[cfg(test)]
thread_local! {
    pub(in crate::smt) static TEST_GRID_START: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
}

pub(in crate::smt) unsafe fn refute_grid<'ctx>(
    ctx: &'ctx Context,
    cells: &[Ast<'_>],
    until: Instant,
    info: SourceLoc,
    permit: QueryPermit<'static>,
) -> Outcome<'ctx> {
    assert!(!cells.is_empty());
    let checks = program_control::checks_enabled();
    let cancel = Arc::new(AtomicBool::new(false));
    let stopped = || exact_done() || sat::interrupted(Some(until)) || cancel.load(Ordering::Acquire);
    std::thread::scope(|scope| {
        let _guard = CancelOnDrop(&cancel);
        let (send, receive) = mpsc::channel();
        #[cfg(test)]
        let mut on_start = TEST_GRID_START.take();
        let mut first = Some(permit);
        let mut active = 0;
        let mut next = 0;
        while next < cells.len() || active > 0 {
            if stopped() {
                return Outcome::Unknown;
            }
            if next < cells.len() {
                if let Some(permit) = first.take().or_else(|| HEAVY_QUERIES.try_acquire()) {
                    let interrupt = Interrupt { until: Some(until), cancel: Some(cancel.clone()) };
                    let mut session = Session::with_abstraction(None, interrupt, false);
                    if !session.assert_roots(ctx.z3_ctx, [cells[next].z3_ast].into_iter()) {
                        return Outcome::Unknown;
                    }
                    // 与整式重放相同，移交整个会话，工作线程释放它后再归还额度。
                    let job = replay::Completed(session);
                    let notify = send.clone();
                    #[cfg(test)]
                    let wait_for_cancel = on_start.is_some();
                    let interrupted = &cancel;
                    scope.spawn(move || {
                        // 工作线程异常退出也要通知主线程，避免等待永远不会发送的结果。
                        let guard = CancelOnDrop(interrupted);
                        let _checks = program_control::CheckScope::enter(checks);
                        #[cfg(test)]
                        if wait_for_cancel {
                            while !job.0.interrupt.stopped() {
                                std::thread::yield_now();
                            }
                        }
                        let start = Instant::now();
                        z3_timeout::count_native_check();
                        let result = bitwuzla_check_sat(job.0.solver);
                        let elapsed = start.elapsed();
                        let candidate = (result == BITWUZLA_SAT).then_some((job, permit));
                        let _ = notify.send((result, elapsed, candidate));
                        std::mem::forget(guard);
                    });
                    next += 1;
                    active += 1;
                    #[cfg(test)]
                    if active == 2 {
                        if let Some(start) = on_start.take() {
                            start();
                        }
                    }
                    continue;
                }
            }
            if active == 0 {
                return Outcome::Unknown;
            }
            // 原式胜出会唤醒看门线程，但这里没有登记 Z3 调用。定期检查并撤销所有子格。
            let wait = Duration::from_millis(10).min(until.saturating_duration_since(Instant::now()));
            if let Ok((result, elapsed, candidate)) = receive.recv_timeout(wait) {
                z3_timeout::record_path_smt_call(SmtOperation::CheckSat, info, elapsed, false);
                #[cfg(test)]
                eprintln!(
                    "进位分区子格 {:?} {elapsed:?}",
                    match result {
                        BITWUZLA_UNSAT => "UNSAT",
                        BITWUZLA_SAT => "SAT",
                        _ => "未知",
                    }
                );
                if let Some((session, _permit)) = candidate {
                    // 子格可能已经消去等式、丢弃局部前提。这里只取自由常量的候选解释，
                    // 未出现的输入留给完整查询补全。数组的默认值和写链也必须一起保留。
                    cancel.store(true, Ordering::Release);
                    let mut locks = Vec::new();
                    for &node in &session.0.translated.applications {
                        if exact_done() || sat::interrupted(Some(until)) {
                            return Outcome::Unknown;
                        }
                        let app = rewrite::ast_as_app_unchecked(ctx.z3_ctx, node);
                        if Z3_get_app_num_args(ctx.z3_ctx, app) == 0 {
                            locks.push(witness_shadow::owned_ast(ctx, node).mk_eq(&session.0.value(ctx, node)));
                        }
                    }
                    return Outcome::Candidate(locks);
                }
                if result != BITWUZLA_UNSAT {
                    return Outcome::Unknown;
                }
                active -= 1;
            }
        }
        if stopped() {
            Outcome::Unknown
        } else {
            Outcome::Unsat
        }
    })
}
