//! Bitwuzla 的预处理和位爆破可能长时间不轮询停止回调。每个调用线程只允许一个
//! 原生搜索在途，交付会话和等候结果共用同一截止时间，过期任务不能排队。
use super::*;
use crate::executor::program_control;
use crossbeam::channel::{bounded, RecvTimeoutError, SendTimeoutError, Sender};
use std::thread;

struct Job {
    session: replay::Completed,
    checks: bool,
    reply: Sender<(replay::Completed, u32)>,
    #[cfg(test)]
    gate: Option<std::sync::mpsc::Receiver<()>>,
}

struct Worker {
    jobs: Option<Sender<Job>>,
    thread: Option<thread::JoinHandle<()>>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        drop(self.jobs.take());
        self.thread.take().unwrap().join().expect("Bitwuzla 可选证明线程异常退出");
    }
}

thread_local! {
    static WORKER: Worker = {
        let (jobs, pending) = bounded::<Job>(0);
        let thread = thread::Builder::new().name("isla-bitwuzla".into()).spawn(move || {
            for job in pending {
                let _checks = program_control::CheckScope::enter(job.checks);
                #[cfg(test)]
                if let Some(gate) = job.gate {
                    gate.recv_timeout(std::time::Duration::from_secs(5)).unwrap();
                }
                // 只操作独占的 Bitwuzla 会话。Z3 指针仅是翻译表的键，线程不解引用。
                let session = &job.session.0;
                let result = if session.interrupt.stopped() {
                    BITWUZLA_UNKNOWN
                } else {
                    unsafe { bitwuzla_check_sat(session.solver) }
                };
                // 调用方已到期时，连同未撤销的目标层一起在此处释放。
                let _ = job.reply.send((job.session, result));
            }
        }).unwrap();
        Worker { jobs: Some(jobs), thread: Some(thread) }
    };
}

pub(super) fn solve(session: Session, until: Instant) -> Option<(Session, u32)> {
    let (reply, answer) = bounded(0);
    let job = Job {
        session: replay::Completed(session),
        checks: program_control::checks_enabled(),
        reply,
        #[cfg(test)]
        gate: TEST_START_SEARCH.take(),
    };
    match WORKER.with(|worker| worker.jobs.as_ref().unwrap().send_deadline(job, until)) {
        Ok(()) => (),
        Err(SendTimeoutError::Timeout(_)) => return None,
        Err(SendTimeoutError::Disconnected(_)) => panic!("Bitwuzla 可选证明线程已退出"),
    }
    match answer.recv_deadline(until) {
        Ok((session, result)) => Some((session.0, result)),
        Err(RecvTimeoutError::Timeout) => None,
        Err(RecvTimeoutError::Disconnected) => panic!("Bitwuzla 可选证明线程未返回结果"),
    }
}
