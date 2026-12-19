//! Bitwuzla 的预处理和位爆破可能长时间不轮询停止回调。每个调用线程只允许一个
//! 原生搜索在途，交付会话和等候结果共用同一截止时间，过期任务不能排队。
use super::*;
use crate::executor::program_control;
use crate::smt::query::{QueryAdmission, QueryPermit, HEAVY_QUERY_CAPACITY};
use crossbeam::channel::{bounded, RecvTimeoutError, SendTimeoutError, Sender};
use std::sync::LazyLock;
use std::thread;

// 调用线程退出时可能仍在等待原生搜索，进程额度必须跟随会话，独立于探索线程和重型查询。
pub(super) static SEARCHES: LazyLock<QueryAdmission> = LazyLock::new(|| QueryAdmission::new(HEAVY_QUERY_CAPACITY));

#[cfg(test)]
static TEST_BLOCKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

struct Job {
    session: replay::Completed,
    permit: QueryPermit<'static>,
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
                    TEST_BLOCKED.fetch_add(1, Ordering::SeqCst);
                    gate.recv_timeout(std::time::Duration::from_secs(10)).unwrap();
                    TEST_BLOCKED.fetch_sub(1, Ordering::SeqCst);
                }
                // Completed 独占会话，交还前调用方不能并发访问。后台线程不调用 Z3 API，
                // 也不解引用翻译表中的 Z3 指针，即使调用方已销毁上下文也能释放会话。
                let session = &job.session.0;
                let result = if session.interrupt.stopped() {
                    BITWUZLA_UNKNOWN
                } else {
                    unsafe { bitwuzla_check_sat(session.solver) }
                };
                // 调用方已到期时，连同未撤销的目标层一起在此处释放。
                drop(job.reply.send((job.session, result)));
                drop(job.permit);
            }
        }).unwrap();
        Worker { jobs: Some(jobs), thread: Some(thread) }
    };
}

pub(super) fn solve(session: Session, until: Instant, permit: QueryPermit<'static>) -> Option<(Session, u32)> {
    let (reply, answer) = bounded(0);
    let job = Job {
        session: replay::Completed(session),
        permit,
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

#[test]
fn optional_bool_proof_bounds_searches_across_calling_threads() {
    use crate::bitvector::b64::B64;
    use crate::smt::{configure_solver, Config, Solver, Tactic, Z3Backend};
    use std::sync::mpsc;
    use std::time::Duration;

    if !crate::run_in_test_process(concat!(
        module_path!(),
        "::optional_bool_proof_bounds_searches_across_calling_threads"
    )) {
        return;
    }
    configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
    let (done, results) = mpsc::channel();
    let mut callers = Vec::new();
    let mut releases = Vec::new();
    let mut counts = Vec::new();
    // 第一批调用已到期，线程退出时仍在等待原生搜索。第二批不能再创建会话。
    for size in [8, 4] {
        for _ in 0..size {
            let (release, gate) = mpsc::channel();
            releases.push(release);
            let done = done.clone();
            callers.push(thread::spawn(move || unsafe {
                let ctx = Context::new(Config::new());
                let solver = Solver::<B64>::new(&ctx);
                let mut query = sat::Lowering::new(&ctx, None, Z3Backend::Bitwuzla, None);
                query.incremental = Some(Incremental { stable: vec![], guards: vec![], cache: Default::default() });
                TEST_START_SEARCH.set(Some(gate));
                let proof = z3_timeout::OptionalBoolProof::start(SourceLoc::unknown()).unwrap();
                let until = z3_timeout::query_deadline().unwrap().until;
                let result = query.check(solver.z3_solver, &[], Some(until), true);
                drop(proof);
                done.send((result, TEST_SESSIONS.get(), Instant::now() >= until)).unwrap();
            }));
        }
        let batch: Vec<_> = (0..size).map(|_| results.recv_timeout(Duration::from_secs(5)).unwrap()).collect();
        counts.push((batch, TEST_BLOCKED.load(Ordering::SeqCst), SEARCHES.active()));
    }
    for release in releases {
        let _ = release.send(());
    }
    for caller in callers {
        caller.join().unwrap();
    }
    assert_eq!(counts, [(vec![(Z3_L_UNDEF, 1, true); 8], 8, 8), (vec![(Z3_L_UNDEF, 0, true); 4], 8, 8)]);
    assert_eq!(TEST_BLOCKED.load(Ordering::SeqCst), 0);
    assert_eq!(SEARCHES.active(), 0);
}
