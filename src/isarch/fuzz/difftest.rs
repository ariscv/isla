//! 有界差分执行池；默认直接执行 Rust 构建与判定，取消时清理进程树。
use super::platform::Platform;
use crossbeam::channel::{RecvTimeoutError, Select};
use isla_lib::executor::{program_control, samples::Sample};
use serde_json::{json, Value};
use std::{
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    thread::JoinHandle,
    time::Duration,
};

static ACTIVE: AtomicBool = AtomicBool::new(false);
#[cfg(test)]
pub(super) static SIGNAL_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
#[derive(Clone, Debug)]
pub struct Selection {
    pub platform: Arc<Platform>,
    pub workers: usize,
}

impl Selection {
    pub(super) fn workers(&self) -> usize {
        self.workers
    }

    pub(super) fn start(self, output: &std::path::Path) -> DifftestExecutor {
        let output = output.join("difftest");
        DifftestExecutor::spawn(self.workers, move |index, sample, stop| {
            self.platform.run_case(&output, index, sample, stop)
        })
    }

    pub(super) fn rule_ids(&self) -> Vec<String> {
        self.platform.rule_ids().to_vec()
    }
}

pub(super) fn cancelled_requested() -> bool {
    program_control::reason().is_some()
}

pub(super) struct CampaignCancellation(Option<program_control::ProgramControl>);

impl CampaignCancellation {
    pub(super) fn reason(&self) -> Option<&'static str> {
        program_control::reason()
    }

    pub(super) fn new() -> Self {
        assert!(!ACTIVE.swap(true, Ordering::SeqCst), "一个进程只能管理一场 campaign 的取消信号");
        // solve-state 已持有进程信号，共用其首次停止原因。
        Self((!program_control::active()).then(program_control::ProgramControl::install))
    }
}

impl Drop for CampaignCancellation {
    fn drop(&mut self) {
        drop(self.0.take());
        ACTIVE.store(false, Ordering::SeqCst);
    }
}

pub struct DifftestExecutor {
    input: Option<crossbeam::channel::Sender<(usize, Sample)>>,
    output: crossbeam::channel::Receiver<(usize, Value)>,
    pending: usize,
    stop: Arc<AtomicBool>,
    workers: Vec<JoinHandle<()>>,
    cancellation: CampaignCancellation,
    subreaper: i32,
}

impl DifftestExecutor {
    pub(super) fn stop_reason(&self) -> Option<&'static str> {
        self.cancellation.reason()
    }

    fn spawn(workers: usize, run: impl Fn(usize, &Sample, &AtomicBool) -> Value + Send + Sync + 'static) -> Self {
        assert!(workers > 0);
        let run = Arc::new(run);
        let cancellation = CampaignCancellation::new();
        let mut subreaper = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        let (input_tx, input_rx) = crossbeam::channel::bounded::<(usize, Sample)>(workers);
        let (output_tx, output) = crossbeam::channel::unbounded();
        let stop = Arc::new(AtomicBool::new(false));
        let workers = (0..workers)
            .map(|_| {
                let input_rx = input_rx.clone();
                let output_tx = output_tx.clone();
                let stop = stop.clone();
                let run = run.clone();
                std::thread::spawn(move || {
                    for (index, sample) in input_rx {
                        let result =
                            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(index, &sample, &stop)));
                        match result {
                            Ok(result) => {
                                if output_tx.send((index, result)).is_err() {
                                    break;
                                }
                            }
                            Err(_) => {
                                stop.store(true, Ordering::SeqCst);
                                if output_tx.send((index, json!({"internal_error":true}))).is_err() {
                                    break;
                                }
                            }
                        }
                    }
                })
            })
            .collect();
        Self { input: Some(input_tx), output, pending: 0, stop, workers, cancellation, subreaper }
    }

    pub fn submit_one(&mut self, index: usize, sample: Sample) -> bool {
        if self.stop_reason().is_some() {
            return false;
        }
        self.input.as_ref().unwrap().send((index, sample)).expect("硬件 worker 异常退出");
        self.pending += 1;
        true
    }

    pub fn pending(&self) -> usize {
        self.pending
    }

    pub(super) fn register_completion<'a>(&'a self, select: &mut Select<'a>) -> usize {
        select.recv(&self.output)
    }

    pub fn try_recv(&mut self) -> Option<(usize, Value)> {
        self.recv_timeout(Duration::ZERO)
    }

    pub fn recv_timeout(&mut self, timeout: Duration) -> Option<(usize, Value)> {
        if self.pending == 0 {
            return None;
        }
        match self.output.recv_timeout(timeout) {
            Ok(result) => {
                self.pending -= 1;
                assert_ne!(result.1["internal_error"], true, "硬件 worker 内部不变量违反");
                Some(result)
            }
            Err(RecvTimeoutError::Timeout) => None,
            Err(RecvTimeoutError::Disconnected) => panic!("硬件 worker 异常退出"),
        }
    }
}
impl Drop for DifftestExecutor {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        drop(self.input.take());
        for worker in self.workers.drain(..) {
            worker.join().expect("硬件 worker 异常退出");
        }
        unsafe {
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, self.subreaper), 0);
        }
    }
}

#[cfg(test)]
mod tests;
