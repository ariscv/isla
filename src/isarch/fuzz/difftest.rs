//! 有界差分执行池；默认直接执行 Rust 构建与判定，取消时清理进程树。
use super::{
    balance::DynamicConcurrencyGate,
    feedback::FeedbackSelection,
    platform::{
        runners::feedback::{read_dat, read_dat_keep},
        DifftestObservation, Platform,
    },
};
use crossbeam::channel::{RecvTimeoutError, Select};
use isla_lib::executor::{program_control, samples::Sample};
use serde_json::json;
#[cfg(test)]
use serde_json::Value;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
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
    pub(super) platform: Arc<Platform>,
    pub(super) workers: usize,
}

impl Selection {
    /// 受校验构造入口：禁止外部绕过校验直接构造 `workers = 0`。
    pub fn new(platform: Arc<Platform>, workers: usize) -> Result<Self, String> {
        if workers == 0 {
            return Err("差分执行并发数 workers 必须大于零".into());
        }
        Ok(Self { platform, workers })
    }

    pub fn platform(&self) -> &Arc<Platform> {
        &self.platform
    }

    pub fn workers(&self) -> usize {
        self.workers
    }

    pub(super) fn manifest(&self) -> serde_json::Value {
        let mut manifest = self.platform.manifest().clone();
        manifest["workers"] = json!(self.workers);
        manifest
    }

    pub(super) fn supported_feedback(&self) -> Vec<&'static str> {
        self.platform.supported_feedback()
    }

    pub(super) fn start(
        self,
        output: &Path,
        feedback: FeedbackSelection,
        gate: Option<(usize, Arc<DynamicConcurrencyGate>)>,
    ) -> DifftestExecutor {
        let output = output.join("difftest");
        let (pool_workers, worker_gate) = match gate {
            Some((pool_size, gate)) => (pool_size, Some(gate)),
            None => (self.workers, None),
        };
        DifftestExecutor::spawn_with_gate(pool_workers, worker_gate, move |index, sample, stop| {
            self.platform.run_case(&output, index, sample, stop, &feedback)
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

#[derive(Debug)]
pub struct ExecutionResult {
    pub submit_index: usize,
    pub observation: DifftestObservation,
    pub coverage_file: Option<PathBuf>,
    pub parsed_coverage: Option<BTreeMap<String, u64>>,
    pub(super) execution_time: Duration,
    pub perf_counters: BTreeMap<String, u64>,
    pub dut_cpu_secs: Option<f64>,
    pub dut_wall_secs: Option<f64>,
    pub entry_mode: Option<String>,
}

pub(in crate::isarch::fuzz) fn env_flag_enabled(name: &str) -> bool {
    std::env::var(name).is_ok_and(|value| value.trim() == "1")
}

pub(in crate::isarch::fuzz) fn is_verilator_line_point(key: &str) -> bool {
    (key.contains("v_line/") || key.contains("\x01t\x02line"))
        && !key.contains("v_toggle/")
        && !key.contains("\x01t\x02toggle")
}

impl ExecutionResult {
    pub fn new(submit_index: usize, observation: DifftestObservation) -> Self {
        Self {
            submit_index,
            observation,
            coverage_file: None,
            parsed_coverage: None,
            perf_counters: BTreeMap::new(),
            execution_time: Duration::ZERO,
            dut_cpu_secs: None,
            dut_wall_secs: None,
            entry_mode: None,
        }
    }

    pub(super) fn dut_cpu_cores(&self) -> Option<f64> {
        let cpu = self.dut_cpu_secs?;
        let wall = self.dut_wall_secs?;
        (cpu.is_finite() && wall.is_finite() && wall > 0.0).then_some(cpu / wall)
    }

    pub(super) fn dut_cpu_percent(&self) -> Option<f64> {
        self.dut_cpu_cores().map(|cores| cores * 100.0)
    }

    #[cfg(test)]
    pub(super) fn from_json(submit_index: usize, observation: Value) -> Self {
        Self::new(submit_index, serde_json::from_value(observation).expect("差分观测协议无效"))
    }

    fn parse_coverage_file(&mut self) -> Option<BTreeMap<String, u64>> {
        let path = self.coverage_file.take()?;
        assert!(path.is_absolute());
        if self.observation.status == super::platform::observation::RunStatus::Cancelled && !path.exists() {
            return None;
        }
        let parsed = if env_flag_enabled("ISLA_ALWAYS_DUMP_COV") { read_dat_keep(&path) } else { read_dat(&path) };
        match parsed {
            Ok(mut points) => {
                if env_flag_enabled("ISLA_COV_FEEDBACK_LINE_ONLY") {
                    points.retain(|key, _| is_verilator_line_point(key));
                }
                Some(points)
            }
            Err(error) => {
                self.observation.evidence.insert("coverage_errors".into(), json!([{"path":path,"error":error}]));
                None
            }
        }
    }

    /// 在硬件 worker 线程并行解析 Verilator `coverage.dat`，避免阻塞单消费线程。
    pub(super) fn prefetch_coverage(&mut self) {
        if self.parsed_coverage.is_none() && self.coverage_file.is_some() {
            self.parsed_coverage = self.parse_coverage_file();
        }
    }

    pub(super) fn read_coverage(&mut self) -> Option<BTreeMap<String, u64>> {
        self.parsed_coverage.take().or_else(|| self.parse_coverage_file())
    }
}

pub(super) type WorkerCompletion = (usize, std::thread::Result<ExecutionResult>);
type WorkerRunFn = Arc<dyn Fn(usize, &Sample, &AtomicBool) -> ExecutionResult + Send + Sync + 'static>;

pub struct DifftestExecutor {
    input: Option<crossbeam::channel::Sender<(usize, Sample)>>,
    input_rx: Option<crossbeam::channel::Receiver<(usize, Sample)>>,
    output_tx: Option<crossbeam::channel::Sender<WorkerCompletion>>,
    output: crossbeam::channel::Receiver<WorkerCompletion>,
    pending: usize,
    stop: Arc<AtomicBool>,
    worker_gate: Option<Arc<DynamicConcurrencyGate>>,
    run: Option<WorkerRunFn>,
    workers: Vec<JoinHandle<()>>,
    cancellation: CampaignCancellation,
    subreaper: i32,
}

impl DifftestExecutor {
    pub(super) fn stop_reason(&self) -> Option<&'static str> {
        self.cancellation.reason()
    }

    pub(super) fn stop_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.stop)
    }

    #[cfg_attr(not(test), allow(dead_code))]
    fn spawn(
        workers: usize,
        run: impl Fn(usize, &Sample, &AtomicBool) -> ExecutionResult + Send + Sync + 'static,
    ) -> Self {
        Self::spawn_with_gate(workers, None, run)
    }

    fn spawn_worker_thread(
        input_rx: crossbeam::channel::Receiver<(usize, Sample)>,
        output_tx: crossbeam::channel::Sender<WorkerCompletion>,
        stop: Arc<AtomicBool>,
        gate: Option<Arc<DynamicConcurrencyGate>>,
        run: WorkerRunFn,
    ) -> JoinHandle<()> {
        std::thread::spawn(move || {
            for (index, sample) in input_rx {
                let permit = gate.as_ref().and_then(DynamicConcurrencyGate::acquire);
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let started = std::time::Instant::now();
                    let mut result = run(index, &sample, &stop);
                    result.prefetch_coverage();
                    result.execution_time = started.elapsed();
                    result
                }));
                drop(permit);
                if result.is_err() {
                    stop.store(true, Ordering::SeqCst);
                    program_control::cancel_internal();
                }
                if output_tx.send((index, result)).is_err() {
                    break;
                }
            }
        })
    }

    /// 热重载扩容时按需补充执行线程，共享既有通道与门控。
    pub(super) fn ensure_worker_pool(&mut self, needed: usize) {
        if needed <= self.workers.len() || self.stop.load(Ordering::SeqCst) {
            return;
        }
        let (Some(run), Some(input_rx), Some(output_tx)) =
            (self.run.as_ref().cloned(), self.input_rx.as_ref(), self.output_tx.as_ref())
        else {
            return;
        };
        let extra = needed - self.workers.len();
        for _ in 0..extra {
            self.workers.push(Self::spawn_worker_thread(
                input_rx.clone(),
                output_tx.clone(),
                Arc::clone(&self.stop),
                self.worker_gate.clone(),
                Arc::clone(&run),
            ));
        }
    }

    fn spawn_with_gate(
        workers: usize,
        worker_gate: Option<Arc<DynamicConcurrencyGate>>,
        run: impl Fn(usize, &Sample, &AtomicBool) -> ExecutionResult + Send + Sync + 'static,
    ) -> Self {
        assert!(workers > 0);
        let run: WorkerRunFn = Arc::new(run);
        let cancellation = CampaignCancellation::new();
        let mut subreaper = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        // consume() 通过 pending < current_workers 严格控制并发在途量，无界输入通道便于热扩容不阻塞。
        let (input_tx, input_rx) = crossbeam::channel::unbounded::<(usize, Sample)>();
        let (output_tx, output) = crossbeam::channel::unbounded();
        let stop = Arc::new(AtomicBool::new(false));
        let workers = (0..workers)
            .map(|_| {
                Self::spawn_worker_thread(
                    input_rx.clone(),
                    output_tx.clone(),
                    Arc::clone(&stop),
                    worker_gate.clone(),
                    Arc::clone(&run),
                )
            })
            .collect();
        Self {
            input: Some(input_tx),
            input_rx: Some(input_rx),
            output_tx: Some(output_tx),
            output,
            pending: 0,
            stop,
            worker_gate,
            run: Some(run),
            workers,
            cancellation,
            subreaper,
        }
    }

    fn assert_workers_alive(&self) {
        if !self.workers.is_empty() && self.workers.iter().all(JoinHandle::is_finished) {
            panic!("硬件 worker 异常退出");
        }
    }

    pub fn submit_one(&mut self, index: usize, sample: Sample) -> bool {
        if self.stop_reason().is_some() {
            return false;
        }
        self.assert_workers_alive();
        self.input.as_ref().unwrap().send((index, sample)).expect("硬件 worker 异常退出");
        self.pending += 1;
        true
    }

    pub(super) fn cancel(&self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(gate) = &self.worker_gate {
            gate.close();
        }
    }

    pub fn pending(&self) -> usize {
        self.pending
    }

    pub(super) fn register_completion<'a>(&'a self, select: &mut Select<'a>) -> usize {
        select.recv(&self.output)
    }

    pub fn try_recv(&mut self) -> Option<WorkerCompletion> {
        self.recv_timeout(Duration::ZERO)
    }

    pub fn recv_timeout(&mut self, timeout: Duration) -> Option<WorkerCompletion> {
        if self.pending == 0 {
            return None;
        }
        if let Ok(result) = self.output.try_recv() {
            self.pending -= 1;
            return Some(result);
        }
        self.assert_workers_alive();
        match self.output.recv_timeout(timeout) {
            Ok(result) => {
                self.pending -= 1;
                Some(result)
            }
            Err(RecvTimeoutError::Timeout) => {
                if let Ok(result) = self.output.try_recv() {
                    self.pending -= 1;
                    return Some(result);
                }
                self.assert_workers_alive();
                None
            }
            Err(RecvTimeoutError::Disconnected) => panic!("硬件 worker 异常退出"),
        }
    }
}
impl Drop for DifftestExecutor {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(gate) = &self.worker_gate {
            gate.close();
        }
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
pub(super) mod tests;
