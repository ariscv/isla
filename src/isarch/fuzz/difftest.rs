//! 有界差分执行池：拆分为 `Build`（1 核生成汇编 + 链接校验 ELF）→ `Simulate`（`sim_mcpu` 仿真 + 覆盖率预解析）两级流水。
use super::{
    balance::{Phase, SharedCorePool},
    feedback::FeedbackSelection,
    platform::{
        runners::feedback::{read_dat, read_dat_keep},
        BuiltTestcase, DifftestObservation, Platform,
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
    time::{Duration, Instant},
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
        core_pool: Option<Arc<SharedCorePool>>,
    ) -> DifftestExecutor {
        let output = output.join("difftest");
        let (build_workers, sim_workers, built_cap) = match &core_pool {
            Some(pool) => {
                let (_, build, sim) = pool.initial_pool_sizes();
                (build.max(1), sim.max(1), (2 * pool.max_sim_slots()).clamp(8, 64))
            }
            None => {
                let sim = self.workers.max(1);
                let build = sim.clamp(1, 8);
                (build, sim, (2 * sim).clamp(8, 64))
            }
        };
        let platform_for_build = Arc::clone(&self.platform);
        let platform_for_sim = self.platform;
        let build_fn: BuildFn = Arc::new(move |index, sample, stop| {
            platform_for_build
                .build_testcase(&output, index, sample, stop)
                .map(|built| BuiltItem::Platform(Box::new(built)))
        });
        let sim_fn: SimFn = Arc::new(move |item, stop| match item {
            BuiltItem::Platform(built) => platform_for_sim.simulate_testcase(*built, stop, &feedback),
            #[cfg(test)]
            BuiltItem::Direct(_, _) => unreachable!("生产平台路径只接收 BuiltItem::Platform"),
        });
        DifftestExecutor::spawn_two_stage(build_workers, sim_workers, built_cap, core_pool, build_fn, sim_fn)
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

enum BuiltItem {
    Platform(Box<BuiltTestcase>),
    #[cfg(test)]
    Direct(usize, Sample),
}

impl BuiltItem {
    fn index(&self) -> usize {
        match self {
            Self::Platform(built) => built.index,
            #[cfg(test)]
            Self::Direct(index, _) => *index,
        }
    }
}

pub(super) type WorkerCompletion = (usize, std::thread::Result<ExecutionResult>);
type BuildFn = Arc<dyn Fn(usize, Sample, &AtomicBool) -> Result<BuiltItem, ExecutionResult> + Send + Sync + 'static>;
type SimFn = Arc<dyn Fn(BuiltItem, &AtomicBool) -> ExecutionResult + Send + Sync + 'static>;

pub struct DifftestExecutor {
    input: Option<crossbeam::channel::Sender<(usize, Sample)>>,
    input_rx: Option<crossbeam::channel::Receiver<(usize, Sample)>>,
    built_tx: Option<crossbeam::channel::Sender<BuiltItem>>,
    built_rx: Option<crossbeam::channel::Receiver<BuiltItem>>,
    output_tx: Option<crossbeam::channel::Sender<WorkerCompletion>>,
    output: crossbeam::channel::Receiver<WorkerCompletion>,
    pending: usize,
    stop: Arc<AtomicBool>,
    core_pool: Option<Arc<SharedCorePool>>,
    build_fn: Option<BuildFn>,
    sim_fn: Option<SimFn>,
    build_workers: Vec<JoinHandle<()>>,
    sim_workers: Vec<JoinHandle<()>>,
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

    #[cfg(test)]
    fn spawn(
        workers: usize,
        run: impl Fn(usize, &Sample, &AtomicBool) -> ExecutionResult + Send + Sync + 'static,
    ) -> Self {
        let build_fn: BuildFn = Arc::new(|index, sample, _| Ok(BuiltItem::Direct(index, sample)));
        let sim_fn: SimFn = Arc::new(move |item, stop| match item {
            BuiltItem::Direct(index, sample) => {
                let started = Instant::now();
                let mut res = run(index, &sample, stop);
                res.prefetch_coverage();
                res.execution_time = started.elapsed();
                res
            }
            BuiltItem::Platform(_) => unreachable!(),
        });
        Self::spawn_two_stage(workers, workers, (2 * workers).clamp(8, 64), None, build_fn, sim_fn)
    }

    fn spawn_build_thread(
        input_rx: crossbeam::channel::Receiver<(usize, Sample)>,
        built_tx: crossbeam::channel::Sender<BuiltItem>,
        output_tx: crossbeam::channel::Sender<WorkerCompletion>,
        stop: Arc<AtomicBool>,
        core_pool: Option<Arc<SharedCorePool>>,
        build_fn: BuildFn,
    ) -> JoinHandle<()> {
        std::thread::spawn(move || {
            for (index, sample) in input_rx {
                if stop.load(Ordering::SeqCst) {
                    break;
                }
                let lease = match core_pool.as_ref() {
                    Some(pool) => match pool.acquire(Phase::Build) {
                        Some(lease) => Some(lease),
                        None => break,
                    },
                    None => None,
                };
                let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| build_fn(index, sample, &stop)));
                // 必须在阻塞投递 built_tx 之前立刻归还 Build 核租约。
                drop(lease);
                match outcome {
                    Ok(Ok(built)) => {
                        if built_tx.send(built).is_err() {
                            break;
                        }
                        if let Some(pool) = &core_pool {
                            pool.set_ready_built(built_tx.len());
                        }
                    }
                    Ok(Err(early_result)) => {
                        // unreplayable / cancelled / build 失败在 Build 阶段直接早退，绝不占 Simulate 槽。
                        if output_tx.send((index, Ok(early_result))).is_err() {
                            break;
                        }
                    }
                    Err(payload) => {
                        stop.store(true, Ordering::SeqCst);
                        program_control::cancel_internal();
                        if output_tx.send((index, Err(payload))).is_err() {
                            break;
                        }
                    }
                }
            }
        })
    }

    fn spawn_sim_thread(
        built_rx: crossbeam::channel::Receiver<BuiltItem>,
        output_tx: crossbeam::channel::Sender<WorkerCompletion>,
        stop: Arc<AtomicBool>,
        core_pool: Option<Arc<SharedCorePool>>,
        sim_fn: SimFn,
    ) -> JoinHandle<()> {
        std::thread::spawn(move || loop {
            if stop.load(Ordering::SeqCst) {
                break;
            }
            let wait_started = Instant::now();
            let Ok(built) = built_rx.recv() else {
                break;
            };
            if let Some(pool) = &core_pool {
                pool.set_ready_built(built_rx.len());
                let starved = wait_started.elapsed();
                if starved >= Duration::from_millis(5) {
                    pool.record_sim_starved(starved);
                }
            }
            let index = built.index();
            let lease = match core_pool.as_ref() {
                Some(pool) => match pool.acquire(Phase::Simulate) {
                    Some(lease) => Some(lease),
                    None => break,
                },
                None => None,
            };
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let started = Instant::now();
                let mut result = sim_fn(built, &stop);
                result.prefetch_coverage();
                if result.execution_time.is_zero() {
                    result.execution_time = started.elapsed();
                }
                result
            }));
            drop(lease);
            if result.is_err() {
                stop.store(true, Ordering::SeqCst);
                program_control::cancel_internal();
            }
            if output_tx.send((index, result)).is_err() {
                break;
            }
        })
    }

    /// 热重载扩容时按需补充 Build 与 Simulate 执行线程，共享既有通道与核令牌池。
    pub(super) fn ensure_worker_pool(&mut self, needed_build: usize, needed_sim: usize) {
        if self.stop.load(Ordering::SeqCst) {
            return;
        }
        if needed_build > self.build_workers.len() {
            if let (Some(build_fn), Some(input_rx), Some(built_tx), Some(output_tx)) = (
                self.build_fn.as_ref().cloned(),
                self.input_rx.as_ref(),
                self.built_tx.as_ref(),
                self.output_tx.as_ref(),
            ) {
                let extra = needed_build - self.build_workers.len();
                for _ in 0..extra {
                    self.build_workers.push(Self::spawn_build_thread(
                        input_rx.clone(),
                        built_tx.clone(),
                        output_tx.clone(),
                        Arc::clone(&self.stop),
                        self.core_pool.clone(),
                        Arc::clone(&build_fn),
                    ));
                }
            }
        }
        if needed_sim > self.sim_workers.len() {
            if let (Some(sim_fn), Some(built_rx), Some(output_tx)) =
                (self.sim_fn.as_ref().cloned(), self.built_rx.as_ref(), self.output_tx.as_ref())
            {
                let extra = needed_sim - self.sim_workers.len();
                for _ in 0..extra {
                    self.sim_workers.push(Self::spawn_sim_thread(
                        built_rx.clone(),
                        output_tx.clone(),
                        Arc::clone(&self.stop),
                        self.core_pool.clone(),
                        Arc::clone(&sim_fn),
                    ));
                }
            }
        }
    }

    fn spawn_two_stage(
        build_workers_count: usize,
        sim_workers_count: usize,
        built_cap: usize,
        core_pool: Option<Arc<SharedCorePool>>,
        build_fn: BuildFn,
        sim_fn: SimFn,
    ) -> Self {
        assert!(build_workers_count > 0 && sim_workers_count > 0 && built_cap > 0);
        let cancellation = CampaignCancellation::new();
        let mut subreaper = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        let (input_tx, input_rx) = crossbeam::channel::unbounded::<(usize, Sample)>();
        let (built_tx, built_rx) = crossbeam::channel::bounded::<BuiltItem>(built_cap);
        let (output_tx, output) = crossbeam::channel::unbounded();
        let stop = Arc::new(AtomicBool::new(false));
        let build_workers = (0..build_workers_count)
            .map(|_| {
                Self::spawn_build_thread(
                    input_rx.clone(),
                    built_tx.clone(),
                    output_tx.clone(),
                    Arc::clone(&stop),
                    core_pool.clone(),
                    Arc::clone(&build_fn),
                )
            })
            .collect();
        let sim_workers = (0..sim_workers_count)
            .map(|_| {
                Self::spawn_sim_thread(
                    built_rx.clone(),
                    output_tx.clone(),
                    Arc::clone(&stop),
                    core_pool.clone(),
                    Arc::clone(&sim_fn),
                )
            })
            .collect();
        Self {
            input: Some(input_tx),
            input_rx: Some(input_rx),
            built_tx: Some(built_tx),
            built_rx: Some(built_rx),
            output_tx: Some(output_tx),
            output,
            pending: 0,
            stop,
            core_pool,
            build_fn: Some(build_fn),
            sim_fn: Some(sim_fn),
            build_workers,
            sim_workers,
            cancellation,
            subreaper,
        }
    }

    fn assert_workers_alive(&self) {
        let build_dead = !self.build_workers.is_empty() && self.build_workers.iter().all(JoinHandle::is_finished);
        let sim_dead = !self.sim_workers.is_empty() && self.sim_workers.iter().all(JoinHandle::is_finished);
        if build_dead || sim_dead {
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
        if let Some(pool) = &self.core_pool {
            pool.close();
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
        if let Some(pool) = &self.core_pool {
            pool.close();
        }
        // 先关闭输入并释放执行器自身保留的通道端，避免阻塞发送者。
        drop(self.input.take());
        drop(self.input_rx.take());
        drop(self.built_tx.take());
        drop(self.built_rx.take());
        drop(self.output_tx.take());
        // 先等 Build 线程退出（此时若 built 满且 sim 在跑，sim 仍可消费或因 pool.close 退出）；
        // 若 pool 已关闭导致 sim 先退出，built_rx 归零后 build 立刻收到 SendError 退出，绝不死锁。
        for worker in self.sim_workers.drain(..) {
            worker.join().expect("硬件 Simulate worker 异常退出");
        }
        for worker in self.build_workers.drain(..) {
            worker.join().expect("硬件 Build worker 异常退出");
        }
        unsafe {
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, self.subreaper), 0);
        }
    }
}

#[cfg(test)]
pub(super) mod tests;
