//! 有界差分执行池；默认直接执行 Rust 构建与判定，取消时清理进程树。
#[cfg(test)]
use super::platform::runners::process::{run_command, stop_process};
use super::platform::{legacy, Platform};
#[cfg(test)]
pub(super) use legacy::FAULT_PRIORITY_RULE;
#[cfg(test)]
use legacy::{
    classify, host, native, normalize_legacy_observation, normalize_legacy_python_mismatch, observe, HostSettings,
};

#[cfg(test)]
use super::io;
use crossbeam::channel::{RecvTimeoutError, Select};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
#[cfg(test)]
use std::os::unix::process::CommandExt;
use std::{
    path::PathBuf,
    sync::{
        atomic::{AtomicBool, AtomicI32, Ordering},
        Arc,
    },
    thread::JoinHandle,
    time::Duration,
};
#[cfg(test)]
use std::{process::Command, time::Instant};

static CANCELLED: AtomicI32 = AtomicI32::new(0);
static ACTIVE: AtomicBool = AtomicBool::new(false);
#[cfg(test)]
pub(super) static SIGNAL_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
extern "C" fn cancelled(signal: libc::c_int) {
    let _ = CANCELLED.compare_exchange(0, signal, Ordering::SeqCst, Ordering::SeqCst);
}

#[derive(Clone, Debug)]
pub struct Config {
    pub backend: super::options::DifftestBackend,
    pub host: super::options::EmuHost,
    pub testcase: super::TestcaseOptions,
    pub max_cycles: u64,
    pub worker: PathBuf,
    pub profile: PathBuf,
    pub lock: PathBuf,
    pub files: PathBuf,
    pub observer: PathBuf,
    pub allowed_mismatches: Option<PathBuf>,
    pub known_bugs: Option<PathBuf>,
    pub known_bug_policy: super::options::KnownBugPolicy,
    pub output: PathBuf,
    pub workers: usize,
    pub timeout: u64,
}

#[derive(Clone, Debug)]
pub enum Selection {
    Legacy(Config),
    Unified { platform: Arc<Platform>, workers: usize },
}

impl Selection {
    pub(super) fn workers(&self) -> usize {
        match self {
            Self::Legacy(config) => config.workers,
            Self::Unified { workers, .. } => *workers,
        }
    }

    pub(super) fn start(self, output: &std::path::Path) -> DifftestExecutor {
        match self {
            Self::Legacy(config) => DifftestExecutor::new(config),
            Self::Unified { platform, workers } => {
                let output = output.join("difftest");
                DifftestExecutor::spawn(workers, move |index, sample, stop| {
                    platform.run_case(&output, index, sample, stop)
                })
            }
        }
    }

    pub(super) fn rule_ids(&self) -> Vec<String> {
        match self {
            Self::Legacy(config) => legacy::known_rule_ids(config),
            Self::Unified { platform, .. } => platform.rule_ids().to_vec(),
        }
    }

    #[cfg(test)]
    pub(super) fn into_legacy(self) -> Config {
        let Self::Legacy(config) = self else { panic!("需要旧版差分配置") };
        config
    }
}

pub(super) fn cancelled_requested() -> bool {
    cancellation_reason().is_some()
}

fn cancellation_reason() -> Option<&'static str> {
    isla_lib::executor::program_control::reason().or_else(|| match CANCELLED.load(Ordering::SeqCst) {
        libc::SIGINT => Some("SIGINT"),
        libc::SIGTERM => Some("SIGTERM"),
        _ => None,
    })
}

pub(super) struct CampaignCancellation(Vec<(i32, libc::sigaction)>);

impl CampaignCancellation {
    pub(super) fn reason(&self) -> Option<&'static str> {
        cancellation_reason()
    }

    pub(super) fn new() -> Self {
        assert!(!ACTIVE.swap(true, Ordering::SeqCst), "一个进程只能管理一场 campaign 的取消信号");
        CANCELLED.store(0, Ordering::SeqCst);
        // solve-state 已持有进程信号；共用首次停止原因，不覆盖其处理器。
        if isla_lib::executor::program_control::active() {
            return Self(Vec::new());
        }
        let mut handlers = Vec::new();
        unsafe {
            for signal in [libc::SIGINT, libc::SIGTERM] {
                let mut action: libc::sigaction = std::mem::zeroed();
                let mut previous: libc::sigaction = std::mem::zeroed();
                action.sa_sigaction = cancelled as *const () as usize;
                libc::sigemptyset(&mut action.sa_mask);
                assert_eq!(libc::sigaction(signal, &action, &mut previous), 0);
                handlers.push((signal, previous));
            }
        }
        Self(handlers)
    }
}

impl Drop for CampaignCancellation {
    fn drop(&mut self) {
        for (signal, action) in &self.0 {
            unsafe {
                assert_eq!(libc::sigaction(*signal, action, std::ptr::null_mut()), 0);
            }
        }
        CANCELLED.store(0, Ordering::SeqCst);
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

pub(super) fn failure_result(sample_id: u64, bucket: &str, reason: String) -> Value {
    json!({"sample_id":sample_id,"bucket":bucket,"reason":reason,"agree":false,"isla_cause":Value::Null,"dut_cause":Value::Null,"ref_cause":Value::Null,"isla_consistent_side":"unobserved","phase":"worker","mismatch":{"category":"unknown","filtered":false,"known_rule":Value::Null,"group_key":Value::Null},"elf_sha256":Value::Null})
}

impl DifftestExecutor {
    pub(super) fn stop_reason(&self) -> Option<&'static str> {
        self.cancellation.reason()
    }

    pub fn new(config: Config) -> Self {
        assert!((1..=config.host.max_workers()).contains(&config.workers), "执行池并发数超过宿主限制");
        assert!(config.max_cycles > 0);
        config.host.validate().expect("宿主配置无效");
        if config.backend == super::options::DifftestBackend::Python {
            assert!(matches!(config.host, super::options::EmuHost::Local));
            assert_eq!(config.testcase.entry_mode, super::testcase::EntryMode::Mprv);
        }
        assert!((1..=600).contains(&config.timeout));
        Self::spawn(config.workers, legacy::launch(config))
    }

    fn spawn(workers: usize, run: impl Fn(usize, &Sample, &AtomicBool) -> Value + Send + Sync + 'static) -> Self {
        let run = Arc::new(run);
        let cancellation = CampaignCancellation::new();
        let mut subreaper = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        let (input_tx, input_rx) = crossbeam::channel::bounded::<(usize, Sample)>(workers * 2);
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
#[path = "difftest/tests.rs"]
mod native_tests;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn executor_delivers_completion_order_and_cleans_independent_process_groups() {
        let signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("output/fuzz-unit/process-{}-{nonce}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let worker = root.join("fake.py");
        std::fs::write(
            &worker,
            r#"import argparse,json,pathlib,subprocess,sys,time,os,signal
p=argparse.ArgumentParser()
for key in ['input','profile','lock','files','observer','output','timeout','compiler']:p.add_argument('--'+key)
a=p.parse_args();d=pathlib.Path(a.output);s=json.loads(pathlib.Path(a.input).read_text());i=s['sample_id']
if i==99:
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 c=subprocess.Popen([sys.executable,'-c','import time;time.sleep(300)'],start_new_session=True)
 (d/'child.tmp').write_text(str(c.pid));(d/'child.tmp').rename(d/'child.pid');time.sleep(300)
else:
 if i==0:
  while not (d.parent/'release-slow').exists():time.sleep(.01)
 (d/'result.json').write_text(json.dumps(dict(sample_id=i,agree=True)))
"#,
        )
        .unwrap();
        let config = Config {
            backend: super::super::options::DifftestBackend::Python,
            host: super::super::options::EmuHost::Local,
            testcase: super::super::TestcaseOptions::default(),
            max_cycles: 100000,
            worker,
            profile: root.join("profile"),
            lock: root.join("lock"),
            files: root.join("files"),
            observer: root.join("observer"),
            allowed_mismatches: None,
            known_bugs: None,
            known_bug_policy: crate::isarch::fuzz::KnownBugPolicy::Filter,
            output: root.clone(),
            workers: 2,
            timeout: 1,
        };
        io::write_json(&config.files, &json!({"emu":config.worker,"nemu":config.worker}));
        let mut executor = DifftestExecutor::new(config.clone());
        let sample = super::super::tests::example_sample();
        for id in 0..3 {
            let mut sample = sample.clone();
            sample.sample_id = id;
            assert!(executor.submit_one(id as usize, sample));
        }
        assert_eq!(executor.pending(), 3);
        assert_eq!(executor.recv_timeout(Duration::from_secs(10)).unwrap().0, 1);
        assert_eq!(executor.recv_timeout(Duration::from_secs(10)).unwrap().0, 2);
        assert_eq!(executor.pending(), 1);
        assert_eq!(executor.try_recv(), None);
        std::fs::write(root.join("release-slow"), "").unwrap();
        assert_eq!(executor.recv_timeout(Duration::from_secs(10)).unwrap().0, 0);
        assert_eq!(executor.pending(), 0);
        let mut sleeping = sample.clone();
        sleeping.sample_id = 99;
        assert!(executor.submit_one(99, sleeping));
        let pid_path = root.join("input-000099/child.pid");
        let started = Instant::now();
        while !pid_path.exists() {
            assert!(started.elapsed() < Duration::from_secs(5));
            std::thread::sleep(Duration::from_millis(10));
        }
        let pid = std::fs::read_to_string(pid_path).unwrap().parse::<i32>().unwrap();
        unsafe {
            libc::raise(libc::SIGTERM);
        }
        assert_eq!(executor.stop_reason(), Some("SIGTERM"));
        assert!(!executor.submit_one(100, sample.clone()));
        assert_eq!(executor.recv_timeout(Duration::from_secs(10)).unwrap().1["bucket"], "cancelled");
        assert_eq!(executor.pending(), 0);
        drop(executor);
        assert_eq!(unsafe { libc::kill(pid, 0) }, -1, "取消后不能遗留子进程或僵尸进程");
        let timeout_root = root.join("timeout");
        let mut timeout_config = config;
        timeout_config.output = timeout_root.clone();
        let mut executor = DifftestExecutor::new(timeout_config);
        let mut sleeping = sample;
        sleeping.sample_id = 99;
        assert!(executor.submit_one(99, sleeping));
        assert_eq!(executor.recv_timeout(Duration::from_secs(45)).unwrap().1["bucket"], "timeout");
        assert_eq!(executor.pending(), 0);
        let pid = std::fs::read_to_string(timeout_root.join("input-000099/child.pid")).unwrap().parse::<i32>().unwrap();
        drop(executor);
        assert_eq!(unsafe { libc::kill(pid, 0) }, -1, "超时后不能遗留独立进程组");
        // 单独验证直接回收一个普通会话。
        let mut child =
            Command::new("python3").arg("-c").arg("import time;time.sleep(300)").process_group(0).spawn().unwrap();
        let pid = child.id() as i32;
        stop_process(&mut child);
        assert_eq!(unsafe { libc::kill(pid, 0) }, -1);
        // 原生本机执行共用的监督器也必须清理另建会话的后代。
        let mut previous = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut previous), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        for cancel in [false, true] {
            let path = root.join(format!("managed-{cancel}.pid"));
            let stop = Arc::new(AtomicBool::new(false));
            let mut command = Command::new("python3");
            command.arg("-c").arg("import subprocess,sys,time,signal,pathlib;signal.signal(signal.SIGTERM,signal.SIG_IGN);c=subprocess.Popen([sys.executable,'-c','import time;time.sleep(300)'],start_new_session=True);pathlib.Path(sys.argv[1]).write_text(str(c.pid));time.sleep(300)").arg(&path);
            let cancelling = if cancel {
                let stop = stop.clone();
                let path = path.clone();
                Some(std::thread::spawn(move || {
                    let started = Instant::now();
                    while !path.exists() {
                        assert!(started.elapsed() < Duration::from_secs(60));
                        std::thread::sleep(Duration::from_millis(10));
                    }
                    stop.store(true, Ordering::SeqCst);
                }))
            } else {
                None
            };
            // 共享主机上等待测试子进程就绪，取消用例留出独立的启动余量。
            let deadline = if cancel { Duration::from_secs(90) } else { Duration::from_secs(15) };
            let outcome = run_command(&mut command, Some(&stop), deadline).unwrap();
            assert_eq!(outcome.cancelled, cancel);
            assert_eq!(outcome.code(), None);
            assert_eq!(outcome.status, Some(-9));
            assert_eq!(outcome.timed_out, !cancel);
            if let Some(thread) = cancelling {
                thread.join().unwrap();
            }
            let pid = std::fs::read_to_string(path).unwrap().parse::<i32>().unwrap();
            assert_eq!(unsafe { libc::kill(pid, 0) }, -1, "原生监督器不能遗留独立进程组或僵尸");
        }
        unsafe {
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, previous), 0);
        }
        drop(signal_lock);
    }
}
