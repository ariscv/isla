//! 有界差分执行池；默认直接执行 Rust 构建与判定，取消时清理进程树。
mod classify;
mod host;
mod native;
mod observe;
pub(super) use observe::FAULT_PRIORITY_RULE;

use super::io;
use crossbeam::channel::{RecvTimeoutError, Select};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::{
    path::PathBuf,
    process::{Command, ExitStatus},
    sync::{
        atomic::{AtomicBool, AtomicI32, Ordering},
        Arc,
    },
    thread::JoinHandle,
    time::{Duration, Instant},
};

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

// 子进程可能自行 setsid；只杀 worker 所在进程组不能覆盖 emu。
fn descendants(pid: i32, out: &mut Vec<i32>) {
    let tasks = match std::fs::read_dir(format!("/proc/{pid}/task")) {
        Ok(tasks) => tasks,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => panic!("读取所属进程的线程失败：{error}"),
    };
    for task in tasks {
        let path = task.unwrap().path().join("children");
        match std::fs::read_to_string(path) {
            Ok(children) => {
                for child in children.split_whitespace() {
                    let child = child.parse::<i32>().unwrap();
                    descendants(child, out);
                    out.push(child);
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
            Err(error) => panic!("读取所属进程树失败：{error}"),
        }
    }
}

fn stop_process(child: &mut std::process::Child) -> ExitStatus {
    let mut owned = Vec::new();
    descendants(child.id() as i32, &mut owned);
    unsafe {
        libc::kill(child.id() as i32, libc::SIGTERM);
    }
    let grace = Instant::now();
    while grace.elapsed() < Duration::from_millis(500) {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    for pid in &owned {
        unsafe {
            libc::kill(*pid, libc::SIGKILL);
        }
    }
    unsafe {
        libc::kill(-(child.id() as i32), libc::SIGKILL);
    }
    let status = child.wait().expect("回收差分子进程失败");
    let started = Instant::now();
    for pid in owned {
        loop {
            let result = unsafe { libc::waitpid(pid, std::ptr::null_mut(), libc::WNOHANG) };
            if result == pid || result == -1 {
                break;
            }
            assert!(started.elapsed() < Duration::from_secs(5), "子进程未能退出：{pid}");
            std::thread::sleep(Duration::from_millis(10));
        }
    }
    status
}

fn run_python(config: &Config, index: usize, sample: &Sample, stop: &AtomicBool) -> Value {
    let directory = config.output.join(format!("input-{index:06}"));
    std::fs::create_dir_all(&config.output).unwrap();
    std::fs::create_dir(&directory).expect("差分输入目录必须全新，禁止覆盖既有证据");
    let directory = directory.canonicalize().unwrap();
    let input = directory.join("certified.jsonl");
    io::write_lines(&input, &[sample]);
    let failure = |bucket: &str, reason: String| failure_result(sample.sample_id, bucket, reason);
    let files = directory.join("files.json");
    let mut manifest: Value =
        serde_json::from_reader(std::fs::File::open(&config.files).expect("无法打开差分工具清单"))
            .expect("差分工具清单 JSON 损坏");
    let paths = match host::local_executables(&manifest) {
        Ok(paths) => paths,
        Err(reason) => {
            let result = failure("worker-error", reason);
            io::write_json(&directory.join("result.json"), &result);
            return result;
        }
    };
    manifest["emu"] = json!(paths.emu_path);
    manifest["nemu"] = json!(paths.nemu_path);
    io::write_json(&files, &manifest);
    let worker_log = directory.join("worker.log");
    let log = std::fs::File::create(&worker_log).unwrap();
    let mut command = Command::new("python3");
    super::options::configure_python_paging_tools(&mut command);
    command
        .arg(&config.worker)
        .args(["--input"])
        .arg(&input)
        .arg("--profile")
        .arg(&config.profile)
        .arg("--lock")
        .arg(&config.lock)
        .arg("--files")
        .arg(&files)
        .arg("--observer")
        .arg(&config.observer)
        .arg("--output")
        .arg(&directory)
        .arg("--timeout")
        .arg(config.timeout.to_string())
        .arg("--compiler")
        .arg(&config.testcase.compiler)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .env("TMPDIR", &directory)
        .stdout(log.try_clone().unwrap())
        .stderr(log);
    let started = Instant::now();
    let mut result = match run_command(&mut command, Some(stop), Duration::from_secs(config.timeout + 30)) {
        Ok(outcome) => {
            if outcome.code() == Some(0) {
                let mut value: Value = serde_json::from_reader(
                    std::fs::File::open(directory.join("result.json")).expect("worker 缺少 result.json"),
                )
                .expect("worker 结果 JSON 损坏");
                normalize_legacy_python_mismatch(&mut value);
                assert_eq!(value["sample_id"], sample.sample_id);
                if value["log"].is_string() {
                    // Python 在读取整个合并日志并完成分类后才发布 result.json。
                    assert_eq!(value["command"][0], json!(paths.emu_path));
                    let status = value["returncode"].as_i64();
                    let finished = ProcessOutcome { status, timed_out: value["bucket"] == "timeout", cancelled: false };
                    value.as_object_mut().unwrap().extend(finished.evidence().as_object().unwrap().clone());
                    value["log_complete"] = json!(true);
                    value["emu_path"] = json!(paths.emu_path);
                    value["nemu_path"] = json!(paths.nemu_path);
                }
                value
            } else {
                let mut result = if outcome.cancelled {
                    failure("cancelled", "差分执行已取消，已清理进程树".into())
                } else if outcome.timed_out {
                    failure("timeout", "Python worker 超时，已清理进程树".into())
                } else {
                    failure("worker-error", format!("Python worker 退出 {:?}，见 worker.log", outcome.status))
                };
                result["elapsed"] = json!(started.elapsed().as_secs_f64());
                result.as_object_mut().unwrap().extend(outcome.evidence().as_object().unwrap().clone());
                result["worker_status"] = json!(outcome.status);
                result
            }
        }
        Err(error) => failure("worker-error", error),
    };
    if result["log"].is_null() {
        result["log"] = json!(worker_log);
        result["log_complete"] = json!(true);
    }
    io::write_json(&directory.join("result.json"), &result);
    result
}

pub(super) fn normalize_legacy_python_mismatch(result: &mut Value) {
    let Some(mismatch) = result.get_mut("mismatch") else {
        return;
    };
    let mismatch = mismatch.as_object_mut().expect("Python 结果的 mismatch 必须是对象");
    if mismatch.contains_key("category") {
        return;
    }
    let rule =
        mismatch.get("rule_id").and_then(Value::as_str).or_else(|| mismatch.get("known_rule").and_then(Value::as_str));
    let (category, policy) = match rule {
        None => ("unknown", None),
        Some("R-XS-001" | "xs_leaf_ppn_af_over_permission_pf") => ("known_bug", Some("filter")),
        Some("R-DIFF-001" | FAULT_PRIORITY_RULE) => ("allowed_mismatch", None),
        Some(rule) => panic!("Python 备份后端返回未登记规则：{rule}"),
    };
    mismatch.insert("category".into(), json!(category));
    if let Some(policy) = policy {
        mismatch.insert("policy".into(), json!(policy));
    }
}

pub(super) fn failure_result(sample_id: u64, bucket: &str, reason: String) -> Value {
    json!({"sample_id":sample_id,"bucket":bucket,"reason":reason,"agree":false,"isla_cause":Value::Null,"xs_cause":Value::Null,"nemu_cause":Value::Null,"isla_consistent_side":"unobserved","phase":"worker","mismatch":{"category":"unknown","filtered":false,"known_rule":Value::Null,"group_key":Value::Null},"elf_sha256":Value::Null})
}

pub(super) struct ProcessOutcome {
    pub status: Option<i64>,
    pub cancelled: bool,
    pub timed_out: bool,
}

impl ProcessOutcome {
    fn signed_status(status: ExitStatus) -> i64 {
        status.code().map(i64::from).unwrap_or_else(|| -i64::from(status.signal().unwrap()))
    }

    pub fn code(&self) -> Option<i64> {
        self.status.filter(|_| !self.cancelled && !self.timed_out)
    }

    fn evidence(&self) -> Value {
        let signal = self.status.filter(|code| *code < 0).map(i64::abs);
        json!({"exit_code":self.status.filter(|code| *code >= 0),"signal":signal,
            "terminated":self.cancelled || self.timed_out || signal.is_some(),"cancelled":self.cancelled,"timed_out":self.timed_out})
    }
}

/// 本机子进程共用父进程死亡信号、进程组与取消回收；远端生命周期由 scheduler 监督。
pub(super) fn run_command(
    command: &mut Command,
    stop: Option<&AtomicBool>,
    timeout: Duration,
) -> Result<ProcessOutcome, String> {
    command.process_group(0);
    let parent_pid = std::process::id() as libc::pid_t;
    unsafe {
        command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGTERM) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::getppid() != parent_pid {
                libc::_exit(1);
            }
            Ok(())
        });
    }
    if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
        return Ok(ProcessOutcome { status: None, cancelled: true, timed_out: false });
    }
    let mut child = command.spawn().map_err(|e| format!("启动外部进程失败：{e}"))?;
    let started = Instant::now();
    loop {
        if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return Ok(ProcessOutcome { status: Some(status), cancelled: true, timed_out: false });
        }
        if started.elapsed() > timeout {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return Ok(ProcessOutcome { status: Some(status), cancelled: false, timed_out: true });
        }
        if let Some(status) = child.try_wait().unwrap() {
            return Ok(ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: false,
                timed_out: false,
            });
        }
        std::thread::sleep(Duration::from_millis(10));
    }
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
        let cached_profile = (config.backend == super::options::DifftestBackend::Rust)
            .then(|| Arc::new(native::load_cached_profile(&config, &config.host)));
        let cancellation = CampaignCancellation::new();
        let mut subreaper = 0;
        unsafe {
            assert_eq!(libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper), 0);
            assert_eq!(libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1), 0);
        }
        let (input_tx, input_rx) = crossbeam::channel::bounded::<(usize, Sample)>(config.workers * 2);
        let (output_tx, output) = crossbeam::channel::unbounded();
        let stop = Arc::new(AtomicBool::new(false));
        let workers = (0..config.workers)
            .map(|_| {
                let host = config.host.clone();
                let input_rx = input_rx.clone();
                let output_tx = output_tx.clone();
                let stop = stop.clone();
                let config = config.clone();
                let cached_profile = cached_profile.clone();
                std::thread::spawn(move || {
                    for (index, sample) in input_rx {
                        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match config.backend {
                            super::options::DifftestBackend::Rust => native::run(
                                &config,
                                &host,
                                cached_profile.as_deref().expect("Rust 后端必须有已验证的平台缓存"),
                                index,
                                &sample,
                                &stop,
                            ),
                            super::options::DifftestBackend::Python => run_python(&config, index, &sample, &stop),
                        }));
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
