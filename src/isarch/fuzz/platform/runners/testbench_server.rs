//! 基于 Socket 持久仿真服务的通用单核 ELF 执行器核心。
//!
//! 抽象通用的 Unix/TCP Socket 传输、托管服务端生命周期（`ManagedServer`）、
//! 并发槽位池（`SlotPool`）、RISC-V 测试桩生成与 ELF 静态验证、响应解码以及
//! `dut_native_perf` 周期采集，供具体平台执行器（如 `vexiiriscv_testbench_server`）
//! 通过 [`TestBenchServerProfile`] 高复用接入。
use super::{
    feedback::parse_perf,
    riscv,
    spike::{self, Failure, Outcome},
    BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase,
};
use crate::isarch::fuzz::{
    difftest::cancelled_requested,
    options::EmuHost,
    platform::{
        observation::{ObservedSideOutcome, RunStatus},
        CliOverrides, DifftestObservation, PlatformConfig, SideObservation,
    },
};
use crate::isarch::isa::{
    riscv::{EntryMode, Riscv64Isa},
    CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege,
};
use isla_lib::{config::parse_u64_value, executor::samples::Sample};
use serde::Deserialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::{SocketAddr, TcpStream},
    os::unix::{net::UnixStream, process::CommandExt},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc, Arc, Mutex,
    },
    time::{Duration, Instant},
};

/// 兼容历史配置 `runner = "testbench_server"` 的别名键名。
pub const LEGACY_KEY: &str = "testbench_server";

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

/// 传给具体平台命令构造钩子的单次执行上下文。
pub struct CommandContext<'a> {
    pub slot_name: &'a str,
    pub elf_path: &'a str,
    pub pass_symbol: &'a str,
    pub fail_symbol: &'a str,
    pub fail_after: u64,
    pub no_rvls_check: bool,
    pub capture_perf: bool,
}

/// `[Done] Simulation done in <time>` 的解析结果。
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum DoneTime {
    /// 纯整数仿真时间刻，需按 `time_per_cycle` 换算为硬件周期。
    SimTicks(u64),
    /// 带时间单位的宿主墙钟耗时（SpinalHDL `SimManager` 格式），统一折算为毫秒。
    WallMs(f64),
}

/// 响应解码结果：同时携带观测结局与可用于性能采集的时间元数据。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DecodedResponse {
    pub(super) outcome: Outcome,
    pub sim_time: Option<u64>,
    pub wall_ms: Option<f64>,
}

/// 从单次仿真响应中提取的被动性能指标。
#[derive(Default, Debug, PartialEq)]
pub struct PerfExtract {
    pub counters: BTreeMap<String, u64>,
    pub gauges: BTreeMap<String, Vec<f64>>,
}

/// 具体持久 Socket TestBenchServer 平台的定制钩子。
pub trait TestBenchServerProfile: Send + Sync + 'static {
    const DISPLAY_NAME: &'static str;
    const SOCKET_PREFIX: &'static str = "tb";
    const READY_MARKER: &'static str = "Waiting for connections";
    const DEFAULT_PASS_SYMBOL: &'static str = "isla_pass";
    const DEFAULT_FAIL_SYMBOL: &'static str = "isla_fail";
    const DEFAULT_PUTC_ADDR: u64 = 0x1000_0000;
    const DEFAULT_TIME_PER_CYCLE: u64 = 10;
    const DEFAULT_STARTUP_TIMEOUT_SECS: u64 = 120;

    fn check_case(&self, _case: &GeneratedCase) -> Result<(), CaseGenerationError> {
        Ok(())
    }

    fn build_command(&self, ctx: &CommandContext<'_>) -> String {
        default_command(ctx)
    }

    fn extract_perf(&self, response: &str, decoded: &DecodedResponse, time_per_cycle: u64) -> PerfExtract {
        extract_perf(response, decoded, time_per_cycle)
    }
}

pub(super) fn default_command(ctx: &CommandContext<'_>) -> String {
    let rvls_flag = if ctx.no_rvls_check { " --no-rvls-check" } else { "" };
    format!(
        "--name {} --no-stdin{rvls_flag} --load-elf {} --pass-symbol {} --fail-symbol {} --fail-after {}",
        ctx.slot_name, ctx.elf_path, ctx.pass_symbol, ctx.fail_symbol, ctx.fail_after
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ServerEndpoint {
    Unix(PathBuf),
    Tcp(SocketAddr),
}

enum TransportStream {
    Unix(UnixStream),
    Tcp(TcpStream),
}

impl TransportStream {
    fn connect(endpoint: &ServerEndpoint, timeout: Duration, display_name: &str) -> Result<Self, String> {
        match endpoint {
            ServerEndpoint::Unix(path) => {
                let stream = UnixStream::connect(path)
                    .map_err(|e| format!("连接 {display_name} Unix socket {} 失败：{e}", path.display()))?;
                stream.set_read_timeout(Some(Duration::from_millis(200))).map_err(|e| e.to_string())?;
                stream.set_write_timeout(Some(timeout)).map_err(|e| e.to_string())?;
                Ok(Self::Unix(stream))
            }
            ServerEndpoint::Tcp(addr) => {
                let stream = TcpStream::connect_timeout(addr, timeout)
                    .map_err(|e| format!("连接 {display_name} TCP {addr} 失败：{e}"))?;
                stream.set_read_timeout(Some(Duration::from_millis(200))).map_err(|e| e.to_string())?;
                stream.set_write_timeout(Some(timeout)).map_err(|e| e.to_string())?;
                Ok(Self::Tcp(stream))
            }
        }
    }

    fn write_all_line(&mut self, line: &str, display_name: &str) -> Result<(), String> {
        let bytes = line.as_bytes();
        match self {
            Self::Unix(s) => s.write_all(bytes).and_then(|_| s.flush()),
            Self::Tcp(s) => s.write_all(bytes).and_then(|_| s.flush()),
        }
        .map_err(|e| format!("向 {display_name} 发送命令失败：{e}"))
    }

    fn read_to_end_cancellable(
        &mut self,
        stop: &AtomicBool,
        timeout: Duration,
        display_name: &str,
    ) -> Result<(String, bool, bool), String> {
        let started = Instant::now();
        let mut buf = Vec::new();
        let mut chunk = [0u8; 4096];
        loop {
            if stop.load(Ordering::SeqCst) || cancelled_requested() {
                return Ok((String::from_utf8_lossy(&buf).into_owned(), true, false));
            }
            if started.elapsed() > timeout {
                return Ok((String::from_utf8_lossy(&buf).into_owned(), false, true));
            }
            let read = match self {
                Self::Unix(s) => s.read(&mut chunk),
                Self::Tcp(s) => s.read(&mut chunk),
            };
            match read {
                Ok(0) => return Ok((String::from_utf8_lossy(&buf).into_owned(), false, false)),
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
                Err(err) if matches!(err.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {
                    continue;
                }
                Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(err) => return Err(format!("读取 {display_name} 响应失败：{err}")),
            }
        }
    }
}

struct ManagedServer {
    child: Child,
    socket_path: PathBuf,
    drain_thread: Option<std::thread::JoinHandle<()>>,
    reaped: bool,
}

impl Drop for ManagedServer {
    fn drop(&mut self) {
        if !self.reaped {
            let pid = self.child.id() as i32;
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
                libc::kill(pid, libc::SIGKILL);
            }
            let _ = self.child.wait();
            self.reaped = true;
        }
        if let Some(handle) = self.drain_thread.take() {
            let _ = handle.join();
        }
        let _ = fs::remove_file(&self.socket_path);
    }
}

enum ServerMode {
    External(ServerEndpoint),
    Managed { workdir: PathBuf, command: Vec<String>, startup_timeout: Duration, state: Mutex<Option<ManagedServer>> },
}

struct SlotPool {
    next_id: usize,
    free: Vec<usize>,
}

impl SlotPool {
    fn new() -> Self {
        Self { next_id: 0, free: Vec::new() }
    }

    fn acquire(&mut self) -> usize {
        self.free.pop().unwrap_or_else(|| {
            let id = self.next_id;
            self.next_id += 1;
            id
        })
    }

    fn release(&mut self, id: usize) {
        self.free.push(id);
    }
}

struct SlotGuard<'a> {
    pool: &'a Mutex<SlotPool>,
    id: usize,
    reusable: bool,
}

impl<'a> SlotGuard<'a> {
    fn acquire(pool: &'a Mutex<SlotPool>) -> Self {
        let id = pool.lock().unwrap().acquire();
        Self { pool, id, reusable: false }
    }

    fn name(&self) -> String {
        format!("isla_{}", self.id)
    }

    /// 仅在远端服务端正常关闭本次仿真连接后调用，将槽位安全归还池中；
    /// 超时、取消或传输错误路径直接丢弃守卫，废弃该槽位号以避免与远端未结束仿真冲突。
    fn release(mut self) {
        self.reusable = true;
    }
}

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        if self.reusable {
            self.pool.lock().unwrap().release(self.id);
        }
    }
}

pub struct TestBenchServer<P: TestBenchServerProfile> {
    config: Arc<PlatformConfig>,
    profile: P,
    entry_mode: EntryMode,
    pub(super) ram_base: u64,
    pub(super) max_cycles: u64,
    pub(super) time_per_cycle: u64,
    timeout: Duration,
    vlen_bits: Option<u32>,
    atomics: bool,
    pub(super) pass_symbol: String,
    pub(super) fail_symbol: String,
    putc_addr: u64,
    no_rvls_check: bool,
    server: ServerMode,
    slots: Mutex<SlotPool>,
}

fn parse_endpoint(raw: &str) -> Result<ServerEndpoint, String> {
    if let Some(addr) = raw.strip_prefix("tcp:") {
        let parsed: SocketAddr = addr.parse().map_err(|e| format!("无效 TCP 地址 {addr}：{e}"))?;
        return Ok(ServerEndpoint::Tcp(parsed));
    }
    if let Ok(parsed) = raw.parse::<SocketAddr>() {
        return Ok(ServerEndpoint::Tcp(parsed));
    }
    Ok(ServerEndpoint::Unix(PathBuf::from(raw.strip_prefix("unix:").unwrap_or(raw))))
}

impl<P: TestBenchServerProfile> TestBenchServer<P> {
    pub(super) fn from_config_with_profile(
        config: Arc<PlatformConfig>,
        overrides: &CliOverrides,
        profile: P,
    ) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Harness {
            ram_size: toml::Value,
            max_cycles: u64,
            timeout_seconds: u64,
            vlen_bits: Option<u32>,
        }
        #[derive(Default, Deserialize)]
        #[serde(default, deny_unknown_fields)]
        struct RunnerConfig {
            entry_mode: Option<String>,
            socket: Option<String>,
            server_command: Option<Vec<String>>,
            startup_timeout_seconds: Option<u64>,
            pass_symbol: Option<String>,
            fail_symbol: Option<String>,
            putc_addr: Option<toml::Value>,
            time_per_cycle: Option<u64>,
            no_rvls_check: Option<bool>,
        }
        let name = P::DISPLAY_NAME;
        if overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, EmuHost::Local))
        {
            return Err(format!("{name} 仅支持本机 socket 执行与内置观测协议"));
        }
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("{name} 的 [platform.harness]：{e}"))?;
        let runner_cfg: RunnerConfig = toml::Value::Table(config.runner_config.clone())
            .try_into()
            .map_err(|e| format!("{name} 的 [platform.runner_config]：{e}"))?;
        let entry_mode = match overrides.runner_entry_mode.as_deref().or(runner_cfg.entry_mode.as_deref()) {
            None | Some("mprv") => EntryMode::Mprv,
            Some("s") => EntryMode::S,
            Some("mret") => EntryMode::Mret,
            Some(other) => return Err(format!("{name} 不支持的 entry_mode：{other}")),
        };
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        let time_per_cycle = runner_cfg.time_per_cycle.unwrap_or(P::DEFAULT_TIME_PER_CYCLE);
        if timeout == 0 || max_cycles == 0 || time_per_cycle == 0 {
            return Err(format!("{name} 的超时秒数、周期上限和每周期时间必须为正数"));
        }
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        let load_window = replay.harness.reserved;
        let ram_size = parse_u64_value(&harness.ram_size, "platform.harness.ram_size")?;
        let ram = replay
            .region(load_window[0], ram_size)
            .filter(|region| region.is_ram() && region.attributes.executable && region.base == load_window[0])
            .ok_or_else(|| format!("{name} 主 RAM 必须从可执行装载窗口起点开始"))?;
        if load_window[1] <= load_window[0] || load_window[1] - load_window[0] > ram.size {
            return Err(format!("{name} 装载窗口超出主 RAM 范围"));
        }
        let putc_addr = runner_cfg
            .putc_addr
            .as_ref()
            .map(|v| parse_u64_value(v, "platform.runner_config.putc_addr"))
            .transpose()?
            .unwrap_or(P::DEFAULT_PUTC_ADDR);
        if putc_addr % 8 != 0
            || !replay.region(putc_addr, 16).is_some_and(|io| !io.attributes.cacheable && io.attributes.writable)
        {
            return Err(format!("{name} 的 putc_addr 必须按 8 字节对齐并位于可写非缓存 MMIO 区域"));
        }
        let pass_symbol = runner_cfg.pass_symbol.unwrap_or_else(|| P::DEFAULT_PASS_SYMBOL.into());
        let fail_symbol = runner_cfg.fail_symbol.unwrap_or_else(|| P::DEFAULT_FAIL_SYMBOL.into());
        if pass_symbol.is_empty()
            || fail_symbol.is_empty()
            || pass_symbol == fail_symbol
            || pass_symbol.contains(char::is_whitespace)
            || fail_symbol.contains(char::is_whitespace)
        {
            return Err(format!("{name} 的 pass_symbol 与 fail_symbol 必须非空、不同且不含空白字符"));
        }
        let server = match (runner_cfg.socket, runner_cfg.server_command) {
            (Some(socket), None) => ServerMode::External(parse_endpoint(&socket)?),
            (None, Some(command)) => {
                if command.is_empty() || command.iter().any(|arg| arg.is_empty()) {
                    return Err(format!("{name} 的 server_command 不能为空"));
                }
                let startup_secs = runner_cfg.startup_timeout_seconds.unwrap_or(P::DEFAULT_STARTUP_TIMEOUT_SECS);
                if startup_secs == 0 {
                    return Err(format!("{name} 的 startup_timeout_seconds 必须为正数"));
                }
                ServerMode::Managed {
                    workdir: config.dut.executable.clone(),
                    command,
                    startup_timeout: Duration::from_secs(startup_secs),
                    state: Mutex::new(None),
                }
            }
            (Some(_), Some(_)) => {
                return Err(format!("{name} 的 socket 与 server_command 不可同时设置"));
            }
            (None, None) => {
                return Err(format!("{name} 必须在 [platform.runner_config] 中配置 socket 或 server_command"));
            }
        };
        let atomics = ram.attributes.atomic_support != crate::isarch::isa::riscv::pma::PmaAtomicSupport::None;
        Ok(Self {
            config,
            profile,
            entry_mode,
            ram_base: ram.base,
            max_cycles,
            time_per_cycle,
            timeout: Duration::from_secs(timeout),
            vlen_bits: harness.vlen_bits,
            atomics,
            pass_symbol,
            fail_symbol,
            putc_addr,
            no_rvls_check: runner_cfg.no_rvls_check.unwrap_or(true),
            server,
            slots: Mutex::new(SlotPool::new()),
        })
    }

    pub(super) fn fail_after(&self) -> u64 {
        self.max_cycles.saturating_mul(self.time_per_cycle)
    }

    fn ensure_server_endpoint(&self, stop: &AtomicBool) -> Result<ServerEndpoint, String> {
        static NEXT_SOCKET_SEQ: AtomicU64 = AtomicU64::new(0);
        let name = P::DISPLAY_NAME;
        match &self.server {
            ServerMode::External(endpoint) => Ok(endpoint.clone()),
            ServerMode::Managed { workdir, command, startup_timeout, state } => {
                let mut guard = state.lock().unwrap();
                if let Some(existing) = guard.as_mut() {
                    match existing.child.try_wait() {
                        Ok(None) => return Ok(ServerEndpoint::Unix(existing.socket_path.clone())),
                        Ok(Some(_)) => existing.reaped = true,
                        Err(_) => {}
                    }
                    *guard = None;
                }
                if !workdir.is_dir() {
                    return Err(format!("{name} 工作目录不存在：{}", workdir.display()));
                }
                let seq = NEXT_SOCKET_SEQ.fetch_add(1, Ordering::Relaxed);
                let socket_path =
                    std::env::temp_dir().join(format!("{}-{:x}-{seq}.sock", P::SOCKET_PREFIX, std::process::id()));
                let _ = fs::remove_file(&socket_path);
                let mut cmd = Command::new(&command[0]);
                cmd.args(&command[1..])
                    .arg("--socket")
                    .arg(&socket_path)
                    .current_dir(workdir)
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .process_group(0);
                let parent_pid = std::process::id() as libc::pid_t;
                unsafe {
                    cmd.pre_exec(move || {
                        if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGTERM) != 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        if libc::getppid() != parent_pid {
                            libc::_exit(1);
                        }
                        Ok(())
                    });
                }
                let mut child = cmd.spawn().map_err(|e| format!("启动 {name} 失败：{e}"))?;
                let stdout = child.stdout.take().expect("piped stdout");
                let stderr = child.stderr.take().expect("piped stderr");
                let (tx, rx) = mpsc::channel::<Result<String, String>>();
                let spawn_reader = |stream: Box<dyn Read + Send>, sender: mpsc::Sender<Result<String, String>>| {
                    std::thread::spawn(move || {
                        let mut reader = BufReader::new(stream);
                        let mut line = String::new();
                        loop {
                            line.clear();
                            match reader.read_line(&mut line) {
                                Ok(0) => break,
                                Ok(_) => {
                                    let _ = sender.send(Ok(line.trim_end().to_owned()));
                                }
                                Err(err) => {
                                    let _ = sender.send(Err(err.to_string()));
                                    break;
                                }
                            }
                        }
                    })
                };
                let out_handle = spawn_reader(Box::new(stdout), tx.clone());
                let err_handle = spawn_reader(Box::new(stderr), tx);

                let started = Instant::now();
                let mut startup_log = Vec::new();
                let mut ready = false;
                while started.elapsed() < *startup_timeout {
                    if stop.load(Ordering::SeqCst) || cancelled_requested() {
                        drop(ManagedServer { child, socket_path, drain_thread: None, reaped: false });
                        let _ = out_handle.join();
                        let _ = err_handle.join();
                        return Err("cancelled".into());
                    }
                    match rx.recv_timeout(Duration::from_millis(100)) {
                        Ok(Ok(line)) => {
                            let is_ready = line.contains(P::READY_MARKER);
                            startup_log.push(line);
                            if startup_log.len() > 64 {
                                startup_log.remove(0);
                            }
                            if is_ready {
                                ready = true;
                                break;
                            }
                        }
                        Ok(Err(err)) => {
                            drop(ManagedServer { child, socket_path, drain_thread: None, reaped: false });
                            let _ = out_handle.join();
                            let _ = err_handle.join();
                            return Err(format!("读取 {name} 启动输出失败：{err}"));
                        }
                        Err(mpsc::RecvTimeoutError::Timeout) => {
                            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                                drop(ManagedServer { child, socket_path, drain_thread: None, reaped: true });
                                let _ = out_handle.join();
                                let _ = err_handle.join();
                                return Err(format!("{name} 启动期提前退出（{status}）：\n{}", startup_log.join("\n")));
                            }
                        }
                        Err(mpsc::RecvTimeoutError::Disconnected) => break,
                    }
                }
                if !ready {
                    let reaped = matches!(child.try_wait(), Ok(Some(_)));
                    drop(ManagedServer { child, socket_path, drain_thread: None, reaped });
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(format!(
                        "{name} 在 {}s 内未就绪：\n{}",
                        startup_timeout.as_secs(),
                        startup_log.join("\n")
                    ));
                }
                let drain_thread = std::thread::spawn(move || {
                    while rx.recv().is_ok() {}
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                });
                *guard = Some(ManagedServer {
                    child,
                    socket_path: socket_path.clone(),
                    drain_thread: Some(drain_thread),
                    reaped: false,
                });
                Ok(ServerEndpoint::Unix(socket_path))
            }
        }
    }
}

impl<P: TestBenchServerProfile> PlatformRunner for TestBenchServer<P> {
    fn supported_feedback(&self) -> Vec<&'static str> {
        vec!["dut_native_perf"]
    }

    fn entry_mode_label(&self, case: &GeneratedCase) -> Option<&'static str> {
        Some(riscv::entry_mode_label(case, self.entry_mode))
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
            return Err(CaseGenerationError::UnobservableState(format!(
                "{} 直比 Isla 期望结局，不支持未建模 Sail 异常",
                P::DISPLAY_NAME
            )));
        }
        self.profile.check_case(case)?;
        let harness = riscv::prepare(case, self.entry_mode, self.vlen_bits, self.atomics)?;
        let mut exits = String::from("checked_exit:\n    j _exit\n");
        for &(reason, code) in riscv::FAILURES {
            if matches!(
                reason,
                "rd" | "memory"
                    | "floating"
                    | "vector"
                    | "csr"
                    | "tval"
                    | "next_pc"
                    | "cause"
                    | "witness"
                    | "privilege"
            ) {
                writeln!(
                    exits,
                    "fail_{reason}:\n    li t1, {}\n    add a0, a0, t1\nfail_{reason}_jump:\n    j _exit",
                    code << 8
                )
                .unwrap();
            } else {
                writeln!(exits, "fail_{reason}:\n    li a0, {code}\nfail_{reason}_jump:\n    j _exit").unwrap();
            }
        }
        writeln!(
            exits,
            ".balign 4
init_trap:
    j fail_init
_exit:
    li t0, {:#x}
    li t1, 73
    sb t1, 0(t0)
    li t1, 61
    sb t1, 0(t0)
    sd a0, 8(t0)
    li t1, 10
    sb t1, 0(t0)
    fence rw, rw
    li t1, 255
    bgtu a0, t1, 1f
    li t1, {}
    beq a0, t1, {}
    li t1, {}
    bgeu a0, t1, {}
1:  j {}
.globl {pass}, {fail}
{pass}:
    j {pass}
{fail}:
    j {fail}",
            self.putc_addr,
            riscv::RETIRED,
            self.pass_symbol,
            riscv::TRAP_BASE,
            self.pass_symbol,
            self.fail_symbol,
            pass = self.pass_symbol,
            fail = self.fail_symbol,
        )
        .unwrap();

        let assembly = harness.render(include_str!("xiangshan.S"), &exits);
        let [base, end] = case.riscv().replay.harness.reserved;
        let address = case.riscv().pc;
        let prep_addr = address.saturating_sub(case.prelude_bytes().len() as u64);
        let layout = case.harness_layout();
        let snapshot_addr = layout.as_ref().map_or_else(|| "ALIGN(16)".to_string(), |l| format!("{:#x}", l.snapshot));
        let enter = layout.as_ref().map_or_else(String::new, |l| l.entry_section());
        let check = layout
            .as_ref()
            .map_or_else(|| "  .text.check ALIGN(4) : { *(.text.check) } :text".to_string(), |l| l.check_sections());
        let linker = format!(
            "OUTPUT_ARCH(\"riscv\")
ENTRY(_start)
PHDRS {{
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
}}
SECTIONS {{
  .text.init {base:#x} : {{ KEEP(*(.text.init)) }} :text
{enter}
  .text.payload_prep {prep_addr:#x} : {{ KEEP(*(.text.payload_prep)) }} :text
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x} - SIZEOF(.text.payload_prep), \"前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
{check}
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot {snapshot_addr} : {{ *(.data.snapshot) *(.rodata.vectors) }} :data
  ASSERT(. <= {end:#x}, \"测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        Ok(PreparedCase { assembly, linker, linker_name: "testbench.ld", gcc_flags: GCC_FLAGS })
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let words = spike::verify_exits(artifact, case, self.entry_mode, self.ram_base, &self.config.dut.name)?;
        let exit = artifact.symbols["_exit"];
        let pass_pc = artifact
            .symbols
            .get(&self.pass_symbol)
            .copied()
            .ok_or_else(|| format!("ELF 缺少符号 {}", self.pass_symbol))?;
        let fail_pc = artifact
            .symbols
            .get(&self.fail_symbol)
            .copied()
            .ok_or_else(|| format!("ELF 缺少符号 {}", self.fail_symbol))?;
        if pass_pc <= exit
            || fail_pc <= exit
            || pass_pc == fail_pc
            || words.get(&pass_pc) != Some(&(0x0000_006f, 4))
            || words.get(&fail_pc) != Some(&(0x0000_006f, 4))
        {
            return Err(format!("{} ELF 的 pass/fail 出口符号位置或自旋指令无效", P::DISPLAY_NAME));
        }
        Ok(())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let started = Instant::now();
        let stop = request.stop;
        let capture_perf = request.feedback.enabled("dut_native_perf");
        let mut perf_counters = BTreeMap::new();
        let mut run = || -> Result<DifftestObservation, String> {
            if stop.load(Ordering::SeqCst) || cancelled_requested() {
                let source = riscv::trap_source_privilege(case, self.entry_mode);
                let mut observation = DifftestObservation::from_sides(
                    sample.sample_id,
                    "cancelled".into(),
                    Some(&case.expected),
                    SideObservation::unobserved(&self.config.dut.name, "execute", Failure::Cancelled.label()),
                    expected_side(&self.config.reference.name, &case.expected, source),
                    RunStatus::Cancelled,
                );
                observation.evidence.extend([
                    ("phase".into(), json!("execute")),
                    ("reason".into(), json!(Failure::Cancelled.label())),
                    ("elapsed".into(), json!(started.elapsed().as_secs_f64())),
                    ("log_complete".into(), json!(false)),
                ]);
                return Ok(observation);
            }
            let directory = directory.canonicalize().map_err(|e| e.to_string())?;
            let dut_dir = directory.join(&self.config.runner);
            fs::create_dir(&dut_dir).map_err(|e| e.to_string())?;
            let elf = artifact.elf.canonicalize().map_err(|e| e.to_string())?;
            let elf_str = elf.to_str().ok_or("ELF 路径非 UTF-8")?;
            if elf_str.chars().any(char::is_whitespace) {
                return Err(format!("{} 不支持含空白字符的 ELF 路径", P::DISPLAY_NAME));
            }
            let elf_bytes = fs::read(&elf).map_err(|e| e.to_string())?;
            let elf_sha256 = format!("{:x}", Sha256::digest(&elf_bytes));

            let endpoint = self.ensure_server_endpoint(stop)?;
            let mut stream = TransportStream::connect(&endpoint, self.timeout, P::DISPLAY_NAME)?;
            let slot = SlotGuard::acquire(&self.slots);
            let slot_name = slot.name();
            let fail_after = self.fail_after();
            let command_line = self.profile.build_command(&CommandContext {
                slot_name: &slot_name,
                elf_path: elf_str,
                pass_symbol: &self.pass_symbol,
                fail_symbol: &self.fail_symbol,
                fail_after,
                no_rvls_check: self.no_rvls_check,
                capture_perf,
            });

            stream.write_all_line(&format!("{command_line}\n"), P::DISPLAY_NAME)?;
            let (response, cancelled, timed_out) =
                stream.read_to_end_cancellable(stop, self.timeout, P::DISPLAY_NAME)?;
            if !cancelled && !timed_out {
                slot.release();
            } else {
                drop(slot);
            }

            let log_path = dut_dir.join("run.log");
            fs::write(&log_path, &response).map_err(|e| e.to_string())?;

            let decoded = if cancelled {
                DecodedResponse { outcome: Outcome::Unobserved(Failure::Cancelled), sim_time: None, wall_ms: None }
            } else if timed_out {
                DecodedResponse { outcome: Outcome::Unobserved(Failure::Timeout), sim_time: None, wall_ms: None }
            } else {
                decode_response_details(&response, fail_after)
            };
            let outcome = decoded.outcome;

            let failure = outcome.failure();
            let asymmetric_hang = matches!(failure, Some(Failure::CycleLimit));
            let status = if asymmetric_hang {
                RunStatus::Completed
            } else {
                match failure {
                    Some(Failure::Cancelled) => RunStatus::Cancelled,
                    Some(failure) => RunStatus::InfraError(failure.label().into()),
                    None => RunStatus::Completed,
                }
            };

            let mut perf_gauges = BTreeMap::new();
            if !cancelled && !timed_out && capture_perf && status == RunStatus::Completed {
                let perf = self.profile.extract_perf(&response, &decoded, self.time_per_cycle);
                perf_counters = perf.counters;
                perf_gauges = perf.gauges;
            }

            let elapsed = started.elapsed().as_secs_f64();
            let source = riscv::trap_source_privilege(case, self.entry_mode);
            let mut dut_evidence = json!({
                "command": command_line,
                "log": log_path,
                "elapsed": elapsed,
                "slot": slot_name,
            });
            if let Some(sim_time) = decoded.sim_time {
                dut_evidence["simulation_time"] = json!(sim_time);
            }
            if capture_perf && status == RunStatus::Completed {
                dut_evidence["perf_gauges"] = json!(&perf_gauges);
                if let Some(&cycles) = perf_counters.get("hardware_cycles") {
                    dut_evidence["hardware_cycles"] = json!(cycles);
                }
            }
            let dut_side = if asymmetric_hang {
                let mut side = SideObservation::new(&self.config.dut.name, ObservedSideOutcome::Hang);
                side.evidence = dut_evidence.as_object().cloned().unwrap_or_default();
                side
            } else {
                outcome.observation(&self.config.dut.name, &case.expected, source, dut_evidence, None)
            };
            let ref_side = expected_side(&self.config.reference.name, &case.expected, source);

            let mut observation = DifftestObservation::from_sides(
                sample.sample_id,
                String::new(),
                Some(&case.expected),
                dut_side,
                ref_side,
                status.clone(),
            );
            observation.bucket = match failure {
                Some(Failure::Cancelled) => "cancelled",
                Some(Failure::Timeout) => "timeout",
                Some(Failure::CycleLimit) => "limit",
                Some(_) => "other-failure",
                None if observation.agree => "agree",
                None if observation.status != RunStatus::Completed => "other-failure",
                None => "dut!=expected",
            }
            .into();
            observation.evidence.extend([
                ("phase".into(), json!("execute")),
                ("elf_sha256".into(), json!(elf_sha256)),
                (
                    "reason".into(),
                    json!(failure.map(Failure::label).or_else(|| {
                        (!observation.agree).then(|| observation.dut.failed_check.as_deref().unwrap_or("outcome"))
                    })),
                ),
                ("command".into(), json!(command_line)),
                ("log".into(), json!(log_path)),
                ("elapsed".into(), json!(elapsed)),
                ("log_complete".into(), json!(!cancelled && !timed_out)),
            ]);
            if let Some(sim_time) = decoded.sim_time {
                observation.evidence.insert("simulation_time".into(), json!(sim_time));
            }
            if capture_perf && status == RunStatus::Completed {
                observation.evidence.insert("perf_gauges".into(), json!(&perf_gauges));
                if let Some(&cycles) = perf_counters.get("hardware_cycles") {
                    observation.evidence.insert("hardware_cycles".into(), json!(cycles));
                }
            }
            Ok(observation)
        };
        let observation = run().unwrap_or_else(|reason| spike::worker_error(&self.config, sample, case, reason));
        ExecutionResult {
            perf_counters,
            dut_wall_secs: Some(started.elapsed().as_secs_f64()),
            ..ExecutionResult::new(request.submit_index, observation)
        }
    }
}

pub(super) fn expected_side(name: &str, expected: &ExpectedOutcome, source_privilege: Privilege) -> SideObservation {
    let outcome = match expected {
        ExpectedOutcome::Retired { .. } => ObservedSideOutcome::Retired,
        ExpectedOutcome::SyncTrap { cause, tval, .. } => ObservedSideOutcome::SyncTrap {
            cause: *cause,
            tval: *tval,
            trap_priv: Some(Privilege::Machine),
            source_priv: Some(source_privilege),
        },
        ExpectedOutcome::WaitForEvent => {
            ObservedSideOutcome::Unobserved { phase: "expected".into(), reason: "wait-for-event".into() }
        }
        ExpectedOutcome::UnmodeledSailException { .. } => {
            ObservedSideOutcome::Unobserved { phase: "expected".into(), reason: "unmodeled-sail-exception".into() }
        }
    };
    SideObservation::new(name, outcome)
}

pub(super) fn parse_done_time(raw: &str) -> Option<DoneTime> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return trimmed.parse::<u64>().ok().map(DoneTime::SimTicks);
    }
    let mut parts = trimmed.split_whitespace();
    let value_str = parts.next()?;
    let unit_raw = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    if !value_str.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return None;
    }
    let value = value_str.parse::<f64>().ok()?;
    if !value.is_finite() || value < 0.0 {
        return None;
    }
    let unit = unit_raw.strip_suffix('.').unwrap_or(unit_raw);
    let wall_ms = match unit {
        "ms" => value,
        "s" => value * 1_000.0,
        "us" | "µs" | "μs" => value / 1_000.0,
        "ns" => value / 1_000_000.0,
        _ => return None,
    };
    wall_ms.is_finite().then_some(DoneTime::WallMs(wall_ms))
}

pub(super) fn sim_time_to_cycles(sim_time: u64, time_per_cycle: u64) -> Option<u64> {
    if time_per_cycle == 0 {
        return None;
    }
    let cycles = sim_time / time_per_cycle;
    (cycles > 0).then_some(cycles)
}

pub(super) fn extract_perf(response: &str, decoded: &DecodedResponse, time_per_cycle: u64) -> PerfExtract {
    let (mut counters, mut gauges) = parse_perf(response);
    if let Some(sim_time) = decoded.sim_time {
        if !counters.contains_key("hardware_cycles") {
            if let Some(cycles) = sim_time_to_cycles(sim_time, time_per_cycle) {
                counters.insert("hardware_cycles".into(), cycles);
            }
        }
    }
    if let Some(wall_ms) = decoded.wall_ms {
        gauges.entry("simulation_wall_ms".into()).or_default().push(wall_ms);
    }
    PerfExtract { counters, gauges }
}

pub(super) fn decode_response_details(response: &str, fail_after: u64) -> DecodedResponse {
    let invalid = DecodedResponse { outcome: Outcome::Unobserved(Failure::InvalidExit), sim_time: None, wall_ms: None };
    let mut done_times = Vec::new();
    let mut fail_times = Vec::new();
    let mut codes = Vec::new();
    let mut invalid_code = false;

    for line in response.lines() {
        if let Some(rest) = line.strip_prefix("I=") {
            if rest.len() == 16 && rest.bytes().all(|b| b.is_ascii_hexdigit()) {
                if let Ok(code) = u64::from_str_radix(rest, 16) {
                    codes.push(code);
                } else {
                    invalid_code = true;
                }
            } else {
                invalid_code = true;
            }
        } else if let Some(rest) = line.strip_prefix("[Done] Simulation done in ") {
            if let Some(done_time) = parse_done_time(rest) {
                done_times.push(done_time);
            } else {
                invalid_code = true;
            }
        } else if let Some(rest) = line.strip_prefix("[Error] Simulation failed at time=") {
            let trimmed = rest.trim();
            if !trimmed.is_empty() && trimmed.bytes().all(|b| b.is_ascii_digit()) {
                if let Ok(time) = trimmed.parse::<u64>() {
                    fail_times.push(time);
                } else {
                    invalid_code = true;
                }
            } else {
                invalid_code = true;
            }
        }
    }

    if invalid_code || codes.len() > 1 {
        return invalid;
    }

    match (done_times.as_slice(), fail_times.as_slice(), codes.as_slice()) {
        (&[done_time], &[], &[code]) => match spike::outcome_code(code) {
            observed @ Outcome::Observed { failed_check: None, .. } => match done_time {
                DoneTime::SimTicks(ticks) => {
                    DecodedResponse { outcome: observed, sim_time: Some(ticks), wall_ms: None }
                }
                DoneTime::WallMs(ms) => DecodedResponse { outcome: observed, sim_time: None, wall_ms: Some(ms) },
            },
            _ => invalid,
        },
        (&[], &[time], &[code]) => {
            if time >= fail_after {
                return invalid;
            }
            match spike::outcome_code(code) {
                Outcome::Observed { failed_check: None, .. } => invalid,
                other => DecodedResponse { outcome: other, sim_time: Some(time), wall_ms: None },
            }
        }
        (&[], &[time], &[]) => {
            if time >= fail_after {
                DecodedResponse {
                    outcome: Outcome::Unobserved(Failure::CycleLimit),
                    sim_time: Some(time),
                    wall_ms: None,
                }
            } else {
                invalid
            }
        }
        _ => invalid,
    }
}

#[cfg(test)]
pub(super) fn decode_response(response: &str, fail_after: u64) -> Outcome {
    decode_response_details(response, fail_after).outcome
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::isarch::fuzz::{
        platform::{runners::build_elf, DifftestObservation, Platform},
        testcase::tests::case,
        FeedbackSelection,
    };
    use crate::isarch::isa::ExpectedOutcome;
    use std::os::unix::net::UnixListener;

    /// 在工作树 `.tmp/` 内创建短路径临时目录，Drop 时自动清理，不触碰 `/tmp`。
    pub(crate) struct WorktreeTempDir {
        path: PathBuf,
    }

    impl WorktreeTempDir {
        pub(crate) fn new(prefix: &str) -> Self {
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let base = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tmp");
            fs::create_dir_all(&base).unwrap();
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("{prefix}{:x}_{seq}", std::process::id()));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(&path).unwrap();
            Self { path }
        }

        pub(crate) fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for WorktreeTempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    /// 在工作树 `.tmp/` 内创建短路径 Unix socket 路径（优先相对路径规避 Linux `sun_path` 108 字节上限），
    /// Drop 时自动删除，不触碰 `/tmp`。
    pub(crate) struct WorktreeTempSocket {
        path: PathBuf,
    }

    impl WorktreeTempSocket {
        pub(crate) fn new(prefix: &str) -> Self {
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let base = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tmp");
            fs::create_dir_all(&base).unwrap();
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            let abs = base.join(format!("{prefix}{seq}.sock"));
            let _ = fs::remove_file(&abs);
            let path = std::env::current_dir()
                .ok()
                .and_then(|cwd| abs.strip_prefix(&cwd).ok().map(Path::to_path_buf))
                .unwrap_or(abs);
            Self { path }
        }

        pub(crate) fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for WorktreeTempSocket {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.path);
        }
    }

    #[test]
    fn slot_guard_reuses_only_after_explicit_release() {
        let pool = Mutex::new(SlotPool::new());
        let first = SlotGuard::acquire(&pool);
        assert_eq!(first.name(), "isla_0");
        first.release();

        let reused = SlotGuard::acquire(&pool);
        assert_eq!(reused.name(), "isla_0");
        // 未调用 release() 即丢弃（模拟超时/取消），必须废弃该槽位号。
        drop(reused);

        let next = SlotGuard::acquire(&pool);
        assert_eq!(next.name(), "isla_1");
        next.release();
    }

    #[test]
    fn decode_response_cross_checks_mmio_code_and_server_status() {
        let pass = "got --name isla_0\n[Progress] Start\nI=0000000000000040\n[Done] Simulation done in 42.1 ms\n";
        assert_eq!(
            decode_response_details(pass, 100_000),
            DecodedResponse {
                outcome: Outcome::Observed { code: 64, failed_check: None },
                sim_time: None,
                wall_ms: Some(42.1),
            }
        );

        let pass_ticks = "got --name isla_0\n[Progress] Start\nI=0000000000000040\n[Done] Simulation done in 420\n";
        assert_eq!(
            decode_response_details(pass_ticks, 100_000),
            DecodedResponse {
                outcome: Outcome::Observed { code: 64, failed_check: None },
                sim_time: Some(420),
                wall_ms: None,
            }
        );

        let trap_pass = "got --name isla_0\nI=0000000000000085\n[Done] Simulation done in 40 ms.\n";
        assert_eq!(
            decode_response_details(trap_pass, 100_000),
            DecodedResponse {
                outcome: Outcome::Observed { code: 133, failed_check: None },
                sim_time: None,
                wall_ms: Some(40.0),
            }
        );

        // #232-style cause mismatch: expected 5, observed 13 (0x8d), failed_check = cause (75 = 0x4b)
        let cause_fail = "got --name isla_0\nI=0000000000004b8d\n[Error] Simulation failed at time=921\n";
        assert_eq!(
            decode_response_details(cause_fail, 100_000),
            DecodedResponse {
                outcome: Outcome::Observed { code: 141, failed_check: Some("cause") },
                sim_time: Some(921),
                wall_ms: None,
            }
        );

        // #233-style retired when trap expected: retired (0x40), failed_check = cause (75 = 0x4b)
        let retired_fail = "got --name isla_0\nI=0000000000004b40\n[Error] Simulation failed at time=751\n";
        assert_eq!(
            decode_response_details(retired_fail, 100_000),
            DecodedResponse {
                outcome: Outcome::Observed { code: 64, failed_check: Some("cause") },
                sim_time: Some(751),
                wall_ms: None,
            }
        );

        let hang = "got --name isla_0\n[Error] Simulation failed at time=100000\n";
        assert_eq!(
            decode_response_details(hang, 100_000),
            DecodedResponse {
                outcome: Outcome::Unobserved(Failure::CycleLimit),
                sim_time: Some(100_000),
                wall_ms: None,
            }
        );

        // 矛盾或格式错误的响应一律判为 InvalidExit
        for bad in [
            "[Done] Simulation done in 10 ms\n",
            "I=0000000000004b40\n[Done] Simulation done in 10 ms\n",
            "I=0000000000000040\n[Error] Simulation failed at time=500\n",
            "I=0000000000000040\nI=0000000000000040\n[Done] Simulation done in 10 ms\n",
            "[Error] Simulation failed at time=500\n",
            "I=badhex\n[Done] Simulation done in 10 ms\n",
            "I=0000000000000040\n[Done] Simulation done in \n",
            "I=0000000000000040\n[Done] Simulation done in abc\n",
            "I=0000000000000040\n[Done] Simulation done in -10\n",
            "I=0000000000000040\n[Done] Simulation done in 42.5\n",
            "I=0000000000000040\n[Done] Simulation done in NaN ms\n",
            "I=0000000000000040\n[Done] Simulation done in -1.0 ms\n",
            "I=0000000000000040\n[Done] Simulation done in 420 bananas\n",
            "I=0000000000000040\n[Done] Simulation done in 10 ms extra\n",
            "I=0000000000000040\n[Done] Simulation done in 10 ms\n[Done] Simulation done in 12 ms\n",
            "I=0000000000004b40\n[Error] Simulation failed at time=+500\n",
            "I=0000000000004b40\n[Error] Simulation failed at time=abc\n",
        ] {
            assert_eq!(decode_response(bad, 100_000), Outcome::Unobserved(Failure::InvalidExit), "{bad}");
        }
    }

    #[test]
    fn parse_done_time_and_sim_time_to_cycles_cover_units_truncation_and_zero_guard() {
        assert_eq!(parse_done_time("420"), Some(DoneTime::SimTicks(420)));
        assert_eq!(parse_done_time("425"), Some(DoneTime::SimTicks(425)));
        assert_eq!(parse_done_time("0"), Some(DoneTime::SimTicks(0)));
        assert_eq!(parse_done_time("42.1 ms"), Some(DoneTime::WallMs(42.1)));
        assert_eq!(parse_done_time("1.5 s"), Some(DoneTime::WallMs(1500.0)));
        assert_eq!(parse_done_time("500 us"), Some(DoneTime::WallMs(0.5)));
        assert_eq!(parse_done_time("500 µs"), Some(DoneTime::WallMs(0.5)));
        assert_eq!(parse_done_time("500 μs"), Some(DoneTime::WallMs(0.5)));
        assert_eq!(parse_done_time("1000 ns"), Some(DoneTime::WallMs(0.001)));
        for bad in [
            "",
            "abc",
            "-5",
            "+5",
            "42.5",
            "NaN ms",
            "inf ms",
            "-1 ms",
            "1e308 s",
            "420 ticks",
            "99999999999999999999999",
        ] {
            assert_eq!(parse_done_time(bad), None, "{bad}");
        }

        // 整除、非整除截断、不足单周期、除零保护
        assert_eq!(sim_time_to_cycles(420, 10), Some(42));
        assert_eq!(sim_time_to_cycles(425, 10), Some(42));
        assert_eq!(sim_time_to_cycles(921, 10), Some(92));
        assert_eq!(sim_time_to_cycles(9, 10), None);
        assert_eq!(sim_time_to_cycles(0, 10), None);
        assert_eq!(sim_time_to_cycles(420, 0), None);

        // WallMs 不误算 hardware_cycles，只记录 simulation_wall_ms
        let wall_decoded = decode_response_details("I=0000000000000040\n[Done] Simulation done in 42.1 ms\n", 100_000);
        let wall_perf = extract_perf("I=0000000000000040\n[Done] Simulation done in 42.1 ms\n", &wall_decoded, 10);
        assert!(wall_perf.counters.is_empty());
        assert_eq!(wall_perf.gauges.get("simulation_wall_ms"), Some(&vec![42.1]));

        // SimTicks 正确换算为 hardware_cycles
        let tick_decoded = decode_response_details("I=0000000000000040\n[Done] Simulation done in 425\n", 100_000);
        let tick_perf = extract_perf("I=0000000000000040\n[Done] Simulation done in 425\n", &tick_decoded, 10);
        assert_eq!(tick_perf.counters.get("hardware_cycles"), Some(&42));
        assert!(tick_perf.gauges.is_empty());
    }

    #[test]
    fn comparison_against_isla_expected_reports_agree_and_mismatch_cleanly() {
        let expected = ExpectedOutcome::SyncTrap {
            cause: 5,
            tval: Some(0x2000_3000),
            source_privilege: Privilege::User,
            partial_checks: Default::default(),
        };
        let ref_side = expected_side("Isla", &expected, Privilege::User);

        let agree_dut = decode_response("I=0000000000000085\n[Done] Simulation done in 12 ms\n", 100_000).observation(
            "VexiiRiscv",
            &expected,
            Privilege::User,
            json!({}),
            None,
        );
        let ok = DifftestObservation::from_sides(
            1,
            "agree".into(),
            Some(&expected),
            agree_dut,
            ref_side,
            RunStatus::Completed,
        );
        assert!(ok.agree);

        let ref_side = expected_side("Isla", &expected, Privilege::User);
        let bad_dut = decode_response("I=0000000000004b8d\n[Error] Simulation failed at time=881\n", 100_000)
            .observation("VexiiRiscv", &expected, Privilege::User, json!({}), None);
        let mismatch = DifftestObservation::from_sides(
            2,
            "dut!=expected".into(),
            Some(&expected),
            bad_dut,
            ref_side,
            RunStatus::Completed,
        );
        assert!(!mismatch.agree);
        assert_eq!(mismatch.isla_cause, Some(5));
        assert_eq!(mismatch.dut_cause, Some(13));
        assert_eq!(mismatch.ref_cause, Some(5));
    }

    struct CustomTestProfile;

    impl TestBenchServerProfile for CustomTestProfile {
        const DISPLAY_NAME: &'static str = "CustomTestBenchServer";
        const SOCKET_PREFIX: &'static str = "ctb";

        fn build_command(&self, ctx: &CommandContext<'_>) -> String {
            format!("{} --custom-tag", default_command(ctx))
        }
    }

    #[test]
    fn custom_profile_reuses_generic_socket_core_end_to_end() {
        let tmp = WorktreeTempDir::new("tb");
        let sock = WorktreeTempSocket::new("cs");
        let sock_path = sock.path();
        let listener = UnixListener::bind(sock_path).unwrap();
        let received = Arc::new(Mutex::new(String::new()));
        let received_srv = Arc::clone(&received);
        let server_thread = std::thread::spawn(move || {
            let (mut conn, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(conn.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            *received_srv.lock().unwrap() = line;
            conn.write_all(b"I=0000000000000040\n[Done] Simulation done in 310\n").unwrap();
        });

        let cfg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv_testbench.toml");
        let load_cfg = || {
            let mut cfg = PlatformConfig::load(&cfg_path, Some(Path::new("/platforms"))).unwrap().unwrap();
            cfg.runner_config.remove("server_command");
            cfg.runner_config.insert("socket".into(), toml::Value::String(format!("unix:{}", sock_path.display())));
            cfg
        };
        let platform = Platform::from_config(load_cfg(), &CliOverrides::default()).unwrap();
        let runner = TestBenchServer::from_config_with_profile(
            Arc::new(load_cfg()),
            &CliOverrides::default(),
            CustomTestProfile,
        )
        .unwrap();
        assert_eq!(runner.supported_feedback(), vec!["dut_native_perf"]);

        let generated = case("vexiiriscv", &0x0010_0093u32.to_le_bytes());
        let prepared = runner.emit_case(&generated).unwrap();
        let run_dir = tmp.path().join("run");
        fs::create_dir(&run_dir).unwrap();
        let built = build_elf(&prepared, &platform.tools, &run_dir, None).unwrap();
        runner.verify_elf(&built, &generated).unwrap();

        let sample: Sample =
            serde_json::from_str(include_str!("../../../../../tests/testcase_fixtures/sv39-load-0/sample.json"))
                .unwrap();
        let feedback = FeedbackSelection::All;
        let stop = AtomicBool::new(false);
        let result = runner.execute(
            &sample,
            &generated,
            &built,
            &run_dir,
            ExecutionRequest { submit_index: 0, stop: &stop, feedback: &feedback },
        );
        server_thread.join().unwrap();

        assert!(received.lock().unwrap().contains("--custom-tag"));
        assert!(result.observation.agree);
        assert_eq!(result.perf_counters.get("hardware_cycles"), Some(&31));
        assert_eq!(result.observation.evidence["hardware_cycles"], json!(31));
        assert_eq!(result.observation.evidence["simulation_time"], json!(310));
    }
}
