//! 基于 Socket 持久仿真服务（如 VexiiRiscv `TestBenchServer`）的通用单核 ELF 执行器。
use super::{
    riscv,
    spike::{self, Failure, Outcome},
    BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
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

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];
const DEFAULT_PASS_SYMBOL: &str = "isla_pass";
const DEFAULT_FAIL_SYMBOL: &str = "isla_fail";
const DEFAULT_PUTC_ADDR: u64 = 0x1000_0000;
const DEFAULT_TIME_PER_CYCLE: u64 = 10;
const DEFAULT_STARTUP_TIMEOUT_SECS: u64 = 120;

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
    fn connect(endpoint: &ServerEndpoint, timeout: Duration) -> Result<Self, String> {
        match endpoint {
            ServerEndpoint::Unix(path) => {
                let stream = UnixStream::connect(path)
                    .map_err(|e| format!("连接 TestBenchServer Unix socket {} 失败：{e}", path.display()))?;
                stream.set_read_timeout(Some(Duration::from_millis(200))).map_err(|e| e.to_string())?;
                stream.set_write_timeout(Some(timeout)).map_err(|e| e.to_string())?;
                Ok(Self::Unix(stream))
            }
            ServerEndpoint::Tcp(addr) => {
                let stream = TcpStream::connect_timeout(addr, timeout)
                    .map_err(|e| format!("连接 TestBenchServer TCP {addr} 失败：{e}"))?;
                stream.set_read_timeout(Some(Duration::from_millis(200))).map_err(|e| e.to_string())?;
                stream.set_write_timeout(Some(timeout)).map_err(|e| e.to_string())?;
                Ok(Self::Tcp(stream))
            }
        }
    }

    fn write_all_line(&mut self, line: &str) -> Result<(), String> {
        let bytes = line.as_bytes();
        match self {
            Self::Unix(s) => s.write_all(bytes).and_then(|_| s.flush()),
            Self::Tcp(s) => s.write_all(bytes).and_then(|_| s.flush()),
        }
        .map_err(|e| format!("向 TestBenchServer 发送命令失败：{e}"))
    }

    fn read_to_end_cancellable(
        &mut self,
        stop: &AtomicBool,
        timeout: Duration,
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
                Err(err) => return Err(format!("读取 TestBenchServer 响应失败：{err}")),
            }
        }
    }
}

struct ManagedServer {
    child: Child,
    socket_path: PathBuf,
    drain_thread: Option<std::thread::JoinHandle<()>>,
}

impl Drop for ManagedServer {
    fn drop(&mut self) {
        let pid = self.child.id() as i32;
        unsafe {
            libc::kill(-pid, libc::SIGKILL);
            libc::kill(pid, libc::SIGKILL);
        }
        let _ = self.child.wait();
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
}

impl<'a> SlotGuard<'a> {
    fn acquire(pool: &'a Mutex<SlotPool>) -> Self {
        let id = pool.lock().unwrap().acquire();
        Self { pool, id }
    }

    fn name(&self) -> String {
        format!("isla_{}", self.id)
    }
}

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        self.pool.lock().unwrap().release(self.id);
    }
}

pub struct TestBenchServerRunner {
    config: Arc<PlatformConfig>,
    entry_mode: EntryMode,
    ram_base: u64,
    max_cycles: u64,
    time_per_cycle: u64,
    timeout: Duration,
    vlen_bits: Option<u32>,
    atomics: bool,
    pass_symbol: String,
    fail_symbol: String,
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

impl RegisteredRunner for TestBenchServerRunner {
    const KEY: &'static str = "testbench_server";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Harness {
            ram_size: toml::Value,
            max_cycles: u64,
            timeout_seconds: u64,
            vlen_bits: Option<u32>,
        }
        #[derive(Deserialize)]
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
        impl Default for RunnerConfig {
            fn default() -> Self {
                Self {
                    entry_mode: None,
                    socket: None,
                    server_command: None,
                    startup_timeout_seconds: None,
                    pass_symbol: None,
                    fail_symbol: None,
                    putc_addr: None,
                    time_per_cycle: None,
                    no_rvls_check: None,
                }
            }
        }
        if overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, EmuHost::Local))
        {
            return Err("TestBenchServer 仅支持本机 socket 执行与内置观测协议".into());
        }
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("TestBenchServer 的 [platform.harness]：{e}"))?;
        let runner_cfg: RunnerConfig = toml::Value::Table(config.runner_config.clone())
            .try_into()
            .map_err(|e| format!("TestBenchServer 的 [platform.runner_config]：{e}"))?;
        let entry_mode = match overrides.runner_entry_mode.as_deref().or(runner_cfg.entry_mode.as_deref()) {
            None | Some("mprv") => EntryMode::Mprv,
            Some("s") => EntryMode::S,
            Some("mret") => EntryMode::Mret,
            Some(other) => return Err(format!("TestBenchServer 不支持的 entry_mode：{other}")),
        };
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        let time_per_cycle = runner_cfg.time_per_cycle.unwrap_or(DEFAULT_TIME_PER_CYCLE);
        if timeout == 0 || max_cycles == 0 || time_per_cycle == 0 {
            return Err("TestBenchServer 的超时秒数、周期上限和每周期时间必须为正数".into());
        }
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        let load_window = replay.harness.reserved;
        let ram_size = parse_u64_value(&harness.ram_size, "platform.harness.ram_size")?;
        let ram = replay
            .region(load_window[0], ram_size)
            .filter(|region| region.is_ram() && region.attributes.executable && region.base == load_window[0])
            .ok_or("TestBenchServer 主 RAM 必须从可执行装载窗口起点开始")?;
        if load_window[1] <= load_window[0] || load_window[1] - load_window[0] > ram.size {
            return Err("TestBenchServer 装载窗口超出主 RAM 范围".into());
        }
        let putc_addr = runner_cfg
            .putc_addr
            .as_ref()
            .map(|v| parse_u64_value(v, "platform.runner_config.putc_addr"))
            .transpose()?
            .unwrap_or(DEFAULT_PUTC_ADDR);
        if putc_addr % 8 != 0
            || !replay.region(putc_addr, 16).is_some_and(|io| !io.attributes.cacheable && io.attributes.writable)
        {
            return Err("TestBenchServer 的 putc_addr 必须按 8 字节对齐并位于可写非缓存 MMIO 区域".into());
        }
        let pass_symbol = runner_cfg.pass_symbol.unwrap_or_else(|| DEFAULT_PASS_SYMBOL.into());
        let fail_symbol = runner_cfg.fail_symbol.unwrap_or_else(|| DEFAULT_FAIL_SYMBOL.into());
        if pass_symbol.is_empty()
            || fail_symbol.is_empty()
            || pass_symbol == fail_symbol
            || pass_symbol.contains(char::is_whitespace)
            || fail_symbol.contains(char::is_whitespace)
        {
            return Err("TestBenchServer 的 pass_symbol 与 fail_symbol 必须非空、不同且不含空白字符".into());
        }
        let server = match (runner_cfg.socket, runner_cfg.server_command) {
            (Some(socket), None) => ServerMode::External(parse_endpoint(&socket)?),
            (None, Some(command)) => {
                if command.is_empty() || command.iter().any(|arg| arg.is_empty()) {
                    return Err("TestBenchServer 的 server_command 不能为空".into());
                }
                let startup_secs = runner_cfg.startup_timeout_seconds.unwrap_or(DEFAULT_STARTUP_TIMEOUT_SECS);
                if startup_secs == 0 {
                    return Err("TestBenchServer 的 startup_timeout_seconds 必须为正数".into());
                }
                ServerMode::Managed {
                    workdir: config.dut.executable.clone(),
                    command,
                    startup_timeout: Duration::from_secs(startup_secs),
                    state: Mutex::new(None),
                }
            }
            (Some(_), Some(_)) => {
                return Err("TestBenchServer 的 socket 与 server_command 不可同时设置".into());
            }
            (None, None) => {
                return Err("TestBenchServer 必须在 [platform.runner_config] 中配置 socket 或 server_command".into());
            }
        };
        let atomics = ram.attributes.atomic_support != crate::isarch::isa::riscv::pma::PmaAtomicSupport::None;
        Ok(Self {
            config,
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
}

impl TestBenchServerRunner {
    fn fail_after(&self) -> u64 {
        self.max_cycles.saturating_mul(self.time_per_cycle)
    }

    fn ensure_server_endpoint(&self, stop: &AtomicBool) -> Result<ServerEndpoint, String> {
        static NEXT_SOCKET_SEQ: AtomicU64 = AtomicU64::new(0);
        match &self.server {
            ServerMode::External(endpoint) => Ok(endpoint.clone()),
            ServerMode::Managed { workdir, command, startup_timeout, state } => {
                let mut guard = state.lock().unwrap();
                if let Some(existing) = guard.as_mut() {
                    if let Ok(None) = existing.child.try_wait() {
                        return Ok(ServerEndpoint::Unix(existing.socket_path.clone()));
                    }
                    *guard = None;
                }
                if !workdir.is_dir() {
                    return Err(format!("TestBenchServer 工作目录不存在：{}", workdir.display()));
                }
                let seq = NEXT_SOCKET_SEQ.fetch_add(1, Ordering::Relaxed);
                let socket_path = std::env::temp_dir().join(format!("vexii-tb-{}-{seq}.sock", std::process::id()));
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
                let mut child = cmd.spawn().map_err(|e| format!("启动 TestBenchServer 失败：{e}"))?;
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
                        drop(ManagedServer { child, socket_path, drain_thread: None });
                        let _ = out_handle.join();
                        let _ = err_handle.join();
                        return Err("cancelled".into());
                    }
                    match rx.recv_timeout(Duration::from_millis(100)) {
                        Ok(Ok(line)) => {
                            let is_ready = line.contains("Waiting for connections");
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
                            drop(ManagedServer { child, socket_path, drain_thread: None });
                            return Err(format!("读取 TestBenchServer 启动输出失败：{err}"));
                        }
                        Err(mpsc::RecvTimeoutError::Timeout) => {
                            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                                drop(ManagedServer { child, socket_path, drain_thread: None });
                                return Err(format!(
                                    "TestBenchServer 启动期提前退出（{status}）：\n{}",
                                    startup_log.join("\n")
                                ));
                            }
                        }
                        Err(mpsc::RecvTimeoutError::Disconnected) => break,
                    }
                }
                if !ready {
                    drop(ManagedServer { child, socket_path, drain_thread: None });
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(format!(
                        "TestBenchServer 在 {}s 内未就绪：\n{}",
                        startup_timeout.as_secs(),
                        startup_log.join("\n")
                    ));
                }
                let drain_thread = std::thread::spawn(move || {
                    while rx.recv().is_ok() {}
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                });
                *guard =
                    Some(ManagedServer { child, socket_path: socket_path.clone(), drain_thread: Some(drain_thread) });
                Ok(ServerEndpoint::Unix(socket_path))
            }
        }
    }
}

impl PlatformRunner for TestBenchServerRunner {
    fn entry_mode_label(&self, case: &GeneratedCase) -> Option<&'static str> {
        Some(riscv::entry_mode_label(case, self.entry_mode))
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
            return Err(CaseGenerationError::UnobservableState(
                "TestBenchServer 直比 Isla 期望结局，不支持未建模 Sail 异常".into(),
            ));
        }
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
            return Err("TestBenchServer ELF 的 pass/fail 出口符号位置或自旋指令无效".into());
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
        let run = || -> Result<DifftestObservation, String> {
            let directory = directory.canonicalize().map_err(|e| e.to_string())?;
            let dut_dir = directory.join(&self.config.runner);
            fs::create_dir(&dut_dir).map_err(|e| e.to_string())?;
            let elf = artifact.elf.canonicalize().map_err(|e| e.to_string())?;
            let elf_str = elf.to_str().ok_or("ELF 路径非 UTF-8")?;
            if elf_str.chars().any(char::is_whitespace) {
                return Err("TestBenchServer 不支持含空白字符的 ELF 路径".into());
            }
            let elf_bytes = fs::read(&elf).map_err(|e| e.to_string())?;
            let elf_sha256 = format!("{:x}", Sha256::digest(&elf_bytes));

            let endpoint = self.ensure_server_endpoint(stop)?;
            let slot = SlotGuard::acquire(&self.slots);
            let slot_name = slot.name();
            let fail_after = self.fail_after();
            let rvls_flag = if self.no_rvls_check { " --no-rvls-check" } else { "" };
            let command_line = format!(
                "--name {slot_name} --no-stdin{rvls_flag} --load-elf {elf_str} --pass-symbol {} --fail-symbol {} --fail-after {fail_after}",
                self.pass_symbol, self.fail_symbol
            );

            let mut stream = TransportStream::connect(&endpoint, self.timeout)?;
            stream.write_all_line(&format!("{command_line}\n"))?;
            let (response, cancelled, timed_out) = stream.read_to_end_cancellable(stop, self.timeout)?;
            drop(slot);

            let log_path = dut_dir.join("run.log");
            fs::write(&log_path, &response).map_err(|e| e.to_string())?;

            let outcome = if cancelled {
                Outcome::Unobserved(Failure::Cancelled)
            } else if timed_out {
                Outcome::Unobserved(Failure::Timeout)
            } else {
                decode_response(&response, fail_after)
            };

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

            let source = riscv::payload_privilege(case, self.entry_mode);
            let dut_evidence = json!({
                "command": command_line,
                "log": log_path,
                "elapsed": started.elapsed().as_secs_f64(),
                "slot": slot_name,
            });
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
                status,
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
                ("elapsed".into(), json!(started.elapsed().as_secs_f64())),
                ("log_complete".into(), json!(!cancelled && !timed_out)),
            ]);
            Ok(observation)
        };
        let observation = run().unwrap_or_else(|reason| spike::worker_error(&self.config, sample, case, reason));
        ExecutionResult {
            dut_wall_secs: Some(started.elapsed().as_secs_f64()),
            ..ExecutionResult::new(request.submit_index, observation)
        }
    }
}

fn expected_side(name: &str, expected: &ExpectedOutcome, source_privilege: Privilege) -> SideObservation {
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

pub(super) fn decode_response(response: &str, fail_after: u64) -> Outcome {
    let mut done_count = 0usize;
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
        } else if line.starts_with("[Done] Simulation done in ") {
            done_count += 1;
        } else if let Some(rest) = line.strip_prefix("[Error] Simulation failed at time=") {
            if let Ok(time) = rest.trim().parse::<u64>() {
                fail_times.push(time);
            } else {
                invalid_code = true;
            }
        }
    }

    if invalid_code || codes.len() > 1 {
        return Outcome::Unobserved(Failure::InvalidExit);
    }

    match (done_count, fail_times.as_slice(), codes.as_slice()) {
        (1, &[], &[code]) => match spike::outcome_code(code) {
            observed @ Outcome::Observed { failed_check: None, .. } => observed,
            _ => Outcome::Unobserved(Failure::InvalidExit),
        },
        (0, &[time], &[code]) => {
            if time >= fail_after {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            match spike::outcome_code(code) {
                Outcome::Observed { failed_check: None, .. } => Outcome::Unobserved(Failure::InvalidExit),
                other => other,
            }
        }
        (0, &[time], &[]) => {
            if time >= fail_after {
                Outcome::Unobserved(Failure::CycleLimit)
            } else {
                Outcome::Unobserved(Failure::InvalidExit)
            }
        }
        _ => Outcome::Unobserved(Failure::InvalidExit),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::{
        platform::{runners::build_elf, DifftestObservation, Platform},
        testcase::tests::case,
    };
    use crate::isarch::isa::ExpectedOutcome;

    fn testbench_config() -> PlatformConfig {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv_testbench.toml");
        PlatformConfig::load(&path, Some(Path::new("/platforms"))).unwrap().unwrap()
    }

    #[test]
    fn config_loads_real_vexiiriscv_layout_and_validates_settings() {
        let cfg = testbench_config();
        assert_eq!(cfg.runner, "testbench_server");
        assert_eq!(cfg.dut.name, "VexiiRiscv");
        assert_eq!(cfg.reference.name, "Isla");
        assert_eq!(cfg.dut.executable, Path::new("/platforms/VexiiRiscv"));
        let runner = TestBenchServerRunner::from_config(Arc::new(cfg), &CliOverrides::default()).unwrap();
        assert_eq!(runner.ram_base, 0x8000_0000);
        assert_eq!(runner.max_cycles, 10_000);
        assert_eq!(runner.fail_after(), 100_000);
        assert_eq!(runner.pass_symbol, "isla_pass");
        assert_eq!(runner.fail_symbol, "isla_fail");
    }

    #[test]
    fn emit_and_verify_elf_produces_pass_and_fail_symbols() {
        let cfg = testbench_config();
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        let generated = case("vexiiriscv", &0x0010_0093u32.to_le_bytes()); // addi x1, x0, 1
        let prepared = platform.runner.emit_case(&generated).unwrap();
        assert!(prepared.assembly.contains(".globl isla_pass, isla_fail"));
        assert!(prepared.assembly.contains("sd a0, 8(t0)"));
        assert!(!prepared.assembly.contains("tohost"));

        let dir = std::env::temp_dir().join(format!("tb-elf-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir(&dir).unwrap();
        let built = build_elf(&prepared, &platform.tools, &dir, None).unwrap();
        assert_eq!(built.symbols["_start"], 0x8000_0000);
        assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
        assert!(built.symbols["isla_pass"] > built.symbols["_exit"]);
        assert!(built.symbols["isla_fail"] > built.symbols["_exit"]);
        assert_eq!(platform.runner.verify_elf(&built, &generated), Ok(()));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn decode_response_cross_checks_mmio_code_and_server_status() {
        let pass = "got --name isla_0\n[Progress] Start\nI=0000000000000040\n[Done] Simulation done in 42.1 ms\n";
        assert_eq!(decode_response(pass, 100_000), Outcome::Observed { code: 64, failed_check: None });

        let trap_pass = "got --name isla_0\nI=0000000000000085\n[Done] Simulation done in 40 ms\n";
        assert_eq!(decode_response(trap_pass, 100_000), Outcome::Observed { code: 133, failed_check: None });

        // #232-style cause mismatch: expected 5, observed 13 (0x8d), failed_check = cause (75 = 0x4b)
        let cause_fail = "got --name isla_0\nI=0000000000004b8d\n[Error] Simulation failed at time=921\n";
        assert_eq!(decode_response(cause_fail, 100_000), Outcome::Observed { code: 141, failed_check: Some("cause") });

        // #233-style retired when trap expected: retired (0x40), failed_check = cause (75 = 0x4b)
        let retired_fail = "got --name isla_0\nI=0000000000004b40\n[Error] Simulation failed at time=751\n";
        assert_eq!(decode_response(retired_fail, 100_000), Outcome::Observed { code: 64, failed_check: Some("cause") });

        let hang = "got --name isla_0\n[Error] Simulation failed at time=100000\n";
        assert_eq!(decode_response(hang, 100_000), Outcome::Unobserved(Failure::CycleLimit));

        // Contradictory combinations must be rejected as InvalidExit
        for bad in [
            "[Done] Simulation done in 10 ms\n",
            "I=0000000000004b40\n[Done] Simulation done in 10 ms\n",
            "I=0000000000000040\n[Error] Simulation failed at time=500\n",
            "I=0000000000000040\nI=0000000000000040\n[Done] Simulation done in 10 ms\n",
            "[Error] Simulation failed at time=500\n",
            "I=badhex\n[Done] Simulation done in 10 ms\n",
        ] {
            assert_eq!(decode_response(bad, 100_000), Outcome::Unobserved(Failure::InvalidExit), "{bad}");
        }
    }

    #[test]
    fn comparison_against_isla_expected_reports_agree_and_mismatch_cleanly() {
        let expected =
            ExpectedOutcome::SyncTrap { cause: 5, tval: Some(0x2000_3000), partial_checks: Default::default() };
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
}
