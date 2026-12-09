//! Ara 的单指令测试程序、ELF 布局与双侧退出协议。
use super::process::run_command;
use super::{command_line, BuiltArtifact, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner};
use super::{
    elf,
    riscv::{self, FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE},
};
use crate::isarch::fuzz::platform::{
    observation::{ObservedSideOutcome, RunStatus, SideStatus},
    CliOverrides, DifftestObservation, PlatformConfig, SideObservation,
};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege};
use goblin::elf::{header, program_header as ph, Elf};
use isla_lib::executor::samples::Sample;
use regex::Regex;
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fmt::Write,
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{atomic::AtomicBool, Arc, LazyLock},
    time::{Duration, Instant},
};

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

#[derive(Deserialize)]
struct Harness {
    vlen_bits: u32,
    elen_bits: u32,
    reserved: [toml::Value; 2],
    ram_size: u64,
    exit_address: u64,
    max_cycles: u64,
    timeout_seconds: u64,
}

pub struct AraRunner {
    config: Arc<PlatformConfig>,
    load_window: [u64; 2],
    ram_size: u64,
    exit_address: u64,
    vlen_bits: u32,
    spike_isa: String,
    max_cycles: u64,
    timeout: Duration,
}

impl AraRunner {
    pub fn new(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("Ara 的 [platform.harness]：{e}"))?;
        let mode = overrides
            .runner_entry_mode
            .as_deref()
            .or_else(|| config.runner_config.get("entry_mode").and_then(toml::Value::as_str));
        if mode.is_some_and(|mode| mode != "mprv")
            || overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, crate::isarch::fuzz::options::EmuHost::Local))
        {
            return Err("Ara 配置只支持本机 M 态入口".into());
        }
        let parse = |index: usize| {
            isla_lib::config::parse_u64_value(&harness.reserved[index], &format!("platform.harness.reserved[{index}]"))
        };
        let load_window = [parse(0)?, parse(1)?];
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        if harness.elen_bits != 64 || harness.vlen_bits < 128 || !harness.vlen_bits.is_power_of_two() {
            return Err("Ara 要求 ELEN 为 64，VLEN 为至少 128 的二次幂".into());
        }
        if harness.max_cycles > i32::MAX as u64 || max_cycles > i32::MAX as u64 {
            return Err(format!("Ara 的 max_cycles 不得超过 {}", i32::MAX));
        }
        if load_window[0] != 0x8000_0000
            || load_window[0] >= load_window[1]
            || load_window[0].checked_add(harness.ram_size).is_none_or(|end| end < load_window[1])
            || harness.exit_address % 8 != 0
            || max_cycles == 0
            || timeout == 0
        {
            return Err("Ara 的装载窗口、退出地址或运行限额无效".into());
        }
        Ok(Self {
            config,
            load_window,
            ram_size: harness.ram_size,
            exit_address: harness.exit_address,
            vlen_bits: harness.vlen_bits,
            spike_isa: format!("rv64gcv_zfh_zvfh_zvl{}b", harness.vlen_bits),
            max_cycles,
            timeout: Duration::from_secs(timeout),
        })
    }

    fn elf_image(&self, artifact: &BuiltArtifact) -> Result<(Vec<u8>, usize), String> {
        let symbol = |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("Ara ELF 缺少符号 {name}"));
        let tohost = symbol("tohost")?;
        let fromhost = symbol("fromhost")?;
        let bytes = fs::read(&artifact.elf).map_err(|e| format!("读取 Ara ELF 失败：{e}"))?;
        let elf = Elf::parse(&bytes).map_err(|e| format!("解析 Ara ELF 失败：{e}"))?;
        let [base, end] = self.load_window;
        if !elf.is_64
            || !elf.little_endian
            || elf.header.e_machine != header::EM_RISCV
            || elf.header.e_type != header::ET_EXEC
            || elf.entry != base
            || symbol("_start")? != base
            || elf.program_headers.iter().any(|segment| matches!(segment.p_type, ph::PT_DYNAMIC | ph::PT_INTERP))
        {
            return Err("Ara ELF 必须是入口位于装载窗口起点的静态小端 RISC-V ELF64".into());
        }
        let mut loads = elf.program_headers.iter().filter(|segment| segment.p_type == ph::PT_LOAD).collect::<Vec<_>>();
        if loads.iter().filter(|segment| segment.p_filesz != 0).map(|segment| segment.p_paddr).min() != Some(base)
            || loads.iter().any(|segment| {
                segment.p_vaddr != segment.p_paddr
                    || segment.p_paddr < base
                    || segment.p_paddr.checked_add(segment.p_memsz).is_none_or(|limit| limit > end)
                    || segment.p_filesz > segment.p_memsz
                    || segment.p_offset.checked_add(segment.p_filesz).is_none_or(|limit| limit > bytes.len() as u64)
            })
        {
            return Err("Ara ELF 的 PT_LOAD 段超出装载窗口或文件范围".into());
        }
        loads.sort_unstable_by_key(|segment| segment.p_paddr);
        let mut previous_end = base;
        for segment in loads.iter().filter(|segment| segment.p_memsz != 0) {
            if segment.p_paddr < previous_end {
                return Err("Ara ELF 的 PT_LOAD 内存区间重叠".into());
            }
            previous_end = segment.p_paddr + segment.p_memsz;
        }
        let file_offset = |address: u64, size: u64, flags: u32| {
            let limit = address.checked_add(size)?;
            loads.iter().find_map(|segment| {
                (segment.p_flags & flags == flags
                    && address >= segment.p_vaddr
                    && limit <= segment.p_vaddr + segment.p_filesz)
                    .then(|| (segment.p_offset + (address - segment.p_vaddr)) as usize)
            })
        };
        let stack_bottom = symbol("_stack_bottom")?;
        let stack_top = symbol("_stack_top")?;
        if stack_bottom % 16 != 0
            || stack_bottom.checked_add(4096) != Some(stack_top)
            || stack_top > tohost
            || !loads.iter().any(|segment| {
                segment.is_write()
                    && stack_bottom >= segment.p_vaddr + segment.p_filesz
                    && stack_top <= segment.p_vaddr + segment.p_memsz
            })
        {
            return Err("Ara ELF 的栈必须位于可写的 NOLOAD 区域".into());
        }
        let mailbox = file_offset(tohost, 16, ph::PF_W).ok_or("Ara ELF 的 tohost/fromhost 不在可写文件装载段")?;
        if tohost % 16 != 0 || tohost.checked_add(8) != Some(fromhost) || bytes[mailbox..mailbox + 16] != [0; 16] {
            return Err("Ara ELF 的 tohost/fromhost 对齐、间距或初值错误".into());
        }
        let target = symbol("exit_target")?;
        let selector = file_offset(target, 1, ph::PF_W).ok_or("Ara ELF 的退出选择字节不在可写文件装载段")?;
        if loads
            .iter()
            .filter(|segment| (segment.p_offset..segment.p_offset + segment.p_filesz).contains(&(selector as u64)))
            .count()
            > 1
        {
            return Err("Ara ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射".into());
        }
        if target >= stack_bottom || bytes[selector] != 0 {
            return Err("Ara ELF 的退出选择字节位置或初值错误".into());
        }
        Ok((bytes, selector))
    }
}

impl RegisteredRunner for AraRunner {
    const KEY: &'static str = "ara";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::new(config, overrides)
    }
}

impl PlatformRunner for AraRunner {
    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let sys = case.riscv();
        if sys.privilege != Privilege::Machine
            || sys.satp != 0
            || sys.status & (1 << 17) != 0
            || !sys.pmp_entries.is_empty()
            || matches!(
                case.expected,
                ExpectedOutcome::Retired { post_privilege: Privilege::Supervisor | Privilege::User, .. }
            )
        {
            return Err(CaseGenerationError::UnobservableState("Ara 仅支持机器态、Bare 与无 PMP".into()));
        }
        let harness = riscv::prepare(case, EntryMode::Mprv, Some(self.vlen_bits), false)?;
        let mut exits = String::from("checked_exit:\n    j _exit\n");
        for &(reason, code) in FAILURES {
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
        writeln!(exits, ".balign 4\ninit_trap:\n    j fail_init\n_exit:\n    la t0, exit_target\n    lbu t0, 0(t0)\n    bnez t0, spike_exit\n    li t0, {:#x}\n    sd a0, 0(t0)\n1:  j 1b\nspike_exit:\n    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    sd a1, 0(t0)\n1:  j 1b", self.exit_address).unwrap();
        let assembly = harness.render(include_str!("ara.S"), &exits);
        let [base, end] = self.load_window;
        let address = case.riscv().pc;
        let linker = format!(
            "OUTPUT_ARCH(\"riscv\")
ENTRY(_start)
PHDRS {{
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  htif PT_LOAD FLAGS(6);
}}
SECTIONS {{
  .text.init {base:#x} : {{ KEEP(*(.text.init)) }} :text
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"Ara 前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
  .text.check ALIGN(4096) : {{ *(.text.check) }} :text
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot ALIGN(16) : {{ *(.data.snapshot) }} :data
  .stack ALIGN(16) (NOLOAD) : {{ *(.stack) }} :data
  .tohost ALIGN(16) : {{ *(.tohost) }} :htif
  ASSERT(. <= {end:#x}, \"Ara 测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        Ok(PreparedCase { assembly, linker, linker_name: "ara.ld", gcc_flags: GCC_FLAGS })
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let target = riscv::landing_write(case, EntryMode::Mprv).map_err(|error| error.to_string())?;
        let words = elf::verify(artifact, case, target, "fail_init")?;
        let exit = artifact.symbols.get("_exit").copied().ok_or("Ara ELF 缺少 _exit")?;
        let success = artifact.symbols["checked_exit"];
        let failure_jumps = FAILURES
            .iter()
            .map(|(reason, _)| {
                let label = format!("fail_{reason}_jump");
                artifact.symbols.get(&label).copied().ok_or_else(|| format!("Ara ELF 缺少 {label}"))
            })
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        for (&pc, &(word, width)) in &words {
            if pc == case.riscv().pc {
                continue;
            }
            if let Some(target) = elf::direct_target(pc, word, width)? {
                let authorized = pc == success || failure_jumps.contains(&pc);
                if failure_jumps.contains(&target)
                    || (pc < exit && target >= exit && !(authorized && target == exit))
                    || (pc >= exit && target < exit)
                {
                    return Err("跳转绕过 Ara 出口检查".into());
                }
            }
        }
        self.elf_image(artifact).map(|_| ())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        stop: &AtomicBool,
    ) -> Result<ExecutionResult, String> {
        let directory = directory.canonicalize().map_err(|e| e.to_string())?;
        let ara_dir = directory.join("ara");
        let spike_dir = directory.join("spike");
        fs::create_dir(&ara_dir).and_then(|_| fs::create_dir(&spike_dir)).map_err(|e| e.to_string())?;
        let (mut image, selector) = self.elf_image(artifact)?;
        let elf_sha256 = format!("{:x}", Sha256::digest(&image));
        fs::write(ara_dir.join("program.elf"), &image).map_err(|e| e.to_string())?;
        // Spike 只需要改变可加载的选择字节，指令、数据与所有符号地址保持一致。
        image[selector] = 1;
        let spike_elf = spike_dir.join("program.elf");
        fs::write(&spike_elf, image).map_err(|e| e.to_string())?;
        let mut ara = Command::new(&self.config.dut.executable);
        ara.arg("-c").arg(self.max_cycles.to_string()).arg("-l").arg("ram,program.elf,elf");
        let mut spike = Command::new(&self.config.reference.executable);
        spike
            .arg(format!("--isa={}", self.spike_isa))
            .arg("--pmpregions=0")
            .arg(format!("-m{:#x}:{:#x}", self.load_window[0], self.ram_size))
            .arg(spike_elf);
        let (dut, dut_evidence) = run_side(&mut ara, &ara_dir, stop, self.timeout, Backend::Ara)?;
        let (reference, ref_evidence) = run_side(&mut spike, &spike_dir, stop, self.timeout, Backend::Spike)?;
        let failure = [dut, reference].into_iter().filter_map(Outcome::failure).min();
        let status = match failure {
            Some(Failure::Cancelled) => RunStatus::Cancelled,
            Some(failure) => RunStatus::InfraError(failure.label().into()),
            None => RunStatus::Completed,
        };
        let mut observation = DifftestObservation::from_sides(
            sample.sample_id,
            String::new(),
            Some(&case.expected),
            dut.observation(&self.config.dut.name, &case.expected, dut_evidence.clone()),
            reference.observation(&self.config.reference.name, &case.expected, ref_evidence),
            status,
        );
        observation.bucket = match failure {
            Some(Failure::Cancelled) => "cancelled",
            Some(Failure::Timeout) => "timeout",
            Some(Failure::CycleLimit) => "limit",
            Some(Failure::Assertion) => "framework-abort",
            Some(_) => "other-failure",
            None if observation.agree => "agree",
            None if observation.dut.outcome != observation.reference.outcome
                || matches!(observation.isla_consistent_side, SideStatus::Dut | SideStatus::Ref) =>
            {
                "dut!=ref"
            }
            None => "dut!=expected",
        }
        .into();
        observation.evidence.extend([
            ("phase".into(), json!("execute")),
            ("elf_sha256".into(), json!(elf_sha256)),
            ("reason".into(), json!(failure.map(Failure::label).or(dut.reason()).or(reference.reason()))),
            ("command".into(), dut_evidence["command"].clone()),
            ("log".into(), dut_evidence["log"].clone()),
            ("exit_code".into(), dut_evidence["process"]["exit_code"].clone()),
            ("signal".into(), dut_evidence["process"]["signal"].clone()),
            ("elapsed".into(), dut_evidence["elapsed"].clone()),
            ("log_complete".into(), json!(true)),
        ]);
        Ok(ExecutionResult { observation })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Failure {
    Cancelled,
    Timeout,
    CycleLimit,
    Assertion,
    Signal,
    Spawn,
    InvalidExit,
    InitTrap,
    ObservationTrap,
    UnknownTrap,
}

impl Failure {
    fn label(self) -> &'static str {
        match self {
            Self::Cancelled => "cancelled",
            Self::Timeout => "timeout",
            Self::CycleLimit => "cycle-limit",
            Self::Assertion => "assertion",
            Self::Signal => "signal",
            Self::Spawn => "spawn-error",
            Self::InvalidExit => "invalid-exit",
            Self::InitTrap => "init-trap",
            Self::ObservationTrap => "observation-trap",
            Self::UnknownTrap => "unknown-trap",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Observed { code: u64, failed_check: Option<&'static str> },
    Unobserved(Failure),
}

impl Outcome {
    fn observation(self, name: &str, expected: &ExpectedOutcome, evidence: Value) -> SideObservation {
        let mut side = match self {
            Self::Observed { code, failed_check } => {
                let outcome = match code {
                    RETIRED => ObservedSideOutcome::Retired,
                    TRAP_BASE..INTERRUPT_BASE => {
                        let cause = code - TRAP_BASE;
                        let tval = match expected {
                            ExpectedOutcome::SyncTrap { cause: expected, tval, .. }
                                if cause == *expected && !matches!(failed_check, Some("cause" | "tval")) =>
                            {
                                *tval
                            }
                            _ => None,
                        };
                        ObservedSideOutcome::SyncTrap {
                            cause,
                            tval,
                            trap_priv: Some(Privilege::Machine),
                            source_priv: Some(Privilege::Machine),
                        }
                    }
                    INTERRUPT_BASE..=255 => ObservedSideOutcome::Interrupt { cause: code - INTERRUPT_BASE },
                    _ => unreachable!(),
                };
                let mut side = SideObservation::new(name, outcome);
                side.failed_check = failed_check.map(str::to_owned);
                if matches!(side.outcome, ObservedSideOutcome::SyncTrap { tval: Some(_), .. }) {
                    side.evidence.insert("tval_verified_by_harness".into(), json!(true));
                }
                side
            }
            Self::Unobserved(failure) => SideObservation::unobserved(name, "execute", failure.label()),
        };
        side.evidence.extend(
            evidence
                .as_object()
                .expect("Ara 运行证据必须是对象")
                .iter()
                .map(|(key, value)| (key.clone(), value.clone())),
        );
        side
    }

    fn failure(self) -> Option<Failure> {
        match self {
            Self::Unobserved(failure) => Some(failure),
            _ => None,
        }
    }

    fn reason(self) -> Option<&'static str> {
        match self {
            Self::Observed { failed_check, .. } => failed_check,
            Self::Unobserved(failure) => Some(failure.label()),
        }
    }
}

enum Backend {
    Ara,
    Spike,
}

fn run_side(
    command: &mut Command,
    directory: &Path,
    stop: &AtomicBool,
    timeout: Duration,
    backend: Backend,
) -> Result<(Outcome, Value), String> {
    let log_path: PathBuf = directory.join("run.log");
    let log_file = File::create(&log_path).map_err(|e| e.to_string())?;
    let error_log = log_file.try_clone().map_err(|e| e.to_string())?;
    let arguments = command_line(command);
    command.current_dir(directory).stdin(Stdio::null()).stdout(log_file).stderr(error_log);
    let started = Instant::now();
    let process = run_command(command, Some(stop), timeout);
    let elapsed = started.elapsed().as_secs_f64();
    let log = fs::read(&log_path).map_err(|e| e.to_string())?;
    let log = String::from_utf8_lossy(&log);
    let (observed, process) = match process {
        Ok(process) => {
            let observed = if process.cancelled {
                Outcome::Unobserved(Failure::Cancelled)
            } else if process.timed_out {
                Outcome::Unobserved(Failure::Timeout)
            } else {
                decode_exit(&log, process.code().expect("已退出进程必须有退出状态"), backend)
            };
            (observed, process.evidence())
        }
        Err(error) => (Outcome::Unobserved(Failure::Spawn), json!({"spawn_error":error})),
    };
    Ok((
        observed,
        json!({
            "command":arguments,"log":log_path,"process":process,"elapsed":elapsed,
            "reason":observed.reason()
        }),
    ))
}

fn decode_exit(log: &str, status: i64, backend: Backend) -> Outcome {
    static ARA_EXIT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?m)Core Test \*\*\* (SUCCESS|FAILED) \*\*\* \(tohost =\s*(\d+)\)\r?$").unwrap());
    static SPIKE_EXIT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?m)^\*\*\* (FAILED) \*\*\* \(tohost = (\d+)\)\r?$").unwrap());
    static ASSERTION: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^[ \t]*(?:\[[0-9]+\][ \t]+)?(?:%Error(?:-[A-Z][A-Z0-9_]*)?:|Assertion failed(?::| in |\r?$))")
            .unwrap()
    });
    if matches!(backend, Backend::Ara)
        && log.lines().any(|line| {
            line.starts_with("Simulation timeout of ") && line.ends_with(" cycles reached, shutting down simulation.")
        })
    {
        return Outcome::Unobserved(Failure::CycleLimit);
    }
    if ASSERTION.is_match(log) {
        return Outcome::Unobserved(Failure::Assertion);
    }
    if status < 0 {
        return Outcome::Unobserved(Failure::Signal);
    }
    let marker = match backend {
        Backend::Ara => &*ARA_EXIT,
        Backend::Spike => &*SPIKE_EXIT,
    };
    let mut exits = marker.captures_iter(log);
    let Some(exit) = exits.next() else { return Outcome::Unobserved(Failure::InvalidExit) };
    let Ok(code) = exit[2].parse::<u64>() else { return Outcome::Unobserved(Failure::InvalidExit) };
    if exits.next().is_some() || (code == 0) != (&exit[1] == "SUCCESS") || (code & 255) as i64 != status {
        return Outcome::Unobserved(Failure::InvalidExit);
    }
    let base = code & 255;
    let failed = code >> 8;
    match (base, failed) {
        (65, 0) => Outcome::Unobserved(Failure::InitTrap),
        (66, 0) => Outcome::Unobserved(Failure::ObservationTrap),
        (67, 0) => Outcome::Unobserved(Failure::UnknownTrap),
        (RETIRED | TRAP_BASE..=255, 0) => Outcome::Observed { code: base, failed_check: None },
        (RETIRED | TRAP_BASE..=255, 68..=77) => Outcome::Observed {
            code: base,
            failed_check: Some(FAILURES.iter().find(|(_, code)| *code == failed).unwrap().0),
        },
        _ => Outcome::Unobserved(Failure::InvalidExit),
    }
}

#[cfg(test)]
mod tests;
