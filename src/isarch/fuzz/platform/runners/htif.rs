//! Ara 与 Chipyard 共用的 HTIF 测试桩、现场取证及 Spike 差分判定。
use super::feedback::parse_perf;
use super::process::run_command;
use super::{
    command_line, elf,
    riscv::{self, FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE},
    BuiltArtifact, ExecutionRequest, ExecutionResult, PreparedCase,
};
use crate::isarch::fuzz::platform::{
    observation::{ComparisonScope, ObservedSideOutcome, RunStatus, SideStatus},
    DifftestObservation, PlatformConfig, SideObservation,
};
use crate::isarch::isa::{riscv::EntryMode, ExpectedOutcome, GeneratedCase, Privilege};
use isla_lib::executor::samples::Sample;
use regex::Regex;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fmt::Write,
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{atomic::AtomicBool, LazyLock},
    time::{Duration, Instant},
};

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

// 零退出码与 fesvr 收到 SIGTERM 的结果相同。非零邮箱码由宿主独立回显。
const TSI_COMPLETION: u64 = 73;

pub(super) enum Exit {
    Ara(u64),
    Tsi,
}

pub(super) fn prepare(case: &GeneratedCase, mut harness: riscv::Harness, exit: Exit) -> PreparedCase {
    let mut exits = String::from("checked_exit:\n    j _exit\n");
    for &(reason, code) in FAILURES {
        if matches!(
            reason,
            "rd" | "memory" | "floating" | "vector" | "csr" | "tval" | "next_pc" | "cause" | "witness" | "privilege"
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
    exits.push_str(".balign 4\ninit_trap:\n    j fail_init\n_exit:\n");

    let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
    if hardware_only || matches!(exit, Exit::Tsi) {
        let words = if hardware_only { retired_evidence_words(case).unwrap_or(0) } else { 0 };
        writeln!(harness.snapshot, ".balign 8\nhardware_evidence: .zero {}", (words + 3) * 8).unwrap();
        write_hardware_evidence(&mut exits, words, hardware_only, &exit);
    }
    let linker_name = match exit {
        Exit::Ara(address) => {
            harness.snapshot.insert_str(0, "exit_target: .byte 0\n.balign 8\n");
            writeln!(exits, "    la t0, exit_target\n    lbu t0, 0(t0)\n    bnez t0, spike_exit\n    li t0, {:#x}\n    sd a0, 0(t0)\n1:  j 1b\nspike_exit:\n    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    sd a1, 0(t0)\n1:  j 1b", address).unwrap();
            "ara.ld"
        }
        Exit::Tsi => {
            writeln!(exits, "    la t0, tohost\n    li a1, {}\n    sd a1, 0(t0)\n1:  j 1b", (TSI_COMPLETION << 1) | 1)
                .unwrap();
            "chipyard.ld"
        }
    };
    let assembly = harness.render(include_str!("htif.S"), &exits);
    let [base, end] = case.riscv().replay.harness.reserved;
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
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"HTIF 前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
  .text.check ALIGN(4096) : {{ *(.text.check) }} :text
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot ALIGN(16) : {{ *(.data.snapshot) }} :data
  .stack ALIGN(16) (NOLOAD) : {{ *(.stack) }} :data
  .tohost ALIGN(16) : {{ *(.tohost) }} :htif
  ASSERT(. <= {end:#x}, \"HTIF 测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
    );

    PreparedCase { assembly, linker, linker_name, gcc_flags: GCC_FLAGS }
}

pub(super) fn verify(artifact: &BuiltArtifact, case: &GeneratedCase, mode: EntryMode) -> Result<(), String> {
    if !artifact.symbols.contains_key("tohost") || !artifact.symbols.contains_key("fromhost") {
        return Err("HTIF ELF 缺少 tohost/fromhost".into());
    }
    let target = riscv::landing_write(case, mode).map_err(|error| error.to_string())?;
    let words = elf::verify(artifact, case, target, "fail_init")?;
    let exit = artifact.symbols.get("_exit").copied().ok_or("HTIF ELF 缺少 _exit")?;
    let success = artifact.symbols["checked_exit"];
    let failure_jumps = FAILURES
        .iter()
        .map(|(reason, _)| {
            let label = format!("fail_{reason}_jump");
            artifact.symbols.get(&label).copied().ok_or_else(|| format!("HTIF ELF 缺少 {label}"))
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
                return Err("跳转绕过 HTIF 出口检查".into());
            }
        }
    }

    Ok(())
}

pub(super) struct Commands {
    pub dut: Command,
    pub spike: Command,
    pub dut_dir: PathBuf,
    pub spike_dir: PathBuf,
    pub elf_sha256: String,
    pub coverage_file: Option<PathBuf>,
    pub exit: Exit,
}

pub(super) fn execute(
    config: &PlatformConfig,
    sample: &Sample,
    case: &GeneratedCase,
    request: ExecutionRequest<'_>,
    timeout: Duration,
    setup: impl FnOnce() -> Result<Commands, String>,
) -> ExecutionResult {
    let started = Instant::now();
    let stop = request.stop;
    let mut coverage_file = None;
    let mut perf_counters = BTreeMap::new();
    let run = || -> Result<DifftestObservation, String> {
        let Commands { mut dut, mut spike, dut_dir, spike_dir, elf_sha256, coverage_file: coverage, exit } = setup()?;
        coverage_file = coverage;
        let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
        let (backend, reference_backend) = match exit {
            Exit::Ara(_) => (Backend::Ara, Backend::Spike),
            Exit::Tsi => (Backend::Tsi { hardware_only }, Backend::TsiSpike { hardware_only }),
        };
        let (dut, dut_evidence, counters) =
            run_side(&mut dut, &dut_dir, stop, timeout, backend, request.feedback.enabled("dut_native_perf"))?;
        perf_counters = counters;
        let (reference, ref_evidence, _) = run_side(&mut spike, &spike_dir, stop, timeout, reference_backend, false)?;
        let retired_words = retired_evidence_words(case);
        let failure = [dut, reference].into_iter().filter_map(Outcome::failure).min();
        let status = match failure {
            Some(Failure::Cancelled) => RunStatus::Cancelled,
            Some(failure) => RunStatus::InfraError(failure.label().into()),
            None => RunStatus::Completed,
        };
        let dut_side = dut.observation(
            &config.dut.name,
            case.riscv().privilege,
            &case.expected,
            dut_evidence.clone(),
            retired_words,
        );
        let ref_side = reference.observation(
            &config.reference.name,
            case.riscv().privilege,
            &case.expected,
            ref_evidence,
            retired_words,
        );
        let status = if status == RunStatus::Completed
            && hardware_only
            && [&dut_side, &ref_side].into_iter().any(|side| match side.outcome {
                ObservedSideOutcome::Retired => !side.evidence.contains_key("retired_poststate"),
                ObservedSideOutcome::SyncTrap { tval, .. } => tval.is_none(),
                _ => false,
            }) {
            RunStatus::InfraError("缺少待测核或 Spike 的实际载荷后态证据".into())
        } else {
            status
        };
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
            Some(Failure::Assertion) => "framework-abort",
            Some(_) => "other-failure",
            None if observation.agree => "agree",
            None if observation.status != RunStatus::Completed => "other-failure",
            None if observation.scope == ComparisonScope::HardwareOnlyDiff => "dut!=ref",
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
            ("elapsed".into(), json!(started.elapsed().as_secs_f64())),
            ("log_complete".into(), json!(true)),
        ]);
        Ok(observation)
    };
    let observation = run().unwrap_or_else(|reason| {
        let mut observation = DifftestObservation::from_sides(
            sample.sample_id,
            "worker-error".into(),
            Some(&case.expected),
            SideObservation::unobserved(&config.dut.name, "execute", &reason),
            SideObservation::unobserved(&config.reference.name, "execute", &reason),
            RunStatus::InfraError(reason.clone()),
        );
        observation.evidence.extend([("phase".into(), json!("execute")), ("reason".into(), json!(reason))]);
        observation
    });
    ExecutionResult { submit_index: request.submit_index, observation, coverage_file, perf_counters }
}

// 可确定退休写回范围的整数指令导出落点、32 个整数寄存器和具体内存字。
// 其他指令仍可导出同步异常的 mtval。
fn retired_evidence_words(case: &GeneratedCase) -> Option<usize> {
    let [opcode, ..] = case.instruction_bytes.as_slice() else { unreachable!() };
    if case.instruction_bytes.len() != 4 {
        return None;
    }
    match opcode & 127 {
        0x13 | 0x17 | 0x1b | 0x33 | 0x37 | 0x3b => (),
        0x03 | 0x23 => {
            let access = case.riscv().scalar_access?;
            let end = access.va.checked_add(access.width)?;
            if access.va % access.width != 0
                || !case.riscv().replay.ram_range(access.va, access.width)
                || (access.va..end).any(|address| !case.memory_writes.iter().any(|word| word.address == address & !7))
            {
                return None;
            }
        }
        _ => return None,
    }
    Some(33 + case.memory_writes.len())
}

const EVIDENCE_PREFIX: &str = "49534c4133363700";

fn parse_hardware_evidence(log: &str) -> Option<Vec<u64>> {
    let mut records = log.lines().filter_map(|line| line.strip_prefix(EVIDENCE_PREFIX));
    let record = records.next()?;
    if records.next().is_some()
        || record.is_empty()
        || record.len() % 16 != 0
        || !record.bytes().all(|byte| byte.is_ascii_hexdigit())
    {
        return None;
    }
    record
        .as_bytes()
        .chunks_exact(16)
        .map(|digits| u64::from_str_radix(std::str::from_utf8(digits).unwrap(), 16).ok())
        .collect()
}

fn write_hardware_evidence(exits: &mut String, retired_words: usize, hardware_only: bool, exit: &Exit) {
    // 常规三方检查只输出完整检查码。未建模异常还需要两侧独立采集的实际后态。
    writeln!(exits, "    la s4, hardware_evidence\n    li t1, 0x{EVIDENCE_PREFIX}\n    sd t1, 0(s4)\n    sd a0, 8(s4)\n    li s5, 2").unwrap();
    if hardware_only {
        let skip = match exit {
            Exit::Ara(_) => "evidence_done",
            Exit::Tsi => "evidence_print",
        };
        writeln!(
            exits,
            r"
    li t1, {TRAP_BASE}
    bgeu a0, t1, 1f
    li t1, {RETIRED}
    bne a0, t1, {skip}
    j evidence_capture
1:  li t1, {INTERRUPT_BASE}
    bgeu a0, t1, {skip}
evidence_capture:
    li t1, {RETIRED}
    bne a0, t1, evidence_trap
"
        )
        .unwrap();
        if retired_words == 0 {
            writeln!(exits, "    j {skip}").unwrap();
        } else {
            writeln!(
                exits,
                r"
    la t1, after_test
    sd t1, 16(s4)
    la t0, snapshot
    addi t1, s4, 24
    li t2, 32
1:  ld t3, 0(t0)
    sd t3, 0(t1)
    addi t0, t0, 8
    addi t1, t1, 8
    addi t2, t2, -1
    bnez t2, 1b
    la t0, initial_memory
    la t2, initial_memory_end
2:  beq t0, t2, 3f
    ld t3, 0(t0)
    ld t3, 0(t3)
    sd t3, 0(t1)
    addi t0, t0, 16
    addi t1, t1, 8
    j 2b
3:  li s5, {}
    j evidence_print
",
                retired_words + 2
            )
            .unwrap();
        }
        exits.push_str(
            r"
evidence_trap:
    sd s1, 16(s4)
    li s5, 3
evidence_print:
",
        );
    }
    if matches!(exit, Exit::Ara(_)) {
        exits.push_str("    la t0, exit_target\n    lbu s6, 0(t0)\n    li s9, 0xc0000000\n");
    }
    exits.push_str(
        r"
    la s7, tohost
    li s8, 0x0101000000000000
    li s10, 10
    li t1, 10
    j evidence_putchar
evidence_word:
    ld s11, 0(s4)
    li s10, 60
evidence_digit:
    srl t1, s11, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 1f
    addi t1, t1, 39
1:  addi t1, t1, 48
evidence_putchar:
",
    );
    if matches!(exit, Exit::Ara(_)) {
        exits.push_str("    bnez s6, 1f\n    sb t1, 0(s9)\n    j 2f\n");
    }
    exits.push_str(
        r"
1:  ld t2, 0(s7)
    bnez t2, 1b
    or t1, t1, s8
    sd t1, 0(s7)
2:  li t2, 10
    beq s10, t2, evidence_word
    addi s10, s10, -4
    bgez s10, evidence_digit
    addi s4, s4, 8
    addi s5, s5, -1
    bnez s5, evidence_word
    li t1, 10
",
    );
    if matches!(exit, Exit::Ara(_)) {
        exits.push_str("    bnez s6, 3f\n    sb t1, 0(s9)\n    j evidence_done\n");
    }
    exits.push_str(
        r"
3:  ld t2, 0(s7)
    bnez t2, 3b
    or t1, t1, s8
    sd t1, 0(s7)
4:  ld t2, 0(s7)
    bnez t2, 4b
evidence_done:
",
    );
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
    fn observation(
        self,
        name: &str,
        source: Privilege,
        expected: &ExpectedOutcome,
        mut evidence: Value,
        retired_words: Option<usize>,
    ) -> SideObservation {
        let words: Option<Vec<u64>> = evidence
            .as_object_mut()
            .unwrap()
            .remove("hardware_evidence")
            .and_then(|words| serde_json::from_value(words).unwrap());
        let hardware_only = matches!(expected, ExpectedOutcome::UnmodeledSailException { .. });
        let mut side = match self {
            Self::Observed { code, failed_check } => {
                let outcome = match code {
                    RETIRED => ObservedSideOutcome::Retired,
                    TRAP_BASE..INTERRUPT_BASE => {
                        let cause = code - TRAP_BASE;
                        let tval = match (expected, words.as_deref()) {
                            (ExpectedOutcome::UnmodeledSailException { .. }, Some([actual_code, mtval]))
                                if *actual_code == code =>
                            {
                                Some(*mtval)
                            }
                            (ExpectedOutcome::SyncTrap { cause: expected, tval, .. }, _)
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
                            source_priv: Some(source),
                        }
                    }
                    INTERRUPT_BASE..=255 => ObservedSideOutcome::Interrupt { cause: code - INTERRUPT_BASE },
                    _ => unreachable!(),
                };
                let mut side = SideObservation::new(name, outcome);
                side.failed_check = failed_check.map(str::to_owned);
                if hardware_only && code == RETIRED {
                    if let Some([RETIRED, poststate @ ..]) = words.as_deref() {
                        if Some(poststate.len()) == retired_words {
                            side.evidence.insert("retired_poststate".into(), json!(poststate));
                        }
                    }
                }
                if !hardware_only && matches!(side.outcome, ObservedSideOutcome::SyncTrap { tval: Some(_), .. }) {
                    side.evidence.insert("tval_verified_by_harness".into(), json!(true));
                }
                side
            }
            Self::Unobserved(failure) => SideObservation::unobserved(name, "execute", failure.label()),
        };
        side.evidence.extend(
            evidence
                .as_object()
                .expect("平台运行证据必须是对象")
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
    Tsi { hardware_only: bool },
    TsiSpike { hardware_only: bool },
}

fn run_side(
    command: &mut Command,
    directory: &Path,
    stop: &AtomicBool,
    timeout: Duration,
    backend: Backend,
    capture_perf: bool,
) -> Result<(Outcome, Value, BTreeMap<String, u64>), String> {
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
    let (counters, gauges) = capture_perf.then(|| parse_perf(&log)).unwrap_or_default();
    Ok((
        observed,
        json!({
            "command":arguments,"log":log_path,"process":process,"elapsed":elapsed,
            "reason":observed.reason(),"hardware_evidence":parse_hardware_evidence(&log),"perf_gauges":gauges
        }),
        counters,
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
    if matches!(backend, Backend::Tsi { .. })
        && log.lines().any(|line| {
            line.starts_with("*** FAILED ***")
                && line.contains("(timeout) after")
                && line.ends_with(" simulation cycles")
        })
    {
        return Outcome::Unobserved(Failure::CycleLimit);
    }
    // SimTSI 对所有非零邮箱码执行断言。只剥离与本协议严格匹配的末尾诊断；
    // 此前的任何其他断言、超时或重复的邮箱记录仍使本次运行失败。
    static TSI_STOP: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(&format!(
            concat!(
                r"(?m)^\[\d+\] %Error: TestHarness\.sv:\d+: Assertion failed in TestDriver\.testHarness: ",
                r"Assertion failed: \*\*\* FAILED \*\*\* \(exit code = +{}\)\r?\n\r?\n",
                r#"    at SimTSI\.scala:\d+ assert\(!error, "\*\*\* FAILED \*\*\* \(exit code = %%d\)\\n", exit >> 1\.U\)\r?\n\r?\n"#,
                r"%Error: (?:[^\r\n]*/)?TestHarness\.sv:\d+: Verilog \$stop\r?\nAborting\.\.\.\r?\n\z"
            ),
            TSI_COMPLETION
        )).unwrap()
    });
    let stop = if matches!(backend, Backend::Tsi { .. }) && status == 255 { TSI_STOP.find(log) } else { None };
    let log = stop.as_ref().map_or(log, |suffix| &log[..suffix.start()]);
    if ASSERTION.is_match(log) {
        return Outcome::Unobserved(Failure::Assertion);
    }
    if status < 0 {
        return Outcome::Unobserved(Failure::Signal);
    }
    let code = match backend {
        Backend::Tsi { hardware_only } | Backend::TsiSpike { hardware_only } => {
            let completed = match backend {
                Backend::Tsi { .. } => stop.is_some(),
                Backend::TsiSpike { .. } => status == TSI_COMPLETION as i64,
                _ => unreachable!(),
            };
            let Some(marker) = SPIKE_EXIT.captures(log) else {
                return Outcome::Unobserved(Failure::InvalidExit);
            };
            let before = &log[..marker.get(0).unwrap().start()];
            if !completed
                || marker[2].parse::<u64>() != Ok(TSI_COMPLETION)
                || !log[marker.get(0).unwrap().end()..].trim().is_empty()
                || before.contains("*** FAILED ***")
                || before.contains("Verilog $finish")
            {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            let Some(words) = parse_hardware_evidence(log) else {
                return Outcome::Unobserved(Failure::InvalidExit);
            };
            if !hardware_only && words.len() != 1 {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            words[0]
        }
        Backend::Ara | Backend::Spike => {
            let marker = if matches!(backend, Backend::Ara) { &*ARA_EXIT } else { &*SPIKE_EXIT };
            let mut exits = marker.captures_iter(log);
            let Some(exit) = exits.next() else { return Outcome::Unobserved(Failure::InvalidExit) };
            let Ok(code) = exit[2].parse::<u64>() else { return Outcome::Unobserved(Failure::InvalidExit) };
            if exits.next().is_some() || (code == 0) != (&exit[1] == "SUCCESS") || (code & 255) as i64 != status {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            code
        }
    };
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
