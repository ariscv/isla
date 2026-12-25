//! 共用 Spike 的单指令测试程序、ELF 布局、HTIF/TSI 与双侧退出协议。
use super::feedback::parse_perf;
use super::process::run_command;
use super::{command_line, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase};
use super::{
    elf,
    riscv::{self, FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE},
};
use crate::isarch::fuzz::platform::{
    observation::{ComparisonScope, ObservedSideOutcome, RunStatus, SideStatus},
    CliOverrides, DifftestObservation, PlatformConfig, SideObservation,
};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege};
use goblin::elf::{header, program_header as ph, Elf};
use isla_lib::executor::samples::Sample;
use regex::Regex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fmt::Write,
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{atomic::AtomicBool, Arc, LazyLock},
    time::{Duration, Instant},
};

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

const RV32_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv32imac", "-mabi=ilp32"];

// 零退出码与 fesvr 收到 SIGTERM 的结果相同。非零邮箱码由宿主独立回显。
const TSI_COMPLETION: u64 = 73;
const TSI_EVIDENCE_WRITE_FAIL: u64 = 0x7fff;

pub trait Dut: Send + Sync {
    const ENTRY_OFFSET: u64 = 0;
    const ATOMICS: bool = false;
    const LINKER_NAME: &'static str;
    const PUTC: u64;
    const XLEN: usize = 64;
    const SPIKE_PRIV: Option<&'static str> = None;
    const SERIAL_LOG: Option<&'static str> = None;
    const SEPARATE_STDERR: bool = false;
    const NATIVE_PERF: bool = false;
    const COVERAGE_ENV: Option<&'static str> = Some("ISLA_COVERAGE_FILE");

    fn side(&self) -> SideConfig {
        SideConfig { backend: self.backend(), serial_log: Self::SERIAL_LOG, separate_stderr: Self::SEPARATE_STDERR }
    }
    fn backend(&self) -> Backend;
    fn vlen(&self) -> Option<u32> {
        None
    }
    fn check_case(&self, case: &GeneratedCase, load_window: [u64; 2], ram_size: u64)
        -> Result<(), CaseGenerationError>;
    fn exit(&self) -> String;
    fn verify_elf(&self, _artifact: &BuiltArtifact, _words: &BTreeMap<u64, (u32, usize)>) -> Result<(), String> {
        Ok(())
    }
    fn prepare(&self, command: &mut Command, directory: &Path, stop: &AtomicBool) -> Result<(), String>;
}

pub(super) fn check_bare_privileges(
    case: &GeneratedCase,
    dut_name: &str,
    allow_user: bool,
) -> Result<(), CaseGenerationError> {
    let sys = case.riscv();
    let supported = |privilege| privilege == Privilege::Machine || (allow_user && privilege == Privilege::User);
    if !supported(sys.privilege)
        || sys.satp != 0
        || sys.status & (1 << 17) != 0
        || matches!(case.expected, ExpectedOutcome::Retired { post_privilege, .. } if !supported(post_privilege))
        || matches!(case.expected, ExpectedOutcome::SyncTrap { source_privilege, .. } if !supported(source_privilege))
    {
        return Err(CaseGenerationError::UnobservableState(format!("{dut_name} 不支持该特权级或地址转换")));
    }
    Ok(())
}

// 以固定宽度输出检查码。只有看到串口记录和仿真器正常停机两项证据才接受结果。
pub(super) fn serial_exit(port: u32, control_offset: u32, stop: u32) -> String {
    let mut text = format!("    li t0, {port:#x}\n");
    for byte in b"\nISLA=" {
        writeln!(text, "    li t1, {byte}\n    sw t1, 0(t0)").unwrap();
    }
    writeln!(
        text,
        "    li t2, 12
2:  srl t1, a0, t2
    andi t1, t1, 15
    sltiu t3, t1, 10
    bnez t3, 3f
    addi t1, t1, 39
3:  addi t1, t1, 48
    sw t1, 0(t0)
    addi t2, t2, -4
    bgez t2, 2b
    li t1, 10
    sw t1, 0(t0)
    li t1, {stop}
    sw t1, {control_offset}(t0)
1:  j 1b
"
    )
    .unwrap();
    text
}

pub(super) enum ExitProtocol {
    Selected { dut_exit: String, store: &'static str, entry_offset: u64, linker_name: &'static str, putc: u64 },
    Htif { linker_name: &'static str },
    Tsi { putchar_evidence: bool },
}

pub(super) fn prepare_case(case: &GeneratedCase, mut harness: riscv::Harness, exit: ExitProtocol) -> PreparedCase {
    let rv32 = case.riscv().replay.xlen == 32;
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
    exits.push_str(if rv32 { ".balign 256\n" } else { ".balign 4\n" });
    exits.push_str("init_trap:\n    j fail_init\n_exit:\n");

    let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
    let (tsi, tsi_putchar) = match exit {
        ExitProtocol::Tsi { putchar_evidence } => (true, putchar_evidence),
        _ => (false, false),
    };
    let putc = match &exit {
        ExitProtocol::Selected { putc, .. } => *putc,
        ExitProtocol::Htif { .. } | ExitProtocol::Tsi { .. } => 0,
    };
    if hardware_only || tsi {
        if case.harness_layout().is_some() {
            harness.snapshot.push_str(".section .data.evidence, \"aw\", @progbits\n");
        }
        let layout = EvidenceLayout::new(case);
        let words = if hardware_only { layout.retired_words() + 2 } else { 2 };
        writeln!(
            harness.snapshot,
            ".balign 8\nhardware_evidence: .dword 0x{EVIDENCE_PREFIX}\n.zero {}",
            (words - 1) * 8
        )
        .unwrap();
        if rv32 || (tsi && !tsi_putchar) {
            let text_bytes = if tsi && !rv32 && hardware_only { words * 20 + 16 } else { words * 16 + 16 };
            writeln!(
                harness.snapshot,
                ".balign 8\nevidence_write: .dword 64, 1, 0, 0, 0, 0, 0, 0\nevidence_text: .zero {text_bytes}"
            )
            .unwrap();
        }
        write_hardware_evidence(&mut exits, &layout, hardware_only, tsi, tsi_putchar, putc);
    }
    let (entry_offset, linker_name) = match exit {
        ExitProtocol::Selected { dut_exit, store, entry_offset, linker_name, .. } => {
            harness.snapshot.insert_str(0, "exit_target: .byte 0\n.balign 8\n");
            writeln!(
                exits,
                "    la t0, exit_target\n    lbu t0, 0(t0)\n    bnez t0, spike_exit\n{dut_exit}spike_exit:\n    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    {store} a1, 0(t0)\n1:  j 1b"
            )
            .unwrap();
            (entry_offset, linker_name)
        }
        ExitProtocol::Htif { linker_name } => {
            writeln!(
                exits,
                "    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\nhtif_store:\n    sd a1, 0(t0)\n1:  j 1b"
            )
            .unwrap();
            (0, linker_name)
        }
        ExitProtocol::Tsi { .. } => {
            writeln!(
                exits,
                "    la t0, tohost\n    li a1, {}\n    sd a1, 0(t0)\n1:  j 1b\nevidence_write_fail:\n    la t0, tohost\n    li a1, {}\n    sd a1, 0(t0)\n2:  j 2b",
                (TSI_COMPLETION << 1) | 1,
                (TSI_EVIDENCE_WRITE_FAIL << 1) | 1,
            )
            .unwrap();
            (0, "chipyard.ld")
        }
    };
    let mut assembly = harness.render(include_str!("spike.S"), &exits);
    if rv32 {
        assembly.insert_str(0, ".option arch, +zicsr, +zifencei\n");
    }
    let [base, end] = case.riscv().replay.harness.reserved;
    let address = case.riscv().pc;
    let entry = base + entry_offset;
    let format = if rv32 { "OUTPUT_FORMAT(elf32-littleriscv)\n" } else { "" };
    // Simple System 的 ELF 装载器把最低物理地址映射到 RAM 起点。
    let boot = if entry_offset == 0 {
        String::new()
    } else {
        format!("  .boot {base:#x} : {{ BYTE(0); . = {entry_offset:#x}; }} :text\n")
    };
    let prep_addr = address.saturating_sub(case.prelude_bytes().len() as u64);
    let layout = case.harness_layout();
    let snapshot_addr = layout.as_ref().map_or_else(|| "ALIGN(16)".to_string(), |l| format!("{:#x}", l.snapshot));
    let enter = layout.as_ref().map_or_else(String::new, |l| l.entry_section());
    let check = layout
        .as_ref()
        .map_or_else(|| "  .text.check ALIGN(4096) : { *(.text.check) } :text".to_string(), |l| l.check_sections());
    let stack = layout.as_ref().map_or_else(|| "ALIGN(16)".to_string(), |l| format!("{:#x}", l.stack()));
    let evidence = layout
        .as_ref()
        .map_or_else(String::new, |l| format!("  .data.evidence {:#x} : {{ *(.data.evidence) }} :data", l.evidence()));
    let linker = format!(
        "{format}OUTPUT_ARCH(\"riscv\")
ENTRY(_start)
PHDRS {{
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  htif PT_LOAD FLAGS(6);
}}
SECTIONS {{
{boot}  .text.init {entry:#x} : {{ KEEP(*(.text.init)) }} :text
{enter}
  .text.payload_prep {prep_addr:#x} : {{ KEEP(*(.text.payload_prep)) }} :text
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x} - SIZEOF(.text.payload_prep), \"前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
{check}
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
{evidence}
  .data.snapshot {snapshot_addr} : {{ *(.data.snapshot) }} :data
  .stack {stack} (NOLOAD) : {{ *(.stack) }} :data
  .tohost ALIGN(16) : {{ *(.tohost) }} :htif
  ASSERT(. <= {end:#x}, \"测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
    );
    PreparedCase { assembly, linker, linker_name, gcc_flags: if rv32 { RV32_FLAGS } else { GCC_FLAGS } }
}

pub(super) fn verify_exits(
    artifact: &BuiltArtifact,
    case: &GeneratedCase,
    mode: EntryMode,
    entry: u64,
    dut_name: &str,
) -> Result<BTreeMap<u64, (u32, usize)>, String> {
    let target = riscv::landing_write(case, mode).map_err(|error| error.to_string())?;
    let untaken = riscv::untaken_shadow_write(case, mode).map_err(|error| error.to_string())?;
    let words = elf::verify(
        artifact,
        case,
        target,
        untaken.as_ref().map(|(addr, bytes)| (*addr, bytes.as_slice())),
        "fail_init",
        entry,
    )?;
    let exit = artifact.symbols.get("_exit").copied().ok_or("ELF 缺少 _exit")?;
    let success = artifact.symbols["checked_exit"];
    let failure_jumps = FAILURES
        .iter()
        .map(|(reason, _)| {
            let label = format!("fail_{reason}_jump");
            artifact.symbols.get(&label).copied().ok_or_else(|| format!("ELF 缺少 {label}"))
        })
        .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
    let after = artifact.symbols["after_test"];
    let shadow_end = after + case.fallthrough_shadow_bytes().len() as u64;
    for (&pc, &(word, width)) in &words {
        if pc == case.riscv().pc || (after..shadow_end).contains(&pc) {
            continue;
        }
        if let Some(target) = elf::direct_target(pc, word, width)? {
            let authorized = pc == success || failure_jumps.contains(&pc);
            if failure_jumps.contains(&target)
                || (pc < exit && target >= exit && !(authorized && target == exit))
                || (pc >= exit && target < exit)
            {
                return Err(format!("跳转绕过 {dut_name} 出口检查"));
            }
        }
    }
    Ok(words)
}

pub(super) struct PairCommands {
    pub dut: Command,
    pub spike: Command,
    pub dut_dir: PathBuf,
    pub spike_dir: PathBuf,
    pub elf_sha256: String,
    pub coverage_file: Option<PathBuf>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_pair(
    config: &PlatformConfig,
    sample: &Sample,
    case: &GeneratedCase,
    entry_mode: EntryMode,
    started: Instant,
    elf_sha256: String,
    (dut, dut_evidence): (Outcome, Value),
    (reference, ref_evidence): (Outcome, Value),
) -> Result<DifftestObservation, String> {
    let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
    let retired_words = hardware_only.then(|| EvidenceLayout::new(case).retired_words());
    let dut_failure = dut.failure();
    let ref_failure = reference.failure();
    let asymmetric_dut_fault =
        ref_failure.is_none() && matches!(dut_failure, Some(Failure::CycleLimit | Failure::Assertion));
    let failure =
        if asymmetric_dut_fault { None } else { [dut, reference].into_iter().filter_map(Outcome::failure).min() };
    let status = match failure {
        Some(Failure::Cancelled) => RunStatus::Cancelled,
        Some(failure) => RunStatus::InfraError(failure.label().into()),
        None => RunStatus::Completed,
    };
    let source = riscv::trap_source_privilege(case, entry_mode);
    let dut_side = if asymmetric_dut_fault {
        let outcome = match dut_failure.unwrap() {
            Failure::CycleLimit => ObservedSideOutcome::Hang,
            Failure::Assertion => ObservedSideOutcome::AssertionCrash {
                reason: dut_evidence["assertion_line"].as_str().unwrap_or("assertion").into(),
            },
            _ => unreachable!(),
        };
        let mut side = SideObservation::new(&config.dut.name, outcome);
        side.evidence = dut_evidence.as_object().cloned().unwrap_or_default();
        side
    } else {
        dut.observation(&config.dut.name, &case.expected, source, dut_evidence.clone(), retired_words)
    };
    let ref_side = reference.observation(&config.reference.name, &case.expected, source, ref_evidence, retired_words);
    let status = if status == RunStatus::Completed
        && hardware_only
        && [&dut_side, &ref_side].into_iter().any(|side| match side.outcome {
            ObservedSideOutcome::Retired => !side.evidence.contains_key("retired_poststate"),
            ObservedSideOutcome::SyncTrap { tval, .. } => tval.is_none(),
            ObservedSideOutcome::Hang | ObservedSideOutcome::AssertionCrash { .. } => false,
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
}

pub(super) fn worker_error(
    config: &PlatformConfig,
    sample: &Sample,
    case: &GeneratedCase,
    reason: String,
) -> DifftestObservation {
    let (bucket, status) = if reason == "cancelled" {
        ("cancelled", RunStatus::Cancelled)
    } else {
        ("worker-error", RunStatus::InfraError(reason.clone()))
    };
    let mut observation = DifftestObservation::from_sides(
        sample.sample_id,
        bucket.into(),
        Some(&case.expected),
        SideObservation::unobserved(&config.dut.name, "execute", &reason),
        SideObservation::unobserved(&config.reference.name, "execute", &reason),
        status,
    );
    observation.evidence.extend([("phase".into(), json!("execute")), ("reason".into(), json!(reason))]);
    observation
}

#[allow(clippy::too_many_arguments)]
pub(super) fn execute_pair(
    config: &PlatformConfig,
    sample: &Sample,
    case: &GeneratedCase,
    request: ExecutionRequest<'_>,
    entry_mode: EntryMode,
    timeout: Duration,
    dut_backend: impl Into<SideConfig>,
    ref_backend: Backend,
    capture_perf: bool,
    setup: impl FnOnce() -> Result<PairCommands, String>,
) -> ExecutionResult {
    let started = Instant::now();
    let stop = request.stop;
    let mut coverage_file = None;
    let mut perf_counters = BTreeMap::new();
    let mut dut_cpu_secs = None;
    let mut dut_wall_secs = None;
    let run = || -> Result<DifftestObservation, String> {
        let PairCommands { mut dut, mut spike, dut_dir, spike_dir, elf_sha256, coverage_file: coverage } = setup()?;
        coverage_file = coverage;
        let (dut, dut_evidence, counters, cpu_secs, wall_secs) =
            run_side_with_rusage(&mut dut, &dut_dir, stop, timeout, dut_backend, capture_perf)?;
        perf_counters = counters;
        dut_cpu_secs = cpu_secs;
        dut_wall_secs = Some(wall_secs);
        let (reference, ref_evidence, _) = run_side(&mut spike, &spike_dir, stop, timeout, ref_backend, false)?;
        finish_pair(
            config,
            sample,
            case,
            entry_mode,
            started,
            elf_sha256,
            (dut, dut_evidence),
            (reference, ref_evidence),
        )
    };
    let observation = run().unwrap_or_else(|reason| worker_error(config, sample, case, reason));
    ExecutionResult {
        coverage_file,
        perf_counters,
        dut_cpu_secs,
        dut_wall_secs,
        ..ExecutionResult::new(request.submit_index, observation)
    }
}

pub struct SpikeRunner<D> {
    pub(super) config: Arc<PlatformConfig>,
    pub(super) load_window: [u64; 2],
    pub(super) ram_size: u64,
    pub(super) spike_isa: String,
    pub(super) timeout: Duration,
    pub(super) dut: D,
}

impl<D: Dut> SpikeRunner<D> {
    pub(super) fn rv32(
        config: Arc<PlatformConfig>,
        overrides: &CliOverrides,
        dut: D,
        base: u64,
    ) -> Result<Self, String> {
        if config.isa != "riscv32"
            || overrides.runner_entry_mode.is_some()
            || overrides.runner_observer.is_some()
            || overrides.max_cycles.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, crate::isarch::fuzz::options::EmuHost::Local))
        {
            return Err("RV32IMC 只支持本机 M 态入口与墙钟超时".into());
        }
        let replay = crate::isarch::isa::riscv::Riscv32Isa::replay_config(&config.architecture, &config.harness)?;
        let load_window = replay.harness.reserved;
        let timeout = overrides.timeout.unwrap_or(isla_lib::config::parse_u64_value(
            config.harness.get("timeout_seconds").ok_or("缺少 timeout_seconds")?,
            "timeout_seconds",
        )?);
        let region = replay.region(base, 1).ok_or("缺少复位 RAM")?;
        if timeout == 0
            || region.base != base
            || load_window[0] != base
            || load_window[1] <= base
            || !region.is_ram()
            || !region.attributes.executable
            || region.size > (1u64 << 32) - base
            || load_window[1] - base > region.size
            || replay.harness.payload_addr.is_none_or(|pc| pc <= base + D::ENTRY_OFFSET)
        {
            return Err("RV32 入口、RAM、载荷窗口或超时无效".into());
        }
        Ok(Self {
            config,
            load_window,
            ram_size: region.size,
            spike_isa: "rv32imc".into(),
            timeout: Duration::from_secs(timeout),
            dut,
        })
    }

    pub(super) fn elf_image(&self, artifact: &BuiltArtifact) -> Result<(Vec<u8>, usize), String> {
        let platform = &self.config.dut.name;
        let symbol =
            |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("{platform} ELF 缺少符号 {name}"));
        let tohost = symbol("tohost")?;
        let fromhost = symbol("fromhost")?;
        let bytes = fs::read(&artifact.elf).map_err(|e| format!("读取 {platform} ELF 失败：{e}"))?;
        let elf = Elf::parse(&bytes).map_err(|e| format!("解析 {platform} ELF 失败：{e}"))?;
        let [base, end] = self.load_window;
        let rv32 = D::XLEN == 32;
        let entry = base + D::ENTRY_OFFSET;
        if elf.is_64 == rv32
            || !elf.little_endian
            || elf.header.e_machine != header::EM_RISCV
            || elf.header.e_type != header::ET_EXEC
            || elf.entry != entry
            || symbol("_start")? != entry
            || elf.program_headers.iter().any(|segment| matches!(segment.p_type, ph::PT_DYNAMIC | ph::PT_INTERP))
        {
            return Err("测试 ELF 的位宽、静态链接属性或入口不符合平台配置".into());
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
            return Err(format!("{platform} ELF 的 PT_LOAD 段超出装载窗口或文件范围"));
        }
        loads.sort_unstable_by_key(|segment| segment.p_paddr);
        let mut previous_end = base;
        for segment in loads.iter().filter(|segment| segment.p_memsz != 0) {
            if segment.p_paddr < previous_end {
                return Err(format!("{platform} ELF 的 PT_LOAD 内存区间重叠"));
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
            return Err(format!("{platform} ELF 的栈必须位于可写的 NOLOAD 区域"));
        }
        let mailbox = file_offset(tohost, 16, ph::PF_W)
            .ok_or_else(|| format!("{platform} ELF 的 tohost/fromhost 不在可写文件装载段"))?;
        if tohost % 16 != 0 || tohost.checked_add(8) != Some(fromhost) || bytes[mailbox..mailbox + 16] != [0; 16] {
            return Err(format!("{platform} ELF 的 tohost/fromhost 对齐、间距或初值错误"));
        }
        let target = symbol("exit_target")?;
        let selector = file_offset(target, 1, ph::PF_W)
            .ok_or_else(|| format!("{platform} ELF 的退出选择字节不在可写文件装载段"))?;
        if loads
            .iter()
            .filter(|segment| (segment.p_offset..segment.p_offset + segment.p_filesz).contains(&(selector as u64)))
            .count()
            > 1
        {
            return Err(format!("{platform} ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射"));
        }
        if target >= stack_bottom || bytes[selector] != 0 {
            return Err(format!("{platform} ELF 的退出选择字节位置或初值错误"));
        }
        Ok((bytes, selector))
    }
}

impl<D: Dut> PlatformRunner for SpikeRunner<D> {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = Vec::new();
        if D::NATIVE_PERF {
            channels.push("dut_native_perf");
        }
        if D::COVERAGE_ENV.is_some() && self.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let sys = case.riscv();
        let rv32 = D::XLEN == 32;
        if D::XLEN != sys.replay.xlen {
            return Err(CaseGenerationError::UnobservableState("不匹配的 XLEN".into()));
        }
        self.dut.check_case(case, self.load_window, self.ram_size)?;
        let harness = riscv::prepare(case, EntryMode::Mprv, self.dut.vlen(), D::ATOMICS)?;
        Ok(prepare_case(
            case,
            harness,
            ExitProtocol::Selected {
                dut_exit: self.dut.exit(),
                store: if rv32 { "sw" } else { "sd" },
                entry_offset: D::ENTRY_OFFSET,
                linker_name: D::LINKER_NAME,
                putc: D::PUTC,
            },
        ))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let words = verify_exits(
            artifact,
            case,
            EntryMode::Mprv,
            self.load_window[0] + D::ENTRY_OFFSET,
            &self.config.dut.name,
        )?;
        self.elf_image(artifact)?;
        self.dut.verify_elf(artifact, &words)
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let stop = request.stop;
        let capture_perf = D::NATIVE_PERF && request.feedback.enabled("dut_native_perf");
        let verilator_cov = self.config.dut.verilator_coverage && request.feedback.enabled("verilator_cov");
        execute_pair(
            &self.config,
            sample,
            case,
            request,
            EntryMode::Mprv,
            self.timeout,
            self.dut.side(),
            Backend::Spike,
            capture_perf,
            || {
                let mut coverage_file = None;
                let directory = directory.canonicalize().map_err(|e| e.to_string())?;
                let dut_dir = directory.join(&self.config.runner);
                let spike_dir = directory.join("spike");
                fs::create_dir(&dut_dir).and_then(|_| fs::create_dir(&spike_dir)).map_err(|e| e.to_string())?;
                let (mut image, selector) = self.elf_image(artifact)?;
                let elf_sha256 = format!("{:x}", Sha256::digest(&image));
                fs::write(dut_dir.join("program.elf"), &image).map_err(|e| e.to_string())?;
                // Spike 只需要改变可加载的选择字节，指令、数据与所有符号地址保持一致。
                image[selector] = 1;
                let spike_elf = spike_dir.join("program.elf");
                fs::write(&spike_elf, image).map_err(|e| e.to_string())?;
                let mut dut = Command::new(&self.config.dut.executable);
                self.dut.prepare(&mut dut, &dut_dir, stop)?;
                if let Some(variable) = D::COVERAGE_ENV {
                    let always_dump = self.config.dut.verilator_coverage
                        && crate::isarch::fuzz::difftest::env_flag_enabled("ISLA_ALWAYS_DUMP_COV");
                    if verilator_cov || always_dump {
                        let path = dut_dir.join("coverage.dat");
                        dut.env(variable, &path);
                        if verilator_cov {
                            coverage_file = Some(path);
                        }
                    } else {
                        dut.env_remove(variable);
                    }
                }
                let mut spike = Command::new(&self.config.reference.executable);
                if let Some(privilege) = D::SPIKE_PRIV {
                    spike.arg(format!("--priv={privilege}"));
                }
                let regions = case.riscv().replay.pmp.as_ref().map_or(0, |pmp| pmp.usable_entries);
                spike
                    .arg(format!("--isa={}", self.spike_isa))
                    .arg(format!("--pmpregions={regions}"))
                    .arg(format!("-m{:#x}:{:#x}", self.load_window[0], self.ram_size))
                    .arg(spike_elf);
                Ok(PairCommands { dut, spike, dut_dir, spike_dir, elf_sha256, coverage_file })
            },
        )
    }
}

// 协议以 64 位小端字保存 PC、x0..x31、可用的浮点状态及样本涉及的内存。
// RV32 的寄存器高半字由快照区的零初值提供。
struct EvidenceLayout {
    rv32: bool,
    float: bool,
    memory_words: usize,
}

impl EvidenceLayout {
    fn new(case: &GeneratedCase) -> Self {
        let sys = case.riscv();
        Self { rv32: sys.replay.xlen == 32, float: riscv::hardware_float(case), memory_words: case.memory_writes.len() }
    }

    fn retired_words(&self) -> usize {
        crate::isarch::isa::riscv::replay::HarnessLayout::retired_words(self.float, self.memory_words)
    }
}

pub(super) const EVIDENCE_PREFIX: &str = "49534c4133363700";

pub(super) fn parse_hardware_evidence(log: &str) -> Option<Vec<u64>> {
    let mut records = log.lines().filter_map(|line| line.strip_prefix(EVIDENCE_PREFIX));
    let record = records.next()?;
    if records.next().is_some() || record.is_empty() {
        return None;
    }
    if let Some(sparse) = record.strip_prefix('S') {
        if sparse.len() < 8 || (sparse.len() - 8) % 20 != 0 || !sparse.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return None;
        }
        let count = usize::from_str_radix(&sparse[..4], 16).ok()?;
        let expected_entries = usize::from_str_radix(&sparse[4..8], 16).ok()?;
        if count == 0 || expected_entries > count {
            return None;
        }
        let actual_entries = (sparse.len() - 8) / 20;
        if actual_entries != expected_entries {
            return None;
        }
        let mut words = vec![0u64; count];
        let mut prev_idx: Option<usize> = None;
        for entry in sparse.as_bytes()[8..].chunks_exact(20) {
            let idx = usize::from_str_radix(std::str::from_utf8(&entry[..4]).unwrap(), 16).ok()?;
            let val = u64::from_str_radix(std::str::from_utf8(&entry[4..]).unwrap(), 16).ok()?;
            if idx >= count || val == 0 || prev_idx.is_some_and(|prev| idx <= prev) {
                return None;
            }
            prev_idx = Some(idx);
            words[idx] = val;
        }
        return Some(words);
    }
    if record.len() % 16 != 0 || !record.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return None;
    }
    record
        .as_bytes()
        .chunks_exact(16)
        .map(|digits| u64::from_str_radix(std::str::from_utf8(digits).unwrap(), 16).ok())
        .collect()
}

fn write_hardware_evidence(
    exits: &mut String,
    layout: &EvidenceLayout,
    hardware_only: bool,
    tsi: bool,
    tsi_putchar: bool,
    putc: u64,
) {
    let (load, store, slot) = if layout.rv32 { ("lw", "sw", 4) } else { ("ld", "sd", 8) };
    writeln!(exits, "    la s4, hardware_evidence\n    {store} a0, 8(s4)\n    li s5, 2").unwrap();
    if hardware_only {
        let skip = if tsi { "evidence_print" } else { "evidence_done" };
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
    {store} s2, 16(s4)
    la t0, snapshot
    addi t1, s4, 24
    li t2, 32
1:  {load} t3, 0(t0)
    {store} t3, 0(t1)
    addi t0, t0, {slot}
    addi t1, t1, 8
    addi t2, t2, -1
    bnez t2, 1b"
        )
        .unwrap();
        if layout.float {
            exits.push_str("    li t3, 0x6000\n    csrs mstatus, t3\n");
            for index in 0..32 {
                writeln!(exits, "    fsd f{index}, {}(t1)", index * 8).unwrap();
            }
            exits.push_str("    csrr t3, fcsr\n    sd t3, 256(t1)\n    addi t1, t1, 264\n");
        }
        // initial_memory 还可能包含取指页表。只复制来自样本的内存字。
        let memory_bytes = layout.memory_words * 16;
        writeln!(
            exits,
            r"    la t0, initial_memory
    li t2, {memory_bytes}
    add t2, t0, t2
2:  beq t0, t2, 3f
    {load} t3, 0(t0)
    {load} t3, 0(t3)
    {store} t3, 0(t1)
    addi t0, t0, {}
    addi t1, t1, {slot}
    j 2b
3:  li s5, {}
    j evidence_print
evidence_trap:
    {store} s1, 16(s4)
    li s5, 3
evidence_print:",
            slot * 2,
            layout.retired_words() + 2
        )
        .unwrap();
    }
    if !tsi {
        writeln!(exits, "    la t0, exit_target\n    lbu s6, 0(t0)\n    li s9, {putc:#x}").unwrap();
    }
    if layout.rv32 {
        // RV32 不能原子写入 64 位 HTIF 控制台命令。Spike 通过请求块一次输出整行。
        exits.push_str(
            r"
    la s7, evidence_text
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
1:  li s10, 60
2:  srli t2, s10, 5
    slli t2, t2, 2
    add t2, s4, t2
    lw t1, 0(t2)
    srl t1, t1, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 3f
    addi t1, t1, 39
3:  addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 2b
    addi s4, s4, 8
    addi s5, s5, -1
    bnez s5, 1b
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
    la t0, evidence_text
    bnez s6, 5f
4:  lbu t1, 0(t0)
    sw t1, 0(s9)
    addi t0, t0, 1
    bne t0, s7, 4b
    j evidence_done
5:  la t1, evidence_write
    sw t0, 16(t1)
    sub t2, s7, t0
    sw t2, 24(t1)
    la t0, tohost
    fence rw, rw
    sw t1, 0(t0)
6:  lw t1, 8(t0)
    beqz t1, 6b
    sw zero, 8(t0)
evidence_done:
",
        );
        return;
    }
    if tsi && !tsi_putchar {
        // Chipyard SimTSI 每次逐字节 HTIF putchar 约耗时 ~1000 周期；改为单次 HTIF SYS_write(1, buf, len)
        // 批量写出，并在 hardware_only 模式下采用无损稀疏十六进制编码跳过零字，消除 27x 吞吐瓶颈。
        if hardware_only {
            exits.push_str(
                r"
    la s7, evidence_text
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
    ld s11, 0(s4)
    li s10, 60
1:  srl t1, s11, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 2f
    addi t1, t1, 39
2:  addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 1b
    addi s4, s4, 8
    addi s5, s5, -1
    li t1, 83
    sb t1, 0(s7)
    addi s7, s7, 1
    li s10, 12
3:  srl t1, s5, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 4f
    addi t1, t1, 39
4:  addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 3b
    mv s8, s7
    addi s7, s7, 4
    li s9, 0
    li t4, 0
5:  bgeu t4, s5, 9f
    ld s11, 0(s4)
    beqz s11, 8f
    addi s9, s9, 1
    li s10, 12
6:  srl t1, t4, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 7f
    addi t1, t1, 39
7:  addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 6b
    li s10, 60
61: srl t1, s11, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 71f
    addi t1, t1, 39
71: addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 61b
8:  addi s4, s4, 8
    addi t4, t4, 1
    j 5b
9:  li s10, 12
93: srl t1, s9, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 94f
    addi t1, t1, 39
94: addi t1, t1, 48
    sb t1, 0(s8)
    addi s8, s8, 1
    addi s10, s10, -4
    bgez s10, 93b
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
    la t5, evidence_text
    sub t6, s7, t5
    la t1, evidence_write
    la t0, tohost
90: li t3, 64
    sd t3, 0(t1)
    sd t5, 16(t1)
    sd t6, 24(t1)
    fence rw, rw
    sd t1, 0(t0)
91: ld t3, 8(t0)
    beqz t3, 91b
    sd zero, 8(t0)
    ld t3, 0(t1)
    blez t3, 92f
    bgtu t3, t6, 92f
    add t5, t5, t3
    sub t6, t6, t3
    bnez t6, 90b
    j evidence_done
92: j evidence_write_fail
evidence_done:
",
            );
        } else {
            exits.push_str(
                r"
    la s7, evidence_text
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
1:  ld s11, 0(s4)
    li s10, 60
2:  srl t1, s11, s10
    andi t1, t1, 15
    sltiu t2, t1, 10
    bnez t2, 3f
    addi t1, t1, 39
3:  addi t1, t1, 48
    sb t1, 0(s7)
    addi s7, s7, 1
    addi s10, s10, -4
    bgez s10, 2b
    addi s4, s4, 8
    addi s5, s5, -1
    bnez s5, 1b
    li t1, 10
    sb t1, 0(s7)
    addi s7, s7, 1
    la t5, evidence_text
    sub t6, s7, t5
    la t1, evidence_write
    la t0, tohost
40: li t3, 64
    sd t3, 0(t1)
    sd t5, 16(t1)
    sd t6, 24(t1)
    fence rw, rw
    sd t1, 0(t0)
4:  ld t3, 8(t0)
    beqz t3, 4b
    sd zero, 8(t0)
    ld t3, 0(t1)
    blez t3, 42f
    bgtu t3, t6, 42f
    add t5, t5, t3
    sub t6, t6, t3
    bnez t6, 40b
    j evidence_done
42: j evidence_write_fail
evidence_done:
",
            );
        }
        return;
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
    if !tsi {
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
    if !tsi {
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
pub(super) enum Failure {
    Cancelled,
    Timeout,
    CycleLimit,
    Assertion,
    EvidenceWriteFail,
    Signal,
    Spawn,
    Load,
    InvalidExit,
    InitTrap,
    ObservationTrap,
    UnknownTrap,
}

impl Failure {
    pub(super) fn label(self) -> &'static str {
        match self {
            Self::Cancelled => "cancelled",
            Self::Timeout => "timeout",
            Self::CycleLimit => "cycle-limit",
            Self::Assertion => "assertion",
            Self::EvidenceWriteFail => "evidence-write-fail",
            Self::Signal => "signal",
            Self::Spawn => "spawn-error",
            Self::Load => "argument-or-load-error",
            Self::InvalidExit => "invalid-exit",
            Self::InitTrap => "init-trap",
            Self::ObservationTrap => "observation-trap",
            Self::UnknownTrap => "unknown-trap",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    Observed { code: u64, failed_check: Option<&'static str> },
    Unobserved(Failure),
}

impl Outcome {
    pub(super) fn observation(
        self,
        name: &str,
        expected: &ExpectedOutcome,
        source_privilege: Privilege,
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
                                if cause == *expected
                                    && !matches!(failed_check, Some("cause" | "tval" | "privilege")) =>
                            {
                                *tval
                            }
                            _ => None,
                        };
                        ObservedSideOutcome::SyncTrap {
                            cause,
                            tval,
                            trap_priv: Some(Privilege::Machine),
                            source_priv: (failed_check != Some("privilege")).then_some(source_privilege),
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
            evidence.as_object().expect("运行证据必须是对象").iter().map(|(key, value)| (key.clone(), value.clone())),
        );
        side
    }

    pub(super) fn failure(self) -> Option<Failure> {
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

#[derive(Clone, Copy)]
pub enum Backend {
    Ara,
    Cva6,
    Ibex,
    VexRiscv,
    VexiiRiscv { max_cycles: u64 },
    Spike,
    Tsi { hardware_only: bool },
    TsiSpike { hardware_only: bool },
}

pub struct SideConfig {
    backend: Backend,
    serial_log: Option<&'static str>,
    separate_stderr: bool,
}

impl From<Backend> for SideConfig {
    fn from(backend: Backend) -> Self {
        Self { backend, serial_log: None, separate_stderr: false }
    }
}

pub(super) fn run_side(
    command: &mut Command,
    directory: &Path,
    stop: &AtomicBool,
    timeout: Duration,
    side: impl Into<SideConfig>,
    capture_perf: bool,
) -> Result<(Outcome, Value, BTreeMap<String, u64>), String> {
    let (observed, evidence, counters, _, _) =
        run_side_with_rusage(command, directory, stop, timeout, side, capture_perf)?;
    Ok((observed, evidence, counters))
}

pub(super) fn run_side_with_rusage(
    command: &mut Command,
    directory: &Path,
    stop: &AtomicBool,
    timeout: Duration,
    side: impl Into<SideConfig>,
    capture_perf: bool,
) -> Result<(Outcome, Value, BTreeMap<String, u64>, Option<f64>, f64), String> {
    let SideConfig { backend, serial_log, separate_stderr } = side.into();
    let log_path: PathBuf = directory.join("run.log");
    let log_file = File::create(&log_path).map_err(|e| e.to_string())?;
    let stderr_path = separate_stderr.then(|| directory.join("stderr.log"));
    let error_log = match &stderr_path {
        Some(path) => File::create(path),
        None => log_file.try_clone(),
    }
    .map_err(|e| e.to_string())?;
    let arguments = command_line(command);
    command.current_dir(directory).stdin(Stdio::null()).stdout(log_file).stderr(error_log);
    let started = Instant::now();
    let process = run_command(command, Some(stop), timeout);
    let elapsed = started.elapsed().as_secs_f64();
    let log = fs::read(&log_path).map_err(|e| e.to_string())?;
    let log = String::from_utf8_lossy(&log);
    let stderr = stderr_path.as_ref().map(fs::read).transpose().map_err(|e| e.to_string())?;
    let stderr = String::from_utf8_lossy(stderr.as_deref().unwrap_or_default());
    let serial_path = serial_log.map(|name| directory.join(name));
    let serial = serial_path.as_ref().map(fs::read_to_string);
    let (observed, process, cpu_secs) = match process {
        Ok(process) => {
            let observed = if process.cancelled {
                Outcome::Unobserved(Failure::Cancelled)
            } else if process.timed_out {
                Outcome::Unobserved(Failure::Timeout)
            } else {
                decode_exit(
                    &log,
                    &stderr,
                    process.code().expect("已退出进程必须有退出状态"),
                    backend,
                    serial.as_ref().and_then(|result| result.as_deref().ok()),
                )
            };
            let cpu_secs = process.cpu_secs;
            (observed, process.evidence(), cpu_secs)
        }
        Err(error) => (Outcome::Unobserved(Failure::Spawn), json!({"spawn_error":error}), None),
    };
    let (counters, gauges) = if capture_perf {
        if stderr.is_empty() {
            parse_perf(&log)
        } else {
            let combined = format!("{log}\n{stderr}");
            parse_perf(&combined)
        }
    } else {
        Default::default()
    };
    let hardware_evidence = match &serial {
        Some(file) => file.as_deref().ok().and_then(parse_hardware_evidence),
        None => parse_hardware_evidence(&log),
    };
    let log_source = if separate_stderr { "stdout" } else { "merged" };
    let assertion_detail = if observed == Outcome::Unobserved(Failure::EvidenceWriteFail) {
        None
    } else {
        extract_assertion_line(&stderr)
            .map(|line| (line.to_owned(), "stderr"))
            .or_else(|| extract_assertion_line(&log).map(|line| (line.to_owned(), log_source)))
    };
    let mut evidence = json!({
        "command":arguments,"log":log_path,"process":process,"elapsed":elapsed,
        "reason":observed.reason(),"hardware_evidence":hardware_evidence,"perf_gauges":gauges
    });
    if let Some((line, source)) = assertion_detail {
        evidence["assertion_line"] = json!(line);
        evidence["assertion_source"] = json!(source);
    }
    if let Some(path) = stderr_path {
        evidence["stderr_log"] = json!(path);
    }
    if let Some(path) = serial_path {
        evidence["serial_log"] = json!(path);
        if let Some(Err(error)) = serial {
            evidence["serial_error"] = json!(error.to_string());
        }
    }
    Ok((observed, evidence, counters, cpu_secs, elapsed))
}

fn assertion_regex() -> &'static Regex {
    static ASSERTION: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
            r"(?m)^[ \t]*(?:\[[0-9]+\][ \t]+)?(?:%Error(?:-[A-Z][A-Z0-9_]*)?:[^\r\n]*Assertion failed[^\r\n]*|Assertion failed(?::| in )[^\r\n]+)",
        )
        .unwrap()
    });
    &ASSERTION
}

fn extract_assertion_line(log: &str) -> Option<&str> {
    assertion_regex().find(log).map(|m| m.as_str().trim())
}

pub(super) fn decode_exit(log: &str, stderr: &str, status: i64, backend: Backend, serial: Option<&str>) -> Outcome {
    static ARA_EXIT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?m)Core Test \*\*\* (SUCCESS|FAILED) \*\*\* \(tohost =\s*(\d+)\)\r?$").unwrap());
    static CVA6_EXIT: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^program\.elf \*\*\* (SUCCESS|FAILED) \*\*\* \(tohost = (\d+)\) after [0-9]+ cycles\r?$")
            .unwrap()
    });
    static SPIKE_EXIT: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?m)^\*\*\* (FAILED) \*\*\* \(tohost = (\d+)\)\r?$").unwrap());
    let assertion = assertion_regex();
    static RUNTIME_ERROR: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?m)^[ \t]*(?:\[[0-9]+\][ \t]+)?%Error(?:-[A-Z][A-Z0-9_]*)?:").unwrap());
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
        ))
        .unwrap()
    });
    static TSI_WRITE_FAIL_STOP: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(&format!(
            concat!(
                r"(?m)^\[\d+\] %Error: TestHarness\.sv:\d+: Assertion failed in TestDriver\.testHarness: ",
                r"Assertion failed: \*\*\* FAILED \*\*\* \(exit code = +{}\)\r?\n\r?\n",
                r#"    at SimTSI\.scala:\d+ assert\(!error, "\*\*\* FAILED \*\*\* \(exit code = %%d\)\\n", exit >> 1\.U\)\r?\n\r?\n"#,
                r"%Error: (?:[^\r\n]*/)?TestHarness\.sv:\d+: Verilog \$stop(?:\r?\nAborting\.\.\.)?"
            ),
            TSI_EVIDENCE_WRITE_FAIL
        ))
        .unwrap()
    });
    if matches!(backend, Backend::Tsi { .. }) && status == 255 {
        if let Some(fail_stop) = TSI_WRITE_FAIL_STOP.find(log) {
            let prefix = &log[..fail_stop.start()];
            if !assertion.is_match(prefix) && !assertion.is_match(stderr) {
                return Outcome::Unobserved(Failure::EvidenceWriteFail);
            }
        }
    }
    if matches!(backend, Backend::TsiSpike { .. })
        && SPIKE_EXIT.captures(log).is_some_and(|cap| cap[2].parse::<u64>() == Ok(TSI_EVIDENCE_WRITE_FAIL))
        && !assertion.is_match(log)
        && !assertion.is_match(stderr)
    {
        return Outcome::Unobserved(Failure::EvidenceWriteFail);
    }
    let stop = if matches!(backend, Backend::Tsi { .. }) && status == 255 { TSI_STOP.find(log) } else { None };
    let log = stop.as_ref().map_or(log, |suffix| &log[..suffix.start()]);
    if assertion.is_match(log) || assertion.is_match(stderr) {
        return Outcome::Unobserved(Failure::Assertion);
    }
    if RUNTIME_ERROR.is_match(log) || RUNTIME_ERROR.is_match(stderr) {
        return Outcome::Unobserved(Failure::InvalidExit);
    }
    if status < 0 {
        return Outcome::Unobserved(Failure::Signal);
    }
    let code = match backend {
        Backend::VexiiRiscv { max_cycles } => return super::vexiiriscv::decode_mmio(log, stderr, status, max_cycles),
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
        Backend::Ibex | Backend::VexRiscv => {
            let (completion, output) = match backend {
                Backend::Ibex => {
                    let Some(serial) = serial else { return Outcome::Unobserved(Failure::InvalidExit) };
                    ("Terminating simulation by software request.", serial)
                }
                Backend::VexRiscv => ("SUCCESS run", log),
                _ => unreachable!(),
            };
            let mut exits = output.lines().filter_map(|line| line.strip_prefix("ISLA="));
            let Some(code) = exits.next() else { return Outcome::Unobserved(Failure::InvalidExit) };
            if status != 0
                || log.lines().filter(|line| *line == completion).count() != 1
                || exits.next().is_some()
                || code.len() != 4
                || !code.bytes().all(|c| c.is_ascii_hexdigit())
            {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            u64::from_str_radix(code, 16).unwrap()
        }
        Backend::Ara | Backend::Cva6 | Backend::Spike => {
            let marker = match backend {
                Backend::Ara => &*ARA_EXIT,
                Backend::Cva6 => &*CVA6_EXIT,
                Backend::Spike => &*SPIKE_EXIT,
                _ => unreachable!(),
            };
            let mut exits = marker.captures_iter(log);
            let Some(exit) = exits.next() else { return Outcome::Unobserved(Failure::InvalidExit) };
            let Ok(code) = exit[2].parse::<u64>() else { return Outcome::Unobserved(Failure::InvalidExit) };
            if exits.next().is_some() || (code == 0) != (&exit[1] == "SUCCESS") || (code & 255) as i64 != status {
                return Outcome::Unobserved(Failure::InvalidExit);
            }
            // RVFI 超过 +time_out 后给出 0xffffffff，驱动右移一位作为退出码。
            if matches!(backend, Backend::Cva6) && code == 0x7fff_ffff {
                return Outcome::Unobserved(Failure::CycleLimit);
            }
            code
        }
    };
    outcome_code(code)
}

pub(super) fn outcome_code(code: u64) -> Outcome {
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
#[path = "spike/tests.rs"]
mod tests;
