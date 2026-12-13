//! 共享单指令程序、双侧 ELF、Spike HTIF 退出协议和后态比较。
use super::feedback::parse_perf;
use super::process::run_command;
use super::{command_line, BuiltArtifact, ExecutionRequest, ExecutionResult, PreparedCase};
use super::{
    elf,
    riscv::{self, FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE},
};
use crate::isarch::fuzz::platform::{
    observation::{ComparisonScope, ObservedSideOutcome, RunStatus, SideStatus},
    DifftestObservation, PlatformConfig, SideObservation,
};
use crate::isarch::isa::{riscv::EntryMode, ExpectedOutcome, GeneratedCase, Privilege};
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

pub(super) struct SpikePair {
    pub config: Arc<PlatformConfig>,
    pub load_window: [u64; 2],
    pub ram_size: u64,
    pub spike_isa: String,
    pub timeout: Duration,
}

impl SpikePair {
    pub fn elf_image(&self, artifact: &BuiltArtifact) -> Result<(Vec<u8>, usize), String> {
        let dut = &self.config.dut.name;
        let symbol =
            |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("{dut} ELF 缺少符号 {name}"));
        let tohost = symbol("tohost")?;
        let fromhost = symbol("fromhost")?;
        let bytes = fs::read(&artifact.elf).map_err(|e| format!("读取 {dut} ELF 失败：{e}"))?;
        let elf = Elf::parse(&bytes).map_err(|e| format!("解析 {dut} ELF 失败：{e}"))?;
        let [base, end] = self.load_window;
        if !elf.is_64
            || !elf.little_endian
            || elf.header.e_machine != header::EM_RISCV
            || elf.header.e_type != header::ET_EXEC
            || elf.entry != base
            || symbol("_start")? != base
            || elf.program_headers.iter().any(|segment| matches!(segment.p_type, ph::PT_DYNAMIC | ph::PT_INTERP))
        {
            return Err(format!("{dut} ELF 必须是入口位于装载窗口起点的静态小端 RISC-V ELF64"));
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
            return Err(format!("{dut} ELF 的 PT_LOAD 段超出装载窗口或文件范围"));
        }
        loads.sort_unstable_by_key(|segment| segment.p_paddr);
        let mut previous_end = base;
        for segment in loads.iter().filter(|segment| segment.p_memsz != 0) {
            if segment.p_paddr < previous_end {
                return Err(format!("{dut} ELF 的 PT_LOAD 内存区间重叠"));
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
            return Err(format!("{dut} ELF 的栈必须位于可写的 NOLOAD 区域"));
        }
        let mailbox = file_offset(tohost, 16, ph::PF_W)
            .ok_or_else(|| format!("{dut} ELF 的 tohost/fromhost 不在可写文件装载段"))?;
        if tohost % 16 != 0 || tohost.checked_add(8) != Some(fromhost) || bytes[mailbox..mailbox + 16] != [0; 16] {
            return Err(format!("{dut} ELF 的 tohost/fromhost 对齐、间距或初值错误"));
        }
        let target = symbol("exit_target")?;
        let selector =
            file_offset(target, 1, ph::PF_W).ok_or_else(|| format!("{dut} ELF 的退出选择字节不在可写文件装载段"))?;
        if loads
            .iter()
            .filter(|segment| (segment.p_offset..segment.p_offset + segment.p_filesz).contains(&(selector as u64)))
            .count()
            > 1
        {
            return Err(format!("{dut} ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射"));
        }
        if target >= stack_bottom || bytes[selector] != 0 {
            return Err(format!("{dut} ELF 的退出选择字节位置或初值错误"));
        }
        Ok((bytes, selector))
    }

    pub fn prepare(
        &self,
        case: &GeneratedCase,
        mut harness: riscv::Harness,
        linker_name: &'static str,
        putc: u64,
        dut_exit: &str,
    ) -> PreparedCase {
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
        exits.push_str(".balign 4\ninit_trap:\n    j fail_init\n_exit:\n");
        if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
            let words = retired_evidence_words(case).unwrap_or(0);
            harness.snapshot.push_str(&format!(".balign 8\nhardware_evidence: .zero {}\n", (words + 3) * 8));
            write_hardware_evidence(&mut exits, words, case.memory_writes.len(), putc);
        }
        writeln!(exits, "    la t0, exit_target\n    lbu t0, 0(t0)\n    bnez t0, spike_exit\n{dut_exit}\nspike_exit:\n    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    sd a1, 0(t0)\n1:  j 1b").unwrap();
        let assembly = harness.render(include_str!("htif.S"), &exits);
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
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
  .text.check ALIGN(4096) : {{ *(.text.check) }} :text
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot ALIGN(16) : {{ *(.data.snapshot) }} :data
  .stack ALIGN(16) (NOLOAD) : {{ *(.stack) }} :data
  .tohost ALIGN(16) : {{ *(.tohost) }} :htif
  ASSERT(. <= {end:#x}, \"测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        PreparedCase { assembly, linker, linker_name, gcc_flags: GCC_FLAGS }
    }

    pub fn verify_elf(
        &self,
        artifact: &BuiltArtifact,
        case: &GeneratedCase,
    ) -> Result<BTreeMap<u64, (u32, usize)>, String> {
        let target = riscv::landing_write(case, EntryMode::Mprv).map_err(|error| error.to_string())?;
        let words = elf::verify(artifact, case, target, "fail_init")?;
        let exit = artifact.symbols.get("_exit").copied().ok_or("ELF 缺少 _exit")?;
        let success = artifact.symbols["checked_exit"];
        let failure_jumps = FAILURES
            .iter()
            .map(|(reason, _)| {
                let label = format!("fail_{reason}_jump");
                artifact.symbols.get(&label).copied().ok_or_else(|| format!("ELF 缺少 {label}"))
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
                    return Err("跳转绕过出口检查".into());
                }
            }
        }
        self.elf_image(artifact)?;
        Ok(words)
    }

    pub fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
        backend: Backend,
        dut_command: impl FnOnce(&Path) -> (Command, Option<PathBuf>),
    ) -> ExecutionResult {
        let started = Instant::now();
        let stop = request.stop;
        let mut coverage_file = None;
        let mut perf_counters = BTreeMap::new();
        let run = || -> Result<DifftestObservation, String> {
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
            let (mut command, coverage) = dut_command(&dut_dir);
            coverage_file = coverage;
            let mut spike = Command::new(&self.config.reference.executable);
            spike
                .arg(format!("--isa={}", self.spike_isa))
                .arg("--pmpregions=0")
                .arg(format!("-m{:#x}:{:#x}", self.load_window[0], self.ram_size))
                .arg(spike_elf);
            let (dut, dut_evidence, counters) = run_side(
                &mut command,
                &dut_dir,
                stop,
                self.timeout,
                backend,
                matches!(backend, Backend::Ara) && request.feedback.enabled("dut_native_perf"),
            )?;
            perf_counters = counters;
            let (reference, ref_evidence, _) =
                run_side(&mut spike, &spike_dir, stop, self.timeout, Backend::Spike, false)?;
            let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
            let retired_words = retired_evidence_words(case);
            let failure = [dut, reference].into_iter().filter_map(Outcome::failure).min();
            let status = match failure {
                Some(Failure::Cancelled) => RunStatus::Cancelled,
                Some(failure) => RunStatus::InfraError(failure.label().into()),
                None => RunStatus::Completed,
            };
            let source_priv = riscv::payload_privilege(case, EntryMode::Mprv);
            let dut_side = dut.observation(
                &self.config.dut.name,
                &case.expected,
                dut_evidence.clone(),
                retired_words,
                source_priv,
            );
            let ref_side = reference.observation(
                &self.config.reference.name,
                &case.expected,
                ref_evidence,
                retired_words,
                source_priv,
            );
            let status = if status == RunStatus::Completed
                && hardware_only
                && [&dut_side, &ref_side].into_iter().any(|side| match side.outcome {
                    ObservedSideOutcome::Retired => !side.evidence.contains_key("retired_poststate"),
                    ObservedSideOutcome::SyncTrap { tval, .. } => tval.is_none(),
                    _ => false,
                }) {
                RunStatus::InfraError("缺少 DUT 或 Spike 的实际载荷后态证据".into())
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
                SideObservation::unobserved(&self.config.dut.name, "execute", &reason),
                SideObservation::unobserved(&self.config.reference.name, "execute", &reason),
                RunStatus::InfraError(reason.clone()),
            );
            observation.evidence.extend([("phase".into(), json!("execute")), ("reason".into(), json!(reason))]);
            observation
        });
        ExecutionResult { submit_index: request.submit_index, observation, coverage_file, perf_counters }
    }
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

pub(super) const EVIDENCE_PREFIX: &str = "49534c4133363700";

pub(super) fn parse_hardware_evidence(log: &str) -> Option<Vec<u64>> {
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

fn write_hardware_evidence(exits: &mut String, retired_words: usize, memory_words: usize, putc: u64) {
    writeln!(
        exits,
        r"
    li t1, {TRAP_BASE}
    bgeu a0, t1, 1f
    li t1, {RETIRED}
    bne a0, t1, evidence_done
    j evidence_capture
1:  li t1, {INTERRUPT_BASE}
    bgeu a0, t1, evidence_done
evidence_capture:
    la s4, hardware_evidence
    li t1, 0x{EVIDENCE_PREFIX}
    sd t1, 0(s4)
    sd a0, 8(s4)
    li t1, {RETIRED}
    bne a0, t1, evidence_trap
"
    )
    .unwrap();
    if retired_words == 0 {
        exits.push_str("    j evidence_done\n");
    } else {
        // S 态取指映射会向 initial_memory 追加页表项。只导出样本中的地址和值，避免越过证据区。
        let memory_bytes = memory_words * 16;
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
    li t2, {memory_bytes}
    add t2, t0, t2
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
    write!(
        exits,
        r"
evidence_trap:
    sd s1, 16(s4)
    li s5, 3
evidence_print:
    la t0, exit_target
    lbu s6, 0(t0)
    la s7, tohost
    li s8, 0x0101000000000000
    li s9, {putc:#x}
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
    bnez s6, 1f
    sb t1, 0(s9)
    j 2f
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
    bnez s6, 3f
    sb t1, 0(s9)
    j evidence_done
3:  ld t2, 0(s7)
    bnez t2, 3b
    or t1, t1, s8
    sd t1, 0(s7)
4:  ld t2, 0(s7)
    bnez t2, 4b
evidence_done:
",
    )
    .unwrap();
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Failure {
    Cancelled,
    Timeout,
    CycleLimit,
    Assertion,
    Signal,
    Spawn,
    Load,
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
    pub fn observation(
        self,
        name: &str,
        expected: &ExpectedOutcome,
        mut evidence: Value,
        retired_words: Option<usize>,
        source_priv: Privilege,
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
                                    && !matches!(failed_check, Some("privilege" | "cause" | "tval")) =>
                            {
                                *tval
                            }
                            _ => None,
                        };
                        ObservedSideOutcome::SyncTrap {
                            cause,
                            tval,
                            trap_priv: Some(Privilege::Machine),
                            source_priv: (failed_check != Some("privilege")).then_some(source_priv),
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

    pub fn failure(self) -> Option<Failure> {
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
pub(super) enum Backend {
    Ara,
    VexiiRiscv { max_cycles: u64 },
    Spike,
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
    // 原生 VexiiRiscv 的退出与周期耗尽分属两个流。保留 Ara 和 Spike 原有的合并日志。
    let stderr_path = matches!(backend, Backend::VexiiRiscv { .. }).then(|| directory.join("stderr.log"));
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
    let (observed, process) = match process {
        Ok(process) => {
            let observed = if process.cancelled {
                Outcome::Unobserved(Failure::Cancelled)
            } else if process.timed_out {
                Outcome::Unobserved(Failure::Timeout)
            } else {
                decode_exit(&log, &stderr, process.code().expect("已退出进程必须有退出状态"), backend)
            };
            (observed, process.evidence())
        }
        Err(error) => (Outcome::Unobserved(Failure::Spawn), json!({"spawn_error":error})),
    };
    let (counters, gauges) = capture_perf.then(|| parse_perf(&log)).unwrap_or_default();
    let mut evidence = json!({
        "command":arguments,"log":log_path,"process":process,"elapsed":elapsed,
        "reason":observed.reason(),"hardware_evidence":parse_hardware_evidence(&log),"perf_gauges":gauges
    });
    if let Some(path) = stderr_path {
        evidence["stderr_log"] = json!(path);
    }
    Ok((observed, evidence, counters))
}

pub(super) fn decode_exit(log: &str, stderr: &str, status: i64, backend: Backend) -> Outcome {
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
    if ASSERTION.is_match(log) || ASSERTION.is_match(stderr) {
        return Outcome::Unobserved(Failure::Assertion);
    }
    if status < 0 {
        return Outcome::Unobserved(Failure::Signal);
    }
    let marker = match backend {
        Backend::VexiiRiscv { max_cycles } => return super::vexiiriscv::decode_mmio(log, stderr, status, max_cycles),
        Backend::Ara => &*ARA_EXIT,
        Backend::Spike => &*SPIKE_EXIT,
    };
    let mut exits = marker.captures_iter(log);
    let Some(exit) = exits.next() else { return Outcome::Unobserved(Failure::InvalidExit) };
    let Ok(code) = exit[2].parse::<u64>() else { return Outcome::Unobserved(Failure::InvalidExit) };
    if exits.next().is_some() || (code == 0) != (&exit[1] == "SUCCESS") || (code & 255) as i64 != status {
        return Outcome::Unobserved(Failure::InvalidExit);
    }
    decode_code(code)
}

pub(super) fn decode_code(code: u64) -> Outcome {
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
