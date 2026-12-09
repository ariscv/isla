//! Ara 的单指令测试程序、ELF 布局与双侧退出协议。
use super::feedback::parse_perf;
use super::process::run_command;
use super::{
    command_line, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::platform::{
    CliOverrides, DifftestObservation, MismatchVerdict, PlatformConfig, SideObservation, SideStatus,
};
use crate::isarch::isa::{
    riscv::{Access, EntryMode},
    LoweredCase,
};
use goblin::elf::{header, program_header as ph, Elf};
use isla_lib::executor::samples::Sample;
use regex::Regex;
use serde::Deserialize;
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

const RETIRED: u64 = 64;
const INIT_TRAP: u64 = 65;
const OBSERVATION_TRAP: u64 = 66;
const UNKNOWN_TRAP: u64 = 67;
const RD_MISMATCH: u64 = 68;
const MEMORY_MISMATCH: u64 = 69;
const TRAP_BASE: u64 = 128;
const VSETVL: u32 = 0x8062_f057; // vsetvl x0, t0, t1
const VLE8: u32 = 0x0202_8007; // vle8.v v0, (t0)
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
    entry_mode: EntryMode,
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
        if overrides.entry_mode.unwrap_or(harness.entry_mode) != EntryMode::Mprv {
            return Err("Ara 测试程序仅支持 M 态入口".into());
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
        let payload = symbol("payload_ins")?;
        if payload.checked_add(4) != Some(symbol("after_test")?) {
            return Err("Ara ELF 的 after_test 必须紧随被测指令".into());
        }
        for name in ["_start", "payload_ins", "after_test", "init_trap", "test_trap", "_exit"] {
            let address = symbol(name)?;
            if address % 4 != 0 || file_offset(address, 4, ph::PF_X).is_none() {
                return Err(format!("Ara ELF 的 {name} 必须按 4 字节对齐并位于可执行装载段"));
            }
        }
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

fn access_address(case: &LoweredCase) -> u64 {
    let instruction = &case.riscv().instruction;
    let base = if instruction.base == 0 { 0 } else { case.registers[&format!("x{}", instruction.base)] };
    base.wrapping_add_signed(i64::from(instruction.offset))
}

impl PlatformRunner for AraRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &LoweredCase) -> Result<PreparedCase, String> {
        let riscv = case.riscv();
        if riscv.satp != 0 || riscv.status & (1 << 17) != 0 || !riscv.pmp_entries.is_empty() {
            return Err("Ara 回放要求 M 态、satp=0、MPRV=0 和零项 PMP".into());
        }
        if riscv.instruction.access == Access::Vector {
            if riscv.vector.is_none() {
                return Err("Ara 向量指令缺少向量前态".into());
            }
        } else {
            let address = access_address(case);
            if !riscv.replay.ram_range(address, riscv.instruction.width) {
                return Err(format!("Ara 被测访存地址 {address:#x} 不在测试程序窗口之外的共同 RAM"));
            }
        }
        let mut vector_setup = String::new();
        let mut vector_data = String::new();
        if let Some(vector) = &riscv.vector {
            let vlen_bytes = (self.vlen_bits / 8) as usize;
            writeln!(vector_setup, "    li t0, {vlen_bytes}\n    li t1, 0\n    .4byte {VSETVL:#010x}").unwrap();
            for (&vd, bytes) in &vector.vregs {
                if vd > 31 {
                    return Err(format!("Ara 的向量寄存器编号超出 0..=31：{vd}"));
                }
                if bytes.len() != vlen_bytes {
                    return Err(format!(
                        "Ara 的向量寄存器 v{vd} 初值必须为 {vlen_bytes} 字节，实际为 {} 字节",
                        bytes.len()
                    ));
                }
                let load = VLE8 | (u32::from(vd) << 7);
                writeln!(vector_setup, "    la t0, init_vreg_{vd}\n    .4byte {load:#010x}").unwrap();
                let bytes = bytes.iter().map(|byte| format!("{byte:#04x}")).collect::<Vec<_>>().join(", ");
                writeln!(vector_data, ".balign 16\ninit_vreg_{vd}:\n    .byte {bytes}").unwrap();
            }
            writeln!(
                vector_setup,
                "    li t0, {vl:#x}
    li t1, {vtype:#x}
    .4byte {VSETVL:#010x}
    li t0, {vstart:#x}
    csrw 0x008, t0
    csrr t0, 0xc22
    li t1, {vlen_bytes}
    bne t0, t1, init_trap
    csrr t0, 0xc20
    li t1, {vl:#x}
    bne t0, t1, init_trap
    csrr t0, 0xc21
    li t1, {vtype:#x}
    bne t0, t1, init_trap
    csrr t0, 0x008
    li t1, {vstart:#x}
    bne t0, t1, init_trap
    li t0, 0
    li t1, 0",
                vl = vector.vl,
                vtype = vector.vtype,
                vstart = vector.vstart,
            )
            .unwrap();
        }
        let mut registers = String::new();
        if !case.registers.contains_key("x2") {
            registers.push_str("    la sp, _stack_top\n");
        }
        for (register, value) in &case.registers {
            writeln!(registers, "    li {register}, {value:#x}").unwrap();
        }
        let mut memory = String::new();
        for word in &case.memory_writes {
            writeln!(memory, "    .dword {:#x}, {:#x}", word.address, word.value).unwrap();
        }
        let mut post_checks = String::new();
        let mut expected_memory = String::new();
        if case.expected.cause == 0 {
            let rd = riscv.instruction.register;
            if let Some(expected) = case.expected.rd.filter(|_| rd != 0) {
                let scratch = if rd == 5 { "t1" } else { "t0" };
                writeln!(post_checks, "    li {scratch}, {expected:#x}\n    bne x{rd}, {scratch}, rd_mismatch")
                    .unwrap();
            }
            if !case.memory_writes.is_empty() {
                for word in &case.memory_writes {
                    writeln!(expected_memory, "    .dword {:#x}, {:#x}", word.address, word.expected_value).unwrap();
                }
                post_checks.push_str(
                    "    la t0, expected_memory
    la t1, expected_memory_end
3:  beq t0, t1, 4f
    ld t2, 0(t0)
    ld t3, 8(t0)
    ld t4, 0(t2)
    bne t4, t3, memory_mismatch
    addi t0, t0, 16
    j 3b
4:
",
                );
            }
        }
        let payload_addr = riscv.replay.harness.payload_addr;
        let payload_entry = if payload_addr.is_some() {
            "    j payload_ins\n.section .text.payload, \"ax\"\n.globl payload_ins\n"
        } else {
            ""
        };
        let assembly = format!(
            include_str!("ara.S"),
            status = format_args!("{:#x}", riscv.status),
            exit_address = format_args!("{:#x}", self.exit_address),
            instruction =
                format_args!("{:#010x}", u32::from_le_bytes(case.instruction_bytes.as_slice().try_into().unwrap())),
            vector_setup = vector_setup,
            vector_data = vector_data,
            registers = registers,
            payload_entry = payload_entry,
            memory = memory,
            post_checks = post_checks,
            expected_memory = expected_memory,
            retired = RETIRED,
            trap_base = TRAP_BASE,
            init_trap = INIT_TRAP,
            observation_trap = OBSERVATION_TRAP,
            unknown_trap = UNKNOWN_TRAP,
            rd_mismatch = RD_MISMATCH,
            memory_mismatch = MEMORY_MISMATCH,
        );
        let [base, end] = self.load_window;
        let payload_layout = payload_addr.map(|address| format!(
            "  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"Ara 前导代码超出被测指令地址\")\n  ASSERT(payload_ins == {address:#x}, \"Ara 被测指令地址不一致\")\n  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text\n",
        )).unwrap_or_default();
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
{payload_layout}  .text ALIGN(16) : {{ *(.text .text.*) }} :text
  .data ALIGN(16) : {{ *(.data .data.* .sdata .sdata.*) }} :data
  .bss (NOLOAD) : {{ *(.bss .bss.* COMMON) }} :data
  .stack ALIGN(16) (NOLOAD) : {{ *(.stack) }} :data
  .tohost ALIGN(16) : {{ *(.tohost) }} :htif
  ASSERT(. <= {end:#x}, \"Ara ELF exceeds the RAM load window\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        Ok(PreparedCase { assembly, linker, linker_name: "ara.ld", gcc_flags: GCC_FLAGS })
    }

    fn verify_elf(&self, artifact: &BuiltArtifact) -> Result<(), String> {
        self.elf_image(artifact).map(|_| ())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &LoweredCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let started = Instant::now();
        let index = request.submit_index;
        let stop = request.stop;
        let mut coverage_file = None;
        let mut perf_counters = BTreeMap::new();
        let mut run = || -> Result<DifftestObservation, String> {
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
            if self.config.dut.verilator_coverage && request.feedback.enabled("verilator_cov") {
                let path = ara_dir.join("coverage.dat");
                ara.env("ARA_COVERAGE_FILE", &path);
                coverage_file = Some(path);
            } else {
                ara.env_remove("ARA_COVERAGE_FILE");
            }
            let mut spike = Command::new(&self.config.reference.executable);
            spike
                .arg(format!("--isa={}", self.spike_isa))
                .arg("--pmpregions=0")
                .arg(format!("-m{:#x}:{:#x}", self.load_window[0], self.ram_size))
                .arg(spike_elf);
            let (dut, dut_evidence, counters) = run_side(
                &mut ara,
                &ara_dir,
                stop,
                self.timeout,
                Backend::Ara,
                request.feedback.enabled("dut_native_perf"),
            )?;
            let (reference, ref_evidence, _) =
                run_side(&mut spike, &spike_dir, stop, self.timeout, Backend::Spike, false)?;
            perf_counters = counters;
            let isla = if case.expected.cause == 0 { Outcome::Retired } else { Outcome::Trap(case.expected.cause) };
            let side = match (dut == isla, reference == isla) {
                (true, true) => SideStatus::Both,
                (true, false) => SideStatus::Dut,
                (false, true) => SideStatus::Ref,
                (false, false) if dut.cause().is_some() && reference.cause().is_some() => SideStatus::Neither,
                (false, false) => SideStatus::Unobserved,
            };
            let agree = matches!(side, SideStatus::Both);
            let failure = [dut, reference].into_iter().filter_map(Outcome::failure).min();
            let bucket = match failure {
                Some(Failure::Cancelled) => "cancelled",
                Some(Failure::Timeout) => "timeout",
                Some(Failure::CycleLimit) => "limit",
                Some(Failure::Assertion) => "framework-abort",
                Some(_) => "other-failure",
                None if agree => "agree",
                None if matches!(side, SideStatus::Neither) => "dut!=expected",
                None => "dut!=ref",
            };
            let instruction = &case.riscv().instruction;
            let (width, aligned, pma) = if instruction.access == Access::Vector {
                (None, None, None)
            } else {
                (Some(instruction.width), Some(access_address(case) % instruction.width == 0), Some("ram"))
            };
            let group_key = json!({
                "direction": side, "family": instruction.access, "width": width,
                "aligned": aligned, "pma": pma, "rule_id": null,
                "isla": isla.label(), "dut": dut.label(), "ref": reference.label(),
            });
            let mut observation = DifftestObservation::from_sides(
                sample.sample_id,
                bucket.into(),
                isla.cause(),
                SideObservation { name: self.config.dut.name.clone(), cause: dut.cause() },
                SideObservation { name: self.config.reference.name.clone(), cause: reference.cause() },
                side,
                MismatchVerdict { group_key, ..MismatchVerdict::default() },
            );
            observation.agree = agree;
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
                ("ara".into(), dut_evidence.clone()),
                ("spike".into(), ref_evidence.clone()),
                ("dut".into(), dut_evidence),
                ("reference".into(), ref_evidence),
            ]);
            Ok(observation)
        };
        let observation = match run() {
            Ok(observation) => observation,
            Err(reason) => serde_json::from_value(crate::isarch::fuzz::difftest::failure_result(
                sample.sample_id,
                "worker-error",
                reason,
            ))
            .unwrap(),
        };
        ExecutionResult { submit_index: index, observation, coverage_file, perf_counters }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Retired,
    RdMismatch,
    MemoryMismatch,
    Trap(u64),
    Unobserved(Failure),
}

impl Outcome {
    fn cause(self) -> Option<u64> {
        match self {
            Self::Retired | Self::RdMismatch | Self::MemoryMismatch => Some(0),
            Self::Trap(cause) => Some(cause),
            Self::Unobserved(_) => None,
        }
    }

    fn failure(self) -> Option<Failure> {
        match self {
            Self::Unobserved(failure) => Some(failure),
            _ => None,
        }
    }

    fn reason(self) -> Option<&'static str> {
        match self {
            Self::RdMismatch => Some("rd"),
            Self::MemoryMismatch => Some("memory"),
            Self::Unobserved(failure) => Some(failure.label()),
            _ => None,
        }
    }

    fn label(self) -> String {
        match self {
            Self::Retired => "retired".into(),
            Self::Trap(cause) => format!("trap:{cause}"),
            _ => self.reason().expect("失配或未观测到的结果必须有原因").into(),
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
            "outcome":observed.label(),"reason":observed.reason(),"perf_gauges":gauges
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
    match code {
        RETIRED => Outcome::Retired,
        INIT_TRAP => Outcome::Unobserved(Failure::InitTrap),
        OBSERVATION_TRAP => Outcome::Unobserved(Failure::ObservationTrap),
        UNKNOWN_TRAP => Outcome::Unobserved(Failure::UnknownTrap),
        RD_MISMATCH => Outcome::RdMismatch,
        MEMORY_MISMATCH => Outcome::MemoryMismatch,
        TRAP_BASE..=191 => Outcome::Trap(code - TRAP_BASE),
        _ => Outcome::Unobserved(Failure::InvalidExit),
    }
}

#[cfg(test)]
mod tests;
