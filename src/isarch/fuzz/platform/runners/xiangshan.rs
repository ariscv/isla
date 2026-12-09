//! 香山测试程序、ELF 出口验证与模拟器差分执行。
use super::super::{CliOverrides, Platform, PlatformConfig};
use super::feedback::parse_perf;
use super::process::{run_command, ProcessOutcome};
use super::{
    build_elf, BuildTools, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase,
    RegisteredRunner,
};
use crate::isarch::fuzz::{
    difftest::{cancelled_requested, failure_result, Config},
    io,
    options::{DifftestBackend, EmuHost},
    testcase::Generated,
    FeedbackSelection, TestcaseOptions,
};
use crate::isarch::isa::{
    riscv::{Access, EntryMode, PmpEntry, Riscv64Isa, RiscvReplayConfig},
    LoweredCase,
};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    path::{Path, PathBuf},
    process::Command,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    time::{Duration, Instant},
};

pub(in crate::isarch::fuzz) const FAILURE_REASONS: [&str; 7] =
    ["unexpected_trap", "missing_trap", "rd", "mepc", "cause", "tval", "memory"];
const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

const DUT_NAME: &str = "XiangShan";
const REF_NAME: &str = "NEMU";

pub(in crate::isarch::fuzz) struct HostSettings {
    observer: PathBuf,
    max_cycles: u64,
    timeout: u64,
}

impl From<&Config> for HostSettings {
    fn from(config: &Config) -> Self {
        Self {
            observer: config.observer.clone(),
            max_cycles: config.max_cycles.unwrap_or(100_000),
            timeout: config.timeout.unwrap_or(120),
        }
    }
}

pub struct XiangShanRunner {
    host: EmuHost,
    settings: HostSettings,
    entry_mode: EntryMode,
    lock_schema_version: Option<u64>,
    files: Value,
    mismatch_rules: observe::MismatchRules,
    dut_name: String,
    ref_name: String,
    verilator_coverage: bool,
}

impl XiangShanRunner {
    pub fn new(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        let entry_mode = overrides.entry_mode.map_or_else(
            || {
                config
                    .harness
                    .get("entry_mode")
                    .ok_or("香山测试程序缺少入口模式")
                    .and_then(|mode| mode.clone().try_into().map_err(|_| "香山测试程序入口必须为 mprv 或 s"))
            },
            Ok,
        )?;
        let observer = config.reference.observer.clone().ok_or("香山参考模型需要观察器路径")?;
        let limit = |key| {
            config
                .harness
                .get(key)
                .and_then(toml::Value::as_integer)
                .filter(|&limit| limit > 0)
                .map(|limit| limit as u64)
                .ok_or_else(|| format!("香山 [platform.harness].{key} 必须为正整数"))
        };
        let max_cycles = overrides.max_cycles.unwrap_or(limit("max_cycles")?);
        let timeout = overrides.timeout.unwrap_or(limit("timeout_seconds")?);
        if max_cycles == 0 || timeout == 0 {
            return Err("香山周期上限与超时秒数必须大于零".into());
        }
        let settings = HostSettings { observer, max_cycles, timeout };
        let mut allowed = observe::allowed_rules();
        allowed.extend(config.rules.allowed_mismatches.iter().cloned());
        Ok(Self {
            host: EmuHost::Local,
            settings,
            entry_mode,
            lock_schema_version: None,
            files: json!({"emu": config.dut.executable, "nemu": config.reference.executable}),
            mismatch_rules: observe::MismatchRules::new(&allowed, &config.rules.known_bugs, overrides.known_bug_policy),
            dut_name: config.dut.name.clone(),
            ref_name: config.reference.name.clone(),
            verilator_coverage: config.dut.verilator_coverage,
        })
    }
}

impl RegisteredRunner for XiangShanRunner {
    const KEY: &'static str = "xiangshan";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::new(config, overrides)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn run_limits_come_from_harness_and_allow_cli_overrides() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let mut config = PlatformConfig::load(&path, None).unwrap().unwrap();
        assert_eq!(config.harness["max_cycles"].as_integer(), Some(100_000));
        assert_eq!(config.harness["timeout_seconds"].as_integer(), Some(120));
        config.harness["max_cycles"] = 240_000.into();
        config.harness["timeout_seconds"] = 701.into();
        let config = Arc::new(config);
        let runner = XiangShanRunner::new(config.clone(), &CliOverrides::default()).unwrap();
        assert_eq!((runner.settings.max_cycles, runner.settings.timeout), (240_000, 701));
        let overrides = CliOverrides { max_cycles: Some(321_000), timeout: Some(900), ..CliOverrides::default() };
        let runner = XiangShanRunner::new(config, &overrides).unwrap();
        assert_eq!((runner.settings.max_cycles, runner.settings.timeout), (321_000, 900));

        let mut missing = PlatformConfig::load(&path, None).unwrap().unwrap();
        missing.harness.as_table_mut().unwrap().remove("timeout_seconds");
        assert_eq!(
            XiangShanRunner::new(Arc::new(missing), &overrides).err().as_deref(),
            Some("香山 [platform.harness].timeout_seconds 必须为正整数")
        );
    }
}

impl PlatformRunner for XiangShanRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &LoweredCase) -> Result<PreparedCase, String> {
        if case.riscv().vector.is_some() {
            return Err("香山执行器仅支持标量访存回放".into());
        }
        Ok(emit_riscv_case(case, self.entry_mode))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact) -> Result<(), String> {
        verify_exit(artifact)
    }

    fn execute(
        &self,
        sample: &Sample,
        generated: &LoweredCase,
        built: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let stop = request.stop;
        let mut evidence = serde_json::Map::new();
        let mut counters = BTreeMap::new();
        let mut coverage_file = None;
        let coverage = (self.verilator_coverage && request.feedback.enabled("verilator_cov"))
            .then(|| directory.join("coverage.dat"));
        let mut execute = || -> Result<Value, String> {
            if stop.load(Ordering::SeqCst) || cancelled_requested() {
                return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消".into()));
            }
            let expected_hash = native::digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
            let mut source = json!({"sample_id":sample.sample_id,"certification":"调用方已通过当前 Isla 认证档"});
            if let Some(schema) = self.lock_schema_version {
                source["lock_schema_version"] = json!(schema);
            }
            io::write_json(
                &directory.join("case.json"),
                &json!({"sample":sample,"expected":generated.expected,"instruction":generated.riscv().instruction,
                "writes":generated.memory_writes,"pte_addresses":generated.riscv().pte_addresses,"symbols":built.symbols,"elf":built.elf,
                "elf_sha256":expected_hash,"build_command":built.build_command,"source":source,"host":self.host,"entry_mode":self.entry_mode}),
            );
            coverage_file.clone_from(&coverage);
            let probe =
                host::run(&self.host, &self.settings, built, &self.files, directory, stop, coverage.as_deref())?;
            evidence.extend(probe.outcome.evidence().as_object().unwrap().clone());
            evidence.extend(json!({"command":probe.command,"returncode":probe.outcome.code(),"elapsed":(probe.elapsed*1000.0).round()/1000.0,
                "log":directory.join("difftest.log"),"expected_elf_sha256":expected_hash,"source":source,
                "phase":"execute","backend":"rust","host":self.host}).as_object().unwrap().clone());
            if let Some(schema) = self.lock_schema_version {
                evidence.insert("lock_schema_version".into(), json!(schema));
            }
            if let Some(paths) = &probe.paths {
                evidence.extend(serde_json::to_value(paths).unwrap().as_object().unwrap().clone());
            }
            if let Some(error) = probe.collection_error {
                return Err(error);
            }
            let log_path = directory.join("difftest.log");
            let log = if probe.outcome.cancelled && probe.paths.is_none() && probe.outcome.status.is_none() {
                None
            } else {
                let bytes = std::fs::read(&log_path).map_err(|e| format!("读取完整差分日志失败：{e}"))?;
                evidence.insert("log_complete".into(), json!(true));
                Some(String::from_utf8_lossy(&bytes).into_owned())
            };
            if probe.outcome.cancelled {
                return Ok(failure_result(sample.sample_id, "cancelled", "批次已取消，已清理进程树".into()));
            }
            let actual_hash = native::digest(&std::fs::read(&built.elf).map_err(|e| e.to_string())?);
            evidence.insert("elf_sha256".into(), json!(actual_hash));
            let log = log.expect("已执行差分必须有完整日志");
            if request.feedback.enabled("dut_native_perf") {
                let (parsed, gauges) = parse_perf(&log);
                counters = parsed;
                evidence.insert("perf_gauges".into(), json!(gauges));
            }
            let classified = classify::classify_log(
                &log,
                probe.outcome.code(),
                &built.symbols,
                Some(&actual_hash),
                Some(&expected_hash),
            );
            let trace_path = directory.join("native-nemu-trace.jsonl");
            let trace = if classify::requires_observation(&classified) {
                match std::fs::read_to_string(&trace_path) {
                    Ok(content) => content
                        .lines()
                        .map(|line| serde_json::from_str(line).expect("独立 NEMU 追踪 JSON 损坏"))
                        .collect::<Vec<Value>>(),
                    Err(error)
                        if error.kind() == std::io::ErrorKind::NotFound
                            && !regex::Regex::new(r"ECFG3_NATIVE child_status=0\b").unwrap().is_match(&log) =>
                    {
                        vec![]
                    }
                    Err(error) => return Err(format!("读取独立 NEMU 追踪失败：{error}")),
                }
            } else {
                vec![]
            };
            let id = directory.file_name().unwrap().to_str().unwrap();
            let mut result = observe::finish_with_rules(
                sample,
                generated,
                &generated.riscv().replay,
                &built.symbols,
                classified,
                &trace,
                &log,
                id,
                &self.mismatch_rules,
            );
            result["id"] = json!(id);
            Ok(result)
        };
        let mut result = match execute() {
            Ok(result) => result,
            Err(reason) => failure_result(sample.sample_id, "worker-error", reason),
        };
        result.as_object_mut().unwrap().extend(evidence);
        result["dut_name"] = json!(self.dut_name);
        result["ref_name"] = json!(self.ref_name);
        let mut execution = ExecutionResult::from_json(request.submit_index, result);
        execution.coverage_file = coverage_file;
        execution.perf_counters = counters;
        execution
    }
}

fn pmp_setup(entries: &[PmpEntry]) -> String {
    let mut setup = String::new();
    for group in 0..(entries.len() + 7) / 8 {
        writeln!(setup, "    li t0, 0x0\n    csrw pmpcfg{}, t0", group * 2).unwrap();
    }
    for (index, entry) in entries.iter().enumerate() {
        writeln!(setup, "    li t0, {:#x}\n    csrw pmpaddr{index}, t0", entry.address).unwrap();
    }
    for (group, entries) in entries.chunks(8).enumerate() {
        let value = entries
            .iter()
            .enumerate()
            .fold(0u64, |value, (index, entry)| value | (u64::from(entry.cfg) << (index * 8)));
        if value != 0 {
            writeln!(setup, "    li t0, {value:#x}\n    csrw pmpcfg{}, t0", group * 2).unwrap();
        }
    }
    setup
}

fn pmp_clear(entries: &[PmpEntry]) -> String {
    let mut clear = String::new();
    for group in 0..entries.len().div_ceil(8) {
        writeln!(clear, "    li t0, 0x0\n    csrw pmpcfg{}, t0", group * 2).unwrap();
    }
    clear
}

pub(in crate::isarch::fuzz) fn emit_riscv_case(case: &LoweredCase, mode: EntryMode) -> PreparedCase {
    let riscv = case.riscv();
    let payload_addr = riscv.replay.harness.payload_addr;
    let pmp_setup = pmp_setup(&riscv.pmp_entries);
    let pmp_clear = pmp_clear(&riscv.pmp_entries);
    let mut entry = format!(
        "    li t0, {:#x}\n    csrw 0x30a, t0\n    li t0, {:#x}\n    csrw satp, t0\n    sfence.vma x0, x0\n    li t0, {:#x}\n    csrw mscratch, t0\n",
        riscv.menvcfg, riscv.satp, riscv.status
    );
    if mode == EntryMode::S {
        let target = if payload_addr.is_some() { "payload_ins" } else { "s_entry" };
        writeln!(entry, "    la t0, {target}\n    csrw mepc, t0").unwrap();
    }
    let mut register_setup = String::from("    la t0, initial_registers\n");
    let mut data = String::from(".section .rodata, \"a\", @progbits\n.balign 8\ninitial_registers:\n");
    let mut t0_offset = None;
    for (offset, (register, value)) in case.registers.iter().enumerate() {
        writeln!(data, "    .dword {value:#x}").unwrap();
        if register == "x5" {
            t0_offset = Some(offset * 8);
        } else {
            writeln!(register_setup, "    ld {register}, {}(t0)", offset * 8).unwrap();
        }
    }
    if let Some(offset) = t0_offset {
        writeln!(register_setup, "    ld t0, {offset}(t0)").unwrap();
    }
    // 全部表读取都发生在 MPRV=0 的 M 态；交换保护 t0 的样本初值。
    register_setup.push_str("    csrrw t0, mscratch, t0\n    csrw mstatus, t0\n    csrrw t0, mscratch, t0\n");
    if mode == EntryMode::S {
        register_setup.push_str("    mret\n");
        if payload_addr.is_none() {
            register_setup.push_str("s_entry:\n");
        }
    } else if payload_addr.is_some() {
        register_setup.push_str("    j payload_ins\n");
    }
    let saved_rd = if riscv.instruction.register == 31 { "x30" } else { "x31" };
    let capture = if riscv.instruction.access == Access::Load {
        format!("    mv {saved_rd}, x{}\n", riscv.instruction.register)
    } else {
        String::new()
    };
    let trap_capture = if case.isla_cause.is_some_and(|cause| cause != 0) { capture.clone() } else { String::new() };
    let read_trap =
        "    li t0, 0x20000\n    csrc mstatus, t0\n    csrr s0, mcause\n    csrr s1, mtval\n    csrr s2, mepc\n";
    let mut payload = format!(
        "    .4byte {:#010x}\n{capture}",
        u32::from_le_bytes(case.instruction_bytes.as_slice().try_into().expect("RV64 指令回放需要 4 个字节"))
    );
    if mode == EntryMode::S {
        payload.push_str("s_return:\n    ecall\n    j fail_missing_trap\n");
    } else {
        payload.push_str(read_trap);
    }
    payload.push_str(match case.isla_cause {
        Some(0) | None => "    j check_result\n",
        Some(_) => "    j fail_missing_trap\n",
    });
    let mut trap_check = read_trap.to_owned();
    match case.isla_cause {
        Some(0) => trap_check.push_str(if mode == EntryMode::S {
            "    la t0, s_return\n    bne s2, t0, fail_unexpected_trap\n    li t0, 9\n    bne s0, t0, fail_cause\n    bnez s1, fail_tval\n    j check_result\n"
        } else {
            "    j fail_unexpected_trap\n"
        }),
        Some(_) => writeln!(trap_check, "    la t0, payload_ins\n    bne s2, t0, fail_mepc\n    li t0, {}\n    bne s0, t0, fail_cause\n    li t0, {:#x}\n    bne s1, t0, fail_tval\n    j check_result", case.expected.cause, case.expected.tval).unwrap(),
        None => trap_check.push_str("    j check_result\n"),
    }
    let result_check = match case.expected.rd.filter(|_| case.isla_cause.is_some()) {
        Some(value) => format!("    li t0, {value:#x}\n    bne {saved_rd}, t0, fail_rd\n"),
        None => String::new(),
    };
    let mut memory_check = String::new();
    let [code_start, code_end] = riscv.replay.harness.reserved;
    let payload_layout = payload_addr.map(|address| format!(
        "  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"前导代码超出被测指令地址\")\n  ASSERT(payload_ins == {address:#x}, \"被测指令地址不一致\")\n  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }}\n",
    )).unwrap_or_default();
    let linker = format!("OUTPUT_ARCH(\"riscv\")\nENTRY(_start)\nSECTIONS {{\n  .text.init {code_start:#x} : {{ KEEP(*(.text.init)) }}\n{payload_layout}  . = ALIGN(8);\n  .rodata : {{ *(.rodata) }}\n  ASSERT(. <= {code_end:#x}, \"代码与初始化表超出代码窗口\")\n  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}\n}}\n");
    // 高地址 ELF 段会扩大 emu 的初始映像，实测无法在预算内完成初始化。
    // 统一使用代码窗口内的地址/值表，通过骨架里的同一个循环写入所有样本内存。
    data.push_str("initial_memory:\n");
    for word in &case.memory_writes {
        if case.isla_cause.is_some() {
            writeln!(
                memory_check,
                "    li t0, {:#x}\n    ld t2, 0(t0)\n    li t1, {:#x}\n    bne t2, t1, fail_memory",
                word.address, word.expected_value
            )
            .unwrap();
        }
        writeln!(data, "    .dword {:#x}\n    .dword {:#x}", word.address, word.value).unwrap();
    }
    data.push_str("initial_memory_end:\n");
    let payload_section =
        if payload_addr.is_some() { ".section .text.payload, \"ax\"\n.globl payload_ins\n" } else { "" };
    let mut assembly = include_str!("xiangshan.S").to_owned();
    for (name, value) in [
        ("pmp_setup", pmp_setup),
        ("pmp_clear", pmp_clear),
        ("entry_setup", entry),
        ("register_setup", register_setup),
        ("payload_section", payload_section.into()),
        ("payload", payload),
        ("trap_capture", trap_capture),
        ("trap_check", trap_check),
        ("result_check", result_check),
        ("memory_check", memory_check),
        ("data", data),
    ] {
        // 空的 result_check 不额外占行，保证固定检查及出口与旧汇编一致。
        let placeholder = format!("{{{{{name}}}}}\n");
        let expected_count = usize::from(name == "pmp_clear") + 1;
        assert_eq!(assembly.matches(&placeholder).count(), expected_count, "汇编骨架占位符数量不正确");
        assembly = assembly.replace(&placeholder, &value);
    }
    assert!(!assembly.contains("{{"), "汇编骨架仍有未替换占位符");
    PreparedCase { assembly, linker, linker_name: "xiangshan.ld", gcc_flags: GCC_FLAGS }
}

pub(in crate::isarch::fuzz) mod legacy {
    pub(in crate::isarch::fuzz) use super::emit_riscv_case;
    pub use super::layout::check_exit_layout;
    #[cfg(test)]
    pub(in crate::isarch::fuzz) use super::normalize_legacy_python_mismatch;
    #[cfg(test)]
    pub(in crate::isarch::fuzz) use super::observe::FAULT_PRIORITY_RULE;
    #[cfg(test)]
    pub(in crate::isarch::fuzz) use super::FAILURE_REASONS;
    use super::*;
    #[cfg(test)]
    pub(in crate::isarch::fuzz) use super::{
        classify, host, native, normalize_legacy_observation, observe, HostSettings,
    };

    pub(in crate::isarch::fuzz) fn build_testcase(
        generated: &Generated,
        options: &TestcaseOptions,
        output: &Path,
    ) -> Result<BuiltArtifact, String> {
        std::fs::create_dir_all(output).map_err(|error| error.to_string())?;
        let output = output.canonicalize().map_err(|error| error.to_string())?;
        let prepared = PreparedCase {
            assembly: generated.assembly.clone(),
            linker: generated.linker.clone(),
            linker_name: "xiangshan.ld",
            gcc_flags: GCC_FLAGS,
        };
        let artifact = build_elf(&prepared, &BuildTools::Gcc(options.compiler.clone()), &output, None)?;
        verify_exit(&artifact)?;
        io::write_json(&output.join("case.json"), &artifact);
        Ok(artifact)
    }

    pub(in crate::isarch::fuzz) fn launch(
        config: Config,
        feedback: FeedbackSelection,
    ) -> impl Fn(usize, &Sample, &AtomicBool) -> ExecutionResult + Send + Sync {
        let platform = (config.backend == DifftestBackend::Rust).then(|| {
            let cached = native::load_cached_profile(&config, &config.host);
            native_platform(&config, cached)
        });
        move |index, sample, stop| match &platform {
            Some(platform) => platform.run_case(&config.output, index, sample, stop, &feedback),
            None => ExecutionResult::from_json(index, run_python(&config, index, sample, stop)),
        }
    }

    pub(in crate::isarch::fuzz) fn feedback_isa(config: &Config) -> Riscv64Isa {
        if config.profile.is_file() {
            let file = std::fs::File::open(&config.profile).expect("读取反馈平台配置失败");
            let replay = serde_json::from_reader(file).expect("反馈平台配置协议错误");
            Riscv64Isa::with_replay(replay, config.testcase.entry_mode)
        } else {
            Riscv64Isa::new()
        }
    }

    pub(in crate::isarch::fuzz) fn known_rule_ids(config: &Config) -> Vec<String> {
        observe::mismatch_entries(observe::known_bug_rules(), config.known_bugs.as_deref(), "已知硬件缺陷")
            .iter()
            .filter_map(|rule| rule["rule_id"].as_str().map(str::to_owned))
            .collect()
    }

    pub(super) fn native_platform(config: &Config, cached: native::CachedProfile) -> Platform {
        let isa = Arc::new(Riscv64Isa::with_replay(cached.platform, config.testcase.entry_mode));
        let allowed =
            observe::mismatch_entries(observe::allowed_rules(), config.allowed_mismatches.as_deref(), "规范允许差异");
        let known = observe::mismatch_entries(observe::known_bug_rules(), config.known_bugs.as_deref(), "已知硬件缺陷");
        let runner = XiangShanRunner {
            host: config.host.clone(),
            settings: HostSettings::from(config),
            entry_mode: config.testcase.entry_mode,
            lock_schema_version: Some(cached.lock_schema_version),
            files: cached.files,
            mismatch_rules: observe::MismatchRules::new(&allowed, &known, config.known_bug_policy),
            dut_name: DUT_NAME.into(),
            ref_name: REF_NAME.into(),
            verilator_coverage: false,
        };
        Platform {
            config: None,
            isa,
            runner: Arc::new(runner),
            tools: BuildTools::Gcc(config.testcase.compiler.clone()),
            dut_name: DUT_NAME.into(),
            ref_name: REF_NAME.into(),
            rule_ids: Vec::new(),
            manifest: None,
        }
    }
}

fn verify_exit(artifact: &BuiltArtifact) -> Result<(), String> {
    layout::check_exit_layout(&artifact.disassembly, &artifact.symbols)?;
    if artifact.symbols.get("trap_handler").ok_or("缺少 trap_handler")? % 4 != 0 {
        return Err("handler 未按 4 字节对齐".into());
    }
    Ok(())
}

/// 旧 Python 输出及规则精确键在兼容入口转换。
pub(in crate::isarch::fuzz) fn normalize_legacy_observation(result: &mut Value) {
    match result {
        Value::Array(items) => items.iter_mut().for_each(normalize_legacy_observation),
        Value::Object(fields) => {
            for (old, new) in [
                ("xs_cause", "dut_cause"),
                ("nemu_cause", "ref_cause"),
                ("emu_path", "dut_path"),
                ("nemu_path", "ref_path"),
            ] {
                if let Some(value) = fields.remove(old) {
                    fields.insert(new.into(), value);
                }
            }
            if let Some(side) = fields.get_mut("isla_consistent_side") {
                match side.as_str() {
                    Some("xs") => *side = json!("dut"),
                    Some("nemu") => *side = json!("ref"),
                    _ => {}
                }
            }
            if let Some(bucket) = fields.get_mut("bucket") {
                match bucket.as_str() {
                    Some("xs!=expected") => *bucket = json!("dut!=expected"),
                    Some("xs!=nemu") => *bucket = json!("dut!=ref"),
                    _ => {}
                }
            }
            fields.values_mut().for_each(normalize_legacy_observation);
        }
        _ => {}
    }
}

fn run_python(config: &Config, index: usize, sample: &Sample, stop: &AtomicBool) -> Value {
    let settings = HostSettings::from(config);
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
    crate::isarch::fuzz::options::configure_python_paging_tools(&mut command);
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
        .arg(&settings.observer)
        .arg("--output")
        .arg(&directory)
        .arg("--timeout")
        .arg(settings.timeout.to_string())
        .arg("--compiler")
        .arg(&config.testcase.compiler)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .env("TMPDIR", &directory)
        .env("ISLA_NEMU_TIMEOUT_SECS", settings.timeout.to_string())
        .env("ISLA_NEMU_MAX_STEPS", settings.max_cycles.to_string())
        .stdout(log.try_clone().unwrap())
        .stderr(log);
    let started = Instant::now();
    let mut result = match run_command(
        &mut command,
        Some(stop),
        Duration::from_secs(settings.timeout).saturating_add(Duration::from_secs(30)),
    ) {
        Ok(outcome) => {
            if outcome.code() == Some(0) {
                let mut value: Value = serde_json::from_reader(
                    std::fs::File::open(directory.join("result.json")).expect("worker 缺少 result.json"),
                )
                .expect("worker 结果 JSON 损坏");
                normalize_legacy_python_mismatch(&mut value);
                normalize_legacy_observation(&mut value);
                assert_eq!(value["sample_id"], sample.sample_id);
                if value["log"].is_string() {
                    // Python 在读取整个合并日志并完成分类后才发布 result.json。
                    assert_eq!(value["command"][0], json!(paths.emu_path));
                    let status = value["returncode"].as_i64();
                    let finished = ProcessOutcome { status, timed_out: value["bucket"] == "timeout", cancelled: false };
                    value.as_object_mut().unwrap().extend(finished.evidence().as_object().unwrap().clone());
                    value["log_complete"] = json!(true);
                    value["dut_path"] = json!(paths.emu_path);
                    value["ref_path"] = json!(paths.nemu_path);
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
    result["dut_name"] = json!(DUT_NAME);
    result["ref_name"] = json!(REF_NAME);
    io::write_json(&directory.join("result.json"), &result);
    result
}

pub(in crate::isarch::fuzz) fn normalize_legacy_python_mismatch(result: &mut Value) {
    let Some(mismatch) = result.get_mut("mismatch") else { return };
    let mismatch = mismatch.as_object_mut().expect("Python 结果的 mismatch 必须是对象");
    let rule =
        mismatch.get("rule_id").and_then(Value::as_str).or_else(|| mismatch.get("known_rule").and_then(Value::as_str));
    if let Some(rule) = rule {
        let (category, definitions) =
            [("known_bug", observe::known_bug_rules()), ("allowed_mismatch", observe::allowed_rules())]
                .into_iter()
                .find_map(|(category, rules)| {
                    rules
                        .into_iter()
                        .find(|entry| entry["rule"] == rule || entry["rule_id"] == rule)
                        .map(|definition| (category, definition))
                })
                .unwrap_or_else(|| panic!("Python 备份后端返回未登记规则：{rule}"));
        mismatch.insert("rule_id".into(), definitions["rule_id"].clone());
        mismatch.entry("category").or_insert_with(|| json!(category));
        if category == "known_bug" {
            mismatch.entry("policy").or_insert_with(|| json!("filter"));
        }
        if let Some(classification) = definitions.get("classification") {
            mismatch.entry("classification").or_insert_with(|| classification.clone());
        }
    } else {
        mismatch.entry("category").or_insert_with(|| json!("unknown"));
    }
}

pub(in crate::isarch::fuzz) mod classify {
    use regex::Regex;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    pub(in crate::isarch::fuzz) fn requires_observation(result: &Value) -> bool {
        matches!(result["bucket"].as_str().unwrap(), "agree" | "dut!=expected" | "dut!=ref")
    }

    pub(in crate::isarch::fuzz) fn classify_log(
        log: &str,
        returncode: Option<i64>,
        symbols: &BTreeMap<String, u64>,
        elf_sha256: Option<&str>,
        expected_elf_sha256: Option<&str>,
    ) -> Value {
        let ansi = Regex::new(r"\x1b\[[0-9;]*m").unwrap();
        let text = ansi.replace_all(log, "");
        let l2 = Regex::new(r"L2TLB resp test[^\n]*failed").unwrap().is_match(&text);
        let hits = Regex::new(r"HIT (?:GOOD|BAD) TRAP").unwrap();
        let hit_count = hits.find_iter(&text).count();
        let good = text.contains("HIT GOOD TRAP");
        let bad = text.contains("HIT BAD TRAP");
        let trap = Regex::new(r"HIT (?:GOOD|BAD) TRAP at pc\s*=\s*(0x[0-9a-fA-F]+)").unwrap();
        let pc = trap.captures(&text).map(|capture| u64::from_str_radix(&capture[1][2..], 16).unwrap());
        let names: Vec<_> =
            symbols.iter().filter(|(_, address)| Some(**address) == pc).map(|(name, _)| name.as_str()).collect();
        let symbol = if names.len() == 1 { Some(names[0]) } else { None };
        let reason = symbol
            .and_then(|name| name.strip_prefix("fail_"))
            .and_then(|name| name.strip_suffix("_trap"))
            .filter(|name| !name.is_empty());
        let false_good = good && reason.is_some();
        let hash_matches = elf_sha256.is_some() && elf_sha256 == expected_elf_sha256;
        let limit = Regex::new(r"EXCEEDING (?:CYCLE|INSTR|CYCLE/INSTR) LIMIT").unwrap().is_match(&text);
        let abort = text.contains("ABORT");
        let agree = hash_matches
            && returncode == Some(0)
            && hit_count == 1
            && good
            && !bad
            && pc.is_some()
            && pc == symbols.get("good_trap_ins").copied()
            && symbol == Some("good_trap_ins")
            && !l2
            && !abort
            && !limit;
        let bucket = if returncode.is_none() {
            "timeout"
        } else if limit {
            "limit"
        } else if !hash_matches {
            "other-failure"
        } else if l2 {
            "framework-abort"
        } else if hit_count == 1 && reason.is_some() {
            "dut!=expected"
        } else if abort {
            "dut!=ref"
        } else if agree {
            "agree"
        } else {
            "other-failure"
        };
        json!({"agree":agree,"bucket":bucket,"good_trap":good,"bad_trap":bad,
            "abort":abort,"trap_pc":pc,"trap_symbol":symbol,"bad_pc":if bad {pc} else {None},
            "bad_symbol":if bad {symbol} else {None},"false_good":false_good,"l2tlb_failed":l2,
            "reason":reason,"hit_count":hit_count,"elf_hash_matches":hash_matches,"limit":limit})
    }
}

pub(in crate::isarch::fuzz) mod layout {
    //! 核对链接后真实指令，确保 GOOD 出口只能从完整内存检查块顺序落入。
    use super::*;

    pub fn check_exit_layout(disassembly: &str, symbols: &BTreeMap<String, u64>) -> Result<(), String> {
        let mut words = BTreeMap::new();
        for line in disassembly.lines() {
            let fields: Vec<_> = line.split_whitespace().collect();
            if fields.len() < 3 || !fields[0].ends_with(':') || fields[1].len() != 8 {
                continue;
            }
            let pc = match u64::from_str_radix(fields[0].trim_end_matches(':'), 16) {
                Ok(pc) => pc,
                Err(_) => continue,
            };
            let word = u32::from_str_radix(fields[1], 16).map_err(|e| format!("出口静态检查：指令不可解析：{e}"))?;
            if words.insert(pc, word).is_some() {
                return Err("出口静态检查：重复指令地址".into());
            }
        }
        let symbol = |name: &str| symbols.get(name).copied().ok_or_else(|| format!("出口静态检查：缺少符号 {name}"));
        let failure_names = FAILURE_REASONS.iter().map(|reason| format!("fail_{reason}_trap")).collect::<BTreeSet<_>>();
        let failure_entries = FAILURE_REASONS.iter().map(|reason| format!("fail_{reason}")).collect::<BTreeSet<_>>();
        let actual_names = symbols
            .keys()
            .filter(|name| name.starts_with("fail_") && name.ends_with("_trap") && !failure_entries.contains(*name))
            .cloned()
            .collect::<BTreeSet<_>>();
        if actual_names != failure_names {
            return Err("出口静态检查：失败桩符号集合错误".into());
        }
        let mut traps = failure_names.iter().map(|name| symbol(name)).collect::<Result<BTreeSet<_>, _>>()?;
        traps.insert(symbol("good_trap_ins")?);
        if traps.len() != FAILURE_REASONS.len() + 1 {
            return Err("出口静态检查：失败桩符号地址不唯一".into());
        }
        if words.iter().filter_map(|(pc, word)| (word & 0x7f == 0x6b).then_some(*pc)).collect::<BTreeSet<_>>() != traps
        {
            return Err("出口静态检查：存在未登记的 XSTrap 或出口缺失".into());
        }
        for name in &failure_names {
            let address = symbol(name)?;
            if words.get(&address.checked_sub(4).ok_or("出口静态检查：失败桩地址错误")?) != Some(&0x00100513)
                || words.get(&address) != Some(&0x0005006b)
            {
                return Err("出口静态检查：失败桩编码错误".into());
            }
        }
        let check = symbol("check_memory")?;
        let good = symbol("good_trap")?;
        let trap = symbol("good_trap_ins")?;
        if check > good
            || trap != good + 4
            || words.get(&good) != Some(&0x00000513)
            || words.get(&trap) != Some(&0x0005006b)
        {
            return Err("出口静态检查：GOOD 桩布局错误".into());
        }
        let failure_addresses = failure_entries.iter().map(|name| symbol(name)).collect::<Result<BTreeSet<_>, _>>()?;
        for (pc, word) in &words {
            let opcode = word & 0x7f;
            if opcode == 0x67 {
                return Err("出口静态检查：不允许间接跳转".into());
            }
            if matches!(opcode, 0x63 | 0x6f) {
                // 直接从 B/J 编码恢复相对目标，避免依赖 objdump 的别名和文本格式。
                let offset = if opcode == 0x63 {
                    let immediate = ((word >> 31) << 12)
                        | (((word >> 7) & 1) << 11)
                        | (((word >> 25) & 63) << 5)
                        | (((word >> 8) & 15) << 1);
                    ((immediate << 19) as i32) >> 19
                } else {
                    let immediate = ((word >> 31) << 20)
                        | (((word >> 12) & 255) << 12)
                        | (((word >> 20) & 1) << 11)
                        | (((word >> 21) & 1023) << 1);
                    ((immediate << 11) as i32) >> 11
                };
                let destination = pc.wrapping_add(offset as u64);
                if destination == good || destination == trap || (check < destination && destination <= trap) {
                    return Err("出口静态检查：跳转绕过内存检查".into());
                }
                if check <= *pc && *pc < good && (opcode != 0x63 || !failure_addresses.contains(&destination)) {
                    return Err("出口静态检查：内存检查块不能顺序落入 GOOD".into());
                }
            }
        }
        if check < good && !words.get(&(good - 4)).is_some_and(|word| word & 0x7f == 0x63) {
            return Err("出口静态检查：GOOD 前缺少内存检查".into());
        }
        Ok(())
    }
}

pub(in crate::isarch::fuzz) mod host {
    use super::{cancelled_requested, run_command, ProcessOutcome};
    use super::{io, BuiltArtifact as Built, EmuHost, HostSettings};
    use serde_json::{json, Value};
    use std::{
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::atomic::{AtomicBool, Ordering},
        time::{Duration, Instant},
    };

    pub(in crate::isarch::fuzz) struct Probe {
        pub outcome: ProcessOutcome,
        pub command: Value,
        pub elapsed: f64,
        pub paths: Option<Executables>,
        pub collection_error: Option<String>,
    }

    #[derive(serde::Deserialize, serde::Serialize)]
    pub(in crate::isarch::fuzz) struct Executables {
        #[serde(rename(serialize = "dut_path", deserialize = "emu_path"))]
        pub emu_path: PathBuf,
        #[serde(rename(serialize = "ref_path", deserialize = "nemu_path"))]
        pub nemu_path: PathBuf,
    }

    pub(in crate::isarch::fuzz) fn local_executables(files: &Value) -> Result<Executables, String> {
        let resolve = |name: &str| {
            let path = files[name].as_str().unwrap_or_else(|| panic!("工具清单缺少 {name}"));
            std::fs::canonicalize(path).map_err(|error| format!("无法定位 {name}（{path}）：{error}"))
        };
        Ok(Executables { emu_path: resolve("emu")?, nemu_path: resolve("nemu")? })
    }

    pub(in crate::isarch::fuzz) fn run(
        host: &EmuHost,
        config: &HostSettings,
        built: &Built,
        files: &Value,
        directory: &Path,
        stop: &AtomicBool,
        coverage: Option<&Path>,
    ) -> Result<Probe, String> {
        let started = Instant::now();
        let observer = directory.join("observer.so");
        std::fs::copy(&config.observer, &observer).map_err(|e| e.to_string())?;
        match host {
            EmuHost::Local => {
                let log = std::fs::File::create(directory.join("difftest.log")).map_err(|e| e.to_string())?;
                let paths = local_executables(files)?;
                std::os::unix::fs::symlink(&paths.nemu_path, directory.join("riscv64-nemu-interpreter-so"))
                    .map_err(|e| e.to_string())?;
                let arguments = vec![
                    "-i".to_owned(),
                    built.elf.display().to_string(),
                    "--diff".into(),
                    observer.display().to_string(),
                    "-C".into(),
                    config.max_cycles.to_string(),
                ];
                let mut command = Command::new(&paths.emu_path);
                command
                    .args(&arguments)
                    .current_dir(directory)
                    .env("XIANGSHAN_DIFF_SO", &paths.nemu_path)
                    .env("ISLA_NEMU_TIMEOUT_SECS", config.timeout.to_string())
                    .env("ISLA_NEMU_MAX_STEPS", config.max_cycles.to_string())
                    .env("PAYLOAD_PC", format!("{:#x}", built.symbols["payload_ins"]))
                    .env("EXIT_LOW", format!("{:#x}", built.symbols["good_trap_ins"]))
                    .env("EXIT_HIGH", format!("{:#x}", built.symbols["fail_memory_trap"]))
                    .stdin(Stdio::null())
                    .stdout(log.try_clone().unwrap())
                    .stderr(log);
                if let Some(path) = coverage {
                    command.env("XIANGSHAN_COVERAGE_FILE", path);
                } else {
                    command.env_remove("XIANGSHAN_COVERAGE_FILE");
                }
                let outcome = run_command(&mut command, Some(stop), Duration::from_secs(config.timeout))?;
                let mut recorded = vec![paths.emu_path.display().to_string()];
                recorded.extend(arguments);
                let paths = outcome.status.is_some().then_some(paths);
                Ok(Probe {
                    outcome,
                    command: json!(recorded),
                    elapsed: started.elapsed().as_secs_f64(),
                    paths,
                    collection_error: None,
                })
            }
            EmuHost::Scheduler { entry, config: scheduler_config, node, bundle, cores } => {
                assert!(coverage.is_none(), "远端香山尚未声明覆盖文件采集能力");
                let scheduler = entry.parent().expect("scheduler 入口缺少父目录");
                let task_path = directory.join("scheduler-task.json");
                let run = directory.join("scheduler-run");
                let launcher = directory.join("launch-emu.py");
                std::fs::write(&launcher, include_str!("launch_emu.py")).map_err(|e| e.to_string())?;
                io::write_json(
                    &task_path,
                    &json!({"id":"EMU","cores":cores,
                    "argv":["/usr/bin/env","python3","./launch-emu.py",format!("{}/run-emu.sh",bundle.trim_end_matches('/')),config.max_cycles.to_string()],
                    "inputs":{"program.elf":built.elf,"observer.so":observer,"launch-emu.py":launcher},"outputs":["native-nemu-trace.jsonl","emu-execution.json"],
                    "links":{"riscv64-nemu-interpreter-so":format!("{}/riscv64-nemu-interpreter-so",bundle.trim_end_matches('/'))},
                    "environment":{"XIANGSHAN_DIFF_SO":format!("{}/riscv64-nemu-interpreter-so",bundle.trim_end_matches('/')),
                        "ISLA_NEMU_TIMEOUT_SECS":config.timeout.to_string(),"ISLA_NEMU_MAX_STEPS":config.max_cycles.to_string(),
                        "PAYLOAD_PC":format!("{:#x}",built.symbols["payload_ins"]),"EXIT_LOW":format!("{:#x}",built.symbols["good_trap_ins"]),"EXIT_HIGH":format!("{:#x}",built.symbols["fail_memory_trap"])}}),
                );
                let arguments = vec![
                    entry.display().to_string(),
                    "--config".into(),
                    scheduler_config.display().to_string(),
                    "--workspace".into(),
                    directory.display().to_string(),
                    "--cwd".into(),
                    directory.display().to_string(),
                    "--supervisor".into(),
                    Path::new(env!("CARGO_MANIFEST_DIR")).join("scripts/solve_process.py").display().to_string(),
                    "--node".into(),
                    node.clone(),
                    "--run-dir".into(),
                    run.display().to_string(),
                    "--threads".into(),
                    cores.to_string(),
                    "--timeout".into(),
                    format!("{}s", config.timeout),
                    "--command-task".into(),
                    task_path.display().to_string(),
                ];
                let mut command = Command::new("python3");
                command.args(&arguments).env("PYTHONDONTWRITEBYTECODE", "1");
                let log = std::fs::File::create(directory.join("scheduler.log")).map_err(|e| e.to_string())?;
                command.stdout(log.try_clone().unwrap()).stderr(log).stdin(Stdio::null());
                // 使用 scheduler 公布的 stop 文件协议，允许入口完成清理及写出 ended.json。
                let done = AtomicBool::new(false);
                let deadline_reached = AtomicBool::new(false);
                let transport = std::thread::scope(|scope| {
                    scope.spawn(|| {
                        while !done.load(Ordering::SeqCst) {
                            let cancelled = stop.load(Ordering::SeqCst) || cancelled_requested();
                            let timed_out = started.elapsed()
                                > Duration::from_secs(config.timeout).saturating_add(Duration::from_secs(60));
                            if (cancelled || timed_out) && run.is_dir() {
                                deadline_reached.store(timed_out && !cancelled, Ordering::SeqCst);
                                std::fs::File::create(run.join("stop")).expect("写 scheduler 停止请求失败");
                                break;
                            }
                            std::thread::sleep(Duration::from_millis(20));
                        }
                    });
                    let result = run_command(
                        &mut command,
                        None,
                        Duration::from_secs(config.timeout).saturating_add(Duration::from_secs(120)),
                    );
                    done.store(true, Ordering::SeqCst);
                    result
                })?;
                if transport.code().is_none() || !run.join("ended.json").is_file() {
                    return Err("scheduler 入口未确认结束，见 scheduler.log；禁止假定远端已退出".into());
                }
                let rows = std::fs::read_to_string(run.join("results.jsonl"))
                    .map_err(|e| format!("scheduler 缺少执行结果：{e}，见 scheduler.log"))?;
                let rows: Vec<Value> =
                    rows.lines().map(|line| serde_json::from_str(line).expect("scheduler 结果 JSON 损坏")).collect();
                assert_eq!(rows.len(), 1, "单次 emu 必须对应唯一 scheduler 结果");
                let result = &rows[0];
                io::write_json(&directory.join("scheduler-result.json"), result);
                if result["execution_confirmed"] != true
                    || !result["infrastructure_error"].is_null()
                    || !result["config_error"].is_null()
                    || !result["state_db_error"].is_null()
                {
                    return Err(format!("scheduler 执行证据未确认：{result}"));
                }
                let cancelled = result["cancelled"] == true;
                let error_count = match result["error_count"].as_u64() {
                    Some(count) => count,
                    // 进程尚未启动就已确认取消，scheduler 不记录日志计数。
                    None if cancelled && result["elapsed_seconds"].is_null() && result["return_code"] == 130 => 0,
                    None => panic!("scheduler 缺少日志错误计数"),
                };
                if !result["problem"].is_null() || error_count > 0 {
                    return Err(format!("scheduler 报告执行或资源错误：{result}"));
                }
                let summary: Value =
                    serde_json::from_reader(std::fs::File::open(run.join("summary.json")).map_err(|e| e.to_string())?)
                        .expect("scheduler 摘要 JSON 损坏");
                if !summary["infrastructure"]["unresolved_attempts"]
                    .as_array()
                    .expect("scheduler 缺少未确认 attempt 清单")
                    .is_empty()
                {
                    return Err("scheduler 仍有未确认的旧 attempt，不能把最终结果当成整体已清理".into());
                }
                if !cancelled {
                    assert_eq!(result["node"].as_str(), Some(node.as_str()), "scheduler 派发到非指定节点");
                }
                let code = result["return_code"].as_i64().expect("scheduler 缺少退出码");
                let deadline = deadline_reached.load(Ordering::SeqCst);
                let timed_out = deadline || result["timed_out"] == true;
                assert!(!timed_out || deadline || code == 124, "scheduler 超时证据与退出码不一致");
                let mut probe = Probe {
                    outcome: ProcessOutcome { status: None, cancelled: cancelled && !deadline, timed_out },
                    command: json!(arguments),
                    elapsed: result["elapsed_seconds"].as_f64().unwrap_or_else(|| started.elapsed().as_secs_f64()),
                    paths: None,
                    collection_error: None,
                };
                if cancelled && result["elapsed_seconds"].is_null() {
                    // 排队取消没有启动 emu，不读取不存在的日志或运行证据。
                    return Ok(probe);
                }
                let collect = || -> Result<(), String> {
                    if result["local"] == true {
                        let console = Path::new(result["client_log"].as_str().expect("scheduler 缺少本机日志路径"));
                        assert!(console.starts_with(run.join("clients")), "scheduler 本机日志不在本次运行目录");
                        std::fs::copy(console, directory.join("difftest.log"))
                            .map_err(|e| format!("读取 scheduler 本机完整日志失败：{e}"))?;
                        return Ok(());
                    }
                    let job = result["job_id"].as_str().expect("scheduler 缺少 job_id");
                    let attempt = result["attempt_id"].as_str().expect("scheduler 缺少 attempt_id");
                    let archive = directory.join("scheduler-artifacts.tar.gz");
                    let mut fetch = Command::new("python3");
                    fetch
                        .arg(scheduler.join("manage_data.py"))
                        .arg("--config")
                        .arg(scheduler_config)
                        .arg("--node")
                        .arg(node)
                        .args(["--job-id", job, "--destination"])
                        .arg(&archive)
                        .arg("fetch")
                        .env("PYTHONDONTWRITEBYTECODE", "1");
                    let log =
                        std::fs::File::create(directory.join("scheduler-fetch.log")).map_err(|e| e.to_string())?;
                    fetch.stdout(log.try_clone().unwrap()).stderr(log);
                    if run_command(&mut fetch, None, Duration::from_secs(120))?.code() != Some(0) {
                        return Err("scheduler 取回产物失败；节点产物保留，见 scheduler-fetch.log".into());
                    }
                    let prefix = format!("{job}/attempt-{attempt}/work/");
                    let mut list = Command::new("tar");
                    list.arg("-tzf").arg(&archive);
                    let members = list.output().map_err(|e| e.to_string())?;
                    assert!(members.status.success(), "scheduler 归档损坏");
                    let members = String::from_utf8(members.stdout).expect("scheduler 归档路径必须是 UTF-8");
                    for (member, local, required) in [
                        (format!("{prefix}stdout.log"), "difftest.log", true),
                        (format!("{prefix}root/native-nemu-trace.jsonl"), "native-nemu-trace.jsonl", false),
                        (format!("{prefix}root/emu-execution.json"), "emu-execution.json", false),
                    ] {
                        if !members.lines().any(|line| line == member) {
                            if required {
                                return Err("scheduler 归档缺少完整日志".into());
                            }
                            continue;
                        }
                        let mut extract = Command::new("tar");
                        extract
                            .arg("-xzOf")
                            .arg(&archive)
                            .arg(&member)
                            .stdout(std::fs::File::create(directory.join(local)).map_err(|e| e.to_string())?);
                        if !extract.status().map_err(|e| e.to_string())?.success() {
                            return Err("scheduler 归档取数失败".into());
                        }
                    }
                    Ok(())
                };
                if let Err(error) = collect() {
                    probe.collection_error = Some(error);
                    return Ok(probe);
                }
                let record = directory.join("emu-execution.json");
                if record.is_file() {
                    let evidence: Value =
                        serde_json::from_reader(std::fs::File::open(record).map_err(|e| e.to_string())?)
                            .map_err(|e| format!("读取 emu 执行证据失败：{e}"))?;
                    let paths: Executables = serde_json::from_value(evidence.clone()).map_err(|e| e.to_string())?;
                    assert!(
                        paths.emu_path.is_absolute() && paths.nemu_path.is_absolute(),
                        "scheduler 执行路径必须为绝对路径"
                    );
                    probe.paths = Some(paths);
                    probe.outcome.status = evidence["status"].as_i64();
                }
                if !cancelled && !timed_out {
                    let reported = probe.outcome.status.map(|status| if status < 0 { 128 - status } else { status });
                    if reported != Some(code) {
                        probe.collection_error =
                            Some(format!("scheduler 退出码为 {code}，与 emu 退出状态证据 {reported:?} 不一致"));
                    }
                }
                Ok(probe)
            }
        }
    }
}

pub(in crate::isarch::fuzz) mod observe {
    use super::{Access, LoweredCase, RiscvReplayConfig as Platform, FAILURE_REASONS};
    use crate::isarch::fuzz::options::KnownBugPolicy;
    use crate::isarch::isa::riscv::sample::pte_ppn;
    use crate::isarch::isa::riscv::RiscvPte;
    use isla_lib::executor::samples::Sample;
    use regex::Regex;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;
    use std::path::Path;

    const LEAF_PPN_PRIORITY: &str = "leaf_ppn_access_fault_before_permission";
    pub(in crate::isarch::fuzz) const FAULT_PRIORITY_RULE: &str = "misaligned_access_fault_priority";

    pub(super) fn allowed_rules() -> Vec<Value> {
        vec![json!({"rule":FAULT_PRIORITY_RULE,"rule_id":"R-DIFF-001","classification":"suspected-fault-priority",
            "reason":"疑似两侧对同一非对齐访存使用不同的异常优先级"})]
    }

    pub(in crate::isarch::fuzz) fn known_bug_rules() -> Vec<Value> {
        serde_json::from_str(include_str!("../../../../../configs/rules/xiangshan-known-bugs.json"))
            .expect("内置兼容规则表损坏")
    }

    pub(in crate::isarch::fuzz) fn mismatch_key(
        sample: &Sample,
        generated: &LoweredCase,
        observation: &Value,
    ) -> Value {
        let ptes: Vec<_> = generated
            .riscv()
            .pte_addresses
            .iter()
            .zip(&generated.riscv().pte_levels)
            .map(|(address, level)| {
                let word = generated
                    .memory_writes
                    .iter()
                    .find(|word| word.address == *address)
                    .expect("实际 PTE 不在初始化表");
                json!({"level":level,"address":address,"value":format!("0x{:016x}",word.value)})
            })
            .collect();
        let no_page_table_walk = ptes.is_empty();
        let mut key = json!({"ptes":ptes,"dut_cause":observation["dut_cause"],"ref_cause":observation["ref_cause"],"isla_consistent_side":observation["isla_consistent_side"]});
        if no_page_table_walk {
            key["instruction"] = json!(format!("0x{:08x}", generated.riscv().instruction.word));
            key["effective_address"] = json!(format!(
                "0x{:016x}",
                generated
                    .riscv()
                    .instruction
                    .effective_address(&sample.pre_registers)
                    .expect("样本缺少空 PTE 指令的有效地址")
            ));
        }
        key
    }

    pub(in crate::isarch::fuzz) fn root_cause_key(
        generated: &LoweredCase,
        platform: &Platform,
        observation: &Value,
        known_rule: Option<&str>,
    ) -> Value {
        let leaf = generated.riscv().pte_addresses.last().map(|address| {
            let level = *generated.riscv().pte_levels.last().expect("PTE 地址与层级数不一致");
            let pte = RiscvPte {
                bits: generated
                    .memory_writes
                    .iter()
                    .find(|word| word.address == *address)
                    .expect("实际 PTE 不在初始化表")
                    .value,
            };
            let page_shift = 12 + 9 * level;
            let physical_address = (pte_ppn(&pte) << 12) | (generated.expected.tval & ((1u64 << page_shift) - 1));
            let region = platform
                .regions
                .iter()
                .find(|region| {
                    region.base <= physical_address && physical_address < region.base.saturating_add(region.size)
                })
                .map(|region| {
                    assert!(matches!(region.kind.as_str(), "ram" | "device" | "hole"), "未知叶 PTE 物理区域种类");
                    region.kind.as_str()
                })
                .unwrap_or("hole");
            json!({"leaf_level":level,"leaf_rsw60t59b_nonzero":pte.bits & (3 << 59) != 0,"leaf_pa_region":region})
        });
        json!({
            "isla_cause":generated.isla_cause, "dut_cause":observation["dut_cause"], "ref_cause":observation["ref_cause"],
            "isla_consistent_side":observation["isla_consistent_side"], "known_rule":known_rule,
            "leaf_level":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_level"].clone()),
            "leaf_rsw60t59b_nonzero":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_rsw60t59b_nonzero"].clone()),
            "leaf_pa_region":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_pa_region"].clone()),
        })
    }

    pub(in crate::isarch::fuzz) fn mismatch_entries(
        mut built_in: Vec<Value>,
        path: Option<&Path>,
        name: &str,
    ) -> Vec<Value> {
        if let Some(path) = path {
            let external: Value =
                serde_json::from_reader(std::fs::File::open(path).unwrap_or_else(|_| panic!("无法读取外部{name}表")))
                    .unwrap_or_else(|_| panic!("外部{name}表 JSON 损坏"));
            built_in
                .extend(external.as_array().unwrap_or_else(|| panic!("外部{name}表必须是 JSON 数组")).iter().cloned());
        }
        built_in
    }

    fn leaf_ppn_access_fault_before_permission(
        sample: &Sample,
        generated: &LoweredCase,
        platform: &Platform,
        observation: &Value,
    ) -> bool {
        let (af, pf) = match generated.riscv().instruction.access {
            Access::Load => (5, 13),
            Access::Store => (7, 15),
            Access::Vector => unreachable!("香山差分规则仅处理标量访存"),
        };
        if observation["isla_consistent_side"] != "ref"
            || observation["dut_cause"] != af
            || observation["ref_cause"] != pf
            || generated.isla_cause != Some(pf)
        {
            return false;
        }
        let status = &sample.pre_registers["mstatus"]["struct"]["bits"]["bits"];
        let status = u64::from_str_radix(status.as_str().expect("mstatus 位串缺失"), 2).unwrap();
        let privilege = sample.pre_registers["cur_privilege"]["enum"].as_str().unwrap();
        for (index, (address, level)) in
            generated.riscv().pte_addresses.iter().zip(&generated.riscv().pte_levels).enumerate()
        {
            let pte =
                RiscvPte { bits: generated.memory_writes.iter().find(|word| word.address == *address).unwrap().value };
            let (invalid, nonleaf) = platform.isa.pte_kind(&pte, *level, generated.riscv().menvcfg);
            if invalid || (nonleaf && *level == 0) {
                return false;
            }
            if nonleaf {
                continue;
            }
            let ppn = pte_ppn(&pte);
            if ppn & ((1 << (9 * level)) - 1) != 0 {
                return false;
            }
            // 跨页访问的首叶已通过时，故障可能发生在尾叶；只在实际故障路径的末叶应用 该规则。
            if index + 1 != generated.riscv().pte_addresses.len() {
                continue;
            }
            let user = pte.bits & (1 << 4) != 0;
            let privilege_failure =
                (privilege == "User" && !user) || (privilege == "Supervisor" && user && status & (1 << 18) == 0);
            let permission = match generated.riscv().instruction.access {
                Access::Load => pte.has_read() || (pte.has_execute() && status & (1 << 19) != 0),
                Access::Store => pte.has_write(),
                Access::Vector => unreachable!("香山差分规则仅处理标量访存"),
            };
            // 只接受访问权限或软件 A/D 引起的 PF。
            let hardware_ad = platform.isa.svadu && generated.riscv().menvcfg & (1 << 61) != 0;
            let ad_failure = !hardware_ad
                && (pte.bits & (1 << 6) == 0
                    || (generated.riscv().instruction.access == Access::Store && pte.bits & (1 << 7) == 0));
            return (privilege_failure || !permission || ad_failure) && ppn >= 1 << platform.harness.leaf_ppn_bits();
        }
        false
    }

    pub(in crate::isarch::fuzz) struct MismatchRules {
        allowed: MismatchEntries,
        known_bugs: MismatchEntries,
        known_bug_policy: KnownBugPolicy,
    }

    #[derive(Default)]
    struct MismatchEntries {
        exact: BTreeMap<String, Rule>,
        rules: BTreeMap<String, Rule>,
    }

    #[derive(serde::Deserialize)]
    struct Rule {
        rule: Option<String>,
        rule_id: Option<String>,
        reason: String,
        predicate: Option<String>,
        classification: Option<String>,
    }

    impl MismatchRules {
        pub(in crate::isarch::fuzz) fn new(
            allowed: &[Value],
            known_bugs: &[Value],
            known_bug_policy: KnownBugPolicy,
        ) -> Self {
            let mut rules =
                Self { allowed: MismatchEntries::default(), known_bugs: MismatchEntries::default(), known_bug_policy };
            Self::load_entries(&mut rules.allowed, allowed, &allowed_rules(), FAULT_PRIORITY_RULE, "规范允许差异");
            Self::load_entries(
                &mut rules.known_bugs,
                known_bugs,
                &known_bug_rules(),
                LEAF_PPN_PRIORITY,
                "已知硬件缺陷",
            );
            rules
        }

        fn load_entries(entries: &mut MismatchEntries, items: &[Value], legacy: &[Value], predicate: &str, name: &str) {
            for item in items {
                let object = item.as_object().unwrap();
                assert!(object.contains_key("reason"));
                assert_ne!(object.contains_key("rule"), object.contains_key("key"), "{name}条目必须恰有 rule 或 key");
                assert!(object.keys().all(|key| key == "rule"
                    || key == "key"
                    || key == "reason"
                    || ["issue", "rule_id", "predicate", "classification"].contains(&key.as_str())));
                assert!(object.get("issue").is_none_or(|issue| issue.as_str().is_some_and(|issue| !issue.is_empty())));
                let reason = item["reason"].as_str().unwrap_or_else(|| panic!("{name}缺少原因"));
                assert!(!reason.is_empty());
                if let Some(rule) = object.get("rule") {
                    let rule_name = rule.as_str().unwrap();
                    let mut definition = item.clone();
                    if item["rule_id"].is_null() {
                        let old = legacy
                            .iter()
                            .find(|entry| entry["rule"] == rule_name)
                            .unwrap_or_else(|| panic!("未登记的{name}规则：{rule_name}"));
                        definition["rule_id"] = old["rule_id"].clone();
                        if !old["predicate"].is_null() {
                            definition["predicate"] = old["predicate"].clone();
                        }
                        if !old["classification"].is_null() {
                            definition["classification"] = old["classification"].clone();
                        }
                    }
                    let rule: Rule = serde_json::from_value(definition).expect("窄规则定义损坏");
                    let matcher = rule.predicate.as_deref().unwrap_or(rule_name);
                    assert_eq!(matcher, predicate, "未登记的{name}判定");
                    assert!(entries.rules.insert(matcher.to_owned(), rule).is_none());
                } else {
                    assert!(object.contains_key("key"));
                    let mut exact_key = item["key"].clone();
                    super::normalize_legacy_observation(&mut exact_key);
                    let key = exact_key.as_object().unwrap();
                    let ptes = exact_key["ptes"].as_array().unwrap();
                    assert_eq!(key.len(), if ptes.is_empty() { 6 } else { 4 });
                    assert!(["ptes", "dut_cause", "ref_cause", "isla_consistent_side"]
                        .iter()
                        .all(|name| key.contains_key(*name)));
                    if ptes.is_empty() {
                        let instruction = exact_key["instruction"].as_str().unwrap();
                        let effective_address = exact_key["effective_address"].as_str().unwrap();
                        assert!(Regex::new(r"^0x[0-9a-f]{8}$").unwrap().is_match(instruction));
                        assert!(Regex::new(r"^0x[0-9a-f]{16}$").unwrap().is_match(effective_address));
                    }
                    assert!(exact_key["dut_cause"].is_number() && exact_key["ref_cause"].is_number());
                    assert!(matches!(
                        exact_key["isla_consistent_side"].as_str().unwrap(),
                        "dut" | "ref" | "both" | "neither"
                    ));
                    let hex = Regex::new(r"^0x[0-9a-f]{16}$").unwrap();
                    for pte in ptes {
                        assert_eq!(pte.as_object().unwrap().len(), 3);
                        assert!(
                            pte["level"].is_u64()
                                && pte["address"].is_u64()
                                && hex.is_match(pte["value"].as_str().unwrap())
                        );
                    }
                    let rule = Rule {
                        rule: None,
                        rule_id: serde_json::from_value(item["rule_id"].clone())
                            .expect("精确规则的 rule_id 必须是字符串"),
                        reason: reason.into(),
                        predicate: None,
                        classification: None,
                    };
                    assert!(entries.exact.insert(super::io::canonical_json(&exact_key), rule).is_none());
                }
            }
        }
    }

    pub(in crate::isarch::fuzz) struct MismatchTable<'a> {
        rules: &'a MismatchRules,
        groups: BTreeMap<String, Value>,
        group_order: Vec<String>,
    }

    impl<'a> MismatchTable<'a> {
        pub(in crate::isarch::fuzz) fn new(rules: &'a MismatchRules) -> Self {
            Self { rules, groups: BTreeMap::new(), group_order: Vec::new() }
        }

        pub(in crate::isarch::fuzz) fn record(
            &mut self,
            sample: &Sample,
            generated: &LoweredCase,
            platform: &Platform,
            observation: &Value,
            sample_ref: &str,
        ) -> Value {
            let key = mismatch_key(sample, generated, observation);
            let identity = super::io::canonical_json(&key);
            let allowed = self
                .rules
                .allowed
                .rules
                .get(FAULT_PRIORITY_RULE)
                .filter(|_| observation["suspected_fault_priority"] == true)
                .or_else(|| self.rules.allowed.exact.get(&identity));
            let known = self
                .rules
                .known_bugs
                .rules
                .get(LEAF_PPN_PRIORITY)
                .filter(|_| leaf_ppn_access_fault_before_permission(sample, generated, platform, observation))
                .or_else(|| self.rules.known_bugs.exact.get(&identity));
            let (category, definition, filtered) = if allowed.is_some() {
                ("allowed_mismatch", allowed, true)
            } else if known.is_some() {
                ("known_bug", known, matches!(self.rules.known_bug_policy, KnownBugPolicy::Filter))
            } else {
                ("unknown", None, false)
            };
            let rule = definition.and_then(|rule| rule.rule.as_deref());
            let reason = definition.map(|rule| rule.reason.as_str());
            if !self.groups.contains_key(&identity) {
                self.group_order.push(identity.clone());
            }
            let group = self.groups.entry(identity).or_insert_with(|| {
                let mut group =
                    json!({"key":key,"count":0,"filtered_samples":0,"representative":sample_ref,"known_reason":reason,
                        "category":category});
                if let Some(rule) = rule {
                    group["known_rule"] = json!(rule);
                }
                group
            });
            group["count"] = json!(group["count"].as_u64().unwrap() + 1);
            group["filtered_samples"] = json!(group["filtered_samples"].as_u64().unwrap() + u64::from(filtered));
            let mut result = json!({"category":category,"filtered":filtered,"group_key":key,"known_rule":rule,
                "rule_id":definition.and_then(|rule| rule.rule_id.as_deref()),
                "root_cause_key":root_cause_key(generated, platform, observation, rule)});
            if let Some(classification) = definition.and_then(|rule| rule.classification.as_deref()) {
                result["classification"] = json!(classification);
            }
            if category == "known_bug" {
                result["policy"] = json!(match self.rules.known_bug_policy {
                    KnownBugPolicy::Filter => "filter",
                    KnownBugPolicy::Guide => "guide",
                    KnownBugPolicy::Seed => "seed",
                });
            }
            result
        }

        pub(in crate::isarch::fuzz) fn summary(&self) -> Value {
            let groups: Vec<_> = self.group_order.iter().map(|identity| &self.groups[identity]).collect();
            json!({"groups":groups,"mismatch_samples":groups.iter().map(|g|g["count"].as_u64().unwrap()).sum::<u64>(),
                "filtered_samples":groups.iter().map(|g|g["filtered_samples"].as_u64().unwrap()).sum::<u64>(),
                "allowed_entries":self.rules.allowed.exact.len()+self.rules.allowed.rules.len(),
                "known_bug_entries":self.rules.known_bugs.exact.len()+self.rules.known_bugs.rules.len()})
        }
    }

    pub(in crate::isarch::fuzz) fn observe_run(
        symbols: &BTreeMap<String, u64>,
        expected_cause: u64,
        result: &Value,
        trace: &[Value],
        log: &str,
    ) -> Value {
        observe_run_with_isla_cause(symbols, Some(expected_cause), result, trace, log)
    }

    pub(in crate::isarch::fuzz) fn observe_run_with_isla_cause(
        symbols: &BTreeMap<String, u64>,
        expected_cause: Option<u64>,
        result: &Value,
        trace: &[Value],
        log: &str,
    ) -> Value {
        let s_return = symbols.get("s_return").copied();
        let payload_cause = |cause, mepc| {
            // 真 S 态正常指令通过固定的 ecall 回到 M 态检查程序。
            if expected_cause.is_none_or(|expected| expected == 0)
                && cause == 9
                && s_return.is_some()
                && s_return == mepc
            {
                0
            } else {
                cause
            }
        };
        let dut_result_observed = matches!(result["bucket"].as_str().unwrap(), "agree" | "dut!=expected");
        let mut xs_cause = if result["abort"] == true {
            Regex::new(r"mcause different at pc = 0x[0-9a-f]+, right = 0x[0-9a-f]+, wrong = 0x([0-9a-f]+)")
                .unwrap()
                .captures(log)
                .map(|c| u64::from_str_radix(&c[1], 16).unwrap())
        } else {
            let refs =
                Regex::new(r"ECFG3_REF pc=0x[0-9a-f]+ mcause=(\d+)(?: mtval=0x[0-9a-f]+ mepc=0x([0-9a-f]+))?").unwrap();
            refs.captures_iter(log).last().map(|last_ref| {
                let mepc = last_ref.get(2).map(|pc| u64::from_str_radix(pc.as_str(), 16).unwrap());
                payload_cause(last_ref[1].parse::<u64>().unwrap(), mepc)
            })
        };
        let guides = Regex::new(r"ECFG3_GUIDE force=1 cause=(\d+)").unwrap();
        if let Some(guide) = guides.captures_iter(log).last() {
            let guide_cause = guide[1].parse().unwrap();
            // 成功出口已验证固定返回点；该 ecall 也可能在 guided 记录中出现。
            if !(expected_cause.is_none_or(|expected| expected == 0)
                && s_return.is_some()
                && guide_cause == 9
                && xs_cause == Some(0))
            {
                xs_cause = Some(guide_cause);
            }
        }
        let native_child_status = Regex::new(r"ECFG3_NATIVE child_status=(\d+)\b")
            .unwrap()
            .captures_iter(log)
            .last()
            .map(|c| c[1].parse::<i64>().unwrap());
        if native_child_status != Some(0) {
            let exit_symbol = if native_child_status.is_some() { "native_nonzero_exit" } else { "native_missing" };
            return json!({"dut_cause":xs_cause,"ref_cause":null,"isla_consistent_side":"unobserved",
                "native_child_status":native_child_status,"native_exit_symbol":exit_symbol,
                "native_guided_exec":false,"native_result":trace.last().cloned(),
                "dut_result_observed":dut_result_observed});
        }
        let starts: Vec<_> = trace.iter().filter(|entry| entry["event"] == "start").collect();
        assert_eq!(starts.len(), 1, "NEMU 起点必须唯一");
        assert_eq!(starts[0]["pc"], symbols["payload_ins"]);
        assert_eq!(starts[0]["guided_exec"], false);
        let last = trace.last().expect("独立 NEMU 追踪为空");
        assert_eq!(last["event"], "step");
        let names: Vec<_> =
            symbols.iter().filter(|(_, pc)| Some(**pc) == last["pc"].as_u64()).map(|(name, _)| name.as_str()).collect();
        let symbol = match names.as_slice() {
            [symbol]
                if *symbol == "good_trap_ins"
                    || FAILURE_REASONS.iter().any(|reason| *symbol == format!("fail_{reason}_trap")) =>
            {
                *symbol
            }
            _ => {
                return json!({"dut_cause":xs_cause,"ref_cause":null,"isla_consistent_side":"unobserved",
                    "native_child_status":0,"native_exit_symbol":"native_unregistered_exit",
                    "native_guided_exec":false,"native_result":last,
                    "dut_result_observed":dut_result_observed});
            }
        };
        if result["abort"] != true {
            assert!(xs_cause.is_some(), "缺少参考寄存器观测");
        }
        let nemu_cause = payload_cause(last["mcause"].as_u64().expect("独立 NEMU 缺少 cause"), last["mepc"].as_u64());
        let nemu_agrees = symbol == "good_trap_ins" && expected_cause.is_none_or(|expected| nemu_cause == expected);
        let mut xs_agrees = if result["agree"] == true {
            Some(true)
        } else if result["bucket"] == "dut!=expected" {
            Some(false)
        } else {
            None
        };
        if expected_cause.is_some_and(|expected| xs_cause.is_some_and(|cause| cause != expected)) {
            xs_agrees = Some(false);
        }
        let side = match (xs_agrees, nemu_agrees) {
            (None, _) => "unobserved",
            (Some(true), true) => "both",
            (Some(true), false) => "dut",
            (Some(false), true) => "ref",
            (Some(false), false) => "neither",
        };
        json!({"dut_cause":xs_cause,"ref_cause":nemu_cause,"isla_consistent_side":side,
            "native_child_status":0,"native_exit_symbol":symbol,"native_guided_exec":false,"native_result":last,
            "dut_result_observed":dut_result_observed})
    }

    pub(super) fn finish_with_rules(
        sample: &Sample,
        generated: &LoweredCase,
        platform: &Platform,
        symbols: &BTreeMap<String, u64>,
        mut result: Value,
        trace: &[Value],
        log: &str,
        id: &str,
        rules: &MismatchRules,
    ) -> Value {
        let status =
            u64::from_str_radix(sample.pre_registers["mstatus"]["struct"]["bits"]["bits"].as_str().unwrap(), 2)
                .unwrap();
        let privilege = &sample.pre_registers["cur_privilege"]["enum"];
        let fields = json!({"sample_id":sample.sample_id,"isla_cause":generated.isla_cause,"dut_cause":null,"ref_cause":null,
            "isla_consistent_side":"unobserved","mismatch":{"category":"unknown","filtered":false,"known_rule":null,"rule_id":null,"group_key":null},
            "prestate_context":{"privilege":privilege,"effective_privilege":privilege,"sum":status&(1<<18)!=0,"mxr":status&(1<<19)!=0,"mprv":false,"mpp":(status>>11)&3}});
        result.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
        if !super::classify::requires_observation(&result) {
            return result;
        }
        let mut observation = observe_run_with_isla_cause(symbols, generated.isla_cause, &result, trace, log);
        result.as_object_mut().unwrap().extend(observation.as_object().unwrap().clone());
        result["agree"] = json!(result["agree"] == true && observation["isla_consistent_side"] == "both");
        if result["agree"] != true {
            if result["bucket"] == "agree" {
                result["bucket"] = json!("three-way-mismatch");
            }
            let (misaligned, access_fault) = match generated.riscv().instruction.access {
                Access::Load => (4, 5),
                Access::Store => (6, 7),
                Access::Vector => unreachable!("香山差分规则仅处理标量访存"),
            };
            let xs = observation["dut_cause"].as_u64();
            let nemu = observation["ref_cause"].as_u64();
            // fail_cause 的入口已通过包装代码的 mepc 检查；仅对可定位到同一条被测指令的差异应用规则。
            let payload_pc_verified = result["trap_symbol"] == "fail_cause_trap"
                || (result["dut_result_observed"] == true && result["bucket"] == "three-way-mismatch");
            if generated
                .riscv()
                .instruction
                .effective_address(&sample.pre_registers)
                .expect("样本缺少未对齐指令的有效地址")
                & (generated.riscv().instruction.width - 1)
                != 0
                && matches!(generated.isla_cause, Some(cause) if cause == misaligned || cause == access_fault)
                && payload_pc_verified
                && observation["native_result"]["mepc"] == symbols["payload_ins"]
                && ((xs == Some(misaligned) && nemu == Some(access_fault))
                    || (xs == Some(access_fault) && nemu == Some(misaligned)))
            {
                observation["suspected_fault_priority"] = json!(true);
            }
            let mut table = MismatchTable::new(rules);
            result["mismatch"] = table.record(sample, generated, platform, &observation, id);
            result["mismatch_summary"] = table.summary();
        }
        result["observation"] = observation;
        result
    }

    #[cfg(test)]
    pub(in crate::isarch::fuzz) fn finish_result(
        sample: &Sample,
        generated: &LoweredCase,
        platform: &Platform,
        symbols: &BTreeMap<String, u64>,
        result: Value,
        trace: &[Value],
        log: &str,
        id: &str,
        external_allowed_mismatches: Option<&Path>,
        external_known_bugs: Option<&Path>,
        known_bug_policy: KnownBugPolicy,
    ) -> Value {
        let allowed = mismatch_entries(allowed_rules(), external_allowed_mismatches, "规范允许差异");
        let known = mismatch_entries(known_bug_rules(), external_known_bugs, "已知硬件缺陷");
        let rules = MismatchRules::new(&allowed, &known, known_bug_policy);
        finish_with_rules(sample, generated, platform, symbols, result, trace, log, id, &rules)
    }
}

pub(in crate::isarch::fuzz) mod native {
    use super::{io, Config, EmuHost, RiscvReplayConfig};
    #[cfg(test)]
    use serde_json::json;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::path::Path;

    pub(in crate::isarch::fuzz) struct CachedProfile {
        pub platform: RiscvReplayConfig,
        pub lock_schema_version: u64,
        pub files: Value,
    }

    pub(super) fn digest(bytes: &[u8]) -> String {
        let mut hash = Sha256::new();
        hash.input(bytes);
        format!("{:x}", hash.result())
    }
    fn read_json(path: &Path) -> Value {
        serde_json::from_reader(std::fs::File::open(path).expect("无法读取差分配置")).expect("差分配置 JSON 损坏")
    }
    fn verify_profile(profile: &Value, lock: &Value) -> u64 {
        let version = lock["schema_version"].as_u64().expect("平台锁缺少版本");
        assert!(matches!(version, 1..=3), "不支持的平台锁版本");
        let mut generation = serde_json::Map::new();
        for name in ["regions", "harness", "isa", "csr_init", "ir", "isla"] {
            generation.insert(name.into(), profile.get(name).expect("平台缺少生成配置").clone());
        }
        if version >= 3 {
            generation.insert("pmp".into(), profile.get("pmp").cloned().unwrap_or(Value::Null));
        }
        if version >= 2 {
            generation["isla"].as_object_mut().unwrap().remove("isarch_sha256");
        }
        assert_eq!(
            digest(io::canonical_json(&Value::Object(generation)).as_bytes()),
            lock["platform_gen_sha256"],
            "平台描述与生成锁不符"
        );
        assert_eq!(
            digest(io::canonical_json(profile.get("env").expect("平台缺少环境记录")).as_bytes()),
            lock["platform_env_sha256"],
            "平台描述与环境锁不符"
        );
        version
    }

    #[cfg(test)]
    pub(in crate::isarch::fuzz) fn run(
        config: &Config,
        host: &EmuHost,
        cached: &CachedProfile,
        index: usize,
        sample: &super::Sample,
        stop: &super::AtomicBool,
    ) -> Value {
        let mut config = config.clone();
        config.host = host.clone();
        let cached = CachedProfile {
            platform: cached.platform.clone(),
            files: cached.files.clone(),
            lock_schema_version: cached.lock_schema_version,
        };
        serde_json::to_value(
            super::legacy::native_platform(&config, cached)
                .run_case(&config.output, index, sample, stop, &super::FeedbackSelection::None)
                .observation,
        )
        .unwrap()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn profile(pmp_grain: u64) -> Value {
            json!({
                "regions": [], "harness": {"a": 1}, "pmp": {"grain": pmp_grain}, "isa": {"a": 1},
                "csr_init": {"a": 1}, "ir": {"a": 1}, "isla": {"isarch_sha256": "old", "x": 1},
                "env": {"name": "test"}
            })
        }

        #[test]
        fn profile_lock_v1_v2_exclude_pmp_but_v3_binds_it() {
            const ENV: &str = "7d9fd2051fc32b32feab10946fab6bb91426ab7e39aa5439289ed892864aa91d";
            let v1 = json!({"schema_version": 1, "platform_gen_sha256": "b48b5c11c0d58a3a1ce6e65654189c05c19197f6e50f29849c081d954232c667", "platform_env_sha256": ENV});
            let v2 = json!({"schema_version": 2, "platform_gen_sha256": "1fbb06424ea18b285274e5aa95ae4758c954205ec7516ab36020f51bcdc7a20b", "platform_env_sha256": ENV});
            let v3 = json!({"schema_version": 3, "platform_gen_sha256": "e97326e534e5e22b40bc038cbb62190558c6187c1b9d664823af0e43d1fc879d", "platform_env_sha256": ENV});

            assert_eq!(verify_profile(&profile(99), &v1), 1);
            assert_eq!(verify_profile(&profile(99), &v2), 2);
            assert_eq!(verify_profile(&profile(4), &v3), 3);
            assert!(std::panic::catch_unwind(|| verify_profile(&profile(99), &v3)).is_err());
        }
    }

    pub(in crate::isarch::fuzz) fn load_cached_profile(config: &Config, host: &EmuHost) -> CachedProfile {
        let profile = read_json(&config.profile);
        let lock = read_json(&config.lock);
        let files = if matches!(host, EmuHost::Local) { read_json(&config.files) } else { Value::Null };
        let lock_schema_version = verify_profile(&profile, &lock);
        let platform = serde_json::from_value(profile).expect("平台描述协议错误");
        CachedProfile { platform, lock_schema_version, files }
    }
}
