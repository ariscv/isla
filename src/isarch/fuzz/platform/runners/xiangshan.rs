//! 香山测试程序、ELF 出口验证与模拟器差分执行。
use super::super::{
    observation::RunStatus, CliOverrides, DifftestObservation, MismatchPredicate, PlatformConfig, SideObservation,
};
use super::feedback::parse_perf;
use super::process::{run_command, ProcessOutcome};
use super::{
    elf, riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::{difftest::cancelled_requested, io, options::EmuHost};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, GeneratedCase};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fmt::Write,
    path::{Path, PathBuf},
    sync::{atomic::Ordering, Arc},
};

const GCC_FLAGS: &[&str] = &["-nostdlib", "-nostartfiles", "-static", "-fno-pic", "-march=rv64gc", "-mabi=lp64d"];

struct HostSettings {
    observer: PathBuf,
    max_cycles: u64,
    timeout: u64,
    fork_server: bool,
}

pub struct XiangShanRunner {
    host: EmuHost,
    settings: HostSettings,
    entry_mode: EntryMode,
    vlen_bits: Option<u32>,
    files: Value,
    dut_name: String,
    ref_name: String,
    verilator_coverage: bool,
    fork_pool: host::ForkServerPool,
}

impl XiangShanRunner {
    pub fn new(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        let entry_mode = match overrides
            .runner_entry_mode
            .as_deref()
            .or_else(|| config.runner_config.get("entry_mode").and_then(toml::Value::as_str))
        {
            Some("mprv") => EntryMode::Mprv,
            Some("s") => EntryMode::S,
            Some("mret") => EntryMode::Mret,
            _ => return Err("香山 [platform.runner_config].entry_mode 必须为 mprv、s 或 mret".into()),
        };
        let observer = match &overrides.runner_observer {
            Some(path) => std::path::absolute(path).map_err(|error| error.to_string())?,
            None => config.asset_dir.join(
                config
                    .runner_config
                    .get("observer")
                    .and_then(toml::Value::as_str)
                    .ok_or("香山 [platform.runner_config].observer 必须指定观察器路径")?,
            ),
        };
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
        let vlen_bits = match config.harness.get("vlen_bits") {
            Some(value) => {
                let bits = value
                    .as_integer()
                    .and_then(|v| u32::try_from(v).ok())
                    .filter(|&v| v >= 128 && v.is_power_of_two())
                    .ok_or("香山 [platform.harness].vlen_bits 必须为至少 128 的二次幂")?;
                Some(bits)
            }
            None => None,
        };
        let config_fork_server = match config.runner_config.get("fork_server") {
            None => false,
            Some(value) => value.as_bool().ok_or("香山 [platform.runner_config].fork_server 必须为布尔值")?,
        };
        let fork_server = config_fork_server || crate::isarch::fuzz::difftest::env_flag_enabled("ISLA_EMU_FORK_SERVER");
        let observer = std::fs::canonicalize(&observer).unwrap_or(observer);
        let settings = HostSettings { observer, max_cycles, timeout, fork_server };
        Ok(Self {
            host: overrides.host.clone().unwrap_or(EmuHost::Local),
            settings,
            entry_mode,
            vlen_bits,
            files: json!({"emu": config.dut.executable, "nemu": config.reference.executable}),
            dut_name: config.dut.name.clone(),
            ref_name: config.reference.name.clone(),
            verilator_coverage: config.dut.verilator_coverage,
            fork_pool: host::ForkServerPool::default(),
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
#[path = "xiangshan/tests.rs"]
mod regression;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn run_limits_come_from_harness_and_allow_cli_overrides() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let mut config = PlatformConfig::load(&path, None).unwrap().unwrap();
        assert_eq!(config.harness["max_cycles"].as_integer(), Some(25_000));
        assert_eq!(config.harness["timeout_seconds"].as_integer(), Some(120));
        config.harness["max_cycles"] = 240_000.into();
        config.harness["timeout_seconds"] = 701.into();
        let config = Arc::new(config);
        let runner = XiangShanRunner::new(config.clone(), &CliOverrides::default()).unwrap();
        assert_eq!((runner.settings.max_cycles, runner.settings.timeout, runner.vlen_bits), (240_000, 701, Some(128)));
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
    fn mismatch_predicates(&self) -> Vec<MismatchPredicate> {
        observe::predicates()
    }

    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.verilator_coverage && matches!(self.host, EmuHost::Local) && !self.settings.fork_server {
            channels.push("verilator_cov");
        }
        channels
    }

    fn entry_mode_label(&self, case: &GeneratedCase) -> Option<&'static str> {
        Some(riscv::entry_mode_label(case, self.entry_mode))
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let harness = riscv::prepare(case, self.entry_mode, self.vlen_bits, true)?;
        let mut exits = String::from(
            "checked_exit:\n    la t0, snapshot\n    ld t1, 264(t0)\n    li t2, 0x367\n    bne t1, t2, fail_witness\ngood_trap:\n    li a0, 0\ngood_trap_ins:\n    .4byte 0x0005006b\n",
        );
        for &(reason, _) in riscv::FAILURES {
            writeln!(exits, "fail_{reason}:\n    li a0, 1\nfail_{reason}_trap:\n    .4byte 0x0005006b").unwrap();
        }
        exits.push_str("exit_end:\n.balign 4\ninit_trap:\n    j fail_init\n");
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
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x} - SIZEOF(.text.payload_prep), \"香山前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
{check}
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot {snapshot_addr} : {{ *(.data.snapshot) *(.rodata.vectors) }} :data
  ASSERT(SIZEOF(.data.snapshot) <= 4096, \"向量检查数据超出快照页\")
  ASSERT(. <= {end:#x}, \"香山测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        Ok(PreparedCase { assembly, linker, linker_name: "xiangshan.ld", gcc_flags: GCC_FLAGS })
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let target = riscv::landing_write(case, self.entry_mode).map_err(|error| error.to_string())?;
        let untaken = riscv::untaken_shadow_write(case, self.entry_mode).map_err(|error| error.to_string())?;
        let words = elf::verify(
            artifact,
            case,
            target,
            untaken.as_ref().map(|(addr, bytes)| (*addr, bytes.as_slice())),
            "fail_init",
            case.riscv().replay.harness.reserved[0],
        )?;
        let symbol = |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("ELF 缺少符号 {name}"));
        let mut exits = std::collections::BTreeSet::new();
        let good = symbol("good_trap_ins")?;
        for (name, code) in std::iter::once(("good_trap_ins".to_owned(), 0))
            .chain(riscv::FAILURES.iter().map(|(reason, _)| (format!("fail_{reason}_trap"), 1)))
        {
            let pc = symbol(&name)?;
            if !exits.insert(pc)
                || words.get(&pc) != Some(&(0x0005006b, 4))
                || words.get(&pc.checked_sub(4).ok_or("香山出口地址错误")?) != Some(&((code << 20) | 0x513, 4))
            {
                return Err("香山出口指令或符号错误".into());
            }
        }
        let payload_start = case.riscv().pc;
        let payload_end = payload_start.wrapping_add(case.payload_len());
        let actual = words
            .iter()
            .filter_map(|(&pc, &(word, width))| {
                (!(payload_start..payload_end).contains(&pc) && width == 4 && word & 0x7f == 0x6b).then_some(pc)
            })
            .collect();
        if exits != actual
            || exits.first() != Some(&good)
            || exits.last().copied().and_then(|last| last.checked_add(4)) != Some(symbol("exit_end")?)
        {
            return Err("香山出口范围包含未登记出口或缺少出口".into());
        }
        Ok(())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        built: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let stop = request.stop;
        let mut coverage_file = None;
        let mut perf_counters = BTreeMap::new();
        let mut dut_cpu_secs = None;
        let mut dut_wall_secs = None;
        let failure = |bucket: &str, reason: &str, status| {
            let mut observation = DifftestObservation::from_sides(
                sample.sample_id,
                bucket.into(),
                Some(&case.expected),
                SideObservation::unobserved(&self.dut_name, "execute", reason),
                SideObservation::unobserved(&self.ref_name, "execute", reason),
                status,
            );
            observation.evidence.insert("reason".into(), json!(reason));
            observation
        };
        let mut run = || -> Result<DifftestObservation, String> {
            if stop.load(Ordering::SeqCst) || cancelled_requested() {
                let mut observation = failure("cancelled", "批次已取消", RunStatus::Cancelled);
                observation.evidence.insert("phase".into(), json!("execute"));
                return Ok(observation);
            }
            let expected_hash = built.elf_sha256.clone();
            io::write_json(
                &directory.join("case.json"),
                &json!({"sample":sample,"expected":case.expected,"instruction_bytes":case.instruction_bytes,
                    "writes":case.memory_writes,"pte_addresses":case.riscv().pte_addresses,"symbols":built.symbols,"elf":built.elf,
                    "elf_sha256":expected_hash,"build_command":built.build_command,"host":self.host,"entry_mode":self.entry_mode}),
            );
            let verilator_cov = request.feedback.enabled("verilator_cov");
            let always_dump = crate::isarch::fuzz::difftest::env_flag_enabled("ISLA_ALWAYS_DUMP_COV");
            let coverage_dump =
                (self.verilator_coverage && matches!(self.host, EmuHost::Local) && (verilator_cov || always_dump))
                    .then(|| directory.join("coverage.dat"));
            if verilator_cov {
                coverage_file.clone_from(&coverage_dump);
            }
            let probe = host::run(
                &self.host,
                &self.settings,
                &self.fork_pool,
                built,
                &self.files,
                directory,
                stop,
                coverage_dump.as_deref(),
            )?;
            if matches!(self.host, EmuHost::Local) {
                dut_cpu_secs = probe.outcome.cpu_secs;
                dut_wall_secs = Some(probe.elapsed);
            }
            let mut evidence = probe.outcome.evidence().as_object().unwrap().clone();
            let log_path = directory.join("difftest.log");
            evidence.extend(
                json!({"command":probe.command,"returncode":probe.outcome.code(),
                "elapsed":(probe.elapsed*1000.0).round()/1000.0,"log":log_path,
                "expected_elf_sha256":expected_hash,"phase":"execute","host":self.host})
                .as_object()
                .unwrap()
                .clone(),
            );
            if let Some(paths) = &probe.paths {
                evidence.extend(serde_json::to_value(paths).unwrap().as_object().unwrap().clone());
            }
            let mut observation = if let Some(error) = probe.collection_error {
                failure("worker-error", &error, RunStatus::InfraError(error.clone()))
            } else if probe.outcome.cancelled {
                evidence.insert("log_complete".into(), json!(log_path.is_file()));
                failure("cancelled", "批次已取消，已清理进程树", RunStatus::Cancelled)
            } else {
                let bytes = std::fs::read(&log_path).map_err(|error| format!("读取完整差分日志失败：{error}"))?;
                let log = String::from_utf8_lossy(&bytes);
                evidence.insert("log_complete".into(), json!(true));
                if request.feedback.enabled("dut_native_perf") {
                    let (counters, gauges) = parse_perf(&log);
                    perf_counters = counters;
                    evidence.insert("perf_gauges".into(), json!(gauges));
                }
                let actual_hash = if matches!(self.host, EmuHost::Local) {
                    expected_hash.clone()
                } else {
                    std::fs::read(&built.elf)
                        .map(|bytes| {
                            let mut digest = Sha256::new();
                            digest.input(bytes);
                            format!("{:x}", digest.result())
                        })
                        .map_err(|error| error.to_string())?
                };
                let classified = classify::classify_log(
                    &log,
                    probe.outcome.code(),
                    &built.symbols,
                    Some(&actual_hash),
                    Some(&expected_hash),
                );
                evidence.insert("elf_sha256".into(), json!(actual_hash));
                let bucket = classified["bucket"].as_str().unwrap();
                let mut observation = if classify::requires_observation(&classified) {
                    let trace_path = directory.join("native-nemu-trace.jsonl");
                    let trace = if trace_path.is_file() {
                        std::fs::read_to_string(&trace_path)
                            .map_err(|error| format!("读取独立 NEMU 追踪失败：{error}"))?
                            .lines()
                            .map(|line| {
                                serde_json::from_str(line).map_err(|error| format!("独立 NEMU 追踪损坏：{error}"))
                            })
                            .collect::<Result<Vec<Value>, _>>()?
                    } else {
                        Vec::new()
                    };
                    let (dut, reference) =
                        observe::sides(&self.dut_name, &self.ref_name, &built.symbols, case, &classified, &trace, &log);
                    let status = observe::status(&dut, &reference);
                    let mut observation = DifftestObservation::from_sides(
                        sample.sample_id,
                        bucket.into(),
                        Some(&case.expected),
                        dut,
                        reference,
                        status,
                    );
                    if bucket == "dut!=ref" {
                        observation.agree = false;
                    } else if bucket == "agree"
                        && matches!(case.expected, crate::isarch::isa::ExpectedOutcome::UnmodeledSailException { .. })
                        && observation.status == RunStatus::Completed
                        && observation.dut.failed_check.is_none()
                        && observation.reference.failed_check.is_none()
                        && matches!(observation.dut.outcome, super::super::observation::ObservedSideOutcome::Retired)
                        && matches!(
                            observation.reference.outcome,
                            super::super::observation::ObservedSideOutcome::Retired
                        )
                    {
                        // 香山内建 Difftest 已与 NEMU 逐步比对全部 GPR/FPR/CSR/PC；
                        // hardware_only 模式下双方均 Retired 且内建差分一致即判定 agree。
                        observation.agree = true;
                    }
                    observation.bucket = if observation.agree {
                        "agree"
                    } else if observation.status == RunStatus::Completed && matches!(bucket, "limit" | "assertion") {
                        "dut!=ref"
                    } else if observation.status != RunStatus::Completed && bucket == "assertion" {
                        "framework-abort"
                    } else if bucket == "agree" {
                        "three-way-mismatch"
                    } else {
                        bucket
                    }
                    .into();
                    if !observation.agree && observation.status == RunStatus::Completed {
                        observe::describe_walk(case, &mut observation);
                    }
                    observation
                } else {
                    failure(bucket, bucket, RunStatus::InfraError(bucket.into()))
                };
                observation.evidence.extend(
                    classified
                        .as_object()
                        .unwrap()
                        .iter()
                        .filter(|(key, _)| !matches!(key.as_str(), "agree" | "bucket"))
                        .map(|(key, value)| (key.clone(), value.clone())),
                );
                observation
            };
            observation.evidence.extend(evidence);
            Ok(observation)
        };
        let observation = run().unwrap_or_else(|reason| {
            let mut observation = failure("worker-error", &reason, RunStatus::InfraError(reason.clone()));
            observation.evidence.extend([("phase".into(), json!("execute")), ("reason".into(), json!(reason))]);
            observation
        });
        ExecutionResult {
            coverage_file,
            perf_counters,
            dut_cpu_secs,
            dut_wall_secs,
            ..ExecutionResult::new(request.submit_index, observation)
        }
    }
}

mod classify {
    use regex::Regex;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    pub(in crate::isarch::fuzz) fn requires_observation(result: &Value) -> bool {
        matches!(result["bucket"].as_str().unwrap(), "agree" | "dut!=expected" | "dut!=ref" | "limit" | "assertion")
    }

    pub(in crate::isarch::fuzz) fn classify_log(
        log: &str,
        returncode: Option<i64>,
        symbols: &BTreeMap<String, u64>,
        elf_sha256: Option<&str>,
        expected_elf_sha256: Option<&str>,
    ) -> Value {
        static ANSI: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"\x1b\[[0-9;]*m").unwrap());
        static L2: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"L2TLB resp test[^\n]*failed").unwrap());
        static HITS: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"HIT (?:GOOD|BAD) TRAP").unwrap());
        static TRAP: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"HIT (?:GOOD|BAD) TRAP at pc\s*=\s*(0x[0-9a-fA-F]+)").unwrap());
        static LIMIT: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"EXCEEDING (?:CYCLE|INSTR|CYCLE/INSTR) LIMIT").unwrap());
        static ASSERTION_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| {
            Regex::new(
                r"(?m)^[ \t]*(?:\[[0-9]+\][ \t]+)?(?:%Error(?:-[A-Z][A-Z0-9_]*)?:[^\r\n]*Assertion failed[^\r\n]*|Assertion failed(?::| in )[^\r\n]+)",
            )
            .unwrap()
        });
        let text = ANSI.replace_all(log, "");
        let l2 = L2.is_match(&text);
        let hit_count = HITS.find_iter(&text).count();
        let good = text.contains("HIT GOOD TRAP");
        let bad = text.contains("HIT BAD TRAP");
        let pc = TRAP.captures(&text).map(|capture| u64::from_str_radix(&capture[1][2..], 16).unwrap());
        let names: Vec<_> =
            symbols.iter().filter(|(_, address)| Some(**address) == pc).map(|(name, _)| name.as_str()).collect();
        let symbol = if names.len() == 1 { Some(names[0]) } else { None };
        let reason = symbol
            .and_then(|name| name.strip_prefix("fail_"))
            .and_then(|name| name.strip_suffix("_trap"))
            .filter(|name| !name.is_empty());
        let false_good = good && reason.is_some();
        let hash_matches = elf_sha256.is_some() && elf_sha256 == expected_elf_sha256;
        let limit = LIMIT.is_match(&text);
        let assertion_detail = ASSERTION_RE.find(&text).map(|m| m.as_str().trim().to_string());
        let assertion = assertion_detail.is_some();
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
            && !assertion
            && !limit;
        let bucket = if returncode.is_none() {
            "timeout"
        } else if !hash_matches {
            "other-failure"
        } else if limit {
            "limit"
        } else if l2 {
            "framework-abort"
        } else if assertion {
            "assertion"
        } else if abort {
            "dut!=ref"
        } else if hit_count == 1 && reason.is_some() {
            "dut!=expected"
        } else if agree {
            "agree"
        } else {
            "other-failure"
        };
        json!({"agree":agree,"bucket":bucket,"good_trap":good,"bad_trap":bad,
            "abort":abort,"assertion":assertion,"assertion_detail":assertion_detail,"trap_pc":pc,"trap_symbol":symbol,"bad_pc":if bad {pc} else {None},
            "bad_symbol":if bad {symbol} else {None},"false_good":false_good,"l2tlb_failed":l2,
            "reason":reason,"hit_count":hit_count,"elf_hash_matches":hash_matches,"limit":limit})
    }
}

mod host {
    use super::{cancelled_requested, run_command, ProcessOutcome};
    use super::{io, BuiltArtifact as Built, EmuHost, HostSettings};
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, VecDeque},
        io::{BufRead, BufReader, Read, Write},
        os::unix::process::{CommandExt, ExitStatusExt},
        path::{Path, PathBuf},
        process::{Child, ChildStdin, Command, ExitStatus, Stdio},
        sync::{
            atomic::{AtomicBool, Ordering},
            mpsc, Mutex,
        },
        time::{Duration, Instant},
    };

    const FORK_LINE_LIMIT: usize = 4096;
    const DIAGNOSTIC_TAIL_LINES: usize = 64;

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

    enum StreamLine {
        Stdout(String),
        Stderr(String),
        IoErr(String),
    }

    enum WaitOutcome<T> {
        Matched(T),
        Interrupted(ProcessOutcome),
    }

    enum ServerEvent {
        Ready(ForkServer),
        Outcome(ProcessOutcome, Vec<String>),
    }

    struct ForkServer {
        child: Child,
        reaped: bool,
        stdin: Option<ChildStdin>,
        rx: mpsc::Receiver<StreamLine>,
        reader_threads: [Option<std::thread::JoinHandle<()>>; 2],
        command: Vec<String>,
    }

    impl ForkServer {
        fn is_alive(&mut self) -> bool {
            if self.reaped {
                return false;
            }
            match self.child.try_wait() {
                Ok(None) => true,
                Ok(Some(_)) => {
                    self.reaped = true;
                    false
                }
                Err(_) => false,
            }
        }

        fn wait_for_protocol<T>(
            &mut self,
            stop: &AtomicBool,
            timeout: Duration,
            phase_err: &str,
            mut on_stdout: impl FnMut(&str) -> Result<Option<T>, String>,
        ) -> Result<WaitOutcome<T>, String> {
            let started = Instant::now();
            let mut tail = VecDeque::with_capacity(DIAGNOSTIC_TAIL_LINES);
            loop {
                let cancelled = stop.load(Ordering::SeqCst) || cancelled_requested();
                let timed_out = !cancelled && started.elapsed() > timeout;
                if cancelled || timed_out {
                    return Ok(WaitOutcome::Interrupted(ProcessOutcome {
                        status: Some(-i64::from(libc::SIGKILL)),
                        cancelled,
                        timed_out,
                        cpu_secs: None,
                    }));
                }
                match self.rx.recv_timeout(Duration::from_millis(20)) {
                    Ok(StreamLine::Stdout(line)) => {
                        if let Some(matched) = on_stdout(&line)? {
                            return Ok(WaitOutcome::Matched(matched));
                        }
                        push_tail(&mut tail, line);
                    }
                    Ok(StreamLine::Stderr(line)) => push_tail(&mut tail, line),
                    Ok(StreamLine::IoErr(err)) => return Err(format!("读取 {phase_err} 输出失败：{err}")),
                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        let status = self.child.wait().map_err(|e| e.to_string())?;
                        self.reaped = true;
                        return Err(format!("{phase_err}（{status}）：\n{}", tail.make_contiguous().join("")));
                    }
                }
            }
        }

        fn spawn(
            config: &HostSettings,
            paths: &Executables,
            observer: &Path,
            init_elf: &Path,
            directory: &Path,
            stop: &AtomicBool,
        ) -> Result<ServerEvent, String> {
            let arguments = vec![
                "-i".to_owned(),
                init_elf.display().to_string(),
                "--diff".into(),
                observer.display().to_string(),
                "-C".into(),
                config.max_cycles.to_string(),
            ];
            let mut recorded = vec![paths.emu_path.display().to_string()];
            recorded.extend(arguments.iter().cloned());

            let mut command = Command::new(&paths.emu_path);
            command
                .args(&arguments)
                .current_dir(directory)
                .env("EMU_FORK_SERVER", "1")
                .env("XIANGSHAN_DIFF_SO", &paths.nemu_path)
                .env("ISLA_NEMU_TIMEOUT_SECS", config.timeout.to_string())
                .env("ISLA_NEMU_MAX_STEPS", config.max_cycles.to_string())
                .env("PAYLOAD_PC", "0x0")
                .env("EXIT_LOW", "0x0")
                .env("EXIT_HIGH", "0x0")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .process_group(0);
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
            let mut child = command.spawn().map_err(|e| format!("启动 emu-fork 失败：{e}"))?;
            let stdin = child.stdin.take().expect("piped stdin");
            let stdout = child.stdout.take().expect("piped stdout");
            let stderr = child.stderr.take().expect("piped stderr");

            let (tx, rx) = mpsc::channel();
            let spawn_reader = |stream: Box<dyn Read + Send>, is_stdout: bool, sender: mpsc::Sender<StreamLine>| {
                std::thread::spawn(move || {
                    let mut reader = BufReader::new(stream);
                    let mut buf = Vec::new();
                    loop {
                        buf.clear();
                        match reader.read_until(b'\n', &mut buf) {
                            Ok(0) => break,
                            Ok(_) => {
                                let text = String::from_utf8_lossy(&buf).into_owned();
                                let line = if is_stdout { StreamLine::Stdout(text) } else { StreamLine::Stderr(text) };
                                if sender.send(line).is_err() {
                                    break;
                                }
                            }
                            Err(err) => {
                                let _ = sender.send(StreamLine::IoErr(err.to_string()));
                                break;
                            }
                        }
                    }
                })
            };
            let out_handle = spawn_reader(Box::new(stdout), true, tx.clone());
            let err_handle = spawn_reader(Box::new(stderr), false, tx);

            let mut server = Self {
                child,
                reaped: false,
                stdin: Some(stdin),
                rx,
                reader_threads: [Some(out_handle), Some(err_handle)],
                command: recorded,
            };

            match server.wait_for_protocol(
                stop,
                Duration::from_secs(config.timeout),
                "emu-fork 启动期提前退出",
                |line| Ok(is_fork_ready_line(line).then_some(())),
            )? {
                WaitOutcome::Matched(()) => Ok(ServerEvent::Ready(server)),
                WaitOutcome::Interrupted(outcome) => {
                    let cmd = server.command.clone();
                    Ok(ServerEvent::Outcome(outcome, cmd))
                }
            }
        }
    }

    impl Drop for ForkServer {
        fn drop(&mut self) {
            drop(self.stdin.take());
            if !self.reaped {
                let pid = self.child.id() as i32;
                unsafe {
                    libc::kill(-pid, libc::SIGKILL);
                    libc::kill(pid, libc::SIGKILL);
                }
                let _ = self.child.wait();
                self.reaped = true;
            }
            for handle in self.reader_threads.iter_mut().filter_map(Option::take) {
                let _ = handle.join();
            }
        }
    }

    #[derive(Default)]
    pub(super) struct ForkServerPool {
        idle: Mutex<Vec<ForkServer>>,
    }

    impl ForkServerPool {
        fn acquire_idle(&self) -> Option<ForkServer> {
            let mut guard = self.idle.lock().unwrap();
            while let Some(mut server) = guard.pop() {
                if server.is_alive() {
                    return Some(server);
                }
            }
            None
        }

        fn release_idle(&self, server: ForkServer) {
            self.idle.lock().unwrap().push(server);
        }

        fn run_case(
            &self,
            config: &HostSettings,
            built: &Built,
            paths: &Executables,
            observer: &Path,
            directory: &Path,
            stop: &AtomicBool,
        ) -> Result<(ProcessOutcome, Value), String> {
            if stop.load(Ordering::SeqCst) || cancelled_requested() {
                return Ok((
                    ProcessOutcome { status: None, cancelled: true, timed_out: false, cpu_secs: None },
                    json!([]),
                ));
            }
            let request = format_fork_request(&built.elf, directory, &built.symbols)?;
            let mut server = match self.acquire_idle() {
                Some(server) => server,
                None => match ForkServer::spawn(config, paths, observer, &built.elf, directory, stop)? {
                    ServerEvent::Ready(server) => server,
                    ServerEvent::Outcome(outcome, cmd) => return Ok((outcome, json!(cmd))),
                },
            };
            let command = json!(server.command);
            {
                let stdin = server.stdin.as_mut().expect("ForkServer stdin 不可为空");
                stdin
                    .write_all(request.as_bytes())
                    .and_then(|_| stdin.flush())
                    .map_err(|e| format!("向 emu-fork 发送请求失败：{e}"))?;
            }
            match server.wait_for_protocol(
                stop,
                Duration::from_secs(config.timeout),
                "emu-fork 进程提前退出，未返回 FORK_CHILD_EXIT",
                |line| {
                    Ok(parse_fork_child_exit(line)?
                        .map(|(_, raw_status, cpu_secs)| fork_exit_to_outcome(raw_status, cpu_secs)))
                },
            )? {
                WaitOutcome::Matched(outcome) => {
                    self.release_idle(server);
                    Ok((outcome, command))
                }
                WaitOutcome::Interrupted(outcome) => Ok((outcome, command)),
            }
        }
    }

    fn push_tail(tail: &mut VecDeque<String>, line: String) {
        if tail.len() == DIAGNOSTIC_TAIL_LINES {
            tail.pop_front();
        }
        tail.push_back(line);
    }

    pub(super) fn format_fork_request(
        image: &Path,
        workdir: &Path,
        symbols: &BTreeMap<String, u64>,
    ) -> Result<String, String> {
        let image = image.to_str().ok_or("ELF 路径非有效 UTF-8")?;
        let workdir = workdir.to_str().ok_or("工作目录路径非有效 UTF-8")?;
        if image.contains(['|', '\n', '\r']) || workdir.contains(['|', '\n', '\r']) {
            return Err("emu-fork 路径不能包含 '|' 或换行符".into());
        }
        let payload_pc = symbols.get("payload_ins").copied().ok_or("ELF 缺少符号 payload_ins")?;
        let exit_low = symbols.get("good_trap_ins").copied().ok_or("ELF 缺少符号 good_trap_ins")?;
        let exit_end = symbols.get("exit_end").copied().ok_or("ELF 缺少符号 exit_end")?;
        let exit_high = exit_end.checked_sub(1).ok_or("ELF 符号 exit_end 不能为 0")?;
        let line = format!("{image}|{workdir}|{payload_pc:#x}|{exit_low:#x}|{exit_high:#x}\n");
        if line.len() >= FORK_LINE_LIMIT {
            return Err(format!("emu-fork 请求行长度 {} 超出 {FORK_LINE_LIMIT} 字节上限", line.len()));
        }
        Ok(line)
    }

    fn is_fork_ready_line(line: &str) -> bool {
        let trimmed = line.trim_end_matches(['\r', '\n']);
        trimmed == "FORK_READY" || trimmed.starts_with("FORK_READY ")
    }

    pub(super) fn parse_fork_child_exit(line: &str) -> Result<Option<(i32, i32, Option<f64>)>, String> {
        let trimmed = line.trim_end_matches(['\r', '\n']);
        let Some(rest) = trimmed.strip_prefix("FORK_CHILD_EXIT") else {
            return Ok(None);
        };
        if !rest.starts_with(' ') {
            return Err(format!("FORK_CHILD_EXIT 格式无效：{trimmed}"));
        }
        let mut pid = None;
        let mut status = None;
        let mut cpu_secs = None;
        for token in rest.split_whitespace() {
            if let Some(val) = token.strip_prefix("pid=") {
                let parsed = val.parse::<i32>().map_err(|_| format!("FORK_CHILD_EXIT pid 无效：{trimmed}"))?;
                if pid.replace(parsed).is_some() {
                    return Err(format!("FORK_CHILD_EXIT 重复 pid：{trimmed}"));
                }
            } else if let Some(val) = token.strip_prefix("status=") {
                let parsed = val.parse::<i32>().map_err(|_| format!("FORK_CHILD_EXIT status 无效：{trimmed}"))?;
                if status.replace(parsed).is_some() {
                    return Err(format!("FORK_CHILD_EXIT 重复 status：{trimmed}"));
                }
            } else if let Some(val) = token.strip_prefix("cpu_us=") {
                let parsed = val.parse::<u64>().map_err(|_| format!("FORK_CHILD_EXIT cpu_us 无效：{trimmed}"))?;
                if cpu_secs.replace(parsed as f64 / 1_000_000.0).is_some() {
                    return Err(format!("FORK_CHILD_EXIT 重复 cpu_us：{trimmed}"));
                }
            }
        }
        match (pid, status) {
            (Some(p), Some(s)) if p > 0 => Ok(Some((p, s, cpu_secs))),
            _ => Err(format!("FORK_CHILD_EXIT 缺少有效 pid/status：{trimmed}")),
        }
    }

    pub(super) fn fork_exit_to_outcome(raw_status: i32, cpu_secs: Option<f64>) -> ProcessOutcome {
        let exit_status = ExitStatus::from_raw(raw_status);
        ProcessOutcome {
            status: Some(ProcessOutcome::signed_status(exit_status)),
            cancelled: false,
            timed_out: false,
            cpu_secs,
        }
    }

    pub(in crate::isarch::fuzz) fn local_executables(files: &Value) -> Result<Executables, String> {
        let resolve = |name: &str| {
            let path = files[name].as_str().unwrap_or_else(|| panic!("工具清单缺少 {name}"));
            std::fs::canonicalize(path).map_err(|error| format!("无法定位 {name}（{path}）：{error}"))
        };
        Ok(Executables { emu_path: resolve("emu")?, nemu_path: resolve("nemu")? })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn run(
        host: &EmuHost,
        config: &HostSettings,
        fork_pool: &ForkServerPool,
        built: &Built,
        files: &Value,
        directory: &Path,
        stop: &AtomicBool,
        coverage: Option<&Path>,
    ) -> Result<Probe, String> {
        let started = Instant::now();
        let observer = directory.join("observer.so");
        let observer_src = if config.observer.is_absolute() {
            config.observer.clone()
        } else {
            std::fs::canonicalize(&config.observer).map_err(|e| e.to_string())?
        };
        std::os::unix::fs::symlink(&observer_src, &observer).map_err(|e| e.to_string())?;
        match host {
            EmuHost::Local => {
                let log = std::fs::File::create(directory.join("difftest.log")).map_err(|e| e.to_string())?;
                let paths = local_executables(files)?;
                std::os::unix::fs::symlink(&paths.nemu_path, directory.join("riscv64-nemu-interpreter-so"))
                    .map_err(|e| e.to_string())?;
                if config.fork_server {
                    assert!(coverage.is_none(), "EMU_FORK_SERVER 模式尚未支持逐用例 Verilator 覆盖采集");
                    drop(log);
                    let (outcome, command) = fork_pool.run_case(config, built, &paths, &observer, directory, stop)?;
                    let paths = outcome.status.is_some().then_some(paths);
                    return Ok(Probe {
                        outcome,
                        command,
                        elapsed: started.elapsed().as_secs_f64(),
                        paths,
                        collection_error: None,
                    });
                }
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
                    .env("EXIT_HIGH", format!("{:#x}", built.symbols["exit_end"] - 1))
                    .stdin(Stdio::null())
                    .stdout(log.try_clone().unwrap())
                    .stderr(log);
                if let Some(path) = coverage {
                    command.env("XIANGSHAN_COVERAGE_FILE", path);
                    command.env("ISLA_COVERAGE_FILE", path);
                } else {
                    command.env_remove("XIANGSHAN_COVERAGE_FILE");
                    command.env_remove("ISLA_COVERAGE_FILE");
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
                        "PAYLOAD_PC":format!("{:#x}",built.symbols["payload_ins"]),"EXIT_LOW":format!("{:#x}",built.symbols["good_trap_ins"]),"EXIT_HIGH":format!("{:#x}",built.symbols["exit_end"] - 1)}}),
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
                    outcome: ProcessOutcome {
                        status: None,
                        cancelled: cancelled && !deadline,
                        timed_out,
                        cpu_secs: None,
                    },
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

pub(super) mod observe {
    use super::riscv::{FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE};
    use super::{DifftestObservation, GeneratedCase, RunStatus, SideObservation};
    use crate::isarch::fuzz::platform::observation::{MismatchCategory, ObservedSideOutcome, SideStatus};
    use crate::isarch::isa::{
        riscv::{
            sample::{effective_data_privilege, leaf_physical_address, pte_ppn},
            RiscvPte,
        },
        Privilege,
    };
    use regex::Regex;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    const LEAF_PPN_PRIORITY: &str = "leaf_ppn_access_fault_before_permission";
    const FAULT_PRIORITY_RULE: &str = "misaligned_access_fault_priority";
    const CONSERVATIVE_FS_DIRTY_RULE: &str = "conservative_fs_dirty";

    pub(super) fn predicates() -> Vec<super::MismatchPredicate> {
        let known: Vec<Value> =
            serde_json::from_str(include_str!("../../../../../configs/rules/xiangshan-known-bugs.json"))
                .expect("香山规则表损坏");
        let leaf = known.into_iter().find(|rule| rule["predicate"] == LEAF_PPN_PRIORITY).expect("缺少叶 PPN 规则");
        vec![
            super::MismatchPredicate {
                category: MismatchCategory::AllowedMismatch,
                definition: json!({"rule":FAULT_PRIORITY_RULE,"rule_id":"R-DIFF-001","classification":"suspected-fault-priority",
                    "reason":"疑似两侧对同一非对齐访存使用不同的异常优先级"}),
                matches: |case, observation| observation.synchronous_causes_only() && fault_priority(case, observation),
                enabled_by_default: true,
            },
            super::MismatchPredicate {
                category: MismatchCategory::AllowedMismatch,
                definition: json!({"rule":CONSERVATIVE_FS_DIRTY_RULE,"predicate":CONSERVATIVE_FS_DIRTY_RULE,"rule_id":"R-DIFF-002","classification":"allowed-implementation-freedom",
                    "reason":"RISC-V 特权规范允许硬件与 NEMU 保守地将 mstatus.FS 从 Clean 置为 Dirty（SD 同步置 1），即使本条浮点指令未改变 fflags"}),
                matches: |case, observation| conservative_fs_dirty(case, observation),
                enabled_by_default: false,
            },
            super::MismatchPredicate {
                category: MismatchCategory::KnownBug,
                definition: leaf,
                matches: |case, observation| {
                    observation.synchronous_causes_only() && leaf_ppn_access_fault_before_permission(case, observation)
                },
                enabled_by_default: false,
            },
        ]
    }

    fn conservative_fs_dirty(case: &GeneratedCase, observation: &DifftestObservation) -> bool {
        const FS_MASK: u64 = 0b11 << 13;
        const FS_CLEAN: u64 = 0b10 << 13;
        const FS_DIRTY: u64 = 0b11 << 13;
        const SD_BIT: u64 = 1u64 << 63;

        let crate::isarch::isa::ExpectedOutcome::Retired { post_privilege, checks, .. } = &case.expected else {
            return false;
        };
        if !matches!(observation.dut.outcome, ObservedSideOutcome::Retired)
            || !matches!(observation.reference.outcome, ObservedSideOutcome::Retired)
            || observation.dut.failed_check.as_deref() != Some("csr")
            || checks.written_registers.contains("mstatus")
        {
            return false;
        }
        let sys = case.riscv();
        let pre_status = sys.status;
        if (pre_status & FS_MASK) != FS_CLEAN || (pre_status & SD_BIT) != 0 {
            return false;
        }
        if sys.privilege != Privilege::Machine
            && crate::isarch::isa::riscv::replay::proxy_allowed(case)
            && *post_privilege == sys.privilege
        {
            return false;
        }
        // S/U 态浮点指令走 mret 入口并以 s_return: ecall 陷入 trap_handler 取证，
        // trap_handler 中的 ECFG3_REF/NEMU 观测点已带有 ecall（MPP/MPIE/MIE/MDT）与清零 MPRV 的效果。
        let expected_dirty = if sys.privilege != Privilege::Machine {
            let Ok(installed) = crate::isarch::isa::riscv::replay::entry_status(sys, sys.privilege) else {
                return false;
            };
            super::riscv::mstatus_after_ecall(
                super::riscv::mstatus_after_mret(installed) | FS_DIRTY | SD_BIT,
                *post_privilege,
                sys.replay.m_trap_mstatus_set_mask,
            )
        } else if (pre_status & super::riscv::MPRV) != 0
            || *post_privilege != Privilege::Machine
            || super::riscv::branch_target(case).is_some()
        {
            super::riscv::mstatus_after_ecall(
                pre_status | FS_DIRTY | SD_BIT,
                *post_privilege,
                sys.replay.m_trap_mstatus_set_mask,
            ) & !super::riscv::MPRV
        } else {
            pre_status | FS_DIRTY | SD_BIT
        };
        let dut_status = observation.dut.evidence.get("registers").and_then(|r| r["mstatus"].as_u64());
        if dut_status != Some(expected_dirty) {
            return false;
        }
        let ref_status = observation.reference.evidence.get("registers").and_then(|r| r["mstatus"].as_u64());
        match ref_status {
            Some(status) => status == expected_dirty,
            None => true,
        }
    }

    fn leaf_ppn_access_fault_before_permission(case: &GeneratedCase, observation: &DifftestObservation) -> bool {
        let sys = case.riscv();
        let (Some(access), Some(paging)) = (sys.scalar_access, &sys.replay.paging) else { return false };
        let (af, pf) = if access.store { (7, 15) } else { (5, 13) };
        if observation.isla_consistent_side != SideStatus::Ref
            || observation.dut_cause != Some(af)
            || observation.ref_cause != Some(pf)
            || case.expected.trap_cause() != Some(pf)
        {
            return false;
        }
        let status = sys.status;
        let privilege = effective_data_privilege(sys.privilege, status);
        for (index, (address, level)) in sys.pte_addresses.iter().zip(&sys.pte_levels).enumerate() {
            let pte = RiscvPte { bits: case.memory_writes.iter().find(|word| word.address == *address).unwrap().value };
            let (invalid, nonleaf) = paging.pte_kind(&pte, *level, sys.menvcfg);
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
            if index + 1 != sys.pte_addresses.len() {
                continue;
            }
            let user = pte.bits & (1 << 4) != 0;
            let privilege_failure = (privilege == Privilege::User && !user)
                || (privilege == Privilege::Supervisor && user && status & (1 << 18) == 0);
            let permission = if access.store {
                pte.has_write()
            } else {
                pte.has_read() || (pte.has_execute() && status & (1 << 19) != 0)
            };
            // 只接受访问权限或软件 A/D 引起的 PF。
            let hardware_ad = paging.svadu && sys.menvcfg & (1 << 61) != 0;
            let ad_failure = !hardware_ad && (pte.bits & (1 << 6) == 0 || (access.store && pte.bits & (1 << 7) == 0));
            return (privilege_failure || !permission || ad_failure) && ppn >= 1 << sys.replay.harness.leaf_ppn_bits();
        }
        false
    }

    pub(super) fn describe_walk(case: &GeneratedCase, observation: &mut DifftestObservation) {
        let verdict = &mut observation.mismatch;
        verdict.group_key["known_rule"] = Value::Null;
        if let Some((address, level, va)) = case
            .riscv()
            .pte_addresses
            .last()
            .zip(case.riscv().pte_levels.last())
            .zip(case.riscv().scalar_access.map(|access| access.va))
            .map(|((address, level), va)| (address, level, va))
        {
            let sys = case.riscv();
            let pte = RiscvPte {
                bits: case
                    .memory_writes
                    .iter()
                    .find(|word| word.address == *address)
                    .expect("实际 PTE 不在初始化表")
                    .value,
            };
            let va = match &case.expected {
                crate::isarch::isa::ExpectedOutcome::SyncTrap { tval: Some(va), .. } => *va,
                _ => va,
            };
            let region = match leaf_physical_address(&pte, va, *level).and_then(|address| sys.replay.region(address, 1))
            {
                Some(region) if region.is_ram() => "ram",
                Some(region)
                    if region.attributes.readable || region.attributes.writable || region.attributes.executable =>
                {
                    "device"
                }
                Some(_) => "hole",
                None => "hole",
            };
            verdict.group_key["page_walk"] = json!({"leaf_level":level,
        "leaf_rsw60t59b_nonzero":pte.bits & (3 << 59) != 0,"leaf_pa_region":region});
        }
    }

    fn fault_priority(case: &GeneratedCase, observation: &DifftestObservation) -> bool {
        let Some(access) = case.riscv().scalar_access else { return false };
        let (misaligned, access_fault) = if access.store { (6, 7) } else { (4, 5) };
        access.va % access.width != 0
            && matches!(observation.isla_consistent_side, SideStatus::Dut | SideStatus::Ref)
            && matches!(case.expected.trap_cause(), Some(cause) if cause == misaligned || cause == access_fault)
            && matches!((observation.dut_cause, observation.ref_cause), (Some(dut), Some(reference))
                if (dut, reference) == (misaligned, access_fault) || (dut, reference) == (access_fault, misaligned))
    }

    fn trap(cause: u64, tval: Option<u64>, status: Option<u64>) -> ObservedSideOutcome {
        if cause >> 63 != 0 {
            return ObservedSideOutcome::Interrupt { cause: cause & !(1 << 63) };
        }
        let source_priv = status.and_then(|status| match (status >> 11) & 3 {
            0 => Some(Privilege::User),
            1 => Some(Privilege::Supervisor),
            3 => Some(Privilege::Machine),
            _ => None,
        });
        ObservedSideOutcome::SyncTrap { cause, tval, trap_priv: Some(Privilege::Machine), source_priv }
    }

    fn payload_trap_mepc_matches(case: &GeneratedCase, payload: u64, mepc: Option<u64>) -> bool {
        let Some(mepc) = mepc else {
            return false;
        };
        if case.chained_suffix.is_empty() {
            mepc == payload
        } else if matches!(case.expected, crate::isarch::isa::ExpectedOutcome::SyncTrap { .. }) {
            mepc == case.last_instruction_pc(payload)
        } else {
            case.instructions_with_pc(payload).any(|(insn_pc, _)| insn_pc == mepc)
        }
    }

    fn exit_side(name: &str, symbol: &str, record: &Value, payload: u64, case: &GeneratedCase) -> SideObservation {
        if matches!(symbol, "fail_init_trap" | "fail_observation_trap" | "fail_unknown_trap") {
            return SideObservation::unobserved(name, "execute", symbol);
        }
        let outcome = match record["outcome"].as_u64() {
            Some(RETIRED) => ObservedSideOutcome::Retired,
            Some(code @ TRAP_BASE..INTERRUPT_BASE)
                if payload_trap_mepc_matches(case, payload, record["mepc"].as_u64())
                    && record["mcause"] == code - TRAP_BASE =>
            {
                trap(code - TRAP_BASE, record["mtval"].as_u64(), record["mstatus"].as_u64())
            }
            Some(code @ INTERRUPT_BASE..256)
                if payload_trap_mepc_matches(case, payload, record["mepc"].as_u64())
                    && record["mcause"] == ((1u64 << 63) | (code - INTERRUPT_BASE)) =>
            {
                ObservedSideOutcome::Interrupt { cause: code - INTERRUPT_BASE }
            }
            _ => return SideObservation::unobserved(name, "execute", symbol),
        };
        let mut side = SideObservation::new(name, outcome);
        side.failed_check = symbol.strip_prefix("fail_").and_then(|name| name.strip_suffix("_trap")).map(str::to_owned);
        side.evidence.insert("exit_symbol".into(), json!(symbol));
        side.evidence.insert("registers".into(), record.clone());
        side
    }

    pub(super) fn status(dut: &SideObservation, reference: &SideObservation) -> RunStatus {
        if dut.outcome.observed() && reference.outcome.observed() {
            RunStatus::Completed
        } else {
            RunStatus::InfraError("缺少载荷结局证据".into())
        }
    }

    pub(super) fn sides(
        dut_name: &str,
        reference_name: &str,
        symbols: &BTreeMap<String, u64>,
        case: &GeneratedCase,
        classified: &Value,
        trace: &[Value],
        log: &str,
    ) -> (SideObservation, SideObservation) {
        let payload = symbols["payload_ins"];
        let parse_hex = |digits: &str| u64::from_str_radix(digits, 16).unwrap();
        static REGS: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| {
            Regex::new(r"ECFG3_REF pc=0x([0-9a-f]+) mcause=(\d+) mtval=0x([0-9a-f]+) mepc=0x([0-9a-f]+) x2=0x[0-9a-f]+ outcome=(\d+) mstatus=0x([0-9a-f]+)").unwrap()
        });
        static ANSI: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"\x1b\[[0-9;]*m").unwrap());
        static MISMATCHES: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| {
            Regex::new(
                r"(?m)^[ \t]*mcause different at pc = 0x([0-9a-f]+), right = 0x([0-9a-f]+), wrong = 0x([0-9a-f]+)[ \t]*\r?$",
            )
            .unwrap()
        });
        static EXCEPTIONS: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| {
            Regex::new(
                r"(?m)^[ \t]*\[\d+\] exception pc ([0-9a-f]+) inst ([0-9a-f]+) cause ([0-9a-f]+)[ \t]+<--[ \t]*\r?$",
            )
            .unwrap()
        });
        static ABORTS: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"(?m)^Core 0: ABORT at pc = 0x([0-9a-f]+)[ \t]*\r?$").unwrap());
        static CHILD_STATUS: std::sync::LazyLock<Regex> =
            std::sync::LazyLock::new(|| Regex::new(r"ECFG3_NATIVE child_status=(\d+)\b").unwrap());
        let mut dut = SideObservation::unobserved(dut_name, "execute", "缺少待测端载荷证据");
        if classified["limit"] == true {
            dut = SideObservation::new(dut_name, ObservedSideOutcome::Hang);
        } else if classified["assertion"] == true {
            let detail =
                classified["assertion_detail"].as_str().filter(|s| !s.is_empty()).unwrap_or("dut assertion failure");
            dut = SideObservation::new(dut_name, ObservedSideOutcome::AssertionCrash { reason: detail.into() });
        } else if classified["abort"] == true {
            let log = ANSI.replace_all(log, "");
            let mut mismatches = MISMATCHES.captures_iter(&log);
            let mut exceptions = EXCEPTIONS.captures_iter(&log);
            let mut aborts = ABORTS.captures_iter(&log);
            if let (Some(mismatch), Some(exception), Some(abort)) =
                (mismatches.next(), exceptions.next(), aborts.next())
            {
                let cause = parse_hex(&mismatch[3]);
                let exception_pc = parse_hex(&exception[1]);
                let exception_inst = parse_hex(&exception[2]);
                let matched_insn = case.instructions_with_pc(payload).any(|(insn_pc, insn_bytes)| {
                    let mut encoding = [0; 4];
                    encoding[..insn_bytes.len()].copy_from_slice(insn_bytes);
                    insn_pc == exception_pc && u64::from(u32::from_le_bytes(encoding)) == exception_inst
                });
                // 差分器的 PC 可以指向旧提交，提交追踪中的异常行才标记 DUT 被测指令的边界。
                if mismatches.next().is_none()
                    && exceptions.next().is_none()
                    && aborts.next().is_none()
                    && exception.get(0).unwrap().end() < mismatch.get(0).unwrap().start()
                    && mismatch.get(0).unwrap().end() < abort.get(0).unwrap().start()
                    && matched_insn
                    && parse_hex(&exception[3]) == cause
                    && parse_hex(&mismatch[2]) != cause
                    && parse_hex(&mismatch[1]) == parse_hex(&abort[1])
                {
                    dut = SideObservation::new(dut_name, trap(cause, None, None));
                    dut.evidence.insert("difftest_pc".into(), json!(parse_hex(&mismatch[1])));
                    dut.evidence.insert("exception_pc".into(), json!(exception_pc));
                }
            }
        } else if let Some(symbol) = classified["trap_symbol"].as_str() {
            // emu 可在最后一批同步之后报告 XSTrap。只采纳测试桩取证开始到实际出口之间的同步状态。
            if let Some(row) = REGS
                .captures_iter(log)
                .filter(|row| (symbols["capture_retired"]..=symbols[symbol]).contains(&parse_hex(&row[1])))
                .last()
            {
                let record = json!({"pc":parse_hex(&row[1]),"mcause":row[2].parse::<u64>().unwrap(),
                    "mtval":parse_hex(&row[3]),"mepc":parse_hex(&row[4]),"outcome":row[5].parse::<u64>().unwrap(),
                    "mstatus":parse_hex(&row[6])});
                dut = exit_side(dut_name, symbol, &record, payload, case);
            }
        }
        let status = CHILD_STATUS.captures_iter(log).last().map(|row| row[1].parse::<i32>().unwrap());
        let starts: Vec<_> = trace.iter().filter(|entry| entry["event"] == "start").collect();
        let last = trace.last();
        let exit = last.and_then(|entry| entry["pc"].as_u64()).and_then(|pc| {
            std::iter::once("good_trap_ins".to_owned())
                .chain(FAILURES.iter().map(|(reason, _)| format!("fail_{reason}_trap")))
                .find(|name| symbols.get(name) == Some(&pc))
        });
        let mut reference = match (status, starts.as_slice(), last, exit) {
            (Some(0), [start], Some(last), Some(exit))
                if start["pc"] == payload && start["guided_exec"] == false && last["event"] == "step" =>
            {
                exit_side(reference_name, &exit, last, payload, case)
            }
            _ => SideObservation::unobserved(reference_name, "execute", "独立 NEMU 缺少经验证的出口"),
        };
        reference.evidence.insert("child_status".into(), json!(status));
        reference.evidence.insert("last_step".into(), json!(last));
        (dut, reference)
    }
}
