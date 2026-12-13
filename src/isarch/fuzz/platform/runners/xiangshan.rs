//! 香山测试程序、ELF 出口验证与模拟器差分执行。
use super::super::{observation::RunStatus, CliOverrides, DifftestObservation, PlatformConfig, SideObservation};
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
}

pub struct XiangShanRunner {
    host: EmuHost,
    settings: HostSettings,
    entry_mode: EntryMode,
    files: Value,
    mismatch_rules: observe::MismatchRules,
    dut_name: String,
    ref_name: String,
    verilator_coverage: bool,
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
            _ => return Err("香山 [platform.runner_config].entry_mode 必须为 mprv 或 s".into()),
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
        let settings = HostSettings { observer, max_cycles, timeout };
        let mut allowed = observe::allowed_rules();
        allowed.extend(config.rules.allowed_mismatches.iter().cloned());
        Ok(Self {
            host: overrides.host.clone().unwrap_or(EmuHost::Local),
            settings,
            entry_mode,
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
#[path = "xiangshan/tests.rs"]
mod regression;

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
        if self.verilator_coverage && matches!(self.host, EmuHost::Local) {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let harness = riscv::prepare(case, self.entry_mode, None, true)?;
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
        let linker = format!(
            "OUTPUT_ARCH(\"riscv\")
ENTRY(_start)
PHDRS {{
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
}}
SECTIONS {{
  .text.init {base:#x} : {{ KEEP(*(.text.init)) }} :text
  ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= {address:#x}, \"香山前导超出被测指令地址\")
  .text.payload {address:#x} : {{ KEEP(*(.text.payload)) }} :text
  .text.check ALIGN(4) : {{ *(.text.check) }} :text
  .rodata ALIGN(8) : {{ *(.rodata) }} :text
  .data.snapshot ALIGN(16) : {{ *(.data.snapshot) }} :data
  ASSERT(. <= {end:#x}, \"香山测试程序超出装载窗口\")
  /DISCARD/ : {{ *(.comment) *(.note*) *(.riscv.attributes) }}
}}
"
        );
        Ok(PreparedCase { assembly, linker, linker_name: "xiangshan.ld", gcc_flags: GCC_FLAGS })
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let target = riscv::landing_write(case, self.entry_mode).map_err(|error| error.to_string())?;
        let words = elf::verify(artifact, case, target, "fail_init", case.riscv().replay.harness.reserved[0])?;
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
        let actual = words
            .iter()
            .filter_map(|(&pc, &(word, width))| {
                (pc != case.riscv().pc && width == 4 && word & 0x7f == 0x6b).then_some(pc)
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
            let digest = || {
                std::fs::read(&built.elf)
                    .map(|bytes| {
                        let mut digest = Sha256::new();
                        digest.input(bytes);
                        format!("{:x}", digest.result())
                    })
                    .map_err(|error| error.to_string())
            };
            let expected_hash = digest()?;
            io::write_json(
                &directory.join("case.json"),
                &json!({"sample":sample,"expected":case.expected,"instruction_bytes":case.instruction_bytes,
                    "writes":case.memory_writes,"pte_addresses":case.riscv().pte_addresses,"symbols":built.symbols,"elf":built.elf,
                    "elf_sha256":expected_hash,"build_command":built.build_command,"host":self.host,"entry_mode":self.entry_mode}),
            );
            let coverage = (self.verilator_coverage
                && matches!(self.host, EmuHost::Local)
                && request.feedback.enabled("verilator_cov"))
            .then(|| directory.join("coverage.dat"));
            coverage_file.clone_from(&coverage);
            let probe =
                host::run(&self.host, &self.settings, built, &self.files, directory, stop, coverage.as_deref())?;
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
                let actual_hash = digest()?;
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
                    let (dut, reference) = observe::sides(
                        &self.dut_name,
                        &self.ref_name,
                        &built.symbols,
                        &case.instruction_bytes,
                        &classified,
                        &trace,
                        &log,
                    );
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
                    }
                    observation.bucket = if observation.agree {
                        "agree"
                    } else if bucket == "agree" {
                        "three-way-mismatch"
                    } else {
                        bucket
                    }
                    .into();
                    if !observation.agree && observation.status == RunStatus::Completed {
                        self.mismatch_rules.apply(case, &mut observation);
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
        ExecutionResult { submit_index: request.submit_index, observation, coverage_file, perf_counters }
    }
}

mod classify {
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
            "abort":abort,"trap_pc":pc,"trap_symbol":symbol,"bad_pc":if bad {pc} else {None},
            "bad_symbol":if bad {symbol} else {None},"false_good":false_good,"l2tlb_failed":l2,
            "reason":reason,"hit_count":hit_count,"elf_hash_matches":hash_matches,"limit":limit})
    }
}

mod host {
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

    pub(super) fn run(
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
                    .env("EXIT_HIGH", format!("{:#x}", built.symbols["exit_end"] - 1))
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

pub(super) mod observe {
    use super::riscv::{FAILURES, INTERRUPT_BASE, RETIRED, TRAP_BASE};
    use super::{DifftestObservation, GeneratedCase, RunStatus, SideObservation};
    use crate::isarch::fuzz::{
        options::KnownBugPolicy,
        platform::observation::{MismatchCategory, ObservedSideOutcome, SideStatus},
    };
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
    pub(in crate::isarch::fuzz) const FAULT_PRIORITY_RULE: &str = "misaligned_access_fault_priority";

    pub(super) fn allowed_rules() -> Vec<Value> {
        vec![json!({"rule":FAULT_PRIORITY_RULE,"rule_id":"R-DIFF-001","classification":"suspected-fault-priority",
            "reason":"疑似两侧对同一非对齐访存使用不同的异常优先级"})]
    }

    pub(in crate::isarch::fuzz) fn known_bug_rules() -> Vec<Value> {
        serde_json::from_str(include_str!("../../../../../configs/rules/xiangshan-known-bugs.json"))
            .expect("内置兼容规则表损坏")
    }

    fn mismatch_key(case: &GeneratedCase, observation: &DifftestObservation) -> Option<Value> {
        let access = case.riscv().scalar_access?;
        let ptes: Vec<_> = case
            .riscv()
            .pte_addresses
            .iter()
            .zip(&case.riscv().pte_levels)
            .map(|(address, level)| {
                let word =
                    case.memory_writes.iter().find(|word| word.address == *address).expect("实际 PTE 不在初始化表");
                json!({"level":level,"address":address,"value":format!("0x{:016x}",word.value)})
            })
            .collect();
        let mut key = json!({"ptes":ptes,"dut_cause":observation.dut_cause,"ref_cause":observation.ref_cause,
            "isla_consistent_side":observation.isla_consistent_side});
        if ptes.is_empty() {
            let mut bytes = [0; 4];
            bytes[..case.instruction_bytes.len()].copy_from_slice(&case.instruction_bytes);
            key["instruction"] = json!(format!("0x{:08x}", u32::from_le_bytes(bytes)));
            key["effective_address"] = json!(format!("0x{:016x}", access.va));
        }
        Some(key)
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
                    let exact_key = &item["key"];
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
                    assert!(entries.exact.insert(super::io::canonical_json(exact_key), rule).is_none());
                }
            }
        }
    }

    impl MismatchRules {
        pub(super) fn apply(&self, case: &GeneratedCase, observation: &mut DifftestObservation) {
            let synchronous = [&observation.dut, &observation.reference].into_iter().all(|side| {
                matches!(side.outcome, ObservedSideOutcome::SyncTrap { .. })
                    && side.failed_check.as_deref().is_none_or(|check| check == "cause")
            });
            let (allowed, known) = if synchronous {
                let key = mismatch_key(case, observation).as_ref().map(super::io::canonical_json);
                let allowed = self
                    .allowed
                    .rules
                    .get(FAULT_PRIORITY_RULE)
                    .filter(|_| fault_priority(case, observation))
                    .or_else(|| key.as_ref().and_then(|key| self.allowed.exact.get(key)));
                let known = self
                    .known_bugs
                    .rules
                    .get(LEAF_PPN_PRIORITY)
                    .filter(|_| leaf_ppn_access_fault_before_permission(case, observation))
                    .or_else(|| key.as_ref().and_then(|key| self.known_bugs.exact.get(key)));
                (allowed, known)
            } else {
                (None, None)
            };
            let verdict = &mut observation.mismatch;
            if let Some(rule) = allowed {
                verdict.category = MismatchCategory::AllowedMismatch;
                verdict.filtered = true;
                verdict.known_rule = rule.rule.clone();
                verdict.rule_id = rule.rule_id.clone();
                if let Some(classification) = &rule.classification {
                    verdict.details.insert("classification".into(), json!(classification));
                }
            } else if let Some(rule) = known {
                verdict.category = MismatchCategory::KnownBug;
                verdict.filtered = matches!(self.known_bug_policy, KnownBugPolicy::Filter);
                verdict.known_rule = rule.rule.clone();
                verdict.rule_id = rule.rule_id.clone();
                verdict.details.insert("policy".into(), json!(self.known_bug_policy));
            }
            if let Some(rule) = allowed.or(known) {
                verdict.details.insert("known_reason".into(), json!(rule.reason));
            }
            verdict.group_key["known_rule"] = json!(verdict.known_rule);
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
                let region = match leaf_physical_address(&pte, va, *level)
                    .and_then(|address| sys.replay.region(address, 1))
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

    fn exit_side(name: &str, symbol: &str, record: &Value, payload: u64) -> SideObservation {
        if matches!(symbol, "fail_init_trap" | "fail_observation_trap" | "fail_unknown_trap") {
            return SideObservation::unobserved(name, "execute", symbol);
        }
        let outcome = match record["outcome"].as_u64() {
            Some(RETIRED) => ObservedSideOutcome::Retired,
            Some(code @ TRAP_BASE..INTERRUPT_BASE)
                if record["mepc"] == payload && record["mcause"] == code - TRAP_BASE =>
            {
                trap(code - TRAP_BASE, record["mtval"].as_u64(), record["mstatus"].as_u64())
            }
            Some(code @ INTERRUPT_BASE..256)
                if record["mepc"] == payload && record["mcause"] == ((1u64 << 63) | (code - INTERRUPT_BASE)) =>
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
        instruction: &[u8],
        classified: &Value,
        trace: &[Value],
        log: &str,
    ) -> (SideObservation, SideObservation) {
        let payload = symbols["payload_ins"];
        let parse_hex = |digits: &str| u64::from_str_radix(digits, 16).unwrap();
        let regs = Regex::new(r"ECFG3_REF pc=0x([0-9a-f]+) mcause=(\d+) mtval=0x([0-9a-f]+) mepc=0x([0-9a-f]+) x2=0x[0-9a-f]+ outcome=(\d+) mstatus=0x([0-9a-f]+)").unwrap();
        let mut dut = SideObservation::unobserved(dut_name, "execute", "缺少待测端载荷证据");
        if classified["abort"] == true {
            let ansi = Regex::new(r"\x1b\[[0-9;]*m").unwrap();
            let log = ansi.replace_all(log, "");
            let mismatches = Regex::new(
                r"(?m)^[ \t]*mcause different at pc = 0x([0-9a-f]+), right = 0x([0-9a-f]+), wrong = 0x([0-9a-f]+)[ \t]*\r?$",
            ).unwrap();
            let exceptions = Regex::new(
                r"(?m)^[ \t]*\[\d+\] exception pc ([0-9a-f]+) inst ([0-9a-f]+) cause ([0-9a-f]+)[ \t]+<--[ \t]*\r?$",
            )
            .unwrap();
            let aborts = Regex::new(r"(?m)^Core 0: ABORT at pc = 0x([0-9a-f]+)[ \t]*\r?$").unwrap();
            let mut mismatches = mismatches.captures_iter(&log);
            let mut exceptions = exceptions.captures_iter(&log);
            let mut aborts = aborts.captures_iter(&log);
            if let (Some(mismatch), Some(exception), Some(abort)) =
                (mismatches.next(), exceptions.next(), aborts.next())
            {
                let cause = parse_hex(&mismatch[3]);
                let mut encoding = [0; 4];
                encoding[..instruction.len()].copy_from_slice(instruction);
                // 差分器的 PC 可以指向旧提交，提交追踪中的异常行才标记 DUT 被测指令的边界。
                if mismatches.next().is_none()
                    && exceptions.next().is_none()
                    && aborts.next().is_none()
                    && exception.get(0).unwrap().end() < mismatch.get(0).unwrap().start()
                    && mismatch.get(0).unwrap().end() < abort.get(0).unwrap().start()
                    && parse_hex(&exception[1]) == payload
                    && parse_hex(&exception[2]) == u64::from(u32::from_le_bytes(encoding))
                    && parse_hex(&exception[3]) == cause
                    && parse_hex(&mismatch[2]) != cause
                    && parse_hex(&mismatch[1]) == parse_hex(&abort[1])
                {
                    dut = SideObservation::new(dut_name, trap(cause, None, None));
                    dut.evidence.insert("difftest_pc".into(), json!(parse_hex(&mismatch[1])));
                    dut.evidence.insert("exception_pc".into(), json!(payload));
                }
            }
        } else if let Some(symbol) = classified["trap_symbol"].as_str() {
            // emu 可在最后一批同步之后报告 XSTrap。只采纳测试桩取证开始到实际出口之间的同步状态。
            if let Some(row) = regs
                .captures_iter(log)
                .filter(|row| (symbols["capture_retired"]..=symbols[symbol]).contains(&parse_hex(&row[1])))
                .last()
            {
                let record = json!({"pc":parse_hex(&row[1]),"mcause":row[2].parse::<u64>().unwrap(),
                    "mtval":parse_hex(&row[3]),"mepc":parse_hex(&row[4]),"outcome":row[5].parse::<u64>().unwrap(),
                    "mstatus":parse_hex(&row[6])});
                dut = exit_side(dut_name, symbol, &record, payload);
            }
        }
        let status = Regex::new(r"ECFG3_NATIVE child_status=(\d+)\b")
            .unwrap()
            .captures_iter(log)
            .last()
            .map(|row| row[1].parse::<i32>().unwrap());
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
                exit_side(reference_name, &exit, last, payload)
            }
            _ => SideObservation::unobserved(reference_name, "execute", "独立 NEMU 缺少经验证的出口"),
        };
        reference.evidence.insert("child_status".into(), json!(status));
        reference.evidence.insert("last_step".into(), json!(last));
        (dut, reference)
    }
}
