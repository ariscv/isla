//! CVA6 官方 ariane_testharness 的预装载、RVFI 和 HTIF 退出协议。
use super::{
    riscv,
    spike::{self, Backend, ExitProtocol, Failure, Outcome},
    BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::{
    fuzz::{
        options::EmuHost,
        platform::{CliOverrides, DifftestObservation, PlatformConfig},
    },
    isa::{
        riscv::{Cva6Profile, EntryMode},
        CaseGenerationError, ExpectedOutcome, GeneratedCase,
    },
};
use isla_lib::{config::parse_u64_value, executor::samples::Sample};
use serde::Deserialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    process::Command,
    sync::Arc,
    time::{Duration, Instant},
};

// ariane_tb.cpp 从 DRAM 首地址预装载 0xffffff 字节。仿真 SRAM 有 2^25 个 64 位字。
const DRAM: u64 = 0x8000_0000;
const PRELOAD_BYTES: u64 = 0xff_ffff;
const RAM_BYTES: u64 = (1 << 25) * 8;

#[derive(Deserialize)]
struct Harness {
    reserved: [toml::Value; 2],
    max_cycles: u64,
    timeout_seconds: u64,
}

pub struct Cva6Runner {
    config: Arc<PlatformConfig>,
    profile: Cva6Profile,
    load_window: [u64; 2],
    max_cycles: u32,
    timeout: Duration,
}

impl RegisteredRunner for Cva6Runner {
    const KEY: &'static str = "cva6";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("CVA6 的 [platform.harness]：{e}"))?;
        if overrides.runner_entry_mode.as_deref().is_some_and(|mode| mode != "mprv")
            || overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, EmuHost::Local))
            || !config.runner_config.is_empty()
        {
            return Err("CVA6 只支持本机 mprv 入口与内置 RVFI 观测".into());
        }
        let [base, end] = &harness.reserved;
        let base = parse_u64_value(base, "platform.harness.reserved[0]")?;
        let end = parse_u64_value(end, "platform.harness.reserved[1]")?;
        if base != DRAM || end <= base || end > DRAM + PRELOAD_BYTES {
            return Err("CVA6 测试窗口必须从 DRAM 起点开始且完全位于预装载范围内".into());
        }
        // rvfi_tracer 使用 int unsigned，比较条件为 cycles > SIM_FINISH。
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        if max_cycles == 0 || max_cycles >= u64::from(u32::MAX) || timeout == 0 {
            return Err("CVA6 的周期限额或进程超时无效".into());
        }
        Ok(Self {
            profile: Cva6Profile::from_config(&config.architecture, &config.harness)?,
            config,
            load_window: [base, end],
            max_cycles: max_cycles as u32,
            timeout: Duration::from_secs(timeout),
        })
    }
}

impl PlatformRunner for Cva6Runner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        let sys = case.riscv();
        let original = self.profile == Cva6Profile::Original;
        let reject = |reason: &str| CaseGenerationError::UnobservableState(reason.into());
        // 原版允许切换大端，快照与共享 Spike 都只支持小端。
        if sys.status & 0x7fff_ffff_ff81_8655 != 0x0000_000a_0000_0000
            || sys.status >> 63 != u64::from(sys.status & 0x6000 == 0x6000)
            || sys.status & 0x1800 == 0x1000
        {
            return Err(reject("CVA6 无法重放该 mstatus"));
        }
        let senvcfg = sys.csrs.get("senvcfg").copied().unwrap_or(0);
        if sys.menvcfg > 1 || senvcfg > 1 || original && sys.menvcfg != senvcfg {
            return Err(reject("CVA6 的 FIOM 或 envcfg 保留位无效"));
        }
        if sys.csrs.get("misa").is_some_and(|misa| *misa != self.profile.misa()) {
            return Err(reject("样本 misa 与 CVA6 配置不一致"));
        }
        match riscv::instruction_csr(&case.instruction_bytes) {
            Some((0x301, true)) => return Err(reject("CVA6 忽略 misa 写入，Spike 可写")),
            Some((0x10a | 0x30a, true)) if original => return Err(reject("原版 CVA6 共用 FIOM，Spike 独立存储")),
            Some((0x3a2..=0x3af | 0x3b8..=0x3ef, _)) => return Err(reject("Spike 未实现该 PMP 槽位")),
            _ => (),
        }
        if sys.vector.is_some() {
            return Err(reject("CVA6 未实现 V 扩展"));
        }
        if let [a, b, c, d] = case.instruction_bytes[..] {
            let opcode = a & 127;
            let funct3 = (b >> 4) & 7;
            let funct7 = d >> 1;
            // 主线不支持 B/Zkn。保留基本整数、M 和 Zicond 的重叠主操作码。
            let extended = match opcode {
                0x33 | 0x3b => {
                    !matches!((funct7, funct3), (0 | 1, _) | (0x20, 0 | 5))
                        && !(opcode == 0x33 && funct7 == 7 && matches!(funct3, 5 | 7))
                }
                0x13 | 0x1b if matches!(funct3, 1 | 5) => d >> 2 != 0 && !(funct3 == 5 && d >> 2 == 0x10),
                _ => false,
            };
            if !original && extended {
                return Err(reject("主线 CVA6 不支持该整数扩展编码"));
            }
            if opcode == 0x0f && funct3 == 2 && (original || c >> 4 == 4) {
                return Err(reject("CVA6 不支持该缓存块操作"));
            }
        }
        if !matches!(sys.satp >> 60, 0 | 8) {
            return Err(CaseGenerationError::UnobservableState("CVA6 仅实现 Bare 和 Sv39".into()));
        }
        if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
            return Err(CaseGenerationError::UnobservableState("CVA6 自检需要已建模的载荷后态".into()));
        }
        let harness = riscv::prepare(case, EntryMode::Mprv, None, true)?;
        Ok(spike::prepare_case(case, harness, ExitProtocol::Htif { linker_name: "cva6.ld" }))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        if !artifact.symbols.contains_key("tohost") || !artifact.symbols.contains_key("fromhost") {
            return Err("CVA6 ELF 缺少符号 tohost/fromhost".into());
        }
        let words = spike::verify_exits(artifact, case, EntryMode::Mprv, self.load_window[0], "CVA6")?;
        let success = artifact.symbols["checked_exit"];
        let exit = artifact.symbols["_exit"];
        let (jump, width) = words[&success];
        if jump & 0xfff != 0x06f || super::elf::direct_target(success, jump, width)? != Some(exit) {
            return Err("CVA6 自检通过后必须直接跳转到出口".into());
        }
        let store = artifact.symbols.get("htif_store").ok_or("CVA6 ELF 缺少符号 htif_store")?;
        if words.get(store) != Some(&(0x00b2b023, 4)) || *store < exit {
            return Err("CVA6 ELF 的 HTIF 出口写入指令不正确".into());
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
        let capture_perf = request.feedback.enabled("dut_native_perf");
        let verilator_cov = self.config.dut.verilator_coverage && request.feedback.enabled("verilator_cov");
        let mut coverage_file = None;
        let mut perf_counters = BTreeMap::new();
        let mut dut_cpu_secs = None;
        let mut dut_wall_secs = None;
        let mut run = || -> Result<DifftestObservation, String> {
            let dut_dir = directory.join("cva6");
            let spike_dir = directory.join("spike");
            fs::create_dir(&dut_dir).and_then(|_| fs::create_dir(&spike_dir)).map_err(|e| e.to_string())?;
            let image = fs::read(&artifact.elf).map_err(|e| e.to_string())?;
            let hash = format!("{:x}", Sha256::digest(&image));
            for dir in [&dut_dir, &spike_dir] {
                fs::write(dir.join("program.elf"), &image).map_err(|e| e.to_string())?;
            }
            let tohost = artifact.symbols["tohost"];
            let mut dut = Command::new(&self.config.dut.executable);
            dut.args(["--seed", "1"])
                .arg(format!("+time_out={}", self.max_cycles))
                .arg("program.elf")
                .arg(format!("+tohost_addr={tohost:x}"));
            if verilator_cov {
                let path = dut_dir.join("coverage.dat");
                dut.env("ISLA_COVERAGE_FILE", &path);
                coverage_file = Some(path);
            } else {
                dut.env_remove("ISLA_COVERAGE_FILE");
            }
            let (mut outcome, mut evidence, counters, cpu_secs, wall_secs) = spike::run_side_with_rusage(
                &mut dut,
                &dut_dir,
                request.stop,
                self.timeout,
                Backend::Cva6,
                capture_perf,
            )?;
            perf_counters = counters;
            dut_cpu_secs = cpu_secs;
            dut_wall_secs = Some(wall_secs);
            if let Outcome::Observed { code, failed_check } = outcome {
                let failed =
                    failed_check.map_or(0, |check| riscv::FAILURES.iter().find(|(name, _)| *name == check).unwrap().1);
                let value = code | (failed << 8);
                let path = dut_dir.join("trace_rvfi_hart_00.dasm");
                let trace = fs::read_to_string(&path).map_err(|e| format!("读取 CVA6 RVFI 记录失败：{e}"))?;
                if !verify_store(&trace, artifact.symbols["htif_store"], tohost, value) {
                    outcome = Outcome::Unobserved(Failure::InvalidExit);
                    evidence["reason"] = json!("RVFI 写入与 HTIF 退出码不一致");
                    perf_counters.clear();
                }
                evidence["rvfi"] = json!(path);
                evidence["tohost"] = json!(value << 1 | 1);
            }
            let mut spike = Command::new(&self.config.reference.executable);
            let isa = match self.profile {
                Cva6Profile::Original => "rv64gcb_zbc_zcb_zicond_zkn_svnapot",
                Cva6Profile::Rva20s64 => "rv64gc_zcb_zicond_zicbom",
            };
            spike
                .arg(format!("--isa={isa}"))
                .args(["--pmpregions=8", "--pmpgranularity=8"])
                .arg(format!("-m{DRAM:#x}:{RAM_BYTES:#x}"))
                .arg("program.elf");
            let (reference, ref_evidence, _) =
                spike::run_side(&mut spike, &spike_dir, request.stop, self.timeout, Backend::Spike, false)?;
            spike::finish_pair(
                &self.config,
                sample,
                case,
                EntryMode::Mprv,
                started,
                hash,
                (outcome, evidence),
                (reference, ref_evidence),
            )
        };
        let observation = run().unwrap_or_else(|reason| spike::worker_error(&self.config, sample, case, reason));
        ExecutionResult {
            coverage_file,
            perf_counters,
            dut_cpu_secs,
            dut_wall_secs,
            ..ExecutionResult::new(request.submit_index, observation)
        }
    }
}

// SD a1, 0(t0) 必须在认证的 M 态出口执行一次，写入完整的 HTIF 字，而非进程状态的低八位。
fn verify_store(trace: &str, pc: u64, tohost: u64, code: u64) -> bool {
    let address = format!(" mem 0x{tohost:016x} ");
    let expected = format!("3 0x{pc:016x} (0x00b2b023){address}0x{:016x}", code << 1 | 1);
    let mut stores = trace.lines().filter(|line| line.contains(&address));
    stores.next() == Some(expected.as_str()) && stores.next().is_none()
}

#[cfg(test)]
mod tests;
