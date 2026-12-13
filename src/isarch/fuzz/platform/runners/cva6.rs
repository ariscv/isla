//! CVA6 官方 ariane_testharness 的预装载、RVFI 和 HTIF 退出协议。
use super::{
    htif::{self, Backend, Failure, Outcome},
    riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::{
    fuzz::{
        options::EmuHost,
        platform::{CliOverrides, DifftestObservation, PlatformConfig},
    },
    isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase},
};
use isla_lib::{config::parse_u64_value, executor::samples::Sample};
use serde::Deserialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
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
            || config.dut.verilator_coverage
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
            config,
            load_window: [base, end],
            max_cycles: max_cycles as u32,
            timeout: Duration::from_secs(timeout),
        })
    }
}

impl PlatformRunner for Cva6Runner {
    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        if !matches!(case.riscv().satp >> 60, 0 | 8) {
            return Err(CaseGenerationError::UnobservableState("CVA6 仅实现 Bare 和 Sv39".into()));
        }
        if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
            return Err(CaseGenerationError::UnobservableState("CVA6 自检需要已建模的载荷后态".into()));
        }
        let harness = riscv::prepare(case, EntryMode::Mprv, None, true)?;
        Ok(htif::prepare(case, harness, None, "cva6.ld"))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let words = htif::verify_elf(artifact, case)?;
        htif::elf_image(artifact, self.load_window, "CVA6")?;
        let store = artifact.symbols.get("htif_store").ok_or("CVA6 ELF 缺少符号 htif_store")?;
        if words.get(store) != Some(&(0x00b2b023, 4)) || *store < artifact.symbols["_exit"] {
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
        let run = || -> Result<DifftestObservation, String> {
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
            let (mut outcome, mut evidence, _) =
                htif::run_side(&mut dut, &dut_dir, request.stop, self.timeout, Backend::Cva6, false)?;
            if let Outcome::Observed { code, failed_check } = outcome {
                let failed =
                    failed_check.map_or(0, |check| riscv::FAILURES.iter().find(|(name, _)| *name == check).unwrap().1);
                let value = code | (failed << 8);
                let path = dut_dir.join("trace_rvfi_hart_00.dasm");
                let trace = fs::read_to_string(&path).map_err(|e| format!("读取 CVA6 RVFI 记录失败：{e}"))?;
                if !verify_store(&trace, artifact.symbols["htif_store"], tohost, value) {
                    outcome = Outcome::Unobserved(Failure::InvalidExit);
                    evidence["reason"] = json!("RVFI 写入与 HTIF 退出码不一致");
                }
                evidence["rvfi"] = json!(path);
                evidence["tohost"] = json!(value << 1 | 1);
            }
            let mut spike = Command::new(&self.config.reference.executable);
            spike
                .args(["--isa=rv64gc", "--pmpregions=8", "--pmpgranularity=8"])
                .arg(format!("-m{DRAM:#x}:{RAM_BYTES:#x}"))
                .arg("program.elf");
            let (reference, ref_evidence, _) =
                htif::run_side(&mut spike, &spike_dir, request.stop, self.timeout, Backend::Spike, false)?;
            Ok(htif::compare(&self.config, sample, case, started, hash, (outcome, evidence), (reference, ref_evidence)))
        };
        let observation = run().unwrap_or_else(|reason| htif::worker_error(&self.config, sample, case, reason));
        ExecutionResult::new(request.submit_index, observation)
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
