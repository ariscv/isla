//! Ara 的向量配置、MMIO 退出和硬件反馈。
use super::{
    htif::{Backend, SpikePair},
    riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege};
use isla_lib::executor::samples::Sample;
use serde::Deserialize;
use std::{path::Path, process::Command, sync::Arc, time::Duration};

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
    pair: SpikePair,
    exit_address: u64,
    vlen_bits: u32,
    max_cycles: u64,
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
            pair: SpikePair {
                config,
                load_window,
                ram_size: harness.ram_size,
                spike_isa: format!("rv64gcv_zfh_zvfh_zvl{}b", harness.vlen_bits),
                timeout: Duration::from_secs(timeout),
            },
            exit_address: harness.exit_address,
            vlen_bits: harness.vlen_bits,
            max_cycles,
        })
    }
}

impl RegisteredRunner for AraRunner {
    const KEY: &'static str = "ara";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::new(config, overrides)
    }
}

impl PlatformRunner for AraRunner {
    fn supported_feedback(&self) -> Vec<&'static str> {
        let mut channels = vec!["dut_native_perf"];
        if self.pair.config.dut.verilator_coverage {
            channels.push("verilator_cov");
        }
        channels
    }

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
        let exit = format!("    li t0, {:#x}\n    sd a0, 0(t0)\n1:  j 1b", self.exit_address);
        Ok(self.pair.prepare(case, harness, "ara.ld", 0xc0000000, &exit))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        self.pair.verify_elf(artifact, case).map(|_| ())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &GeneratedCase,
        artifact: &BuiltArtifact,
        directory: &Path,
        request: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        let feedback = request.feedback;
        self.pair.execute(sample, case, artifact, directory, request, Backend::Ara, |ara_dir| {
            let mut coverage_file = None;
            let mut ara = Command::new(&self.pair.config.dut.executable);
            ara.arg("-c").arg(self.max_cycles.to_string()).arg("-l").arg("ram,program.elf,elf");
            if self.pair.config.dut.verilator_coverage && feedback.enabled("verilator_cov") {
                let path = ara_dir.join("coverage.dat");
                ara.env("ARA_COVERAGE_FILE", &path);
                coverage_file = Some(path);
            } else {
                ara.env_remove("ARA_COVERAGE_FILE");
            }
            (ara, coverage_file)
        })
    }
}

#[cfg(test)]
mod tests;
