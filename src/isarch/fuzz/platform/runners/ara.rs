//! Ara 使用 MMIO 退出，Spike 使用同一映像中的 HTIF 邮箱。
use super::{
    htif::{self, run_side, Backend},
    riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, DifftestObservation, PlatformConfig};
use crate::isarch::isa::{riscv::EntryMode, CaseGenerationError, ExpectedOutcome, GeneratedCase, Privilege};
use isla_lib::executor::samples::Sample;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    process::Command,
    sync::Arc,
    time::{Duration, Instant},
};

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
        htif::elf_image(artifact, self.load_window, "Ara")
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
        if self.config.dut.verilator_coverage {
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
        Ok(htif::prepare(case, harness, Some(self.exit_address), "ara.ld"))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        htif::verify_elf(artifact, case)?;
        self.elf_image(artifact).map(|_| ())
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
            perf_counters = counters;
            let (reference, ref_evidence, _) =
                run_side(&mut spike, &spike_dir, stop, self.timeout, Backend::Spike, false)?;
            Ok(htif::compare(
                &self.config,
                sample,
                case,
                started,
                elf_sha256,
                (dut, dut_evidence),
                (reference, ref_evidence),
            ))
        };
        let observation = run().unwrap_or_else(|reason| htif::worker_error(&self.config, sample, case, reason));
        ExecutionResult { submit_index: request.submit_index, observation, coverage_file, perf_counters }
    }
}

#[cfg(test)]
mod tests;
