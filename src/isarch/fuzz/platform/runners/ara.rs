//! Ara 的硬件参数和仿真器配置。
use super::{spike::*, RegisteredRunner};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use crate::isarch::isa::{CaseGenerationError, GeneratedCase};
use serde::Deserialize;
use std::{sync::Arc, time::Duration};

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

pub struct Ara {
    pub(super) max_cycles: u64,
    pub(super) exit_address: u64,
    pub(super) vlen_bits: u32,
}
pub type AraRunner = SpikeRunner<Ara>;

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
            dut: Ara { exit_address: harness.exit_address, vlen_bits: harness.vlen_bits, max_cycles },
            spike_isa: format!("rv64gcv_zfh_zvfh_zvl{}b", harness.vlen_bits),
            timeout: Duration::from_secs(timeout),
        })
    }
}
impl Dut for Ara {
    const LINKER_NAME: &'static str = "ara.ld";
    const NATIVE_PERF: bool = true;
    const COVERAGE_ENV: Option<&'static str> = Some("ARA_COVERAGE_FILE");
    const PUTC: u64 = 0xc000_0000;
    fn backend(&self) -> Backend {
        Backend::Ara
    }
    fn vlen(&self) -> Option<u32> {
        Some(self.vlen_bits)
    }
    fn check_case(&self, case: &GeneratedCase, _: [u64; 2], _: u64) -> Result<(), CaseGenerationError> {
        check_bare_privileges(case, "Ara", false)
    }
    fn exit(&self) -> String {
        format!("    li t0, {:#x}\n    sd a0, 0(t0)\n1:  j 1b\n", self.exit_address)
    }
    fn prepare(
        &self,
        command: &mut std::process::Command,
        _: &std::path::Path,
        _: &std::sync::atomic::AtomicBool,
    ) -> Result<(), String> {
        command.arg("-c").arg(self.max_cycles.to_string()).arg("-l").arg("ram,program.elf,elf");
        Ok(())
    }
}
impl RegisteredRunner for AraRunner {
    const KEY: &'static str = "ara";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::new(config, overrides)
    }
}

#[cfg(test)]
mod tests;
