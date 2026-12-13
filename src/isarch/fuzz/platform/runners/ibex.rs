//! Ibex Simple System 的 ELF 装载与仿真控制端口。
use super::{
    spike::{check_bare_privileges, serial_exit, Backend, Dut, SpikeRunner},
    RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use crate::isarch::isa::{CaseGenerationError, GeneratedCase};
use std::{
    path::Path,
    process::Command,
    sync::{atomic::AtomicBool, Arc},
};

pub struct Ibex;
pub type IbexRunner = SpikeRunner<Ibex>;

impl RegisteredRunner for IbexRunner {
    const KEY: &'static str = "ibex";
    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::rv32(config, overrides, Ibex, 0x0010_0000)
    }
}

impl Dut for Ibex {
    const LINKER_NAME: &'static str = "rv32.ld";
    const XLEN: usize = 32;
    const PUTC: u64 = 0x20000;
    const SPIKE_PRIV: Option<&'static str> = Some("mu");
    const SERIAL_LOG: Option<&'static str> = Some("ibex_simple_system.log");
    const ENTRY_OFFSET: u64 = 0x80;
    fn backend(&self) -> Backend {
        Backend::Ibex
    }
    fn check_case(&self, case: &GeneratedCase, _: [u64; 2], _: u64) -> Result<(), CaseGenerationError> {
        check_bare_privileges(case, "Ibex", true)?;
        if case.riscv().scalar_access.is_some_and(|access| access.va % access.width != 0) {
            // Ibex 支持非对齐访问，指定的 rv32imc Spike 未启用 Zicclsm。
            return Err(CaseGenerationError::UnobservableState("两侧的非对齐访存能力不同".into()));
        }
        Ok(())
    }
    fn exit(&self) -> String {
        serial_exit(Self::PUTC as u32, 8, 1)
    }
    fn prepare(&self, command: &mut Command, _: &Path, _: &AtomicBool) -> Result<(), String> {
        command.arg("--meminit=ram,program.elf");
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn ibex_requires_one_exit_and_clean_completion() {
    use super::spike::{decode_exit, Failure, Outcome};
    let log = "Terminating simulation by software request.\n";
    assert_eq!(
        decode_exit(log, "", 0, Backend::Ibex, Some("ISLA=0040\n")),
        Outcome::Observed { code: 64, failed_check: None }
    );
    assert_eq!(
        decode_exit(log, "", 0, Backend::Ibex, Some("ISLA=4440\n")),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    for invalid in [None, Some(""), Some("ISLA=0040\nISLA=0040\n"), Some("ISLA=FFFF\n")] {
        assert_eq!(decode_exit(log, "", 0, Backend::Ibex, invalid), Outcome::Unobserved(Failure::InvalidExit));
    }
}
