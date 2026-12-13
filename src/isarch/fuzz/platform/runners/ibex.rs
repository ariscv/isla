//! Ibex Simple System 的 ELF 装载与仿真控制端口。
use super::{
    spike::{serial_exit, Backend, Dut, SpikeRunner},
    RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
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
    const BACKEND: Backend = Backend::Ibex;
    const ENTRY_OFFSET: u64 = 0x80;
    fn exit(&self) -> String {
        serial_exit(0x20000, 8, 1)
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
        decode_exit(log, 0, Backend::Ibex, Some("ISLA=0040\n")),
        Outcome::Observed { code: 64, failed_check: None }
    );
    assert_eq!(
        decode_exit(log, 0, Backend::Ibex, Some("ISLA=4440\n")),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    for invalid in [None, Some(""), Some("ISLA=0040\nISLA=0040\n"), Some("ISLA=FFFF\n")] {
        assert_eq!(decode_exit(log, 0, Backend::Ibex, invalid), Outcome::Unobserved(Failure::InvalidExit));
    }
}
