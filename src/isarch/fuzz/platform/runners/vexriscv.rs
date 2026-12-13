//! VexRiscv 上游回归仿真器的 RUN_HEX 装载与串口。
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

pub struct VexRiscv;
pub type VexRiscvRunner = SpikeRunner<VexRiscv>;

impl RegisteredRunner for VexRiscvRunner {
    const KEY: &'static str = "vexriscv";
    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        Self::rv32(config, overrides, VexRiscv, 0x8000_0000)
    }
}

impl Dut for VexRiscv {
    const BACKEND: Backend = Backend::VexRiscv;

    fn exit(&self) -> String {
        serial_exit(0xf00fff00, 32, 0)
    }
    fn prepare(&self, _: &mut Command, directory: &Path, stop: &AtomicBool) -> Result<(), String> {
        let mut objcopy = Command::new("riscv64-unknown-elf-objcopy");
        objcopy.current_dir(directory).args(["-O", "ihex", "program.elf", "program.hex"]);
        let (status, _, stderr) = super::tool_output(&mut objcopy, directory, Some(stop))?;
        if status != 0 {
            return Err(format!("VexRiscv 转换 Intel HEX 失败：{}", String::from_utf8_lossy(&stderr)));
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn vexriscv_requires_one_exit_and_clean_completion() {
    use super::spike::{decode_exit, Failure, Outcome};
    let log = "ISLA=0040\nSUCCESS run\n";
    assert_eq!(decode_exit(log, 0, Backend::VexRiscv), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit("ISLA=4440\nSUCCESS run\n", 0, Backend::VexRiscv),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    for invalid in ["ISLA=0040\n", "ISLA=0040\nISLA=0040\nSUCCESS run\n", "ISLA=FFFF\nSUCCESS run\n"] {
        assert_eq!(decode_exit(invalid, 0, Backend::VexRiscv), Outcome::Unobserved(Failure::InvalidExit));
    }
}
