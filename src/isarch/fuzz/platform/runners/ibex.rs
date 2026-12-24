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
    const NATIVE_PERF: bool = true;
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

#[cfg(test)]
#[test]
fn ibex_supports_and_parses_native_perf_counters() {
    use super::PlatformRunner;
    use std::{collections::BTreeMap, fs, time::Duration};

    let _signal_lock = crate::isarch::fuzz::difftest::SIGNAL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv32_ibex.toml");
    let config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let runner = IbexRunner::from_config(Arc::new(config), &CliOverrides::default()).unwrap();
    assert!(runner.supported_feedback().contains(&"dut_native_perf"));

    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("ibex-perf-{}-{nonce}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("ibex_simple_system.log"), "ISLA=0040\n").unwrap();
    let output = "Terminating simulation by software request.\n\
         Simulation statistics\n\
         =====================\n\
         Executed cycles:  452\n\
         Performance Counters\n\
         ====================\n\
         Cycles:               448\n\
         Instructions Retired: 288\n";
    let mut command = Command::new("printf");
    command.args(["%s", output]);
    let (outcome, _, counters) = super::spike::run_side(
        &mut command,
        &directory,
        &AtomicBool::new(false),
        Duration::from_secs(5),
        Ibex.side(),
        true,
    )
    .unwrap();
    assert_eq!(outcome, super::spike::Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        counters,
        BTreeMap::from([("hardware_cycles".into(), 448), ("instrCnt".into(), 288), ("simulation_cycles".into(), 452),])
    );
    let mut disabled = Command::new("printf");
    disabled.args(["%s", output]);
    let (outcome, _, counters) = super::spike::run_side(
        &mut disabled,
        &directory,
        &AtomicBool::new(false),
        Duration::from_secs(5),
        Ibex.side(),
        false,
    )
    .unwrap();
    assert_eq!(outcome, super::spike::Outcome::Observed { code: 64, failed_check: None });
    assert!(counters.is_empty());
    fs::remove_dir_all(directory).unwrap();
}
