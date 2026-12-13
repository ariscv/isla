//! VexiiRiscv 的单核 RV64GC TestBench 与官方 Spike。
use super::{
    htif::{self, Backend, Failure, Outcome, SpikePair},
    riscv, BuiltArtifact, ExecutionRequest, ExecutionResult, PlatformRunner, PreparedCase, RegisteredRunner,
};
use crate::isarch::fuzz::{
    options::EmuHost,
    platform::{CliOverrides, PlatformConfig},
};
use crate::isarch::isa::{
    riscv::{EntryMode, Riscv64Isa},
    CaseGenerationError, GeneratedCase,
};
use isla_lib::executor::samples::Sample;
use serde::Deserialize;
use std::{path::Path, process::Command, sync::Arc, time::Duration};

const PUTC: u64 = 0x1000_0000;
const EXIT: u64 = 0x1000_0008;

pub struct VexiiRiscvRunner {
    pair: SpikePair,
    max_cycles: u64,
}

impl RegisteredRunner for VexiiRiscvRunner {
    const KEY: &'static str = "vexiiriscv";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Harness {
            max_cycles: u64,
            ram_size: u64,
            exit_address: u64,
            timeout_seconds: u64,
        }
        let harness: Harness =
            config.harness.clone().try_into().map_err(|e| format!("VexiiRiscv 的 [platform.harness]：{e}"))?;
        let mode = overrides
            .runner_entry_mode
            .as_deref()
            .or_else(|| config.runner_config.get("entry_mode").and_then(toml::Value::as_str));
        if mode != Some("mprv")
            || overrides.runner_observer.is_some()
            || overrides.host.as_ref().is_some_and(|host| !matches!(host, EmuHost::Local))
        {
            return Err("VexiiRiscv 仅支持本机 mprv 测试桩和内置观测协议".into());
        }
        let timeout = overrides.timeout.unwrap_or(harness.timeout_seconds);
        let max_cycles = overrides.max_cycles.unwrap_or(harness.max_cycles);
        if timeout == 0 || max_cycles == 0 {
            return Err("VexiiRiscv 的超时秒数和周期上限必须为正数".into());
        }
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        let [base, end] = replay.harness.reserved;
        let ram = replay
            .region(base, end.checked_sub(base).ok_or("VexiiRiscv 装载窗口倒置")?)
            .filter(|region| region.is_ram() && region.attributes.executable && region.base == base)
            .ok_or("VexiiRiscv 装载窗口必须从可执行 RAM 起点开始")?;
        if base != 0x8000_0000
            || end <= base
            || end % 4 != 0
            || ram.size != harness.ram_size
            || ram.size != 0x0800_0000
            || harness.exit_address != EXIT
            || !replay.region(PUTC, 16).is_some_and(|io| !io.attributes.cacheable && io.attributes.writable)
            || replay.pmp.is_some()
            || replay.harness.vlen_bits.is_some()
        {
            return Err("VexiiRiscv 的装载窗口、MMIO 地址或扩展与 RV64GC TestBench 不符".into());
        }
        Ok(Self {
            pair: SpikePair {
                config,
                load_window: [base, end],
                ram_size: ram.size,
                spike_isa: "rv64gc".into(),
                timeout: Duration::from_secs(timeout),
            },
            max_cycles,
        })
    }
}

impl VexiiRiscvRunner {
    fn command(&self, elf: &Path) -> Command {
        let mut command = Command::new(&self.pair.config.dut.executable);
        command
            .arg("--elf")
            .arg(elf)
            .arg("--max-cycles")
            .arg(self.max_cycles.to_string())
            .arg("--ram-base")
            .arg(format!("{:#010x}", self.pair.load_window[0]))
            .arg("--ram-size")
            .arg(format!("{:#010x}", self.pair.ram_size))
            .arg("--exit-addr")
            .arg(format!("{EXIT:#010x}"));
        command
    }
}

impl PlatformRunner for VexiiRiscvRunner {
    fn emit_case(&self, case: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        // 默认 32 位物理地址、零位 ASID 的 Sv39 实现仅保留 MODE[3] 和 20 位 PPN。
        if case.riscv().satp & !0x8000_0000_000f_ffff != 0 {
            return Err(CaseGenerationError::UnobservableState("VexiiRiscv 的 satp".into()));
        }
        let harness = riscv::prepare(case, EntryMode::Mprv, None, true)?;
        // 非缓存的 EXIT 接收完整的 64 位结果。DUT 写入即停机，保留结束符号以核验出口。
        let exit = format!(
            r"    li t0, {PUTC:#x}
    sd a0, 8(t0)
.globl isla_done
isla_done:
    j isla_done"
        );
        Ok(self.pair.prepare(case, harness, "vexiiriscv.ld", PUTC, &exit))
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, case: &GeneratedCase) -> Result<(), String> {
        let words = self.pair.verify_elf(artifact, case)?;
        let done = *artifact.symbols.get("isla_done").ok_or("VexiiRiscv ELF 缺少符号 isla_done")?;
        // .option norvc 下依次是 lui t0, 0x10000、sd a0, 8(t0) 和原地跳转。
        if done < 8
            || done <= artifact.symbols["_exit"]
            || words.get(&(done - 8)) != Some(&(0x100002b7, 4))
            || words.get(&(done - 4)) != Some(&(0x00a2b423, 4))
            || words.get(&done) != Some(&(0x0000006f, 4))
            || artifact.symbols.get("spike_exit").copied() != done.checked_add(4)
        {
            return Err("VexiiRiscv ELF 结束点无效".into());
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
        self.pair.execute(
            sample,
            case,
            artifact,
            directory,
            request,
            Backend::VexiiRiscv { max_cycles: self.max_cycles },
            |dir| (self.command(&dir.join("program.elf")), None),
        )
    }
}

pub(super) fn decode_mmio(stdout: &str, stderr: &str, status: i64, max_cycles: u64) -> Outcome {
    if status == 1 {
        return Outcome::Unobserved(Failure::Load);
    }
    let invalid = Outcome::Unobserved(Failure::InvalidExit);
    let (log, other) = match status {
        0 => (stdout, stderr),
        124 => (stderr, stdout),
        _ => return invalid,
    };
    const PREFIX: &str = "[VEXIIRISCV] ";
    if other.lines().any(|line| line.starts_with(PREFIX)) {
        return invalid;
    }
    let mut records = log.lines().filter_map(|line| line.strip_prefix(PREFIX));
    let Some(record) = records.next() else { return invalid };
    let Some((event, cycles)) = record.split_once(" cycles=") else { return invalid };
    if records.next().is_some() || !cycles.bytes().all(|byte| byte.is_ascii_digit()) {
        return invalid;
    }
    let Ok(cycles) = cycles.parse::<u64>() else { return invalid };
    if event == "timeout" && status == 124 && cycles == max_cycles {
        return Outcome::Unobserved(Failure::CycleLimit);
    }
    let Some(hex) = event.strip_prefix("exit=0x") else { return invalid };
    if status != 0 || cycles == 0 || cycles > max_cycles || !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return invalid;
    }
    let Ok(code) = u64::from_str_radix(hex, 16) else { return invalid };
    htif::decode_code(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::{
        platform::{
            observation::{compare, ComparisonScope, SideStatus},
            runners::{build_elf, command_line, htif::decode_exit},
            Platform,
        },
        testcase::tests::{case, config},
    };
    use crate::isarch::isa::{ExpectedOutcome, Privilege};
    use serde_json::json;
    use std::fs;

    const DUT: Backend = Backend::VexiiRiscv { max_cycles: 1_000_000 };

    #[test]
    fn registry_paths_symbolic_state_and_native_limits() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv.toml");
        let cfg = PlatformConfig::load(&path, Some(Path::new("/platforms"))).unwrap().unwrap();
        assert_eq!(cfg.dut.executable, Path::new("/platforms/vexiiriscv/sim/vexiiriscv_sim"));
        assert_eq!(cfg.reference.executable, Path::new("/platforms/spike/bin/spike"));
        assert_eq!(cfg.architecture["symbolic_registers"]["misa"]["pin_value"].as_str(), Some("0x800000000014112d"));
        assert_eq!(cfg.architecture["symbolic_registers"]["cur_privilege"]["allowed"].as_array().unwrap().len(), 3);
        assert!(cfg.architecture["registers"]["defaults"].get("satp").is_none());
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        assert_eq!(platform.config().runner, "vexiiriscv");
        let options = CliOverrides { max_cycles: Some(456), timeout: Some(7), ..Default::default() };
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &options).unwrap();
        assert_eq!(runner.pair.timeout, Duration::from_secs(7));
        assert_eq!(
            command_line(&runner.command(Path::new("/case/program.elf")))[1..],
            [
                "--elf",
                "/case/program.elf",
                "--max-cycles",
                "456",
                "--ram-base",
                "0x80000000",
                "--ram-size",
                "0x08000000",
                "--exit-addr",
                "0x10000008",
            ]
        );
        for options in [
            CliOverrides { max_cycles: Some(0), ..Default::default() },
            CliOverrides { timeout: Some(0), ..Default::default() },
        ] {
            assert!(VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &options).is_err());
        }
    }

    #[test]
    fn elf_checks_payload_terminal_and_htif() {
        let platform = Platform::from_config(config("vexiiriscv"), &Default::default()).unwrap();
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &Default::default()).unwrap();
        assert_eq!(runner.max_cycles, 1_000_000);
        assert_eq!(runner.pair.spike_isa, "rv64gc");
        assert_eq!(runner.pair.ram_size, 0x08000000);
        let mut case = case("vexiiriscv", &[0x93, 0x80, 0x10, 0]);
        let prepared = runner.emit_case(&case).unwrap();
        assert!(prepared.assembly.contains("    sd a0, 8(t0)"));
        assert!(prepared.assembly.contains("    sd a1, 0(t0)"));
        let dir = std::env::temp_dir().join(format!(
            "vexii-elf-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let mut built = build_elf(&prepared, &platform.tools, &dir, None).unwrap();
        assert_eq!(built.symbols["_start"], 0x80000000);
        assert_eq!(built.symbols["payload_ins"], 0x80001000);
        assert_eq!(built.symbols["after_test"], 0x80001004);
        assert_eq!(runner.verify_elf(&built, &case), Ok(()));
        case.instruction_bytes[2] = 0x20;
        assert_eq!(runner.verify_elf(&built, &case).unwrap_err(), "ELF 载荷机器码、地址或顺序落点与认证 case 不一致");
        case.instruction_bytes[2] = 0x10;
        let done = built.symbols.insert("isla_done".into(), 0x80001000).unwrap();
        assert_eq!(runner.verify_elf(&built, &case).unwrap_err(), "VexiiRiscv ELF 结束点无效");
        built.symbols.insert("isla_done".into(), done);
        built.symbols.remove("tohost");
        assert_eq!(runner.verify_elf(&built, &case).unwrap_err(), "VexiiRiscv ELF 缺少符号 tohost");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn replay_preserves_user_entry_and_checks_unmodeled_retirement() {
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &Default::default()).unwrap();
        let mut generated = case("vexiiriscv", &[0x93, 0x80, 0x10, 0]);
        generated.riscv_mut().privilege = Privilege::User;
        generated.expected = ExpectedOutcome::UnmodeledSailException { location: "整数指令".into() };
        let assembly = runner.emit_case(&generated).unwrap().assembly;
        assert!(assembly.contains("    mret\n"));
        assert!(assembly.contains("    li s9, 0x10000000\n"));
        assert!(assembly.contains("3:  li s5, 35\n"));
        generated.riscv_mut().satp = 0x9000000000000000;
        assert_eq!(
            runner.emit_case(&generated).err(),
            Some(CaseGenerationError::UnobservableState("VexiiRiscv 的 satp".into()))
        );
    }

    #[test]
    fn native_mmio_requires_a_unique_complete_record_and_matching_status() {
        let native = |log, status| match status {
            0 => decode_exit(log, "", status, DUT),
            _ => decode_exit("", log, status, DUT),
        };
        assert_eq!(
            decode_exit("", "[VEXIIRISCV] exit=0x40 cycles=9", 0, DUT),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] timeout cycles=1000000", "", 124, DUT),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "[VEXIIRISCV] timeout cycles=1000000", 0, DUT),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(native("[VEXIIRISCV] failed to open ELF: program.elf", 1), Outcome::Unobserved(Failure::Load));
        assert_eq!(native("[VEXIIRISCV] timeout cycles=1000000\n", 124), Outcome::Unobserved(Failure::CycleLimit));
        assert_eq!(
            native("[VEXIIRISCV] exit=0x82 cycles=327\n", 0),
            Outcome::Observed { code: 130, failed_check: None }
        );
        for (log, status) in [
            ("[VEXIIRISCV] exit=0x40 cycles=8", 64),
            ("[VEXIIRISCV] exit=0x40 cycles=1000001", 0),
            ("[VEXIIRISCV] timeout cycles=8", 124),
            ("[VEXIIRISCV] exit=0x40 cycles=9x", 0),
            ("[VEXIIRISCV] exit=0x140 cycles=9", 0),
            ("[VEXIIRISCV] exit=0x10000000000000040 cycles=9", 0),
            ("*** FAILED *** (tohost = 64)", 0),
            ("[VEXIIRISCV] timeout cycles=8", 0),
            ("[VEXIIRISCV] exit=0x40", 0),
            ("[VEXIIRISCV] exit=0x40 cycles=0", 0),
            ("[VEXIIRISCV] exit=0x40 cycles=9\n[VEXIIRISCV] exit=0x40 cycles=10", 0),
            ("[VEXIIRISCV] exit=0x40 cycles=9\n[VEXIIRISCV] timeout cycles=10", 124),
            ("", 0),
        ] {
            assert_eq!(native(log, status), Outcome::Unobserved(Failure::InvalidExit));
        }
    }

    #[test]
    fn independent_dut_and_spike_poststate_checks() {
        let expected = ExpectedOutcome::Retired {
            next_pc: 0x80001004,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        };
        let dut = |log| {
            decode_exit(log, "", 0, DUT).observation("VexiiRiscv", &expected, json!({}), None, Privilege::Machine)
        };
        let spike = |log| {
            decode_exit(log, "", 64, Backend::Spike).observation(
                "Spike",
                &expected,
                json!({}),
                None,
                Privilege::Machine,
            )
        };
        let good = dut("[VEXIIRISCV] exit=0x40 cycles=962\n");
        let bad = dut("[VEXIIRISCV] exit=0x4440 cycles=997\n");
        let reference = spike("*** FAILED *** (tohost = 64)");
        let wrong = spike("*** FAILED *** (tohost = 17728)");
        assert_eq!(bad.failed_check.as_deref(), Some("rd"));
        assert_eq!(wrong.failed_check.as_deref(), Some("memory"));
        assert_eq!(compare(&expected, &good, &reference), (ComparisonScope::ThreeWay, SideStatus::Both, true));
        assert_eq!(compare(&expected, &bad, &reference), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
        assert_eq!(compare(&expected, &good, &wrong), (ComparisonScope::ThreeWay, SideStatus::Dut, false));
        assert_eq!(compare(&expected, &bad, &wrong), (ComparisonScope::ThreeWay, SideStatus::Neither, false));
    }

    #[test]
    fn process_failures_do_not_count_as_retirement() {
        assert_eq!(decode_exit("%Error: Assertion failed", "", -6, DUT), Outcome::Unobserved(Failure::Assertion));
        assert_eq!(decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "", -9, DUT), Outcome::Unobserved(Failure::Signal));
        assert_eq!(
            decode_exit("*** FAILED *** (tohost = 64)", "", 0, Backend::Spike),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "", 64, Backend::Spike),
            Outcome::Unobserved(Failure::InvalidExit)
        );
    }
}
