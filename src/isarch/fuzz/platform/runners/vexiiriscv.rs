//! VexiiRiscv 的单核 RV64GC TestBench 与官方 Spike。
use super::{
    riscv,
    spike::{outcome_code, Backend, Dut, Failure, Outcome, SpikeRunner},
    BuiltArtifact, RegisteredRunner,
};
use crate::isarch::fuzz::{
    options::EmuHost,
    platform::{CliOverrides, PlatformConfig},
};
use crate::isarch::isa::{riscv::Riscv64Isa, CaseGenerationError, GeneratedCase};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::Command,
    sync::{atomic::AtomicBool, Arc},
    time::Duration,
};

const PUTC: u64 = 0x1000_0000;
const EXIT: u64 = 0x1000_0008;

pub struct VexiiRiscv {
    executable: PathBuf,
    ram_base: u64,
    ram_size: u64,
    max_cycles: u64,
}
pub type VexiiRiscvRunner = SpikeRunner<VexiiRiscv>;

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
        let executable = config.dut.executable.clone();
        Ok(Self {
            config,
            load_window: [base, end],
            ram_size: ram.size,
            dut: VexiiRiscv { executable, ram_base: base, ram_size: ram.size, max_cycles },
            spike_isa: "rv64gc".into(),
            timeout: Duration::from_secs(timeout),
        })
    }
}

impl VexiiRiscv {
    fn command(&self, elf: &Path) -> Command {
        let mut command = Command::new(&self.executable);
        command
            .arg("--elf")
            .arg(elf)
            .arg("--max-cycles")
            .arg(self.max_cycles.to_string())
            .arg("--ram-base")
            .arg(format!("{:#010x}", self.ram_base))
            .arg("--ram-size")
            .arg(format!("{:#010x}", self.ram_size))
            .arg("--exit-addr")
            .arg(format!("{EXIT:#010x}"));
        command
    }
}

impl Dut for VexiiRiscv {
    const SEPARATE_STDERR: bool = true;
    const NATIVE_PERF: bool = true;
    const ATOMICS: bool = true;
    const LINKER_NAME: &'static str = "vexiiriscv.ld";
    const PUTC: u64 = PUTC;

    fn backend(&self) -> Backend {
        Backend::VexiiRiscv { max_cycles: self.max_cycles }
    }

    fn check_case(&self, case: &GeneratedCase, _: [u64; 2], _: u64) -> Result<(), CaseGenerationError> {
        // RTL 忽略 misa 写入，Spike 可改写扩展位。Sail 后态不变也不能证明两侧一致。
        if riscv::instruction_csr(&case.instruction_bytes) == Some((0x301, true)) {
            return Err(CaseGenerationError::UnobservableState("misa".into()));
        }
        Ok(())
    }

    fn exit(&self) -> String {
        format!("    li t0, {PUTC:#x}\n    sd a0, 8(t0)\n.globl isla_done\nisla_done:\n    j isla_done\n")
    }

    fn verify_elf(&self, artifact: &BuiltArtifact, words: &BTreeMap<u64, (u32, usize)>) -> Result<(), String> {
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

    fn prepare(&self, command: &mut Command, directory: &Path, _: &AtomicBool) -> Result<(), String> {
        *command = self.command(&directory.join("program.elf"));
        Ok(())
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
    outcome_code(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::{
        platform::{
            observation::{compare, ComparisonScope, ObservedSideOutcome, RunStatus, SideStatus},
            runners::{build_elf, command_line, spike::decode_exit, PlatformRunner},
            DifftestObservation, Platform,
        },
        testcase::tests::{case, config},
    };
    use crate::isarch::isa::{riscv::RiscvPte, ExpectedOutcome, Privilege};
    use isla_lib::executor::samples::Sample;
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
        let status = &cfg.architecture["symbolic_registers"]["mstatus"];
        assert_eq!(status["pin_mask"].as_str(), Some("0x7fffffffff818655"));
        assert_eq!(status["pin_value"].as_str(), Some("0x0000000a00000000"));
        assert_eq!(serde_json::to_value(&status["derive_bit"]).unwrap(), json!({"bit":63,"groups":[[14,13]]}));
        assert_eq!(cfg.harness["paging"]["svnapot"]["model"].as_bool(), Some(true));
        assert_eq!(cfg.harness["paging"]["svnapot"]["platform"].as_bool(), Some(false));
        assert_eq!(cfg.architecture["symbolic_registers"]["cur_privilege"]["allowed"].as_array().unwrap().len(), 3);
        assert!(cfg.architecture["registers"]["defaults"].get("satp").is_none());
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        assert_eq!(platform.config().runner, "vexiiriscv");
        let options = CliOverrides { max_cycles: Some(456), timeout: Some(7), ..Default::default() };
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &options).unwrap();
        assert_eq!(runner.timeout, Duration::from_secs(7));
        assert_eq!(
            command_line(&runner.dut.command(Path::new("/case/program.elf")))[1..],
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
        assert_eq!(runner.dut.max_cycles, 1_000_000);
        assert_eq!(runner.spike_isa, "rv64gc");
        assert_eq!(runner.ram_size, 0x08000000);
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
        assert_eq!(runner.verify_elf(&built, &case).unwrap_err(), "ELF 缺少符号 tohost");
        assert_eq!(runner.elf_image(&built).unwrap_err(), "VexiiRiscv ELF 缺少符号 tohost");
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
        for bad_satp in [0x9000000000000000u64, 0x8000_1000_0000_0000, 0x8000_0000_0010_0000] {
            generated.riscv_mut().satp = bad_satp;
            assert_eq!(
                runner.emit_case(&generated).err(),
                Some(CaseGenerationError::Invalid(format!("satp {bad_satp:#x} 的 MODE、ASID 或 PPN 无法原值安装")))
            );
        }
    }

    #[test]
    fn payload_trap_checks_saved_mpp_before_accepting_the_source() {
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &Default::default()).unwrap();
        for (privilege, mpp, cause) in
            [(Privilege::User, 0, 8), (Privilege::Supervisor, 1, 9), (Privilege::Machine, 3, 11)]
        {
            let mut generated = case("vexiiriscv", &0x00000073u32.to_le_bytes());
            generated.riscv_mut().privilege = privilege;
            generated.expected = ExpectedOutcome::SyncTrap {
                cause,
                tval: Some(0),
                source_privilege: privilege,
                partial_checks: Default::default(),
            };
            let asm = runner.emit_case(&generated).unwrap().assembly;
            let trap = asm.split_once("payload_trap:\n").unwrap().1.split_once("payload_trap_witness_jump:").unwrap().0;
            assert!(trap.contains(&format!(
                "    addi a0, s0, 128\n    mv a1, a0\n    li a2, 0\n    ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {mpp}\n    bne t1, t2, fail_privilege\n"
            )));
            assert!(asm.contains("fail_privilege:\n    li t1, 19712\n    add a0, a0, t1\n"));
        }

        // U 态 ecall 的原因码正确，但 MPP 核验失败，退出码为 (77 << 8) | (128 + 8)。
        let expected = ExpectedOutcome::SyncTrap {
            cause: 8,
            tval: Some(0),
            source_privilege: Privilege::User,
            partial_checks: Default::default(),
        };
        let bad = decode_exit("[VEXIIRISCV] exit=0x4d88 cycles=30", "", 0, DUT, None).observation(
            "VexiiRiscv",
            &expected,
            Privilege::User,
            json!({}),
            None,
        );
        let good = decode_exit("*** FAILED *** (tohost = 136)", "", 136, Backend::Spike, None).observation(
            "Spike",
            &expected,
            Privilege::User,
            json!({}),
            None,
        );
        assert_eq!(bad.failed_check.as_deref(), Some("privilege"));
        assert_eq!(
            bad.outcome,
            ObservedSideOutcome::SyncTrap {
                cause: 8,
                tval: None,
                trap_priv: Some(Privilege::Machine),
                source_priv: None,
            }
        );
        assert_eq!(compare(&expected, &bad, &good), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
        assert_eq!(compare(&expected, &bad, &bad), (ComparisonScope::ThreeWay, SideStatus::Neither, false));
        // 即使不要求核验 mtval，单独的 MPP 错误也必须导致不一致。
        let cause_only = ExpectedOutcome::SyncTrap {
            cause: 8,
            tval: None,
            source_privilege: Privilege::User,
            partial_checks: Default::default(),
        };
        let observation =
            DifftestObservation::from_sides(0, String::new(), Some(&cause_only), bad, good, RunStatus::Completed);
        assert!(!observation.agree);
    }

    #[test]
    fn misa_rejects_write_intent_even_when_sail_keeps_the_old_value() {
        let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &Default::default()).unwrap();
        let mut generated = case("vexiiriscv", &0x30101073u32.to_le_bytes());
        generated.riscv_mut().csrs.insert("misa".into(), 0x800000000014112d);
        generated
            .riscv_mut()
            .post_values
            .insert("misa".into(), json!({"bits":format!("{:064b}",0x800000000014112du64)}));
        for word in [0x30101073u32, 0x3010a073, 0x3010b073, 0x30105073, 0x3010e073, 0x3010f073] {
            generated.instruction_bytes = word.to_le_bytes().to_vec();
            assert_eq!(runner.emit_case(&generated).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
        }
        for word in [0x301020f3u32, 0x301030f3, 0x301060f3, 0x301070f3] {
            generated.instruction_bytes = word.to_le_bytes().to_vec();
            assert!(runner.emit_case(&generated).is_ok());
        }
    }

    fn load_sample(va: u64, leaf: Option<u64>, exception: Option<&str>) -> Sample {
        // Sv39 访问 0x20003000 的三级索引依次为 0、256、3。
        let mut words = Vec::new();
        if let Some(pte) = leaf {
            assert_eq!(va, 0x2000_3000);
            words.extend([(0x8020_0000, 0x2008_0401), (0x8020_1800, 0x2008_0801), (0x8020_2018, pte)]);
            if exception.is_none() {
                words.push((0x8030_3000, 42));
            }
        }
        let mut sample =
            crate::isarch::fuzz::feedback::tests::sample(if leaf.is_some() { 8 } else { 0 }, va, &words, exception);
        let bits = |value: u64| json!({"bits":format!("{value:064b}")});
        let pre = &mut sample.pre_registers;
        pre.remove("pma_regions");
        pre.insert("PC".into(), bits(0x8000_1000));
        pre.insert("nextPC".into(), bits(0x8000_1004));
        pre.insert("mstatus".into(), json!({"struct":{"bits":bits(0x0000_000a_0000_0000)}}));
        if leaf.is_none() {
            pre.insert("satp".into(), bits(0));
        }
        sample.post_registers = pre.clone();
        sample.post_memory = sample.pre_memory.clone();
        sample
    }

    #[test]
    fn svnapot_mismatch_blocks_valid_leaves_but_keeps_reserved_page_faults() {
        let platform = Platform::from_config(config("vexiiriscv"), &Default::default()).unwrap();
        let isa = platform.isa();
        let va = 0x2000_3000;
        let napot = 0x8000_0000_200c_20d3;
        // 64 KiB 叶的 PPN 低四位为 8。模型可翻译，硬件把 N 当作保留位。
        for (pte, exception) in [(napot, None), (0x8000_0000_4000_20d3, Some("E_Load_Access_Fault"))] {
            let sample = load_sample(va, Some(pte), exception);
            assert_eq!(
                isa.generate_case(&sample).unwrap_err(),
                CaseGenerationError::UnobservableState("Svnapot".into())
            );
        }
        assert!(isa.generate_case(&load_sample(va, Some(0x200c_0cd3), None)).is_ok());
        for pte in [0x8000_0000_200c_00d3, napot | (1 << 54)] {
            let sample = load_sample(va, Some(pte), Some("E_Load_Page_Fault"));
            let generated = isa.generate_case(&sample).unwrap();
            assert_eq!(
                generated.expected,
                ExpectedOutcome::SyncTrap {
                    cause: 13,
                    tval: Some(va),
                    source_privilege: Privilege::User,
                    partial_checks: Default::default(),
                }
            );
            assert!(platform.runner.emit_case(&generated).is_ok());
        }
    }

    #[test]
    fn svrsw60t59b_mismatch_blocks_walked_ptes_but_keeps_reserved_page_faults_when_both_disabled() {
        let tb_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv_testbench.toml");
        let tb_cfg = PlatformConfig::load(&tb_path, Some(Path::new("/platforms"))).unwrap().unwrap();
        assert_eq!(
            tb_cfg.harness["disabled_extensions"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .collect::<Vec<_>>(),
            vec![
                "Svrsw60t59b",
                "Svnapot",
                "Svpbmt",
                "Sv48",
                "Sv57",
                "Svinval",
                "Zicntr",
                "Zihpm",
                "Sscofpmf",
                "Sstc",
                "Smcntrpmf",
                "Smstateen",
                "Ssstateen",
                "Ssqosid",
                "Zicfilp",
                "Zimop",
                "Zcmop",
                "Zicbom",
                "Zicbop",
                "Zicboz",
                "Zic64b",
                "Zabha",
                "Zacas",
                "Zawrs",
                "B",
                "Zba",
                "Zbc",
                "Zbkb",
                "Zbkc",
                "Zbkx",
                "Zknd",
                "Zkne",
                "Zknh",
                "Zkr",
                "Zksed",
                "Zksh",
                "Zkt",
                "Zicond",
                "Zfa",
                "Zfbfmin",
                "Zfh",
                "Zfhmin",
                "Zcb",
                "V",
                "Zve32x",
                "Zve32f",
                "Zve64x",
                "Zve64f",
                "Zve64d",
                "Zvl32b",
                "Zvl64b",
                "Zvl128b",
                "Zvfbfmin",
                "Zvfbfwma",
                "Zvfh",
                "Zvfhmin",
                "Zvbb",
                "Zvbc",
                "Zvkg",
                "Zvkned",
                "Zvknha",
                "Zvknhb",
                "Zvksed",
                "Zvksh",
                "Zvkt",
            ]
        );
        let replay = Riscv64Isa::replay_config(&tb_cfg.architecture, &tb_cfg.harness).unwrap();
        assert_eq!(replay.harness.medeleg_mask(), 0xb3fe);
        assert_eq!(replay.harness.mideleg_mask(), 0x222);
        assert_eq!(replay.harness.mie_mask(), 0xaaa);
        assert!(!replay.harness.cbo_flush_initial_memory);
        assert_eq!(
            tb_cfg.architecture["symbolic_registers"]["medeleg"]["pin_mask"].as_str(),
            Some("0xffffffffffff4c01")
        );
        assert_eq!(
            tb_cfg.architecture["symbolic_registers"]["mideleg"]["pin_mask"].as_str(),
            Some("0xfffffffffffffddd")
        );
        assert_eq!(tb_cfg.architecture["symbolic_registers"]["mie"]["pin_mask"].as_str(), Some("0xfffffffffffff555"));
        assert_eq!(tb_cfg.architecture["clint_enabled"].as_bool(), Some(false));
        assert_eq!(tb_cfg.architecture["const_primops"]["plat_clint_size"].as_str(), Some("0x0000000000000000"));

        let mut symtab = isla_lib::ir::Symtab::new();
        let ir_source = r#"
enum zPrivilege { zMachine, zSupervisor, zUser }
struct zMisa { zbits: %bv64 }
struct zMstatus { zbits: %bv64 }
struct zMedeleg { zbits: %bv64 }
struct zMinterrupts { zbits: %bv64 }
struct zMtvec { zbits: %bv64 }
register zPC : %bv64
register zpc_reset_address : %bv64
register zmvendorid : %bv32
register zmarchid : %bv64
register zmimpid : %bv64
register zmhartid : %bv64
register zcur_privilege : %enum zPrivilege
register zmisa : %struct zMisa
register zmstatus : %struct zMstatus
register zsatp : %bv64
register zmedeleg : %struct zMedeleg
register zmideleg : %struct zMinterrupts
register zmie : %struct zMinterrupts
register zmtvec : %struct zMtvec
register zstvec : %struct zMtvec
register zmepc : %bv64
register zsepc : %bv64
val zsail_barrier : (%unit) -> %unit
"#;
        let defs: Vec<isla_lib::ir::Def<isla_lib::ir::Name, isla_lib::bitvector::b64::B64>> =
            isla_lib::ir_parser::IrParser::new()
                .parse(&mut symtab, isla_lib::ir_lexer::new_ir_lexer(ir_source))
                .unwrap();
        let type_info = isla_lib::ir::IRTypeInfo::new(&defs);
        let mut hasher = <sha2::Sha256 as sha2::Digest>::new();
        let isa_cfg = isla_lib::config::ISAConfig::<isla_lib::bitvector::b64::B64>::from_file(
            &mut hasher,
            &tb_path,
            None,
            &symtab,
            &type_info,
        )
        .unwrap();
        assert_eq!(isa_cfg.initial_constraints.len(), 5);
        assert_eq!(tb_cfg.harness["paging"]["svrsw60t59b"].as_bool(), Some(false));
        assert_eq!(tb_cfg.harness["paging"]["svnapot"].as_bool(), Some(false));
        assert_eq!(tb_cfg.harness["paging"]["svpbmt"].as_bool(), Some(false));

        let mut mismatch_cfg = PlatformConfig::load(&tb_path, Some(Path::new("/platforms"))).unwrap().unwrap();
        let mut svrsw_mismatch = toml::value::Table::new();
        svrsw_mismatch.insert("platform".into(), false.into());
        svrsw_mismatch.insert("model".into(), true.into());
        mismatch_cfg.harness["paging"]["svrsw60t59b"] = toml::Value::Table(svrsw_mismatch);
        let mismatch_platform = Platform::from_config(mismatch_cfg, &Default::default()).unwrap();
        let mismatch_isa = mismatch_platform.isa();
        let va = 0x2000_3000;
        let valid_leaf = 0x200c_0cd3;

        for (pte, exception) in [
            (valid_leaf | (1 << 59), None),
            (valid_leaf | (2 << 59), Some("E_Load_Access_Fault")),
            (valid_leaf | (3 << 59), Some("E_Load_Page_Fault")),
        ] {
            let sample = load_sample(va, Some(pte), exception);
            assert_eq!(
                mismatch_isa.generate_case(&sample).unwrap_err(),
                CaseGenerationError::UnobservableState("Svrsw60t59b".into())
            );
        }
        // 非叶 PTE（L2 根项）置位 bit 60:59 同样会导致模型与平台分歧，必须拦截。
        let mut nonleaf_sample = load_sample(va, Some(valid_leaf), Some("E_Load_Page_Fault"));
        let l2_bytes = (0x2008_0401u64 | (1 << 59)).to_le_bytes();
        for (offset, byte) in l2_bytes.into_iter().enumerate() {
            assert_eq!(nonleaf_sample.pre_memory[offset].address, 0x8020_0000 + offset as u64);
            nonleaf_sample.pre_memory[offset].value = Some(byte);
            nonleaf_sample.post_memory[offset].value = Some(byte);
        }
        assert_eq!(
            mismatch_isa.generate_case(&nonleaf_sample).unwrap_err(),
            CaseGenerationError::UnobservableState("Svrsw60t59b".into())
        );
        assert!(mismatch_isa.generate_case(&load_sample(va, Some(valid_leaf), None)).is_ok());

        let tb_platform = Platform::from_config(tb_cfg, &Default::default()).unwrap();
        let tb_isa = tb_platform.isa();
        for pte in [valid_leaf | (1 << 59), valid_leaf | (3 << 59)] {
            let sample = load_sample(va, Some(pte), Some("E_Load_Page_Fault"));
            let generated = tb_isa.generate_case(&sample).unwrap();
            assert_eq!(
                generated.expected,
                ExpectedOutcome::SyncTrap {
                    cause: 13,
                    tval: Some(va),
                    source_privilege: Privilege::User,
                    partial_checks: Default::default(),
                }
            );
            assert!(tb_platform.runner.emit_case(&generated).is_ok());
        }
    }

    #[test]
    fn physical_address_boundary_preserves_full_ppn_and_faulting_va() {
        let platform = Platform::from_config(config("vexiiriscv"), &Default::default()).unwrap();
        let isa = platform.isa();
        for (ppn, bucket, pa) in
            [(0xfffff, "outside_ram", 0xffff_f000), (0x100000, "ge_platform_leaf_ppn", 0x1_0000_0000)]
        {
            let leaf = RiscvPte::new(ppn, 0xd3).bits;
            let fault = load_sample(0x2000_3000, Some(leaf), Some("E_Load_Access_Fault"));
            assert!(isa.extract_coverage(&fault).buckets.contains(&format!(r#"[0,"PPN","{bucket}"]"#)));
            let generated = isa.generate_case(&fault).unwrap();
            assert_eq!(
                generated.expected,
                ExpectedOutcome::SyncTrap {
                    cause: 5,
                    tval: Some(0x2000_3000),
                    source_privilege: Privilege::User,
                    partial_checks: Default::default(),
                }
            );
            let asm = platform.runner.emit_case(&generated).unwrap().assembly;
            assert!(asm.contains("    li t1, 0x20003000\n    xor t1, t1, s1\n"));
            assert_eq!(
                isa.generate_case(&load_sample(0x2000_3000, Some(leaf), None)).unwrap_err(),
                CaseGenerationError::OutsideCommonRam(pa)
            );
        }

        let va = 0x1_0000_0000;
        assert_eq!(
            isa.generate_case(&load_sample(va, None, None)).unwrap_err(),
            CaseGenerationError::OutsideCommonRam(va)
        );
        let bare = isa.generate_case(&load_sample(va, None, Some("E_Load_Access_Fault"))).unwrap();
        assert_eq!(
            bare.expected,
            ExpectedOutcome::SyncTrap {
                cause: 5,
                tval: Some(va),
                source_privilege: Privilege::User,
                partial_checks: Default::default(),
            }
        );
        let asm = platform.runner.emit_case(&bare).unwrap().assembly;
        let trap = asm.split_once("payload_trap:\n").unwrap().1.split_once("payload_trap_witness_jump:").unwrap().0;
        // U 态标量访问由 M 态通过 MPRV 代理，陷入时的 MPP 必须为 3。
        assert!(trap.contains("    li t2, 3\n    bne t1, t2, fail_privilege\n"));
        assert!(trap.contains("    li t1, 0x100000000\n    xor t1, t1, s1\n"));
        assert!(trap.contains("    bnez t1, fail_tval\n"));
        let wrong = decode_exit("[VEXIIRISCV] exit=0x4985 cycles=75", "", 0, DUT, None).observation(
            "VexiiRiscv",
            &bare.expected,
            Privilege::Machine,
            json!({}),
            None,
        );
        let good = decode_exit("*** FAILED *** (tohost = 133)", "", 133, Backend::Spike, None).observation(
            "Spike",
            &bare.expected,
            Privilege::Machine,
            json!({}),
            None,
        );
        assert_eq!(wrong.failed_check.as_deref(), Some("tval"));
        assert_eq!(compare(&bare.expected, &wrong, &good), (ComparisonScope::ThreeWay, SideStatus::Ref, false));
    }

    #[test]
    fn nonleaf_pte_above_leaf_ppn_bits_preserves_access_fault_witness() {
        let platform = Platform::from_config(config("vexiiriscv"), &Default::default()).unwrap();
        let isa = platform.isa();
        let va = 0x2000_3000u64;
        let nonleaf_high = RiscvPte::new(0x10_0000, 0x01).bits;
        let mut sample = load_sample(va, Some(0x200c_0cd3), Some("E_Load_Access_Fault"));
        // 替换 L2 非叶项 (0x8020_0000) 为 PPN=0x10_0000 (>= 2^20)，移除后续 L1/L0 字节以模拟根表之后直接触发访问异常。
        sample.pre_memory.retain(|cell| (0x8020_0000..0x8020_0008).contains(&cell.address));
        for (offset, byte) in nonleaf_high.to_le_bytes().into_iter().enumerate() {
            assert_eq!(sample.pre_memory[offset].address, 0x8020_0000 + offset as u64);
            sample.pre_memory[offset].value = Some(byte);
        }
        sample.post_memory = sample.pre_memory.clone();

        let generated = isa.generate_case(&sample).unwrap();
        assert_eq!(
            generated.expected,
            ExpectedOutcome::SyncTrap {
                cause: 5,
                tval: Some(va),
                source_privilege: Privilege::User,
                partial_checks: Default::default(),
            }
        );
        let asm = platform.runner.emit_case(&generated).unwrap().assembly;
        assert!(asm.contains("    li t1, 0x20003000\n    xor t1, t1, s1\n"));

        // S 态分支跳转到该高 PPN 非叶 PTE 覆盖的地址时，Landing 应识别为取指访问异常 (cause=1)。
        let mut jump_case = case("vexiiriscv", &[0x67, 0x80, 0, 0]);
        jump_case.riscv_mut().privilege = Privilege::Supervisor;
        jump_case.riscv_mut().satp = (8u64 << 60) | 0x80200;
        let l2_fetch_slot = 0x8020_0000u64;
        jump_case.memory_writes = vec![
            crate::isarch::isa::MemoryWrite {
                address: l2_fetch_slot,
                value: nonleaf_high,
                expected_value: nonleaf_high,
            },
            crate::isarch::isa::MemoryWrite {
                address: 0x8020_0010,
                value: RiscvPte::new(0x80000, 0xcb).bits,
                expected_value: RiscvPte::new(0x80000, 0xcb).bits,
            },
        ];
        jump_case.expected =
            ExpectedOutcome::Retired { next_pc: va, post_privilege: Privilege::Supervisor, checks: Default::default() };
        let jump_asm = platform.runner.emit_case(&jump_case).unwrap().assembly;
        assert!(
            jump_asm.contains("    li t1, 0x20003000\n    bne s2, t1, fail_observation\n    li a0, 64\n    li t1, 1\n")
        );
    }

    #[test]
    fn native_mmio_requires_a_unique_complete_record_and_matching_status() {
        let native = |log, status| match status {
            0 => decode_exit(log, "", status, DUT, None),
            _ => decode_exit("", log, status, DUT, None),
        };
        assert_eq!(
            decode_exit("", "[VEXIIRISCV] exit=0x40 cycles=9", 0, DUT, None),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] timeout cycles=1000000", "", 124, DUT, None),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "[VEXIIRISCV] timeout cycles=1000000", 0, DUT, None),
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
            decode_exit(log, "", 0, DUT, None).observation("VexiiRiscv", &expected, Privilege::Machine, json!({}), None)
        };
        let spike = |log| {
            decode_exit(log, "", 64, Backend::Spike, None).observation(
                "Spike",
                &expected,
                Privilege::Machine,
                json!({}),
                None,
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
        assert_eq!(decode_exit("%Error: Assertion failed", "", -6, DUT, None), Outcome::Unobserved(Failure::Assertion));
        assert_eq!(
            decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "", -9, DUT, None),
            Outcome::Unobserved(Failure::Signal)
        );
        assert_eq!(
            decode_exit("*** FAILED *** (tohost = 64)", "", 0, Backend::Spike, None),
            Outcome::Unobserved(Failure::InvalidExit)
        );
        assert_eq!(
            decode_exit("[VEXIIRISCV] exit=0x40 cycles=9", "", 64, Backend::Spike, None),
            Outcome::Unobserved(Failure::InvalidExit)
        );
    }
}
