use super::super::{
    build_elf,
    spike::{decode_exit, Failure, Outcome},
};
use super::*;
use crate::isarch::fuzz::platform::Platform;
use crate::isarch::isa::riscv::{Riscv64Isa, RiscvPte};
use serde_json::json;

fn config() -> PlatformConfig {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_cva6.toml");
    PlatformConfig::load(&path, None).unwrap().unwrap()
}

fn main_config() -> PlatformConfig {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_cva6_rva20s64.toml");
    PlatformConfig::load(&path, None).unwrap().unwrap()
}

#[test]
fn validates_hardware_limits_and_current_main_profile() {
    let current = main_config();
    assert_eq!(current.architecture["symbolic_registers"]["misa"]["pin_value"].as_str(), Some("0x800000000014112d"));
    assert_eq!(current.harness["csr_init"]["misa"]["reference"].as_str(), Some("0x800000000014112d"));
    assert!(current
        .dut
        .executable
        .ends_with("profile_rva20s64/elab/sim_rtl_verilator_testharness/Variane_testharness"));
    Platform::from_config(current, &CliOverrides::default()).unwrap();
    let mut mismatch = config();
    mismatch.harness["csr_init"]["misa"]["reference"] = "0x800000000014112d".into();
    assert!(Cva6Runner::from_config(Arc::new(mismatch), &CliOverrides::default()).is_err());
    let mut invalid = config();
    invalid.harness["reserved"] = toml::Value::Array(vec![0x80000000i64.into(), 0x81000000i64.into()]);
    assert_eq!(
        Cva6Runner::from_config(Arc::new(invalid), &CliOverrides::default()).err().as_deref(),
        Some("CVA6 测试窗口必须从 DRAM 起点开始且完全位于预装载范围内")
    );
    for limit in [0, 4294967295, 4294967296] {
        let overrides = CliOverrides { max_cycles: Some(limit), ..Default::default() };
        assert_eq!(
            Cva6Runner::from_config(Arc::new(config()), &overrides).err().as_deref(),
            Some("CVA6 的周期限额或进程超时无效")
        );
    }
}

#[test]
fn cva6_exit_requires_unique_marker_and_matching_process_status() {
    let retired = "program.elf *** FAILED *** (tohost = 64) after 326 cycles";
    assert_eq!(decode_exit(retired, "", 64, Backend::Cva6, None), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 17472) after 521 cycles", "", 64, Backend::Cva6, None),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 130) after 335 cycles", "", 130, Backend::Cva6, None),
        Outcome::Observed { code: 130, failed_check: None }
    );
    assert_eq!(
        decode_exit(
            "program.elf *** FAILED *** (tohost = 2147483647) after 2000014 cycles",
            "",
            255,
            Backend::Cva6,
            None,
        ),
        Outcome::Unobserved(Failure::CycleLimit)
    );
    for (log, status) in [
        (retired, 0),
        ("", 64),
        ("*** FAILED *** (tohost = 64)", 64),
        ("program.elf *** SUCCESS *** (tohost = 0) after 326 cycles", 0),
        ("program.elf *** FAILED *** (tohost = 320) after 326 cycles", 64),
        (&format!("{retired}\n{retired}"), 64),
    ] {
        assert_eq!(decode_exit(log, "", status, Backend::Cva6, None), Outcome::Unobserved(Failure::InvalidExit));
    }
}

#[test]
fn rvfi_checks_store_pc_mailbox_and_full_check_code() {
    let trace = "3 0x0000000080002000 (0x00b2b023) mem 0x0000000080004000 0x0000000000008881\n";
    assert!(verify_store(trace, 0x80002000, 0x80004000, 17472));
    assert!(!verify_store(trace, 0x80002000, 0x80004000, 64));
    assert!(!verify_store(trace, 0x80002004, 0x80004000, 17472));
    assert!(!verify_store(trace, 0x80002000, 0x80004008, 17472));
    assert!(!verify_store(&trace.repeat(2), 0x80002000, 0x80004000, 17472));
}

fn sample() -> Sample {
    let mut sample: Sample = serde_json::from_value(json!({
        "schema_version":1,"sample_id":37,"mode":"test","path_signature":0,"class_id":null,"truncated":false,
        "pre_registers":{
            "$encoding":{"bits":"00000000000100001000000100010011"},
            "PC":{"bits":format!("{:064b}",0x80001000u64)}, "nextPC":{"bits":format!("{:064b}",0x80001004u64)},
            "x1":{"bits":format!("{:064b}",41)}, "cur_privilege":{"enum":"User"},
            "mstatus":{"struct":{"bits":{"bits":format!("{:064b}",0xa00000000u64)}}}
        },
        "post_registers":{"x2":{"bits":format!("{:064b}",42)},"nextPC":{"bits":format!("{:064b}",0x80001004u64)},
            "cur_privilege":{"enum":"User"}},
        "checks":{"written_registers":["x2"]},"isa_state":{"$instruction":"addi x2, x1, 1"},
        "pre_memory":[],"post_memory":[],"result":{"ctor":"Retire_Success","value":{"unit":true}},
        "ret_val":"Retire_Success(())"
    }))
    .unwrap();
    let mut cfg = vec![json!({"struct":{"bits":{"bits":"00000000"}}}); 64];
    let mut addr = vec![json!({"bits":"0".repeat(64)}); 64];
    cfg[0]["struct"]["bits"]["bits"] = json!("00011100");
    addr[0]["bits"] = json!(format!("{:064b}", 0x200005ff));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":addr}));
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":cfg}));
    sample
}

#[test]
fn validates_payload_and_htif_before_execution() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = Cva6Runner::from_config(Arc::new(config()), &CliOverrides::default()).unwrap();
    let sample = sample();
    let case = platform.isa().generate_case(&sample).unwrap();
    let prepared = runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("    mret\n"));
    assert!(prepared.assembly.contains("    ld t1, 16(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd"));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("cva6-elf-{}-{nonce}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let build = |program: &PreparedCase| build_elf(program, &platform.tools, &dir, None).unwrap();
    let mut artifact = build(&prepared);
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(runner.verify_elf(&artifact, &case), Ok(()));
    let invalid_jump = PreparedCase {
        assembly: prepared.assembly.replace("checked_exit:\n    j _exit", "checked_exit:\n    nop"),
        linker: prepared.linker.clone(),
        ..prepared
    };
    assert!(runner.verify_elf(&build(&invalid_jump), &case).unwrap_err().contains("直接跳转"));
    let invalid_store = PreparedCase {
        assembly: prepared.assembly.replace("htif_store:\n    sd a1, 0(t0)", "htif_store:\n    sd zero, 0(t0)"),
        linker: prepared.linker.clone(),
        ..prepared
    };
    assert_eq!(runner.verify_elf(&build(&invalid_store), &case).unwrap_err(), "CVA6 ELF 的 HTIF 出口写入指令不正确");
    artifact.symbols.remove("tohost");
    assert_eq!(runner.verify_elf(&artifact, &case).unwrap_err(), "CVA6 ELF 缺少符号 tohost/fromhost");
    let bad_tohost = PreparedCase {
        assembly: prepared.assembly.replace("tohost: .dword 0", "tohost: .dword 1"),
        linker: prepared.linker.clone(),
        ..prepared
    };
    assert_eq!(
        runner.verify_elf(&build(&bad_tohost), &case).unwrap_err(),
        "ELF 的 tohost/fromhost 位置、间距或初值错误"
    );
    let bad_fallthrough =
        PreparedCase { assembly: prepared.assembly.replace("after_test:\n", "after_test:\n    j _exit\n"), ..prepared };
    assert_eq!(runner.verify_elf(&build(&bad_fallthrough), &case).unwrap_err(), "ELF 顺序出口缺少 ecall 指令");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn signal_overrides_valid_exit_marker() {
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 64) after 326 cycles", "", -15, Backend::Cva6, None),
        Outcome::Unobserved(Failure::Signal)
    );
    assert_eq!(
        decode_exit("*** FAILED *** (tohost = 64)", "", -9, Backend::Spike, None),
        Outcome::Unobserved(Failure::Signal)
    );
    let dir = std::env::temp_dir().join(format!(
        "cva6-signal-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    fs::create_dir(&dir).unwrap();
    let mut command = Command::new("sh");
    command.args(["-c", "echo 'program.elf *** FAILED *** (tohost = 64) after 326 cycles'; kill -TERM $$"]);
    let (outcome, evidence, _) = spike::run_side(
        &mut command,
        &dir,
        &std::sync::atomic::AtomicBool::new(false),
        Duration::from_secs(5),
        Backend::Cva6,
        false,
    )
    .unwrap();
    assert_eq!(outcome, Outcome::Unobserved(Failure::Signal));
    assert_eq!(evidence["process"]["signal"], 15);
    assert!(evidence["process"]["exit_code"].is_null());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn payload_trap_checks_saved_mpp_and_rejects_wrong_privilege() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = Cva6Runner::from_config(Arc::new(config()), &CliOverrides::default()).unwrap();
    for (privilege, insn, mpp) in
        [("User", 0x0000000bu32, 0), ("Supervisor", 0x0000000b, 1), ("Machine", 0x0000000b, 3), ("User", 0x0000b103, 3)]
    {
        let mut input = sample();
        input.pre_registers.insert("cur_privilege".into(), json!({"enum":privilege}));
        input.pre_registers.insert("$encoding".into(), json!({"bits":format!("{insn:032b}")}));
        input.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
        input.checks = Default::default();
        let case = platform.isa().generate_case(&input).unwrap();
        let program = runner.emit_case(&case).unwrap();
        let trap = program
            .assembly
            .split_once("payload_trap:\n")
            .unwrap()
            .1
            .split_once("payload_trap_witness_jump:")
            .unwrap()
            .0;
        assert!(trap.contains(&format!(
            "ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {mpp}\n    bne t1, t2, fail_privilege"
        )));
        let wrong =
            decode_exit("program.elf *** FAILED *** (tohost = 19842) after 326 cycles", "", 130, Backend::Cva6, None);
        let correct = decode_exit("*** FAILED *** (tohost = 130)", "", 130, Backend::Spike, None);
        let result = spike::finish_pair(
            &runner.config,
            &input,
            &case,
            EntryMode::Mprv,
            Instant::now(),
            String::new(),
            (wrong, json!({})),
            (correct, json!({})),
        )
        .unwrap();
        assert_eq!(result.dut.failed_check.as_deref(), Some("privilege"));
        assert!(matches!(
            result.dut.outcome,
            crate::isarch::fuzz::platform::observation::ObservedSideOutcome::SyncTrap { source_priv: None, .. }
        ));
        assert!(!result.agree);
    }
}

#[test]
fn pmp_checks_only_eight_entries_and_forbids_na4() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = Cva6Runner::from_config(Arc::new(config()), &CliOverrides::default()).unwrap();
    let mut input = sample();
    let mut cfg = vec![json!({"struct":{"bits":{"bits":"00000000"}}}); 64];
    let mut addr = vec![json!({"bits":"0".repeat(64)}); 64];
    for (index, value, address, valid) in [
        (7, 0x1f, 0x003f_ffff_ffff_ffffu64, true),
        (7, 0x17, 0, false),
        (0, 0x1a, 0, false),
        (0, 0x60, 0, false),
        (7, 0, 1 << 54, false),
        (8, 0x1f, 0, false),
        (63, 0, 1, false),
    ] {
        cfg[index]["struct"]["bits"]["bits"] = json!(format!("{value:08b}"));
        addr[index]["bits"] = json!(format!("{address:064b}"));
        input.pre_registers.insert("pmpcfg_n".into(), json!({"vector":cfg}));
        input.pre_registers.insert("pmpaddr_n".into(), json!({"vector":addr}));
        let case = platform.isa().generate_case(&input);
        if valid {
            let case = case.unwrap();
            assert_eq!(case.riscv().pmp_entries.len(), 8);
            let asm = runner.emit_case(&case).unwrap().assembly;
            assert!(asm.contains("csrw pmpaddr7, t0"));
            assert!(!asm.contains("csrw pmpaddr8, t0"));
        } else {
            assert!(case.is_err(), "{index} / {value:#x}");
        }
        cfg[index]["struct"]["bits"]["bits"] = json!("00000000");
        addr[index]["bits"] = json!("0".repeat(64));
    }
    input.pre_registers.remove("pmpaddr_n");
    assert!(platform.isa().generate_case(&input).is_err());
    let mut invalid = config();
    invalid.architecture["const_primops"]["sys_pmp_usable_count"] = "65 : %i64".into();
    assert!(Riscv64Isa::replay_config(&invalid.architecture, &invalid.harness).is_err());
}

#[test]
fn paging_and_misa_follow_rtl_profile() {
    for (mut cfg, napot, misa) in [(config(), true, "0x800000000014112f"), (main_config(), false, "0x800000000014112d")]
    {
        let replay = Riscv64Isa::replay_config(&cfg.architecture, &cfg.harness).unwrap();
        let paging = replay.paging.unwrap();
        if napot {
            assert_eq!(paging.asid_bits, 16);
        }
        assert_eq!(paging.pte_kind(&RiscvPte { bits: 0x8000000000002003 }, 0, 0), (!napot, false));
        assert_eq!(paging.pte_kind(&RiscvPte { bits: 0x8000000000001003 }, 0, 0), (true, false));
        assert_eq!(paging.pte_kind(&RiscvPte { bits: 0x8000000000002003 }, 1, 0), (true, false));
        assert_eq!(cfg.harness["csr_init"]["misa"]["reference"].as_str(), Some(misa));
        cfg.harness["paging"]["svnapot"]["model"] = (!napot).into();
        assert!(Cva6Runner::from_config(Arc::new(cfg), &CliOverrides::default()).is_err());
    }
}

#[test]
fn rejects_unreplayable_csr_values_and_misa_writes() {
    for (cfg, shared) in [(config(), true), (main_config(), false)] {
        let runner = Cva6Runner::from_config(Arc::new(cfg), &CliOverrides::default()).unwrap();
        let platform =
            Platform::from_config(if shared { config() } else { main_config() }, &CliOverrides::default()).unwrap();
        // 后续需要在 M 态直接读写 misa。
        let mut input = sample();
        for state in [&mut input.pre_registers, &mut input.post_registers] {
            state.insert("cur_privilege".into(), json!({"enum":"Machine"}));
        }
        let mut case = platform.isa().generate_case(&input).unwrap();
        for status in [
            0xa00008000u64,
            0xa00000600,
            0xa00001000,
            0xa00006000,
            0x8000000a00000000,
            0xa00000040,
            0xa00800000,
            0x4a00000000,
        ] {
            case.riscv_mut().status = status;
            assert!(runner.emit_case(&case).is_err(), "{status:#x}");
        }
        for status in [0xa00000000, 0xa00002000, 0xa00004000, 0x8000000a00006000] {
            case.riscv_mut().status = status;
            runner.emit_case(&case).unwrap();
        }
        case.riscv_mut().csrs.insert("senvcfg".into(), 2);
        assert!(runner.emit_case(&case).is_err());
        case.riscv_mut().csrs.insert("senvcfg".into(), 1);
        assert_eq!(runner.emit_case(&case).is_err(), shared);
        case.riscv_mut().csrs.insert("senvcfg".into(), 0);
        let misa = if shared { 0x800000000014112fu64 } else { 0x800000000014112d };
        case.riscv_mut().csrs.insert("misa".into(), misa);
        case.riscv_mut().post_values.insert("misa".into(), json!({"struct":{"bits":{"bits":format!("{misa:064b}")}}}));
        for word in [0x30109073u32, 0x30105073, 0x3010e073, 0x3010b073] {
            case.instruction_bytes = word.to_le_bytes().to_vec();
            assert!(runner.emit_case(&case).is_err());
        }
        case.instruction_bytes = 0x30102173u32.to_le_bytes().to_vec();
        runner.emit_case(&case).unwrap();
        case.instruction_bytes = 0x4000f133u32.to_le_bytes().to_vec(); // andn
        assert_eq!(runner.emit_case(&case).is_ok(), shared);
        case.riscv_mut().csrs.insert("misa".into(), 0x800000000034112f);
        assert!(runner.emit_case(&case).is_err());
    }
}

#[test]
fn cva6_advertises_and_captures_dut_native_perf_only_when_enabled() {
    use crate::isarch::fuzz::{difftest::SIGNAL_TEST_LOCK, FeedbackSelection};
    use std::os::unix::fs::PermissionsExt;

    let _signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("cva6-perf-{}-{nonce}", std::process::id()));
    fs::create_dir(&dir).unwrap();

    let mut cfg = config();
    cfg.dut.executable = dir.join("mock_cva6");
    cfg.reference.executable = dir.join("mock_spike");
    cfg.dut.verilator_coverage = false;
    let cfg = Arc::new(cfg);
    let runner = Cva6Runner::from_config(Arc::clone(&cfg), &CliOverrides::default()).unwrap();
    assert_eq!(runner.supported_feedback(), vec!["dut_native_perf"]);

    let mut cov_cfg = config();
    cov_cfg.dut.verilator_coverage = true;
    let cov_runner = Cva6Runner::from_config(Arc::new(cov_cfg), &CliOverrides::default()).unwrap();
    assert_eq!(cov_runner.supported_feedback(), vec!["dut_native_perf", "verilator_cov"]);

    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let input = sample();
    let case = platform.isa().generate_case(&input).unwrap();
    let elf_path = dir.join("program.elf");
    fs::write(&elf_path, b"\x7fELF").unwrap();
    let tohost = 0x8000_4000u64;
    let htif_store = 0x8000_2000u64;
    let artifact = BuiltArtifact {
        elf: elf_path,
        elf_sha256: String::new(),
        symbols: BTreeMap::from([("tohost".into(), tohost), ("htif_store".into(), htif_store)]),
        build_command: vec![],
    };

    fs::write(
        &cfg.dut.executable,
        format!(
            "#!/bin/sh\nprintf '3 0x{htif_store:016x} (0x00b2b023) mem 0x{tohost:016x} 0x0000000000000081\\n' > trace_rvfi_hart_00.dasm\n\
             printf 'program.elf *** FAILED *** (tohost = 64) after 3687 cycles\\n*** [rvfi_tracer] INFO: Simulation terminated after       3675 cycles!\\n'\n\
             exit 64\n"
        ),
    )
    .unwrap();
    fs::set_permissions(&cfg.dut.executable, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(&cfg.reference.executable, "#!/bin/sh\nprintf '*** FAILED *** (tohost = 64)\\n'\nexit 64\n").unwrap();
    fs::set_permissions(&cfg.reference.executable, fs::Permissions::from_mode(0o700)).unwrap();

    for (name, feedback, expected_cycles) in
        [("enabled", FeedbackSelection::All, Some(3687)), ("disabled", FeedbackSelection::None, None)]
    {
        let run_dir = dir.join(name);
        fs::create_dir(&run_dir).unwrap();
        let stop = std::sync::atomic::AtomicBool::new(false);
        let res = runner.execute(
            &input,
            &case,
            &artifact,
            &run_dir,
            ExecutionRequest { submit_index: 0, stop: &stop, feedback: &feedback },
        );
        assert!(res.observation.agree, "run {name} failed: {:?}", res.observation);
        assert_eq!(res.perf_counters.get("hardware_cycles").copied(), expected_cycles);
    }

    fs::remove_dir_all(dir).unwrap();
}
