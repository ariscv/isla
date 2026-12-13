use super::super::{
    build_elf,
    htif::{decode_exit, Failure, Outcome},
};
use super::*;
use crate::isarch::fuzz::platform::Platform;
use serde_json::json;

fn config() -> PlatformConfig {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_cva6.toml");
    PlatformConfig::load(&path, None).unwrap().unwrap()
}

#[test]
fn validates_hardware_limits_and_current_main_profile() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_cva6_rva20s64.toml");
    let current = PlatformConfig::load(&path, None).unwrap().unwrap();
    assert_eq!(current.architecture["symbolic_registers"]["misa"]["pin_value"].as_str(), Some("0x800000000014112d"));
    assert_eq!(current.harness["csr_init"]["misa"]["reference"].as_str(), Some("0x800000000014112d"));
    assert!(current
        .dut
        .executable
        .ends_with("profile_rva20s64/elab/sim_rtl_verilator_testharness/Variane_testharness"));
    Platform::from_config(current, &CliOverrides::default()).unwrap();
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
    assert_eq!(decode_exit(retired, 64, Backend::Cva6), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 17472) after 521 cycles", 64, Backend::Cva6),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 130) after 335 cycles", 130, Backend::Cva6),
        Outcome::Observed { code: 130, failed_check: None }
    );
    assert_eq!(
        decode_exit("program.elf *** FAILED *** (tohost = 2147483647) after 2000014 cycles", 255, Backend::Cva6),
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
        assert_eq!(decode_exit(log, status, Backend::Cva6), Outcome::Unobserved(Failure::InvalidExit));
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

#[test]
fn validates_payload_and_htif_before_execution() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = Cva6Runner::from_config(Arc::new(config()), &CliOverrides::default()).unwrap();
    let sample: Sample = serde_json::from_value(json!({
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
    let case = platform.isa().generate_case(&sample).unwrap();
    let mut prepared = runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("    mret\n"));
    assert!(prepared.assembly.contains("    ld t1, 16(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd"));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("cva6-elf-{}-{nonce}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let build = |program: &PreparedCase| build_elf(program, &platform.tools, &dir, None).unwrap();
    let mut artifact = build(&prepared);
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(runner.verify_elf(&artifact, &case), Ok(()));
    let invalid_store = PreparedCase {
        assembly: prepared.assembly.replace("htif_store:\n    sd a1, 0(t0)", "htif_store:\n    sd zero, 0(t0)"),
        linker: prepared.linker.clone(),
        ..prepared
    };
    assert_eq!(runner.verify_elf(&build(&invalid_store), &case).unwrap_err(), "CVA6 ELF 的 HTIF 出口写入指令不正确");
    artifact.symbols.remove("tohost");
    assert_eq!(runner.verify_elf(&artifact, &case).unwrap_err(), "CVA6 ELF 缺少符号 tohost");
    prepared.assembly = prepared.assembly.replace("tohost: .dword 0", "tohost: .dword 1");
    assert_eq!(
        runner.verify_elf(&build(&prepared), &case).unwrap_err(),
        "CVA6 ELF 的 tohost/fromhost 对齐、间距或初值错误"
    );
    prepared.assembly = prepared.assembly.replace("after_test:\n", "after_test:\n    j _exit\n");
    assert_eq!(runner.verify_elf(&build(&prepared), &case).unwrap_err(), "ELF 顺序出口缺少 ecall 指令");
    fs::remove_dir_all(dir).unwrap();
}
