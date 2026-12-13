use super::*;
use std::path::PathBuf;

fn config(name: &str) -> PlatformConfig {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/riscv64_{name}.toml"));
    PlatformConfig::load(&file, Some(Path::new("/platforms"))).unwrap().unwrap()
}

#[test]
fn chipyard_dual_config() {
    for (name, dut, simulator, writable, misa) in [
        (
            "rocket",
            "Rocket",
            "/platforms/chipyard/sims/verilator/simulator-chipyard.harness-RocketConfig",
            true,
            "0x8000000000940100",
        ),
        (
            "boom",
            "BOOM",
            "/platforms/chipyard/sims/verilator/simulator-chipyard.harness-SmallBoomV3Config",
            false,
            "0x800000000014112d",
        ),
    ] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        let settings = platform.config();
        assert_eq!(settings.isa, "riscv64");
        assert_eq!(settings.runner, "chipyard");
        assert_eq!(settings.dut.name, dut);
        assert_eq!(settings.dut.executable, PathBuf::from(simulator));
        assert_eq!(settings.reference.executable, PathBuf::from("/platforms/spike/bin/spike"));
        assert_eq!(settings.architecture["const_primops"]["sys_pmp_usable_count"].as_str(), Some("8 : %i64"));
        assert_eq!(settings.architecture["const_primops"]["sys_enable_writable_misa"].as_bool(), Some(writable));
        assert_eq!(settings.architecture["symbolic_registers"]["misa"]["pin_value"].as_str(), Some(misa));
    }
}

fn addi() -> Sample {
    serde_json::from_value(json!({
        "schema_version":1,"sample_id":7,"mode":"test","path_signature":0,"class_id":null,"truncated":false,
        "pre_registers":{
            "$encoding":{"bits":"00000000000100001000000110010011"},
            "PC":{"bits":format!("{:064b}",0x80001000u64)},
            "nextPC":{"bits":format!("{:064b}",0x80001004u64)},
            "x1":{"bits":format!("{:064b}",41)},
            "mstatus":{"struct":{"bits":{"bits":format!("{:064b}",0xa00000000u64)}}},
            "cur_privilege":{"enum":"Machine"}
        },
        "post_registers":{"x3":{"bits":format!("{:064b}",42)},"nextPC":{"bits":format!("{:064b}",0x80001004u64)},"cur_privilege":{"enum":"Machine"}},
        "checks":{"written_registers":["x3"]},"isa_state":{"$instruction":"addi x3, x1, 1"},
        "pre_memory":[],"post_memory":[],"result":{"ctor":"Retire_Success","value":{"unit":true}},"ret_val":"Retire_Success(())"
    })).unwrap()
}

#[test]
fn chipyard_user_entry_covers_dram_with_30_bit_pmpaddr() {
    let platform = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let mut sample = addi();
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    sample.post_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    let case = platform.isa().generate_case(&sample).unwrap();
    let prepared = platform.runner.emit_case(&case).unwrap();
    assert!(prepared
        .assembly
        .contains("    li t0, 0x3fffffff\n    csrw pmpaddr0, t0\n    li t0, 0x1f\n    csrw pmpcfg0, t0"));
    assert!(prepared.assembly.contains("    mret\n"));
}

#[test]
fn chipyard_checks_payload_and_mailboxes() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let case = platform.isa().generate_case(&addi()).unwrap();
    let prepared = platform.runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("    ld t1, 24(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd"));
    assert!(prepared.assembly.contains("    li a1, 1\n    sd a1, 0(t0)"));
    let directory = std::env::temp_dir().join(format!("chipyard-elf-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let mut artifact = build_elf(&prepared, &platform.tools, &directory, None).unwrap();
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(artifact.symbols["after_test"], 0x80001004);
    assert_eq!(platform.runner.verify_elf(&artifact, &case), Ok(()));
    let image = std::fs::read(&artifact.elf).unwrap();
    let mut invalid = image.clone();
    let parsed = goblin::elf::Elf::parse(&image).unwrap();
    let mailbox = parsed.program_headers.iter().find(|p| p.p_paddr == artifact.symbols["tohost"]).unwrap();
    invalid[mailbox.p_offset as usize] = 1;
    std::fs::write(&artifact.elf, invalid).unwrap();
    assert_eq!(
        platform.runner.verify_elf(&artifact, &case).unwrap_err(),
        "ELF 的 tohost/fromhost 位置、间距或初值错误"
    );
    std::fs::write(&artifact.elf, image).unwrap();
    artifact.symbols.insert("fromhost".into(), 0x80001000);
    assert_eq!(
        platform.runner.verify_elf(&artifact, &case).unwrap_err(),
        "ELF 的 tohost/fromhost 位置、间距或初值错误"
    );
    artifact.symbols.remove("tohost");
    assert_eq!(platform.runner.verify_elf(&artifact, &case).unwrap_err(), "HTIF ELF 缺少 tohost/fromhost");
    let bypass = runners::PreparedCase {
        assembly: prepared.assembly.replacen("after_test:\n", "after_test:\n    j _exit\n", 1),
        ..prepared
    };
    let artifact = build_elf(&bypass, &platform.tools, &directory, None).unwrap();
    assert_eq!(platform.runner.verify_elf(&artifact, &case).unwrap_err(), "跳转绕过出口检查");
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
#[ignore = "需要本机 Rocket、BOOM Verilator 与 Spike"]
fn chipyard_real_backends_reject_incorrect_writeback() {
    let assets = PathBuf::from(std::env::var_os("ISLA_CHIPYARD_PLATFORM_DIR").unwrap());
    let output = std::env::temp_dir().join(format!("chipyard-negative-{}", std::process::id()));
    let mut sample = addi();
    // addi x3,x1,1 在 x1=41 时写回 42。故意给出错误后态，验证正常退出不会被误判为一致。
    sample.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}",43)}));
    for name in ["rocket", "boom"] {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/riscv64_{name}.toml"));
        let config = PlatformConfig::load(&file, Some(&assets)).unwrap().unwrap();
        let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
        let result =
            platform.run_case(&output.join(name), 0, &sample, &AtomicBool::new(false), &FeedbackSelection::None);
        let observation = result.observation;
        assert_eq!(observation.status, RunStatus::Completed);
        assert_eq!(observation.bucket, "dut!=expected");
        assert!(!observation.agree);
        assert_eq!(observation.dut.failed_check.as_deref(), Some("rd"));
        assert_eq!(observation.reference.failed_check.as_deref(), Some("rd"));
    }
    std::fs::remove_dir_all(output).unwrap();
}
