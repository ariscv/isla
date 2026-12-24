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

#[test]
fn chipyard_tsi_putchar_evidence_config_and_emit() {
    let sample = addi();

    // Default (omitted / false) emits HTIF SYS_write evidence_write/evidence_text.
    let default_platform = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let default_case = default_platform.isa().generate_case(&sample).unwrap();
    let default_asm = default_platform.runner.emit_case(&default_case).unwrap().assembly;
    assert!(default_asm.contains("evidence_write:"));
    assert!(default_asm.contains("evidence_text:"));
    assert!(!default_asm.contains("0x0101000000000000"));

    // tsi_putchar_evidence = true omits evidence_write/evidence_text and emits 0x0101 putchar loop + trailing poll.
    let mut putchar_cfg = config("boom");
    putchar_cfg.runner_config.insert("tsi_putchar_evidence".into(), toml::Value::Boolean(true));
    let putchar_platform = Platform::from_config(putchar_cfg, &CliOverrides::default()).unwrap();
    let putchar_case = putchar_platform.isa().generate_case(&sample).unwrap();
    let putchar_asm = putchar_platform.runner.emit_case(&putchar_case).unwrap().assembly;
    assert!(!putchar_asm.contains("evidence_write:"));
    assert!(!putchar_asm.contains("evidence_text:"));
    assert!(putchar_asm.contains("li s8, 0x0101000000000000"));
    assert!(putchar_asm.contains("4:  ld t2, 0(s7)\n    bnez t2, 4b\nevidence_done:"));

    // Non-boolean tsi_putchar_evidence must be rejected explicitly.
    let mut bad_cfg = config("boom");
    bad_cfg.runner_config.insert("tsi_putchar_evidence".into(), toml::Value::String("true".into()));
    let err = Platform::from_config(bad_cfg, &CliOverrides::default()).err().unwrap();
    assert!(err.contains("tsi_putchar_evidence"), "unexpected error: {err}");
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
fn chipyard_跳过非确定写回并拒绝非确定落点() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = addi();
    sample.post_registers.insert("x4".into(), json!({"bits":format!("{:064b}", 99)}));
    sample.checks.written_registers.insert("x4".into());
    sample.checks.nondeterministic_registers.insert("x4".into());
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(assembly.contains("    ld t1, 24(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd"));
    assert!(!assembly.contains("    ld t1, 32(t0)\n    li t2, 0x63"));
    let output = std::env::temp_dir().join(format!("chipyard-pc-{}", std::process::id()));
    for (index, name) in ["PC", "nextPC", "cur_privilege"].into_iter().enumerate() {
        let mut invalid = sample.clone();
        invalid.checks.nondeterministic_registers.insert(name.into());
        assert_eq!(
            platform.isa().generate_case(&invalid).unwrap_err(),
            CaseGenerationError::UnobservableState(name.into())
        );
        let result = platform.run_case(&output, index, &invalid, &AtomicBool::new(false), &FeedbackSelection::None);
        assert_eq!(result.observation.bucket, "unreplayable");
    }
    std::fs::remove_dir_all(output).unwrap();
}

#[test]
fn chipyard_非确定寄存器不影响异常原因和地址取证() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = user_instruction(0x0000c183, "lbu x3, 0(x1)");
    sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
    sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":{"bits":format!("{:064b}",0x80100000u64)},
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Load_Access_Fault","value":{"unit":true}}
    }}});
    sample.post_registers.insert("x4".into(), json!({"bits":format!("{:064b}",99)}));
    sample.checks.preserved_registers.insert("x4".into());
    sample.checks.nondeterministic_registers.insert("x4".into());
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(!assembly.contains("    ld t1, 32(t0)\n    li t2, 0x63"));
    assert!(assembly.contains("    li t1, 5\n    xor a2, s0, t1"));
    assert!(assembly.contains("    li t1, 0x80100000\n    xor t1, t1, s1"));
    assert!(assembly.contains("    bnez t1, fail_tval"));
}

fn csr_sample(word: u32, instruction: &str, privilege: &str, rd: u64) -> Sample {
    serde_json::from_value(json!({
        "schema_version":1,"sample_id":8,"mode":"test","path_signature":0,"class_id":null,"truncated":false,
        "pre_registers":{
            "$encoding":{"bits":format!("{word:032b}")},
            "PC":{"bits":format!("{:064b}",0x80001000u64)},
            "nextPC":{"bits":format!("{:064b}",0x80001004u64)},
            "mstatus":{"struct":{"bits":{"bits":format!("{:064b}",0x8000_000a_0000_6000u64)}}},
            "cur_privilege":{"enum":privilege},
            "scounteren":{"bits":format!("{:064b}",7)}, "mcounteren":{"bits":format!("{:064b}",7)},
            "senvcfg":{"bits":format!("{:064b}",1)}, "mcountinhibit":{"bits":format!("{:064b}",1)},
            "fcsr":{"bits":"00010101"}
        },
        "post_registers":{"x3":{"bits":format!("{rd:064b}")},"nextPC":{"bits":format!("{:064b}",0x80001004u64)},"cur_privilege":{"enum":privilege}},
        "checks":{"written_registers":["x3"]},"isa_state":{"$instruction":instruction},
        "pre_memory":[],"post_memory":[],"result":{"ctor":"Retire_Success","value":{"unit":true}},"ret_val":"Retire_Success(())"
    })).unwrap()
}

#[test]
fn boom_bare_satp_asid_is_checked_before_payload() {
    let platform = Platform::from_config(config("boom"), &Default::default()).unwrap();
    let mut input = csr_sample(0x00101073, "csrrw x0, fflags, x0", "User", 0);
    input.pre_registers.insert("mstatus".into(), json!({"bits":format!("{:064b}",0xa00002000u64)}));
    input.pre_registers.insert("satp".into(), json!({"bits":format!("{:064b}",0xb60000000000u64)}));
    input.checks.written_registers = ["fcsr".into()].into();
    input.post_registers.insert("fcsr".into(), json!({"bits":"00000000"}));
    input.checks.preserved_registers.insert("satp".into());
    assert_eq!(
        platform.isa().generate_case(&input).unwrap_err().to_string(),
        "satp 0xb60000000000 的 MODE、ASID 或 PPN 无法原值安装"
    );
    input.pre_registers.insert("satp".into(), json!({"bits":"0".repeat(64)}));
    let case = platform.isa().generate_case(&with_fetch(input)).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(assembly.contains("csrw satp, t0\n    csrr t1, satp\n    bne t1, t0, fail_init"));
}

#[test]
fn preserved_sie_requires_both_loaded_machine_csrs() {
    let platform = Platform::from_config(config("xiangshan"), &Default::default()).unwrap();
    for (mut sample, mie, mideleg, loaded) in [
        (addi(), false, false, false),
        (addi(), true, false, false),
        (addi(), false, true, false),
        (addi(), true, true, true),
        (csr_sample(0x104021f3, "csrr x3, sie", "Machine", 2), false, false, true),
    ] {
        // 前态中有值不代表已经装载。sie 应按实际写入的 mie 和 mideleg 取交集。
        for (name, value, preserve) in [("sie", 0x222, true), ("mie", 0xa2, mie), ("mideleg", 0x202, mideleg)] {
            sample.pre_registers.insert(name.into(), json!({"bits":format!("{value:064b}")}));
            if preserve {
                sample.checks.preserved_registers.insert(name.into());
            }
        }
        let case = platform.isa().generate_case(&sample).unwrap();
        let asm = platform.runner.emit_case(&case).unwrap().assembly;
        assert_eq!(asm.contains("li t0, 0xa2\n    csrw 0x304, t0"), mie || loaded);
        assert_eq!(asm.contains("li t0, 0x202\n    csrw 0x303, t0"), mideleg || loaded);
        let checks = asm.split_once("check_result:").unwrap().1;
        if loaded {
            assert!(checks.contains("csrr t1, 0x104\n    li t2, 0x2\n    bne t1, t2, fail_csr"));
        } else {
            assert!(!checks.contains("csrr t1, 0x104"));
        }
    }
}

#[test]
fn 香山拒绝入口清除已确定的双重陷入位并保留载荷写入() {
    let platform = Platform::from_config(config("xiangshan"), &Default::default()).unwrap();
    let mut sample = addi();
    sample
        .pre_registers
        .insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{:064b}",0xa01000020u64)}}}));
    sample.pre_registers.insert("sstatus".into(), json!({"bits":format!("{:064b}",0x201000020u64)}));
    sample.checks.preserved_registers.insert("sstatus".into());
    assert!(platform.isa().generate_case(&sample).unwrap_err().to_string().contains("mstatus"));
    sample
        .pre_registers
        .insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{:064b}",0xa00000020u64)}}}));
    sample.pre_registers.insert("sstatus".into(), json!({"bits":format!("{:064b}",0x200000020u64)}));
    let case = platform.isa().generate_case(&sample).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(asm.contains("li t0, 0xa00000020\n    csrw sscratch, t0"));
    assert!(asm.contains("mv t1, s4\n    li t2, 0x200000020\n    bne t1, t2, fail_csr"));

    let mut write = csr_sample(0x100091f3, "csrrw x3, sstatus, x1", "Machine", 0x8000000200006000);
    write.pre_registers.insert("sstatus".into(), json!({"bits":format!("{:064b}",0x8000000200006000u64)}));
    write.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x201000020u64)}));
    write.post_registers.insert("sstatus".into(), write.pre_registers["x1"].clone());
    write.checks.written_registers.insert("sstatus".into());
    let case = platform.isa().generate_case(&write).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(asm.contains("mv t1, s4\n    li t2, 0x201000020\n    bne t1, t2, fail_csr"));
}

#[test]
fn preserved_csrs_check_warl_before_payload() {
    let platform = Platform::from_config(config("xiangshan"), &Default::default()).unwrap();
    let mut sample = addi();
    let csrs = [
        ("mepc", 0x341, 0x1000),
        ("sepc", 0x141, 0x2000),
        ("mcause", 0x342, 11),
        ("scause", 0x142, 8),
        ("menvcfg", 0x30a, 1),
        ("senvcfg", 0x10a, 1),
        ("mcounteren", 0x306, 5),
        ("scounteren", 0x106, 3),
        ("mcountinhibit", 0x320, 1),
    ];
    for (name, _, value) in csrs {
        sample.pre_registers.insert(name.into(), json!({"struct":{"bits":{"bits":format!("{value:064b}")}}}));
        sample.checks.preserved_registers.insert(name.into());
    }
    let case = platform.isa().generate_case(&sample).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    let init = asm.split_once("payload_ins:").unwrap().0;
    for (name, number, value) in csrs {
        assert!(
            init.contains(&format!(
                "li t0, {value:#x}\n    csrw {number:#x}, t0\n    csrr t1, {number:#x}\n    bne t1, t0, fail_init"
            )),
            "{name}"
        );
    }
}

#[test]
fn csr_初始化保留直接操作数和写回检查() {
    let platform = Platform::from_config(config("vexiiriscv"), &CliOverrides::default()).unwrap();
    let emit = |sample: &Sample| {
        let case = platform.isa().generate_case(sample).unwrap();
        platform.runner.emit_case(&case).unwrap().assembly
    };
    let flags = emit(&csr_sample(0x001021f3, "csrr x3, fflags", "Machine", 0x15));
    for instruction in ["csrw 0x106, t0", "csrw 0x306, t0", "csrw 0x10a, t0", "csrw 0x320, t0"] {
        assert!(!flags.contains(instruction), "{instruction}");
    }
    assert!(flags.contains("li t0, 0x15\n    csrw fcsr, t0"));
    assert!(flags.contains("li t2, 0x15\n    bne t1, t2, fail_rd"));
    let mut write = csr_sample(0x10a091f3, "csrrw x3, senvcfg, x1", "Machine", 1);
    write.pre_registers.insert("x1".into(), json!({"bits":"0".repeat(64)}));
    write.post_registers.insert("senvcfg".into(), json!({"bits":"0".repeat(64)}));
    write.checks.written_registers.insert("senvcfg".into());
    let assembly = emit(&write);
    assert!(assembly.contains("li t0, 0x1\n    csrw 0x10a, t0"));
    assert!(assembly.contains("li t2, 0x1\n    bne t1, t2, fail_rd"));
    assert!(assembly.contains("csrr t1, 0x10a\n    li t2, 0x0\n    bne t1, t2, fail_csr"));
}

#[test]
fn csr_计数器权限按载荷特权级初始化() {
    let platform = Platform::from_config(config("vexiiriscv"), &CliOverrides::default()).unwrap();
    for (privilege, machine, supervisor) in
        [("Machine", false, false), ("Supervisor", true, false), ("User", true, true)]
    {
        for (word, instruction) in
            [(0xc00021f3, "csrr x3, cycle"), (0xc01021f3, "csrr x3, time"), (0xc02021f3, "csrr x3, instret")]
        {
            let mut sample = csr_sample(word, instruction, privilege, 0x1234);
            sample.checks.nondeterministic_registers.insert("x3".into());
            let case = platform.isa().generate_case(&sample).unwrap();
            let assembly = platform.runner.emit_case(&case).unwrap().assembly;
            assert_eq!(assembly.contains("csrw 0x306, t0"), machine, "{privilege} {instruction}");
            assert_eq!(assembly.contains("csrw 0x106, t0"), supervisor, "{privilege} {instruction}");
            assert!(assembly.contains("li t0, 0x1\n    csrw 0x320, t0"));
            assert!(!assembly.contains("li t2, 0x1234\n    bne t1, t2, fail_rd"));
        }
    }
}

#[test]
fn csr_测试桩拒绝非确定控制寄存器() {
    let platform = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    for (name, word, instruction, value) in [
        ("mstatus", 0x300091f3, "csrrw x3, mstatus, x1", 0x8000_000a_0000_6000u64),
        ("mie", 0x304091f3, "csrrw x3, mie, x1", 0),
        ("medeleg", 0x302091f3, "csrrw x3, medeleg, x1", 0),
        ("mideleg", 0x303091f3, "csrrw x3, mideleg, x1", 0),
        ("misa", 0x301091f3, "csrrw x3, misa, x1", 0x800000000014112d),
    ] {
        let mut sample = csr_sample(word, instruction, "Machine", value);
        for reg in ["x1", name] {
            sample.pre_registers.insert(reg.into(), json!({"bits":format!("{value:064b}")}));
        }
        sample.post_registers.insert(name.into(), json!({"bits":format!("{value:064b}")}));
        sample.checks.written_registers.insert(name.into());
        let case = platform.isa().generate_case(&sample).unwrap();
        platform.runner.emit_case(&case).unwrap();
        sample.checks.nondeterministic_registers.insert(name.into());
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(platform.runner.emit_case(&case).err(), Some(CaseGenerationError::UnobservableState(name.into())));
    }
}

#[test]
fn 测试桩不能因异常结局丢失控制寄存器的非确定标记() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = addi();
    sample.terminal = isla_lib::executor::samples::Terminal::SailException { throw_location: "fixture:7".into() };
    sample.checks.nondeterministic_registers.insert("mie".into());
    assert_eq!(
        platform.isa().generate_case(&sample).unwrap_err(),
        CaseGenerationError::UnobservableState("mie".into())
    );
}

#[test]
fn chipyard_user_entry_executes_with_one_page() {
    let platform = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let mut sample = with_fetch(addi());
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    sample.post_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    let case = platform.isa().generate_case(&sample).unwrap();
    let prepared = platform.runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("    li t0, 0x200005ff\n    csrw pmpaddr0, t0"));
    assert!(prepared.assembly.contains("    mret\n"));
}

#[test]
fn chipyard_checks_payload_and_mailboxes() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let case = platform.isa().generate_case(&addi()).unwrap();
    let prepared = platform.runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("    ld t1, 24(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd"));
    assert!(prepared.assembly.contains("    li a1, 147\n    sd a1, 0(t0)"));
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

fn load(privilege: &str) -> Sample {
    let mut sample = addi();
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x0000c183u32)}));
    sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}", 0x80100000u64)}));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":privilege}));
    sample.post_registers.insert("cur_privilege".into(), json!({"enum":privilege}));
    sample.isa_state.insert("$instruction".into(), "lbu x3, 0(x1)".into());
    sample.pre_memory = serde_json::from_value(json!([{"address":0x80100000u64,"value":42,"bytes":1}])).unwrap();
    sample.post_memory = sample.pre_memory.clone();
    sample
}

#[test]
fn chipyard_mprv_load_never_invents_pmp() {
    for name in ["rocket", "boom"] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        let mut machine = load("Machine");
        machine
            .pre_registers
            .insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{:064b}",0xa00020800u64)}}}));
        for sample in [load("Supervisor"), load("User"), machine] {
            assert_eq!(platform.isa().generate_case(&sample).unwrap_err().to_string(), "PMP 阻止应当成功的数据访问");
            let mut granted = with_blank_pmp(sample);
            granted.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][0]["bits"] =
                json!(format!("{:064b}", 0x200401ff));
            granted.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][0]["struct"]["bits"]["bits"] =
                json!("00011001");
            let case = platform.isa().generate_case(&granted).unwrap();
            let prepared = platform.runner.emit_case(&case).unwrap();
            assert!(!prepared.assembly.contains("    mret\n"));
            assert!(prepared.assembly.contains("li t0, 0x19\n    csrw pmpcfg0, t0"));
        }
    }
}

#[test]
fn chipyard_rejects_unimplemented_pmp_state_and_only_writes_real_slots() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let with_pmp = |index: usize, address: u64, cfg: u8| {
        let mut sample = addi();
        let mut addresses = vec![json!({"bits":"0".repeat(64)}); 64];
        let mut configs = vec![json!({"struct":{"bits":{"bits":"00000000"}}}); 64];
        addresses[index]["bits"] = json!(format!("{address:064b}"));
        configs[index]["struct"]["bits"]["bits"] = json!(format!("{cfg:08b}"));
        sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":addresses}));
        sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":configs}));
        sample
    };
    for (index, address, cfg, reason) in [
        (0, 0x40000000, 0, "pmpaddr0 超出 30 位"),
        (7, 1 << 63, 0, "pmpaddr7 超出 30 位"),
        (8, 1, 0, "未实现的 PMP 条目 8 必须为零"),
        (15, 0, 1, "未实现的 PMP 条目 15 必须为零"),
        (63, 0, 0x1f, "未实现的 PMP 条目 63 必须为零"),
        (0, 0, 0x20, "PMP 条目 0 含保留配置 0x20"),
        (0, 0, 2, "PMP 条目 0 含保留配置 0x2"),
    ] {
        let sample = with_pmp(index, address, cfg);
        assert_eq!(platform.isa().generate_case(&sample).unwrap_err(), CaseGenerationError::Invalid(reason.into()));
    }
    for missing in ["pmpaddr_n", "pmpcfg_n"] {
        let mut sample = with_pmp(0, 0, 0);
        sample.pre_registers.remove(missing);
        assert_eq!(
            platform.isa().generate_case(&sample).unwrap_err(),
            CaseGenerationError::Invalid("样本必须同时提供 PMP 地址与配置".into())
        );
    }
    let case = platform.isa().generate_case(&with_pmp(7, 0x3fffffff, 0x1f)).unwrap();
    let prepared = platform.runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("li t0, 0x3fffffff\n    csrw pmpaddr7, t0"));
    assert!(prepared.assembly.contains("li t0, 0x1f00000000000000\n    csrw pmpcfg0, t0"));
    assert!(!prepared.assembly.contains("csrw pmpaddr8"));
    assert!(!prepared.assembly.contains("csrw pmpcfg2"));
}

#[test]
fn chipyard_disallows_napot_leaf() {
    use crate::isarch::isa::riscv::RiscvPte;
    for name in ["rocket", "boom"] {
        let settings = config(name);
        let replay = Riscv64Isa::replay_config(&settings.architecture, &settings.harness).unwrap();
        let paging = replay.paging.unwrap();
        let mut leaf = RiscvPte::new(0x80208, 0xc3);
        assert_eq!(paging.pte_kind(&leaf, 0, 0), (false, false));
        leaf.bits |= 1 << 63;
        assert_eq!(paging.pte_kind(&leaf, 0, 0), (true, false));
    }
}

fn with_blank_pmp(mut sample: Sample) -> Sample {
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":vec![json!({"bits":"0".repeat(64)});64]}));
    sample
        .pre_registers
        .insert("pmpcfg_n".into(), json!({"vector":vec![json!({"struct":{"bits":{"bits":"00000000"}}});64]}));
    sample
}

fn with_fetch(sample: Sample) -> Sample {
    let mut sample = with_blank_pmp(sample);
    sample.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][0]["bits"] = json!(format!("{:064b}", 0x200005ff));
    sample.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][0]["struct"]["bits"]["bits"] = json!("00011100");
    sample
}

fn user_instruction(encoding: u32, instruction: &str) -> Sample {
    let mut sample = with_blank_pmp(addi());
    let width = if encoding & 3 == 3 { 32 } else { 16 };
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{encoding:0width$b}")}));
    for regs in [&mut sample.pre_registers, &mut sample.post_registers] {
        regs.insert("cur_privilege".into(), json!({"enum":"User"}));
        regs.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x80001000u64 + width as u64 / 8)}));
    }
    sample.isa_state.insert("$instruction".into(), instruction.into());
    sample.checks = Default::default();
    sample.post_registers.remove("x3");
    sample
}

fn user_fadd_s() -> Sample {
    let mut sample = with_fetch(user_instruction(0x002081d3, "fadd.s f3, f1, f2, rne"));
    sample.pre_registers.insert("mstatus".into(), json!({"bits":format!("{:064b}",0x8000_000a_0000_6000u64)}));
    for reg in ["f1", "f2"] {
        sample.pre_registers.insert(reg.into(), json!({"bits":format!("{:064b}",0xffffffff3f800000u64)}));
    }
    sample.post_registers.insert("f3".into(), json!({"bits":format!("{:064b}",0xffffffff40000000u64)}));
    sample.checks.written_registers.insert("f3".into());
    sample
}

#[test]
fn ecall_checks_the_entire_dirty_mstatus_from_user_and_supervisor() {
    // 香山与 BOOM 从 Initial 变为 Dirty，只有香山陷入时置 MDT。Rocket 只能从 Dirty 开始。
    for (name, privilege, before, after, snapshot) in [
        ("xiangshan", "User", 0x0000_000a_000c_3808u64, 0x8000_000a_000c_7808u64, 0x8000_040a_000c_6080u64),
        ("boom", "User", 0x0000_000a_000c_3808, 0x8000_000a_000c_7808, 0x8000_000a_000c_6080),
        ("rocket", "User", 0x8000_000a_000c_7808, 0x8000_000a_000c_7808, 0x8000_000a_000c_6080),
        ("boom", "Supervisor", 0x0000_000a_000c_3880, 0x8000_000a_000c_7880, 0x8000_000a_000c_6800),
    ] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        let mut sample = user_fadd_s();
        for (regs, status) in [(&mut sample.pre_registers, before), (&mut sample.post_registers, after)] {
            regs.insert("cur_privilege".into(), json!({"enum":privilege}));
            regs.insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{status:064b}")}}}));
        }
        sample.checks.written_registers.insert("mstatus".into());
        let case = platform.isa().generate_case(&sample).unwrap();
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(assembly.contains("s_return:\n    ecall\n"));
        assert!(assembly.contains("csrr t1, mstatus\n    sd t1, 256(t0)"));
        assert!(assembly.contains(&format!("ld t1, 256(t0)\n    li t2, {snapshot:#x}\n    bne t1, t2, fail_csr")));
        assert!(assembly.contains("fmv.x.d t1, f3"));
    }
}

#[test]
fn rocket_switches_only_symbolic_misa_bits_between_float_setup_and_checks() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    for (misa, extensions) in [(0x8000_0000_0094_1125u64, 0x1025), (0x8000_0000_0094_1129, 0x1029)] {
        let mut sample = user_fadd_s();
        sample.pre_registers.insert("misa".into(), json!({"bits":format!("{misa:064b}")}));
        let case = platform.isa().generate_case(&sample).unwrap();
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        let (init, payload) = assembly.split_once("payload_ins:\n").unwrap();
        let (setup, switch) = init.split_once("    csrr t1, misa\n").unwrap();
        assert!(setup.contains("fld f31, 248(t0)"));
        assert!(setup.contains("csrw fcsr, t0"));
        assert!(switch.starts_with(&format!(
            "    la t2, reset_misa\n    sd t1, 0(t2)\n    li t0, 0xffffffffffffefd2\n    and t0, t1, t0\n    li t1, {extensions:#x}\n    or t0, t0, t1\n    csrw misa, t0\n    csrr t1, misa\n    bne t1, t0, fail_init\n"
        )));
        assert!(switch.contains("    mret\n"));
        assert!(assembly.contains("reset_misa: .zero 8"));
        let (before_float, _) = payload.split_once("fmv.x.d t1, f3").unwrap();
        assert!(before_float.contains("exit_trap_witness_jump:\n    j witnessed"));
        assert!(before_float.contains("check_result:\n    la t1, reset_misa\n    ld t2, 0(t1)\n    csrw misa, t2\n    csrr t1, misa\n    bne t1, t2, fail_csr"));
    }
}

#[test]
fn rocket_restores_misa_before_checking_preserved_float_on_payload_trap() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = with_fetch(user_instruction(0x022081d3, "fadd.d f3, f1, f2, rne"));
    sample.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x8000_0000_0094_1125u64)}));
    sample.pre_registers.insert("mstatus".into(), json!({"bits":format!("{:064b}",0x8000_000a_0000_6000u64)}));
    for regs in [&mut sample.pre_registers, &mut sample.post_registers] {
        regs.insert("f3".into(), json!({"bits":format!("{:064b}",0x3ff0_0000_0000_0000u64)}));
    }
    sample.checks.preserved_registers.insert("f3".into());
    sample.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    let (_, trap) = assembly.split_once("payload_trap_witness_jump:\n    j witnessed").unwrap();
    let (checks, _) = trap.split_once("fmv.x.d t1, f3").unwrap();
    assert!(checks.contains("csrw misa, t2"));
}

#[test]
fn rocket_rejects_misa_d_without_f_even_for_integer_payloads() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    for (misa, legal) in [
        (0x8000_0000_0094_1105u64, true),
        (0x8000_0000_0094_110d, false),
        (0x8000_0000_0094_1125, true),
        (0x8000_0000_0094_112d, true),
    ] {
        let mut sample = addi();
        sample.pre_registers.insert("misa".into(), json!({"bits":format!("{misa:064b}")}));
        let case = platform.isa().generate_case(&sample).unwrap();
        let expected = (!legal).then(|| CaseGenerationError::UnobservableState("misa".into()));
        assert_eq!(platform.runner.emit_case(&case).err(), expected, "{misa:#x}");
    }
}

#[test]
fn misa_keeps_fixed_bits_and_rejects_unreplayable_reads() {
    let rocket = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let boom = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let mut sample = with_fetch(user_instruction(0x0185, "c.addi x3, 1"));
    sample.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x8000_0000_0094_112du64)}));
    let case = rocket.isa().generate_case(&sample).unwrap();
    assert!(!rocket.runner.emit_case(&case).unwrap().assembly.contains("csrw misa"));

    // C 关闭后，压缩指令应能在可写平台触发非法指令异常，固定平台仍无法装载该前态。
    sample.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
    sample.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x8000_0000_0094_1129u64)}));
    let case = rocket.isa().generate_case(&sample).unwrap();
    assert!(rocket.runner.emit_case(&case).unwrap().assembly.contains("csrw misa, t0"));
    sample.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x8000_0000_0014_1129u64)}));
    let case = boom.isa().generate_case(&sample).unwrap();
    assert_eq!(boom.runner.emit_case(&case).err(), Some(CaseGenerationError::UnobservableState("misa".into())));

    let mut read = addi();
    read.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x301021f3)}));
    read.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x8000_0000_0094_1125u64)}));
    read.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}",0x8000_0000_0094_1125u64)}));
    read.isa_state.insert("$instruction".into(), "csrr x3, misa".into());
    let case = rocket.isa().generate_case(&read).unwrap();
    assert_eq!(rocket.runner.emit_case(&case).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
}

#[test]
fn misa_writeback_uses_the_value_before_restoring_extensions() {
    // 模拟两端固定位完全相同的平台，允许载荷直接访问 misa。
    let mut settings = config("rocket");
    settings.harness["csr_init"]["misa"]["reference"] = "0x800000000094112d".into();
    let platform = Platform::from_config(settings, &CliOverrides::default()).unwrap();
    let mut sample = addi();
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x30109073)}));
    sample.isa_state.insert("$instruction".into(), "csrw misa, x1".into());
    let misa = json!({"bits":format!("{:064b}",0x8000_0000_0094_1125u64)});
    sample.pre_registers.insert("x1".into(), misa.clone());
    sample.pre_registers.insert("misa".into(), misa.clone());
    sample.post_registers.insert("misa".into(), misa);
    sample.post_registers.remove("x3");
    sample.checks.written_registers.remove("x3");
    sample.checks.written_registers.insert("misa".into());
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    let (_, checks) = assembly.split_once("csrrw t3, misa, t2").unwrap();
    assert!(checks.contains("mv t1, t3\n    li t2, 0x8000000000941125\n    bne t1, t2, fail_csr"));
}

#[test]
fn chipyard_rejects_unimplementable_mstatus_bits_and_mismatched_sd() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    for bad in [
        0x0000_000a_9100_0000u64, // 未实现保留位/WPRI 位，FS=Off
        0x0000_000a_0000_6000u64, // FS=Dirty 但 SD=0
        0x8000_000a_0000_2000u64, // FS=Initial 但 SD=1
        0x0000_000a_0000_1000u64, // MPP=2 保留特权级
    ] {
        let mut sample = addi();
        sample.pre_registers.insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{bad:064b}")}}}));
        if bad == 0xa00001000 {
            assert_eq!(platform.isa().generate_case(&sample).unwrap_err().to_string(), "mstatus.MPP 为保留值");
            continue;
        }
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(
            platform.runner.emit_case(&case).err(),
            Some(CaseGenerationError::UnobservableState("Chipyard 无法重放该 mstatus".into())),
            "{bad:#x}"
        );
    }
}

#[test]
fn chipyard_replays_only_implemented_fs_states() {
    for (name, have_fs_dirty) in [("rocket", false), ("boom", true)] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        for (status, legal) in [
            (0x0000_000a_0000_0000u64, true),       // Off
            (0x0000_000a_0000_2000, have_fs_dirty), // Initial
            (0x0000_000a_0000_4000, have_fs_dirty), // Clean
            (0x8000_000a_0000_6000, true),          // Dirty
            (0x8000_000a_0000_2000, false),         // Initial 不能置 SD
        ] {
            let mut sample = addi();
            sample.pre_registers.insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{status:064b}")}}}));
            let case = platform.isa().generate_case(&sample).unwrap();
            let expected =
                (!legal).then(|| CaseGenerationError::UnobservableState("Chipyard 无法重放该 mstatus".into()));
            assert_eq!(platform.runner.emit_case(&case).err(), expected, "{name} {status:#x}");
        }
    }
}

#[test]
fn 用户取指及跳转需要实际授权() {
    let mut compressed = user_instruction(0x0185, "c.addi x3, 1");
    compressed.pre_registers.insert("x3".into(), json!({"bits":format!("{:064b}",41)}));
    compressed.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}",42)}));
    compressed.checks.written_registers.insert("x3".into());

    let float = user_fadd_s();

    let branch = user_instruction(0x00001463, "bne x0, x0, 8");
    let mut jump = user_instruction(0x000ff06f, "jal x0, 0xff000");
    jump.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
    let mut illegal = user_instruction(0x0000000b, "非法指令");
    illegal.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});

    for name in ["rocket", "boom", "cva6"] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        for (sample, landing) in
            [(&compressed, false), (&float, false), (&branch, false), (&jump, true), (&illegal, false)]
        {
            let blank = platform.isa().generate_case(&with_blank_pmp(sample.clone())).unwrap();
            assert_eq!(
                platform.runner.emit_case(&blank).err(),
                Some(CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into()))
            );
            let mut allowed = with_fetch(sample.clone());
            if landing {
                allowed.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][1]["bits"] =
                    json!(format!("{:064b}", 0x200401ff));
                allowed.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][1]["struct"]["bits"]["bits"] =
                    json!("00011100");
            }
            let case = platform.isa().generate_case(&allowed).unwrap();
            assert_eq!(case.riscv().pmp_entries.len(), 8);
            let assembly = platform.runner.emit_case(&case).unwrap().assembly;
            assert!(assembly.contains("    mret\n"));
            assert_eq!(assembly.contains("landing_ecall:\n    .dword 0x80100000"), landing);
        }
    }
}

#[test]
fn blank_pmp_rejects_supervisor_fetch_and_preserves_nonzero_entries() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = with_blank_pmp(addi());
    for regs in [&mut sample.pre_registers, &mut sample.post_registers] {
        regs.insert("cur_privilege".into(), json!({"enum":"Supervisor"}));
    }
    let case = platform.isa().generate_case(&sample).unwrap();
    assert!(platform.runner.emit_case(&case).is_err());
    sample.pre_registers.insert("satp".into(), json!({"bits":format!("{:064b}",0x8000000000080200u64)}));
    let case = platform.isa().generate_case(&sample).unwrap();
    assert!(platform.runner.emit_case(&case).is_err());

    sample.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][7]["bits"] = json!(format!("{:064b}", 1));
    let case = platform.isa().generate_case(&sample).unwrap();
    assert!(
        matches!(platform.runner.emit_case(&case), Err(CaseGenerationError::UnobservableState(reason)) if reason.contains("PMP"))
    );
}

#[test]
fn blank_pmp_preserves_access_faults() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    assert_eq!(
        platform.isa().generate_case(&with_blank_pmp(load("User"))).unwrap_err().to_string(),
        "PMP 阻止应当成功的数据访问"
    );
    for (word, instruction, exception, cause) in [
        (0x0000c183, "lbu x3, 0(x1)", "E_Load_Access_Fault", 5),
        (0x00008023, "sb x0, 0(x1)", "E_SAMO_Access_Fault", 7),
    ] {
        let mut sample = user_instruction(word, instruction);
        sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
        sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
            "tuple#%bv64_%union zExceptionType0":{"bits":format!("{:064b}",0x80100000u64)},
            "tuple#%bv64_%union zExceptionType1":{"ctor":exception,"value":{"unit":true}}
        }}});
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(case.expected.trap_cause(), Some(cause));
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(assembly.contains("li t0, 0x0\n    csrw pmpcfg0, t0"));
        assert!(!assembly.contains("li t0, 0x1f\n    csrw pmpcfg0, t0"));

        sample.pre_registers.remove("pmpaddr_n");
        sample.pre_registers.remove("pmpcfg_n");
        let case = platform.isa().generate_case(&sample).unwrap();
        assert!(!platform.runner.emit_case(&case).unwrap().assembly.contains("li t0, 0x1f\n    csrw pmpcfg0, t0"));
    }
}

#[test]
fn zero_slot_pmp_model_never_installs_permissions() {
    let mut cfg = config("xiangshan");
    cfg.architecture["const_primops"]["sys_pmp_count"] = "0 : %i64".into();
    cfg.architecture["const_primops"]["sys_pmp_usable_count"] = "0 : %i64".into();
    let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();

    for (word, instruction, exception, cause) in [
        (0x0000c183, "lbu x3, 0(x1)", "E_Load_Access_Fault", 5),
        (0x00008023, "sb x0, 0(x1)", "E_SAMO_Access_Fault", 7),
    ] {
        let mut sample = user_instruction(word, instruction);
        sample.pre_registers.remove("pmpaddr_n");
        sample.pre_registers.remove("pmpcfg_n");
        sample.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
        sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
            "tuple#%bv64_%union zExceptionType0":{"bits":format!("{:064b}",0x80100000u64)},
            "tuple#%bv64_%union zExceptionType1":{"ctor":exception,"value":{"unit":true}}
        }}});
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(case.expected.trap_cause(), Some(cause));
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(!assembly.contains("csrw pmpcfg0, t0"));
    }

    // 取指访问异常同样不得隐式放行。
    let mut fetch_fault = user_instruction(0x0000c183, "lbu x3, 0(x1)");
    fetch_fault.pre_registers.remove("pmpaddr_n");
    fetch_fault.pre_registers.remove("pmpcfg_n");
    fetch_fault.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
    fetch_fault.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":{"bits":format!("{:064b}",0x80001000u64)},
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Fetch_Access_Fault","value":{"unit":true}}
    }}});
    let case = platform.isa().generate_case(&fetch_fault).unwrap();
    assert_eq!(case.expected.trap_cause(), Some(1));
    match platform.runner.emit_case(&case) {
        Ok(prepared) => assert!(
            !prepared.assembly.contains("li t0, 0x1f\n    csrw pmpcfg0, t0"),
            "取指访问异常 cause 1 绝不允许安装放行 PMP"
        ),
        Err(CaseGenerationError::UnobservableState(reason)) => assert!(reason.contains("PMP")),
        Err(other) => panic!("意外错误：{other}"),
    }
}

#[test]
fn external_prelude_requires_architectural_transparency_and_privilege_legality() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();

    // 1. 修改 GPR 的前导指令（addi x1, x1, 1）必须被 ISA 层拒绝。
    let mut gpr_mut = addi();
    gpr_mut.shadow = Some(ShadowSpec {
        topology: "prelude_barrier".into(),
        prelude: vec![0x0010_8093u32.to_le_bytes().to_vec()],
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert!(platform.isa().generate_case(&gpr_mut).is_err());

    // 2. U 态下的 sfence.vma 必须被拒绝。
    let mut u_sfence = user_instruction(0x0000_0013, "nop");
    u_sfence.shadow = Some(ShadowSpec {
        topology: "prelude_barrier".into(),
        prelude: vec![0x1200_0073u32.to_le_bytes().to_vec()],
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert!(platform.isa().generate_case(&u_sfence).is_err());

    // 3. 合法的单条 fence.i 可独立安装，屏障最多六条。
    let mut legal = addi();
    legal.shadow = Some(ShadowSpec {
        topology: "prelude_barrier".into(),
        prelude: vec![0x0000_100fu32.to_le_bytes().to_vec()],
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    #[cfg(feature = "fuzz-prelude")]
    {
        let fence_i = 0x0000_100fu32.to_le_bytes().to_vec();
        assert_eq!(platform.isa().generate_case(&legal).unwrap().prelude, vec![fence_i.clone()]);
        legal.shadow.as_mut().unwrap().prelude = vec![fence_i.clone(); 6];
        assert_eq!(platform.isa().generate_case(&legal).unwrap().prelude, vec![fence_i.clone(); 6]);
        legal.shadow.as_mut().unwrap().prelude.push(fence_i);
        assert!(platform.isa().generate_case(&legal).is_err());
    }
    #[cfg(not(feature = "fuzz-prelude"))]
    assert!(platform.isa().generate_case(&legal).is_err());
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 序列化前导只生成一条屏障() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = addi();
    let mut rng = rand::rngs::mock::StepRng::new(1, 0);
    crate::isarch::fuzz::prelude::attach_serialization_prelude(&mut sample, platform.isa(), &mut rng);
    assert_eq!(sample.shadow.unwrap().prelude, vec![0x0000_100fu32.to_le_bytes().to_vec()]);
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 纯x0整数前导放行基础算术移位与高低位立即数() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();

    let seq = vec![
        0x0010_8013u32.to_le_bytes().to_vec(), // addi x0, x1, 1
        0x0010_9013u32.to_le_bytes().to_vec(), // slli x0, x1, 1
        0x4010_d013u32.to_le_bytes().to_vec(), // srai x0, x1, 1
        0x0020_8033u32.to_le_bytes().to_vec(), // add x0, x1, x2
        0x4020_8033u32.to_le_bytes().to_vec(), // sub x0, x1, x2
        0x0020_803bu32.to_le_bytes().to_vec(), // addw x0, x1, x2 (RV64)
    ];
    let mut sample = addi();
    sample.shadow = Some(ShadowSpec {
        topology: "prelude_transparent".into(),
        prelude: seq.clone(),
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert_eq!(isa.generate_case(&sample).unwrap().prelude, seq);

    // 单独验证高位立即数（LUI / AUIPC x0, 0）
    let upper = vec![
        0x0000_0017u32.to_le_bytes().to_vec(), // auipc x0, 0
        0x0000_0037u32.to_le_bytes().to_vec(), // lui x0, 0
    ];
    sample.shadow.as_mut().unwrap().prelude = upper.clone();
    assert_eq!(isa.generate_case(&sample).unwrap().prelude, upper);
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn m扩展x0前导按misa开关放行或拒绝() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();
    let mul_x0 = vec![0x0220_8033u32.to_le_bytes().to_vec()]; // mul x0, x1, x2
    let div_x0 = vec![0x0220_c033u32.to_le_bytes().to_vec()]; // div x0, x1, x2

    let mut m_on = addi();
    m_on.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 1u64 << 12)}));
    m_on.shadow = Some(ShadowSpec {
        topology: "prelude_transparent".into(),
        prelude: mul_x0.clone(),
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert_eq!(isa.generate_case(&m_on).unwrap().prelude, mul_x0);

    m_on.shadow.as_mut().unwrap().prelude = div_x0.clone();
    assert_eq!(isa.generate_case(&m_on).unwrap().prelude, div_x0);

    let mut m_off = m_on;
    m_off.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0u64)}));
    assert!(isa.generate_case(&m_off).is_err());
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 无标志fp_to_int前导按fs和fd扩展及xlen严格校验() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();
    let fclass_s = 0xe000_1053u32.to_le_bytes().to_vec();
    let fmv_x_w = 0xe000_0053u32.to_le_bytes().to_vec();
    let fclass_d = 0xe200_1053u32.to_le_bytes().to_vec();
    let fmv_x_d = 0xe200_0053u32.to_le_bytes().to_vec();

    let mut fp = addi();
    fp.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0031_00d3u32)}));
    fp.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)})); // FS != Off
    fp.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x28u64)})); // F | D
    fp.shadow = Some(ShadowSpec {
        topology: "prelude_transparent".into(),
        prelude: vec![fclass_s.clone(), fmv_x_w.clone(), fclass_d.clone(), fmv_x_d.clone()],
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert_eq!(
        isa.generate_case(&fp).unwrap().prelude,
        vec![fclass_s.clone(), fmv_x_w, fclass_d.clone(), fmv_x_d.clone()]
    );

    // 仅 F 未开 D 时，必须拒绝 fclass.d / fmv.x.d
    let mut f_only = fp.clone();
    f_only.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x20u64)}));
    f_only.shadow.as_mut().unwrap().prelude = vec![fclass_d];
    assert!(isa.generate_case(&f_only).is_err());

    // FS=Off 时，必须拒绝 fclass.s
    let mut fs_off = fp.clone();
    fs_off.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0u64)}));
    fs_off.shadow.as_mut().unwrap().prelude = vec![fclass_s];
    assert!(isa.generate_case(&fs_off).is_err());

    // RV32 上必须拒绝 fmv.x.d
    let mut rv32_sample = fp;
    rv32_sample.shadow.as_mut().unwrap().prelude = vec![fmv_x_d];
    assert!(crate::isarch::isa::riscv::fuzz_support::validate_riscv_prelude_with_state(
        &rv32_sample,
        &rv32_sample.shadow.as_ref().unwrap().prelude,
        32,
        None,
        Some(0x2200),
    )
    .is_err());
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 透明前导拒绝非x0目标和带副作用编码() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();

    for bad_word in [
        0x0010_8093u32, // addi x1, x1, 1 (写非 x0)
        0x0031_0053u32, // fadd.s f0, f2, f3 (会写浮点寄存器与 fflags)
        0xe000_2053u32, // 非法 OP-FP funct3
        0xe010_1053u32, // rs2 != 0 的 OP-FP
        0xfe20_8033u32, // 非法 funct7 的 OP
    ] {
        let mut sample = addi();
        sample.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
        sample.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x1028u64)}));
        sample.shadow = Some(ShadowSpec {
            topology: "prelude_transparent".into(),
            prelude: vec![bad_word.to_le_bytes().to_vec()],
            fallthrough: Vec::new(),
            untaken_target: Vec::new(),
            ..Default::default()
        });
        assert!(isa.generate_case(&sample).is_err(), "编码 0x{bad_word:08x} 不应通过透明前导校验");
    }
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 透明前导候选按目标指令语义优先同类结构争用() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();

    // 1. 浮点目标（FS=On, F|D）优先给出 fclass.s x0, f0
    let mut fp = addi();
    fp.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0031_00d3u32)}));
    fp.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
    fp.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x28u64)}));
    assert_eq!(isa.transparent_prelude_candidates(&fp, 3)[0], 0xe000_1053u32.to_le_bytes().to_vec());

    // 2. M 扩展整数目标优先给出 mul x0, x1, x2
    let mut mul = addi();
    mul.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0220_81b3u32)}));
    mul.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 1u64 << 12)}));
    assert_eq!(isa.transparent_prelude_candidates(&mul, 3)[0], 0x0220_8033u32.to_le_bytes().to_vec());

    // 3. 立即数目标优先给出 addi x0, x1, 1
    let mut imm = addi();
    imm.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0010_8193u32)}));
    assert_eq!(isa.transparent_prelude_candidates(&imm, 3)[0], 0x0010_8013u32.to_le_bytes().to_vec());
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn attach_transparent_prelude不覆盖已有前导或链式样本() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();

    let existing = vec![0x0330_000fu32.to_le_bytes().to_vec()];
    let mut with_prelude = addi();
    with_prelude.shadow = Some(ShadowSpec {
        topology: "prelude_barrier".into(),
        prelude: existing.clone(),
        fallthrough: Vec::new(),
        untaken_target: Vec::new(),
        ..Default::default()
    });
    let mut rng = rand::rngs::mock::StepRng::new(1, 0);
    crate::isarch::fuzz::prelude::attach_transparent_prelude(&mut with_prelude, isa, &mut rng);
    assert_eq!(with_prelude.shadow.unwrap().prelude, existing);

    let mut chained = addi();
    chained.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![0x0000_0013u32.to_le_bytes().to_vec()],
        ..Default::default()
    });
    crate::isarch::fuzz::prelude::attach_transparent_prelude(&mut chained, isa, &mut rng);
    assert!(chained.shadow.unwrap().prelude.is_empty());
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 透明前导受平台replay_misa与mstatus_clear_mask严格约束且d依赖f() {
    use isla_lib::executor::samples::ShadowSpec;
    let mul_x0 = 0x0220_8033u32.to_le_bytes().to_vec();
    let fclass_s = 0xe000_1053u32.to_le_bytes().to_vec();
    let fclass_d = 0xe200_1053u32.to_le_bytes().to_vec();
    let fmv_x_d = 0xe200_0053u32.to_le_bytes().to_vec();

    // 1. 平台不可写 misa 且未启用 M/F/D：即使样本 pre_registers["misa"] 声明了 M/F/D，也必须拦截。
    let mut no_mfd_cfg = config("boom");
    no_mfd_cfg.harness["csr_init"]["misa"] = toml::Value::String("0x8000000000140100".into()); // 仅 I/S/U
    let no_mfd_platform = Platform::from_config(no_mfd_cfg, &CliOverrides::default()).unwrap();
    let no_mfd_isa = no_mfd_platform.isa();

    let mut claimed_mfd = addi();
    claimed_mfd.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0031_00d3u32)}));
    claimed_mfd.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
    claimed_mfd.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x1028u64)})); // M | F | D
    let cands = no_mfd_isa.transparent_prelude_candidates(&claimed_mfd, 3);
    assert!(!cands.contains(&mul_x0), "无 M 平台不应产出 mul 前导");
    assert!(!cands.contains(&fclass_s), "无 F 平台不应产出 fclass.s 前导");
    assert!(!cands.contains(&fclass_d), "无 D 平台不应产出 fclass.d 前导");

    for forbidden in [mul_x0.clone(), fclass_s.clone(), fclass_d.clone()] {
        let mut s = claimed_mfd.clone();
        s.shadow =
            Some(ShadowSpec { topology: "prelude_transparent".into(), prelude: vec![forbidden], ..Default::default() });
        assert!(no_mfd_isa.generate_case(&s).is_err());
    }

    // 2. mstatus_clear_mask 清除 FS（0x6000）时，必须拦截所有浮点透明前导。
    let mut clear_fs_cfg = config("boom");
    clear_fs_cfg
        .harness
        .as_table_mut()
        .unwrap()
        .insert("mstatus_clear_mask".into(), toml::Value::String("0x6000".into()));
    let clear_fs_platform = Platform::from_config(clear_fs_cfg, &CliOverrides::default()).unwrap();
    let clear_fs_isa = clear_fs_platform.isa();
    assert!(!clear_fs_isa.transparent_prelude_candidates(&claimed_mfd, 3).contains(&fclass_s));
    let mut fs_cleared = claimed_mfd.clone();
    fs_cleared.shadow = Some(ShadowSpec {
        topology: "prelude_transparent".into(),
        prelude: vec![fclass_s.clone()],
        ..Default::default()
    });
    assert!(clear_fs_isa.validate_prelude(&fs_cleared, &vec![fclass_s.clone()]).is_err());

    // 3. misa 中 D=1 但 F=0（违反 RISC-V D 依赖 F）时，必须拒绝 fclass.d 与 fmv.x.d。
    let mut d_without_f = addi();
    d_without_f.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
    d_without_f.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x8u64)})); // 仅 D，无 F
    for word in [fclass_d, fmv_x_d] {
        assert!(crate::isarch::isa::riscv::fuzz_support::validate_riscv_prelude_with_state(
            &d_without_f,
            &[word],
            64,
            None,
            Some(0x2200),
        )
        .is_err());
    }

    // 4. 平台有 F/D 时，给纯整数载荷附着 fclass.d 前导，emit_case 必须成功并初始化浮点状态。
    let boom = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let mut fp_prelude_on_int = addi();
    fp_prelude_on_int.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0xa_0000_2000u64)}));
    fp_prelude_on_int.shadow = Some(ShadowSpec {
        topology: "prelude_transparent".into(),
        prelude: vec![0xe200_1053u32.to_le_bytes().to_vec()], // fclass.d x0, f0
        ..Default::default()
    });
    let case = boom.isa().generate_case(&fp_prelude_on_int).unwrap();
    let emitted = boom.runner.emit_case(&case).unwrap();
    assert!(emitted.assembly.contains("payload_prelude:\n    .4byte 0xe2001053"));
    assert!(emitted.assembly.contains("initial_float:"));
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn rv32透明前导拒绝rv64指令和超宽移位并放行合法fclass_d() {
    let mut sample = addi();
    sample.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
    sample.pre_registers.insert("misa".into(), json!({"bits": format!("{:064b}", 0x1028u64)})); // M | F | D

    for rv64_only in [
        0x0010_801bu32, // addiw x0, x1, 1
        0x0010_901bu32, // slliw x0, x1, 1
        0x0020_803bu32, // addw x0, x1, x2
        0x0220_803bu32, // mulw x0, x1, x2
        0x0220_c03bu32, // divw x0, x1, x2
        0x0200_9013u32, // slli x0, x1, 32 (shamt[5]=1)
        0x0200_d013u32, // srli x0, x1, 32
        0x4200_d013u32, // srai x0, x1, 32
        0xe200_0053u32, // fmv.x.d x0, f0
    ] {
        assert!(
            crate::isarch::isa::riscv::fuzz_support::validate_riscv_prelude_with_state(
                &sample,
                &[rv64_only.to_le_bytes().to_vec()],
                32,
                None,
                Some(0x2200),
            )
            .is_err(),
            "RV32 不应放行 0x{rv64_only:08x}"
        );
    }

    for rv32_valid in [
        0x01f0_9013u32, // slli x0, x1, 31
        0x01f0_d013u32, // srli x0, x1, 31
        0x41f0_d013u32, // srai x0, x1, 31
        0xe200_1053u32, // fclass.d x0, f0 (RV32D 合法)
    ] {
        assert!(
            crate::isarch::isa::riscv::fuzz_support::validate_riscv_prelude_with_state(
                &sample,
                &[rv32_valid.to_le_bytes().to_vec()],
                32,
                None,
                Some(0x2200),
            )
            .is_ok(),
            "RV32D 应放行 0x{rv32_valid:08x}"
        );
    }
}

#[cfg(feature = "fuzz-prelude")]
#[test]
fn 透明前导候选不将rvv向量访存误判为浮点目标且attach正路径可发射() {
    let platform = Platform::from_config(config("boom"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();
    let fclass_s = 0xe000_1053u32.to_le_bytes().to_vec();

    // 1. vle32.v (opcode=0x07, funct3=0x6) 是向量访存，不应优先产出浮点前导；flw (funct3=0x2) 才优先浮点。
    let mut vec_load = addi();
    vec_load.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0200_6007u32)}));
    vec_load.pre_registers.insert("mstatus".into(), json!({"bits": format!("{:064b}", 0x2200u64)}));
    assert_ne!(isa.transparent_prelude_candidates(&vec_load, 3)[0], fclass_s);

    let mut fp_load = vec_load;
    fp_load.pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0000_2007u32)})); // flw
    assert_eq!(isa.transparent_prelude_candidates(&fp_load, 3)[0], fclass_s);

    // 2. attach_transparent_prelude 正向附着（奇数首值进入透明分支）产出 1..=3 条合法前导并可完整发射。
    let mut sample = addi();
    let mut rng = rand::rngs::mock::StepRng::new(1, 2);
    crate::isarch::fuzz::prelude::attach_transparent_prelude(&mut sample, isa, &mut rng);
    let spec = sample.shadow.as_ref().expect("应附着透明前导");
    assert_eq!(spec.topology, "prelude_transparent");
    assert!((1..=3).contains(&spec.prelude.len()));
    let case = isa.generate_case(&sample).unwrap();
    assert_eq!(case.prelude, spec.prelude);
    assert!(platform.runner.emit_case(&case).is_ok());
}

#[test]
fn blank_pmp_never_overrides_pmp_csr_access_or_fetch_fault() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    for (word, instruction) in [
        (0x3a0021f3, "csrr x3, pmpcfg0"),
        (0x3b0021f3, "csrr x3, pmpaddr0"),
        (0x3a009073, "csrw pmpcfg0, x1"),
        (0x3b009073, "csrw pmpaddr0, x1"),
    ] {
        let mut sample = user_instruction(word, instruction);
        sample.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
        let case = platform.isa().generate_case(&sample).unwrap();
        assert!(
            matches!(platform.runner.emit_case(&case), Err(CaseGenerationError::UnobservableState(reason)) if reason.contains("PMP"))
        );
    }
    let mut sample = user_instruction(0x00108193, "addi x3, x1, 1");
    sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
        "tuple#%bv64_%union zExceptionType0":{"bits":format!("{:064b}",0x80001000u64)},
        "tuple#%bv64_%union zExceptionType1":{"ctor":"E_Fetch_Access_Fault","value":{"unit":true}}
    }}});
    let case = platform.isa().generate_case(&sample).unwrap();
    assert_eq!(case.expected.trap_cause(), Some(1));
    assert!(
        matches!(platform.runner.emit_case(&case), Err(CaseGenerationError::UnobservableState(reason)) if reason.contains("PMP"))
    );
}

#[test]
#[ignore = "需要本机 Rocket、BOOM Verilator 与 Spike"]
fn chipyard_real_backends_replay_mprv_load() {
    let assets = PathBuf::from(std::env::var_os("ISLA_CHIPYARD_PLATFORM_DIR").unwrap());
    let output = std::env::temp_dir().join(format!("chipyard-load-{}", std::process::id()));
    for name in ["rocket", "boom"] {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/riscv64_{name}.toml"));
        let config = PlatformConfig::load(&file, Some(&assets)).unwrap().unwrap();
        let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
        for (index, privilege) in ["Supervisor", "User"].into_iter().enumerate() {
            let result = platform.run_case(
                &output.join(name),
                index,
                &load(privilege),
                &AtomicBool::new(false),
                &FeedbackSelection::None,
            );
            assert!(result.observation.agree, "{:?}", result.observation);
        }
    }
    std::fs::remove_dir_all(output).unwrap();
}

#[test]
#[ignore = "需要本机 Rocket、BOOM Verilator 与 Spike"]
fn chipyard_real_backends_reject_sigterm_after_evidence() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let assets = PathBuf::from(std::env::var_os("ISLA_CHIPYARD_PLATFORM_DIR").unwrap());
    let output = std::env::temp_dir().join(format!("chipyard-sigterm-{}", std::process::id()));
    for name in ["rocket", "boom"] {
        let directory = output.join(name);
        fs::create_dir_all(&directory).unwrap();
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/riscv64_{name}.toml"));
        let mut config = PlatformConfig::load(&file, Some(&assets)).unwrap().unwrap();
        // 保留真实后端及其退出状态，只在看到完整退休记录后向本测试的子进程发送信号。
        for side in [&mut config.dut, &mut config.reference] {
            let script = directory.join(&side.name);
            std::os::unix::fs::symlink(&side.executable, script.with_extension("real")).unwrap();
            fs::write(
                &script,
                r#"#!/bin/sh
"$0.real" "$@" &
child=$!
while kill -0 "$child" 2>/dev/null; do
    if grep -qx 49534c41333637000000000000000040 run.log; then
        kill -TERM "$child" || exit 1
        break
    fi
    sleep 0.02
done
wait "$child"
"#,
            )
            .unwrap();
            fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
            side.executable = script;
        }
        let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
        let sample = addi();
        let case = platform.isa().generate_case(&sample).unwrap();
        let mut prepared = platform.runner.emit_case(&case).unwrap();
        // 控制台传输结束后原地等待，永远不写退出邮箱。
        prepared.assembly = prepared.assembly.replace("evidence_done:\n", "evidence_done:\n    j evidence_done\n");
        let artifact = build_elf(&prepared, &platform.tools, &directory, None).unwrap();
        let request =
            ExecutionRequest { submit_index: 0, stop: &AtomicBool::new(false), feedback: &FeedbackSelection::None };
        let result = platform.runner.execute(&sample, &case, &artifact, &directory, request);
        let observation = result.observation;
        assert!(!observation.agree);
        assert_eq!(observation.status, RunStatus::InfraError("invalid-exit".into()));
        for side in [&observation.dut, &observation.reference] {
            assert_eq!(side.evidence["process"]["exit_code"], 0);
            assert_eq!(side.evidence["reason"], "invalid-exit");
            let log = fs::read_to_string(side.evidence["log"].as_str().unwrap()).unwrap();
            assert!(log.contains("49534c41333637000000000000000040"));
            assert!(!log.contains("tohost ="));
            if side.name != "Spike" {
                assert!(log.contains("Verilog $finish"));
            }
        }
    }
    fs::remove_dir_all(output).unwrap();
}

#[cfg(all(feature = "fuzz-prelude", feature = "fuzz-shadow"))]
#[cfg(feature = "fuzz-shadow")]
#[test]
fn 链式序列安装校验认证标志长度范围与载荷内存冲突() {
    use isla_lib::executor::samples::ShadowSpec;
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let isa = platform.isa();
    let mut sample = addi();
    use crate::isarch::fuzz::campaign::ShadowSlots;
    assert!(matches!(ShadowSlots::inspect(&sample, Some(isa)), ShadowSlots::ChainedOnly));
    // 非 x0 目的寄存器指令（add x6, x5, x2）在链式序列中被允许，不再要求 rd = x0。
    let add_x6 = 0x00228333u32.to_le_bytes().to_vec();
    assert!(isa.chain_encoding_allowed(&sample, &add_x6));
    sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000100cu64)}));
    sample.shadow = Some(ShadowSpec { chained_suffix: vec![add_x6.clone(); 2], ..Default::default() });
    // 未认证时必须拒绝。
    assert!(isa.generate_case(&sample).is_err());
    let spec = sample.shadow.as_mut().unwrap();
    spec.main_certified = true;
    spec.chain_certified = true;
    spec.actual_certified = true;
    spec.installed = true;
    let generated = isa.generate_case(&sample).unwrap();
    assert_eq!(generated.chained_suffix, vec![add_x6.clone(); 2]);
    assert_eq!(generated.payload_len(), 12);
    // hardware_only 样本禁止作为链式起点。
    let mut hardware_only = sample.clone();
    hardware_only.terminal =
        isla_lib::executor::samples::Terminal::SailException { throw_location: "hardware_only".into() };
    assert!(isa.generate_case(&hardware_only).is_err());
    assert_eq!(isa.chain_start_pc(&hardware_only), None);
    // 经 JSON 反序列化后外部认证位被清零，必须拒绝。
    let external: Sample = serde_json::from_value(serde_json::to_value(&sample).unwrap()).unwrap();
    assert!(isa.generate_case(&external).is_err());
    // 后缀超过 5 条（总长超过 6 条）必须拒绝。
    sample.shadow.as_mut().unwrap().chained_suffix = vec![add_x6.clone(); 6];
    assert!(isa.generate_case(&sample).is_err());
    // 混入 prelude 必须拒绝。
    sample.shadow.as_mut().unwrap().chained_suffix = vec![add_x6; 2];
    sample.shadow.as_mut().unwrap().prelude = vec![0x100fu32.to_le_bytes().to_vec()];
    assert!(isa.generate_case(&sample).is_err());
}

#[test]
fn 检查页必须可执行且空栈不要求权限() {
    use crate::isarch::isa::riscv::PmpEntry;
    let platform = Platform::from_config(config("boom"), &Default::default()).unwrap();
    let mut case = platform.isa().generate_case(&addi()).unwrap();
    let directory = std::env::temp_dir().join(format!(
        "chipyard-pmp-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    std::fs::create_dir(&directory).unwrap();
    let program = platform.runner.emit_case(&case).unwrap();
    let artifact = build_elf(&program, &platform.tools, &directory, None).unwrap();
    assert_eq!(artifact.symbols["capture_retired"], 0x80002000);
    assert!(artifact.symbols["_stack_bottom"] <= 0x800fd000 && artifact.symbols["_stack_top"] > 0x800fd000);
    for (address, cfg, expected) in [(0x200009ff, 0x99, false), (0x200009ff, 0x9c, true), (0x2003f400, 0x98, true)] {
        case.riscv_mut().pmp_entries = vec![PmpEntry { address, cfg }];
        assert_eq!(platform.runner.verify_elf(&artifact, &case).is_ok(), expected, "{address:#x}/{cfg:#x}");
        assert_eq!(platform.runner.emit_case(&case).is_ok(), expected);
    }
    // 已链接的短程序在检查页尾部没有指令，核验时无需为节间空隙求权。
    case.riscv_mut().pmp_entries = vec![PmpEntry { address: 0x20000bfe, cfg: 0x98 }];
    assert_eq!(platform.runner.verify_elf(&artifact, &case), Ok(()));
    // 第一条清除指令仍在原权限下取指，后一条才暴露较低优先级的锁定项。
    for (address, expected) in [(0x20000c00, true), (0x20000c01, false)] {
        case.riscv_mut().pmp_entries = vec![PmpEntry { address, cfg: 0x10 }, PmpEntry { address, cfg: 0x90 }];
        assert_eq!(platform.runner.emit_case(&case).is_ok(), expected);
        assert_eq!(platform.runner.verify_elf(&artifact, &case).is_ok(), expected);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn 恢复扩展时才须读取备份字() {
    use crate::isarch::isa::riscv::PmpEntry;
    let platform = Platform::from_config(config("rocket"), &Default::default()).unwrap();
    for (misa, expected) in [(0x8000000000941125u64, false), (0x800000000094112d, true)] {
        let mut sample = addi();
        sample.pre_registers.insert("misa".into(), json!({"bits":format!("{misa:064b}")}));
        let mut case = platform.isa().generate_case(&sample).unwrap();
        case.riscv_mut().pmp_entries = vec![PmpEntry { address: 0x2003f060, cfg: 0x98 }];
        assert_eq!(platform.runner.emit_case(&case).is_ok(), expected);
    }
}

#[test]
fn 仅硬件取证时读回零号寄存器并检查扩展记录() {
    use crate::isarch::isa::riscv::PmpEntry;
    let platform = Platform::from_config(config("boom"), &Default::default()).unwrap();
    let mut sample = addi();
    sample.terminal = isla_lib::executor::samples::Terminal::SailException { throw_location: "fixture:7".into() };
    let mut case = platform.isa().generate_case(&sample).unwrap();
    let dir = std::env::temp_dir().join(format!("chipyard-evidence-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let program = platform.runner.emit_case(&case).unwrap();
    let artifact = build_elf(&program, &platform.tools, &dir, None).unwrap();
    assert_eq!(platform.runner.verify_elf(&artifact, &case), Ok(()));
    for (address, cfg, expected) in [(0x2003f000, 0x98, false), (0x2003f000, 0x99, true), (0x2003e020, 0x99, false)] {
        case.riscv_mut().pmp_entries = vec![PmpEntry { address, cfg }];
        assert_eq!(platform.runner.emit_case(&case).is_ok(), expected, "{address:#x}");
        assert_eq!(platform.runner.verify_elf(&artifact, &case).is_ok(), expected);
    }
    std::fs::remove_dir_all(dir).unwrap();
}
