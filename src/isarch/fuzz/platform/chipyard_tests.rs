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
            "mstatus":{"struct":{"bits":{"bits":format!("{:064b}",0xa00006000u64)}}},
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
        ("mstatus", 0x300091f3, "csrrw x3, mstatus, x1", 0xa00006000u64),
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
fn chipyard_mprv_load_installs_permissive_pmp() {
    for name in ["rocket", "boom"] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        let mut machine = load("Machine");
        machine
            .pre_registers
            .insert("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{:064b}",0xa00020800u64)}}}));
        for sample in [load("Supervisor"), load("User"), machine] {
            let case = platform.isa().generate_case(&sample).unwrap();
            let prepared = platform.runner.emit_case(&case).unwrap();
            assert!(!prepared.assembly.contains("    mret\n"));
            assert!(prepared
                .assembly
                .contains("    li t0, 0x3fffffff\n    csrw pmpaddr0, t0\n    li t0, 0x1f\n    csrw pmpcfg0, t0"));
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

#[test]
fn blank_pmp_allows_user_arithmetic_branches_and_jump_landing() {
    let mut compressed = user_instruction(0x0185, "c.addi x3, 1");
    compressed.pre_registers.insert("x3".into(), json!({"bits":format!("{:064b}",41)}));
    compressed.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}",42)}));
    compressed.checks.written_registers.insert("x3".into());

    let mut float = user_instruction(0x002081d3, "fadd.s f3, f1, f2, rne");
    float.pre_registers.insert("mstatus".into(), json!({"bits":format!("{:064b}",0x8000000a00006000u64)}));
    for reg in ["f1", "f2"] {
        float.pre_registers.insert(reg.into(), json!({"bits":format!("{:064b}",0xffffffff3f800000u64)}));
    }
    float.post_registers.insert("f3".into(), json!({"bits":format!("{:064b}",0xffffffff40000000u64)}));
    float.checks.written_registers.insert("f3".into());

    let branch = user_instruction(0x00001463, "bne x0, x0, 8");
    let mut jump = user_instruction(0x000ff06f, "jal x0, 0xff000");
    jump.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
    let mut illegal = user_instruction(0x0000000b, "非法指令");
    illegal.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});

    for (name, address) in [("rocket", "0x3fffffff"), ("boom", "0x3fffffff"), ("cva6", "0x3fffffffffffff")] {
        let platform = Platform::from_config(config(name), &CliOverrides::default()).unwrap();
        for (sample, landing) in
            [(&compressed, false), (&float, false), (&branch, false), (&jump, true), (&illegal, false)]
        {
            let case = platform.isa().generate_case(sample).unwrap();
            assert_eq!(case.riscv().pmp_entries.len(), 8);
            let assembly = platform.runner.emit_case(&case).unwrap().assembly;
            assert!(assembly
                .contains(&format!("li t0, {address}\n    csrw pmpaddr0, t0\n    li t0, 0x1f\n    csrw pmpcfg0, t0")));
            assert!(assembly.contains("    mret\n"));
            assert_eq!(assembly.contains("landing_ecall:\n    .dword 0x80100000"), landing);
        }
    }
}

#[test]
fn blank_pmp_allows_supervisor_page_walk_but_preserves_nonzero_entries() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let mut sample = with_blank_pmp(addi());
    for regs in [&mut sample.pre_registers, &mut sample.post_registers] {
        regs.insert("cur_privilege".into(), json!({"enum":"Supervisor"}));
    }
    let case = platform.isa().generate_case(&sample).unwrap();
    assert!(platform.runner.emit_case(&case).unwrap().assembly.contains("li t0, 0x1f\n    csrw pmpcfg0, t0"));
    sample.pre_registers.insert("satp".into(), json!({"bits":format!("{:064b}",0x8000000000080200u64)}));
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(assembly.contains("li t0, 0x1f\n    csrw pmpcfg0, t0"));
    assert!(assembly.contains(".dword 0x80200010"));

    sample.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][7]["bits"] = json!(format!("{:064b}", 1));
    let case = platform.isa().generate_case(&sample).unwrap();
    assert!(
        matches!(platform.runner.emit_case(&case), Err(CaseGenerationError::UnobservableState(reason)) if reason.contains("PMP"))
    );
}

#[test]
fn blank_pmp_preserves_access_faults() {
    let platform = Platform::from_config(config("rocket"), &CliOverrides::default()).unwrap();
    let case = platform.isa().generate_case(&with_blank_pmp(load("User"))).unwrap();
    assert!(platform.runner.emit_case(&case).unwrap().assembly.contains("li t0, 0x0\n    csrw pmpcfg0, t0"));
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
