use crate::isarch::fuzz::platform::{
    runners::{ara::AraRunner, build_elf, riscv, xiangshan::XiangShanRunner, BuildTools, PlatformRunner},
    CliOverrides, PlatformConfig,
};
use crate::isarch::isa::riscv::{EntryMode, Riscv64Isa, RiscvSystemState};
use crate::isarch::isa::{CaseGenerationError, ExpectedOutcome, GeneratedCase, IsaSystemState, Privilege};
use std::{collections::BTreeMap, path::Path, sync::Arc};

pub(crate) fn config(runner: &str) -> PlatformConfig {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/riscv64_{runner}.toml"));
    PlatformConfig::load(&path, None).unwrap().unwrap()
}

pub(crate) fn case(runner: &str, bytes: &[u8]) -> GeneratedCase {
    let config = config(runner);
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    GeneratedCase {
        instruction_bytes: bytes.to_vec(),
        chained_suffix: Vec::new(),
        prelude: Vec::new(),
        fallthrough_shadow: Vec::new(),
        target_shadow: Vec::new(),
        display_comment: "Sail\n伪指令".into(),
        memory_writes: Vec::new(),
        expected: ExpectedOutcome::Retired {
            next_pc: 0x80001000 + bytes.len() as u64,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        },
        sys: IsaSystemState::Riscv(RiscvSystemState {
            pc: 0x80001000,
            privilege: Privilege::Machine,
            satp: 0,
            status: 0,
            menvcfg: 0,
            reservation_valid: None,
            registers: (1..32).map(|index| (format!("x{index}"), 0)).collect(),
            floating: BTreeMap::new(),
            csrs: BTreeMap::new(),
            post_values: BTreeMap::new(),
            scalar_access: None,
            any_scalar_access: false,
            step_writes: Vec::new(),
            pmp_entries: Vec::new(),
            vector: None,
            pte_addresses: Vec::new(),
            pte_levels: Vec::new(),
            replay: Arc::new(replay),
        }),
    }
}

#[test]
fn payload_directive_uses_only_certified_bytes() {
    let overrides = CliOverrides::default();
    for runner in ["xiangshan", "ara"] {
        let config = Arc::new(config(runner));
        let executor: Box<dyn PlatformRunner> = if runner == "ara" {
            Box::new(AraRunner::new(config, &overrides).unwrap())
        } else {
            Box::new(XiangShanRunner::new(config, &overrides).unwrap())
        };
        for (bytes, directive) in [
            (&[0x85, 0][..], "    .2byte 0x0085 # Sail 伪指令"),
            (&[0x93, 0x80, 0x10, 0][..], "    .4byte 0x00108093 # Sail 伪指令"),
        ] {
            let generated = case(runner, bytes);
            let prepared = executor.emit_case(&generated).unwrap();
            let mut payload = prepared.assembly.split_once("payload_ins:\n").unwrap().1.lines();
            assert_eq!(payload.next(), Some(directive));
            assert_eq!(payload.next(), Some("after_test:"));
        }
    }
}

#[test]
fn scratch_and_reservation_conflicts_are_typed() {
    let scratch = case("xiangshan", &0x340312f3u32.to_le_bytes());
    assert_eq!(
        riscv::prepare(&scratch, EntryMode::Mprv, None, true).err(),
        Some(CaseGenerationError::UnobservableState("mscratch".into()))
    );
    let sc = case("xiangshan", &0x1862b3afu32.to_le_bytes());
    assert_eq!(
        riscv::prepare(&sc, EntryMode::Mprv, None, true).err(),
        Some(CaseGenerationError::UnloadableReservation)
    );
}

#[test]
fn branch_landing_distinguishes_fetch_fault_from_payload_overlap() {
    let runner = XiangShanRunner::new(Arc::new(config("xiangshan")), &CliOverrides::default()).unwrap();
    let mut generated = case("xiangshan", &[0x67, 0x80, 0, 0]);
    let retired =
        |next_pc| ExpectedOutcome::Retired { next_pc, post_privilege: Privilege::Machine, checks: Default::default() };
    generated.expected = retired(0x80200002);
    let assembly = runner.emit_case(&generated).unwrap().assembly;
    assert!(assembly.contains("landing_ecall:\n    .dword 0x80200002\n    .4byte 0x00000073\n"));
    assert!(
        assembly.contains("    li t1, 0x80200002\n    bne s2, t1, fail_observation\n    li a0, 64\n    li t1, 11\n")
    );

    generated.expected = retired(0x39002000);
    let assembly = runner.emit_case(&generated).unwrap().assembly;
    assert!(assembly.contains("    li t1, 0x39002000\n    bne s2, t1, fail_observation\n    li a0, 64\n    li t1, 1\n"));
    assert_eq!(assembly.matches("    sh t1, 0(t0)\n").count(), 0);

    generated.expected = retired(0x80001002);
    assert_eq!(runner.emit_case(&generated).err(), Some(CaseGenerationError::UnplaceableBranchTarget(0x80001002)));
}

#[test]
fn ara_restores_fs_off_after_loading_raw_float() {
    let mut generated = case("ara", &0x00000053u32.to_le_bytes());
    generated.riscv_mut().floating.insert("f0".into(), 0x123456787fc00000);
    let runner = AraRunner::new(Arc::new(config("ara")), &CliOverrides::default()).unwrap();
    let assembly = runner.emit_case(&generated).unwrap().assembly;
    assert!(assembly.contains(".dword 0x123456787fc00000"));
    assert!(assembly.find("fld f0").unwrap() < assembly.find("csrw mstatus, t0").unwrap());
    assert!(assembly.contains("li t0, 0x0\n    csrw sscratch, t0"));
}

#[test]
fn elf_checks_halfword_layout_and_excludes_payload_jalr() {
    let runner = XiangShanRunner::new(Arc::new(config("xiangshan")), &CliOverrides::default()).unwrap();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("generic-elf-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let tools = BuildTools::Gcc("riscv64-unknown-elf-gcc".into());
    let jalr = case("xiangshan", &[0x67, 0x80, 0, 0]);
    let artifact = build_elf(&runner.emit_case(&jalr).unwrap(), &tools, &directory, None).unwrap();
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(artifact.symbols["after_test"], 0x80001004);
    runner.verify_elf(&artifact, &jalr).unwrap();

    let generated = case("xiangshan", &[0x85, 0]);
    let artifact = build_elf(&runner.emit_case(&generated).unwrap(), &tools, &directory, None).unwrap();
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(artifact.symbols["after_test"], 0x80001002);
    runner.verify_elf(&artifact, &generated).unwrap();
    let image = std::fs::read(&artifact.elf).unwrap();
    let elf = goblin::elf::Elf::parse(&image).unwrap();
    let segment = elf.program_headers.iter().find(|segment| segment.is_executable()).unwrap();
    let start = (segment.p_offset + 0x80001000 - segment.p_vaddr) as usize;
    assert_eq!(&image[start..start + 6], &[0x85, 0, 0x6f, 0, 0x60, 0]);
    let different = case("xiangshan", &[0x85, 1]);
    assert_eq!(
        runner.verify_elf(&artifact, &different).unwrap_err(),
        "ELF 载荷机器码、地址或顺序落点与认证 case 不一致"
    );

    let good = artifact.symbols["good_trap_ins"];
    let offset = u32::try_from(good - 0x80001002).unwrap();
    assert!(offset < 0x800 && offset % 2 == 0);
    let jump_to_good = (offset << 20) | 0x6f;
    for (instruction, expected) in [
        (0x00028067u32, "测试桩包含间接跳转"),
        (jump_to_good, "跳转绕过出口检查"),
        (0x0020006f, "跳转目标不是测试桩指令边界"),
    ] {
        let mut modified = image.clone();
        modified[start + 2..start + 6].copy_from_slice(&instruction.to_le_bytes());
        std::fs::write(&artifact.elf, modified).unwrap();
        assert_eq!(runner.verify_elf(&artifact, &generated).unwrap_err(), expected);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn csr_prestate_restores_mie_and_rejects_incompatible_misa() {
    let runner = AraRunner::new(Arc::new(config("ara")), &CliOverrides::default()).unwrap();
    let mut mie = case("ara", &0x304021f3u32.to_le_bytes());
    mie.riscv_mut().csrs.insert("mie".into(), 0x8);
    let asm = runner.emit_case(&mie).unwrap().assembly;
    assert!(asm.contains("li t0, 0x8\n    csrw 0x304, t0\n    csrr t1, 0x304\n    bne t1, t0, fail_init"));

    let mut misa = case("ara", &0x301021f3u32.to_le_bytes());
    misa.riscv_mut().csrs.insert("misa".into(), 0);
    assert_eq!(runner.emit_case(&misa).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
    misa.riscv_mut().csrs.insert("misa".into(), 0x800000000034112d);
    assert_eq!(runner.emit_case(&misa).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
    let xiangshan = XiangShanRunner::new(Arc::new(config("xiangshan")), &CliOverrides::default()).unwrap();
    let mut shared_misa = case("xiangshan", &0x301021f3u32.to_le_bytes());
    shared_misa.riscv_mut().csrs.insert("misa".into(), 0x80000000003411af);
    assert!(xiangshan
        .emit_case(&shared_misa)
        .unwrap()
        .assembly
        .contains("li t0, 0x80000000003411af\n    csrr t1, 0x301\n    bne t1, t0, fail_init"));
    let mut compressed = case("ara", &[0x85, 0]);
    compressed.riscv_mut().csrs.insert("misa".into(), 0x8000000000341129);
    assert_eq!(runner.emit_case(&compressed).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
    mie.riscv_mut().status |= 8;
    assert_eq!(runner.emit_case(&mie).err(), Some(CaseGenerationError::UnobservableState("mie".into())));
}

#[test]
fn both_elf_verifiers_reject_bypassed_witness_and_changed_landing_ecall() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("generic-elf-witness-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let tools = BuildTools::Gcc("riscv64-unknown-elf-gcc".into());
    for name in ["xiangshan", "ara"] {
        let config = Arc::new(config(name));
        let overrides = CliOverrides::default();
        let runner: Box<dyn PlatformRunner> = if name == "ara" {
            Box::new(AraRunner::new(config, &overrides).unwrap())
        } else {
            Box::new(XiangShanRunner::new(config, &overrides).unwrap())
        };
        let mut generated = case(name, &0x00008067u32.to_le_bytes());
        generated.expected = ExpectedOutcome::Retired {
            next_pc: 0x80200002,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        };
        let prepared = runner.emit_case(&generated).unwrap();
        let built = build_elf(&prepared, &tools, &directory, None).unwrap();
        runner.verify_elf(&built, &generated).unwrap();
        let bypass = prepared.assembly.replace("after_test:\n    j capture_retired", "after_test:\n    j witnessed");
        assert_ne!(prepared.assembly, bypass);
        let mut changed = runner.emit_case(&generated).unwrap();
        changed.assembly = bypass;
        let built = build_elf(&changed, &tools, &directory, None).unwrap();
        assert!(runner.verify_elf(&built, &generated).is_err(), "{name}");
        for (original, replacement) in
            [(".4byte 0x00000073", ".4byte 0x00000013"), (".dword 0x80200002", ".dword 0x80200006")]
        {
            let mut changed = runner.emit_case(&generated).unwrap();
            changed.assembly = changed.assembly.replace(original, replacement);
            let built = build_elf(&changed, &tools, &directory, None).unwrap();
            assert_eq!(
                runner.verify_elf(&built, &generated).unwrap_err(),
                "ELF 跳转目标地址或 ecall 指令不一致",
                "{name}"
            );
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn machine_branch_target_uses_pmp_execute_permission() {
    use crate::isarch::isa::riscv::sample::PmpEntry;
    let runner = XiangShanRunner::new(Arc::new(config("xiangshan")), &CliOverrides::default()).unwrap();
    let mut generated = case("xiangshan", &0x00008067u32.to_le_bytes());
    generated.expected = ExpectedOutcome::Retired {
        next_pc: 0x80400002,
        post_privilege: Privilege::Machine,
        checks: Default::default(),
    };
    generated.riscv_mut().pmp_entries.push(PmpEntry { address: 0x80400000 >> 2, cfg: 0x9c });
    assert!(runner.emit_case(&generated).unwrap().assembly.contains("landing_ecall:\n    .dword 0x80400002"));
    generated.riscv_mut().pmp_entries[0].cfg = 0x99;
    let fault = runner.emit_case(&generated).unwrap().assembly;
    assert!(!fault.contains("install_landing:"));
    assert!(fault.contains("    li a0, 64\n    li t1, 1\n    bne s0, t1, fail_observation"));
}

#[test]
fn elf_verifier_accepts_certified_shadows_and_rejects_tampered_shadow_bytes() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("shadow-elf-verify-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let tools = BuildTools::Gcc("riscv64-unknown-elf-gcc".into());
    for name in ["xiangshan", "ara"] {
        let cfg = Arc::new(config(name));
        let overrides = CliOverrides::default();
        let runner: Box<dyn PlatformRunner> = if name == "ara" {
            Box::new(AraRunner::new(cfg, &overrides).unwrap())
        } else {
            Box::new(XiangShanRunner::new(cfg, &overrides).unwrap())
        };

        // 1. 顺序落点死路径阴影（SyncTrap + 混合 16 位压缩 C.ADDW 与 32 位间接跳转 JALR 阴影指令）
        let mut trap_case = case(name, &0x0000_9f83u32.to_le_bytes()); // lh x31, 0(x1)
        trap_case.expected = ExpectedOutcome::SyncTrap {
            cause: 13,
            tval: Some(0),
            source_privilege: Privilege::Machine,
            partial_checks: Default::default(),
        };
        trap_case.fallthrough_shadow = vec![
            0x9c25u16.to_le_bytes().to_vec(),      // c.addw x8, x9
            0x02f4_0533u32.to_le_bytes().to_vec(), // mul x10, x8, x15
            0x0005_0067u32.to_le_bytes().to_vec(), // jalr x0, 0(x10)（死路径内间接跳转应获豁免）
        ];
        let prepared = runner.emit_case(&trap_case).unwrap();
        assert!(prepared.assembly.contains(".2byte 0x9c25 # shadow"));
        assert!(prepared.assembly.contains(".4byte 0x02f40533 # shadow"));
        let built = build_elf(&prepared, &tools, &directory, None).unwrap();
        assert_eq!(built.symbols["after_test"], 0x8000_1004);
        runner.verify_elf(&built, &trap_case).unwrap();

        // 篡改阴影机器码字节必须被 elf::verify 拒绝
        let mut tampered = runner.emit_case(&trap_case).unwrap();
        tampered.assembly = tampered.assembly.replace(".2byte 0x9c25 # shadow", ".2byte 0x9c29 # shadow");
        let tampered_elf = build_elf(&tampered, &tools, &directory, None).unwrap();
        assert_eq!(
            runner.verify_elf(&tampered_elf, &trap_case).unwrap_err(),
            "ELF 载荷机器码、地址或顺序落点与认证 case 不一致"
        );

        // 2. 未跳条件分支预测目标阴影（beq x1, x2, -0x400 -> 0x8000_0c00 空洞区）
        // beq x1, x2, -1024: imm = -1024 (imm[12]=1, imm[11]=1, imm[10:5]=100000, imm[4:1]=0000) -> 0xc020_80e3
        let mut branch_case = case(name, &0xc020_80e3u32.to_le_bytes());
        branch_case.riscv_mut().registers.insert("x1".into(), 1);
        branch_case.riscv_mut().registers.insert("x2".into(), 2);
        branch_case.target_shadow = vec![
            0x0020_81b3u32.to_le_bytes().to_vec(), // add x3, x1, x2
            0x9c25u16.to_le_bytes().to_vec(),      // c.addw x8, x9
        ];
        let prepared_branch = runner.emit_case(&branch_case).unwrap();
        assert!(prepared_branch.assembly.contains("install_target_shadow:"));
        assert!(prepared_branch.assembly.contains("target_shadow_data:\n    .dword 0x80000c00"));
        let built_branch = build_elf(&prepared_branch, &tools, &directory, None).unwrap();
        runner.verify_elf(&built_branch, &branch_case).unwrap();

        // 篡改未跳分支阴影末尾的 ebreak 保护指令必须被 elf::verify 拒绝
        let mut tampered_branch = runner.emit_case(&branch_case).unwrap();
        tampered_branch.assembly = tampered_branch.assembly.replacen(
            "    .2byte 0x0073\n    .2byte 0x0010",
            "    .2byte 0x0013\n    .2byte 0x0000",
            1,
        );
        let tampered_branch_elf = build_elf(&tampered_branch, &tools, &directory, None).unwrap();
        assert_eq!(
            runner.verify_elf(&tampered_branch_elf, &branch_case).unwrap_err(),
            "ELF 未跳分支阴影目标或机器码不一致"
        );
    }

    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn all_verilator_runners_expose_verilator_cov_when_enabled() {
    use crate::isarch::fuzz::platform::Platform;
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for file in [
        "configs/riscv32_vexriscv.toml",
        "configs/riscv32_ibex.toml",
        "configs/riscv64_vexiiriscv.toml",
        "configs/riscv64_cva6.toml",
        "configs/riscv64_rocket.toml",
        "configs/riscv64_boom.toml",
        "configs/riscv64_ara.toml",
        "configs/riscv64_xiangshan.toml",
    ] {
        let mut cfg = PlatformConfig::load(&manifest_dir.join(file), None).unwrap().unwrap();
        cfg.dut.verilator_coverage = true;
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        assert!(
            platform.supported_feedback().contains(&"verilator_cov"),
            "{file} 开启 verilator_coverage 后必须上报 verilator_cov 反馈通道"
        );
    }
}

#[test]
fn runners_accurately_report_dut_native_perf_support() {
    use crate::isarch::fuzz::platform::Platform;
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (file, expected_native_perf) in [
        ("configs/riscv64_xiangshan.toml", true),
        ("configs/riscv64_rocket.toml", true),
        ("configs/riscv64_boom.toml", true),
        ("configs/riscv64_ara.toml", true),
        ("configs/riscv64_vexiiriscv.toml", true),
        ("configs/riscv64_cva6.toml", true),
        ("configs/riscv64_cva6_rva20s64.toml", true),
        ("configs/riscv32_ibex.toml", true),
        ("configs/riscv32_vexriscv.toml", false),
    ] {
        let cfg = PlatformConfig::load(&manifest_dir.join(file), None).unwrap().unwrap();
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        assert_eq!(
            platform.supported_feedback().contains(&"dut_native_perf"),
            expected_native_perf,
            "{file} 的 dut_native_perf 能力声明不符合真实仿真输出"
        );
    }
}

#[test]
fn prelude_emits_generic_serialization_barrier_and_verifies_elf() {
    use crate::isarch::fuzz::platform::runners::vexiiriscv::VexiiRiscvRunner;
    use crate::isarch::fuzz::platform::runners::RegisteredRunner;
    let mut c = case("vexiiriscv", &0x0000_0013u32.to_le_bytes());
    c.prelude = vec![0x0000_100fu32.to_le_bytes().to_vec()]; // generic fence.i prelude
    let runner = VexiiRiscvRunner::from_config(Arc::new(config("vexiiriscv")), &CliOverrides::default()).unwrap();
    let prepared = runner.emit_case(&c).unwrap();
    assert!(prepared.assembly.contains("j payload_prelude\n"));
    assert!(prepared.assembly.contains("payload_prelude:\n    .4byte 0x0000100f # prelude\n"));
    assert!(prepared.linker.contains(".text.payload_prep 0x80000ffc"));
    let tools = BuildTools::Gcc("riscv64-unknown-elf-gcc".into());
    let directory = std::env::temp_dir().join(format!("isla-prelude-barrier-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let built = build_elf(&prepared, &tools, &directory, None).unwrap();
    runner.verify_elf(&built, &c).unwrap();
    std::fs::remove_dir_all(directory).unwrap();
}
