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
            registers: (1..32).map(|index| (format!("x{index}"), 0)).collect(),
            floating: BTreeMap::new(),
            csrs: BTreeMap::new(),
            post_values: BTreeMap::new(),
            scalar_access: None,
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
    assert!(assembly.contains("    li t0, 0x80200002\n    li t1, 0x73\n    sh t1, 0(t0)\n    sh zero, 2(t0)\n"));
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
    let directory = std::env::temp_dir().join(format!("generic-elf-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let tools = BuildTools::Gcc("riscv64-unknown-elf-gcc".into());
    let jalr = case("xiangshan", &[0x67, 0x80, 0, 0]);
    let artifact = build_elf(&runner.emit_case(&jalr).unwrap(), &tools, &directory).unwrap();
    assert_eq!(artifact.symbols["payload_ins"], 0x80001000);
    assert_eq!(artifact.symbols["after_test"], 0x80001004);
    runner.verify_elf(&artifact, &jalr).unwrap();

    let generated = case("xiangshan", &[0x85, 0]);
    let artifact = build_elf(&runner.emit_case(&generated).unwrap(), &tools, &directory).unwrap();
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
