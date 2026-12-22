use super::*;
use runners::{BuiltArtifact, PreparedCase};

fn config() -> PlatformConfig {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None).unwrap().unwrap()
}

fn sample() -> Sample {
    let mut sample =
        serde_json::from_str(include_str!("../../../../tests/testcase_fixtures/sv39-load-0/sample.json")).unwrap();
    super::super::golden_regression::certify_fixture(&mut sample, 0x0000b103);
    sample
}

#[test]
fn rejects_invalid_payload_addresses() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in ["riscv64_xiangshan.toml", "riscv64_ara.toml"] {
        for (address, expected) in [
            (0x8000_0000i64, "platform.harness.payload_addr 0x80000000 必须位于代码窗口 (0x80000000, 0x80100000) 内"),
            (0x8010_0000, "platform.harness.payload_addr 0x80100000 必须位于代码窗口 (0x80000000, 0x80100000) 内"),
            (0x8000_1002, "platform.harness.payload_addr 0x80001002 必须按 4 字节对齐"),
            (0x8000_1004, "registers.defaults.PC 0x80001000 与 platform.harness.payload_addr 0x80001004 不一致"),
        ] {
            let mut config = PlatformConfig::load(&root.join("configs").join(name), None).unwrap().unwrap();
            config.harness.as_table_mut().unwrap().insert("payload_addr".into(), address.into());
            assert_eq!(Platform::from_config(config, &CliOverrides::default()).unwrap_err(), expected, "{name}");
        }
    }
}

struct MockRunner;

impl PlatformRunner for MockRunner {
    fn emit_case(&self, _: &crate::isarch::isa::GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
        Err(CaseGenerationError::UnobservableState("模拟状态".into()))
    }

    fn verify_elf(&self, _: &BuiltArtifact, _: &crate::isarch::isa::GeneratedCase) -> Result<(), String> {
        panic!("生成失败后不可验证 ELF");
    }

    fn execute(
        &self,
        _: &Sample,
        _: &crate::isarch::isa::GeneratedCase,
        _: &BuiltArtifact,
        _: &Path,
        _: ExecutionRequest<'_>,
    ) -> ExecutionResult {
        panic!("生成失败后不可执行 ELF");
    }
}

#[test]
fn registry_uses_injected_factories_and_reports_platform_names() {
    let mut config = config();
    config.isa = "mock-architecture".into();
    config.runner = "mock-runner".into();
    config.rules = Default::default();
    config.dut.name = "待测模拟模型".into();
    config.reference.name = "参考模拟模型".into();
    let overrides = CliOverrides::default();
    let mut isas = IsaRegistry::default();
    let mut runners = RunnerRegistry::default();
    assert_eq!(Platform::assemble(config, &overrides, &isas, &runners).unwrap_err(), "未注册 ISA：mock-architecture");

    let mut config = self::config();
    config.isa = "mock-architecture".into();
    config.runner = "mock-runner".into();
    config.rules = Default::default();
    config.dut.name = "待测模拟模型".into();
    config.reference.name = "参考模拟模型".into();
    isas.register_fn("mock-architecture", |config, _| {
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        Ok(Arc::new(Riscv64Isa::with_replay(replay)))
    });
    runners.register_fn("mock-runner", |_, _| Ok(Arc::new(MockRunner)));
    let platform = Platform::assemble(config, &overrides, &isas, &runners).unwrap();
    let output = std::env::temp_dir().join(format!("platform-registry-{}", std::process::id()));
    let stop = AtomicBool::new(false);
    let mut sample = sample();
    sample.sample_id = 9;
    let observation =
        serde_json::to_value(platform.run_case(&output, 9, &sample, &stop, &FeedbackSelection::None).observation)
            .unwrap();
    let written: Value =
        serde_json::from_reader(std::fs::File::open(output.join("input-000009/result.json")).unwrap()).unwrap();
    std::fs::remove_dir_all(output).unwrap();
    assert_eq!(written, observation);
    assert_eq!(observation["bucket"], "unreplayable");
    assert_eq!(observation["reason"], "无法无损观测状态 模拟状态");
    assert_eq!(observation["dut"]["name"], "待测模拟模型");
    assert_eq!(observation["reference"]["name"], "参考模拟模型");
    assert_eq!(observation["dut_cause"], Value::Null);
    assert_eq!(observation["ref_cause"], Value::Null);
}

#[test]
fn sigterm_cancels_elf_build_tools_after_startup() {
    use crate::isarch::fuzz::campaign::tests::run_in_program_control_process;
    use isla_lib::executor::program_control::ProgramControl;
    use std::{
        os::unix::fs::PermissionsExt,
        os::unix::net::UnixDatagram,
        time::{Duration, Instant},
    };

    if !run_in_program_control_process(concat!(module_path!(), "::sigterm_cancels_elf_build_tools_after_startup")) {
        return;
    }
    for tool in ["gcc", "objcopy"] {
        let control = ProgramControl::install();
        let output = std::env::temp_dir().join(format!("build-{tool}-{}", std::process::id()));
        std::fs::create_dir(&output).unwrap();
        // 使用抽象地址，避免工作树的绝对路径超过 Unix 套接字路径上限。
        use std::os::linux::net::SocketAddrExt;
        let address = format!("isla-build-{tool}-{}", std::process::id());
        let socket =
            UnixDatagram::bind_addr(&std::os::unix::net::SocketAddr::from_abstract_name(&address).unwrap()).unwrap();
        socket.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        for name in ["gcc", "nm", "objcopy"] {
            let path = output.join(format!("stub-{name}"));
            let script = if name == tool {
                format!("#!/usr/bin/python3\nimport os, signal, socket\nsignal.alarm(4)\nsocket.socket(socket.AF_UNIX, socket.SOCK_DGRAM).sendto(str(os.getpid()).encode(), b'\\0{address}')\nwhile True: signal.pause()\n")
            } else if tool == "objcopy" {
                format!("#!/bin/sh\nexec riscv64-unknown-elf-{name} \"$@\"\n")
            } else {
                "#!/bin/sh\nexit 0\n".into()
            };
            std::fs::write(&path, script).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
        }
        let (config, input) =
            if tool == "objcopy" { (rv32_config("vexriscv"), rv32_sample(0x80001000)) } else { (config(), sample()) };
        let platform = Platform::from_config(
            config,
            &CliOverrides { compiler: Some(output.join("stub-gcc")), ..CliOverrides::default() },
        )
        .unwrap();
        let observation = std::thread::scope(|scope| {
            let worker = scope
                .spawn(|| platform.run_case(&output, 0, &input, &AtomicBool::new(false), &FeedbackSelection::None));
            let mut buf = [0; 24];
            let len = socket.recv(&mut buf).unwrap();
            let pid = std::str::from_utf8(&buf[..len]).unwrap().parse::<i32>().unwrap();
            let started = Instant::now();
            assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
            let result = worker.join().unwrap();
            assert!(started.elapsed() < Duration::from_secs(2), "{tool}");
            assert_eq!(unsafe { libc::kill(pid, 0) }, -1);
            result.observation
        });
        assert_eq!(observation.bucket, "cancelled", "{tool}");
        assert_eq!(observation.status, RunStatus::Cancelled);
        drop(control);
        std::fs::remove_dir_all(output).unwrap();
    }
}

#[test]
fn xiangshan_registry_reuses_architecture_and_rules() {
    let config = config();
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let pmp = replay.pmp.as_ref().unwrap();
    assert_eq!((pmp.entries, pmp.grain), (64, 10));
    assert_eq!(replay.mstatus_clear_mask, 0x0000_0400_0100_0000);
    assert!(!replay.menvcfg_reset_zero);
    assert!(replay.misaligned_access);
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    assert_eq!(platform.rule_ids(), &["R-XS-001"]);
    let case = platform.isa().generate_case(&sample()).unwrap();
    assert_eq!(case.instruction_bytes, [0x03, 0xb1, 0, 0]);
}

#[test]
fn cva6_registry_and_platform_assets() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let config =
        PlatformConfig::load(&root.join("configs/riscv64_cva6.toml"), Some(Path::new("/platforms"))).unwrap().unwrap();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    assert_eq!(platform.config().isa, "riscv64");
    assert_eq!(platform.config().runner, "cva6");
    assert_eq!(platform.config().dut.name, "CVA6");
    assert_eq!(platform.config().reference.executable, Path::new("/platforms/spike/bin/spike"));
    assert_eq!(platform.config().architecture["const_primops"]["sys_pmp_usable_count"].as_str(), Some("8 : %i64"));
}

fn rv32_bits(value: u32) -> Value {
    json!({"bits":format!("{value:032b}")})
}

fn rv32_config(name: &str) -> PlatformConfig {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    PlatformConfig::load(&root.join(format!("configs/riscv32_{name}.toml")), None).unwrap().unwrap()
}

fn rv32_sample(pc: u32) -> Sample {
    let mut sample = sample();
    sample.pre_registers = BTreeMap::from([
        ("PC".into(), rv32_bits(pc)),
        ("nextPC".into(), rv32_bits(pc + 4)),
        ("cur_privilege".into(), json!({"enum":"Machine"})),
        ("mstatus".into(), rv32_bits(0x1800)),
        ("satp".into(), rv32_bits(0)),
        ("x5".into(), rv32_bits(0xffffffff)),
        ("$encoding".into(), rv32_bits(0x00128293)),
    ]);
    sample.post_registers = sample.pre_registers.clone();
    sample.post_registers.insert("x5".into(), rv32_bits(0));
    sample.pre_memory.clear();
    sample.post_memory.clear();
    sample.checks = Default::default();
    sample.checks.written_registers.insert("x5".into());
    sample
}

#[test]
fn rv32_platforms_build_checked_elf32() {
    for (name, pc, entry) in [("ibex", 0x00101000u32, 0x00100080), ("vexriscv", 0x80001000, 0x80000000)] {
        let config = rv32_config(name);
        assert_eq!(config.isa, "riscv32");
        assert_eq!(config.runner, name);
        let platform = Platform::from_config(config, &Default::default()).unwrap();
        let sample = rv32_sample(pc);
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(case.instruction_bytes, [0x93, 0x82, 0x12, 0]);
        assert_eq!(case.riscv().registers["x5"], 4294967295);
        let mut user = sample.clone();
        for registers in [&mut user.pre_registers, &mut user.post_registers] {
            registers.insert("cur_privilege".into(), json!({"enum":"User"}));
        }
        let user_case = platform.isa().generate_case(&user).unwrap();
        let user_program = platform.runner.emit_case(&user_case);
        if name == "ibex" {
            let program = user_program.unwrap();
            assert!(program.assembly.contains("    mret\n"));
            assert!(program.assembly.contains("s_return:\n    ecall\n"));
        } else {
            assert!(user_program.is_err());
        }
        let mut bad = sample.clone();
        bad.post_registers.insert("x5".into(), json!({"bits":"0".repeat(64)}));
        let bad = platform.isa().generate_case(&bad).unwrap();
        assert_eq!(platform.runner.emit_case(&bad).err().unwrap().to_string(), "要求 32 位具体位串");
        let prepared = platform.runner.emit_case(&case).unwrap();
        assert!(prepared.assembly.contains("    li t0, 0xffffffff\n"));
        assert!(!prepared.assembly.contains("initial_registers"));
        assert!(prepared.assembly.contains("sw t1, 20(t0)"));
        assert!(prepared.assembly.contains("lw t1, 20(t0)"));
        assert!(!prepared.assembly.contains("sscratch"));
        assert!(prepared.linker.contains("elf32-littleriscv"));
        assert!(prepared.gcc_flags.contains(&"-march=rv32imac"));
        assert!(prepared.gcc_flags.contains(&"-mabi=ilp32"));
        let dir = std::env::temp_dir().join(format!("isarch-{name}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let artifact = build_elf(&prepared, &platform.tools, &dir, None).unwrap();
        assert_eq!(artifact.symbols["_start"], entry);
        platform.runner.verify_elf(&artifact, &case).unwrap();
        let mut bytes = std::fs::read(&artifact.elf).unwrap();
        assert_eq!(&bytes[..6], b"\x7fELF\x01\x01");
        bytes[4] = 2;
        std::fs::write(&artifact.elf, bytes).unwrap();
        assert!(platform.runner.verify_elf(&artifact, &case).is_err());
        // GCC 路径和分离工具链都必须生成可核验的 ELF32。
        let artifact = build_elf(&prepared, &BuildTools::Gcc("riscv64-unknown-elf-gcc".into()), &dir, None).unwrap();
        platform.runner.verify_elf(&artifact, &case).unwrap();
        let mut case = case;
        case.memory_writes.push(crate::isarch::isa::MemoryWrite {
            address: if name == "ibex" { 0x00110000 } else { 0x80010000 },
            value: 0x89abcdef_01020304,
            expected_value: 0xaabbccdd_55667788,
        });
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(assembly.contains(", 0x1020304\n"));
        assert!(assembly.contains(", 0x89abcdef\n"));
        assert!(assembly.contains(", 0x55667788\n"));
        assert!(assembly.contains(", 0xaabbccdd\n"));
        assert!(assembly.contains("lw t4, 4(t1)"));
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn rv32_payload_trap_checks_snapshot_mpp() {
    let platform = Platform::from_config(rv32_config("ibex"), &Default::default()).unwrap();
    for (privilege, code) in [("Machine", 3), ("User", 0)] {
        let mut input = rv32_sample(0x101000);
        input.pre_registers.insert("cur_privilege".into(), json!({"enum":privilege}));
        input.pre_registers.insert("$encoding".into(), rv32_bits(0x0000000b));
        input.checks = Default::default();
        input.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
        let case = platform.isa().generate_case(&input).unwrap();
        let program = platform.runner.emit_case(&case).unwrap();
        let trap = program
            .assembly
            .split_once("\npayload_trap:\n")
            .unwrap()
            .1
            .split_once("payload_trap_witness_jump:")
            .unwrap()
            .0;
        assert!(trap.contains(&format!("lw t1, 128(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {code}\n    bne t1, t2, fail_privilege")));
    }
}

#[test]
fn rv32_mret_requires_replayable_mepc() {
    let platform = Platform::from_config(rv32_config("ibex"), &Default::default()).unwrap();
    let mut input = rv32_sample(0x101000);
    input.pre_registers.insert("$encoding".into(), rv32_bits(0x30200073));
    input.post_registers.insert("nextPC".into(), rv32_bits(0x110002));
    input.checks = Default::default();
    let emit = |sample: &Sample| platform.runner.emit_case(&platform.isa().generate_case(sample).unwrap());
    assert!(emit(&input).is_err());
    for value in [0x110003, 0x110004, 0x1_00110002u64] {
        input.pre_registers.insert("mepc".into(), json!({"bits":format!("{value:064b}")}));
        assert!(emit(&input).is_err());
    }
    input.pre_registers.insert("mepc".into(), rv32_bits(0x110002));
    let program = emit(&input).unwrap();
    assert!(program
        .assembly
        .contains("li t0, 0x110002\n    csrw 0x341, t0\n    csrr t1, 0x341\n    bne t1, t0, fail_init"));
    input.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    assert!(emit(&input).is_err());
}

#[test]
fn vexriscv_checks_mpp_and_preserves_interrupt_bits() {
    let config = rv32_config("vexriscv");
    let status = &config.architecture["symbolic_registers"]["mstatus"];
    for field in ["pin_mask", "pin_value"] {
        assert_eq!(isla_lib::config::parse_u64_value(&status[field], field).unwrap(), 0x1800);
    }
    let platform = Platform::from_config(config, &Default::default()).unwrap();
    let mut input = rv32_sample(0x80001000);
    for value in [0, 0x800, 0x1000, 0x1800, 0x1808, 0x1880, 0x1888] {
        input.pre_registers.insert("mstatus".into(), rv32_bits(value));
        let result = platform.isa().generate_case(&input);
        if value & 0x1800 != 0x1800 {
            assert!(result.is_err());
        } else {
            let program = platform.runner.emit_case(&result.unwrap()).unwrap();
            assert!(program.assembly.contains("csrw mstatus, t0\n    csrr t1, mstatus\n    bne t1, t0, fail_init"));
        }
    }
}

#[test]
fn vexriscv_checks_full_access_even_when_sail_traps() {
    let mut config = rv32_config("vexriscv");
    // 即使其他 PMA 区域也标为 RAM，Spike 仍只装载复位地址起的窗口。
    let regions = config.architecture["pma_regions"].as_array_mut().unwrap();
    let mut extra = regions[0].clone();
    extra["name"] = "extra_ram".into();
    extra["base"] = "0x7f000000".into();
    regions.insert(0, extra);
    let platform = Platform::from_config(config, &Default::default()).unwrap();
    let mut input = rv32_sample(0x80001000);
    input.checks = Default::default();
    for (word, cause) in [(0x0000a103, "E_Load_Access_Fault"), (0x0020a023, "E_SAMO_Access_Fault")] {
        input.pre_registers.insert("$encoding".into(), rv32_bits(word));
        for address in [0x7ffffffc, 0x80000000, 0x80010000, 0x80fffffc, 0x80fffffe, 0x81000000, 0xf00fff00, 0xf00fff20]
        {
            input.pre_registers.insert("x1".into(), rv32_bits(address));
            input.result = json!({"ctor":"Memory_Exception","value":{"struct":{
                "tuple#%bv32_%union zExceptionType0":rv32_bits(address),
                "tuple#%bv32_%union zExceptionType1":{"ctor":cause,"value":{"unit":true}}
            }}});
            let case = platform.isa().generate_case(&input).unwrap();
            let result = platform.runner.emit_case(&case);
            if matches!(address, 0x80010000 | 0x80fffffc) {
                result.unwrap();
            } else {
                assert_eq!(result.err(), Some(CaseGenerationError::OutsideCommonRam(u64::from(address))));
            }
        }
    }
}

#[test]
fn every_platform_matches_exact_rules_with_selected_policy() {
    use crate::isarch::fuzz::{difftest::tests::mock_comparison, KnownBugPolicy};
    use observation::MismatchCategory;
    let base = config();
    let isa = Riscv64Isa::with_replay(Riscv64Isa::replay_config(&base.architecture, &base.harness).unwrap());
    let mut case = crate::isarch::isa::SampleCodec::generate_case(&isa, &sample()).unwrap();
    case.riscv_mut().pte_addresses.clear();
    case.riscv_mut().pte_levels.clear();
    case.riscv_mut().scalar_access.as_mut().unwrap().va = 0x80002000;
    let rule = json!({"key":{"ptes":[],"dut_cause":5,"ref_cause":13,"isla_consistent_side":"ref",
        "instruction":"0x0000b103","effective_address":"0x0000000080002000"},"reason":"测试差异","rule_id":"R-TEST"});
    for name in [
        "riscv64_xiangshan",
        "riscv64_ara",
        "riscv64_boom",
        "riscv64_rocket",
        "riscv64_cva6",
        "riscv64_vexiiriscv",
        "riscv32_ibex",
        "riscv32_vexriscv",
    ] {
        for (policy, filtered) in
            [(KnownBugPolicy::Filter, true), (KnownBugPolicy::Guide, false), (KnownBugPolicy::Seed, false)]
        {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/{name}.toml"));
            let mut config = PlatformConfig::load(&path, None).unwrap().unwrap();
            config.rules.known_bugs.push(rule.clone());
            let platform =
                Platform::from_config(config, &CliOverrides { known_bug_policy: policy, ..Default::default() })
                    .unwrap();
            let mut observation = mock_comparison(1, 1, "dut!=ref");
            platform.rules.apply(&case, &mut observation);
            assert_eq!(observation.mismatch.category, MismatchCategory::KnownBug, "{name}");
            assert_eq!(observation.mismatch.filtered, filtered);
            assert_eq!(observation.mismatch.rule_id.as_deref(), Some("R-TEST"));
            assert_eq!(observation.mismatch.details["policy"], json!(policy));
            let mut failed = mock_comparison(2, 2, "dut!=ref");
            failed.status = RunStatus::InfraError("测试".into());
            platform.rules.apply(&case, &mut failed);
            assert_eq!(failed.mismatch.category, MismatchCategory::Unknown);
        }
    }
    let mut config = rv32_config("ibex");
    config.rules.allowed_mismatches.push(rule.clone());
    config.rules.known_bugs.push(rule);
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    let mut observation = mock_comparison(1, 1, "dut!=ref");
    platform.rules.apply(&case, &mut observation);
    assert_eq!(observation.mismatch.category, MismatchCategory::AllowedMismatch);
    assert!(observation.mismatch.filtered);
}

#[test]
fn rv32_reset_zero_menvcfg_skips_only_unwritten_zero_state() {
    for (name, pc) in [("vexriscv", 0x80001000), ("ibex", 0x00101000)] {
        let platform = Platform::from_config(rv32_config(name), &Default::default()).unwrap();
        let mut input = rv32_sample(pc);
        input.pre_registers.insert("menvcfg".into(), json!({"struct":{"bits":{"bits":"0".repeat(64)}}}));
        input.checks.preserved_registers.insert("menvcfg".into());
        let case = platform.isa().generate_case(&input).unwrap();
        let asm = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(!asm.contains("0x30a"), "{name}");

        input.checks.preserved_registers.clear();
        input.pre_registers.insert("menvcfg".into(), rv32_bits(1));
        let case = platform.isa().generate_case(&input).unwrap();
        assert_eq!(
            platform.runner.emit_case(&case).err(),
            Some(CaseGenerationError::UnobservableState("menvcfg".into()))
        );

        input.pre_registers.insert("$encoding".into(), rv32_bits(0x30a01073));
        input.pre_registers.insert("menvcfg".into(), rv32_bits(0));
        input.post_registers.insert("menvcfg".into(), rv32_bits(0));
        input.checks.written_registers = ["menvcfg".into()].into();
        let case = platform.isa().generate_case(&input).unwrap();
        assert_eq!(
            platform.runner.emit_case(&case).err(),
            Some(CaseGenerationError::UnobservableState("menvcfg".into()))
        );
    }
}

#[test]
fn rv32_preserved_architectural_csrs_and_synthetic_state() {
    let platform = Platform::from_config(rv32_config("ibex"), &Default::default()).unwrap();
    let mut sample = rv32_sample(0x101000);
    for name in ["mstatus", "mcounteren", "__isla_internal", "tlb", "pma_regions"] {
        sample.checks.preserved_registers.insert(name.into());
    }
    for name in ["__isla_internal", "tlb", "pma_regions"] {
        sample.post_registers.insert(name.into(), json!({"vector":[]}));
    }
    sample.pre_registers.insert("mcounteren".into(), rv32_bits(5));
    sample.post_registers.insert("mcounteren".into(), rv32_bits(5));
    sample.pre_registers.insert("$encoding".into(), rv32_bits(0x306022f3));
    let case = platform.isa().generate_case(&sample).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(asm.contains("li t0, 0x5\n    csrw 0x306, t0"));
    assert!(asm.contains("csrr t1, 0x306\n    li t2, 0x5\n    bne t1, t2, fail_csr"));
    assert!(asm.contains("lw t1, 128(t0)\n    li t2, 0x1800\n    bne t1, t2, fail_csr"));
    sample.checks.nondeterministic_registers.insert("mcounteren".into());
    let case = platform.isa().generate_case(&sample).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(!asm.split_once("check_result:").unwrap().1.contains("csrr t1, 0x306"));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    let case = platform.isa().generate_case(&sample).unwrap();
    assert_eq!(
        platform.runner.emit_case(&case).err(),
        Some(CaseGenerationError::UnobservableState("CSR 的特权级或只读属性".into()))
    );
}

#[test]
fn rv32_pmp_uses_four_slots_per_consecutive_csr() {
    let mut config = rv32_config("ibex");
    config.architecture["const_primops"]["sys_pmp_count"] = "16 : %i64".into();
    config.architecture["const_primops"]["sys_pmp_usable_count"] = "16 : %i64".into();
    config.harness.as_table_mut().unwrap().insert("pmp_address_bits".into(), 32.into());
    let platform = Platform::from_config(config, &Default::default()).unwrap();
    let mut input = rv32_sample(0x101000);
    input.pre_registers.insert("pmpaddr_n".into(), json!({"vector":vec![rv32_bits(0);16]}));
    input
        .pre_registers
        .insert("pmpcfg_n".into(), json!({"vector":vec![json!({"struct":{"bits":{"bits":"00011001"}}});16]}));
    let case = platform.isa().generate_case(&input).unwrap();
    let harness = runners::riscv::prepare(&case, crate::isarch::isa::riscv::EntryMode::Mprv, None, false).unwrap();
    assert!(harness.init.contains("li t0, 0x19191919\n    csrw pmpcfg1, t0"));
    assert!(harness.checks.contains("csrw pmpcfg2, zero\n    csrw pmpcfg3, zero"));
}

#[test]
fn rv32_hardware_only_uses_elf32_snapshot_and_serial() {
    let platform = Platform::from_config(rv32_config("ibex"), &Default::default()).unwrap();
    let mut case = platform.isa().generate_case(&rv32_sample(0x101000)).unwrap();
    case.expected = crate::isarch::isa::ExpectedOutcome::UnmodeledSailException { location: "未建模".into() };
    let program = platform.runner.emit_case(&case).unwrap();
    assert!(program.assembly.contains("sw s2, 16(s4)"));
    assert!(program.assembly.contains("li s9, 0x20000"));
    assert!(program.assembly.contains("li s5, 35"));
    let dir = std::env::temp_dir().join(format!("rv32-evidence-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let artifact = build_elf(&program, &platform.tools, &dir, None).unwrap();
    platform.runner.verify_elf(&artifact, &case).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "需要本机 Ibex、VexiiRiscv 和 Spike"]
fn real_hardware_only_checks_both_pc_paths_and_float() {
    let root = std::path::PathBuf::from(std::env::var_os("ISLA_PLATFORM_DIR").unwrap());
    let output = std::path::PathBuf::from(std::env::var_os("ISLA_EVIDENCE_OUTPUT").unwrap());
    for (index, (config, word, pc, words)) in [
        ("riscv32_ibex", 0x00128293u32, 0x101004u64, 33),
        ("riscv64_vexiiriscv", 0x00000463, 0x80001008, 33),
        ("riscv64_vexiiriscv", 0x00001463, 0x80001004, 33),
        ("riscv64_vexiiriscv", 0x022081d3, 0x80001004, 66),
    ]
    .into_iter()
    .enumerate()
    {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/{config}.toml"));
        let settings = PlatformConfig::load(&path, Some(&root)).unwrap().unwrap();
        let platform = Platform::from_config(settings, &Default::default()).unwrap();
        let mut input = rv32_sample(0x101000);
        input.terminal = isla_lib::executor::samples::Terminal::SailException { throw_location: "未建模".into() };
        if index != 0 {
            input.pre_registers = BTreeMap::from([
                ("$encoding".into(), rv32_bits(word)),
                ("PC".into(), json!({"bits":format!("{:064b}",0x80001000u64)})),
                ("nextPC".into(), json!({"bits":format!("{:064b}",0x80001004u64)})),
                ("mstatus".into(), json!({"bits":format!("{:064b}",if index==3 {0x6000} else {0})})),
                ("cur_privilege".into(), json!({"enum":"Machine"})),
            ]);
        }
        let result =
            platform.run_case(&output, index, &input, &AtomicBool::new(false), &FeedbackSelection::None).observation;
        assert!(result.agree, "{result:#?}");
        for side in [result.dut, result.reference] {
            let actual = side.evidence["retired_poststate"].as_array().unwrap();
            assert_eq!(actual.len(), words);
            assert_eq!(actual[0], pc);
            assert_eq!(actual[6], 0);
            if index == 3 {
                assert_eq!(actual[36], 0);
                assert_eq!(actual[65], 0);
            }
        }
    }
}

#[test]
fn platform_dut_min_cpu_percent_parses_and_rejects_invalid_values() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let base_cfg = PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None).unwrap().unwrap();
    assert_eq!(base_cfg.dut.min_cpu_percent, None);

    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("isla-platform-min-cpu-{nonce}"));
    std::fs::create_dir_all(&dir).unwrap();
    let include_path = root.join("configs/riscv64_xiangshan.toml");
    let known_bugs_path = root.join("configs/rules/xiangshan-known-bugs.json");

    let valid_path = dir.join("valid.toml");
    std::fs::write(
        &valid_path,
        format!(
            "includes = [\"{}\"]\n\n[platform.dut]\nname = \"XiangShan\"\nexecutable = \"emu\"\nmin_cpu_percent = 350\n\n[platform.rules]\nknown_bugs = \"{}\"\n",
            include_path.display(),
            known_bugs_path.display()
        ),
    )
    .unwrap();
    let loaded = PlatformConfig::load(&valid_path, None).unwrap().unwrap();
    assert_eq!(loaded.dut.min_cpu_percent, Some(350.0));

    for bad in ["0", "-1", "-350.5", "inf", "nan"] {
        let bad_path = dir.join(format!("bad-{bad}.toml"));
        std::fs::write(
            &bad_path,
            format!(
                "includes = [\"{}\"]\n\n[platform.dut]\nname = \"XiangShan\"\nexecutable = \"emu\"\nmin_cpu_percent = {bad}\n\n[platform.rules]\nknown_bugs = \"{}\"\n",
                include_path.display(),
                known_bugs_path.display()
            ),
        )
        .unwrap();
        let err = PlatformConfig::load(&bad_path, None).unwrap_err();
        assert!(err.contains("min_cpu_percent"), "预期报错包含 min_cpu_percent，实际：{err}");
    }

    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn 链式序列遍历校验全部_csr_与_atomic_指令() {
    let mut config = rv32_config("ibex");
    config.architecture["const_primops"]["sys_pmp_count"] = "16 : %i64".into();
    config.architecture["const_primops"]["sys_pmp_usable_count"] = "16 : %i64".into();
    config.harness.as_table_mut().unwrap().insert("pmp_address_bits".into(), 32.into());
    let platform = Platform::from_config(config, &Default::default()).unwrap();

    // 1. 第 1 条为合法 CSR 读（csrrs x1, misa, x0），第 2 条为不可观测 CSR（csrrs x2, mscratch, x0）
    let mut csr_input = rv32_sample(0x101000);
    let misa_read = 0x3010_20f3u32;
    csr_input.pre_registers.insert("$encoding".into(), json!({"bits": format!("{misa_read:032b}")}));
    let mut csr_case = platform.isa().generate_case(&csr_input).unwrap();
    let mscratch_read = 0x3400_2173u32.to_le_bytes().to_vec();
    csr_case.chained_suffix = vec![mscratch_read];
    let csr_err = runners::riscv::prepare(&csr_case, crate::isarch::isa::riscv::EntryMode::Mprv, None, true)
        .err()
        .expect("第 2 条非法 CSR 必须被拦截");
    assert_eq!(csr_err.to_string(), "无法无损观测状态 mscratch");

    // 2. 第 1 条为合法原子指令（amoadd.w x1, x2, (x3)），第 2 条为 SC（sc.w x4, x2, (x3)）
    let mut amo_case = platform.isa().generate_case(&rv32_sample(0x101000)).unwrap();
    amo_case.instruction_bytes = 0x0021_a0afu32.to_le_bytes().to_vec();
    let sc_w = 0x1821_a22fu32.to_le_bytes().to_vec();
    amo_case.chained_suffix = vec![sc_w];
    let amo_err = runners::riscv::prepare(&amo_case, crate::isarch::isa::riscv::EntryMode::Mprv, None, true)
        .err()
        .expect("第 2 条 SC 指令必须被拦截");
    assert_eq!(amo_err, crate::isarch::isa::CaseGenerationError::UnloadableReservation);
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn multichain_addi_then_paged_load_walks_ptes_and_prepares_context() {
    use crate::isarch::isa::riscv::{EntryMode, RiscvPte};
    use isla_lib::executor::samples::{MemoryCell, ShadowSpec};

    let config = config();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    let mut sample = sample();

    // 第 1 条：ADDI x1, x1, 8 (0x00808093)，修改基址寄存器 x1（RAW 依赖）
    // 第 2 条：LD x2, 0(x1) (0x0000b103)，S 态 Sv39 分页访存新地址 0x0000_2008
    let addi: u32 = 0x0080_8093;
    let ld: u32 = 0x0000_b103;
    let root_pa: u64 = 0x8020_0000;
    let l1_pa: u64 = 0x8020_1000;
    let l0_pa: u64 = 0x8020_2000;
    let data_pa: u64 = 0x8020_3000;
    let va_after_addi: u64 = 0x0000_2008; // VPN2=0, VPN1=0, VPN0=2, offset=8

    sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{addi:032b}")}));
    sample.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    // Sv39 (mode=8) + root PPN
    let satp = (8u64 << 60) | (root_pa >> 12);
    sample.pre_registers.insert("satp".into(), json!({"bits": format!("{satp:064b}")}));
    sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", va_after_addi - 8)}));
    sample.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    sample.post_registers.insert("x1".into(), json!({"bits": format!("{:064b}", va_after_addi)}));
    sample.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 0x1122_3344_5566_7788u64)}));

    // L2[0] -> l1_pa, L1[0] -> l0_pa, L0[2] -> data_pa (V|R|W|A|D = 0xc7)
    let pte_l2 = RiscvPte::new(l1_pa >> 12, 0x1).bits;
    let pte_l1 = RiscvPte::new(l0_pa >> 12, 0x1).bits;
    let pte_l0 = RiscvPte::new(data_pa >> 12, 0xc7).bits;
    let mut mem_cells = Vec::new();
    for (addr, word) in [
        (root_pa + 16, 0x200000cb),
        (root_pa, pte_l2),
        (l1_pa, pte_l1),
        (l0_pa + 2 * 8, pte_l0),
        (data_pa + 8, 0x1122_3344_5566_7788u64),
    ] {
        for (i, &byte) in word.to_le_bytes().iter().enumerate() {
            mem_cells.push(MemoryCell { address: addr + i as u64, value: Some(byte), bytes: 1 });
        }
    }
    sample.pre_memory = mem_cells.clone();
    sample.post_memory = mem_cells;
    sample.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![ld.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });

    let case = platform.isa().generate_case(&sample).unwrap();
    let sys = case.riscv();
    assert!(sys.scalar_access.is_none(), "第 1 条是 ADDI，主指令标量访存应为 None");
    assert!(sys.any_scalar_access, "整条链包含第 2 条 LD，any_scalar_access 必须为 true");
    assert_eq!(sys.pte_addresses, vec![root_pa, root_pa + 16, l1_pa, l0_pa + 16]);
    assert_eq!(sys.pte_levels, vec![2, 2, 1, 0]);

    // EntryMode::Mprv 下 ADDI+LD 走 MPRV 代理；EntryMode::S 下走 S 态 mret 并下钻映射测试桩取指页。
    assert_eq!(runners::riscv::payload_privilege(&case, EntryMode::Mprv), crate::isarch::isa::Privilege::Machine);
    assert_eq!(runners::riscv::payload_privilege(&case, EntryMode::S), crate::isarch::isa::Privilege::Supervisor);
    let prepared = runners::riscv::prepare(&case, EntryMode::S, None, true).unwrap();
    assert!(prepared.init.contains("    mret\n"));
    // 测试桩数据段必须同时包含第 2 条指令的 3 级求解器 PTE 以及测试桩取指页（0x80000000 对应 L2[2]）的映射。
    assert!(prepared.data.contains(&format!("{root_pa:#x}")));
    assert!(prepared.data.contains(&format!("{l1_pa:#x}")));
    assert!(prepared.data.contains(&format!("{:#x}", l0_pa + 16)));
    assert!(prepared.data.contains(&format!("{:#x}", root_pa + 2 * 8)));

    // 固定全零 PMP 时禁止替换，必须拒绝 S 态取指。
    let mut zero_pmp = sample;
    for entry in zero_pmp.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"].as_array_mut().unwrap() {
        entry["struct"]["bits"]["bits"] = json!("00000000");
    }
    for entry in zero_pmp.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"].as_array_mut().unwrap() {
        entry["bits"] = json!("0".repeat(64));
    }
    let zero_case = platform.isa().generate_case(&zero_pmp).unwrap();
    assert_eq!(
        runners::riscv::prepare(&zero_case, EntryMode::S, None, true).err(),
        Some(CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into()))
    );
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn multichain_two_paged_accesses_collects_all_ptes_and_maps_fetch_window() {
    use crate::isarch::isa::riscv::{EntryMode, RiscvPte};
    use isla_lib::executor::samples::{MemoryCell, ShadowSpec};

    let config = config();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    let mut sample = sample();

    // 第 1 条：LD x2, 0(x1) 访问页 A (VA = 0x0000_0000: VPN2=0, VPN1=0, VPN0=0)
    // 第 2 条：SD x3, 0(x4) 访问页 B (VA = 0x0020_2000: VPN2=0, VPN1=1, VPN0=2)
    let ld: u32 = 0x0000_b103;
    let sd: u32 = 0x0032_3023;
    let root_pa: u64 = 0x8030_0000;
    let l1_pa: u64 = 0x8030_1000;
    let l0_a_pa: u64 = 0x8030_2000;
    let l0_b_pa: u64 = 0x8030_3000;
    let data_a_pa: u64 = 0x8030_4000;
    let data_b_pa: u64 = 0x8030_5000;

    sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{ld:032b}")}));
    sample.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let satp = (8u64 << 60) | (root_pa >> 12);
    sample.pre_registers.insert("satp".into(), json!({"bits": format!("{satp:064b}")}));
    sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x0000_0000u64)}));
    sample.pre_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 0xaabb_ccdd_eeff_0011u64)}));
    sample.pre_registers.insert("x4".into(), json!({"bits": format!("{:064b}", 0x0020_2000u64)}));
    sample.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    sample.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 0x5566_7788_99aa_bbccu64)}));

    let pte_l2 = RiscvPte::new(l1_pa >> 12, 0x1).bits;
    let pte_l1_a = RiscvPte::new(l0_a_pa >> 12, 0x1).bits;
    let pte_l1_b = RiscvPte::new(l0_b_pa >> 12, 0x1).bits;
    let pte_l0_a = RiscvPte::new(data_a_pa >> 12, 0xc7).bits;
    let pte_l0_b = RiscvPte::new(data_b_pa >> 12, 0xc7).bits;
    let mut pre_cells = Vec::new();
    let mut post_cells = Vec::new();
    for (addr, pre_word, post_word) in [
        (root_pa + 16, 0x200000cb, 0x200000cb),
        (root_pa, pte_l2, pte_l2),
        (l1_pa, pte_l1_a, pte_l1_a),
        (l1_pa + 8, pte_l1_b, pte_l1_b),
        (l0_a_pa, pte_l0_a, pte_l0_a),
        (l0_b_pa + 16, pte_l0_b, pte_l0_b),
        (data_a_pa, 0x5566_7788_99aa_bbccu64, 0x5566_7788_99aa_bbccu64),
        (data_b_pa, 0u64, 0xaabb_ccdd_eeff_0011u64),
    ] {
        for i in 0..8 {
            pre_cells.push(MemoryCell { address: addr + i as u64, value: Some(pre_word.to_le_bytes()[i]), bytes: 1 });
            post_cells.push(MemoryCell { address: addr + i as u64, value: Some(post_word.to_le_bytes()[i]), bytes: 1 });
        }
    }
    sample.pre_memory = pre_cells;
    sample.post_memory = post_cells;
    sample.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![sd.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });

    let case = platform.isa().generate_case(&sample).unwrap();
    let sys = case.riscv();
    assert!(sys.scalar_access.is_some());
    assert!(sys.any_scalar_access);
    assert_eq!(sys.pte_addresses, vec![root_pa, l1_pa, l0_a_pa, root_pa + 16, l1_pa + 8, l0_b_pa + 16]);
    assert_eq!(sys.pte_levels, vec![2, 1, 0, 2, 1, 0]);

    let prepared = runners::riscv::prepare(&case, EntryMode::S, None, true).unwrap();
    for pte_addr in [root_pa, l1_pa, l0_a_pa, l1_pa + 8, l0_b_pa + 16, root_pa + 16] {
        assert!(prepared.data.contains(&format!("{pte_addr:#x}")), "缺少 PTE 映射 {pte_addr:#x}");
    }
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn multichain_ld_then_jal_disables_mprv_proxy_and_checks_suffix_amo_misaligned() {
    use crate::isarch::isa::riscv::{EntryMode, RiscvPte};
    use isla_lib::executor::samples::{MemoryCell, ShadowSpec};

    let config = config();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();

    // 1. [LD; JAL] S 态分页链：即使在 EntryMode::Mprv 下也绝不能走 M 态 MPRV 代理（避免取指虚拟地址错位）。
    let mut jump_sample = sample();
    let ld: u32 = 0x0000_b103;
    let jal: u32 = 0x0080_006f; // jal x0, +8
    let root_pa: u64 = 0x8040_0000;
    let l1_pa: u64 = 0x8040_1000;
    let l0_pa: u64 = 0x8040_2000;
    let data_pa: u64 = 0x8040_3000;
    jump_sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{ld:032b}")}));
    jump_sample.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    jump_sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let satp = (8u64 << 60) | (root_pa >> 12);
    jump_sample.pre_registers.insert("satp".into(), json!({"bits": format!("{satp:064b}")}));
    jump_sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x0000_0000u64)}));
    jump_sample.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_100cu64)}));
    jump_sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_100cu64)}));
    jump_sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let mut cells = Vec::new();
    for (addr, word) in [
        (root_pa, RiscvPte::new(l1_pa >> 12, 0x1).bits),
        (l1_pa, RiscvPte::new(l0_pa >> 12, 0x1).bits),
        (l0_pa, RiscvPte::new(data_pa >> 12, 0xc7).bits),
        (data_pa, 0x42u64),
    ] {
        for (i, &byte) in word.to_le_bytes().iter().enumerate() {
            cells.push(MemoryCell { address: addr + i as u64, value: Some(byte), bytes: 1 });
        }
    }
    jump_sample.pre_memory = cells.clone();
    jump_sample.post_memory = cells;
    jump_sample.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![jal.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    let jump_case = platform.isa().generate_case(&jump_sample).unwrap();
    assert_eq!(
        runners::riscv::payload_privilege(&jump_case, EntryMode::Mprv),
        crate::isarch::isa::Privilege::Supervisor,
        "[LD; JAL] S 态链不得走 MPRV 代理"
    );

    // 2. [ADDI x1, x1, 1; LD x2, 0(x1)]（RAW 依赖导致非对齐）：在不支持非对齐的平台上必须触发 PMA 非对齐校验。
    let mut no_misaligned_cfg = self::config();
    no_misaligned_cfg.architecture["const_primops"]["plat_enable_misaligned_access"] = toml::Value::Boolean(false);
    let no_misaligned_platform = Platform::from_config(no_misaligned_cfg, &CliOverrides::default()).unwrap();
    let mut mis_sample = sample();
    let addi1: u32 = 0x0010_8093; // addi x1, x1, 1
    mis_sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{addi1:032b}")}));
    mis_sample.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    mis_sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
    mis_sample.pre_registers.insert("satp".into(), json!({"bits": "0".repeat(64)}));
    mis_sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x8020_0000u64)}));
    mis_sample.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    mis_sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    mis_sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
    let mis_cells: Vec<MemoryCell> =
        (0..8).map(|i| MemoryCell { address: 0x8020_0001 + i, value: Some(0x11), bytes: 1 }).collect();
    mis_sample.pre_memory = mis_cells.clone();
    mis_sample.post_memory = mis_cells;
    mis_sample.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![ld.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    assert_eq!(
        no_misaligned_platform.isa().generate_case(&mis_sample).err(),
        Some(CaseGenerationError::UnobservableState("PMA 非对齐访存能力".into()))
    );

    // 3. [ADDI x1, x1, 8; AMOADD.D x2, x3, (x1)]（RAW 依赖）：在无原子能力的 RAM 上必须触发 PMA 原子能力校验。
    let mut no_amo_cfg = self::config();
    for region in no_amo_cfg.architecture["pma_regions"].as_array_mut().unwrap() {
        let table = region.as_table_mut().unwrap();
        if table.get("attr").and_then(toml::Value::as_str) == Some("ram") {
            table.insert("atomic".into(), toml::Value::Boolean(false));
            table.insert("atomic_support".into(), toml::Value::String("none".into()));
        }
    }
    let no_amo_platform = Platform::from_config(no_amo_cfg, &CliOverrides::default()).unwrap();
    let mut amo_sample = sample();
    let addi8: u32 = 0x0080_8093; // addi x1, x1, 8
    let amoadd_d: u32 = 0x0030_b12f; // amoadd.d x2, x3, (x1)
    amo_sample.pre_registers.insert("$encoding".into(), json!({"bits": format!("{addi8:032b}")}));
    amo_sample.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    amo_sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
    amo_sample.pre_registers.insert("satp".into(), json!({"bits": "0".repeat(64)}));
    amo_sample.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x8020_0000u64)}));
    amo_sample.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    amo_sample.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));
    amo_sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Machine"}));
    let amo_cells: Vec<MemoryCell> =
        (0..8).map(|i| MemoryCell { address: 0x8020_0008 + i, value: Some(0x22), bytes: 1 }).collect();
    amo_sample.pre_memory = amo_cells.clone();
    amo_sample.post_memory = amo_cells;
    amo_sample.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![amoadd_d.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    assert_eq!(
        no_amo_platform.isa().generate_case(&amo_sample).err(),
        Some(CaseGenerationError::UnobservableState("PMA 原子能力".into()))
    );
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn multichain_rv64_c_addiw_clobbers_rd_and_is_not_branch() {
    use crate::isarch::isa::riscv::{EntryMode, RiscvPte};
    use isla_lib::executor::samples::{MemoryCell, ShadowSpec};

    let config = config();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();

    // C.ADDIW x10, 8 (0x2521, 16-bit, quad=1, f=1) + LD x11, 0(x10) (0x00053583)
    let c_addiw: u16 = 0x2521;
    let ld_x10: u32 = 0x0005_3583;
    let root_pa: u64 = 0x8050_0000;
    let l1_pa: u64 = 0x8050_1000;
    let l0_pa: u64 = 0x8050_2000;
    let data_pa: u64 = 0x8050_3000;
    let satp = (8u64 << 60) | (root_pa >> 12);

    // 1. [C.ADDIW x10, 8; LD x11, 0(x10)]：x10 入口为 0x2000，C.ADDIW 后访问 0x2008（足迹仅在 data_pa + 8）。
    //    若误将 RV64 C.ADDIW 识别为 RV32 C.JAL（仅标 x1），则会按旧 x10=0x2000 误报“成功访存缺少内存足迹”。
    let mut s1 = sample();
    s1.pre_registers.insert("$encoding".into(), json!({"bits": format!("{c_addiw:016b}")}));
    s1.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    s1.pre_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1002u64)}));
    s1.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    s1.pre_registers.insert("satp".into(), json!({"bits": format!("{satp:064b}")}));
    s1.pre_registers.insert("x10".into(), json!({"bits": format!("{:064b}", 0x0000_2000u64)}));
    s1.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1006u64)}));
    s1.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1006u64)}));
    s1.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let mut cells1 = Vec::new();
    for (addr, word) in [
        (root_pa, RiscvPte::new(l1_pa >> 12, 0x1).bits),
        (l1_pa, RiscvPte::new(l0_pa >> 12, 0x1).bits),
        (l0_pa + 2 * 8, RiscvPte::new(data_pa >> 12, 0xc7).bits),
        (data_pa + 8, 0x1234_5678_9abc_def0u64),
    ] {
        for (i, &byte) in word.to_le_bytes().iter().enumerate() {
            cells1.push(MemoryCell { address: addr + i as u64, value: Some(byte), bytes: 1 });
        }
    }
    s1.pre_memory = cells1.clone();
    s1.post_memory = cells1;
    s1.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![ld_x10.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    let case1 = platform.isa().generate_case(&s1).unwrap();
    assert!(case1.riscv().any_scalar_access);
    assert_eq!(case1.riscv().pte_addresses, vec![root_pa, l1_pa, l0_pa + 16]);
    assert_eq!(runners::riscv::payload_privilege(&case1, EntryMode::Mprv), crate::isarch::isa::Privilege::Machine);

    // 2. [LD x11, 0(x10); C.ADDIW x10, 8]：后缀为 RV64 C.ADDIW，is_branch_or_jump 不得误判为跳转而禁用 MPRV 代理。
    let mut s2 = sample();
    s2.pre_registers.insert("$encoding".into(), json!({"bits": format!("{ld_x10:032b}")}));
    s2.pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
    s2.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    s2.pre_registers.insert("satp".into(), json!({"bits": format!("{satp:064b}")}));
    s2.pre_registers.insert("x10".into(), json!({"bits": format!("{:064b}", 0x0000_2000u64)}));
    s2.post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1006u64)}));
    s2.post_registers.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1006u64)}));
    s2.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let mut cells2 = Vec::new();
    for (addr, word) in [
        (root_pa, RiscvPte::new(l1_pa >> 12, 0x1).bits),
        (l1_pa, RiscvPte::new(l0_pa >> 12, 0x1).bits),
        (l0_pa + 2 * 8, RiscvPte::new(data_pa >> 12, 0xc7).bits),
        (data_pa, 0xfeed_face_cafebeefu64),
    ] {
        for (i, &byte) in word.to_le_bytes().iter().enumerate() {
            cells2.push(MemoryCell { address: addr + i as u64, value: Some(byte), bytes: 1 });
        }
    }
    s2.pre_memory = cells2.clone();
    s2.post_memory = cells2;
    s2.shadow = Some(ShadowSpec {
        topology: "chain".into(),
        chained_suffix: vec![c_addiw.to_le_bytes().to_vec()],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    let case2 = platform.isa().generate_case(&s2).unwrap();
    assert_eq!(
        runners::riscv::payload_privilege(&case2, EntryMode::Mprv),
        crate::isarch::isa::Privilege::Machine,
        "RV64 C.ADDIW 不是跳转指令，不应禁用 MPRV 代理"
    );
}

#[test]
fn entry_mode_mret_disables_mprv_proxy_and_parses_runners() {
    use crate::isarch::isa::{riscv::EntryMode, Privilege};

    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();

    // U 态标量访存样本：Mprv 下代理为 Machine，Mret 下保持 User。
    let u_case = platform.isa().generate_case(&sample()).unwrap();
    assert_eq!(runners::riscv::payload_privilege(&u_case, EntryMode::Mprv), Privilege::Machine);
    assert_eq!(runners::riscv::payload_privilege(&u_case, EntryMode::Mret), Privilege::User);

    // S 态标量访存样本：Mprv 下代理为 Machine，Mret 下保持 Supervisor。
    let mut s_sample = sample();
    s_sample.pre_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    s_sample.post_registers.insert("cur_privilege".into(), json!({"enum": "Supervisor"}));
    let s_case = platform.isa().generate_case(&s_sample).unwrap();
    assert_eq!(runners::riscv::payload_privilege(&s_case, EntryMode::Mprv), Privilege::Machine);
    assert_eq!(runners::riscv::payload_privilege(&s_case, EntryMode::Mret), Privilege::Supervisor);

    // 具体回放在 EntryMode::Mret 下必须与联合求解一致，拒绝 S/U 携带 MPRV=1。
    for (priv_name, status) in [("User", 0xa00020000u64), ("Supervisor", 0xa00020800u64)] {
        let mut mprv_sample = sample();
        mprv_sample.pre_registers.insert("cur_privilege".into(), json!({"enum": priv_name}));
        mprv_sample.post_registers.insert("cur_privilege".into(), json!({"enum": priv_name}));
        mprv_sample
            .pre_registers
            .insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{status:064b}")}}}));
        let mprv_case = platform.isa().generate_case(&mprv_sample).unwrap();
        assert_eq!(
            runners::riscv::prepare(&mprv_case, EntryMode::Mret, None, true).err(),
            Some(CaseGenerationError::UnobservableState("入口改变 mstatus.MPRV/MPP 有效数据特权级".into()))
        );
    }

    // XiangShan 解析 entry_mode = "mret"（配置与 CLI 覆盖）及拒绝非法值。
    let mut xs_mret = config();
    xs_mret.runner_config.insert("entry_mode".into(), "mret".into());
    assert!(runners::xiangshan::XiangShanRunner::new(Arc::new(xs_mret), &CliOverrides::default()).is_ok());
    let cli_mret = CliOverrides { runner_entry_mode: Some("mret".into()), ..Default::default() };
    assert!(runners::xiangshan::XiangShanRunner::new(Arc::new(config()), &cli_mret).is_ok());
    let cli_bad = CliOverrides { runner_entry_mode: Some("bad".into()), ..Default::default() };
    assert_eq!(
        runners::xiangshan::XiangShanRunner::new(Arc::new(config()), &cli_bad).err().as_deref(),
        Some("香山 [platform.runner_config].entry_mode 必须为 mprv、s 或 mret")
    );

    // Chipyard 解析 entry_mode = "mret"（配置与 CLI 覆盖）及拒绝非法值。
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let load_cy = || PlatformConfig::load(&root.join("configs/riscv64_rocket.toml"), None).unwrap().unwrap();
    let mut cy_mret = load_cy();
    cy_mret.runner_config.insert("entry_mode".into(), "mret".into());
    assert!(runners::chipyard::ChipyardRunner::from_config(Arc::new(cy_mret), &CliOverrides::default()).is_ok());
    assert!(runners::chipyard::ChipyardRunner::from_config(Arc::new(load_cy()), &cli_mret).is_ok());
    assert_eq!(
        runners::chipyard::ChipyardRunner::from_config(Arc::new(load_cy()), &cli_bad).err().as_deref(),
        Some("Chipyard 入口必须为 mprv、s 或 mret")
    );
}
