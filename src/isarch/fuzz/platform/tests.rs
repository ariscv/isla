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
    config.dut.name = "待测模拟模型".into();
    config.reference.name = "参考模拟模型".into();
    let overrides = CliOverrides::default();
    let mut isas = IsaRegistry::default();
    let mut runners = RunnerRegistry::default();
    assert_eq!(Platform::assemble(config, &overrides, &isas, &runners).unwrap_err(), "未注册 ISA：mock-architecture");

    let mut config = self::config();
    config.isa = "mock-architecture".into();
    config.runner = "mock-runner".into();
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
    for tool in ["gcc", "nm"] {
        let control = ProgramControl::install();
        let output = std::env::temp_dir().join(format!("build-{tool}-{}", std::process::id()));
        std::fs::create_dir(&output).unwrap();
        // 使用抽象地址，避免工作树的绝对路径超过 Unix 套接字路径上限。
        use std::os::linux::net::SocketAddrExt;
        let address = format!("isla-build-{tool}-{}", std::process::id());
        let socket =
            UnixDatagram::bind_addr(&std::os::unix::net::SocketAddr::from_abstract_name(&address).unwrap()).unwrap();
        socket.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        for name in ["gcc", "nm"] {
            let path = output.join(format!("stub-{name}"));
            let script = if name == tool {
                format!("#!/usr/bin/python3\nimport os, signal, socket\nsignal.alarm(4)\nsocket.socket(socket.AF_UNIX, socket.SOCK_DGRAM).sendto(str(os.getpid()).encode(), b'\\0{address}')\nwhile True: signal.pause()\n")
            } else {
                "#!/bin/sh\nexit 0\n".into()
            };
            std::fs::write(&path, script).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
        }
        let platform = Platform::from_config(
            config(),
            &CliOverrides { compiler: Some(output.join("stub-gcc")), ..CliOverrides::default() },
        )
        .unwrap();
        let observation = std::thread::scope(|scope| {
            let worker = scope
                .spawn(|| platform.run_case(&output, 0, &sample(), &AtomicBool::new(false), &FeedbackSelection::None));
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
    assert!(replay.misaligned_access);
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    assert_eq!(platform.rule_ids(), &["R-XS-001"]);
    let case = platform.isa().generate_case(&sample()).unwrap();
    assert_eq!(case.instruction_bytes, [0x03, 0xb1, 0, 0]);
}

#[test]
fn rv32_platforms_build_checked_elf32() {
    for (name, pc, entry) in [("ibex", 0x00101000u32, 0x00100080), ("vexriscv", 0x80001000, 0x80000000)] {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let config = PlatformConfig::load(&root.join(format!("configs/riscv32_{name}.toml")), None).unwrap().unwrap();
        assert_eq!(config.isa, "riscv32");
        assert_eq!(config.runner, name);
        let platform = Platform::from_config(config, &Default::default()).unwrap();
        let mut sample = sample();
        let bits = |value: u32| json!({"bits":format!("{value:032b}")});
        sample.pre_registers = BTreeMap::from([
            ("PC".into(), bits(pc)),
            ("nextPC".into(), bits(pc + 4)),
            ("cur_privilege".into(), json!({"enum":"Machine"})),
            ("mstatus".into(), bits(0)),
            ("satp".into(), bits(0)),
            ("x5".into(), bits(0xffffffff)),
            ("$encoding".into(), bits(0x00128293)),
        ]);
        sample.post_registers = sample.pre_registers.clone();
        sample.post_registers.insert("x5".into(), bits(0));
        sample.pre_memory.clear();
        sample.post_memory.clear();
        sample.checks = Default::default();
        sample.checks.written_registers.insert("x5".into());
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
        assert!(prepared.assembly.contains("lw t0, 16(t0)"));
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
