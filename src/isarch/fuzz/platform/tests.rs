use super::*;
use runners::{BuiltArtifact, ExecutionResult, PreparedCase};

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
        _: &AtomicBool,
    ) -> Result<ExecutionResult, String> {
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
    let observation = platform.run_case(&output, 9, &sample, &stop);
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
