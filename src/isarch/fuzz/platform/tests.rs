use super::*;
use crate::isarch::isa::SampleCodec;
use runners::{BuiltArtifact, PreparedCase};
use std::path::PathBuf;

fn config() -> PlatformConfig {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None).unwrap().unwrap()
}

fn sample() -> Sample {
    serde_json::from_str(include_str!("../../../../tests/testcase_fixtures/sv39-load-0/sample.json")).unwrap()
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
    fn emit_case(&self, _: &crate::isarch::isa::LoweredCase) -> Result<PreparedCase, String> {
        Err("模拟测试程序生成".into())
    }

    fn verify_elf(&self, _: &BuiltArtifact) -> Result<(), String> {
        panic!("生成失败后不可验证 ELF");
    }

    fn execute(
        &self,
        _: &Sample,
        _: &crate::isarch::isa::LoweredCase,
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
        let (replay, mode) = Riscv64Isa::replay_config(&config.architecture, &config.harness)?;
        Ok(Arc::new(Riscv64Isa::with_replay(replay, mode)))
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
    assert_eq!(observation["bucket"], "worker-error");
    assert_eq!(observation["reason"], "模拟测试程序生成");
    assert_eq!(observation["dut_name"], "待测模拟模型");
    assert_eq!(observation["ref_name"], "参考模拟模型");
    assert_eq!(observation["dut_cause"], Value::Null);
    assert_eq!(observation["ref_cause"], Value::Null);
}

#[test]
fn xiangshan_runner_emits_lowered_instruction_and_verifies_exit() {
    let config = Arc::new(config());
    let overrides = CliOverrides::default();
    let (replay, mode) = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    assert_eq!(replay.pmp.entries, 64);
    assert_eq!(replay.pmp.grain, 10);
    assert!(replay.misaligned_access);
    let isa = Arc::new(Riscv64Isa::with_replay(replay, mode));
    let runner = Arc::new(runners::xiangshan::XiangShanRunner::new(config.clone(), &overrides).unwrap());
    let platform = Platform::new(config, isa.clone(), runner.clone()).unwrap();
    assert_eq!(platform.rule_ids(), &["R-XS-001"]);
    let lowered = isa.lower(&sample()).unwrap();
    assert_eq!(lowered.instruction_bytes, [0x03, 0xb1, 0, 0]);
    let prepared = runner.emit_case(&lowered).unwrap();
    assert_eq!(prepared.linker_name, "xiangshan.ld");
    assert_eq!(prepared.assembly.matches("    .4byte 0x0000b103\n").count(), 1);
    assert!(prepared.assembly.contains(concat!(
        "    csrrw t0, mscratch, t0\n    j payload_ins\n",
        ".section .text.payload, \"ax\"\n.globl payload_ins\npayload_ins:\n",
        "    .4byte 0x0000b103\n    mv x31, x2\n",
    )));
    assert!(prepared.linker.contains("  .text.payload 0x80001000 : { KEEP(*(.text.payload)) }\n"));
    assert!(prepared.linker.contains("ASSERT(payload_ins == 0x80001000,"));
    assert!(prepared.linker.contains("ASSERT(ADDR(.text.init) + SIZEOF(.text.init) <= 0x80001000,"));
    assert!(prepared.linker.contains("ASSERT(. <= 0x80100000,"));
    let directory = std::env::temp_dir().join(format!("xiangshan-fixed-payload-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    let built = build_elf(&prepared, &platform.tools, &directory).unwrap();
    assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
    assert!(built.disassembly.contains("jal\tzero,80001000 <payload_ins>"));
    runner.verify_elf(&built).unwrap();
    std::fs::remove_dir_all(directory).unwrap();
    let artifact = BuiltArtifact {
        elf: PathBuf::from("program.elf"),
        symbols: BTreeMap::new(),
        build_command: Vec::new(),
        disassembly: String::new(),
    };
    assert_eq!(runner.verify_elf(&artifact), Err("出口静态检查：失败桩符号集合错误".into()));
}
