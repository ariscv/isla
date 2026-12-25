use super::super::{BuiltArtifact, ExecutionRequest, PlatformRunner};
use super::*;
use crate::isarch::fuzz::platform::{observation::ObservedSideOutcome, SideObservation};
use crate::isarch::fuzz::{difftest::SIGNAL_TEST_LOCK, platform::Platform, FeedbackSelection};
use crate::isarch::isa::riscv::RiscvVectorState;
use crate::isarch::isa::{CaseGenerationError, ExpectedOutcome, Privilege};
use isla_lib::executor::samples::Sample;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fmt::Write, os::unix::fs::PermissionsExt, sync::atomic::AtomicBool};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn config() -> PlatformConfig {
    PlatformConfig::load(Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_ara.toml").as_path(), None)
        .unwrap()
        .unwrap()
}

fn sample() -> Sample {
    serde_json::from_value(json!({
        "schema_version":1,"sample_id":23,"mode":"test","path_signature":0,"class_id":null,"truncated":false,
        "pre_registers": {
            "$encoding":{"bits":format!("{:032b}", 0x0000c183u32)},
            "PC":{"bits":format!("{:064b}", 0x80001000u64)},
            "nextPC":{"bits":format!("{:064b}", 0x80001004u64)},
            "x1":{"bits":format!("{:064b}", 0x8010_0000u64)},
            "satp":{"bits":"0".repeat(64)}, "mstatus":{"struct":{"bits":{"bits":"0".repeat(64)}}},
            "menvcfg":{"struct":{"bits":{"bits":"0".repeat(64)}}}, "cur_privilege":{"enum":"Machine"},
            "pmpcfg_n":{"vector":[]}, "pmpaddr_n":{"vector":[]}
        },
        "post_registers":{"x3":{"bits":format!("{:064b}", 42)},
            "nextPC":{"bits":format!("{:064b}", 0x80001004u64)},"cur_privilege":{"enum":"Machine"}},
        "checks":{"written_registers":["x3"]},
        "isa_state":{"$instruction":"lbu x3, 0(x1)"},
        "pre_memory":[{"address":0x8010_0000u64,"value":42,"bytes":1}],
        "post_memory":[{"address":0x8010_0000u64,"value":42,"bytes":1}],
        "result":{"ctor":"Retire_Success","value":{"unit":true}},"ret_val":"Retire_Success(())"
    }))
    .unwrap()
}

fn work_dir(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("ara-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    directory.canonicalize().unwrap()
}

fn artifact(directory: &Path) -> BuiltArtifact {
    // 最小 ELF64 夹具，含可执行段、RW 的栈/HTIF 段和初始为零的选择字节。
    let base = 0x8000_0000u64;
    let mut elf = vec![0; 0x230];
    elf[..16].copy_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    for (offset, value) in [(16, 2u16), (18, 243), (52, 64), (54, 56), (56, 3), (58, 64)] {
        elf[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }
    elf[20] = 1;
    for (offset, value) in [(24, base), (32, 64)] {
        elf[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    }
    for (header, flags, offset, address, filesz, memsz) in [
        (64, 5, 0x180u64, base, 0x80u64, 0x80u64),
        (120, 6, 0x200, base + 0x80, 16, 0x1010),
        (176, 6, 0x210, base + 0x1090, 16, 16),
    ] {
        elf[header] = 1;
        elf[header + 4] = flags;
        for (field, value) in [(8, offset), (16, address), (24, address), (32, filesz), (40, memsz), (48, 16)] {
            elf[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
        }
    }
    let path = directory.join("program.elf");
    std::fs::write(&path, elf).unwrap();
    BuiltArtifact {
        elf: path,
        elf_sha256: String::new(),
        symbols: [
            ("_start", 0),
            ("payload_ins", 0x20),
            ("after_test", 0x24),
            ("test_trap", 0x30),
            ("init_trap", 0x40),
            ("_exit", 0x50),
            ("exit_target", 0x80),
            ("_stack_bottom", 0x90),
            ("_stack_top", 0x1090),
            ("tohost", 0x1090),
            ("fromhost", 0x1098),
        ]
        .into_iter()
        .map(|(name, offset)| (name.into(), base + offset))
        .collect(),
        build_command: vec![],
    }
}

#[test]
fn registry_and_zero_pmp_replay() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    assert_eq!(platform.config().dut.name, "Ara");
    assert_eq!(platform.config().reference.name, "Spike");
    assert_eq!(platform.config().runner, "ara");
    let mut sample = sample();
    assert_eq!(platform.isa().generate_case(&sample).unwrap().riscv().pmp_entries.len(), 0);
    sample.pre_registers.remove("pmpcfg_n");
    sample.pre_registers.remove("pmpaddr_n");
    assert_eq!(platform.isa().generate_case(&sample).unwrap().riscv().pmp_entries.len(), 0);
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":[{"struct":{"bits":{"bits":"00011111"}}}]}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":[{"bits":"1".repeat(64)}]}));
    assert_eq!(platform.isa().generate_case(&sample).unwrap().riscv().pmp_entries.len(), 0);
}

#[test]
fn rejects_load_windows_outside_the_reserved_ram() {
    for (start, end) in [
        (0x7fff_fff0i64, 0x8010_0000i64),
        (0x8000_0010, 0x8010_0000),
        (0x8000_0000, 0x8000_0000),
        (0x8000_0000, 0x8100_0001),
    ] {
        let mut settings = config();
        settings.harness["reserved"] = toml::Value::Array(vec![start.into(), end.into()]);
        assert_eq!(
            AraRunner::new(Arc::new(settings), &CliOverrides::default()).err().as_deref(),
            Some("Ara 的装载窗口、退出地址或运行限额无效")
        );
    }
    let mut settings = config();
    settings.harness["reserved"] = toml::Value::Array(vec![0x8000_0000i64.into(), 0x8100_0000i64.into()]);
    assert_eq!(
        AraRunner::new(Arc::new(settings), &CliOverrides::default()).unwrap().load_window,
        [0x8000_0000, 0x8100_0000]
    );
}

#[test]
fn rejects_cycle_limits_larger_than_the_simulator_accepts() {
    let mut settings = config();
    settings.harness["max_cycles"] = toml::Value::Integer(2_147_483_647);
    assert_eq!(AraRunner::new(Arc::new(settings), &CliOverrides::default()).unwrap().dut.max_cycles, 2_147_483_647);
    let largest = CliOverrides { max_cycles: Some(2_147_483_647), ..CliOverrides::default() };
    assert_eq!(AraRunner::new(Arc::new(config()), &largest).unwrap().dut.max_cycles, 2_147_483_647);

    let mut settings = config();
    settings.harness["max_cycles"] = toml::Value::Integer(2_147_483_648);
    let settings = Arc::new(settings);
    let too_large = CliOverrides { max_cycles: Some(2_147_483_648), ..CliOverrides::default() };
    for (settings, overrides) in
        [(Arc::clone(&settings), &CliOverrides::default()), (settings, &largest), (Arc::new(config()), &too_large)]
    {
        assert_eq!(AraRunner::new(settings, overrides).err().as_deref(), Some("Ara 的 max_cycles 不得超过 2147483647"));
    }
}

#[test]
fn emits_and_verifies_the_shared_elf_layout() {
    use super::super::build_elf;

    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let case = platform.isa().generate_case(&sample()).unwrap();
    let prepared = runner.emit_case(&case).unwrap();
    assert!(prepared.assembly.contains("payload_ins:\n    .4byte 0x0000c183 # lbu x3, 0(x1)\nafter_test:"));
    assert!(prepared.assembly.contains("    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    sd a1, 0(t0)\n"));
    assert_eq!(prepared.linker_name, "ara.ld");
    let directory = work_dir("elf");
    let linked = build_elf(&prepared, &platform.tools, &directory, None).unwrap();
    assert_eq!(linked.symbols["_start"], 0x8000_0000);
    assert_eq!(linked.symbols["payload_ins"], 0x8000_1000);
    assert_eq!(linked.symbols["after_test"], 0x8000_1004);
    assert_eq!(runner.verify_elf(&linked, &case), Ok(()));
    let bypass = super::super::PreparedCase {
        assembly: prepared.assembly.replacen("after_test:\n", "after_test:\n    j _exit\n", 1),
        ..prepared
    };
    let linked = build_elf(&bypass, &platform.tools, &directory, None).unwrap();
    assert_eq!(runner.verify_elf(&linked, &case).unwrap_err(), "跳转绕过出口检查");
    let mut built = artifact(&directory);
    runner.elf_image(&built).unwrap();
    built.symbols.remove("tohost");
    assert_eq!(runner.elf_image(&built).unwrap_err(), "Ara ELF 缺少符号 tohost");
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn ara_emit_case_checks_rd_and_handles_t0_target() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let mut sample = sample();
    for rd in [3, 5, 0] {
        let word = 0x0000c003u32 | (rd << 7);
        sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{word:032b}")}));
        sample.checks.written_registers = [format!("x{rd}")].into();
        sample.post_registers.insert(format!("x{rd}"), json!({"bits":format!("{:064b}", 42)}));
        let case = platform.isa().generate_case(&sample).unwrap();
        let assembly = runner.emit_case(&case).unwrap().assembly;
        let check = format!("    ld t1, {}(t0)\n    li t2, 0x2a\n    bne t1, t2, fail_rd", rd * 8);
        assert_eq!(assembly.matches(&check).count(), usize::from(rd != 0));
    }
}

fn store_sample() -> Sample {
    let mut sample = sample();
    sample.isa_state.insert("$instruction".into(), "sb x3, 0(x1)".into());
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x00308023u32)}));
    sample.checks.written_registers.clear();
    sample.checks.written_memory.insert(0x8010_0000);
    sample.pre_registers.insert("x3".into(), json!({"bits":format!("{:064b}", 93)}));
    sample.post_memory[0].value = Some(93);
    sample
}

fn vector_sample(vlen_bits: usize, vstart: u64, vl: u64) -> Sample {
    let mut sample = sample();
    sample.isa_state.clear();
    sample.pre_memory.clear();
    sample.post_memory.clear();
    sample.checks.written_registers.clear();
    sample.pre_registers.remove("x1");
    sample.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x022081d7u32)}));
    sample.pre_registers.extend([
        ("mstatus".into(), json!({"struct":{"bits":{"bits":format!("{:064b}", 0x600)}}})),
        ("vlenb".into(), json!({"bits":format!("{:064b}",vlen_bits / 8)})),
        ("vcsr".into(), json!({"bits":"0".repeat(64)})),
        ("vstart".into(), json!({"bits":format!("{vstart:064b}")})),
        ("vtype".into(), json!({"struct":{"bits":{"bits":format!("{:064b}", 0x18)}}})),
        ("vl".into(), json!({"bits":format!("{vl:064b}")})),
        ("vr1".into(), json!({"bits":"1000000001111111".repeat(vlen_bits / 16)})),
        ("vr2".into(), json!({"bits":"0011010000010010".repeat(vlen_bits / 16)})),
    ]);
    sample
}

#[test]
fn ara_generates_vector_sample_with_exact_instruction_bytes() {
    let mut settings = config();
    settings.harness["vlen_bits"] = toml::Value::Integer(128);
    let platform = Platform::from_config(settings, &CliOverrides::default()).unwrap();
    let sample = vector_sample(128, 1, 2);
    let case = platform.isa().generate_case(&sample).unwrap();
    assert_eq!(case.instruction_bytes, [0xd7, 0x81, 0x20, 0x02]);
    assert_eq!(case.expected.trap_cause(), None);
    let expected = RiscvVectorState {
        vcsr: 0,
        vlen_bits: 128,
        vstart: 1,
        vtype: 0x18,
        vl: 2,
        vregs: BTreeMap::from([(1, [0x7f, 0x80].repeat(8)), (2, [0x12, 0x34].repeat(8))]),
    };
    assert_eq!(case.riscv().vector.as_ref(), Some(&expected));
    let mut legacy = sample.clone();
    legacy.pre_registers.remove("$encoding");
    legacy.isa_state.insert("$instruction".into(), "vadd.vv v3, v2, v1".into());
    assert_eq!(platform.isa().generate_case(&legacy).unwrap_err().to_string(), "缺少认证机器码 $encoding");

    let mut bad = sample;
    bad.pre_registers.insert("vr2".into(), json!({"bits":"0".repeat(64)}));
    assert_eq!(platform.isa().generate_case(&bad).unwrap_err().to_string(), "vr2：要求 128 位具体位串");
    bad.pre_registers.remove("vstart");
    assert_eq!(platform.isa().generate_case(&bad).unwrap_err().to_string(), "缺少向量前态 vstart");

    let mut scalar = self::sample();
    scalar.pre_registers.insert("vr2".into(), json!({"bits":"0".repeat(64)}));
    assert_eq!(platform.isa().generate_case(&scalar).unwrap().riscv().vector, None);
}

#[test]
fn ara_向量尾部非确定时仍检查活动元素和保持元素() {
    let mut settings = config();
    settings.harness["vlen_bits"] = toml::Value::Integer(128);
    let platform = Platform::from_config(settings, &CliOverrides::default()).unwrap();
    for name in ["vr3", "v3"] {
        let mut sample = vector_sample(128, 1, 2);
        sample.pre_registers.insert("vtype".into(), json!({"bits":format!("{:064b}", 0x50)}));
        sample.pre_registers.insert(name.into(), json!({"bits":"01010101".repeat(16)}));
        sample
            .post_registers
            .insert(name.into(), json!({"bits":format!("{:0128b}", 0xffff_ffff_ffff_ffff_b491_b491_5555_5555u128)}));
        sample.checks.written_registers.insert(name.into());
        sample.checks.nondeterministic_registers.insert(name.into());
        let case = platform.isa().generate_case(&sample).unwrap();
        let assembly = platform.runner.emit_case(&case).unwrap().assembly;
        for sequence in [
            "expected_v3:\n    .byte 0x55, 0x55, 0x55, 0x55, 0x91, 0xb4, 0x91, 0xb4, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55",
            "agnostic_v3:\n    .byte 0x00, 0x00, 0x01, 0x01",
            "la t2, expected_v3\n    .4byte 0x020301a7\n    li t3, 4",
            "1:  lw t4, 0(t1)\n    lw t5, 0(t2)",
            "beq t4, t5, 2f\n    beqz s3, fail_vector\n    li t5, -1\n    bne t4, t5, fail_vector",
        ] {
            assert!(assembly.contains(sequence), "{name} 缺少 {sequence}");
        }
    }
}

#[test]
fn ara_rejects_retired_vector_sample_when_vs_is_off() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let mut sample = vector_sample(2048, 0, 4);
    sample.pre_registers.get_mut("mstatus").unwrap()["struct"]["bits"]["bits"] = json!("0".repeat(64));
    assert_eq!(
        platform.isa().generate_case(&sample).unwrap_err().to_string(),
        "预期正常退休的向量样本要求 mstatus.VS 非 Off"
    );
}

#[test]
fn ara_emit_case_replays_vector_state_and_rejects_bad_vlen() {
    use crate::isarch::fuzz::platform::runners::{build_elf, BuildTools};

    let settings = || {
        let mut settings = config();
        settings.harness["vlen_bits"] = toml::Value::Integer(128);
        settings
    };
    let platform = Platform::from_config(settings(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(settings()), &CliOverrides::default()).unwrap();
    let mut case = platform.isa().generate_case(&vector_sample(128, 1, 2)).unwrap();
    case.riscv_mut().registers.insert("x5".into(), 0x1234);
    let vector = case.riscv_mut().vector.as_mut().unwrap();
    vector.vregs.insert(1, vec![0xa5; 16]);
    vector.vregs.insert(2, vec![0x3c; 16]);
    vector.vregs.insert(3, vec![0; 16]);
    let ExpectedOutcome::Retired { checks, .. } = &mut case.expected else { unreachable!() };
    checks.written_registers.insert("vr3".into());
    case.riscv_mut().post_values.insert("vr3".into(), json!({"bits":"1011010010010001".repeat(8)}));
    let prepared = runner.emit_case(&case).unwrap();
    for sequence in [
        "    csrr t1, vlenb\n    li t0, 16\n    bne t1, t0, fail_init\n",
        "    la t0, initial_v1\n    .4byte 0x02028087\n    la t0, initial_v2\n    .4byte 0x02028107\n",
        "    li t0, 0x2\n    li t1, 0x18\n    .4byte 0x8062f057\n",
        "    li t0, 0x1\n    csrw vstart, t0\n",
        "payload_ins:\n    .4byte 0x022081d7 # \nafter_test:\n",
        "    csrr t1, vtype\n    sd t1, 272(t0)\n    csrr t1, vl\n    sd t1, 280(t0)\n    csrr t1, vstart\n    sd t1, 288(t0)\n    csrr t1, vcsr\n    sd t1, 296(t0)\n",
        "    la t1, vector_snapshot\n    la t2, expected_v3\n    .4byte 0x020301a7\n    li t3, 2\n",
        "initial_v1:\n    .byte 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5\n",
    ] {
        assert_eq!(prepared.assembly.matches(sequence).count(), 1, "{sequence}");
    }
    let directory = work_dir("vector-elf");
    let built = build_elf(&prepared, &BuildTools::Gcc("riscv64-unknown-elf-gcc".into()), &directory, None).unwrap();
    assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
    assert_eq!(runner.verify_elf(&built, &case), Ok(()));
    fs::remove_dir_all(directory).unwrap();

    case.riscv_mut().vector.as_mut().unwrap().vlen_bits = 256;
    assert_eq!(runner.emit_case(&case).err(), Some(CaseGenerationError::UnobservableState("向量 VLEN".into())));
}

#[test]
#[ignore = "需要本机 Ara Verilator 与 Spike"]
fn ara_real_backends_check_scalar_and_vector_cases() {
    let platform_dir = PathBuf::from(std::env::var_os("ISLA_ARA_PLATFORM_DIR").unwrap());
    let output = PathBuf::from(std::env::var_os("ISLA_ARA_SMOKE_OUTPUT").unwrap());
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_ara.toml");
    let settings = PlatformConfig::load(&path, Some(&platform_dir)).unwrap().unwrap();
    let overrides = CliOverrides { compiler: Some("riscv64-unknown-elf-gcc".into()), ..CliOverrides::default() };
    let platform = Platform::from_config(settings, &overrides).unwrap();
    let mut rd_mismatch = sample();
    rd_mismatch.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}", 43)}));
    let mut memory_mismatch = store_sample();
    memory_mismatch.post_memory[0].value = Some(94);
    let mut vector = vector_sample(2048, 0, 4);
    vector.pre_registers.insert("vr3".into(), json!({"bits":"0".repeat(2048)}));
    vector.post_registers.insert("vr3".into(), json!({"bits":"0".repeat(1792) + &"1011010010010001".repeat(16)}));
    vector.checks.written_registers.insert("vr3".into());
    let mut tail_agnostic = vector.clone();
    tail_agnostic.pre_registers.get_mut("vtype").unwrap()["struct"]["bits"] = json!({"bits":format!("{:064b}", 0xd8)});
    let mut vector_mismatch = vector.clone();
    vector_mismatch.post_registers.insert("vr3".into(), json!({"bits":"0".repeat(2048)}));
    let mut retired = sample();
    retired.terminal = isla_lib::executor::samples::Terminal::SailException { throw_location: "退休取证".into() };
    let mut trapped = retired.clone();
    trapped.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x73)}));
    trapped.pre_memory.clear();
    trapped.post_memory.clear();
    let mut misa = trapped.clone();
    misa.terminal = isla_lib::executor::samples::Terminal::Normal;
    misa.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x301021f3)}));
    misa.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}", 0x800000000034112du64)}));
    misa.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}", 0x800000000034112du64)}));
    let misa_runner = AraRunner::new(Arc::new(config()), &overrides).unwrap();
    let misa_case = platform.isa().generate_case(&misa).unwrap();
    assert_eq!(misa_runner.emit_case(&misa_case).err(), Some(CaseGenerationError::UnobservableState("misa".into())));
    let mut mie = misa;
    mie.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}", 0x304021f3)}));
    mie.pre_registers.remove("misa");
    mie.pre_registers.insert("mie".into(), json!({"bits":format!("{:064b}", 8)}));
    mie.post_registers.insert("x3".into(), json!({"bits":format!("{:064b}", 8)}));
    let cases = [
        (retired, "agree", "neither", "retired", None),
        (trapped, "dut!=ref", "neither", "sync_trap", None),
        (mie, "agree", "both", "retired", None),
        (sample(), "agree", "both", "retired", None),
        (store_sample(), "agree", "both", "retired", None),
        (vector, "agree", "both", "retired", None),
        (tail_agnostic, "agree", "both", "retired", None),
        (rd_mismatch, "dut!=expected", "neither", "retired", Some("rd")),
        (memory_mismatch, "dut!=expected", "neither", "retired", Some("memory")),
        (vector_mismatch, "dut!=expected", "neither", "retired", Some("vector")),
        (vector_sample(2048, 0, 65), "other-failure", "unobserved", "unobserved", Some("init-trap")),
    ];
    for (index, (sample, bucket, side, outcome, reason)) in cases.into_iter().enumerate() {
        let execution = platform.run_case(&output, index, &sample, &AtomicBool::new(false), &FeedbackSelection::None);
        assert_eq!(execution.submit_index, index);
        let result = serde_json::to_value(execution.observation).unwrap();
        assert_eq!(result["agree"], bucket == "agree", "{result:#}");
        assert_eq!(result["bucket"], bucket, "{result:#}");
        assert_eq!(result["isla_consistent_side"], side);
        assert_eq!(result["reason"], json!(reason));
        for backend in ["dut", "reference"] {
            assert_eq!(result[backend]["outcome"]["kind"], outcome);
            if index == 0 {
                let poststate = result[backend]["retired_poststate"].as_array().unwrap();
                assert_eq!(poststate.len(), 34);
                assert_eq!(poststate[0], 0x80001004u64);
                assert_eq!(poststate[4], 42);
                assert_eq!(poststate[33], 0x5a5a5a5a5a5a5a2au64);
            } else if index == 1 {
                assert_eq!(result[backend]["outcome"]["tval"], if backend == "dut" { 0x73 } else { 0 });
                assert_eq!(result[backend]["outcome"]["cause"], 11);
            }
            assert_eq!(result[backend]["reason"], json!(reason));
        }
    }
}

#[test]
fn ara_emit_case_checks_expected_memory_writes() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let mut sample = store_sample();
    sample.checks.preserved_registers.insert("x4".into());
    sample.checks.nondeterministic_registers.insert("x4".into());
    sample.post_registers.insert("x4".into(), json!({"bits":format!("{:064b}",99)}));
    assert_eq!(sample.checks.written_memory, [0x8010_0000].into());
    let case = platform.isa().generate_case(&sample).unwrap();
    let assembly = runner.emit_case(&case).unwrap().assembly;
    assert!(!assembly.contains("    ld t1, 32(t0)\n    li t2, 0x63"));
    for sequence in [
        "initial_memory:\n    .dword 0x80100000, 0x5a5a5a5a5a5a5a2a\ninitial_memory_end:\n",
        "expected_memory:\n    .dword 0x80100000, 0x5a5a5a5a5a5a5a5d\nexpected_memory_end:\n",
        "    ld t3, 0(t3)\n    bne t3, t4, fail_memory\n",
        "fail_memory:\n    li t1, 17664\n    add a0, a0, t1\nfail_memory_jump:\n    j _exit\n",
    ] {
        assert_eq!(assembly.matches(sequence).count(), 1, "{sequence}");
    }
}

#[test]
fn ara_classify_rd_and_memory_mismatch_verdicts() {
    let signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
    let directory = work_dir("post-checks");
    let built = artifact(&directory);
    let mut settings = config();
    settings.dut.executable = directory.join("dut");
    settings.reference.executable = directory.join("reference");
    let settings = Arc::new(settings);
    let runner = AraRunner::new(Arc::clone(&settings), &CliOverrides::default()).unwrap();
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let sample = sample();
    let case = platform.isa().generate_case(&sample).unwrap();
    for (index, (dut_code, ref_code, bucket, side, reason, dut_reason, ref_reason)) in [
        (17472, 64, "dut!=ref", "ref", "rd", Some("rd"), None),
        (64, 17472, "dut!=ref", "dut", "rd", None, Some("rd")),
        (17728, 64, "dut!=ref", "ref", "memory", Some("memory"), None),
        (64, 17728, "dut!=ref", "dut", "memory", None, Some("memory")),
        (17472, 17472, "dut!=expected", "neither", "rd", Some("rd"), Some("rd")),
        (17728, 17728, "dut!=expected", "neither", "memory", Some("memory"), Some("memory")),
        (17472, 17728, "dut!=expected", "neither", "rd", Some("rd"), Some("memory")),
    ]
    .into_iter()
    .enumerate()
    {
        for (path, prefix, code) in
            [(&settings.dut.executable, "Core Test ", dut_code), (&settings.reference.executable, "", ref_code)]
        {
            fs::write(
                path,
                format!("#!/bin/sh\necho '{prefix}*** FAILED *** (tohost = {code})'\nexit {}\n", code & 255),
            )
            .unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let run = directory.join(index.to_string());
        fs::create_dir(&run).unwrap();
        let request =
            ExecutionRequest { submit_index: index, stop: &AtomicBool::new(false), feedback: &FeedbackSelection::None };
        let result = runner.execute(&sample, &case, &built, &run, request);
        let observation = serde_json::to_value(result.observation).unwrap();
        assert_eq!(observation["agree"], false);
        assert_eq!(observation["bucket"], bucket);
        assert_eq!(observation["isla_consistent_side"], side);
        assert_eq!(observation["isla_cause"], Value::Null);
        assert_eq!(observation["dut_cause"], Value::Null);
        assert_eq!(observation["ref_cause"], Value::Null);
        assert_eq!(observation["reason"], reason);
        assert_eq!(observation["dut"]["failed_check"], json!(dut_reason));
        assert_eq!(observation["reference"]["failed_check"], json!(ref_reason));
        for side in ["dut", "reference"] {
            assert!(observation[side].get("stderr_log").is_none());
        }
    }
    fs::remove_dir_all(directory).unwrap();
    drop(signal_lock);
}

#[test]
fn rejects_overlapping_loads_and_aliased_exit_selector() {
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let directory = work_dir("load-ranges");
    let built = artifact(&directory);
    let original = fs::read(&built.elf).unwrap();
    for (offset, value, expected) in [
        (160, 0x1011u64, "Ara ELF 的 PT_LOAD 内存区间重叠"),
        (184, 0x200, "Ara ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射"),
        (72, 0x190, "Ara ELF 的退出选择字节文件偏移被多个 PT_LOAD 映射"),
    ] {
        let mut image = original.clone();
        image[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
        fs::write(&built.elf, image).unwrap();
        assert_eq!(runner.elf_image(&built).unwrap_err(), expected);
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn executes_and_compares_observed_outcomes() {
    let signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
    let directory = work_dir("execute,%Error,Assertion failed");
    let built = artifact(&directory);
    let mut settings = config();
    settings.dut.executable = directory.join("dut");
    settings.reference.executable = directory.join("reference");
    settings.dut.verilator_coverage = true;
    let settings = Arc::new(settings);
    let runner = AraRunner::new(Arc::clone(&settings), &CliOverrides::default()).unwrap();
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let sample = sample();
    let mut case = platform.isa().generate_case(&sample).unwrap();
    let fixtures = [
        (
            0,
            "Core Test *** FAILED *** (tohost = 64)",
            "*** FAILED *** (tohost = 64)",
            64,
            64,
            true,
            "agree",
            "both",
            None,
            None,
            "retired",
            "retired",
        ),
        (
            4,
            "Core Test *** FAILED *** (tohost = 132)",
            "*** FAILED *** (tohost = 130)",
            132,
            130,
            false,
            "dut!=ref",
            "dut",
            Some(4),
            Some(2),
            "trap:4",
            "trap:2",
        ),
        (
            0,
            "Core Test *** FAILED *** (tohost = 128)",
            "*** FAILED *** (tohost = 64)",
            128,
            64,
            false,
            "dut!=ref",
            "ref",
            Some(0),
            None,
            "trap:0",
            "retired",
        ),
        (
            0,
            "Simulation timeout of 2000000 cycles reached, shutting down simulation.",
            "*** FAILED *** (tohost = 65)",
            0,
            65,
            false,
            "limit",
            "unobserved",
            None,
            None,
            "cycle-limit",
            "init-trap",
        ),
        (
            0,
            "%Error: Assertion failed",
            "*** FAILED *** (tohost = 64)",
            134,
            1,
            false,
            "framework-abort",
            "unobserved",
            None,
            None,
            "assertion",
            "invalid-exit",
        ),
        (
            0,
            "Ara process terminated by signal",
            "*** FAILED *** (tohost = 64)",
            -15,
            64,
            false,
            "other-failure",
            "ref",
            None,
            None,
            "signal",
            "retired",
        ),
    ];
    for (
        index,
        (isla, dut_log, ref_log, dut_code, ref_code, agree, bucket, side, dut, reference, dut_outcome, ref_outcome),
    ) in fixtures.into_iter().enumerate()
    {
        for (path, checks, log, status) in [
            (
                &settings.dut.executable,
                concat!(
                    "[ \"$4\" = 'ram,program.elf,elf' ] && [ -f program.elf ] || exit 99\n",
                    "if [ -n \"${ARA_COVERAGE_FILE:-}\" ]; then\n",
                    "printf \"COVERAGE-3\\nC 'ara_point' 2\\n\" > \"$ARA_COVERAGE_FILE\"\n",
                    "echo 'cycleCnt = 64, IPC = 1.5'\n",
                    "fi\n",
                ),
                dut_log,
                dut_code,
            ),
            (&settings.reference.executable, "sleep 0.05\n", ref_log, ref_code),
        ] {
            let exit = if status == -15 { "kill -TERM $$".into() } else { format!("exit {status}") };
            std::fs::write(path, format!("#!/bin/sh\n{checks}printf '%s\\n' '{log}'\n{exit}\n")).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
        }
        let run = directory.join(index.to_string());
        std::fs::create_dir(&run).unwrap();
        case.expected = if isla == 0 {
            ExpectedOutcome::Retired {
                next_pc: 0x80001004,
                post_privilege: Privilege::Machine,
                checks: Default::default(),
            }
        } else {
            ExpectedOutcome::SyncTrap {
                cause: isla,
                tval: None,
                source_privilege: Privilege::Machine,
                partial_checks: Default::default(),
            }
        };
        let feedback = if index == 0 { FeedbackSelection::All } else { FeedbackSelection::None };
        let request = ExecutionRequest { submit_index: index, stop: &AtomicBool::new(false), feedback: &feedback };
        let mut execution = runner.execute(&sample, &case, &built, &run, request);
        assert_eq!(execution.submit_index, index);
        let mut expected_log = String::new();
        if index == 0 {
            expected_log.push_str("cycleCnt = 64, IPC = 1.5\n");
            assert_eq!(execution.perf_counters, BTreeMap::from([("hardware_cycles".into(), 64)]));
            assert_eq!(execution.read_coverage(), Some(BTreeMap::from([("ara_point".into(), 2)])));
            assert_eq!(execution.observation.dut.evidence["perf_gauges"]["IPC"], json!([1.5]));
        } else {
            assert!(execution.perf_counters.is_empty());
            assert!(execution.coverage_file.is_none());
        }
        let result = execution.observation;
        let ara_command = json!([settings.dut.executable, "-c", "2000000", "-l", "ram,program.elf,elf"]);
        assert_eq!(result.dut.evidence["command"], ara_command);
        assert_eq!(result.evidence["command"], ara_command);
        assert_eq!(result.evidence["log"], json!(run.join("ara/run.log")));
        let (exit_code, signal) = [
            (Some(64), None),
            (Some(132), None),
            (Some(128), None),
            (Some(0), None),
            (Some(134), None),
            (None, Some(15)),
        ][index];
        assert_eq!(result.evidence["exit_code"], json!(exit_code));
        assert_eq!(result.evidence["signal"], json!(signal));
        assert_eq!(result.evidence["log_complete"], true);
        let elapsed = result.evidence["elapsed"].as_f64().unwrap();
        let dut_elapsed = result.dut.evidence["elapsed"].as_f64().unwrap();
        let spike_elapsed = result.reference.evidence["elapsed"].as_f64().unwrap();
        assert!(spike_elapsed >= 0.05);
        assert!(elapsed >= dut_elapsed + spike_elapsed);
        assert_eq!(fs::read_to_string(run.join("ara/run.log")).unwrap(), format!("{expected_log}{dut_log}\n"));
        assert_eq!(
            result.reference.evidence["command"],
            json!([
                settings.reference.executable,
                "--isa=rv64gcv_zfh_zvfh_zvl2048b",
                "--pmpregions=0",
                "-m0x80000000:0x1000000",
                run.join("spike/program.elf")
            ])
        );
        assert_eq!(
            (result.agree, result.bucket.as_str(), result.dut_cause, result.ref_cause),
            (agree, bucket, dut, reference)
        );
        assert_eq!(serde_json::to_value(result.isla_consistent_side).unwrap(), side);
        assert_eq!(result.mismatch.group_key["direction"], side);
        assert_eq!(result.mismatch.group_key["isla"], if isla == 0 { json!("retired") } else { json!({"trap":4}) });
        let outcome = |side: &SideObservation| match &side.outcome {
            ObservedSideOutcome::Retired => "retired".into(),
            ObservedSideOutcome::SyncTrap { cause, .. } => format!("trap:{cause}"),
            ObservedSideOutcome::Unobserved { reason, .. } => reason.clone(),
            other => panic!("意外结局 {other:?}"),
        };
        assert_eq!(outcome(&result.dut), dut_outcome);
        assert_eq!(outcome(&result.reference), ref_outcome);
        let mut image = std::fs::read(&built.elf).unwrap();
        assert_eq!(image[0x200], 0);
        assert_eq!(fs::read(run.join("ara/program.elf")).unwrap(), image);
        image[0x200] = 1;
        assert_eq!(std::fs::read(run.join("spike/program.elf")).unwrap(), image);
    }
    std::fs::remove_dir_all(directory).unwrap();
    drop(signal_lock);
}

#[test]
fn recognizes_assertion_diagnostics_without_matching_paths() {
    for diagnostic in [
        "%Error: Assertion failed",
        "[980] %Error: ara_tb_verilator.sv:47: Assertion failed in TOP.ara_tb_verilator",
        "Assertion failed: invalid state",
    ] {
        assert_eq!(decode_exit(diagnostic, "", -6, Backend::Ara, None).failure(), Some(Failure::Assertion));
    }
    let log = "Loading fixtures/%Error: records/Assertion failed/program.elf\n\
               %Error-cases/Assertion failed/program.elf\n\
               Assertion failed/program.elf\n\
               Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(log, "", 64, Backend::Ara, None), Outcome::Observed { code: 64, failed_check: None });
}

#[test]
fn rejects_exit_codes_without_a_unique_matching_marker() {
    let retired = "Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(
        decode_exit(&format!("{retired}\n{retired}"), "", 64, Backend::Ara, None).failure(),
        Some(Failure::InvalidExit)
    );
    assert_eq!(
        decode_exit("Core Test *** FAILED *** (tohost = 320)", "", 64, Backend::Ara, None).failure(),
        Some(Failure::InvalidExit)
    );
    assert_eq!(decode_exit("", "", 64, Backend::Spike, None).failure(), Some(Failure::InvalidExit));
    assert_eq!(decode_exit(retired, "", -6, Backend::Ara, None).failure(), Some(Failure::Signal));
}

#[test]
fn hardware_only_exit_requires_matching_actual_trace_words() {
    use crate::isarch::fuzz::platform::observation::compare;
    let expected = ExpectedOutcome::UnmodeledSailException { location: "未建模".into() };
    let words = |name, code, words: &[u64]| {
        let encoded = words.iter().fold(EVIDENCE_PREFIX.to_owned(), |mut text, word| {
            write!(text, "{word:016x}").unwrap();
            text
        });
        Outcome::Observed { code, failed_check: None }.observation(
            name,
            &expected,
            Privilege::Machine,
            json!({"hardware_evidence":parse_hardware_evidence(&encoded)}),
            Some(2),
        )
    };
    for (left, right, code, agree) in [
        (&[64, 0x80001004, 42][..], &[64, 0x80001004, 42][..], 64, true),
        (&[64, 0x80001004, 42][..], &[64, 0x80001004, 43][..], 64, false),
        (&[64, 0x80001004, 42][..], &[64, 0x80001004][..], 64, false),
        (&[130, 0][..], &[130, 0][..], 130, true),
        (&[130, 0][..], &[130, 1][..], 130, false),
        (&[130, 0][..], &[130][..], 130, false),
        (&[130, 0][..], &[131, 0][..], 130, false),
    ] {
        assert_eq!(compare(&expected, &words("Ara", code, left), &words("Spike", code, right)).2, agree);
    }
    let duplicate = format!("{EVIDENCE_PREFIX}0000000000000082\n{EVIDENCE_PREFIX}0000000000000082");
    assert_eq!(parse_hardware_evidence(&duplicate), None);
}

#[test]
fn hardware_only_exports_compressed_branch_csr_vector_and_float() {
    let platform = Platform::from_config(config(), &Default::default()).unwrap();
    let mut case = platform.isa().generate_case(&sample()).unwrap();
    case.memory_writes.clear();
    case.expected = ExpectedOutcome::UnmodeledSailException { location: "未建模".into() };
    for bytes in [vec![0x85, 0], vec![0x63, 0x94, 0, 0], vec![0xf3, 0x21, 0, 0x30]] {
        case.instruction_bytes = bytes;
        let asm = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(asm.contains("3:  li s5, 35\n"));
        if case.instruction_bytes == [0x63, 0x94, 0, 0] {
            assert!(asm.contains("landing_ecall:\n    .dword 0x80001008"));
            assert!(asm.contains("retired_witness_jump:"));
            assert!(asm.contains("sd s2, 16(s4)"));
        }
    }
    case.instruction_bytes = vec![0xd3, 0x81, 0x20, 0];
    case.riscv_mut().status = 0x6000;
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(asm.contains("fsd f31, 248(t1)"));
    assert!(asm.contains("csrr t3, fcsr"));
    assert!(asm.contains("3:  li s5, 68\n"));
    let mut case = platform.isa().generate_case(&vector_sample(2048, 0, 4)).unwrap();
    case.expected = ExpectedOutcome::UnmodeledSailException { location: "未建模".into() };
    assert!(platform.runner.emit_case(&case).unwrap().assembly.contains("3:  li s5, 35\n"));
}

#[test]
fn machine_trap_keeps_supervisor_status_observable() {
    let platform = Platform::from_config(config(), &Default::default()).unwrap();
    let mut input = sample();
    input.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x00808067)}));
    input.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x80100008u64)}));
    input.pre_registers.insert("sstatus".into(), json!({"bits":"0".repeat(64)}));
    input.checks.written_registers.clear();
    input.checks.preserved_registers.insert("sstatus".into());
    let case = platform.isa().generate_case(&input).unwrap();
    let asm = platform.runner.emit_case(&case).unwrap().assembly;
    assert!(asm.contains("csrr s4, sstatus"));
    assert!(asm.contains("mv t1, s4\n    li t2, 0x0\n    bne t1, t2, fail_csr"));
}

#[test]
fn preserved_misa_uses_each_side_initial_value_and_envcfg_follows_config() {
    let mut input = sample();
    input.pre_registers.insert("misa".into(), json!({"bits":format!("{:064b}",0x800000000034112du64)}));
    input.checks.preserved_registers.extend(["misa".into(), "menvcfg".into(), "mcause".into()]);
    input.pre_registers.insert("mcause".into(), json!({"bits":format!("{:064b}",11)}));
    for reset_zero in [true, false] {
        let mut settings = config();
        settings.harness["menvcfg_reset_zero"] = reset_zero.into();
        let platform = Platform::from_config(settings, &Default::default()).unwrap();
        let case = platform.isa().generate_case(&input).unwrap();
        let asm = platform.runner.emit_case(&case).unwrap().assembly;
        assert!(asm.contains("csrr t1, 0x301\n    la t2, initial_misa\n    ld t2, 0(t2)\n    bne t1, t2, fail_csr"));
        assert!(asm.contains("csrr t1, 0x342\n    li t2, 0xb\n    bne t1, t2, fail_csr"));
        if reset_zero {
            assert!(!asm.contains("csrw 0x30a"));
        } else {
            assert!(asm.contains("csrw 0x30a"));
            assert!(asm.contains("csrr t1, 0x30a\n    li t2, 0x0\n    bne t1, t2, fail_csr"));
        }
    }
}

#[test]
#[ignore = "需要本机 Spike 向量扩展和交叉工具链"]
fn spike_checks_vector_results_and_detects_preserved_csr_corruption() {
    use super::super::build_elf;
    let mut settings = config();
    settings.harness["vlen_bits"] = 128.into();
    let platform = Platform::from_config(settings, &Default::default()).unwrap();
    let runner = AraRunner::new(Arc::clone(&platform.config), &Default::default()).unwrap();
    let directory = work_dir("spike-vector");
    let run = |input: &Sample| {
        let case = platform.isa().generate_case(input).unwrap();
        let program = runner.emit_case(&case).unwrap();
        let built = build_elf(&program, &platform.tools, &directory, None).unwrap();
        runner.verify_elf(&built, &case).unwrap();
        let (mut elf, selector) = runner.elf_image(&built).unwrap();
        elf[selector] = 1;
        fs::write(&built.elf, elf).unwrap();
        let root = PathBuf::from(std::env::var_os("ISLA_PLATFORM_DIR").unwrap());
        let mut command = std::process::Command::new(root.join("spike/bin/spike"));
        command.args(["--isa=rv64gcv_zvl128b", "--pmpregions=0", "-m0x80000000:0x1000000", "program.elf"]);
        run_side(&mut command, &directory, &AtomicBool::new(false), Duration::from_secs(10), Backend::Spike, false)
            .unwrap()
            .0
    };
    for (word, expected) in [
        (0x0a2081d7u32, 0x0000000300000003u64), // vsub.vv
        (0x9620a1d7, 0x0000000a0000000a),       // vmul.vv
        (0x3a20b1d7, 0x0000000500000000),       // vslideup.vi
        (0x0220a1d7, 12),                       // vredsum.vs
        (0x622081d7, 0),                        // vmseq.vv
        (0x022091d7, 0x0000000700000007),       // vfadd.vv，两个非规格化数相加
        (0x0200e187, 0x0000000b00000009),       // vle32.v
    ] {
        let mut input = vector_sample(128, 0, 2);
        for (name, bits) in [
            ("$encoding", format!("{word:032b}")),
            ("vtype", format!("{:064b}", 0x50)),
            ("mstatus", format!("{:064b}", 0x6600)),
            ("vr1", format!("{:032b}", 2).repeat(4)),
            ("vr2", format!("{:032b}", 5).repeat(4)),
            ("vr3", "0".repeat(128)),
        ] {
            input.pre_registers.insert(name.into(), json!({"bits":bits}));
        }
        if word == 0x0200e187 {
            input.pre_registers.insert("x1".into(), json!({"bits":format!("{:064b}",0x80100000u64)}));
            input.pre_memory = [9, 0, 0, 0, 11, 0, 0, 0]
                .into_iter()
                .enumerate()
                .map(|(i, value)| isla_lib::executor::samples::MemoryCell {
                    address: 0x80100000 + i as u64,
                    bytes: 1,
                    value: Some(value),
                })
                .collect();
            input.post_memory = input.pre_memory.clone();
        }
        input.checks.written_registers.insert("vr3".into());
        input.post_registers.insert("vr3".into(), json!({"bits":format!("{expected:0128b}")}));
        assert_eq!(run(&input), Outcome::Observed { code: 64, failed_check: None }, "{word:#x}");
        if word == 0x622081d7 {
            input.post_registers.insert("vr3".into(), json!({"bits":format!("{:0128b}",1)}));
            assert_eq!(run(&input), Outcome::Observed { code: 64, failed_check: Some("vector") });
        }
    }
    // 以实际写零的载荷模拟 DUT 篡改应保持的 mcause。
    let mut input = sample();
    input.pre_registers.insert("$encoding".into(), json!({"bits":format!("{:032b}",0x34201073)}));
    input.pre_registers.insert("mcause".into(), json!({"bits":format!("{:064b}",11)}));
    input.checks.written_registers.clear();
    input.checks.preserved_registers.insert("mcause".into());
    assert_eq!(run(&input), Outcome::Observed { code: 64, failed_check: Some("csr") });
    fs::remove_dir_all(directory).unwrap();
}
