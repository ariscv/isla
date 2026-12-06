use super::*;
use crate::isarch::fuzz::{difftest::SIGNAL_TEST_LOCK, platform::Platform};
use std::os::unix::fs::PermissionsExt;

fn config() -> PlatformConfig {
    PlatformConfig::load(Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_ara.toml").as_path(), None)
        .unwrap()
        .unwrap()
}

fn sample() -> Sample {
    serde_json::from_value(json!({
        "schema_version":1,"sample_id":23,"mode":"test","path_signature":0,"class_id":null,"truncated":false,
        "pre_registers": {
            "x1":{"bits":format!("{:064b}", 0x8010_0000u64)},
            "satp":{"bits":"0".repeat(64)}, "mstatus":{"struct":{"bits":{"bits":"0".repeat(64)}}},
            "menvcfg":{"struct":{"bits":{"bits":"0".repeat(64)}}}, "cur_privilege":{"enum":"Machine"},
            "pmpcfg_n":{"vector":[]}, "pmpaddr_n":{"vector":[]}
        },
        "post_registers":{"x3":{"bits":format!("{:064b}", 42)}},
        "isa_state":{"$instruction":"lbu x3, 0(x1)"},
        "pre_memory":[{"address":0x8010_0000u64,"value":42,"bytes":1}],
        "post_memory":[{"address":0x8010_0000u64,"value":42,"bytes":1}],
        "result":{"ctor":"Retire_Success","value":{"unit":true}},"ret_val":"Retire_Success(())"
    }))
    .unwrap()
}

fn work_dir(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("ara-{name}-{}", std::process::id()));
    std::fs::create_dir(&directory).unwrap();
    directory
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
        disassembly: String::new(),
    }
}

#[test]
fn registry_and_zero_pmp_replay() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    assert_eq!(platform.config().dut.name, "Ara");
    assert_eq!(platform.config().reference.name, "Spike");
    assert_eq!(platform.config().runner, "ara");
    let mut sample = sample();
    assert_eq!(platform.isa().lower(&sample).unwrap().riscv().pmp_entries.len(), 0);
    sample.pre_registers.remove("pmpcfg_n");
    sample.pre_registers.remove("pmpaddr_n");
    assert_eq!(platform.isa().lower(&sample).unwrap().riscv().pmp_entries.len(), 0);
    sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector":[{"struct":{"bits":{"bits":"00011111"}}}]}));
    sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector":[{"bits":"1".repeat(64)}]}));
    assert_eq!(platform.isa().lower(&sample).unwrap_err().to_string(), "样本含超出平台支持的 0 条 PMP 的非零项");
}

#[test]
fn rejects_load_windows_outside_the_reserved_ram() {
    for (start, end) in [(0x7fff_fff0i64, 0x8010_0000i64), (0x8000_0010, 0x8010_0000), (0x8000_0000, 0x8010_0001)] {
        let mut settings = config();
        settings.harness["reserved"] = toml::Value::Array(vec![start.into(), end.into()]);
        assert_eq!(
            AraRunner::new(Arc::new(settings), &CliOverrides::default()).err().as_deref(),
            Some("Ara 的装载窗口、退出地址或运行限额无效")
        );
    }
    let mut settings = config();
    settings.harness["reserved"] = toml::Value::Array(vec![0x8000_0000i64.into(), 0x800f_ffffi64.into()]);
    assert_eq!(
        AraRunner::new(Arc::new(settings), &CliOverrides::default()).unwrap().load_window,
        [0x8000_0000, 0x800f_ffff]
    );
}

#[test]
fn rejects_cycle_limits_larger_than_the_simulator_accepts() {
    let mut settings = config();
    settings.harness["max_cycles"] = toml::Value::Integer(2_147_483_647);
    assert_eq!(AraRunner::new(Arc::new(settings), &CliOverrides::default()).unwrap().max_cycles, 2_147_483_647);
    let largest = CliOverrides { max_cycles: Some(2_147_483_647), ..CliOverrides::default() };
    assert_eq!(AraRunner::new(Arc::new(config()), &largest).unwrap().max_cycles, 2_147_483_647);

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
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let case = platform.isa().lower(&sample()).unwrap();
    let prepared = runner.emit_case(&case).unwrap();
    for sequence in [
        "    la t0, init_trap\n    csrw mtvec, t0\n    la t0, after_test\n    csrw mepc, t0\n",
        "    la sp, _stack_top\n    li x1, 0x80100000\npayload_ins:\n    .4byte 0x0000c183\n",
        "    la t0, tohost\n    slli a1, a0, 1\n    ori a1, a1, 1\n    sd a1, 0(t0)\n",
        ".section .tohost, \"aw\", @progbits\n.balign 16\n.globl tohost, fromhost\ntohost: .dword 0\nfromhost: .dword 0\n",
    ] {
        assert_eq!(prepared.assembly.matches(sequence).count(), 1);
    }
    assert_eq!(prepared.linker_name, "ara.ld");
    assert_eq!(prepared.linker.matches("  .text.init 0x80000000 : { KEEP(*(.text.init)) } :text\n").count(), 1);
    assert_eq!(prepared.linker.matches("  .tohost ALIGN(16) : { *(.tohost) } :htif\n").count(), 1);
    let directory = work_dir("elf");
    let mut built = artifact(&directory);
    assert_eq!(runner.verify_elf(&built), Ok(()));
    built.symbols.remove("tohost");
    assert_eq!(runner.verify_elf(&built), Err("Ara ELF 缺少符号 tohost".into()));
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn ara_emit_case_checks_rd_and_handles_t0_target() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let mut sample = sample();
    for (rd, scratch) in [(3, "t0"), (5, "t1"), (0, "")] {
        sample.isa_state.insert("$instruction".into(), format!("lbu x{rd}, 0(x1)"));
        sample.post_registers.insert(format!("x{rd}"), json!({"bits":format!("{:064b}", 42)}));
        let mut case = platform.isa().lower(&sample).unwrap();
        let starts_at = |scratch| {
            format!("after_test:\n    li {scratch}, 0x2a\n    bne x{rd}, {scratch}, rd_mismatch\n    la t0, expected_memory\n")
        };
        let assembly = runner.emit_case(&case).unwrap().assembly;
        assert_eq!(assembly.matches(&starts_at(scratch)).count(), usize::from(rd != 0));
        assert_eq!(assembly.matches("    li a0, 68\n    j _exit\n").count(), 1);
        case.expected.rd = None;
        assert_eq!(runner.emit_case(&case).unwrap().assembly.matches(", rd_mismatch\n").count(), 0);
    }
}

fn store_sample() -> Sample {
    let mut sample = sample();
    sample.isa_state.insert("$instruction".into(), "sb x3, 0(x1)".into());
    sample.pre_registers.insert("x3".into(), json!({"bits":format!("{:064b}", 93)}));
    sample.post_memory[0].value = Some(93);
    sample
}

#[test]
fn ara_emit_case_checks_expected_memory_writes() {
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let runner = AraRunner::new(Arc::new(config()), &CliOverrides::default()).unwrap();
    let mut case = platform.isa().lower(&store_sample()).unwrap();
    let assembly = runner.emit_case(&case).unwrap().assembly;
    for sequence in [
        "initial_memory:\n    .dword 0x80100000, 0x5a5a5a5a5a5a5a2a\ninitial_memory_end:\n",
        "expected_memory:\n    .dword 0x80100000, 0x5a5a5a5a5a5a5a5d\nexpected_memory_end:\n",
        "after_test:\n    la t0, expected_memory\n    la t1, expected_memory_end\n3:  beq t0, t1, 4f\n    ld t2, 0(t0)\n    ld t3, 8(t0)\n    ld t4, 0(t2)\n    bne t4, t3, memory_mismatch\n    addi t0, t0, 16\n    j 3b\n4:\n    li a0, 64\n    j _exit\n",
        "memory_mismatch:\n    li a0, 69\n    j _exit\n",
    ] {
        assert_eq!(assembly.matches(sequence).count(), 1);
    }
    case.expected.cause = 7;
    case.expected.rd = Some(93);
    let assembly = runner.emit_case(&case).unwrap().assembly;
    assert_eq!(assembly.matches("after_test:\n    li a0, 64\n    j _exit\n").count(), 1);
    assert_eq!(assembly.matches("expected_memory:\nexpected_memory_end:\n").count(), 1);
}

#[test]
fn ara_classify_rd_and_memory_mismatch_verdicts() {
    let directory = work_dir("post-checks");
    let built = artifact(&directory);
    let mut settings = config();
    settings.dut.executable = directory.join("dut");
    settings.reference.executable = directory.join("reference");
    let settings = Arc::new(settings);
    let runner = AraRunner::new(Arc::clone(&settings), &CliOverrides::default()).unwrap();
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let sample = sample();
    let case = platform.isa().lower(&sample).unwrap();
    for (index, (dut_code, ref_code, bucket, side, reason, dut_reason, ref_reason)) in [
        (68, 64, "dut!=ref", "ref", "rd", Some("rd"), None),
        (64, 68, "dut!=ref", "dut", "rd", None, Some("rd")),
        (69, 64, "dut!=ref", "ref", "memory", Some("memory"), None),
        (64, 69, "dut!=ref", "dut", "memory", None, Some("memory")),
        (68, 68, "dut!=expected", "neither", "rd", Some("rd"), Some("rd")),
        (69, 69, "dut!=expected", "neither", "memory", Some("memory"), Some("memory")),
        (68, 69, "dut!=expected", "neither", "rd", Some("rd"), Some("memory")),
    ]
    .into_iter()
    .enumerate()
    {
        for (path, prefix, code) in
            [(&settings.dut.executable, "Core Test ", dut_code), (&settings.reference.executable, "", ref_code)]
        {
            fs::write(path, format!("#!/bin/sh\necho '{prefix}*** FAILED *** (tohost = {code})'\nexit {code}\n"))
                .unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let run = directory.join(index.to_string());
        fs::create_dir(&run).unwrap();
        let result = runner.execute(&sample, &case, &built, &run, &AtomicBool::new(false)).unwrap();
        let observation = serde_json::to_value(result.observation).unwrap();
        assert_eq!(observation["agree"], false);
        assert_eq!(observation["bucket"], bucket);
        assert_eq!(observation["isla_consistent_side"], side);
        assert_eq!(observation["isla_cause"], 0);
        assert_eq!(observation["dut_cause"], 0);
        assert_eq!(observation["ref_cause"], 0);
        assert_eq!(observation["reason"], reason);
        assert_eq!(observation["ara"]["reason"], json!(dut_reason));
        assert_eq!(observation["spike"]["reason"], json!(ref_reason));
    }
    fs::remove_dir_all(directory).unwrap();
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
        assert_eq!(runner.verify_elf(&built), Err(expected.into()));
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
    let settings = Arc::new(settings);
    let runner = AraRunner::new(Arc::clone(&settings), &CliOverrides::default()).unwrap();
    let platform = Platform::from_config(config(), &CliOverrides::default()).unwrap();
    let sample = sample();
    let mut case = platform.isa().lower(&sample).unwrap();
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
            Some(0),
            Some(0),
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
            true,
            "agree",
            "both",
            Some(0),
            Some(0),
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
            Some(0),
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
                "[ \"$4\" = 'ram,program.elf,elf' ] && [ -f program.elf ] || exit 99\n",
                dut_log,
                dut_code,
            ),
            (&settings.reference.executable, "", ref_log, ref_code),
        ] {
            let exit = if status == -15 { "kill -TERM $$".into() } else { format!("exit {status}") };
            std::fs::write(path, format!("#!/bin/sh\n{checks}printf '%s\\n' '{log}'\n{exit}\n")).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
        }
        let run = directory.join(index.to_string());
        std::fs::create_dir(&run).unwrap();
        case.expected.cause = isla;
        let result = runner.execute(&sample, &case, &built, &run, &AtomicBool::new(false)).unwrap().observation;
        let ara_command = json!([settings.dut.executable, "-c", "2000000", "-l", "ram,program.elf,elf"]);
        assert_eq!(result.evidence["dut"]["command"], ara_command);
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
        assert_eq!(result.evidence["elapsed"].is_f64(), true);
        assert_eq!(result.evidence["elapsed"], result.evidence["dut"]["elapsed"]);
        assert_eq!(result.evidence["ara"], result.evidence["dut"]);
        assert_eq!(result.evidence["spike"], result.evidence["reference"]);
        assert_eq!(fs::read_to_string(run.join("ara/run.log")).unwrap(), format!("{dut_log}\n"));
        assert_eq!(
            result.evidence["reference"]["command"],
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
        assert_eq!(
            result.mismatch.group_key,
            json!({
                "direction":side,"family":"load","width":1,"aligned":true,"pma":"ram","rule_id":null,
                "isla":if isla == 0 {"retired"} else {"trap:4"},"dut":dut_outcome,"ref":ref_outcome
            })
        );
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
        assert_eq!(decode_exit(diagnostic, -6, Backend::Ara).label(), "assertion");
    }
    let log = "Loading /tmp/%Error: records/Assertion failed/program.elf\n\
               %Error-cases/Assertion failed/program.elf\n\
               Assertion failed/program.elf\n\
               Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(log, 64, Backend::Ara).label(), "retired");
}

#[test]
fn rejects_exit_codes_without_a_unique_matching_marker() {
    let retired = "Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(&format!("{retired}\n{retired}"), 64, Backend::Ara).label(), "invalid-exit");
    assert_eq!(decode_exit("Core Test *** FAILED *** (tohost = 320)", 64, Backend::Ara).label(), "invalid-exit");
    assert_eq!(decode_exit("", 64, Backend::Spike).label(), "invalid-exit");
    assert_eq!(decode_exit(retired, -6, Backend::Ara).label(), "signal");
}
