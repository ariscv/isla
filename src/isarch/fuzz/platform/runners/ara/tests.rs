use super::*;
use crate::isarch::fuzz::platform::Platform;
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
fn executes_and_compares_observed_outcomes() {
    let directory = work_dir("execute");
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
            false,
            "dut!=ref",
            "ref",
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
    ];
    for (
        index,
        (isla, dut_log, ref_log, dut_code, ref_code, agree, bucket, side, dut, reference, dut_outcome, ref_outcome),
    ) in fixtures.into_iter().enumerate()
    {
        for (path, log, status) in
            [(&settings.dut.executable, dut_log, dut_code), (&settings.reference.executable, ref_log, ref_code)]
        {
            std::fs::write(path, format!("#!/bin/sh\nprintf '%s\\n' '{log}'\nexit {status}\n")).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700)).unwrap();
        }
        let run = directory.join(index.to_string());
        std::fs::create_dir(&run).unwrap();
        case.expected.cause = isla;
        let result = runner.execute(&sample, &case, &built, &run, &AtomicBool::new(false)).unwrap().observation;
        assert_eq!(
            result.evidence["dut"]["command"],
            json!([settings.dut.executable, "-c", "2000000", "-l", format!("ram,{},elf", built.elf.display())])
        );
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
        image[0x200] = 1;
        assert_eq!(std::fs::read(run.join("spike/program.elf")).unwrap(), image);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn rejects_exit_codes_without_a_unique_matching_marker() {
    let retired = "Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(&format!("{retired}\n{retired}"), 64, Backend::Ara).label(), "invalid-exit");
    assert_eq!(decode_exit("Core Test *** FAILED *** (tohost = 320)", 64, Backend::Ara).label(), "invalid-exit");
    assert_eq!(decode_exit("", 64, Backend::Spike).label(), "invalid-exit");
    assert_eq!(decode_exit(retired, -6, Backend::Ara).label(), "signal");
}
