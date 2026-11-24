use super::{
    run,
    sample::construction_tests::{fixture, fixture_platform, word, ROOT},
    *,
};
use crate::isarch::fuzz::{
    ablation::{emu, Runtime},
    add_testcase_cli, io,
    options::TestcaseRunOptions,
};
use serde_json::json;
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

fn fixture_dir() -> (PathBuf, Sample, Platform) {
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let dir =
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("target/testcase-run-tests/{}-{nonce}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let (mut sample, platform) = fixture(Access::Load, 1, 3, 0x348, 2);
    sample.sample_id = 42;
    word(&mut sample, ROOT, 0x30000043);
    let cell = isla_lib::executor::samples::MemoryCell { address: 0xc0000348, value: Some(0), bytes: 1 };
    sample.pre_memory.push(cell.clone());
    sample.post_memory.push(cell);
    io::write_json(&dir.join("platform.json"), &fixture_platform());
    let fixture_runtime = json!({
        "loader":"/usr/bin/false","library_path":"/usr/lib","emu":"/usr/bin/false",
        "nemu":"/usr/bin/false","observer":"/usr/bin/false","compiler":"/usr/bin/false",
        "platform":"platform.json","signals":"platform.json","seeds":[42],"budget":1,"workers":1,"timeout_seconds":1
    });
    io::write_json(&dir.join("runtime.json"), &fixture_runtime);
    let case = dir.join("case-000001-42");
    fs::create_dir(&case).unwrap();
    let generated = generate(&sample, &platform, EntryMode::Mprv).unwrap();
    fs::write(case.join("program.S"), &generated.assembly).unwrap();
    fs::write(case.join("xiangshan.ld"), &generated.linker).unwrap();
    fs::write(case.join("program.elf"), b"fixture").unwrap();
    io::write_json(&case.join("sample.json"), &sample);
    let mut symbols = String::new();
    let mut disassembly = String::new();
    for (name, address, instruction) in [
        ("_start", 0x80000000u64, 0x00000013),
        ("payload_ins", 0x80000004, generated.instruction.word),
        ("trap_handler", 0x80000008, 0x00000013),
        ("check_memory", 0x8000000c, 0x00000463),
        ("good_trap", 0x80000010, 0x00000513),
        ("good_trap_ins", 0x80000014, 0x0005006b),
    ] {
        // 检查分支使用不跳转的 bne，并将编码的目标置于首个失败桩。
        let instruction = if name == "check_memory" { 0x00001663 } else { instruction };
        writeln!(symbols, "{address:x} t {name}").unwrap();
        writeln!(disassembly, "{address:x}: {instruction:08x} 指令").unwrap();
    }
    for (i, reason) in FAILURE_REASONS.iter().enumerate() {
        let address = 0x80000018 + i * 12;
        writeln!(symbols, "{address:x} t fail_{reason}\n{:x} t fail_{reason}_trap", address + 4).unwrap();
        writeln!(disassembly, "{address:x}: 00100513 指令\n{:x}: 0005006b 指令", address + 4).unwrap();
    }
    fs::write(case.join("symbols.txt"), symbols).unwrap();
    fs::write(case.join("objdump.txt"), disassembly).unwrap();
    io::write_json(
        &case.join("metadata.json"),
        &json!({
            "sample":"sample.json","sample_id":42,"entry_mode":"mprv",
            "integrity":artifact_integrity(&case, &dir.join("platform.json")).unwrap()
        }),
    );
    io::write_json(&dir.join("summary.json"), &json!({"cases":[{"case":"case-000001-42","sample_id":42}]}));
    (dir, sample, platform)
}

#[test]
fn run_cli_requires_fuzz_and_run_inputs() {
    let mut parser = getopts::Options::new();
    add_testcase_cli(&mut parser);
    let args = [
        "--fuzz-mode",
        "run-testcase",
        "--fuzz-testcase-dir",
        "cases",
        "--fuzz-inputs",
        "runtime.json",
        "--fuzz-output",
        "out",
    ];
    let parse = |args: &[&str]| TestcaseRunOptions::parse(&parser.parse(args).unwrap());
    assert!(parse(&args).is_err());
    assert!(parse(&[&args[..6], &["fuzz"]].concat()).is_err());
    let options = parse(&[&args[..], &["fuzz"]].concat()).unwrap().unwrap();
    assert_eq!(options.cases, Path::new("cases"));
    assert_eq!(options.runtime, Path::new("runtime.json"));
    assert_eq!(options.output, Path::new("out"));
    assert!(!options.baseline);
    assert!(parse(&[&args[..], &["fuzz", "--fuzz-testcase-baseline"]].concat()).unwrap().unwrap().baseline);
    assert!(parse(&[&args[..], &["fuzz", "extra"]].concat()).is_err());
    assert!(parse(&[&args[..], &["fuzz", "--fuzz-corpus", "corpus.jsonl"]].concat()).is_err());
}

#[test]
fn run_missing_artifact_has_structured_result() {
    for artifact in ["program.elf", "symbols.txt"] {
        let (dir, _, _) = fixture_dir();
        fs::remove_file(dir.join("case-000001-42").join(artifact)).unwrap();
        let options = TestcaseRunOptions {
            cases: dir.clone(),
            runtime: dir.join("runtime.json"),
            output: dir.join("out"),
            baseline: false,
        };
        assert_eq!(run::execute(&options).unwrap(), 1);
        let result: Value =
            serde_json::from_reader(fs::File::open(options.output.join("case-000001-42/fixed/result.json")).unwrap())
                .unwrap();
        assert_eq!(result["sample_id"], 42);
        assert_eq!(result["difftest"], "infrastructure_failure");
        assert_eq!(result["bucket"], "invalid-testcase");
        assert!(result["error"].as_str().unwrap().contains(artifact));
        assert!(result["command"].is_null());
        let rows = fs::read_to_string(options.output.join("run-results.jsonl")).unwrap();
        assert_eq!(serde_json::from_str::<Value>(&rows).unwrap()["fixed"], result);
        assert!(run::execute(&options).is_err());
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn run_rejects_changed_pte_and_platform() {
    let (dir, mut sample, platform) = fixture_dir();
    let case = dir.join("case-000001-42");
    let platform_path = dir.join("platform.json");
    sample.pre_memory.retain(|cell| !(ROOT..ROOT + 8).contains(&cell.address));
    sample.post_memory.retain(|cell| !(ROOT..ROOT + 8).contains(&cell.address));
    word(&mut sample, ROOT, 0x300000c3);
    io::write_json(&case.join("sample.json"), &sample);
    let error = match run::load_case(&case, &platform, &platform_path, Some(42)) {
        Ok(_) => panic!("修改 sample.json 后必须拒绝 testcase"),
        Err(error) => error,
    };
    assert!(error.contains("sample.json"));
    // 即使重新记录了样本摘要，旧汇编仍必须与重新生成的页表字一致。
    io::write_json(
        &case.join("metadata.json"),
        &json!({
            "sample":"sample.json","sample_id":42,"entry_mode":"mprv",
            "integrity":artifact_integrity(&case, &platform_path).unwrap()
        }),
    );
    let error = match run::load_case(&case, &platform, &platform_path, Some(42)) {
        Ok(_) => panic!("样本与汇编不一致后必须拒绝 testcase"),
        Err(error) => error,
    };
    assert!(error.contains("program.S"), "实际拒绝原因：{error}");
    let mut changed = fixture_platform();
    changed["isa"]["svrsw60t59b"] = json!(true);
    io::write_json(&platform_path, &changed);
    let error = match run::load_case(&case, &serde_json::from_value(changed).unwrap(), &platform_path, Some(42)) {
        Ok(_) => panic!("平台变化后必须拒绝 testcase"),
        Err(error) => error,
    };
    assert!(error.contains("平台"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn run_passes_original_elf_to_shared_probe() {
    let (dir, _, platform) = fixture_dir();
    let case = dir.join("case-000001-42");
    let runtime = Runtime::try_read(&dir.join("runtime.json")).unwrap();
    let (_, generated, built) = run::load_case(&case, &platform, &dir.join("platform.json"), Some(42)).unwrap();
    let (command, _) = emu::probe_command(&runtime, &generated, &built, false);
    let args = command.get_args().collect::<Vec<_>>();
    assert_eq!(args[args.iter().position(|arg| *arg == "-i").unwrap() + 1], case.join("program.elf").as_os_str());
    let options = TestcaseRunOptions {
        cases: dir.clone(),
        runtime: dir.join("runtime.json"),
        output: dir.join("out"),
        baseline: false,
    };
    assert_eq!(run::execute(&options).unwrap(), 1);
    let result: Value =
        serde_json::from_reader(fs::File::open(options.output.join("case-000001-42/fixed/result.json")).unwrap())
            .unwrap();
    assert_eq!(result["exit_code"], 1);
    assert_eq!(result["difftest"], "infrastructure_failure");
    assert_eq!(result["elf"], json!(case.join("program.elf")));
    assert!(!options.output.join("case-000001-42/unpatched").exists());
    fs::remove_dir_all(dir).unwrap();
}
