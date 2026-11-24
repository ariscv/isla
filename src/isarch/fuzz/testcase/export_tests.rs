use super::{
    sample::construction_tests::{fault, fixture, fixture_platform, word, ROOT},
    *,
};
use crate::isarch::fuzz::{add_testcase_cli, try_emit_testcases};
use serde_json::json;
use std::{
    fs,
    time::{SystemTime, UNIX_EPOCH},
};

fn inputs(case: &str, compiler: Option<&Path>, domain: Value) -> PathBuf {
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/testcase-export-tests")
        .join(format!("{}-{nonce}-{case}", std::process::id()));
    fs::create_dir_all(&path).unwrap();
    crate::isarch::fuzz::io::write_json(
        &path.join("runtime.json"),
        &json!({
            "platform":"platform.json",
            "compiler":compiler,
            "input_domain":domain
        }),
    );
    crate::isarch::fuzz::io::write_json(&path.join("platform.json"), &fixture_platform());
    path
}

fn run(path: &Path, output: &str) -> i32 {
    let mut opts = getopts::Options::new();
    add_testcase_cli(&mut opts);
    let matches = opts
        .parse([
            "fuzz",
            "--fuzz-mode",
            "emit-testcase",
            "--fuzz-corpus",
            path.join("corpus.jsonl").to_str().unwrap(),
            "--fuzz-inputs",
            path.join("runtime.json").to_str().unwrap(),
            "--fuzz-output",
            path.join(output).to_str().unwrap(),
        ])
        .unwrap();
    try_emit_testcases(&matches).unwrap().unwrap()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn load(id: u64) -> Sample {
    let (mut sample, _) = fixture(Access::Load, 1, 3, 0x348, 2);
    sample.sample_id = id;
    word(&mut sample, ROOT, 0x30000043);
    let cell = isla_lib::executor::samples::MemoryCell { address: 0xc0000348, value: Some(0), bytes: 1 };
    sample.pre_memory.push(cell.clone());
    sample.post_memory.push(cell);
    sample
}

#[test]
fn export_cli_golden_and_byte_stability() {
    let path = inputs("golden", None, json!({"allowed_ranges":[[0x80100000u64, 0x180100000u64]]}));
    let (mut store, _) = fixture(Access::Store, 2, 4, 0x1080000000092, 0);
    store.sample_id = 7;
    fault(&mut store, 0x1080000000092, "E_SAMO_Page_Fault");
    crate::isarch::fuzz::io::write_lines(&path.join("corpus.jsonl"), &[load(42), store]);
    let compiler_available = Command::new("riscv64-unknown-elf-gcc").arg("--version").output().is_ok();
    let exit = if compiler_available { 0 } else { 1 };
    assert_eq!(run(&path, "first"), exit);
    assert_eq!(run(&path, "second"), exit);

    let first = path.join("first");
    let summary = read_json(&first.join("summary.json"));
    assert_eq!(summary["generated"], 2);
    assert_eq!(summary["compiled"], if compiler_available { 2 } else { 0 });
    assert_eq!(summary["rejected"], 0);
    assert_eq!(summary["cases"][0]["case"], "case-000001-42");
    assert_eq!(summary["cases"][1]["case"], "case-000002-7");
    let case = first.join("case-000001-42");
    let metadata = read_json(&case.join("metadata.json"));
    assert_eq!(metadata["sample_id"], 42);
    assert_eq!(metadata["entry"]["symbol"], "_start");
    assert_eq!(metadata["exit"]["good"]["symbol"], "good_trap_ins");
    assert_eq!(metadata["instruction"]["word"], 0x00008103);
    assert_eq!(metadata["expected_physical_address"], 0xc0000348u64);
    assert_eq!(metadata["expected_virtual_address"], 0x348);
    assert_eq!(metadata["expected"], json!({"cause":0,"tval":0,"rd":0}));
    assert_eq!(metadata["pte_addresses"], json!([ROOT]));
    assert_eq!(metadata["construction"]["stop"], json!({"reason":"leaf","level":2,"pa":0xc0000348u64}));
    assert_eq!(metadata["construction"]["walk"][0]["pte_value"], 0x30000043);
    assert_eq!(metadata["writes"][0], json!({"address":ROOT,"value":0x30000043,"expected_value":0x30000043}));
    assert_eq!(metadata["build"]["command"][0], "riscv64-unknown-elf-gcc");
    assert!(metadata["source"]["corpus"].as_str().unwrap().ends_with("/corpus.jsonl"));
    let assembly = fs::read_to_string(case.join("program.S")).unwrap();
    assert!(assembly.contains("payload_ins:\n    .4byte 0x00008103\n"));
    assert!(assembly.contains("initial_memory:\n    .dword 0x91e3a000\n    .dword 0x30000043\n"));
    assert!(assembly.contains("good_trap_ins:\n    .4byte 0x0005006b"));
    assert!(fs::read_to_string(case.join("xiangshan.ld")).unwrap().contains("ENTRY(_start)"));
    assert!(read_json(&first.join("case-000002-7/metadata.json"))["expected_physical_address"].is_null());
    assert_eq!(case.join("program.elf").exists(), compiler_available);
    if compiler_available {
        assert_eq!(metadata["entry"]["address"], 0x80000000u64);
        assert!(metadata["build"]["compiler_version"].is_string());
        assert_eq!(metadata["sample"], "sample.json");
        let saved: Sample = serde_json::from_reader(fs::File::open(case.join("sample.json")).unwrap()).unwrap();
        assert_eq!(serde_json::to_value(saved).unwrap(), serde_json::to_value(load(42)).unwrap());
        assert_eq!(
            summary["cases"][0]["files"],
            json!([
                "build.log",
                "metadata.json",
                "objdump.txt",
                "program.S",
                "program.elf",
                "sample.json",
                "symbols.txt",
                "xiangshan.ld"
            ])
        );
    }
    fn files(root: &Path, here: &Path, found: &mut BTreeMap<PathBuf, Vec<u8>>) {
        for entry in fs::read_dir(here).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                files(root, &path, found);
            } else {
                found.insert(path.strip_prefix(root).unwrap().into(), fs::read(path).unwrap());
            }
        }
    }
    let mut left = BTreeMap::new();
    let mut right = BTreeMap::new();
    files(&first, &first, &mut left);
    let second = path.join("second");
    files(&second, &second, &mut right);
    assert_eq!(left.keys().collect::<Vec<_>>(), right.keys().collect::<Vec<_>>());
    for (name, bytes) in left {
        assert!(bytes == right[&name], "{} 字节有差异", name.display());
    }
}

#[test]
fn export_cli_rejects_incomplete_and_reserved_words_before_build() {
    let path = inputs("reject", None, json!({"reserved_ranges":[[ROOT + 7, ROOT + 8]]}));
    let mut incomplete = load(22);
    incomplete.pre_memory.remove(7);
    incomplete.post_memory.remove(7);
    let mut malformed = serde_json::to_value(load(33)).unwrap();
    malformed.as_object_mut().unwrap().remove("post_memory");
    crate::isarch::fuzz::io::write_lines(
        &path.join("corpus.jsonl"),
        &[serde_json::to_value(incomplete).unwrap(), serde_json::to_value(load(11)).unwrap(), malformed],
    );
    assert_eq!(run(&path, "out"), 1);
    let out = path.join("out");
    let rows: Vec<Value> = fs::read_to_string(out.join("rejected.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows[0]["code"], "construction");
    assert_eq!(rows[0]["construction"]["stop"]["reason"], "missing_bytes");
    assert_eq!(rows[1]["code"], "word_outside_domain");
    assert_eq!(rows[1]["address"], ROOT);
    assert_eq!(rows[2]["code"], "invalid_sample");
    assert_eq!(rows[2]["sample_id"], 33);
    for (line, id) in [(1, 22), (2, 11), (3, 33)] {
        assert!(!out.join(format!("case-{line:06}-{id}/program.elf")).exists());
    }
    let summary = read_json(&out.join("summary.json"));
    assert_eq!(summary["rejected"], 3);
    assert_eq!(summary["compiled"], 0);
    assert_eq!(summary["generated"], 0);
}

#[test]
fn export_cli_preserves_sources_when_compiler_cannot_start() {
    let path = inputs("compiler", Some(Path::new("./absent-gcc")), Value::Null);
    crate::isarch::fuzz::io::write_lines(&path.join("corpus.jsonl"), &[load(42)]);
    assert_eq!(run(&path, "out"), 1);
    let out = path.join("out");
    let summary = read_json(&out.join("summary.json"));
    assert_eq!(summary["build_failed"], 1);
    assert_eq!(summary["generated"], 1);
    let case = out.join("case-000001-42");
    assert!(case.join("program.S").is_file());
    assert!(case.join("xiangshan.ld").is_file());
    assert!(!case.join("program.elf").exists());
    let metadata = read_json(&case.join("metadata.json"));
    assert!(metadata["build"]["error"].as_str().unwrap().contains("启动编译器失败"));
    assert!(metadata["entry"]["address"].is_null());
}
