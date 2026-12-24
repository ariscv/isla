//! 通过命令行检查缓存来源以及空编码域、无完成路径和无可满足守卫类的收尾。
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const IR: &str = include_str!("../test/isarch/solve_assertion.ir");

fn fixture(name: &str, ir: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("isla-fuzz-{name}-{}", rand::random::<u64>()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("model.ir"), ir.replace("zPC", "zpc")).unwrap();
    fs::write(dir.join("config.toml"), include_str!("../test/linearize/base.toml")).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str], code: i32) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_isarch"));
    command.current_dir(dir).args([
        "-A",
        "model.ir",
        "-C",
        "config.toml",
        "-T",
        "1",
        "--no-model-reg-init",
        "--clause=ASSERTION",
    ]);
    if args[0] == "fuzz" {
        command
            .args(["--fuzz-mode=campaign", "--fuzz-scenario=test", "--fuzz-budget=10000", "--fuzz-output"])
            .arg(dir.join("campaign"));
    }
    let result = command.args(args).output().unwrap();
    let stderr = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(code), "{stderr}");
    stderr
}

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn cache(dir: &Path) -> Value {
    run(dir, &["solve-state", "--path-cache-only", "--path-cache-write=cache"], 0);
    read(&dir.join("cache/manifest.json"))
}

#[test]
fn 命令行回放入口不改变缓存中的配置来源() {
    let dir = fixture("entry-mode", IR);
    let config = include_str!("../test/linearize/base.toml");
    fs::write(dir.join("config.toml"), format!("{config}\n[platform.runner_config]\nentry_mode = \"mprv\"\n")).unwrap();
    let original = cache(&dir);
    run(&dir, &["solve-state", "--path-cache-only", "--path-cache-write=override", "--testcase-entry-mode=mret"], 0);
    let overridden = read(&dir.join("override/manifest.json"));
    fs::remove_dir_all(dir).unwrap();
    let config_source = &original["source"]["inputs"]["-C"];
    assert!(config_source["dag_sha256"].is_string());
    assert_eq!(&overridden["source"]["inputs"]["-C"], config_source);
}

fn check_stop(dir: &Path, stderr: &str, reason: &str) {
    let output = dir.join("campaign");
    let stop = read(&output.join("campaign-stop.json"));
    let manifest = read(&output.join("run-manifest.json"));
    assert_eq!(manifest["schema_version"], 1);
    assert_eq!(manifest["stages"], stop["stages"]);
    assert_eq!(stop["stages"]["mutate"]["count"], 0);
    assert_eq!(stop["stages"]["execute_test"]["count"], 0);
    assert_eq!(stop["stop_reason"], reason);
    assert_eq!(stop["completed_samples"], 0);
    assert_eq!(stop["producers"], 0);
    assert_eq!(stop["cancelled"], false);
    assert_eq!(stop.get("panic"), Some(&Value::Null));
    let logged: Vec<Value> = stderr
        .lines()
        .filter_map(|line| line.strip_prefix("[FUZZ_CAMPAIGN_STOP] "))
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(logged, [stop]);
    for name in ["initial-corpus.jsonl.tmp", "initial-corpus.jsonl", "corpus.jsonl"] {
        assert!(!output.join(name).exists());
    }
}

#[test]
fn empty_encoding_domain_live_and_cached() {
    // 两个编码入口均以映射拒绝结束，执行入口不会被调用。
    let ir = IR
        .replace("return = zappend(0b00000000000000000000000000000, zlow);", "exit match; return = 0x00000000;")
        .replace("return = 0x0000;", "exit match; return = 0x0000;");
    let dir = fixture("domain", &ir);
    let manifest = cache(&dir);
    assert_eq!(manifest["errors"]["status"], "not-applicable");
    assert_eq!(manifest["completeness"], "complete");
    assert_eq!(manifest["path_signatures"], json!([]));
    let stderr = run(&dir, &["fuzz", "--path-cache-read=cache", "--path-cache-crosscheck"], 0);
    check_stop(&dir, &stderr, "no-paths");
    assert_eq!(read(&dir.join("output/rv64_zASSERTION.json"))["summary"]["status"], "not-applicable");
    fs::remove_dir_all(dir.join("campaign")).unwrap();
    let stderr = run(&dir, &["fuzz"], 0);
    check_stop(&dir, &stderr, "no-paths");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn filtered_paths_require_complete_exploration() {
    let dir = fixture("filtered", &IR.replace("$zsail_assert(zcondition,", "$zsail_assert(false,"));
    let mut manifest = cache(&dir);
    assert_eq!(manifest["errors"]["status"], "finished");
    assert_eq!(manifest["path_signatures"], json!([]));
    let stderr = run(&dir, &["fuzz", "--path-cache-read=cache"], 0);
    check_stop(&dir, &stderr, "no-paths");
    fs::remove_dir_all(dir.join("campaign")).unwrap();
    let stderr = run(&dir, &["fuzz"], 0);
    check_stop(&dir, &stderr, "no-paths");
    manifest["completeness"] = json!("partial");
    manifest["errors"]["status"] = json!("partial");
    for (key, value) in [("stop_reason", json!("program-timeout")), ("unfinished-paths", json!(1))] {
        fs::remove_dir_all(dir.join("campaign")).unwrap();
        let mut partial = manifest.clone();
        partial["errors"][key] = value;
        fs::write(dir.join("cache/manifest.json"), serde_json::to_vec(&partial).unwrap()).unwrap();
        let stderr = run(&dir, &["fuzz", "--path-cache-read=cache"], 1);
        assert!(stderr.contains("探索未正常完成"), "{stderr}");
        assert!(!stderr.contains("[FUZZ_CAMPAIGN_STOP]"));
        assert!(!dir.join("campaign/campaign-stop.json").exists());
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cached_path_without_a_feasible_class() {
    let dir = fixture("unsat", IR);
    let mut manifest = cache(&dir);
    assert_eq!(manifest["normal_paths"], 1);
    // 保留检查点和路径，令该路径的断言不可满足，走真实的缓存枚举。
    let path = dir.join("cache/segments.json");
    let mut segments = read(&path);
    let assertion = segments["entries"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .flat_map(|segment| segment["events"].as_array_mut().unwrap())
        .find_map(|event| event.get_mut("Smt")?.get_mut(0)?.get_mut("Assert"))
        .unwrap();
    *assertion = json!({"Bool":false});
    fs::write(path, serde_json::to_vec(&segments).unwrap()).unwrap();
    let stderr = run(&dir, &["fuzz", "--path-cache-read=cache"], 0);
    check_stop(&dir, &stderr, "no-corpus");
    fs::remove_dir_all(dir.join("campaign")).unwrap();
    manifest["completeness"] = json!("partial");
    manifest["errors"]["status"] = json!("partial");
    manifest["errors"]["stop_reason"] = json!("program-timeout");
    fs::write(dir.join("cache/manifest.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();
    let stderr = run(&dir, &["fuzz", "--path-cache-read=cache"], 1);
    assert!(stderr.contains("探索未正常完成"), "{stderr}");
    assert!(!dir.join("campaign/campaign-stop.json").exists());
    assert!(!dir.join("campaign/initial-corpus.jsonl.tmp").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn live_paths_still_require_corpus() {
    let dir = fixture("missing", IR);
    let stderr = run(&dir, &["fuzz"], 1);
    assert!(stderr.contains("没有 --fuzz-corpus 时需要 --path-cache-read 生成初始 corpus"), "{stderr}");
    assert!(!dir.join("campaign/campaign-stop.json").exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn explicit_empty_corpus_is_incompatible() {
    let dir = fixture("external", IR);
    fs::write(dir.join("empty.jsonl"), "").unwrap();
    let stderr = run(&dir, &["fuzz", "--fuzz-corpus=empty.jsonl"], 1);
    assert!(stderr.contains("语料与当前 IR 不兼容") && stderr.contains("没有语料条目"), "{stderr}");
    assert!(!dir.join("campaign/campaign-stop.json").exists());
    fs::remove_dir_all(dir).unwrap();
}
