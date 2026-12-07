use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{json, Value};

#[cfg(not(feature = "smt-thread-interrupt"))]
#[test]
fn direct_构建拒绝显式终值限时() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = std::env::temp_dir().join(format!("isla-direct-model-timeout-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let config = include_str!("../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    fs::write(dir.join("config.toml"), format!("{config}\n[execution_limits.solver]\nmodel_timeout_ms = 5000\n"))
        .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_isarch"))
        .current_dir(&dir)
        .arg("-A")
        .arg(root.join("test/isarch/solve_assertion.ir"))
        .args(["-C", "config.toml", "-T", "1", "--no-model-reg-init", "solve-state", "--clause=ASSERTION"])
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("model_timeout_ms") && stderr.contains("--features smt-thread-interrupt"), "{stderr}");
}

#[test]
fn solve_state符号断言只保留正向约束且零分叉() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = std::env::temp_dir().join(format!("isla-solve-assertion-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let config = include_str!("../test/linearize/base.toml").replace("pc = \"pc\"", "pc = \"PC\"");
    fs::write(
        dir.join("config.toml"),
        format!("{config}\n[execution_limits]\nmax_forks_per_path = 0\non_limit_reached = \"truncate\"\n"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_isarch"))
        .current_dir(&dir)
        .env("ISLA_STATS", "1")
        .arg("-A")
        .arg(root.join("test/isarch/solve_assertion.ir"))
        .args(["-C", "config.toml", "-T", "1", "--no-model-reg-init", "--no-path-merging"])
        .args(["--path-cache-write=cache", "--path-cache-format=json", "solve-state", "--clause=ASSERTION"])
        .output()
        .unwrap();
    let result = fs::read(dir.join("output/rv64_zASSERTION.json"));
    let segments = fs::read(dir.join("cache/segments.json"));
    fs::remove_dir_all(dir).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stderr}");
    let forks = stderr.lines().find_map(|line| line.strip_prefix("[FORK_STATS] ")).unwrap();
    assert_eq!(serde_json::from_str::<Value>(forks).unwrap()["total"], 0);

    let result: Value = serde_json::from_slice(&result.unwrap()).unwrap();
    let summary = &result["summary"];
    assert_eq!(summary["status"], "finished");
    assert_eq!(summary["errors"], 0);
    assert_eq!(summary["unfinished-paths"], 0);
    assert_eq!(summary["path-count"]["terminal-paths"], 1);
    let cases = result["gen"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["instruction-representations"]["encoding"]["hex"], "0x00000007");

    let segments: Value = serde_json::from_slice(&segments.unwrap()).unwrap();
    let definitions: Vec<_> = segments["entries"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|segment| segment["events"].as_array().unwrap())
        .filter_map(|event| event["Smt"].get(0))
        .collect();
    let predicate = definitions
        .iter()
        .map(|def| &def["DefineConst"])
        .find(|definition| definition[1]["Eq"][1] == json!({"Bits64": {"len": 1, "bits": 1}}))
        .expect("执行迹必须包含符号断言的谓词");
    let assertions: Vec<_> = definitions.iter().filter_map(|def| def.get("Assert")).collect();
    assert_eq!(assertions, [&json!({"Var": predicate[0]})]);
}
