use std::process::Command;

#[test]
fn testcase_export_cli_reaches_exporter_without_ir() {
    let result = Command::new(env!("CARGO_BIN_EXE_isarch"))
        .args([
            "fuzz",
            "--fuzz-mode",
            "emit-testcase",
            "--fuzz-corpus",
            "corpus.jsonl",
            "--fuzz-inputs",
            "不存在的测试用例配置.json",
            "--fuzz-output",
            "out",
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains("定位运行配置 不存在的测试用例配置.json 失败"), "{error}");
}
