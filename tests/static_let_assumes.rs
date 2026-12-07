use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
#[ignore = "需要真实的 rv64d.ir 和 RISC-V 工具链"]
fn rv64d_启动时校验全局_let_约束() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ir = root.join("rv64d.ir");
    assert!(ir.is_file(), "找不到真实的 IR 文件 {}", ir.display());
    let base = include_str!("../configs/riscv64_difftest.toml");
    let setting = r#"sys_pmp_count = "0 : %i64""#;
    assert_eq!(base.matches(setting).count(), 1);

    for count in [32, 16, 64] {
        let dir = std::env::temp_dir().join(format!("isla-static-let-assumes-{}-{count}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("config.toml"), base.replace(setting, &format!("sys_pmp_count = \"{count} : %i64\"")))
            .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_isarch"))
            .current_dir(&dir)
            .env("RUST_BACKTRACE", "1")
            .arg("-A")
            .arg(&ir)
            .args(["-C", "config.toml", "-T", "1", "--tastic", "qfaufbv", "solve-state", "--clause=MRET"])
            .output()
            .unwrap();
        let executed = dir.join("output/rv64_zMRET.json").is_file();
        fs::remove_dir_all(&dir).unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        if count == 32 {
            assert_eq!(output.status.code(), Some(1), "{stderr}");
            assert!(stderr.contains("sys_pmp_count = 32") && stderr.contains("已禁止进入执行"), "{stderr}");
            assert!(!stderr.contains("panicked") && !stderr.contains("stack backtrace"), "{stderr}");
            assert!(!executed);
        } else {
            assert!(output.status.success() && executed, "sys_pmp_count = {count}\n{stderr}");
        }
    }
}
