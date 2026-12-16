//! 同一份 IR 通过三个命令行入口验证路径合并和原语定义域。
use std::fs;
use std::process::{Command, Output};

const IR: &str = include_str!("../test/path-merge/domain.ir");
const PROPERTY: [&str; 2] = [env!("CARGO_BIN_EXE_isla-property"), env!("CARGO_BIN_EXE_isla-property129")];
const EXECUTE: &str = env!("CARGO_BIN_EXE_isla-execute-function");
const MODES: [(&str, usize); 3] = [("off", 2), ("recursive", 1), ("flat", 1)];

fn run(bin: &str, ir: &str, mode: &str, extra: &str, flags: &[&str]) -> Output {
    let dir =
        std::env::temp_dir().join(format!("isla-domain-{}-{:?}", std::process::id(), std::thread::current().id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("model.ir"), ir).unwrap();
    let base = include_str!("../test/linearize/base.toml");
    let merge = match mode {
        "off" => "enabled = false".to_string(),
        _ => format!("enabled = true\nstrategy = '{mode}'"),
    };
    fs::write(dir.join("config.toml"), format!("{base}\n[path_merge]\n{merge}\n{extra}")).unwrap();
    let mut cmd = Command::new(bin);
    cmd.current_dir(&dir).args(["-A", "model.ir", "-C", "config.toml", "-T", "1", "--no-model-reg-init"]).args(flags);
    if bin == EXECUTE {
        cmd.args(["prop", "_"]);
    } else {
        cmd.args(["-p", "prop", "--print-paths"]);
    }
    let output = cmd.output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    output
}

#[test]
fn reachable_unique_negative_exponent() {
    // x[1] = 1 且 signed(x) 的平方为 4，只有 0b10 可达。
    for bin in PROPERTY {
        for (mode, _) in MODES {
            let output = run(bin, IR, mode, "", &[]);
            assert_eq!(output.status.code(), Some(101), "{bin} {mode} {output:?}");
            assert!(
                String::from_utf8_lossy(&output.stderr)
                    .contains("nat invariant violated in pow2: current path proves a nat-like value equals -2."),
                "{output:?}"
            );
        }
    }
}

fn dead_arm(operation: &str) -> String {
    // 外层只允许高位为 1，内层只允许 0b00。
    IR.replace("zeq_int(zsq, zfour)", "zeq_bits(zx, 0b00)").replace("zpow2(ze)", operation)
}

#[test]
fn dead_integer_operations() {
    for bin in PROPERTY {
        for (mode, paths) in MODES {
            for ir in [dead_arm("zdiv(zn, zn)"), dead_arm("zpow2(zn)").replace("zint(0)", "zint(128)")] {
                let output = run(bin, &ir, mode, "", &[&format!("--expect-paths={paths}")]);
                assert_eq!(output.status.code(), Some(0), "{bin} {mode} {output:?}");
                assert_eq!(String::from_utf8_lossy(&output.stdout).lines().last(), Some("ok"));
            }
        }
    }
}

#[test]
fn disable_overrides_local_policy() {
    let policy = "[[path_merge.regions]]\nkind='merge_policy'\nmode='adaptive'\nfunction='choose'";
    let ir = dead_arm("zpow2(zn)");
    for bin in PROPERTY.into_iter().chain([EXECUTE]) {
        for (mode, _) in MODES {
            let output = run(bin, &ir, mode, policy, &["--no-path-merging"]);
            assert_eq!(output.status.code(), Some(0), "{bin} {mode} {output:?}");
            let stdout = String::from_utf8(output.stdout).unwrap();
            if bin == EXECUTE {
                assert_eq!(stdout.lines().collect::<Vec<_>>(), ["Result: true", "Result: true"]);
            } else {
                assert_eq!(stdout.lines().next(), Some("Paths: 2"), "{bin} {mode} {stdout}");
                assert_eq!(stdout.matches("合并记录 0").count(), 2);
            }
        }
    }
}

#[test]
fn ordinary_entry_points_require_smt() {
    for bin in PROPERTY.into_iter().chain([EXECUTE]) {
        for (mode, _) in MODES {
            let output = run(bin, &dead_arm("zpow2(zn)"), mode, "[execution_limits.solver]\nno_smt=true", &[]);
            assert_eq!(output.status.code(), Some(if bin == EXECUTE { 1 } else { 3 }), "{bin} {mode} {output:?}");
            assert_eq!(
                String::from_utf8_lossy(&output.stderr).trim(),
                "no_smt 只支持 solve-state --path-cache-only --path-cache-write"
            );
            assert!(output.stdout.is_empty());
        }
    }
}
