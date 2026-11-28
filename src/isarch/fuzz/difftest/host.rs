//! 本机直接运行；远端仅通过已有 scheduler 入口、节点配置与取数接口运行。
use super::super::{io, options::EmuHost, testcase::Built};
use super::{cancelled_requested, run_command, Config, ProcessOutcome};
use serde_json::{json, Value};
use std::{
    path::Path,
    process::{Command, Stdio},
    sync::atomic::{AtomicBool, Ordering},
    time::{Duration, Instant},
};

pub(super) struct Probe {
    pub outcome: ProcessOutcome,
    pub command: Value,
    pub elapsed: f64,
}

pub(super) fn run(
    host: &EmuHost,
    config: &Config,
    built: &Built,
    files: &Value,
    directory: &Path,
    stop: &AtomicBool,
) -> Result<Probe, String> {
    let started = Instant::now();
    let observer = directory.join("observer.so");
    std::fs::copy(&config.observer, &observer).map_err(|e| e.to_string())?;
    match host {
        EmuHost::Local => {
            let log = std::fs::File::create(directory.join("difftest.log")).map_err(|e| e.to_string())?;
            let emulator =
                std::fs::canonicalize(files["emu"].as_str().expect("工具清单缺少 emu")).map_err(|e| e.to_string())?;
            let nemu =
                std::fs::canonicalize(files["nemu"].as_str().expect("工具清单缺少 nemu")).map_err(|e| e.to_string())?;
            std::os::unix::fs::symlink(&nemu, directory.join("riscv64-nemu-interpreter-so"))
                .map_err(|e| e.to_string())?;
            let arguments = vec![
                "-i".to_owned(),
                built.elf.display().to_string(),
                "--diff".into(),
                observer.display().to_string(),
                "-C".into(),
                config.max_cycles.to_string(),
            ];
            let mut command = Command::new(&emulator);
            command
                .args(&arguments)
                .current_dir(directory)
                .env("XIANGSHAN_DIFF_SO", nemu)
                .env("PAYLOAD_PC", format!("{:#x}", built.symbols["payload_ins"]))
                .env("EXIT_LOW", format!("{:#x}", built.symbols["good_trap_ins"]))
                .env("EXIT_HIGH", format!("{:#x}", built.symbols["fail_memory_trap"]))
                .stdin(Stdio::null())
                .stdout(log.try_clone().unwrap())
                .stderr(log);
            let outcome = run_command(&mut command, Some(stop), Duration::from_secs(config.timeout))?;
            let mut recorded = vec![emulator.display().to_string()];
            recorded.extend(arguments);
            Ok(Probe { outcome, command: json!(recorded), elapsed: started.elapsed().as_secs_f64() })
        }
        EmuHost::Scheduler { entry, config: scheduler_config, node, bundle, cores } => {
            let scheduler = entry.parent().expect("scheduler 入口缺少父目录");
            let task_path = directory.join("scheduler-task.json");
            let run = directory.join("scheduler-run");
            io::write_json(
                &task_path,
                &json!({"id":"EMU","cores":cores,
                "argv":[format!("{}/run-emu.sh",bundle.trim_end_matches('/')),"-i","./program.elf","--diff","./observer.so","-C",config.max_cycles.to_string()],
                "inputs":{"program.elf":built.elf,"observer.so":observer},"outputs":["native-nemu-trace.jsonl"],
                "links":{"riscv64-nemu-interpreter-so":format!("{}/riscv64-nemu-interpreter-so",bundle.trim_end_matches('/'))},
                "environment":{"XIANGSHAN_DIFF_SO":format!("{}/riscv64-nemu-interpreter-so",bundle.trim_end_matches('/')),
                    "PAYLOAD_PC":format!("{:#x}",built.symbols["payload_ins"]),"EXIT_LOW":format!("{:#x}",built.symbols["good_trap_ins"]),"EXIT_HIGH":format!("{:#x}",built.symbols["fail_memory_trap"])}}),
            );
            let arguments = vec![
                entry.display().to_string(),
                "--config".into(),
                scheduler_config.display().to_string(),
                "--workspace".into(),
                directory.display().to_string(),
                "--cwd".into(),
                directory.display().to_string(),
                "--supervisor".into(),
                Path::new(env!("CARGO_MANIFEST_DIR")).join("scripts/solve_process.py").display().to_string(),
                "--node".into(),
                node.clone(),
                "--run-dir".into(),
                run.display().to_string(),
                "--threads".into(),
                cores.to_string(),
                "--timeout".into(),
                format!("{}s", config.timeout),
                "--command-task".into(),
                task_path.display().to_string(),
            ];
            let mut command = Command::new("python3");
            command.args(&arguments).env("PYTHONDONTWRITEBYTECODE", "1");
            let log = std::fs::File::create(directory.join("scheduler.log")).map_err(|e| e.to_string())?;
            command.stdout(log.try_clone().unwrap()).stderr(log).stdin(Stdio::null());
            // 使用 scheduler 公布的 stop 文件协议，允许入口完成清理及写出 ended.json。
            let done = AtomicBool::new(false);
            let deadline_reached = AtomicBool::new(false);
            let transport = std::thread::scope(|scope| {
                scope.spawn(|| {
                    while !done.load(Ordering::SeqCst) {
                        let cancelled = stop.load(Ordering::SeqCst) || cancelled_requested();
                        let timed_out = started.elapsed() > Duration::from_secs(config.timeout + 60);
                        if (cancelled || timed_out) && run.is_dir() {
                            deadline_reached.store(timed_out && !cancelled, Ordering::SeqCst);
                            std::fs::File::create(run.join("stop")).expect("写 scheduler 停止请求失败");
                            break;
                        }
                        std::thread::sleep(Duration::from_millis(20));
                    }
                });
                let result = run_command(&mut command, None, Duration::from_secs(config.timeout + 120));
                done.store(true, Ordering::SeqCst);
                result
            })?;
            if transport.code.is_none() || !run.join("ended.json").is_file() {
                return Err("scheduler 入口未确认结束，见 scheduler.log；禁止假定远端已退出".into());
            }
            let rows = std::fs::read_to_string(run.join("results.jsonl"))
                .map_err(|e| format!("scheduler 缺少执行结果：{e}，见 scheduler.log"))?;
            let rows: Vec<Value> =
                rows.lines().map(|line| serde_json::from_str(line).expect("scheduler 结果 JSON 损坏")).collect();
            assert_eq!(rows.len(), 1, "单次 emu 必须对应唯一 scheduler 结果");
            let result = &rows[0];
            io::write_json(&directory.join("scheduler-result.json"), result);
            if result["execution_confirmed"] != true
                || !result["infrastructure_error"].is_null()
                || !result["config_error"].is_null()
                || !result["state_db_error"].is_null()
            {
                return Err(format!("scheduler 执行证据未确认：{result}"));
            }
            let cancelled = result["cancelled"] == true;
            let error_count = match result["error_count"].as_u64() {
                Some(count) => count,
                // 进程尚未启动就已确认取消，scheduler 不记录日志计数。
                None if cancelled && result["elapsed_seconds"].is_null() && result["return_code"] == 130 => 0,
                None => panic!("scheduler 缺少日志错误计数"),
            };
            if !result["problem"].is_null() || error_count > 0 {
                return Err(format!("scheduler 报告执行或资源错误：{result}"));
            }
            let summary: Value =
                serde_json::from_reader(std::fs::File::open(run.join("summary.json")).map_err(|e| e.to_string())?)
                    .expect("scheduler 摘要 JSON 损坏");
            if !summary["infrastructure"]["unresolved_attempts"]
                .as_array()
                .expect("scheduler 缺少未确认 attempt 清单")
                .is_empty()
            {
                return Err("scheduler 仍有未确认的旧 attempt，不能把最终结果当成整体已清理".into());
            }
            if cancelled {
                if deadline_reached.load(Ordering::SeqCst) {
                    return Err("scheduler 到达调度外限后已取消，见 scheduler.log".into());
                }
                return Ok(Probe {
                    outcome: ProcessOutcome { code: None, cancelled: true },
                    command: json!(arguments),
                    elapsed: started.elapsed().as_secs_f64(),
                });
            }
            assert_eq!(result["node"].as_str(), Some(node.as_str()), "scheduler 派发到非指定节点");
            let code = result["return_code"].as_i64().expect("scheduler 缺少退出码");
            let timed_out = result["timed_out"] == true;
            assert!(!timed_out || code == 124, "scheduler 超时证据与退出码不一致");
            let probe = Probe {
                outcome: ProcessOutcome { code: (!timed_out).then_some(code), cancelled: false },
                command: json!(arguments),
                elapsed: result["elapsed_seconds"].as_f64().expect("scheduler 缺少执行耗时"),
            };
            if result["local"] == true {
                let console = Path::new(result["client_log"].as_str().expect("scheduler 缺少本机日志路径"));
                assert!(console.starts_with(run.join("clients")), "scheduler 本机日志不在本次运行目录");
                std::fs::copy(console, directory.join("difftest.log"))
                    .map_err(|e| format!("读取 scheduler 本机完整日志失败：{e}"))?;
                return Ok(probe);
            }
            let job = result["job_id"].as_str().expect("scheduler 缺少 job_id");
            let attempt = result["attempt_id"].as_str().expect("scheduler 缺少 attempt_id");
            let archive = directory.join("scheduler-artifacts.tar.gz");
            let mut fetch = Command::new("python3");
            fetch
                .arg(scheduler.join("manage_data.py"))
                .arg("--config")
                .arg(scheduler_config)
                .arg("--node")
                .arg(node)
                .args(["--job-id", job, "--destination"])
                .arg(&archive)
                .arg("fetch")
                .env("PYTHONDONTWRITEBYTECODE", "1");
            let log = std::fs::File::create(directory.join("scheduler-fetch.log")).map_err(|e| e.to_string())?;
            fetch.stdout(log.try_clone().unwrap()).stderr(log);
            if run_command(&mut fetch, None, Duration::from_secs(120))?.code != Some(0) {
                return Err("scheduler 取回产物失败；节点产物保留，见 scheduler-fetch.log".into());
            }
            let prefix = format!("{job}/attempt-{attempt}/work/");
            let mut list = Command::new("tar");
            list.arg("-tzf").arg(&archive);
            let members = list.output().map_err(|e| e.to_string())?;
            assert!(members.status.success(), "scheduler 归档损坏");
            let members = String::from_utf8(members.stdout).expect("scheduler 归档路径必须是 UTF-8");
            for (member, local, required) in [
                (format!("{prefix}stdout.log"), "difftest.log", true),
                (format!("{prefix}root/native-nemu-trace.jsonl"), "native-nemu-trace.jsonl", false),
            ] {
                if !members.lines().any(|line| line == member) {
                    assert!(!required, "scheduler 归档缺少完整日志");
                    continue;
                }
                let mut extract = Command::new("tar");
                extract
                    .arg("-xzOf")
                    .arg(&archive)
                    .arg(&member)
                    .stdout(std::fs::File::create(directory.join(local)).map_err(|e| e.to_string())?);
                if run_command(&mut extract, None, Duration::from_secs(30))?.code != Some(0) {
                    return Err("scheduler 归档取数失败".into());
                }
            }
            Ok(probe)
        }
    }
}
