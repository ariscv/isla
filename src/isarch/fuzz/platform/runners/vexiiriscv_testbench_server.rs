//! VexiiRiscv 持久 Socket `TestBenchServer` 执行器。
//!
//! 复用 [`super::testbench_server::TestBenchServer`] 通用 Socket 传输、托管进程生命周期、
//! 并发槽位池、ELF 构建校验与响应解码核心，补充 VexiiRiscv 专有配置（`--print-stats`
//! 探针统计解析与 `dut_native_perf` 周期采集）。
use super::{
    testbench_server::{self, CommandContext, DecodedResponse, PerfExtract, TestBenchServer, TestBenchServerProfile},
    RegisteredRunner,
};
use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
use std::sync::Arc;

pub struct VexiiRiscvTestBenchServer;

pub type VexiiRiscvTestBenchServerRunner = TestBenchServer<VexiiRiscvTestBenchServer>;

impl RegisteredRunner for VexiiRiscvTestBenchServerRunner {
    const KEY: &'static str = "vexiiriscv_testbench_server";

    fn from_config(config: Arc<PlatformConfig>, overrides: &CliOverrides) -> Result<Self, String> {
        TestBenchServer::from_config_with_profile(config, overrides, VexiiRiscvTestBenchServer)
    }
}

impl TestBenchServerProfile for VexiiRiscvTestBenchServer {
    const DISPLAY_NAME: &'static str = "VexiiRiscvTestBenchServer";
    const SOCKET_PREFIX: &'static str = "vtb";

    fn build_command(&self, ctx: &CommandContext<'_>) -> String {
        let mut command = testbench_server::default_command(ctx);
        if ctx.capture_perf {
            command.push_str(" --print-stats");
        }
        command
    }

    fn extract_perf(&self, response: &str, decoded: &DecodedResponse, time_per_cycle: u64) -> PerfExtract {
        let mut perf = testbench_server::extract_perf(response, decoded, time_per_cycle);
        parse_vexiiriscv_probe_stats(response, &mut perf);
        perf
    }
}

fn parse_ratio_pair(rhs: &str) -> Option<(u64, u64)> {
    let (lhs, after) = rhs.split_once('/')?;
    let count = lhs.split_whitespace().next()?.parse::<u64>().ok()?;
    let cycles = after.split_whitespace().next()?.parse::<u64>().ok()?;
    Some((count, cycles))
}

/// 解析 VexiiRiscv `VexiiRiscvProbe.getStats()`（`--print-stats`）输出的 `### Stats ###` 块。
///
/// 当真实 VexiiRiscv `TestBenchServer` 仅以宿主墙钟毫秒输出 `[Done] Simulation done in X ms` 时，
/// 该探针统计可提供精确的硬件周期（`hardware_cycles`）、提交指令数（`instrCnt`）以及
/// `Dispatch halt` / `Execute halt` 停顿计数。
fn parse_vexiiriscv_probe_stats(response: &str, perf: &mut PerfExtract) {
    let mut in_stats = false;
    for line in response.lines() {
        let trimmed = line.trim();
        if trimmed == "### Stats ###" {
            in_stats = true;
            continue;
        }
        if !in_stats {
            continue;
        }
        if trimmed.is_empty() || trimmed.starts_with("[Done]") || trimmed.starts_with("[Error]") {
            in_stats = false;
            continue;
        }
        let Some((label, rhs)) = trimmed.split_once(':') else {
            continue;
        };
        let parts: Vec<&str> = label.split_whitespace().collect();
        match parts.as_slice() {
            ["IPC"] => {
                if let Some((commits, cycles)) = parse_ratio_pair(rhs) {
                    if cycles > 0 {
                        perf.counters.insert("hardware_cycles".into(), cycles);
                        perf.counters.insert("instrCnt".into(), commits);
                        // 覆盖通用 parse_perf 将 `IPC : <commits> / <cycles>` 误解析为 `<commits>` 的值。
                        perf.gauges.insert("IPC".into(), vec![commits as f64 / cycles as f64]);
                    } else {
                        perf.gauges.remove("IPC");
                    }
                } else if rhs.contains('/') {
                    perf.gauges.remove("IPC");
                }
            }
            ["Dispatch", "halt"] => {
                if let Some((count, cycles)) = parse_ratio_pair(rhs) {
                    if cycles > 0 {
                        perf.counters.entry("hardware_cycles".into()).or_insert(cycles);
                        perf.counters.insert("vexiiriscv.dispatch_halt_stall".into(), count);
                    }
                }
            }
            ["Execute", "halt"] => {
                if let Some((count, cycles)) = parse_ratio_pair(rhs) {
                    if cycles > 0 {
                        perf.counters.entry("hardware_cycles".into()).or_insert(cycles);
                        perf.counters.insert("vexiiriscv.execute_halt_stall".into(), count);
                    }
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::{
        platform::{
            observation::RunStatus,
            runners::{
                build_elf,
                testbench_server::{
                    tests::{WorktreeTempDir, WorktreeTempSocket},
                    LEGACY_KEY,
                },
                ExecutionRequest, PlatformRunner,
            },
            Platform,
        },
        testcase::tests::case,
        FeedbackSelection,
    };
    use isla_lib::executor::samples::Sample;
    use serde_json::json;
    use std::{
        fs,
        io::{BufRead, BufReader, Write},
        os::unix::net::UnixListener,
        path::Path,
        sync::{atomic::AtomicBool, Mutex},
        time::Duration,
    };

    fn vexiiriscv_tb_config() -> PlatformConfig {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv_testbench.toml");
        PlatformConfig::load(&path, Some(Path::new("/platforms"))).unwrap().unwrap()
    }

    fn fixture_sample() -> Sample {
        serde_json::from_str(include_str!("../../../../../tests/testcase_fixtures/sv39-load-0/sample.json")).unwrap()
    }

    #[test]
    fn config_loads_vexiiriscv_runner_and_legacy_alias_reuses_same_implementation() {
        let cfg = vexiiriscv_tb_config();
        assert_eq!(cfg.runner, "vexiiriscv_testbench_server");
        assert_eq!(cfg.dut.name, "VexiiRiscv");
        assert_eq!(cfg.reference.name, "Isla");
        assert_eq!(cfg.dut.executable, Path::new("/platforms/VexiiRiscv"));

        let runner =
            VexiiRiscvTestBenchServerRunner::from_config(Arc::new(vexiiriscv_tb_config()), &CliOverrides::default())
                .unwrap();
        assert_eq!(runner.ram_base, 0x8000_0000);
        assert_eq!(runner.max_cycles, 10_000);
        assert_eq!(runner.time_per_cycle, 10);
        assert_eq!(runner.fail_after(), 100_000);
        assert_eq!(runner.pass_symbol, "isla_pass");
        assert_eq!(runner.fail_symbol, "isla_fail");
        assert_eq!(runner.supported_feedback(), vec!["dut_native_perf"]);

        let platform = Platform::from_config(vexiiriscv_tb_config(), &CliOverrides::default()).unwrap();
        assert_eq!(platform.supported_feedback(), vec!["dut_native_perf"]);

        // 兼容旧配置 `runner = "testbench_server"`，走同一注册工厂，零重复逻辑
        let mut legacy_cfg = vexiiriscv_tb_config();
        legacy_cfg.runner = LEGACY_KEY.into();
        let legacy_platform = Platform::from_config(legacy_cfg, &CliOverrides::default()).unwrap();
        assert_eq!(legacy_platform.supported_feedback(), vec!["dut_native_perf"]);

        let generated = case("vexiiriscv", &0x0010_0093u32.to_le_bytes());
        let modern_asm = platform.runner.emit_case(&generated).unwrap().assembly;
        let legacy_asm = legacy_platform.runner.emit_case(&generated).unwrap().assembly;
        assert_eq!(modern_asm, legacy_asm);

        // 校验 time_per_cycle == 0、max_cycles == 0、timeout == 0 均被拒绝
        let mut zero_tpc = vexiiriscv_tb_config();
        zero_tpc.runner_config.insert("time_per_cycle".into(), toml::Value::Integer(0));
        assert!(VexiiRiscvTestBenchServerRunner::from_config(Arc::new(zero_tpc), &CliOverrides::default()).is_err());
        assert!(VexiiRiscvTestBenchServerRunner::from_config(
            Arc::new(vexiiriscv_tb_config()),
            &CliOverrides { max_cycles: Some(0), ..Default::default() }
        )
        .is_err());
        assert!(VexiiRiscvTestBenchServerRunner::from_config(
            Arc::new(vexiiriscv_tb_config()),
            &CliOverrides { timeout: Some(0), ..Default::default() }
        )
        .is_err());
    }

    #[test]
    fn emit_and_verify_elf_produces_pass_and_fail_symbols() {
        let cfg = vexiiriscv_tb_config();
        let platform = Platform::from_config(cfg, &CliOverrides::default()).unwrap();
        let generated = case("vexiiriscv", &0x0010_0093u32.to_le_bytes()); // addi x1, x0, 1
        let prepared = platform.runner.emit_case(&generated).unwrap();
        assert!(prepared.assembly.contains(".globl isla_pass, isla_fail"));
        assert!(prepared.assembly.contains("sd a0, 8(t0)"));
        assert!(!prepared.assembly.contains("tohost"));

        let tmp = WorktreeTempDir::new("ve");
        let built = build_elf(&prepared, &platform.tools, tmp.path(), None).unwrap();
        assert_eq!(built.symbols["_start"], 0x8000_0000);
        assert_eq!(built.symbols["payload_ins"], 0x8000_1000);
        assert!(built.symbols["isla_pass"] > built.symbols["_exit"]);
        assert!(built.symbols["isla_fail"] > built.symbols["_exit"]);
        assert_eq!(platform.runner.verify_elf(&built, &generated), Ok(()));
    }

    #[test]
    fn probe_stats_extract_hardware_cycles_and_stall_counters() {
        let log = concat!(
            "got --name isla_0\n",
            "I=0000000000000040\n",
            "### Stats ###\n",
            "kind :  miss / times     miss  taken\n",
            "J/B  :     0 /     5   0.0%  60.0%\n",
            "  B  :     0 /     2   0.0%  50.0%\n",
            "Dispatch  0   :      12 /     123   9.7%\n",
            "Dispatch halt :       5 /     123   4.0%\n",
            "Execute  halt :      12 /     123   9.7%\n",
            "IPC           :      98 /     123  79.6%\n",
            "[Done] Simulation done in 14.3 ms\n",
        );
        let decoded = testbench_server::decode_response_details(log, 100_000);
        let perf = VexiiRiscvTestBenchServer.extract_perf(log, &decoded, 10);
        assert_eq!(perf.counters.get("hardware_cycles"), Some(&123));
        assert_eq!(perf.counters.get("instrCnt"), Some(&98));
        assert_eq!(perf.counters.get("vexiiriscv.dispatch_halt_stall"), Some(&5));
        assert_eq!(perf.counters.get("vexiiriscv.execute_halt_stall"), Some(&12));
        assert_eq!(perf.gauges.get("simulation_wall_ms"), Some(&vec![14.3]));
        let ipc_series = perf.gauges.get("IPC").unwrap();
        assert_eq!(ipc_series.len(), 1);
        assert!((ipc_series[0] - 98.0 / 123.0).abs() < 1e-9);

        // 零周期或格式损坏的 IPC 行必须清除 parse_perf 残留的脏 gauge，且不伪造 hardware_cycles
        for bad_ipc in [
            "I=0000000000000040\n### Stats ###\nIPC           :      98 /       0   0.0%\n[Done] Simulation done in 10 ms\n",
            "I=0000000000000040\n### Stats ###\nIPC           :      98 /     bad   0.0%\n[Done] Simulation done in 10 ms\n",
        ] {
            let decoded = testbench_server::decode_response_details(bad_ipc, 100_000);
            let perf = VexiiRiscvTestBenchServer.extract_perf(bad_ipc, &decoded, 10);
            assert!(perf.counters.get("hardware_cycles").is_none(), "{bad_ipc}");
            assert!(perf.gauges.get("IPC").is_none(), "{bad_ipc}");
        }

        // --print-stats 与 fail_symbol / CycleLimit 同时出现时，以探针精确周期为准
        let fail_stats = concat!(
            "I=0000000000004b40\n",
            "### Stats ###\n",
            "Dispatch halt :       3 /      75   4.0%\n",
            "IPC           :      40 /      75  53.3%\n",
            "[Error] Simulation failed at time=751\n",
        );
        let fail_decoded = testbench_server::decode_response_details(fail_stats, 100_000);
        let fail_perf = VexiiRiscvTestBenchServer.extract_perf(fail_stats, &fail_decoded, 10);
        assert_eq!(fail_perf.counters.get("hardware_cycles"), Some(&75));
        assert_eq!(fail_perf.counters.get("instrCnt"), Some(&40));
        assert_eq!(fail_perf.counters.get("vexiiriscv.dispatch_halt_stall"), Some(&3));
        assert_eq!(fail_decoded.sim_time, Some(751));

        let limit_stats = concat!(
            "### Stats ###\n",
            "Execute  halt :    9900 /   10000  99.0%\n",
            "IPC           :      10 /   10000   0.1%\n",
            "[Error] Simulation failed at time=100000\n",
        );
        let limit_decoded = testbench_server::decode_response_details(limit_stats, 100_000);
        let limit_perf = VexiiRiscvTestBenchServer.extract_perf(limit_stats, &limit_decoded, 10);
        assert_eq!(limit_perf.counters.get("hardware_cycles"), Some(&10_000));
        assert_eq!(limit_perf.counters.get("vexiiriscv.execute_halt_stall"), Some(&9_900));
    }

    enum MockReply {
        Immediate(&'static str),
        SleepThenClose(Duration),
    }

    #[test]
    fn end_to_end_execute_over_unix_socket_covers_perf_and_edge_cases() {
        let tmp = WorktreeTempDir::new("vx");
        let sock = WorktreeTempSocket::new("vs");
        let sock_path = sock.path();
        let listener = UnixListener::bind(sock_path).unwrap();

        let replies: Vec<MockReply> = vec![
            // 0: 整除 sim ticks（420 / 10 = 42）+ dut_native_perf 开启
            MockReply::Immediate("got --name isla_0\nI=0000000000000040\n[Done] Simulation done in 420\n"),
            // 1: 非整除 sim ticks（425 / 10 = 42）
            MockReply::Immediate("got --name isla_0\nI=0000000000000040\n[Done] Simulation done in 425\n"),
            // 2: 真实 VexiiRiscv --print-stats + 宿主墙钟 ms
            MockReply::Immediate(concat!(
                "got --name isla_0\n",
                "I=0000000000000040\n",
                "### Stats ###\n",
                "Dispatch halt :       5 /     123   4.0%\n",
                "Execute  halt :      12 /     123   9.7%\n",
                "IPC           :      98 /     123  79.6%\n",
                "[Done] Simulation done in 14.3 ms\n",
            )),
            // 3: 仅宿主墙钟 ms（不误算 hardware_cycles）
            MockReply::Immediate("got --name isla_0\nI=0000000000000040\n[Done] Simulation done in 42.1 ms\n"),
            // 4: FeedbackSelection::None（关闭 dut_native_perf）
            MockReply::Immediate("got --name isla_0\nI=0000000000000040\n[Done] Simulation done in 420\n"),
            // 5: DUT 不一致（fail_symbol，非整除 751 / 10 = 75）
            MockReply::Immediate("got --name isla_0\nI=0000000000004b40\n[Error] Simulation failed at time=751\n"),
            // 6: 周期上限（CycleLimit，100000 / 10 = 10000）
            MockReply::Immediate("got --name isla_0\n[Error] Simulation failed at time=100000\n"),
            // 7: 格式错误响应（非法 [Done] 单位）
            MockReply::Immediate("got --name isla_0\nI=0000000000000040\n[Done] Simulation done in bad_unit\n"),
            // 8: 宿主 socket 超时（废弃槽位 isla_0）
            MockReply::SleepThenClose(Duration::from_millis(1500)),
            // 9: 超时后的下一次执行必须分配新槽位 isla_1，不复用可能仍在远端运行的 isla_0
            MockReply::Immediate("got --name isla_1\nI=0000000000000040\n[Done] Simulation done in 200\n"),
        ];

        let captured_commands = Arc::new(Mutex::new(Vec::<String>::new()));
        let captured_srv = Arc::clone(&captured_commands);
        let server_thread = std::thread::spawn(move || {
            for reply in replies {
                let (mut conn, _) = listener.accept().unwrap();
                let mut reader = BufReader::new(conn.try_clone().unwrap());
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                captured_srv.lock().unwrap().push(line);
                match reply {
                    MockReply::Immediate(body) => {
                        let _ = conn.write_all(body.as_bytes());
                    }
                    MockReply::SleepThenClose(dur) => {
                        std::thread::sleep(dur);
                    }
                }
            }
        });

        let load_sock_cfg = || {
            let mut cfg = vexiiriscv_tb_config();
            cfg.runner_config.remove("server_command");
            cfg.runner_config.insert("socket".into(), toml::Value::String(format!("unix:{}", sock_path.display())));
            cfg
        };
        let platform = Platform::from_config(load_sock_cfg(), &CliOverrides::default()).unwrap();
        let runner = VexiiRiscvTestBenchServerRunner::from_config(
            Arc::new(load_sock_cfg()),
            &CliOverrides { timeout: Some(1), ..Default::default() },
        )
        .unwrap();

        let generated = case("vexiiriscv", &0x0010_0093u32.to_le_bytes());
        let prepared = runner.emit_case(&generated).unwrap();
        let build_dir = tmp.path().join("b");
        fs::create_dir(&build_dir).unwrap();
        let built = build_elf(&prepared, &platform.tools, &build_dir, None).unwrap();
        runner.verify_elf(&built, &generated).unwrap();
        let sample = fixture_sample();
        let stop = AtomicBool::new(false);
        let perf_only: FeedbackSelection = "dut_native_perf".parse().unwrap();

        let run_one = |idx: usize, feedback: &FeedbackSelection| {
            let dir = tmp.path().join(format!("r{idx}"));
            fs::create_dir(&dir).unwrap();
            runner.execute(
                &sample,
                &generated,
                &built,
                &dir,
                ExecutionRequest { submit_index: idx, stop: &stop, feedback },
            )
        };

        // 0: 整除 sim ticks
        let r0 = run_one(0, &perf_only);
        assert!(r0.observation.agree);
        assert_eq!(r0.observation.status, RunStatus::Completed);
        assert_eq!(r0.observation.bucket, "agree");
        assert_eq!(r0.perf_counters.get("hardware_cycles"), Some(&42));
        assert_eq!(r0.observation.evidence["hardware_cycles"], json!(42));
        assert_eq!(r0.observation.evidence["simulation_time"], json!(420));
        assert_eq!(r0.observation.dut.evidence["hardware_cycles"], json!(42));

        // 1: 非整除 sim ticks（425 / 10 = 42）
        let r1 = run_one(1, &perf_only);
        assert!(r1.observation.agree);
        assert_eq!(r1.perf_counters.get("hardware_cycles"), Some(&42));
        assert_eq!(r1.observation.evidence["simulation_time"], json!(425));

        // 2: VexiiRiscv --print-stats + wall ms
        let r2 = run_one(2, &perf_only);
        assert!(r2.observation.agree);
        assert_eq!(r2.perf_counters.get("hardware_cycles"), Some(&123));
        assert_eq!(r2.perf_counters.get("instrCnt"), Some(&98));
        assert_eq!(r2.perf_counters.get("vexiiriscv.dispatch_halt_stall"), Some(&5));
        assert_eq!(r2.perf_counters.get("vexiiriscv.execute_halt_stall"), Some(&12));
        assert_eq!(r2.observation.evidence["perf_gauges"]["simulation_wall_ms"], json!([14.3]));
        let r2_ipc = r2.observation.evidence["perf_gauges"]["IPC"].as_array().unwrap();
        assert_eq!(r2_ipc.len(), 1);
        assert!((r2_ipc[0].as_f64().unwrap() - 98.0 / 123.0).abs() < 1e-9);
        assert_eq!(r2.observation.dut.evidence["hardware_cycles"], json!(123));

        // 3: 仅墙钟 ms，不伪造 hardware_cycles
        let r3 = run_one(3, &perf_only);
        assert!(r3.observation.agree);
        assert!(r3.perf_counters.is_empty());
        assert_eq!(r3.observation.evidence["perf_gauges"]["simulation_wall_ms"], json!([42.1]));
        assert!(r3.observation.evidence.get("hardware_cycles").is_none());

        // 4: 关闭 dut_native_perf 时不产出 perf_counters，且不发送 --print-stats
        let r4 = run_one(4, &FeedbackSelection::None);
        assert!(r4.observation.agree);
        assert!(r4.perf_counters.is_empty());
        assert!(r4.observation.evidence.get("hardware_cycles").is_none());

        // 5: DUT 不一致（fail_symbol + time=751 -> 75 cycles）
        let r5 = run_one(5, &perf_only);
        assert!(!r5.observation.agree);
        assert_eq!(r5.observation.status, RunStatus::Completed);
        assert_eq!(r5.observation.bucket, "dut!=expected");
        assert_eq!(r5.perf_counters.get("hardware_cycles"), Some(&75));
        assert_eq!(r5.observation.evidence["simulation_time"], json!(751));

        // 6: CycleLimit（time=100000 -> 10000 cycles）
        let r6 = run_one(6, &perf_only);
        assert!(!r6.observation.agree);
        assert_eq!(r6.observation.status, RunStatus::Completed);
        assert_eq!(r6.observation.bucket, "limit");
        assert_eq!(r6.perf_counters.get("hardware_cycles"), Some(&10_000));
        assert_eq!(r6.observation.evidence["simulation_time"], json!(100_000));

        // 7: 格式错误响应 -> InvalidExit，不记录 perf_counters
        let r7 = run_one(7, &perf_only);
        assert_eq!(r7.observation.status, RunStatus::InfraError("invalid-exit".into()));
        assert_eq!(r7.observation.bucket, "other-failure");
        assert!(r7.perf_counters.is_empty());

        // 8: 宿主超时 -> Timeout，log_complete=false，不记录 perf_counters，且废弃 isla_0
        let r8 = run_one(8, &perf_only);
        assert_eq!(r8.observation.status, RunStatus::InfraError("timeout".into()));
        assert_eq!(r8.observation.bucket, "timeout");
        assert_eq!(r8.observation.evidence["log_complete"], json!(false));
        assert!(r8.perf_counters.is_empty());

        // 9: 超时后再次执行必须启用新槽位 isla_1
        let r9 = run_one(9, &perf_only);
        assert!(r9.observation.agree);
        assert_eq!(r9.perf_counters.get("hardware_cycles"), Some(&20));

        // 10: 预取消（stop == true）快速返回 Cancelled，不连接服务端也不产出 perf_counters
        let cancelled_stop = AtomicBool::new(true);
        let cancel_dir = tmp.path().join("r_cancel");
        fs::create_dir(&cancel_dir).unwrap();
        let r_cancel = runner.execute(
            &sample,
            &generated,
            &built,
            &cancel_dir,
            ExecutionRequest { submit_index: 10, stop: &cancelled_stop, feedback: &perf_only },
        );
        assert_eq!(r_cancel.observation.status, RunStatus::Cancelled);
        assert_eq!(r_cancel.observation.bucket, "cancelled");
        assert_eq!(r_cancel.observation.evidence["log_complete"], json!(false));
        assert!(r_cancel.perf_counters.is_empty());

        server_thread.join().unwrap();

        let cmds = captured_commands.lock().unwrap();
        assert_eq!(cmds.len(), 10);
        assert!(cmds[0].contains("--print-stats"));
        assert!(!cmds[4].contains("--print-stats"));
        assert!(cmds[8].contains("--name isla_0"));
        assert!(cmds[9].contains("--name isla_1"));
    }
}
