use super::*;

#[test]
fn dat_requires_header_and_complete_points() {
    let log = "# SystemC::Coverage-3\nC 'point-a' 5\nC 'point-b' 0\nC 'point-a' 1\nC 'point-c' 2\n";
    assert_eq!(parse_dat(log), Ok(BTreeMap::from([("point-a".into(), 6), ("point-c".into(), 2)])));
    assert_eq!(parse_dat("COVERAGE-3\nC 'truncated"), Err("覆盖文件末行不完整".into()));
    assert_eq!(parse_dat("C 'point-a' 5\n"), Err("覆盖文件头不受支持".into()));
}

#[test]
fn perf_preserves_repeated_names_and_metric_kinds() {
    let log = "[PERF ][time=1] Top.Core: loads, 3\n\
               partial [PERF ] damaged [PERF ][time=1] Top.Core: loads, 7\n\
               [PERF ][time=1] Top.Core: queue_max, 8\n\
               [PERF ][time=1] Top.Core: IPC, 1.25\n\
               instrCnt=20 cycleCnt=16 IPC=1.25\n\
               Guest cycle spent: 1,234\n";
    let (counters, gauges) = parse_perf(log);
    assert_eq!(
        counters,
        BTreeMap::from([
            ("Top.Core.loads".into(), 10),
            ("instrCnt".into(), 20),
            ("hardware_cycles".into(), 16),
            ("simulation_cycles".into(), 1234),
        ])
    );
    assert_eq!(
        gauges,
        BTreeMap::from([
            ("Top.Core.queue_max".into(), vec![8.0]),
            ("Top.Core.IPC".into(), vec![1.25]),
            ("IPC".into(), vec![1.25])
        ])
    );
}

#[test]
fn perf_parses_chipyard_spike_and_vexiiriscv_cycle_summaries() {
    for (log, key, expected) in [
        ("mcycle = 512\n", "hardware_cycles", 512),
        ("Completed after 1,024 cycles\n", "hardware_cycles", 1024),
        ("*** PASSED *** Completed after 2,048 cycles\n", "hardware_cycles", 2048),
        ("[VEXIIRISCV] exit=0x40 cycles=962\n", "hardware_cycles", 962),
        ("*** FAILED *** (timeout) after 5000 simulation cycles\n", "simulation_cycles", 5000),
        (
            "*** FAILED *** (tohost = 73)\n[2571] %Error: TestHarness.sv:1: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code = 73)\n",
            "simulation_cycles",
            2571,
        ),
        (
            "*** FAILED *** (tohost = 73)\n[38165000] %Error: TestHarness.sv:99: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code =         73)\n",
            "simulation_cycles",
            38165000,
        ),
        ("program.elf *** FAILED *** (tohost = 64) after 3687 cycles\n", "hardware_cycles", 3687),
        (
            "*** [rvfi_tracer] INFO: Simulation terminated after       3675 cycles!\n",
            "hardware_cycles",
            3675,
        ),
        ("Executed cycles:  421\nWallclock time:   0.122 s\nSimulation speed: 8663.93 cycles/s (8.66393 kHz)\n", "simulation_cycles", 421),
    ] {
        let (counters, _) = parse_perf(log);
        assert_eq!(counters.get(key), Some(&expected), "log={log:?}");
    }
    let (crash_counters, _) = parse_perf(
        "[999] %Error: TestHarness.sv:1: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code = 1)\n",
    );
    assert_eq!(crash_counters.get("simulation_cycles"), None);
}

#[test]
fn perf_parses_real_ibex_ara_cva6_logs_and_rejects_false_positives() {
    let ibex_log = "\
Simulation of Ibex\n\
==================\n\
Terminating simulation by software request.\n\
\n\
Simulation statistics\n\
=====================\n\
Executed cycles:  452\n\
Wallclock time:   0.003 s\n\
Simulation speed: 150667 cycles/s (150.667 kHz)\n\
\n\
Performance Counters\n\
====================\n\
Cycles:               448\n\
Instructions Retired: 288\n";
    let (counters, gauges) = parse_perf(ibex_log);
    assert_eq!(
        counters,
        BTreeMap::from([("hardware_cycles".into(), 448), ("instrCnt".into(), 288), ("simulation_cycles".into(), 452),])
    );
    assert!(gauges.is_empty());

    let ara_log = "\
[2114] %Warning: ara_tb_verilator.sv:47: TOP.ara_tb_verilator: Core Test *** FAILED *** (tohost = 64)\n\
Simulation statistics\n\
=====================\n\
Executed cycles:  421\n\
Wallclock time:   0.122 s\n\
Simulation speed: 8663.93 cycles/s (8.66393 kHz)\n";
    let (ara_counters, _) = parse_perf(ara_log);
    assert_eq!(ara_counters, BTreeMap::from([("simulation_cycles".into(), 421)]));

    // CVA6 同时输出 HTIF 退出周期和 rvfi_tracer 终止周期时，COMPLETED_CYCLES 按出现顺序保留首次匹配。
    let cva6_log = "\
program.elf *** FAILED *** (tohost = 64) after 3687 cycles\n\
*** [rvfi_tracer] INFO: Simulation terminated after       3675 cycles!\n";
    let (cva6_counters, _) = parse_perf(cva6_log);
    assert_eq!(cva6_counters, BTreeMap::from([("hardware_cycles".into(), 3687)]));

    let (csr_counters, _) = parse_perf("mcycle = 1,024 minstret = 512\n");
    assert_eq!(csr_counters, BTreeMap::from([("hardware_cycles".into(), 1024), ("instrCnt".into(), 512)]));

    // VexRiscv 真实日志与无关诊断文本不得产生误匹配或伪造周期。
    for empty_log in [
        "BOOT\n\nISLA=0040\nSUCCESS run\n",
        "Max Cycles: 1000\nTimeout Cycles: 2000\n",
        "Simulation speed: 150667 cycles/s (150.667 kHz)\n",
        "Simulation timeout of 2000000 cycles reached, shutting down simulation.\n",
        "after 999 cycles\n",
    ] {
        let (counters, gauges) = parse_perf(empty_log);
        assert!(counters.is_empty() && gauges.is_empty(), "意外匹配：{empty_log:?} -> {counters:?}");
    }
}
