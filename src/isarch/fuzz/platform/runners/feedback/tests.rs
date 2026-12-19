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
    ] {
        let (counters, _) = parse_perf(log);
        assert_eq!(counters.get(key), Some(&expected), "log={log:?}");
    }
    let (crash_counters, _) = parse_perf(
        "[999] %Error: TestHarness.sv:1: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code = 1)\n",
    );
    assert_eq!(crash_counters.get("simulation_cycles"), None);
}
