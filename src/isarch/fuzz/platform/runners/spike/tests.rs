use super::*;

#[test]
fn ibex_requires_separate_serial_and_simulator_evidence() {
    let directory = std::env::temp_dir().join(format!("ibex-evidence-{}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let serial = directory.join("ibex_simple_system.log");
    let completion = "Terminating simulation by software request.";
    let invalid = Outcome::Unobserved(Failure::InvalidExit);
    for (stdout, uart, expected) in [
        (format!("ISLA=0040\n{completion}"), None, invalid),
        (String::new(), Some(format!("ISLA=0040\n{completion}")), invalid),
        (completion.into(), Some("ISLA=0040\nISLA=0040".into()), invalid),
        (completion.into(), Some("ISLA=0040".into()), Outcome::Observed { code: 64, failed_check: None }),
    ] {
        if let Some(uart) = uart {
            fs::write(&serial, uart).unwrap();
        }
        let mut command = Command::new("printf");
        command.args(["%s\n", &stdout]);
        let (outcome, evidence, _) = run_side(
            &mut command,
            &directory,
            &AtomicBool::new(false),
            Duration::from_secs(5),
            super::super::ibex::Ibex.side(),
            false,
        )
        .unwrap();
        assert_eq!(outcome, expected);
        assert_eq!(evidence["serial_log"], json!(serial));
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn privilege_failure_does_not_claim_verified_source() {
    let expected = ExpectedOutcome::SyncTrap {
        cause: 5,
        tval: Some(0x81000000),
        source_privilege: Privilege::Machine,
        partial_checks: Default::default(),
    };
    let observe = |code| outcome_code(code).observation("测试", &expected, Privilege::Machine, json!({}), None);
    let dut = observe(0x4d85);
    let reference = observe(0x85);
    assert_eq!(dut.failed_check.as_deref(), Some("privilege"));
    assert!(matches!(dut.outcome, ObservedSideOutcome::SyncTrap { source_priv: None, .. }));
    assert!(
        !DifftestObservation::from_sides(1, String::new(), Some(&expected), dut, reference, RunStatus::Completed).agree
    );
}

#[test]
fn chipyard_tsi_and_spike_require_a_unique_result_and_normal_exit() {
    const TSI: Backend = Backend::Tsi { hardware_only: false };
    const SPIKE: Backend = Backend::TsiSpike { hardware_only: false };
    let retired = "49534c41333637000000000000000040\n";
    let signalled = format!("{retired}- TestDriver.v:158: Verilog $finish\n");
    let marker = "*** FAILED *** (tohost = 73)\n";
    let stop = r#"[38165000] %Error: TestHarness.sv:99: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code =         73)

    at SimTSI.scala:21 assert(!error, "*** FAILED *** (exit code = %%d)\n", exit >> 1.U)

%Error: /rtl/TestHarness.sv:99: Verilog $stop
Aborting...
"#;
    let complete = format!("{retired}[UART] UART0 is here (stdin/stdout).\n{marker}{stop}");
    let invalid = Outcome::Unobserved(Failure::InvalidExit);
    // fesvr 收到 SIGTERM 后可能返回 0，RTL 甚至还会打印正常的 $finish。
    assert_eq!(decode_exit(&signalled, "", 0, TSI, None), invalid);
    assert_eq!(decode_exit(retired, "", 0, SPIKE, None), invalid);
    assert_eq!(decode_exit(&complete, "", 255, TSI, None), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit(&format!("{retired}{marker}"), "", 73, SPIKE, None),
        Outcome::Observed { code: 64, failed_check: None }
    );
    assert_eq!(
        decode_exit(&format!("49534c41333637000000000000004440\n{marker}"), "", 73, SPIKE, None),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    assert_eq!(
        decode_exit(&format!("49534c41333637000000000000000082\n{marker}"), "", 73, SPIKE, None),
        Outcome::Observed { code: 130, failed_check: None }
    );
    for log in [
        retired.to_owned(),
        format!("{marker}{retired}"),
        format!("{retired}{marker}{marker}"),
        format!("{retired}*** FAILED *** (tohost = 74)\n"),
        format!("{retired}{retired}{marker}"),
    ] {
        assert_eq!(decode_exit(&log, "", 73, SPIKE, None), invalid);
    }
    for log in [
        format!("{retired}{marker}"),
        format!("{retired}{stop}"),
        format!("{marker}{complete}"),
        format!("{retired}{complete}"),
        format!("{signalled}{complete}"),
        format!("{complete}{stop}"),
        format!("%Error: actual failure\n{complete}"),
        complete.replace("         73", "         74"),
        complete.replace("SimTSI.scala", "Other.scala"),
        complete.replace("tohost = 73", "tohost = 74"),
        complete.replace("0040\n", "00400000000000000001\n"),
        complete.replace("0040\n", "0000\n"),
    ] {
        assert!(matches!(decode_exit(&log, "", 255, TSI, None), Outcome::Unobserved(_)), "{log}");
    }
    assert!(decode_exit(&complete, "", 0, TSI, None).failure().is_some());
    assert_eq!(decode_exit(&format!("{retired}{marker}"), "", 0, SPIKE, None), invalid);
    assert_eq!(
        decode_exit("*** FAILED ***           (timeout) after    123 simulation cycles", "", -6, TSI, None),
        Outcome::Unobserved(Failure::CycleLimit)
    );
    assert_eq!(decode_exit("%Error: Assertion failed", "", -6, TSI, None), Outcome::Unobserved(Failure::Assertion));
    assert_eq!(decode_exit(&signalled, "", -11, TSI, None), Outcome::Unobserved(Failure::Signal));
}

#[test]
fn hardware_only_skips_console_for_interrupts_and_failures() {
    for tsi in [false, true] {
        let mut assembly = String::new();
        write_hardware_evidence(
            &mut assembly,
            &EvidenceLayout { rv32: false, float: false, memory_words: 0 },
            true,
            tsi,
            false,
            0xc000_0000,
        );
        let target = if tsi { "evidence_print" } else { "evidence_done" };
        assert!(assembly.contains(&format!("bne a0, t1, {target}\n")));
        assert!(assembly.contains(&format!("bgeu a0, t1, {target}\n")));
        assert!(assembly.contains("bne a0, t1, evidence_trap\n    sd s2, 16(s4)"));
        assert!(assembly.contains("evidence_trap:\n    sd s1, 16(s4)"));
    }
}

#[test]
fn parse_hardware_evidence_supports_sparse_encoding() {
    // Format: S<4-hex total_words><4-hex nonzero_entries>(<4-hex idx><16-hex val>)*
    let sparse = format!("{EVIDENCE_PREFIX}S000400020000000000000000004000020000000080001004\n");
    assert_eq!(parse_hardware_evidence(&sparse), Some(vec![0x40, 0, 0x8000_1004, 0]));
    // Zero-only sparse payload (all words 0)
    let all_zero = format!("{EVIDENCE_PREFIX}S00030000\n");
    assert_eq!(parse_hardware_evidence(&all_zero), Some(vec![0, 0, 0]));
    // Out-of-bounds index or malformed length rejected
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S0002000100020000000000000001\n")), None);
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S00000000\n")), None);
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S000200011234\n")), None);
    // Duplicate index rejected
    assert_eq!(
        parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S00040002000100000000000000aa000100000000000000bb\n")),
        None
    );
    // Reverse / non-increasing index rejected
    assert_eq!(
        parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S00040002000200000000000000aa000100000000000000bb\n")),
        None
    );
    // Truncated entry rejected (19 hex chars instead of 20)
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S000400010000000000000000004\n")), None);
    // Whole-entry truncation rejected: [0x82, 0xff] declares 2 non-zero entries, dropping the 2nd must return None
    assert_eq!(
        parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S0002000200000000000000000082000100000000000000ff\n")),
        Some(vec![0x82, 0xff])
    );
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S0002000200000000000000000082\n")), None);
    // Zero-valued sparse entry rejected: declared non-zero entry with val == 0 must return None
    assert_eq!(parse_hardware_evidence(&format!("{EVIDENCE_PREFIX}S0004000100010000000000000000\n")), None);
    // Highest bit (MSB=1) preserved losslessly
    let msb = format!("{EVIDENCE_PREFIX}S00030002000080000000000000000002ffffffffffffffff\n");
    assert_eq!(parse_hardware_evidence(&msb), Some(vec![0x8000_0000_0000_0000, 0, u64::MAX]));
}

#[test]
fn tsi_evidence_write_fail_is_infra_error_not_dut_assertion_mismatch() {
    const TSI: Backend = Backend::Tsi { hardware_only: false };
    let write_fail_stop = r#"[38165000] %Error: TestHarness.sv:99: Assertion failed in TestDriver.testHarness: Assertion failed: *** FAILED *** (exit code =      32767)

    at SimTSI.scala:21 assert(!error, "*** FAILED *** (exit code = %%d)\n", exit >> 1.U)

%Error: /rtl/TestHarness.sv:99: Verilog $stop
Aborting...
"#;
    let marker = "*** FAILED *** (tohost = 32767)\n";
    let log = format!("[UART] UART0 is here (stdin/stdout).\n{marker}{write_fail_stop}");
    let dut_outcome = decode_exit(&log, "", 255, TSI, None);
    assert_eq!(dut_outcome, Outcome::Unobserved(Failure::EvidenceWriteFail));

    // 配对判定：DUT 写出失败而参考端正常完成时，必须归类为基础设施错误而非 Completed / dut!=ref。
    let ref_outcome = Outcome::Observed { code: 64, failed_check: None };
    let dut_failure = dut_outcome.failure();
    let ref_failure = ref_outcome.failure();
    let asymmetric_dut_fault =
        ref_failure.is_none() && matches!(dut_failure, Some(Failure::CycleLimit | Failure::Assertion));
    assert!(!asymmetric_dut_fault, "写出失败码 0x7fff 不得被当作单侧 DUT 断言差异");
    let failure = if asymmetric_dut_fault {
        None
    } else {
        [dut_outcome, ref_outcome].into_iter().filter_map(Outcome::failure).min()
    };
    assert_eq!(failure, Some(Failure::EvidenceWriteFail));
    let expected = ExpectedOutcome::Retired {
        next_pc: 0x8000_0004,
        post_privilege: Privilege::Machine,
        checks: Default::default(),
    };
    let dut_side = dut_outcome.observation("dut", &expected, Privilege::Machine, json!({}), None);
    let ref_side = ref_outcome.observation("ref", &expected, Privilege::Machine, json!({}), None);
    let obs = DifftestObservation::from_sides(
        1,
        String::new(),
        Some(&expected),
        dut_side,
        ref_side,
        RunStatus::InfraError(failure.unwrap().label().into()),
    );
    assert_eq!(obs.status, RunStatus::InfraError("evidence-write-fail".into()));
    assert_ne!(obs.bucket, "dut!=ref");
}

#[test]
fn merged_stdout_stderr_marks_assertion_source_as_merged() {
    let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("spike-merged-src-{}", std::process::id()));
    let _ = fs::remove_dir_all(&directory);
    fs::create_dir_all(&directory).unwrap();
    let mut command = Command::new("sh");
    command.args(["-c", "echo '%Error: Assertion failed: demo' >&2; exit 1"]);
    let (outcome, evidence, _) = run_side(
        &mut command,
        &directory,
        &AtomicBool::new(false),
        Duration::from_secs(5),
        Backend::Tsi { hardware_only: false },
        false,
    )
    .unwrap();
    assert_eq!(outcome, Outcome::Unobserved(Failure::Assertion));
    assert_eq!(evidence["assertion_source"], json!("merged"));
    fs::remove_dir_all(directory).unwrap();
}
