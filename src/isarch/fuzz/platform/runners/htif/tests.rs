use super::*;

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
    assert_eq!(decode_exit(&signalled, 0, TSI), invalid);
    assert_eq!(decode_exit(retired, 0, SPIKE), invalid);
    assert_eq!(decode_exit(&complete, 255, TSI), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit(&format!("{retired}{marker}"), 73, SPIKE),
        Outcome::Observed { code: 64, failed_check: None }
    );
    assert_eq!(
        decode_exit(&format!("49534c41333637000000000000004440\n{marker}"), 73, SPIKE),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    assert_eq!(
        decode_exit(&format!("49534c41333637000000000000000082\n{marker}"), 73, SPIKE),
        Outcome::Observed { code: 130, failed_check: None }
    );
    for log in [
        retired.to_owned(),
        format!("{marker}{retired}"),
        format!("{retired}{marker}{marker}"),
        format!("{retired}*** FAILED *** (tohost = 74)\n"),
        format!("{retired}{retired}{marker}"),
    ] {
        assert_eq!(decode_exit(&log, 73, SPIKE), invalid);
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
        assert!(matches!(decode_exit(&log, 255, TSI), Outcome::Unobserved(_)), "{log}");
    }
    assert!(decode_exit(&complete, 0, TSI).failure().is_some());
    assert_eq!(decode_exit(&format!("{retired}{marker}"), 0, SPIKE), invalid);
    assert_eq!(
        decode_exit("*** FAILED ***           (timeout) after    123 simulation cycles", -6, TSI),
        Outcome::Unobserved(Failure::CycleLimit)
    );
    assert_eq!(decode_exit("%Error: Assertion failed", -6, TSI), Outcome::Unobserved(Failure::Assertion));
    assert_eq!(decode_exit(&signalled, -11, TSI), Outcome::Unobserved(Failure::Signal));
}

#[test]
fn recognizes_assertion_diagnostics_without_matching_paths() {
    for diagnostic in [
        "%Error: Assertion failed",
        "[980] %Error: ara_tb_verilator.sv:47: Assertion failed in TOP.ara_tb_verilator",
        "Assertion failed: invalid state",
    ] {
        assert_eq!(decode_exit(diagnostic, -6, Backend::Ara).failure(), Some(Failure::Assertion));
    }
    let log = "Loading fixtures/%Error: records/Assertion failed/program.elf\n\
               %Error-cases/Assertion failed/program.elf\n\
               Assertion failed/program.elf\n\
               Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(log, 64, Backend::Ara), Outcome::Observed { code: 64, failed_check: None });
}

#[test]
fn rejects_exit_codes_without_a_unique_matching_marker() {
    let retired = "Core Test *** FAILED *** (tohost = 64)";
    assert_eq!(decode_exit(&format!("{retired}\n{retired}"), 64, Backend::Ara).failure(), Some(Failure::InvalidExit));
    assert_eq!(
        decode_exit("Core Test *** FAILED *** (tohost = 320)", 64, Backend::Ara).failure(),
        Some(Failure::InvalidExit)
    );
    assert_eq!(decode_exit("", 64, Backend::Spike).failure(), Some(Failure::InvalidExit));
    assert_eq!(decode_exit(retired, -6, Backend::Ara).failure(), Some(Failure::Signal));
}

#[test]
fn hardware_only_exit_requires_matching_actual_trace_words() {
    use crate::isarch::fuzz::platform::observation::compare;
    let expected = ExpectedOutcome::UnmodeledSailException { location: "未建模".into() };
    let words = |name, code, words: &[u64]| {
        let encoded = words.iter().fold(EVIDENCE_PREFIX.to_owned(), |mut text, word| {
            write!(text, "{word:016x}").unwrap();
            text
        });
        Outcome::Observed { code, failed_check: None }.observation(
            name,
            Privilege::Machine,
            &expected,
            json!({"hardware_evidence":parse_hardware_evidence(&encoded)}),
            Some(2),
        )
    };
    for (left, right, code, agree) in [
        (&[64, 0x80001004, 42][..], &[64, 0x80001004, 42][..], 64, true),
        (&[64, 0x80001004, 42][..], &[64, 0x80001004, 43][..], 64, false),
        (&[64, 0x80001004, 42][..], &[64, 0x80001004][..], 64, false),
        (&[130, 0][..], &[130, 0][..], 130, true),
        (&[130, 0][..], &[130, 1][..], 130, false),
        (&[130, 0][..], &[130][..], 130, false),
        (&[130, 0][..], &[131, 0][..], 130, false),
    ] {
        assert_eq!(compare(&expected, &words("Ara", code, left), &words("Spike", code, right)).2, agree);
    }
    let duplicate = format!("{EVIDENCE_PREFIX}0000000000000082\n{EVIDENCE_PREFIX}0000000000000082");
    assert_eq!(parse_hardware_evidence(&duplicate), None);
}

#[test]
fn ara_skips_console_for_interrupts_failures_and_unavailable_poststate() {
    for exit in [Exit::Ara(0), Exit::Tsi] {
        let mut assembly = String::new();
        write_hardware_evidence(&mut assembly, 0, true, &exit);
        let target = if matches!(exit, Exit::Ara(_)) { "evidence_done" } else { "evidence_print" };
        assert!(assembly.contains(&format!("bne a0, t1, {target}\n")));
        assert!(assembly.contains(&format!("bgeu a0, t1, {target}\n")));
        assert!(assembly.contains(&format!("bne a0, t1, evidence_trap\n\n    j {target}\n")));
        assert!(assembly.contains("evidence_trap:\n    sd s1, 16(s4)"));
    }
}
