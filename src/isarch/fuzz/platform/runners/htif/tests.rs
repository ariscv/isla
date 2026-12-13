use super::*;

#[test]
fn chipyard_tsi_and_spike_require_a_unique_result_and_normal_exit() {
    const TSI: Backend = Backend::Tsi { hardware_only: false };
    const SPIKE: Backend = Backend::TsiSpike { hardware_only: false };
    let retired = "49534c41333637000000000000000040\n";
    let complete = "49534c41333637000000000000000040\n- TestDriver.v:158: Verilog $finish\n";
    assert_eq!(decode_exit(complete, 0, TSI), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(decode_exit(retired, 0, SPIKE), Outcome::Observed { code: 64, failed_check: None });
    assert_eq!(
        decode_exit("49534c41333637000000000000004440\n", 0, SPIKE),
        Outcome::Observed { code: 64, failed_check: Some("rd") }
    );
    assert_eq!(
        decode_exit("49534c41333637000000000000000082\n", 0, SPIKE),
        Outcome::Observed { code: 130, failed_check: None }
    );
    for (log, status) in [
        ("", 0),
        ("- TestDriver.v:158: Verilog $finish\n", 0),
        (retired, 0),
        (complete, 1),
        ("49534c413336370000000000000000400000000000000001\n- TestDriver.v:158: Verilog $finish\n", 0),
        ("- TestDriver.v:158: Verilog $finish\n49534c41333637000000000000000040\n", 0),
        ("49534c41333637000000000000000000\n- TestDriver.v:158: Verilog $finish\n", 0),
        (
            "49534c41333637000000000000000040\n49534c41333637000000000000000040\n- TestDriver.v:158: Verilog $finish\n",
            0,
        ),
        ("49534c41333637000000000000000040\n*** FAILED *** (tohost = 64)\n- TestDriver.v:158: Verilog $finish\n", 0),
    ] {
        assert_eq!(decode_exit(log, status, TSI), Outcome::Unobserved(Failure::InvalidExit));
    }
    assert_eq!(
        decode_exit("*** FAILED ***           (timeout) after    123 simulation cycles", -6, TSI),
        Outcome::Unobserved(Failure::CycleLimit)
    );
    assert_eq!(decode_exit("%Error: Assertion failed", -6, TSI), Outcome::Unobserved(Failure::Assertion));
    assert_eq!(decode_exit(complete, -11, TSI), Outcome::Unobserved(Failure::Signal));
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
