use super::{classify::classify_log, observe};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::Command,
};

#[test]
fn log_classification_preserves_failure_priority_and_hash_binding() {
    let symbols = BTreeMap::from([("good_trap_ins".into(), 0x80000000), ("fail_cause_trap".into(), 0x80000010)]);
    let cases = [
        ("HIT GOOD TRAP at pc = 0x80000000", Some(0), "agree"),
        ("HIT BAD TRAP at pc = 0x80000010", Some(1), "dut!=expected"),
        ("HIT GOOD TRAP at pc = 0x80000010", Some(0), "dut!=expected"),
        ("HIT GOOD TRAP at pc = 0x80000000\nABORT", Some(0), "dut!=ref"),
        ("L2TLB resp test abc failed\nABORT", Some(1), "framework-abort"),
        ("L2TLB resp test abc failed\nHIT BAD TRAP at pc = 0x80000010", Some(1), "framework-abort"),
        ("EXCEEDING CYCLE/INSTR LIMIT\nABORT", Some(1), "limit"),
        ("EXCEEDING INSTR LIMIT", None, "timeout"),
        ("HIT GOOD TRAP at pc = 0x80000000\nHIT GOOD TRAP", Some(0), "other-failure"),
        ("\x1b[31mHIT GOOD TRAP at pc = 0x80000000\x1b[0m", Some(0), "agree"),
    ];
    for (log, code, bucket) in cases {
        assert_eq!(classify_log(log, code, &symbols, Some("相同"), Some("相同"))["bucket"], bucket, "{log}");
    }
    assert_eq!(classify_log(cases[0].0, Some(0), &symbols, Some("旧"), Some("新"))["bucket"], "other-failure");
    assert_eq!(classify_log(cases[0].0, Some(0), &symbols, None, None)["agree"], false);
    let mut aliases = symbols;
    aliases.insert("alias".into(), 0x80000000);
    assert_eq!(classify_log(cases[0].0, Some(0), &aliases, Some("同"), Some("同"))["agree"], false);
}

#[test]
fn native_observer_captures_payload_inside_nemu_execution_batch() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = root.join(format!("output/testcase-l2l3/observer-unit-{nonce}"));
    std::fs::create_dir_all(&directory).unwrap();
    let fake = directory.join("fake-nemu.c");
    std::fs::write(
        &fake,
        r#"
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static uint64_t state[175]={[82]=80,[11]=64,[65]=0x1800};
void difftest_regcpy(void *out,bool direction,bool restore){memcpy(out,state,sizeof(state));}
void difftest_exec(uint64_t count){state[82]+=count*4;}
void difftest_memcpy(uint64_t address,void *out,size_t size,bool direction){
 if(getenv("ISLA_TEST_STALL"))sleep(2);
 uint32_t trap=0x0005006b;memcpy(out,&trap,size);
}
"#,
    )
    .unwrap();
    let driver = directory.join("driver.c");
    std::fs::write(
        &driver,
        r#"
#include <stdint.h>
#include <stdbool.h>
#include <dlfcn.h>
#include <signal.h>
#include <stdlib.h>
int main(int argc,char **argv){
 if(getenv("ISLA_TEST_STALL")){
  sigset_t mask;
  if(signal(SIGALRM,SIG_IGN)==SIG_ERR || sigemptyset(&mask) || sigaddset(&mask,SIGALRM) ||
     sigprocmask(SIG_BLOCK,&mask,NULL))abort();
 }
 void *h=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);if(!h)abort();
 void (*exec)(uint64_t)=dlsym(h,"difftest_exec");
 void (*copy)(void *,bool,bool)=dlsym(h,"difftest_regcpy");
 if(!exec||!copy)abort();exec(2);uint64_t state[175];copy(state,false,false);return state[82]!=88;
}
"#,
    )
    .unwrap();
    let nemu = directory.join("riscv64-nemu-interpreter-so");
    assert!(Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&nemu).arg(&fake).status().unwrap().success());
    let executable = directory.join("driver");
    assert!(Command::new("gcc").arg("-o").arg(&executable).arg(&driver).arg("-ldl").status().unwrap().success());
    let observer_command = |observer: &Path, output: &Path, exit: &str| {
        std::fs::create_dir(output).unwrap();
        let mut command = Command::new(&executable);
        command
            .arg(observer)
            .current_dir(output)
            .env("XIANGSHAN_DIFF_SO", &nemu)
            .env("PAYLOAD_PC", "84")
            .env("EXIT_LOW", exit)
            .env("EXIT_HIGH", exit)
            .env_remove("ISLA_NEMU_MAX_STEPS")
            .env_remove("ISLA_NEMU_TIMEOUT_SECS")
            .env_remove("ISLA_TEST_STALL");
        command
    };
    for (label, source, observed) in [
        ("old", "tests/difftest_fixtures/observer.c", false),
        ("new", "src/isarch/fuzz/platform/runners/nemu_observer.c", true),
    ] {
        let observer = directory.join(format!("{label}.so"));
        assert!(Command::new("gcc")
            .args(["-shared", "-fPIC", "-o"])
            .arg(&observer)
            .arg(root.join(source))
            .args(["-Wl,--no-as-needed", "-L"])
            .arg(&directory)
            .args(["-l:riscv64-nemu-interpreter-so", "-Wl,-rpath,$ORIGIN", "-ldl"])
            .status()
            .unwrap()
            .success());
        let output = directory.join(label);
        let run = observer_command(&observer, &output, "88").output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let trace_path = output.join("native-nemu-trace.jsonl");
        assert_eq!(trace_path.exists(), observed, "{label}");
        if observed {
            let trace: Vec<Value> = std::fs::read_to_string(trace_path)
                .unwrap()
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(trace[0]["pc"], 84);
            assert_eq!(trace[0]["guided_exec"], false);
            let exit = trace.last().unwrap();
            assert_eq!(exit["pc"], 88);
            assert_eq!(exit["outcome"], 64);
            assert_eq!(exit["mstatus"], 0x1800);
            assert!(String::from_utf8(run.stderr).unwrap().contains("ECFG3_NATIVE child_status=0"));
        }
    }

    for (label, max_steps, expected_rows, expected_last_step, expected_pc, expected_status) in [
        ("unlimited", None, 2004, 2002, 8092, 0),
        ("at-limit", Some("2002"), 2004, 2002, 8092, 0),
        ("limited", Some("2001"), 2003, 2001, 8088, 6 << 8),
    ] {
        let output = directory.join(label);
        let mut command = observer_command(&directory.join("new.so"), &output, "8092");
        if let Some(max_steps) = max_steps {
            command.env("ISLA_NEMU_MAX_STEPS", max_steps);
        }
        let run = command.output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let trace = std::fs::read_to_string(output.join("native-nemu-trace.jsonl")).unwrap();
        assert_eq!(trace.lines().count(), expected_rows, "{label}");
        let last: Value = serde_json::from_str(trace.lines().last().unwrap()).unwrap();
        assert_eq!(last["step"], expected_last_step, "{label}");
        assert_eq!(last["pc"], expected_pc, "{label}");
        let stderr = String::from_utf8(run.stderr).unwrap();
        assert_eq!(
            stderr.lines().find(|line| line.starts_with("ECFG3_NATIVE ")).unwrap(),
            format!("ECFG3_NATIVE child_status={expected_status}")
        );
    }

    for (index, (key, value, diagnostic, child_status)) in [
        ("ISLA_NEMU_TIMEOUT_SECS", "1", None, libc::SIGALRM),
        ("ISLA_NEMU_TIMEOUT_SECS", "0", Some("ISLA_NEMU_TIMEOUT_SECS 必须为正整数"), 5 << 8),
        ("ISLA_NEMU_TIMEOUT_SECS", "1x", Some("ISLA_NEMU_TIMEOUT_SECS 必须为正整数"), 5 << 8),
        ("ISLA_NEMU_TIMEOUT_SECS", "4294967296", Some("ISLA_NEMU_TIMEOUT_SECS 超出 alarm 秒数上限"), 5 << 8),
        ("ISLA_NEMU_MAX_STEPS", "-1", Some("ISLA_NEMU_MAX_STEPS 必须为正整数"), 5 << 8),
    ]
    .into_iter()
    .enumerate()
    {
        let output = directory.join(format!("env-{index}"));
        let mut command = observer_command(&directory.join("new.so"), &output, "84");
        command.env(key, value);
        if diagnostic.is_none() {
            command.env("ISLA_TEST_STALL", "1");
        }
        let run = command.output().unwrap();
        assert!(run.status.success(), "{key}={value}");
        let stderr = String::from_utf8(run.stderr).unwrap();
        let mut expected = Vec::new();
        if let Some(diagnostic) = diagnostic {
            expected.push(diagnostic.to_owned());
        }
        expected.push(format!("ECFG3_NATIVE child_status={child_status}"));
        expected.push("ECFG3_REF pc=0x58 mcause=0 mtval=0x0 mepc=0x0 x2=0x0 outcome=64 mstatus=0x1800".to_owned());
        assert_eq!(stderr.lines().collect::<Vec<_>>(), expected, "{key}={value}");
    }
}

#[test]
fn retired_and_exception_zero_use_distinct_exit_evidence() {
    use crate::isarch::fuzz::platform::observation::ObservedSideOutcome;
    use crate::isarch::isa::Privilege;

    let symbols = BTreeMap::from([
        ("payload_ins".into(), 0x80001000),
        ("trap_handler".into(), 0x80001008),
        ("capture_retired".into(), 0x80001004),
        ("s_return".into(), 0x80001002),
        ("good_trap_ins".into(), 0x80001200),
    ]);
    let classified = json!({"trap_symbol":"good_trap_ins","trap_pc":0x80001200u64});
    let trace_start = json!({"event":"start","pc":0x80001000u64,"guided_exec":false});
    let trace_end = json!({"event":"step","pc":0x80001200u64,"mcause":9,"mepc":0x80001002u64,
        "mtval":0,"outcome":64,"mstatus":0x800});
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x800011e0 mcause=0 mtval=0x10 mepc=0x80001000 x2=0x0 outcome=128 mstatus=0x1800";
    let (dut, reference) = observe::sides(
        "香山",
        "NEMU",
        &symbols,
        &0x0000b103u32.to_le_bytes(),
        &classified,
        &[trace_start, trace_end],
        log,
    );
    assert_eq!(
        dut.outcome,
        ObservedSideOutcome::SyncTrap {
            cause: 0,
            tval: Some(16),
            trap_priv: Some(Privilege::Machine),
            source_priv: Some(Privilege::Machine),
        }
    );
    assert_eq!(reference.outcome, ObservedSideOutcome::Retired);
}

#[test]
fn historical_log_classifications_match_frozen_results() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    assert_eq!(manifest.len(), 256);
    for row in manifest {
        let fixture: Value =
            serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
        let expected = &fixture["result"];
        let symbols = serde_json::from_value(fixture["symbols"].clone()).unwrap();
        let log =
            Command::new("gzip").arg("-dc").arg(root.join(fixture["log_file"].as_str().unwrap())).output().unwrap();
        assert!(log.status.success());
        let actual = classify_log(
            std::str::from_utf8(&log.stdout).unwrap(),
            expected["returncode"].as_i64(),
            &symbols,
            expected["elf_sha256"].as_str(),
            expected["expected_elf_sha256"].as_str(),
        );
        for key in [
            "bucket",
            "agree",
            "good_trap",
            "bad_trap",
            "abort",
            "trap_pc",
            "trap_symbol",
            "false_good",
            "l2tlb_failed",
            "reason",
            "hit_count",
            "elf_hash_matches",
            "limit",
        ] {
            let value = if key == "bucket" {
                match expected[key].as_str().unwrap() {
                    "xs!=expected" => json!("dut!=expected"),
                    "xs!=nemu" => json!("dut!=ref"),
                    _ => expected[key].clone(),
                }
            } else {
                expected[key].clone()
            };
            assert_eq!(actual[key], value, "{} {key}", row["name"]);
        }
    }
}

#[test]
fn abort_requires_dut_payload_boundary_and_an_independent_nemu_exit() {
    use crate::isarch::fuzz::platform::observation::ObservedSideOutcome;
    let symbols = BTreeMap::from([
        ("payload_ins".into(), 0x80001000),
        ("trap_handler".into(), 0x80001008),
        ("good_trap_ins".into(), 0x80001200),
    ]);
    let classified = json!({"abort":true});
    let trace = [
        json!({"event":"start","pc":0x80001000u64,"guided_exec":false}),
        json!({"event":"step","pc":0x80001200u64,"mepc":0x80001000u64,"mcause":13,"mtval":0x1000,"outcome":141,"mstatus":0x800}),
    ];
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x80001008 mcause=13 mtval=0x1000 mepc=0x80001000 x2=0x0 outcome=141 mstatus=0x800\nmcause different at pc = 0x80000000, right = 0xd, wrong = 0x5\nCore 0: ABORT at pc = 0x80000000\n";
    let (dut, reference) =
        observe::sides("香山", "NEMU", &symbols, &0x0000b103u32.to_le_bytes(), &classified, &trace, log);
    assert!(!dut.outcome.observed());
    assert!(matches!(observe::status(&dut, &reference), super::RunStatus::InfraError(_)));
    assert!(matches!(reference.outcome, ObservedSideOutcome::SyncTrap { cause: 13, .. }));
    let commit = "[31] exception pc 0000000080001000 inst 0000b103 cause 0000000000000005 <--\n";
    let inline_reference_differs = log.replace("right = 0xd", "right = 0x7");
    let observed_log = format!("{commit}{inline_reference_differs}");
    let observe =
        |log| observe::sides("香山", "NEMU", &symbols, &0x0000b103u32.to_le_bytes(), &classified, &trace, log);
    let wrong_encoding = observed_log.replace("inst 0000b103", "inst 0000a103");
    let (dut, reference) = observe(&wrong_encoding);
    assert!(matches!(observe::status(&dut, &reference), super::RunStatus::InfraError(_)));
    let (dut, reference) = observe(&observed_log);
    assert!(matches!(dut.outcome, ObservedSideOutcome::SyncTrap { cause: 5, .. }));
    assert!(matches!(reference.outcome, ObservedSideOutcome::SyncTrap { cause: 13, .. }));
    assert_eq!(observe::status(&dut, &reference), super::RunStatus::Completed);
    let expected = crate::isarch::isa::ExpectedOutcome::SyncTrap {
        cause: 13,
        tval: Some(0x1000),
        partial_checks: Default::default(),
    };
    let comparison = super::DifftestObservation::from_sides(
        0,
        "dut!=ref".into(),
        Some(&expected),
        dut,
        reference,
        super::RunStatus::Completed,
    );
    assert_eq!(comparison.isla_consistent_side, crate::isarch::fuzz::platform::observation::SideStatus::Ref);
    assert_eq!((comparison.isla_cause, comparison.dut_cause, comparison.ref_cause), (Some(13), Some(5), Some(13)));
    assert!(!comparison.agree);
}

#[test]
fn fault_rules_require_synchronous_exceptions_without_extra_check_failures() {
    use super::{DifftestObservation, RunStatus, SideObservation};
    use crate::isarch::{
        fuzz::{options::KnownBugPolicy, platform::observation::ObservedSideOutcome},
        isa::{
            riscv::{Riscv64Isa, RiscvPte},
            ExpectedOutcome, SampleCodec,
        },
    };

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut sample = serde_json::from_reader(
        std::fs::File::open(root.join("tests/testcase_fixtures/sv39-load-1/sample.json")).unwrap(),
    )
    .unwrap();
    crate::isarch::fuzz::golden_regression::certify_fixture(&mut sample, 0x0000b103);
    let platform =
        crate::isarch::fuzz::platform::PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None)
            .unwrap()
            .unwrap();
    let isa = Riscv64Isa::with_replay(Riscv64Isa::replay_config(&platform.architecture, &platform.harness).unwrap());
    let mut case = isa.generate_case(&sample).unwrap();
    let access = case.riscv().scalar_access.unwrap();
    let expected_trap =
        |cause, tval| ExpectedOutcome::SyncTrap { cause, tval: Some(tval), partial_checks: Default::default() };
    let sync = |cause, tval| ObservedSideOutcome::SyncTrap { cause, tval, trap_priv: None, source_priv: None };
    let rules =
        observe::MismatchRules::new(&observe::allowed_rules(), &observe::known_bug_rules(), KnownBugPolicy::Filter);
    let comparison = |case: &crate::isarch::isa::GeneratedCase, dut, reference, failure: Option<&str>| {
        let mut dut = SideObservation::new("香山", dut);
        dut.failed_check = failure.map(str::to_owned);
        let mut observation = DifftestObservation::from_sides(
            0,
            "dut!=ref".into(),
            Some(&case.expected),
            dut,
            SideObservation::new("NEMU", reference),
            RunStatus::Completed,
        );
        rules.apply(case, &mut observation);
        observation.mismatch.rule_id
    };

    let leaf = *case.riscv().pte_addresses.last().unwrap();
    let ppn = 1 << case.riscv().replay.harness.leaf_ppn_bits();
    let set_leaf = |case: &mut crate::isarch::isa::GeneratedCase, value| {
        case.memory_writes.iter_mut().find(|word| word.address == leaf).unwrap().value = value;
    };
    case.expected = expected_trap(13, access.va);
    let bad_leaf = RiscvPte::new(ppn, 3).bits;
    set_leaf(&mut case, bad_leaf);
    let reference = sync(13, Some(access.va));
    let dut = sync(5, None);
    assert_eq!(comparison(&case, dut.clone(), reference.clone(), Some("cause")).as_deref(), Some("R-XS-001"));
    for pte in [bad_leaf & !1, bad_leaf | (1 << 54), RiscvPte::new(0x82400, 3).bits, bad_leaf | 0xc0] {
        set_leaf(&mut case, pte);
        assert_eq!(comparison(&case, dut.clone(), reference.clone(), None), None, "{pte:#x}");
    }
    set_leaf(&mut case, bad_leaf);
    assert_eq!(comparison(&case, ObservedSideOutcome::Interrupt { cause: 5 }, reference.clone(), None), None);
    assert_eq!(comparison(&case, dut.clone(), ObservedSideOutcome::Interrupt { cause: 13 }, None), None);
    assert_eq!(comparison(&case, dut.clone(), reference, Some("memory")), None);

    case.riscv_mut().scalar_access.as_mut().unwrap().va += 1;
    case.expected = expected_trap(5, access.va + 1);
    let reference = sync(5, Some(access.va + 1));
    let dut = sync(4, None);
    assert_eq!(comparison(&case, dut.clone(), reference.clone(), Some("cause")).as_deref(), Some("R-DIFF-001"));
    assert_eq!(comparison(&case, ObservedSideOutcome::Interrupt { cause: 4 }, reference.clone(), None), None);
    assert_eq!(comparison(&case, dut.clone(), ObservedSideOutcome::Interrupt { cause: 5 }, None), None);
    assert_eq!(comparison(&case, dut, reference, Some("rd")), None);
}

#[test]
fn supervisor_payload_ecall_and_harness_ecall_have_distinct_outcomes() {
    use crate::isarch::{fuzz::platform::observation::ObservedSideOutcome, isa::Privilege};
    let symbols = BTreeMap::from([
        ("payload_ins".into(), 0x80001000),
        ("s_return".into(), 0x80001004),
        ("capture_retired".into(), 0x80001008),
        ("good_trap_ins".into(), 0x80001200),
    ]);
    let classified = json!({"trap_symbol":"good_trap_ins"});
    let start = json!({"event":"start","guided_exec":false,"pc":0x80001000u64});
    for (mepc, code, outcome) in [
        (
            0x80001000u64,
            137,
            ObservedSideOutcome::SyncTrap {
                cause: 9,
                tval: Some(0),
                trap_priv: Some(Privilege::Machine),
                source_priv: Some(Privilege::Supervisor),
            },
        ),
        (0x80001004, 64, ObservedSideOutcome::Retired),
    ] {
        let exit =
            json!({"event":"step","pc":0x80001200u64,"mcause":9,"mtval":0,"mepc":mepc,"outcome":code,"mstatus":0x800});
        let log = format!("ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x800011e0 mcause=9 mtval=0x0 mepc={mepc:#x} x2=0x0 outcome={code} mstatus=0x800\n");
        let (dut, reference) = observe::sides(
            "香山",
            "NEMU",
            &symbols,
            &0x00000073u32.to_le_bytes(),
            &classified,
            &[start.clone(), exit],
            &log,
        );
        assert_eq!(dut.outcome, outcome);
        assert_eq!(reference.outcome, outcome);
    }
}
