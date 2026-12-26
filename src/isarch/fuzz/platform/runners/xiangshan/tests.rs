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
        if diagnostic.is_none() {
            // 验证 SIGALRM 超时退出前 1 MiB 块缓冲已完整刷盘，无半行截断。
            let trace = std::fs::read_to_string(output.join("native-nemu-trace.jsonl")).unwrap();
            let parsed: Vec<Value> = trace.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
            assert_eq!(parsed.first().and_then(|v| v["event"].as_str()), Some("start"));
            assert_eq!(parsed.last().and_then(|v| v["event"].as_str()), Some("step"));
        }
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
    let case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000b103u32.to_le_bytes());
    let (dut, reference) = observe::sides("香山", "NEMU", &symbols, &case, &classified, &[trace_start, trace_end], log);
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
    let case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000b103u32.to_le_bytes());
    let (dut, reference) = observe::sides("香山", "NEMU", &symbols, &case, &classified, &trace, log);
    assert!(!dut.outcome.observed());
    assert!(matches!(observe::status(&dut, &reference), super::RunStatus::InfraError(_)));
    assert!(matches!(reference.outcome, ObservedSideOutcome::SyncTrap { cause: 13, .. }));
    let commit = "[31] exception pc 0000000080001000 inst 0000b103 cause 0000000000000005 <--\n";
    let inline_reference_differs = log.replace("right = 0xd", "right = 0x7");
    let observed_log = format!("{commit}{inline_reference_differs}");
    let observe = |log| observe::sides("香山", "NEMU", &symbols, &case, &classified, &trace, log);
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
        source_privilege: crate::isarch::isa::Privilege::User,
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
        fuzz::platform::{observation::ObservedSideOutcome, rules::MismatchRules},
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
    let expected_trap = |cause, tval| ExpectedOutcome::SyncTrap {
        cause,
        tval: Some(tval),
        source_privilege: crate::isarch::isa::Privilege::User,
        partial_checks: Default::default(),
    };
    let sync = |cause, tval| ObservedSideOutcome::SyncTrap { cause, tval, trap_priv: None, source_priv: None };
    let rules = MismatchRules::new(&platform.rules, observe::predicates());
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

    // Conservative mstatus.FS Clean->Dirty (SD 0->1) allowed only when no other bit changes.
    let pre_clean = 0x0000_000a_0000_4000u64;
    let dirty_sd = 0x8000_000a_0000_6000u64;
    case.expected = ExpectedOutcome::Retired {
        next_pc: 0x8000_1004,
        post_privilege: crate::isarch::isa::Privilege::Machine,
        checks: Default::default(),
    };
    case.riscv_mut().privilege = crate::isarch::isa::Privilege::Machine;
    case.riscv_mut().status = pre_clean;
    let mut fs_rule_cfg = crate::isarch::fuzz::platform::config::RulesConfig::default();
    fs_rule_cfg.known_bugs = platform.rules.known_bugs.iter().cloned().collect();
    fs_rule_cfg.allowed_mismatches = platform.rules.allowed_mismatches.iter().cloned().collect();
    fs_rule_cfg.allowed_mismatches.push(json!({
        "rule_id": "R-DIFF-002",
        "rule": "conservative_fs_dirty",
        "predicate": "conservative_fs_dirty",
        "classification": "allowed-implementation-freedom",
        "reason": "RISC-V 特权规范允许硬件与 NEMU 保守地将 mstatus.FS 从 Clean 置为 Dirty（SD 同步置 1）",
    }));
    let fs_rules = MismatchRules::new(&fs_rule_cfg, observe::predicates());
    let fs_check_with = |active_rules: &MismatchRules,
                         case: &crate::isarch::isa::GeneratedCase,
                         dut_status: u64,
                         ref_status: Option<u64>,
                         failure: Option<&str>| {
        let mut dut = SideObservation::new("香山", ObservedSideOutcome::Retired);
        dut.failed_check = failure.map(str::to_owned);
        dut.evidence.insert("registers".into(), json!({"mstatus": dut_status}));
        let mut reference = SideObservation::new("NEMU", ObservedSideOutcome::Retired);
        if let Some(status) = ref_status {
            reference.evidence.insert("registers".into(), json!({"mstatus": status}));
        }
        let mut observation = DifftestObservation::from_sides(
            0,
            "dut!=expected".into(),
            Some(&case.expected),
            dut,
            reference,
            RunStatus::Completed,
        );
        active_rules.apply(case, &mut observation);
        observation.mismatch.rule_id
    };
    let fs_check =
        |case: &crate::isarch::isa::GeneratedCase, dut_status: u64, ref_status: Option<u64>, failure: Option<&str>| {
            fs_check_with(&fs_rules, case, dut_status, ref_status, failure)
        };
    // 默认不启用 R-DIFF-002 过滤，避免静默掩盖潜在问题。
    assert_eq!(fs_check_with(&rules, &case, dirty_sd, Some(dirty_sd), Some("csr")), None);
    // 显式配置启用 R-DIFF-002 后，仅放行精确的 FS Clean->Dirty / SD 0->1。
    assert_eq!(fs_check(&case, dirty_sd, Some(dirty_sd), Some("csr")).as_deref(), Some("R-DIFF-002"));
    assert_eq!(fs_check(&case, dirty_sd | 0x8, Some(dirty_sd | 0x8), Some("csr")), None);
    assert_eq!(fs_check(&case, dirty_sd, Some(pre_clean), Some("csr")), None);
    assert_eq!(fs_check(&case, dirty_sd, Some(dirty_sd), Some("gpr")), None);

    // S/U 态浮点指令经 mret 进入并通过 s_return: ecall 陷入 trap_handler 时，
    // 观察点寄存器的 mstatus 携带 MPP=S/U、MPIE=原MIE、MIE=0、MDT=1、MPRV=0。
    let mut fp_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x4012_1053u32.to_le_bytes());
    for (priv_level, pre_status, expected_obs) in [
        (
            crate::isarch::isa::Privilege::User,
            0x0000_000a_0002_4008u64, // User, MPRV=1, FS=Clean, MIE=1
            0x8000_040a_0000_6080u64, // FS=Dirty, SD=1, MDT=1, MPP=User(0), MPIE=1, MIE=0, MPRV=0
        ),
        (
            crate::isarch::isa::Privilege::Supervisor,
            0x0000_000a_0000_4800u64, // Supervisor, MPP=S, FS=Clean, MIE=0
            0x8000_040a_0000_6800u64, // FS=Dirty, SD=1, MDT=1, MPP=Supervisor(1), MPIE=0, MIE=0, MPRV=0
        ),
    ] {
        fp_case.riscv_mut().privilege = priv_level;
        fp_case.riscv_mut().status = pre_status;
        fp_case.expected =
            ExpectedOutcome::Retired { next_pc: 0x8000_1004, post_privilege: priv_level, checks: Default::default() };
        assert_eq!(fs_check(&fp_case, expected_obs, Some(expected_obs), Some("csr")).as_deref(), Some("R-DIFF-002"));
        // 缺少 MDT 位或额外改写 MIE 都不能误匹配 R-DIFF-002。
        assert_eq!(fs_check(&fp_case, expected_obs & !(1 << 42), Some(expected_obs & !(1 << 42)), Some("csr")), None);
        assert_eq!(fs_check(&fp_case, expected_obs | 0x8, Some(expected_obs | 0x8), Some("csr")), None);
    }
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
    let case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x00000073u32.to_le_bytes());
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
        let (dut, reference) =
            observe::sides("香山", "NEMU", &symbols, &case, &classified, &[start.clone(), exit], &log);
        assert_eq!(dut.outcome, outcome);
        assert_eq!(reference.outcome, outcome);
    }
}

#[test]
fn generated_case_keeps_local_feedback_and_process_evidence() {
    use crate::isarch::fuzz::{
        campaign::tests::run_in_program_control_process,
        golden_regression::certify_fixture,
        platform::{CliOverrides, Platform, PlatformConfig},
        FeedbackSelection,
    };
    use std::{os::unix::fs::PermissionsExt, sync::atomic::AtomicBool};
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::generated_case_keeps_local_feedback_and_process_evidence"
    )) {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = std::env::temp_dir().join(format!("xiangshan-local-feedback-{nonce}"));
    std::fs::create_dir(&directory).unwrap();
    let emu = directory.join("emu");
    let nemu = directory.join("nemu.so");
    let observer = directory.join("observer-stub.so");
    std::fs::write(&nemu, "").unwrap();
    std::fs::write(&observer, "").unwrap();
    std::fs::write(
        &emu,
        r#"#!/usr/bin/env python3
import json, os, pathlib, sys
payload = int(os.environ["PAYLOAD_PC"], 16)
exit_pc = int(os.environ["EXIT_LOW"], 16)
start = dict(event="start", pc=payload, guided_exec=False)
step = dict(event="step", pc=exit_pc, outcome=64)
pathlib.Path("native-nemu-trace.jsonl").write_text(json.dumps(start) + "\n" + json.dumps(step) + "\n")
if coverage := os.environ.get("XIANGSHAN_COVERAGE_FILE"):
    pathlib.Path(coverage).write_text("COVERAGE-3\nC 'xs_point' 3\n")
print(f"ECFG3_REF pc={exit_pc:#x} mcause=0 mtval=0x0 mepc=0x0 x2=0x0 outcome=64 mstatus=0x0")
print("ECFG3_NATIVE child_status=0")
print(f"HIT GOOD TRAP at pc = {exit_pc:#x}")
print("cycleCnt = 79, Guest cycle spent = 15, IPC = 1.25")
print("标准错误", file=sys.stderr)
    "#,
    )
    .unwrap();
    std::fs::set_permissions(&emu, std::fs::Permissions::from_mode(0o700)).unwrap();
    let mut config = PlatformConfig::load(&root.join("configs/riscv64_xiangshan.toml"), None).unwrap().unwrap();
    config.dut.executable = emu.clone();
    config.dut.verilator_coverage = true;
    config.reference.executable = nemu.clone();
    let overrides = CliOverrides { runner_observer: Some(observer), ..CliOverrides::default() };
    let platform = Platform::from_config(config, &overrides).unwrap();
    let mut sample =
        serde_json::from_str(include_str!("../../../../../../tests/testcase_fixtures/sv39-load-0/sample.json"))
            .unwrap();
    certify_fixture(&mut sample, 0x0000b103);
    let mut execution = platform.run_case(&directory, 5, &sample, &AtomicBool::new(false), &FeedbackSelection::All);
    assert_eq!(execution.submit_index, 5);
    assert!(execution.observation.agree, "{:?}", execution.observation);
    assert_eq!(execution.observation.evidence["dut_path"], json!(emu));
    assert_eq!(execution.observation.evidence["ref_path"], json!(nemu));
    assert_eq!(execution.observation.evidence["exit_code"], 0);
    assert_eq!(execution.observation.evidence["log_complete"], true);
    assert!(std::fs::read_to_string(directory.join("input-000005/difftest.log")).unwrap().contains("标准错误"));
    assert_eq!(
        execution.perf_counters,
        BTreeMap::from([("hardware_cycles".into(), 79), ("simulation_cycles".into(), 15)])
    );
    assert_eq!(execution.observation.evidence["perf_gauges"]["IPC"], json!([1.25]));
    assert_eq!(execution.read_coverage(), Some(BTreeMap::from([("xs_point".into(), 3)])));
    let none = platform.run_case(&directory, 6, &sample, &AtomicBool::new(false), &FeedbackSelection::None);
    assert!(none.observation.agree);
    assert!(none.coverage_file.is_none() && none.perf_counters.is_empty());
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn scheduler_launcher_resolves_the_elf_and_records_the_bundle_binaries() {
    use std::os::unix::fs::PermissionsExt;
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("output/fuzz-unit/scheduler-launch-{nonce}"));
    let bundle = root.join("bundle");
    std::fs::create_dir_all(&bundle).unwrap();
    let launcher = bundle.join("run-emu.sh");
    let emu = bundle.join("emu");
    let nemu = bundle.join("nemu.so");
    std::fs::write(&launcher, "#!/bin/sh\nexec \"$(dirname \"$0\")/emu\" \"$@\"\n").unwrap();
    std::fs::write(&emu, "#!/bin/sh\nprintf '%s\\n' \"$2\" \"$4\" \"$XIANGSHAN_DIFF_SO\"\nkill -TERM $$\n").unwrap();
    for executable in [&launcher, &emu] {
        std::fs::set_permissions(executable, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let script = root.join("launch-emu.py");
    let elf = root.join("program.elf");
    let observer = root.join("observer.so");
    std::fs::write(&script, include_str!("../launch_emu.py")).unwrap();
    for path in [&elf, &observer, &nemu] {
        std::fs::write(path, "fixture").unwrap();
    }
    let output = Command::new("python3")
        .arg(&script)
        .arg(&launcher)
        .arg("10")
        .current_dir(&root)
        .env("XIANGSHAN_DIFF_SO", &nemu)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(143));
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        format!("{}\n{}\n{}\n", elf.display(), observer.display(), nemu.display())
    );
    let evidence: Value =
        serde_json::from_reader(std::fs::File::open(root.join("emu-execution.json")).unwrap()).unwrap();
    assert_eq!(evidence, json!({"emu_path":emu,"nemu_path":nemu,"status":-15}));
}

#[test]
fn scheduler_host_uses_declared_task_and_fetches_retained_artifacts() {
    use crate::isarch::fuzz::campaign::tests::run_in_program_control_process;
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::scheduler_host_uses_declared_task_and_fetches_retained_artifacts"
    )) {
        return;
    }
    use super::{BuiltArtifact, EmuHost, HostSettings};
    use std::sync::atomic::AtomicBool;
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("output/testcase-l2l3/scheduler-unit-{nonce}"));
    let scripts = root.join("scheduler/scripts");
    std::fs::create_dir_all(&scripts).unwrap();
    let entry = scripts.join("run_remote.py");
    std::fs::write(&entry,r#"import json,pathlib,sys
args=sys.argv[1:]
get=lambda key:args[args.index(key)+1]
task=json.loads(pathlib.Path(get('--command-task')).read_text())
assert task['cores']==4
assert task['argv']==['/usr/bin/env','python3','./launch-emu.py','~/emu-bundle/run-emu.sh','100000']
assert task['outputs']==['native-nemu-trace.jsonl','emu-execution.json']
assert task['environment']['PAYLOAD_PC']=='0x50'
assert task['environment']['ISLA_NEMU_TIMEOUT_SECS']=='120'
assert task['links']['riscv64-nemu-interpreter-so']=='~/emu-bundle/riscv64-nemu-interpreter-so'
assert get('--node')=='public-4090server'
d=pathlib.Path(get('--run-dir'));d.mkdir()
r=dict(job_id='a'*32,attempt_id='b'*32,node='public-4090server',return_code=0,execution_confirmed=True,elapsed_seconds=1.2,cancelled=False,error_count=0,problem=None)
if d.parent.name.startswith('case-cancel'):
 r=dict(job_id='a'*32,node='public-4090server' if d.parent.name.endswith('assigned') else None,
        return_code=130,execution_confirmed=True,cancelled=True)
(d/'results.jsonl').write_text(json.dumps(r)+'\n');(d/'ended.json').write_text('{"return_code":0}');(d/'summary.json').write_text('{"infrastructure":{"unresolved_attempts":[]}}')
"#).unwrap();
    std::fs::write(scripts.join("manage_data.py"),r#"import io,pathlib,sys,tarfile
args=sys.argv[1:];p=pathlib.Path(args[args.index('--destination')+1])
assert args[-1]=='fetch'
with tarfile.open(p,'w:gz') as a:
 for name,data in [('stdout.log',b'HIT GOOD TRAP at pc = 0x64\n'),('root/native-nemu-trace.jsonl',b'{"event":"step"}\n'),('root/emu-execution.json',b'{"emu_path":"/node/bundle/emu","nemu_path":"/node/bundle/nemu.so","status":0}\n')]:
  info=tarfile.TarInfo('a'*32+'/attempt-'+'b'*32+'/work/'+name);info.size=len(data);a.addfile(info,io.BytesIO(data))
"#).unwrap();
    let directory = root.join("case");
    std::fs::create_dir(&directory).unwrap();
    let elf = directory.join("program.elf");
    std::fs::write(&elf, "测试 ELF").unwrap();
    let observer = root.join("observer.so");
    std::fs::write(&observer, "测试观察器").unwrap();
    let host = EmuHost::Scheduler {
        entry,
        config: root.join("nodes.conf"),
        node: "public-4090server".into(),
        bundle: "~/emu-bundle".into(),
        cores: 4,
    };
    let settings = HostSettings { observer, max_cycles: 100_000, timeout: 120, fork_server: false };
    let built = BuiltArtifact {
        elf,
        elf_sha256: String::new(),
        symbols: BTreeMap::from([
            ("payload_ins".into(), 80),
            ("good_trap_ins".into(), 100),
            ("fail_memory_trap".into(), 104),
            ("exit_end".into(), 108),
        ]),
        build_command: vec![],
    };
    let fork_pool = super::host::ForkServerPool::default();
    let probe =
        super::host::run(&host, &settings, &fork_pool, &built, &json!({}), &directory, &AtomicBool::new(false), None)
            .unwrap();
    assert_eq!(probe.outcome.code(), Some(0));
    assert_eq!(probe.elapsed, 1.2);
    assert_eq!(
        serde_json::to_value(probe.paths.unwrap()).unwrap(),
        json!({"dut_path":"/node/bundle/emu","ref_path":"/node/bundle/nemu.so"})
    );
    assert_eq!(std::fs::read_to_string(directory.join("difftest.log")).unwrap(), "HIT GOOD TRAP at pc = 0x64\n");
    assert!(directory.join("native-nemu-trace.jsonl").exists());
    assert!(directory.join("scheduler-run/ended.json").exists());
    assert!(directory.join("scheduler-artifacts.tar.gz").exists());
    for name in ["case-cancel", "case-cancel-assigned"] {
        let cancelled = root.join(name);
        std::fs::create_dir(&cancelled).unwrap();
        let probe = super::host::run(
            &host,
            &settings,
            &fork_pool,
            &built,
            &json!({}),
            &cancelled,
            &AtomicBool::new(false),
            None,
        )
        .unwrap();
        assert!(probe.outcome.cancelled);
        assert!(!cancelled.join("scheduler-artifacts.tar.gz").exists());
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn fork_server_opt_in_reads_runner_config_and_env() {
    use super::{PlatformRunner, XiangShanRunner};
    use crate::isarch::fuzz::platform::{CliOverrides, PlatformConfig};
    use std::sync::Arc;

    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let flag = "ISLA_EMU_FORK_SERVER_CHILD";
    if std::env::var_os(flag).is_some() {
        let cfg = PlatformConfig::load(&path, None).unwrap().unwrap();
        let runner = XiangShanRunner::new(Arc::new(cfg), &CliOverrides::default()).unwrap();
        assert!(runner.settings.fork_server);
        assert!(!runner.supported_feedback().contains(&"verilator_cov"));
        return;
    }

    let base = PlatformConfig::load(&path, None).unwrap().unwrap();
    if std::env::var_os("ISLA_EMU_FORK_SERVER").is_none() {
        let runner = XiangShanRunner::new(Arc::new(base), &CliOverrides::default()).unwrap();
        assert!(!runner.settings.fork_server);
    }

    let mut enabled = PlatformConfig::load(&path, None).unwrap().unwrap();
    enabled.runner_config.insert("fork_server".into(), true.into());
    let runner = XiangShanRunner::new(Arc::new(enabled), &CliOverrides::default()).unwrap();
    assert!(runner.settings.fork_server);

    let mut invalid = PlatformConfig::load(&path, None).unwrap().unwrap();
    invalid.runner_config.insert("fork_server".into(), "true".into());
    assert_eq!(
        XiangShanRunner::new(Arc::new(invalid), &CliOverrides::default()).err().as_deref(),
        Some("香山 [platform.runner_config].fork_server 必须为布尔值")
    );

    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", concat!(module_path!(), "::fork_server_opt_in_reads_runner_config_and_env"), "--nocapture"])
        .env(flag, "1")
        .env("ISLA_EMU_FORK_SERVER", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn fork_request_formats_five_fields_and_validates_inputs() {
    use super::host::format_fork_request;
    let symbols = BTreeMap::from([
        ("payload_ins".into(), 0x8000_1000),
        ("good_trap_ins".into(), 0x8000_1050),
        ("exit_end".into(), 0x8000_1100),
    ]);
    let line = format_fork_request(Path::new("/tmp/case/program.elf"), Path::new("/tmp/case"), &symbols).unwrap();
    assert_eq!(line, "/tmp/case/program.elf|/tmp/case|0x80001000|0x80001050|0x800010ff\n");

    assert!(format_fork_request(Path::new("/tmp/a|b/program.elf"), Path::new("/tmp/case"), &symbols).is_err());
    assert!(format_fork_request(Path::new("/tmp/case/program.elf"), Path::new("/tmp/a\nb"), &symbols).is_err());

    let mut missing = symbols.clone();
    missing.remove("payload_ins");
    assert!(format_fork_request(Path::new("/tmp/case/program.elf"), Path::new("/tmp/case"), &missing).is_err());

    let huge = format!("/tmp/{}", "a".repeat(4100));
    assert!(format_fork_request(Path::new(&huge), Path::new("/tmp/case"), &symbols).is_err());
}

#[test]
fn fork_child_exit_parses_and_decodes_waitpid_status() {
    use super::host::{fork_exit_to_outcome, parse_fork_child_exit};

    assert_eq!(parse_fork_child_exit("FORK_READY cycles=1083 uptime_ms=1557\n").unwrap(), None);
    assert_eq!(parse_fork_child_exit("random log line\n").unwrap(), None);
    assert_eq!(parse_fork_child_exit("FORK_CHILD_EXIT pid=123 status=0").unwrap(), Some((123, 0, None)));
    assert_eq!(
        parse_fork_child_exit("FORK_CHILD_EXIT pid=123 status=0 cpu_us=4250000\n").unwrap(),
        Some((123, 0, Some(4.25)))
    );
    assert_eq!(parse_fork_child_exit("FORK_CHILD_EXIT pid=4321 status=0\n").unwrap(), Some((4321, 0, None)));
    assert_eq!(parse_fork_child_exit("FORK_CHILD_EXIT pid=4321 status=256\r\n").unwrap(), Some((4321, 256, None)));
    assert!(parse_fork_child_exit("FORK_CHILD_EXIT pid=0 status=0").is_err());
    assert!(parse_fork_child_exit("FORK_CHILD_EXIT pid=12").is_err());
    assert!(parse_fork_child_exit("FORK_CHILD_EXIT pid=12 status=0 cpu_us=bad").is_err());
    assert!(parse_fork_child_exit("FORK_CHILD_EXIT pid=12 status=0 cpu_us=1 cpu_us=2").is_err());
    assert!(parse_fork_child_exit("FORK_CHILD_EXITfoo").is_err());

    let ok = fork_exit_to_outcome(0, Some(4.25));
    assert_eq!(ok.code(), Some(0));
    assert_eq!(ok.cpu_secs, Some(4.25));
    assert_eq!(ok.evidence()["exit_code"], 0);
    assert_eq!(ok.evidence()["terminated"], false);

    let legacy_ok = fork_exit_to_outcome(0, None);
    assert_eq!(legacy_ok.code(), Some(0));
    assert_eq!(legacy_ok.cpu_secs, None);

    let exit_one = fork_exit_to_outcome(1 << 8, None);
    assert_eq!(exit_one.code(), Some(1));
    assert_eq!(exit_one.cpu_secs, None);
    assert_eq!(exit_one.evidence()["exit_code"], 1);
    assert_eq!(exit_one.evidence()["terminated"], false);

    let sigabrt = fork_exit_to_outcome(libc::SIGABRT, None);
    assert_eq!(sigabrt.code(), Some(-i64::from(libc::SIGABRT)));
    assert_eq!(sigabrt.evidence()["exit_code"], Value::Null);
    assert_eq!(sigabrt.evidence()["signal"], libc::SIGABRT);
    assert_eq!(sigabrt.evidence()["terminated"], true);

    let sigterm = fork_exit_to_outcome(libc::SIGTERM, None);
    assert_eq!(sigterm.code(), Some(-i64::from(libc::SIGTERM)));
    assert_eq!(sigterm.evidence()["signal"], libc::SIGTERM);
}

#[test]
fn fork_server_pool_reuses_resident_server_and_cleans_up_on_drop() {
    use super::{host, BuiltArtifact, HostSettings};
    use crate::isarch::fuzz::options::EmuHost;
    use std::{os::unix::fs::PermissionsExt, sync::atomic::AtomicBool};

    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("xiangshan-fork-pool-{nonce}"));
    std::fs::create_dir_all(&root).unwrap();
    let emu = root.join("emu-fork");
    let nemu = root.join("nemu.so");
    let observer = root.join("observer.so");
    let pid_file = root.join("server.pid");
    std::fs::write(&nemu, "nemu").unwrap();
    std::fs::write(&observer, "observer").unwrap();
    std::fs::write(
        &emu,
        format!(
            r#"#!/usr/bin/env python3
import os, pathlib, sys
assert os.environ.get("EMU_FORK_SERVER") == "1"
assert os.environ.get("XIANGSHAN_DIFF_SO") == {nemu:?}
assert "--diff" in sys.argv and "-C" in sys.argv
pathlib.Path({pid_file:?}).write_text(str(os.getpid()))
print("FORK_READY cycles=1083 uptime_ms=10", flush=True)
seq = 0
for line in sys.stdin:
    line = line.rstrip("\r\n")
    if not line or line == "QUIT":
        break
    seq += 1
    elf, workdir, payload_pc, exit_low, exit_high = line.split("|")
    pathlib.Path(workdir, "difftest.log").write_text(
        f"server_pid={{os.getpid()}} seq={{seq}} elf={{elf}} payload={{payload_pc}} exit={{exit_low}}..{{exit_high}}\n"
    )
    print(f"FORK_CHILD_EXIT pid={{9000 + seq}} status=0", flush=True)
"#,
            nemu = nemu.display().to_string(),
            pid_file = pid_file.display().to_string(),
        ),
    )
    .unwrap();
    std::fs::set_permissions(&emu, std::fs::Permissions::from_mode(0o700)).unwrap();

    let settings = HostSettings { observer, max_cycles: 25_000, timeout: 30, fork_server: true };
    let files = json!({"emu": emu, "nemu": nemu});
    let pool = host::ForkServerPool::default();
    let stop = AtomicBool::new(false);

    for idx in 1..=2 {
        let dir = root.join(format!("case-{idx}"));
        std::fs::create_dir(&dir).unwrap();
        let elf = dir.join("program.elf");
        std::fs::write(&elf, format!("elf-{idx}")).unwrap();
        let built = BuiltArtifact {
            elf,
            elf_sha256: String::new(),
            symbols: BTreeMap::from([
                ("payload_ins".into(), 0x8000_1000),
                ("good_trap_ins".into(), 0x8000_1050),
                ("exit_end".into(), 0x8000_1100),
            ]),
            build_command: vec![],
        };
        let probe = host::run(&EmuHost::Local, &settings, &pool, &built, &files, &dir, &stop, None).unwrap();
        assert_eq!(probe.outcome.code(), Some(0));
        let log = std::fs::read_to_string(dir.join("difftest.log")).unwrap();
        assert!(log.contains(&format!("seq={idx}")), "{log}");
        assert!(log.contains("payload=0x80001000 exit=0x80001050..0x800010ff"), "{log}");
    }

    let server_pid: i32 = std::fs::read_to_string(&pid_file).unwrap().trim().parse().unwrap();
    let log1 = std::fs::read_to_string(root.join("case-1/difftest.log")).unwrap();
    let log2 = std::fs::read_to_string(root.join("case-2/difftest.log")).unwrap();
    assert!(log1.contains(&format!("server_pid={server_pid}")), "{log1}");
    assert!(log2.contains(&format!("server_pid={server_pid}")), "{log2}");

    drop(pool);
    // Drop 已通过 kill(-pid, SIGKILL) + waitpid 回收驻留进程。
    let alive = unsafe { libc::kill(server_pid, 0) } == 0;
    assert!(!alive, "ForkServerPool Drop 后驻留进程 {server_pid} 必须已退出");
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn fullpma_config_loads_real_xiangshan_pma_and_pmp_without_low_forbidden() {
    use super::XiangShanRunner;
    use crate::isarch::{
        fuzz::platform::{CliOverrides, PlatformConfig},
        isa::riscv::{EntryMode, RiscvIsa},
    };
    use std::sync::Arc;

    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan_fullpma.toml");
    let config = PlatformConfig::load(&path, None).unwrap().unwrap();
    let replay = RiscvIsa::<64>::replay_config(&config.architecture, &config.harness).unwrap();

    let pmp = replay.pmp.as_ref().expect("香山全 PMA 配置必须启用 PMP");
    assert_eq!(pmp.entries, 64);
    assert_eq!(pmp.usable_entries, 32);
    assert_eq!(pmp.grain, 10);
    assert_eq!(pmp.address_bits, 46);
    assert_eq!(replay.harness.leaf_ppn_bits, Some(36));
    assert_eq!(replay.mstatus_clear_mask, 0x0000_0400_0100_0000);

    let paging = replay.paging.as_ref().expect("香山全 PMA 配置必须启用分页参数");
    assert!(paging.sv48);
    assert_eq!(paging.asid_bits, 16);

    // 保留香山完整九段 PMA 地图，禁止把 [0x0, 0x80000000) 整体标成单段 forbidden。
    assert_eq!(replay.regions.len(), 9);
    assert!(!replay.regions.iter().any(|region| region.forbidden));
    assert!(!replay.regions.iter().any(|region| region.base == 0 && region.size == 0x8000_0000));
    let dram = replay
        .regions
        .iter()
        .find(|region| region.base == 0x8000_0000)
        .expect("香山全 PMA 配置必须包含 0x80000000 DRAM 段");
    assert_eq!(dram.size, 0x0000_07ff_8000_0000);
    assert!(dram.is_ram());

    let sym_regs = &config.architecture["symbolic_registers"];
    assert_eq!(sym_regs["mstatus"]["pin_mask"].as_str(), Some("0x7fffffffff818055"));
    assert_eq!(sym_regs["mstatus"]["pin_value"].as_str(), Some("0x0000000a00000000"));
    assert_eq!(sym_regs["mstatus"]["derive_bit"]["bit"].as_integer(), Some(63));
    assert_eq!(
        sym_regs["mstatus"]["derive_bit"]["groups"],
        toml::Value::Array(vec![
            toml::Value::Array(vec![toml::Value::Integer(14), toml::Value::Integer(13)]),
            toml::Value::Array(vec![toml::Value::Integer(10), toml::Value::Integer(9)]),
        ])
    );
    assert_eq!(sym_regs["menvcfg"]["pin_mask"].as_str(), Some("0x3fffffffffffff0f"));
    assert_eq!(sym_regs["menvcfg"]["pin_value"].as_str(), Some("0x0000000000000000"));
    assert_eq!(sym_regs["senvcfg"]["pin_mask"].as_str(), Some("0xffffffffffffff0f"));
    assert_eq!(sym_regs["senvcfg"]["pin_value"].as_str(), Some("0x0000000000000000"));
    assert_eq!(sym_regs["mseccfg"]["pin_mask"].as_str(), Some("0xffffffffffffffff"));
    assert_eq!(sym_regs["mseccfg"]["pin_value"].as_str(), Some("0x0000000000000000"));

    let extra = config.architecture["constraints"]["initial_extra"].as_array().unwrap();
    for rule in extra {
        isla_lib::smt_parser::ExpParser::new().parse(rule.as_str().unwrap()).unwrap();
    }
    assert!(extra.contains(&toml::Value::String("not (= ((_ extract 5 4) menvcfg.bits) #b10)".into())));
    assert!(extra.contains(&toml::Value::String("not (= ((_ extract 5 4) senvcfg.bits) #b10)".into())));

    let runner = XiangShanRunner::new(Arc::new(config), &CliOverrides::default()).unwrap();
    assert_eq!(runner.entry_mode, EntryMode::Mret);
}

#[test]
fn chained_suffix_sync_trap_and_abort_match_chain_instruction_boundaries() {
    use crate::isarch::{
        fuzz::platform::observation::ObservedSideOutcome,
        isa::{ExpectedOutcome, Privilege},
    };

    let symbols = BTreeMap::from([
        ("payload_ins".into(), 0x8000_1000u64),
        ("after_test".into(), 0x8000_1008u64),
        ("capture_retired".into(), 0x8000_1010u64),
        ("trap_handler".into(), 0x8000_1020u64),
        ("good_trap_ins".into(), 0x8000_1200u64),
    ]);
    // 2 步链：[addi x1, x1, 1 @ 0x80001000, ld x2, 0(x1) @ 0x80001004]，后缀指令在 0x80001004 触发 SyncTrap(cause=13)。
    let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0010_8093u32.to_le_bytes());
    case.chained_suffix = vec![0x0000_b103u32.to_le_bytes().to_vec()];
    case.expected = ExpectedOutcome::SyncTrap {
        cause: 13,
        tval: Some(0x1000),
        source_privilege: Privilege::Supervisor,
        partial_checks: Default::default(),
    };

    let classified_good = json!({"trap_symbol": "good_trap_ins", "trap_pc": 0x8000_1200u64});
    let trace_start = json!({"event": "start", "pc": 0x8000_1000u64, "guided_exec": false});
    let trace_step_suffix = json!({
        "event": "step",
        "pc": 0x8000_1200u64,
        "mcause": 13,
        "mepc": 0x8000_1004u64,
        "mtval": 0x1000u64,
        "outcome": 141,
        "mstatus": 0x800u64,
    });
    let log_suffix_trap = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x800011e0 mcause=13 mtval=0x1000 mepc=0x80001004 x2=0x0 outcome=141 mstatus=0x800\n";
    let (dut, reference) = observe::sides(
        "香山",
        "NEMU",
        &symbols,
        &case,
        &classified_good,
        &[trace_start.clone(), trace_step_suffix.clone()],
        log_suffix_trap,
    );
    let expected_outcome = ObservedSideOutcome::SyncTrap {
        cause: 13,
        tval: Some(0x1000),
        trap_priv: Some(Privilege::Machine),
        source_priv: Some(Privilege::Supervisor),
    };
    assert_eq!(dut.outcome, expected_outcome);
    assert_eq!(reference.outcome, expected_outcome);
    assert_eq!(observe::status(&dut, &reference), super::RunStatus::Completed);

    // ExpectedOutcome::SyncTrap 时若 mepc 落在首条指令 0x80001000（而非末条后缀指令 0x80001004），绝不能误判为已观测合法载荷结局。
    let log_wrong_step = log_suffix_trap.replace("mepc=0x80001004", "mepc=0x80001000");
    let (dut_wrong, ref_ok) = observe::sides(
        "香山",
        "NEMU",
        &symbols,
        &case,
        &classified_good,
        &[trace_start.clone(), trace_step_suffix.clone()],
        &log_wrong_step,
    );
    assert!(!dut_wrong.outcome.observed());
    assert_eq!(observe::status(&dut_wrong, &ref_ok), super::RunStatus::InfraError("缺少载荷结局证据".into()));

    // 2 步链后缀指令在 0x80001004 触发真 dut!=ref ABORT（DUT cause=5 vs NEMU cause=13）：必须匹配后缀 (insn_pc, insn_bytes)。
    let classified_abort = json!({"abort": true});
    let abort_log = "[31] exception pc 0000000080001004 inst 0000b103 cause 0000000000000005 <--\nECFG3_NATIVE child_status=0\nmcause different at pc = 0x80000000, right = 0x7, wrong = 0x5\nCore 0: ABORT at pc = 0x80000000\n";
    let (dut_abort, ref_abort) = observe::sides(
        "香山",
        "NEMU",
        &symbols,
        &case,
        &classified_abort,
        &[trace_start.clone(), trace_step_suffix.clone()],
        abort_log,
    );
    assert_eq!(
        dut_abort.outcome,
        ObservedSideOutcome::SyncTrap { cause: 5, tval: None, trap_priv: Some(Privilege::Machine), source_priv: None }
    );
    assert_eq!(dut_abort.evidence["exception_pc"], json!(0x8000_1004u64));
    assert_eq!(ref_abort.outcome, expected_outcome);
    assert_eq!(observe::status(&dut_abort, &ref_abort), super::RunStatus::Completed);

    // 后缀 PC 但机器码写成首条指令（00108093）或非指令边界 PC（80001002）均必须拒绝观测。
    for bad_log in [
        abort_log.replace("inst 0000b103", "inst 00108093"),
        abort_log.replace("pc 0000000080001004", "pc 0000000080001002"),
    ] {
        let (dut_bad, ref_ok) = observe::sides(
            "香山",
            "NEMU",
            &symbols,
            &case,
            &classified_abort,
            &[trace_start.clone(), trace_step_suffix.clone()],
            &bad_log,
        );
        assert!(!dut_bad.outcome.observed());
        assert_eq!(observe::status(&dut_bad, &ref_ok), super::RunStatus::InfraError("缺少载荷结局证据".into()));
    }
}

#[test]
fn xiangshan_configs_default_cbo_flush_initial_memory_disabled() {
    use crate::isarch::{fuzz::platform::PlatformConfig, isa::riscv::Riscv64Isa};

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["configs/riscv64_xiangshan.toml", "configs/riscv64_xiangshan_fullpma.toml"] {
        let config = PlatformConfig::load(&root.join(rel), None).unwrap().unwrap();
        let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
        assert!(!replay.harness.cbo_flush_initial_memory, "{rel} 默认应关闭 cbo_flush_initial_memory");
    }
}
