use super::classify::classify_log;
use super::observe::{finish_result, MismatchRules, MismatchTable};
use super::*;
use crate::isarch::fuzz::testcase::{self, EntryMode, Platform};
use std::collections::BTreeMap;
use std::path::Path;

impl DifftestExecutor {
    pub(in crate::isarch::fuzz) fn stub_batch(
        count: usize,
        run: impl Fn(usize, Sample) -> ExecutionResult + Send + 'static,
    ) -> Self {
        let (input, submitted) = crossbeam::channel::bounded(count);
        let (completed, output) = crossbeam::channel::unbounded();
        let worker = std::thread::spawn(move || {
            let batch = submitted.iter().take(count).collect::<Vec<_>>();
            assert_eq!(batch.len(), count);
            for (index, sample) in batch.into_iter().rev() {
                completed.send((index, Ok(run(index, sample)))).unwrap();
            }
        });
        let mut subreaper = 0;
        assert_eq!(unsafe { libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper) }, 0);
        Self {
            input: Some(input),
            output,
            pending: 0,
            stop: Arc::new(AtomicBool::new(false)),
            workers: vec![worker],
            cancellation: CampaignCancellation::new(),
            subreaper,
        }
    }
}

fn legacy_sample(fixture: &Value) -> Sample {
    serde_json::from_value(fixture["sample"].clone()).unwrap()
}

#[test]
fn python_legacy_rule_results_gain_current_mismatch_categories() {
    for (known_rule, category, policy) in [
        ("xs_leaf_ppn_af_over_permission_pf", "known_bug", Some("filter")),
        (super::FAULT_PRIORITY_RULE, "allowed_mismatch", None),
    ] {
        let mut result = json!({"mismatch":{"filtered":true,"known_rule":known_rule}});
        super::normalize_legacy_python_mismatch(&mut result);
        assert_eq!(result["mismatch"]["category"], category);
        assert_eq!(result["mismatch"]["policy"].as_str(), policy);
    }
    let mut agree = json!({"agree":true});
    super::normalize_legacy_python_mismatch(&mut agree);
    assert_eq!(agree, json!({"agree":true}));
}

#[test]
fn historical_classification_and_three_way_match_frozen_results() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    assert_eq!(manifest.len(), 256, "冻结历史差分夹具总数");
    let mut failures = Vec::new();
    let mut known = 0;
    for row in &manifest {
        let mut fixture: Value =
            serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
        normalize_legacy_observation(&mut fixture);
        let expected = &fixture["result"];
        let symbols: BTreeMap<String, u64> = serde_json::from_value(fixture["symbols"].clone()).unwrap();
        let log =
            Command::new("gzip").arg("-dc").arg(root.join(fixture["log_file"].as_str().unwrap())).output().unwrap();
        assert!(log.status.success());
        let log = String::from_utf8(log.stdout).unwrap();
        let log = log.as_str();
        let classified = classify_log(
            log,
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
            if classified[key] != expected[key] {
                failures.push(format!("{} 分类 {key}: {:?} != {:?}", row["source"], classified[key], expected[key]));
            }
        }
        let sample = legacy_sample(&fixture);
        let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
        let generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
        let trace: Vec<Value> = serde_json::from_value(fixture["trace"].clone()).unwrap();
        let actual = finish_result(
            &sample,
            &generated,
            &platform,
            &symbols,
            classified,
            &trace,
            log,
            "历史样本",
            None,
            None,
            crate::isarch::fuzz::KnownBugPolicy::Filter,
        );
        for key in ["bucket", "agree", "isla_cause", "dut_cause", "ref_cause", "isla_consistent_side"] {
            if actual[key] != expected[key] {
                failures.push(format!("{} 三方 {key}: {:?} != {:?}", row["source"], actual[key], expected[key]));
            }
        }
        let mut mismatch = actual["mismatch"].clone();
        mismatch.as_object_mut().unwrap().remove("root_cause_key");
        mismatch.as_object_mut().unwrap().remove("category");
        mismatch.as_object_mut().unwrap().remove("policy");
        mismatch.as_object_mut().unwrap().remove("rule_id");
        if mismatch != expected["mismatch"] {
            failures.push(format!("{} 三方 mismatch: {:?} != {:?}", row["source"], mismatch, expected["mismatch"]));
        }
        known += usize::from(expected["mismatch"]["known_rule"] == "xs_leaf_ppn_af_over_permission_pf");
    }
    assert_eq!(known, 55, "R-XS-001 历史夹具数");
    assert!(failures.is_empty(), "{} 处不一致：\n{}", failures.len(), failures.join("\n"));
    println!("历史金标准：{} 份一致，R-XS-001 {} 份", manifest.len(), known);
}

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
fn mismatch_table_counts_exact_inputs_and_keeps_representatives() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    let row = manifest.iter().find(|r| r["rule"].is_string()).unwrap();
    let mut fixture: Value =
        serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let rules =
        MismatchRules::new(&[], &super::observe::known_bug_rules(), crate::isarch::fuzz::KnownBugPolicy::Filter);
    let mut table = MismatchTable::new(&rules);
    let observation = &fixture["result"];
    assert_eq!(
        table.record(&sample, &generated, &platform, observation, "第一份")["known_rule"],
        "xs_leaf_ppn_af_over_permission_pf"
    );
    table.record(&sample, &generated, &platform, observation, "第二份");
    let summary = table.summary();
    assert_eq!(summary["mismatch_samples"], 2);
    assert_eq!(summary["filtered_samples"], 2);
    assert_eq!(summary["groups"][0]["representative"], "第一份");
    let exact = json!({"key": fixture["result"]["mismatch"]["group_key"], "reason": "精确历史输入"});
    let exact_rules = MismatchRules::new(&[], &[exact], crate::isarch::fuzz::KnownBugPolicy::Filter);
    let mut exact_table = MismatchTable::new(&exact_rules);
    assert_eq!(exact_table.record(&sample, &generated, &platform, observation, "第三份")["filtered"], true);
    let mut changed = fixture["result"].clone();
    changed["dut_cause"] = json!(13);
    assert_eq!(table.record(&sample, &generated, &platform, &changed, "不同 cause")["filtered"], false);
}

#[test]
fn external_exact_key_is_filtered_without_a_rule_id() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let mut fixture: Value = serde_json::from_reader(std::fs::File::open(root.join("000.json")).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/external-known-mismatches.json");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    super::super::io::write_json(
        &path,
        &json!([{
            "key": super::observe::mismatch_key(&sample, &generated, &fixture["result"]),
            "reason": "外部精确已知输入"
        }]),
    );
    let known = super::observe::mismatch_entries(vec![], Some(&path), "已知硬件缺陷");
    let rules = MismatchRules::new(&[], &known, crate::isarch::fuzz::KnownBugPolicy::Filter);
    let mut table = MismatchTable::new(&rules);
    let mismatch = table.record(&sample, &generated, &platform, &fixture["result"], "外部");
    assert_eq!(mismatch["filtered"], true);
    assert_eq!(mismatch["known_rule"], Value::Null);
    assert_eq!(mismatch["rule_id"], Value::Null);
}

#[test]
fn exact_key_keeps_rule_id_and_counts_matches() {
    let mut fixture: Value =
        serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/008.json")).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let observation = &fixture["result"];
    let exact = json!({"key":observation["mismatch"]["group_key"],"reason":"精确历史输入","rule_id":"R-EXACT-001"});
    let rules = MismatchRules::new(&[], &[exact], crate::isarch::fuzz::KnownBugPolicy::Filter);
    let mut table = MismatchTable::new(&rules);
    for sample_ref in ["第一份", "第二份"] {
        let mismatch = table.record(&sample, &generated, &platform, observation, sample_ref);
        assert_eq!(mismatch["category"], "known_bug");
        assert_eq!(mismatch["rule_id"], "R-EXACT-001");
    }
    let summary = table.summary();
    assert_eq!(summary["known_bug_entries"], 1);
    assert_eq!(summary["mismatch_samples"], 2);
    assert_eq!(summary["filtered_samples"], 2);
}

#[test]
fn external_exact_key_accepts_bare_or_machine_mode_empty_ptes() {
    let key = json!({
        "ptes": [],
        "instruction": "0x00002003",
        "effective_address": "0x0000000080001000",
        "dut_cause": 5,
        "ref_cause": 5,
        "isla_consistent_side": "both"
    });
    let rules = MismatchRules::new(
        &[],
        &[json!({"key":key,"reason":"Bare/M 态精确规则"})],
        crate::isarch::fuzz::KnownBugPolicy::Filter,
    );
    let table = MismatchTable::new(&rules);
    assert_eq!(table.summary()["known_bug_entries"], 1);
}

#[test]
fn empty_pte_exact_key_uses_instruction_effective_address() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let mut fixture: Value = serde_json::from_reader(std::fs::File::open(root.join("000.json")).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let mut generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    generated.riscv_mut().pte_addresses.clear();
    let observation = json!({"dut_cause":5,"ref_cause":5,"isla_consistent_side":"both"});
    let key = super::observe::mismatch_key(&sample, &generated, &observation);
    let rules = MismatchRules::new(
        &[],
        &[json!({"key":key,"reason":"按有效地址匹配的空 PTE 精确规则"})],
        crate::isarch::fuzz::KnownBugPolicy::Filter,
    );
    let mut table = MismatchTable::new(&rules);

    let mut changed_sample = sample.clone();
    changed_sample
        .pre_registers
        .insert("x1".into(), json!({"bits":"0000000000000000000000001000000000000000000000000000000000000000"}));
    let changed = super::observe::mismatch_key(&changed_sample, &generated, &observation);

    assert_ne!(key["effective_address"], changed["effective_address"]);
    assert_eq!(table.record(&sample, &generated, &platform, &observation, "原有效地址")["filtered"], true);
    assert_eq!(table.record(&changed_sample, &generated, &platform, &observation, "另一有效地址")["filtered"], false);
}

#[test]
fn split_mismatch_tables_apply_allowed_and_known_bug_policies() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    let row = manifest.iter().find(|row| row["rule"].is_string()).unwrap();
    let mut fixture: Value =
        serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let key = super::observe::mismatch_key(&sample, &generated, &fixture["result"]);
    let allowed = vec![json!({"key":key,"reason":"规范允许的历史差异","issue":"RISC-V 规范"})];
    for policy in [
        crate::isarch::fuzz::KnownBugPolicy::Filter,
        crate::isarch::fuzz::KnownBugPolicy::Guide,
        crate::isarch::fuzz::KnownBugPolicy::Seed,
    ] {
        let rules = MismatchRules::new(&allowed, &super::observe::known_bug_rules(), policy);
        let mut table = MismatchTable::new(&rules);
        let mismatch = table.record(&sample, &generated, &platform, &fixture["result"], "允许");
        assert_eq!(mismatch["category"], "allowed_mismatch");
        assert_eq!(mismatch["filtered"], true);
        assert!(mismatch["policy"].is_null());
    }
    for (policy, label, filtered) in [
        (crate::isarch::fuzz::KnownBugPolicy::Filter, "filter", true),
        (crate::isarch::fuzz::KnownBugPolicy::Guide, "guide", false),
        (crate::isarch::fuzz::KnownBugPolicy::Seed, "seed", false),
    ] {
        let rules = MismatchRules::new(&[], &super::observe::known_bug_rules(), policy);
        let mut table = MismatchTable::new(&rules);
        let mismatch = table.record(&sample, &generated, &platform, &fixture["result"], label);
        assert_eq!(mismatch["category"], "known_bug");
        assert_eq!(mismatch["policy"], label);
        assert_eq!(mismatch["filtered"], filtered);
    }
}

#[test]
fn cancellation_results_match_historical_worker_failures() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures/failures.json");
    let failures: Vec<Value> = serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    assert_eq!(failures.len(), 8, "冻结历史取消结果总数");
    for mut row in failures {
        normalize_legacy_observation(&mut row);
        let expected = &row["result"];
        let mut actual = super::failure_result(
            expected["sample_id"].as_u64().unwrap(),
            expected["bucket"].as_str().unwrap(),
            expected["reason"].as_str().unwrap().into(),
        );
        actual["mismatch"].as_object_mut().unwrap().remove("category");
        assert_eq!(actual, *expected);
    }
}

#[test]
#[should_panic(expected = "平台锁缺少版本")]
fn native_profile_verification_fails_when_executor_is_created() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("output/fuzz-unit/invalid-profile-{nonce}"));
    std::fs::create_dir_all(&root).unwrap();
    let profile = root.join("profile.json");
    let lock = root.join("profile.lock.json");
    let files = root.join("files.json");
    io::write_json(&profile, &json!({}));
    io::write_json(&lock, &json!({}));
    io::write_json(&files, &json!({}));

    let config = Config {
        backend: crate::isarch::fuzz::options::DifftestBackend::Rust,
        host: crate::isarch::fuzz::options::EmuHost::Local,
        testcase: crate::isarch::fuzz::TestcaseOptions::default(),
        max_cycles: Some(100_000),
        worker: root.join("unused"),
        profile,
        lock,
        files,
        observer: root.join("unused-observer"),
        allowed_mismatches: None,
        known_bugs: None,
        known_bug_policy: crate::isarch::fuzz::KnownBugPolicy::Filter,
        output: root.join("output"),
        workers: 1,
        timeout: Some(5),
    };

    let _executor = DifftestExecutor::new(config, FeedbackSelection::None);
}

#[test]
fn native_result_keeps_both_log_streams_and_process_evidence() {
    let signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
    use std::os::unix::fs::PermissionsExt;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut fixture: Value =
        serde_json::from_reader(std::fs::File::open(root.join("tests/difftest_fixtures/000.json")).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let directory = root.join(format!("output/fuzz-unit/native-result-{nonce}"));
    std::fs::create_dir_all(&directory).unwrap();
    let profile = directory.join("profile.json");
    let lock = directory.join("profile.lock.json");
    let files = directory.join("files.json");
    let emu = directory.join("emu");
    let nemu = directory.join("nemu.so");
    let observer = directory.join("native-observer.so");
    io::write_json(&profile, &fixture["profile"]);
    let mut generation = serde_json::Map::new();
    for name in ["regions", "harness", "isa", "csr_init", "ir", "isla"] {
        generation.insert(name.into(), fixture["profile"][name].clone());
    }
    use sha2::{Digest, Sha256};
    let digest = |value: &Value| {
        let mut hash = Sha256::new();
        hash.input(io::canonical_json(value).as_bytes());
        format!("{:x}", hash.result())
    };
    io::write_json(
        &lock,
        &json!({"schema_version":1,"platform_gen_sha256":digest(&json!(generation)),"platform_env_sha256":digest(&fixture["profile"]["env"])}),
    );
    let emu_link = directory.join("emu-link");
    let nemu_link = directory.join("nemu-link");
    std::os::unix::fs::symlink(&emu, &emu_link).unwrap();
    std::os::unix::fs::symlink(&nemu, &nemu_link).unwrap();
    io::write_json(&files, &json!({"emu":emu_link,"nemu":nemu_link}));
    std::fs::write(
        &emu,
        "#!/bin/sh\nprintf '标准输出\\n'\nprintf '标准错误\\n' >&2\n\
         case $PWD in\n\
         *000000) exit 7;;\n\
         *000001) kill -TERM $$;;\n\
         *000002) printf 'ECFG3_NATIVE child_status=1536\\n' >&2;;\n\
         esac\nprintf 'ABORT\\n' >&2\nexit 1\n",
    )
    .unwrap();
    std::fs::set_permissions(&emu, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::write(&nemu, "测试 NEMU").unwrap();
    std::fs::write(&observer, "测试观察器").unwrap();
    let config = Config {
        backend: crate::isarch::fuzz::options::DifftestBackend::Rust,
        host: crate::isarch::fuzz::options::EmuHost::Local,
        testcase: crate::isarch::fuzz::TestcaseOptions::default(),
        max_cycles: Some(100_000),
        worker: directory.join("unused"),
        profile,
        lock,
        files,
        observer,
        allowed_mismatches: None,
        known_bugs: None,
        known_bug_policy: crate::isarch::fuzz::KnownBugPolicy::Filter,
        output: directory.clone(),
        workers: 1,
        timeout: Some(5),
    };
    let cached = super::native::load_cached_profile(&config, &config.host);
    let mut changed_profile = fixture["profile"].clone();
    changed_profile["pmp"] = json!({"entries": 8, "address_bits": 46, "grain": 10});
    io::write_json(&config.profile, &changed_profile);
    assert_eq!(super::native::load_cached_profile(&config, &config.host).lock_schema_version, 1);
    io::write_json(&config.profile, &json!({}));
    io::write_json(&config.lock, &json!({}));
    io::write_json(&config.files, &json!({}));
    for (index, code, signal, terminated) in [(0, json!(7), Value::Null, false), (1, Value::Null, json!(15), true)] {
        let result = super::native::run(&config, &config.host, &cached, index, &sample, &AtomicBool::new(false));
        assert_eq!(result["bucket"], "other-failure", "{result}");
        let observed = super::super::report::difftest_observation(&result);
        assert_eq!(observed["exit_code"], code);
        assert_eq!(observed["signal"], signal);
        assert_eq!(observed["terminated"], terminated);
        assert_eq!(observed["log_complete"], true);
        assert_eq!(observed["dut_path"], json!(emu));
        assert_eq!(observed["ref_path"], json!(nemu));
        assert_eq!(result["command"][2], json!(directory.join(format!("input-{index:06}/program.elf"))));
        assert_eq!(
            std::fs::read_to_string(directory.join(format!("input-{index:06}/difftest.log"))).unwrap(),
            "标准输出\n标准错误\n"
        );
    }
    for (index, status, symbol) in [(2, json!(1536), "native_nonzero_exit"), (3, Value::Null, "native_missing")] {
        let result = super::native::run(&config, &config.host, &cached, index, &sample, &AtomicBool::new(false));
        let observed = super::super::report::difftest_observation(&result);
        assert_eq!(observed["bucket"], "dut!=ref", "{result}");
        assert_eq!(observed["isla_consistent_side"], "unobserved");
        assert_eq!(observed["native_child_status"], status);
        assert_eq!(observed["native_exit_symbol"], symbol);
        assert_eq!(observed["native_guided_exec"], false);
        assert_eq!(observed["native_result"], Value::Null);
        assert_eq!(observed["ref_cause"], Value::Null);
        assert_eq!(observed["dut_result_observed"], false);
    }
    drop(signal_lock);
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
    std::fs::write(&script, include_str!("../platform/runners/launch_emu.py")).unwrap();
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
fn canonical_json_sorts_nested_keys_independent_of_insertion_order() {
    let value: Value = serde_json::from_str(r#"{"z":{"y":1,"a":2},"a":[{"c":true,"b":null}]}"#).unwrap();
    assert_eq!(io::canonical_json(&value), r#"{"a":[{"b":null,"c":true}],"z":{"a":2,"y":1}}"#);
}

#[test]
fn known_rule_does_not_filter_structural_or_successful_leaf_cases() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    let row = manifest.iter().find(|r| r["rule"].is_string()).unwrap();
    let mut fixture: Value =
        serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    for mutation in ["invalid", "reserved", "no_overflow", "permission_success"] {
        let mut generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
        let address = *generated.riscv().pte_addresses.last().unwrap();
        let word = generated.memory_writes.iter_mut().find(|word| word.address == address).unwrap();
        match mutation {
            "invalid" => word.value &= !1,
            "reserved" => word.value |= 1 << 54,
            "no_overflow" => word.value &= !(0xff << 46),
            "permission_success" => {
                word.value = (word.value & !0xff)
                    | 0xc7
                    | if sample.pre_registers["cur_privilege"]["enum"] == "User" { 0x10 } else { 0 }
            }
            _ => unreachable!(),
        }
        let rules =
            MismatchRules::new(&[], &super::observe::known_bug_rules(), crate::isarch::fuzz::KnownBugPolicy::Filter);
        let mut table = MismatchTable::new(&rules);
        assert_eq!(
            table.record(&sample, &generated, &platform, &fixture["result"], mutation)["filtered"],
            false,
            "{mutation}"
        );
    }
}

#[test]
fn known_rule_finds_the_second_cross_page_leaf() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures");
    let manifest: Vec<Value> =
        serde_json::from_reader(std::fs::File::open(root.join("manifest.json")).unwrap()).unwrap();
    let row = manifest.iter().find(|row| row["rule"].is_string()).unwrap();
    let mut fixture: Value =
        serde_json::from_reader(std::fs::File::open(root.join(row["name"].as_str().unwrap())).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let mut generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let tail = generated.riscv().pte_addresses.len() - 1;
    let first_leaf = 0x8010_1ff8;
    generated.riscv_mut().pte_addresses.insert(tail, first_leaf);
    generated.riscv_mut().pte_levels.insert(tail, 0);
    generated.memory_writes.push(testcase::Word {
        address: first_leaf,
        value: crate::isarch::target::RiscvPte::new(0x80200, 0x53).bits,
        expected_value: crate::isarch::target::RiscvPte::new(0x80200, 0x53).bits,
    });
    let rules =
        MismatchRules::new(&[], &super::observe::known_bug_rules(), crate::isarch::fuzz::KnownBugPolicy::Filter);
    let mut table = MismatchTable::new(&rules);
    let mismatch = table.record(&sample, &generated, &platform, &fixture["result"], "跨页尾叶");
    assert_eq!(mismatch["known_rule"], "xs_leaf_ppn_af_over_permission_pf");
    assert_eq!(mismatch["filtered"], true);
}

#[test]
fn observer_separates_guided_dut_cause_from_independent_nemu() {
    let symbols =
        BTreeMap::from([("payload_ins".into(), 80), ("good_trap_ins".into(), 100), ("fail_cause_trap".into(), 104)]);
    let mut trace =
        vec![json!({"event":"start","pc":80,"guided_exec":false}), json!({"event":"step","pc":100,"mcause":13})];
    let good = json!({"agree":true,"bucket":"agree","abort":false});
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x80 mcause=13\n";
    assert_eq!(super::observe::observe_run(&symbols, 13, &good, &trace, log)["isla_consistent_side"], "both");
    assert_eq!(
        super::observe::observe_run_with_isla_cause(&symbols, None, &good, &trace, log)["isla_consistent_side"],
        "both"
    );
    trace[1]["pc"] = json!(104);
    trace[1]["mcause"] = json!(5);
    let observation = super::observe::observe_run(&symbols, 13, &good, &trace, log);
    assert_eq!(observation["isla_consistent_side"], "dut");
    assert_eq!(observation["ref_cause"], 5);
    let bad = json!({"agree":false,"bucket":"dut!=expected","abort":false});
    assert_eq!(super::observe::observe_run(&symbols, 13, &bad, &trace, log)["isla_consistent_side"], "neither");
    trace[1]["pc"] = json!(100);
    trace[1]["mcause"] = json!(13);
    assert_eq!(super::observe::observe_run(&symbols, 13, &bad, &trace, log)["isla_consistent_side"], "ref");
    let aborted = json!({"agree":false,"bucket":"dut!=ref","abort":true});
    assert_eq!(super::observe::observe_run(&symbols, 13, &aborted, &trace, log)["isla_consistent_side"], "unobserved");
    let guided="ECFG3_NATIVE child_status=0\nmcause different at pc = 0x80, right = 0xd, wrong = 0x7\nECFG3_GUIDE force=1 cause=5\n";
    let observation = super::observe::observe_run(&symbols, 13, &aborted, &trace, guided);
    assert_eq!(observation["dut_cause"], 5);
    assert_eq!(observation["ref_cause"], 13);
    assert_eq!(observation["isla_consistent_side"], "ref");
    let mut guided_trace = trace.clone();
    guided_trace[0]["guided_exec"] = json!(true);
    assert!(std::panic::catch_unwind(|| super::observe::observe_run(&symbols, 13, &good, &guided_trace, log)).is_err());
    let observation = super::observe::observe_run(&symbols, 13, &good, &trace, "ECFG3_NATIVE child_status=256");
    assert_eq!(observation["isla_consistent_side"], "unobserved");
    assert_eq!(observation["native_child_status"], 256);
    assert_eq!(observation["native_exit_symbol"], "native_nonzero_exit");
    assert_eq!(observation["ref_cause"], Value::Null);
}

#[test]
fn observer_records_native_step_limit_exit() {
    let symbols = BTreeMap::from([("payload_ins".into(), 80), ("good_trap_ins".into(), 100)]);
    let last = json!({"event":"step","step":1999,"pc":0,"mcause":1});
    let trace = [json!({"event":"start","pc":80,"guided_exec":false}), last.clone()];
    let aborted = json!({"agree":false,"bucket":"dut!=ref","abort":true});
    let log = "ECFG3_NATIVE child_status=1536\nECFG3_GUIDE force=1 cause=7\n";
    assert_eq!(
        super::observe::observe_run(&symbols, 0, &aborted, &trace, log),
        json!({"dut_cause":7,"ref_cause":null,"isla_consistent_side":"unobserved",
            "native_child_status":1536,"native_exit_symbol":"native_nonzero_exit",
            "native_guided_exec":false,"native_result":last,"dut_result_observed":false})
    );
}

#[test]
fn observer_records_missing_native_status_without_trace() {
    let symbols = BTreeMap::from([("payload_ins".into(), 80), ("good_trap_ins".into(), 100)]);
    let good = json!({"agree":true,"bucket":"agree","abort":false});
    let log = "ECFG3_REF pc=0x80 mcause=13\n";
    assert_eq!(
        super::observe::observe_run(&symbols, 13, &good, &[], log),
        json!({"dut_cause":13,"ref_cause":null,"isla_consistent_side":"unobserved",
            "native_child_status":null,"native_exit_symbol":"native_missing",
            "native_guided_exec":false,"native_result":null,"dut_result_observed":true})
    );
}

#[test]
fn observer_records_unregistered_native_exit() {
    let symbols = BTreeMap::from([("payload_ins".into(), 80), ("good_trap_ins".into(), 100)]);
    let good = json!({"agree":true,"bucket":"agree","abort":false});
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x80 mcause=13\n";
    for pc in [0, 80] {
        let last = json!({"event":"step","pc":pc,"mcause":1});
        let trace = [json!({"event":"start","pc":80,"guided_exec":false}), last.clone()];
        assert_eq!(
            super::observe::observe_run(&symbols, 13, &good, &trace, log),
            json!({"dut_cause":13,"ref_cause":null,"isla_consistent_side":"unobserved",
                "native_child_status":0,"native_exit_symbol":"native_unregistered_exit",
                "native_guided_exec":false,"native_result":last,"dut_result_observed":true})
        );
    }
}

#[test]
fn fault_priority_requires_a_misaligned_payload_and_matching_trap_pc() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/difftest_fixtures/000.json");
    let mut fixture: Value = serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
    normalize_legacy_observation(&mut fixture);
    let mut sample = legacy_sample(&fixture);
    let platform: Platform = serde_json::from_value(fixture["profile"].clone()).unwrap();
    let mut generated = testcase::generate(&sample, &platform, EntryMode::Mprv).unwrap();
    let symbols =
        BTreeMap::from([("payload_ins".into(), 80), ("good_trap_ins".into(), 100), ("fail_cause_trap".into(), 104)]);
    let mut trace = vec![
        json!({"event":"start","pc":80,"guided_exec":false}),
        json!({"event":"step","pc":100,"mcause":4,"mepc":80}),
    ];
    let result =
        json!({"agree":false,"bucket":"dut!=expected","reason":"cause","trap_symbol":"fail_cause_trap","abort":false});
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x90 mcause=5 mtval=0x1001 mepc=0x50\n";
    generated.riscv_mut().instruction.access = testcase::Access::Load;
    generated.expected.cause = 4;
    generated.isla_cause = Some(4);
    for (width, va, pc, expected) in [
        (4, 0x2000_0004, 80, Value::Null),
        (4, 0x2000_0006, 80, json!("misaligned_access_fault_priority")),
        (2, 0x2000_0002, 80, Value::Null),
        (2, 0x2000_0003, 80, json!("misaligned_access_fault_priority")),
        (1, 0x2000_0001, 80, Value::Null),
        (4, 0x2000_0006, 84, Value::Null),
    ] {
        generated.riscv_mut().instruction.width = width;
        generated.expected.tval = va;
        sample.pre_registers.insert(
            format!("x{}", generated.riscv().instruction.base),
            json!({"bits":format!("{:064b}", va.wrapping_sub_signed(i64::from(generated.riscv().instruction.offset)))}),
        );
        trace[1]["mepc"] = json!(pc);
        let observed = finish_result(
            &sample,
            &generated,
            &platform,
            &symbols,
            result.clone(),
            &trace,
            log,
            "样本",
            None,
            None,
            crate::isarch::fuzz::KnownBugPolicy::Filter,
        );
        assert_eq!(observed["mismatch"]["known_rule"], expected);
        assert_eq!(observed["agree"], false);
    }

    generated.riscv_mut().instruction.width = 4;
    generated.expected.tval = 0x2000;
    sample.pre_registers.insert(
        format!("x{}", generated.riscv().instruction.base),
        json!({"bits":format!("{:064b}", 0x1ffeu64.wrapping_sub_signed(i64::from(generated.riscv().instruction.offset)))}),
    );
    trace[1]["mepc"] = json!(80);
    let observed = finish_result(
        &sample,
        &generated,
        &platform,
        &symbols,
        result,
        &trace,
        log,
        "跨页未对齐样本",
        None,
        None,
        crate::isarch::fuzz::KnownBugPolicy::Filter,
    );
    assert_eq!(observed["mismatch"]["known_rule"], "misaligned_access_fault_priority");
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
static uint64_t state[175]={[82]=80};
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
            assert_eq!(trace.last().unwrap()["pc"], 88);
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
        expected.push("ECFG3_REF pc=0x58 mcause=0 mtval=0x0 mepc=0x0 x2=0x0".to_owned());
        assert_eq!(stderr.lines().collect::<Vec<_>>(), expected, "{key}={value}");
    }
}

#[test]
fn scheduler_host_uses_declared_task_and_fetches_retained_artifacts() {
    let signal_lock = SIGNAL_TEST_LOCK.lock().unwrap();
    use crate::isarch::fuzz::options::{DifftestBackend, EmuHost};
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
    let config = Config {
        backend: DifftestBackend::Rust,
        host: host.clone(),
        testcase: crate::isarch::fuzz::TestcaseOptions::default(),
        max_cycles: None,
        worker: root.join("worker"),
        profile: root.join("profile"),
        lock: root.join("lock"),
        files: root.join("files"),
        observer,
        allowed_mismatches: None,
        known_bugs: None,
        known_bug_policy: crate::isarch::fuzz::KnownBugPolicy::Filter,
        output: root.clone(),
        workers: 1,
        timeout: None,
    };
    let built = testcase::Built {
        elf,
        symbols: BTreeMap::from([
            ("payload_ins".into(), 80),
            ("good_trap_ins".into(), 100),
            ("fail_memory_trap".into(), 104),
        ]),
        build_command: vec![],
        disassembly: String::new(),
    };
    let probe = super::host::run(
        &host,
        &HostSettings::from(&config),
        &built,
        &json!({}),
        &directory,
        &AtomicBool::new(false),
        None,
    )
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
            &HostSettings::from(&config),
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
    drop(signal_lock);
}

/// 通过同一个 scheduler 入口在本机和 4090 重放原实机验证的前五份输入。
#[test]
#[ignore = "需要配置 output/testcase-review-port/live-config.json"]
fn live_scheduler_local_and_4090_five_samples_match_original() {
    use crate::isarch::fuzz::options::{DifftestBackend, EmuHost};
    use sha2::{Digest, Sha256};
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let evidence = root.join("output/testcase-review-port");
    let live: Value = serde_json::from_reader(std::fs::File::open(evidence.join("live-config.json")).unwrap()).unwrap();
    let mut original: Value =
        serde_json::from_reader(std::fs::File::open(live["original_results"].as_str().unwrap()).unwrap()).unwrap();
    normalize_legacy_observation(&mut original);
    let requested_node = live["node"].as_str();
    assert!(matches!(requested_node, None | Some("public-Super-Server" | "public-4090server")));
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = evidence.join(format!("live-{nonce}"));
    std::fs::create_dir_all(&output).unwrap();
    let bundle = output.join("local-bundle");
    std::fs::create_dir(&bundle).unwrap();
    std::os::unix::fs::symlink(live["emu"].as_str().unwrap(), bundle.join("run-emu.sh")).unwrap();
    std::os::unix::fs::symlink(live["nemu"].as_str().unwrap(), bundle.join("riscv64-nemu-interpreter-so")).unwrap();
    let mut pairs = Vec::new();
    let original_pairs = original["pairs"].as_array().unwrap();
    let replay = original_pairs.get(..5).expect("原实机结果必须包含五份重放输入");
    assert_eq!(
        replay.iter().map(|pair| pair["fixture"]["name"].as_str().unwrap()).collect::<Vec<_>>(),
        ["016.json", "030.json", "078.json", "067.json", "001.json"],
        "历史实机重放使用的夹具及顺序"
    );
    for (index, previous) in replay.iter().enumerate() {
        let name = previous["fixture"]["name"].as_str().unwrap();
        let mut fixture: Value =
            serde_json::from_reader(std::fs::File::open(root.join("tests/difftest_fixtures").join(name)).unwrap())
                .unwrap();
        normalize_legacy_observation(&mut fixture);
        let sample = legacy_sample(&fixture);
        let case = output.join(format!("case-{index:02}"));
        std::fs::create_dir(&case).unwrap();
        let profile = case.join("profile.json");
        io::write_json(&profile, &fixture["profile"]);
        let mut generation = serde_json::Map::new();
        for name in ["regions", "harness", "isa", "csr_init", "ir", "isla"] {
            generation.insert(name.into(), fixture["profile"][name].clone());
        }
        generation["isla"].as_object_mut().unwrap().remove("isarch_sha256");
        let digest = |value: &Value| {
            let mut hash = Sha256::new();
            hash.input(io::canonical_json(value).as_bytes());
            format!("{:x}", hash.result())
        };
        let lock = case.join("profile.lock.json");
        io::write_json(
            &lock,
            &json!({"schema_version":2,"platform_gen_sha256":digest(&json!(generation)),"platform_env_sha256":digest(&fixture["profile"]["env"])}),
        );
        let mut pair = json!({"fixture":name,"mode":previous["mode"],"access":previous["access"]});
        let mut differences = Vec::new();
        for (label, node, bundle) in [
            ("local", "public-Super-Server", bundle.to_str().unwrap()),
            ("scheduler", "public-4090server", live["bundle"].as_str().unwrap()),
        ] {
            if requested_node.is_some_and(|selected| selected != node) {
                continue;
            }
            let config = Config {
                backend: DifftestBackend::Rust,
                host: EmuHost::Scheduler {
                    entry: PathBuf::from(live["scheduler"].as_str().unwrap()),
                    config: PathBuf::from(live["scheduler_config"].as_str().unwrap()),
                    node: node.into(),
                    bundle: bundle.into(),
                    cores: 4,
                },
                testcase: crate::isarch::fuzz::TestcaseOptions::default(),
                max_cycles: Some(100_000),
                worker: root.join("tools/fuzz/paging_worker.py"),
                profile: profile.clone(),
                lock: lock.clone(),
                files: case.join("unused-files.json"),
                observer: PathBuf::from(live["observer"].as_str().unwrap()),
                allowed_mismatches: None,
                known_bugs: None,
                known_bug_policy: crate::isarch::fuzz::KnownBugPolicy::Filter,
                output: case.join(label),
                workers: 1,
                timeout: Some(30),
            };
            let mut executor = DifftestExecutor::new(config, FeedbackSelection::None);
            assert!(executor.submit_one(index, sample.clone()));
            let result = loop {
                if let Some((_, result)) = executor.recv_timeout(std::time::Duration::from_secs(30)) {
                    break serde_json::to_value(result.unwrap().observation).unwrap();
                }
            };
            drop(executor);
            for key in ["bucket", "agree", "isla_cause", "dut_cause", "ref_cause", "isla_consistent_side", "mismatch"] {
                if result[key] != previous[label][key] {
                    differences.push(format!("{name} {label} {key}"));
                }
            }
            pair[label] = result;
            println!("实机 {name} {node}: {} / {}", pair[label]["bucket"], pair[label]["isla_consistent_side"]);
        }
        pairs.push(pair);
        let name = requested_node.map_or("live-results.json".to_owned(), |node| format!("live-results-{node}.json"));
        io::write_json(&evidence.join(name), &json!({"output":output,"pairs":pairs}));
        assert!(differences.is_empty(), "样本 {index} 与原实现不一致：{differences:?}");
    }
}

#[test]
fn harness_return_ecall_is_not_the_payload_cause() {
    let symbols = BTreeMap::from([("payload_ins".into(), 80), ("s_return".into(), 84), ("good_trap_ins".into(), 100)]);
    let trace =
        [json!({"event":"start","pc":80,"guided_exec":false}), json!({"event":"step","pc":100,"mcause":9,"mepc":84})];
    let good = json!({"agree":true,"bucket":"agree","abort":false});
    let log = "ECFG3_NATIVE child_status=0\nECFG3_REF pc=0x64 mcause=9 mtval=0x0 mepc=0x54\n";
    let actual = super::observe::observe_run(&symbols, 0, &good, &trace, log);
    assert_eq!(actual["isla_consistent_side"], "both");
    assert_eq!(actual["dut_cause"], 0);
    assert_eq!(actual["ref_cause"], 0);
}

#[test]
fn broken_coverage_keeps_dut_disagreement() {
    let root = std::env::temp_dir().join(format!("test-broken-coverage-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let path = root.join("coverage.dat");
    std::fs::write(&path, "COVERAGE-3\nC 'truncated").unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let mut sample = parent.clone();
    sample.sample_id = 1;
    let mut packet = ExecutionResult::from_json(
        1,
        json!({"sample_id":1,"agree":false,"bucket":"dut!=ref",
        "reason":"rd","mismatch":{"root_cause_key":{"reason":"rd"}}}),
    );
    packet.coverage_file = Some(path.clone());
    super::super::campaign::tests::record_sample_feedback(
        &root,
        &parent,
        vec![(sample, Some(packet))],
        "verilator_cov".parse().unwrap(),
    );
    let row = super::super::io::read_lines::<Value>(&root.join("difftest-results.jsonl")).next().unwrap();
    assert_eq!(row["classification"], "disagreement");
    assert_eq!(row["bucket"], "dut!=ref");
    assert_eq!(row["coverage_errors"], json!([{"path":path,"error":"覆盖文件末行不完整"}]));
    let lineage: Value =
        serde_json::from_reader(std::fs::File::open(root.join("corpus-lineage.json")).unwrap()).unwrap();
    assert_eq!(lineage["origins"][0]["children_executed"], 1);
    assert_eq!(lineage["origins"][0]["children_new_disagreements"], 1);
    assert_eq!(path.exists(), false);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn known_bug_seed_admits_one_identical_input_without_new_coverage() {
    let root = std::env::temp_dir().join(format!("test-known-seed-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let cases = (1..=2)
        .map(|index| {
            let mut sample = parent.clone();
            sample.sample_id = index as u64;
            sample.pre_memory[0].value = Some(2);
            let packet = ExecutionResult::from_json(
                index,
                json!({"sample_id":index,"agree":false,"bucket":"dut!=ref",
            "reason":"rd","mismatch":{"category":"known_bug","policy":"seed","rule_id":"fixture",
            "root_cause_key":{"rule_id":"fixture"}}}),
            );
            (sample, Some(packet))
        })
        .collect();
    super::super::campaign::tests::record_sample_feedback(&root, &parent, cases, FeedbackSelection::None);
    let corpus = super::super::io::read_lines::<Sample>(&root.join("corpus.jsonl"))
        .map(|sample| sample.sample_id)
        .collect::<Vec<_>>();
    assert_eq!(corpus, [0, 1]);
    let admissions = super::super::io::read_lines::<Value>(&root.join("corpus-added.jsonl")).collect::<Vec<_>>();
    assert_eq!(admissions.len(), 1);
    assert_eq!(admissions[0]["origin"], "known_bug_seed");
    let coverage = super::super::io::read_lines::<Value>(&root.join("observations.jsonl"))
        .map(|row| row["new_coverage"].as_u64().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(coverage, [0, 0]);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn pure_model_records_a_non_memory_sample_without_platform_lowering() {
    let root = std::env::temp_dir().join(format!("test-model-feedback-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    parent.clause_id = "MRET".into();
    parent.pre_registers = BTreeMap::from([
        ("$instruction".into(), json!({"ctor":"MRET","value":{"unit":true}})),
        ("cur_privilege".into(), json!({"enum":"Machine"})),
    ]);
    parent.result = json!({"ctor":"Retire_Success","value":{"unit":true}});
    let mut sample = parent.clone();
    sample.sample_id = 1;
    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"User"}));
    sample.result = json!({"ctor":"Illegal_Instruction","value":{"unit":true}});
    super::super::campaign::tests::record_sample_feedback(
        &root,
        &parent,
        vec![(sample, None)],
        "model_semantic".parse().unwrap(),
    );
    let row = super::super::io::read_lines::<Value>(&root.join("observations.jsonl")).next().unwrap();
    assert_eq!(row["sample_id"], 1);
    assert_eq!(row["new_coverage"], 2);
    assert_eq!(row["feature"]["buckets"], json!(["outcome:Illegal_Instruction", "privilege:User"]));
    assert_eq!(super::super::io::read_lines::<Value>(&root.join("difftest-results.jsonl")).count(), 0);
    std::fs::remove_dir_all(root).unwrap();
}
