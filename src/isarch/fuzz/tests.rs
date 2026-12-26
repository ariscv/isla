use super::classifier::{with_campaign_classifier, Classification, TEST_SCAN};
use super::*;
use crate::isarch::isa::riscv::Riscv64Isa;
use crate::isarch::{resident::ResidentPath, target::RV64};
use isla_lib::{
    bitvector::b64::B64,
    error::ExecError,
    executor::samples::{fast::FastFacts, profile, SamplePath},
    ir::{SharedState, Symtab, Val},
    smt::{checkpoint, smtlib::Exp, Config, Context, Solver},
    source_loc::SourceLoc,
};
use rand::RngCore;
use serde_json::{json, Value};

#[test]
fn model_coverage_downweights_known_stale_classes_and_rewards_missing_buckets() {
    use super::feedback::{Feature, FeedbackSource, ModelCoverage};
    let mut coverage = ModelCoverage::default();
    let mut feature = Feature::example("0", "a");
    assert!(coverage.is_novel(&feature));
    assert_eq!(coverage.record(&feature), 1);
    assert!(!coverage.is_novel(&feature));
    coverage.round = 2;
    assert_eq!(coverage.score(&feature.identity, true, false), 0.5694444444444444);
    assert_eq!(coverage.score(&feature.identity, true, true), 4.555555555555555);
    feature.buckets.insert("b".into());
    assert_eq!(coverage.record(&feature), 1);
    assert_eq!(coverage.score(&feature.identity, true, false), 4.111111111111111);
    assert_eq!(coverage.snapshot()["class_value_buckets"], 2);
}

#[test]
fn feedback_scheduler_applies_updated_scores_to_the_next_choice() {
    use super::campaign::FeedbackScheduler;
    let mut scheduler = FeedbackScheduler::new(vec![1.0, 4.0]);
    assert_eq!(scheduler.order(), [1, 0]);
    scheduler.scheduled(1);
    assert_eq!(scheduler.order(), [1, 0]);
    scheduler.set_scores(vec![8.0, 1.0]);
    assert_eq!(scheduler.order(), [0, 1]);
}

#[test]
fn campaign_round_robin_rotates_across_batches() {
    let mut scheduler = ReplayScheduler::round_robin(3);
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    scheduler.on_batch_end(2);
    assert_eq!(scheduler.next_batch(4), vec![2, 0, 1, 2]);
    scheduler.advance_round_robin(1);
    assert_eq!(scheduler.next_batch(4), vec![2, 0, 1, 2]);
}

#[test]
fn campaign_neighbor_distance_precedes_hit_count_and_excludes_other_dags() {
    use super::corpus::ClassIdentity;
    let key = |path, guards: &str| ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: path,
        guard_vector: guards.into(),
    };
    let parent = key(1, "00");
    let classes = vec![parent.clone(), key(1, "01"), key(1, "11"), key(2, "01")];
    assert_eq!(super::campaign::neighbors(&parent, &classes, &[0, 9, 0, 0]), vec![1, 2]);
}

#[test]
fn mutant_random_stream_is_independent_of_order() {
    let mut first = random_stream(42, "sv39-store", 7);
    let expected = first.next_u64();
    assert_ne!(expected, random_stream(42, "sv39-store", 8).next_u64());
    assert_eq!(expected, random_stream(42, "sv39-store", 7).next_u64());
    assert_ne!(expected, random_stream(42, "sv48-store", 7).next_u64());
    assert_ne!(expected, random_stream(43, "sv39-store", 7).next_u64());
}

#[test]
fn scheduler_updates_only_after_a_complete_batch() {
    let mut scheduler = ReplayScheduler::new(5);
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    scheduler.on_batch_end(2);
    assert_eq!(scheduler.next_batch(4), vec![2, 3, 4]);
    scheduler.on_batch_end(3);
    assert!(scheduler.next_batch(1).is_empty());
}

#[test]
fn canonical_coordinates_do_not_depend_on_record_numbers() {
    let row = json!({"guard_order":[83,12],"guard_assignment":{"83":false,"12":true},"guard_vector":"01"});
    let mut actual = row.clone();
    canonical_coordinates(&mut actual);
    assert_eq!(actual["guard_order"], json!([0, 1]));
    assert_eq!(actual["guard_assignment"], json!({"0":false,"1":true}));
}

pub(super) fn example_sample() -> isla_lib::executor::samples::Sample {
    serde_json::from_value(json!({"schema_version":1,"sample_id":10,"mode":"merge","path_signature":123,
        "class_id":0,"truncated":false,"pre_registers":{},"post_registers":{},"isa_state":{},
        "pre_memory":[{"address":4096,"value":1,"bytes":1},{"address":4097,"value":0,"bytes":1},
            {"address":4098,"value":0,"bytes":1},{"address":4099,"value":0,"bytes":1},
            {"address":4100,"value":0,"bytes":1},{"address":4101,"value":0,"bytes":1},
            {"address":4102,"value":0,"bytes":1},{"address":4103,"value":0,"bytes":1}],
        "post_memory":[],"result":{"unit":true},"ret_val":"()"}))
    .unwrap()
}

#[test]
#[should_panic(expected = "变异记录旧值不匹配")]
fn replay_mutator_applies_record_and_rejects_wrong_old_value() {
    let parent = example_sample();
    let mut witness = parent.clone();
    witness.pre_memory[0].value = Some(0x81);
    let mutator =
        super::replay::ReplayMutator { isa: &Riscv64Isa::new(), witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M1","address":4096,"old_value":1,"new_value":129,"bits":[7]});
    let mutant = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(mutant.sample_id, 0);
    assert_eq!(mutant.pre_memory[0].value, Some(129));
    let mut wrong = record;
    wrong["old_value"] = json!(2);
    mutator.mutate(&parent, &wrong, &mut random_stream(0, "场景", 0));
}

#[test]
fn model_executor_drains_in_number_order() {
    super::classifier::test_executor_order();
}

#[test]
fn p1b_path_aliases_start_at_one() {
    use super::corpus::{ClassIdentity, Directory};
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/aliases");
    std::fs::create_dir_all(&output).unwrap();
    let sample = example_sample();
    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: "0".into(),
    };
    let directory = Directory {
        entries: [(10, identity.clone())].into_iter().collect(),
        classes: [(identity, (0, 10))].into_iter().collect(),
    };
    let options = Options {
        mode: Mode::ReplayLog,
        scenario: "场景".into(),
        corpus: Some("unused".into()),
        inputs: None,
        mutations: None,
        output: output.clone(),
        random_seed: 0,
        budget: Some(20),
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: Default::default(),
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::All,
        feedback_mode: Default::default(),
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: None,
    };
    let record = json!({"sample_id":0,"operator":"M1","parent_path_signature":123,"parent_class_id":0});
    let mut certified = sample.clone();
    certified.result = json!({"ctor":"Retire_Success","value":{"unit":true}});
    certified.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}", 0x80001004u64)}));
    certified.post_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    let judged = json!({"path_signature":123,"guard_vector":"0","sample":certified});
    super::report::write(&options, Some(&Riscv64Isa::new()), &directory, &[sample], &[record], &[Some(judged)]);
    let ledger: serde_json::Value =
        serde_json::from_reader(std::fs::File::open(output.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(ledger[0]["parent_path_alias"], "P01");
    assert_eq!(ledger[0]["actual_path_alias"], "P01");
    assert_eq!(ledger[0]["judge_cause"], Value::Null);
}

#[test]
fn 快档与认证档仅对齐同名非确定寄存器的见证() {
    let mut fast = json!({"checks":{"nondeterministic_registers":["x4"]},"post_registers":{"x3":42,"x4":1}});
    let certified = json!({"checks":{"nondeterministic_registers":["x4"]},"post_registers":{"x3":43,"x4":2}});
    assert!(super::corpus::align_nondeterministic_registers(&mut fast, &certified));
    assert_eq!(fast["post_registers"], json!({"x3":42,"x4":2}));
    fast["checks"]["nondeterministic_registers"] = json!(["x3"]);
    assert!(!super::corpus::align_nondeterministic_registers(&mut fast, &certified));
}

#[test]
fn reconfirm_拒绝未经复核的见证和被篡改的写守卫() {
    let mut sample = example_sample();
    sample.post_registers.insert("a".into(), json!({"bool":false}));
    sample.post_registers.insert("b".into(), json!({"bool":true}));
    sample.checks.nondeterministic_registers.insert("a".into());
    sample.checks.written_registers.insert("a".into());
    sample.checks.preserved_registers.insert("b".into());
    sample.checks.written_memory.insert(4096);
    sample.post_memory.clone_from(&sample.pre_memory);
    let output = std::env::temp_dir().join(format!("reconfirm-registers-{}", std::process::id()));
    std::fs::create_dir_all(&output).unwrap();
    let row = json!({"path_signature":123,"guard_vector":"0","guard_unique":true,"post_unique":true,"sample":sample});
    let check = |input: &Sample| {
        super::corpus::Directory::reconfirm("场景", std::slice::from_ref(input), &[Some(row.clone())], &output, None)
    };
    check(&sample).unwrap();
    for name in ["a", "b"] {
        let mut changed = sample.clone();
        changed.post_registers.insert(name.into(), json!({"bool":name=="a"}));
        assert_eq!(check(&changed).err().unwrap(), super::corpus::incompatible("样本 10 的 post_registers 改变"));
    }
    for field in ["written_registers", "preserved_registers", "written_memory", "nondeterministic_registers"] {
        let mut changed = serde_json::to_value(&sample).unwrap();
        changed["checks"][field] = json!([]);
        assert_eq!(
            check(&serde_json::from_value(changed).unwrap()).err().unwrap(),
            super::corpus::incompatible("样本 10 的 checks 改变")
        );
    }
    std::fs::remove_dir_all(output).unwrap();
}

#[test]
fn 外部语料拒绝非法单值及联合不可达的见证() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let free = solver.declare_bitvector(2, SourceLoc::unknown());
    let high = solver.define_bitvector(Exp::Extract(1, 1, Box::new(Exp::Var(free))), SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: [("high".into(), Val::Symbolic(high))].into(),
        post: [("a".into(), Val::Symbolic(free)), ("b".into(), Val::Symbolic(free))].into(),
        register_write_guards: [("a".into(), Exp::Bool(true)), ("b".into(), Exp::Bool(true))].into(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: Default::default(),
    };
    let facts = [FastFacts::analyze(&path, &mut solver, &[]).unwrap()];
    assert!(!facts[0].is_complete());
    let paths = [ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(1),
        clause_id: String::new(),
        signature: 123,
        checkpoint: checkpoint(&mut solver),
        path,
        records: Vec::new().into(),
        pure_definitions: vec![],
    }];
    assert_eq!(solver.transaction_depth(), 0);
    drop(solver);
    drop(context);
    let shared = SharedState::empty(Symtab::new());
    let mut sample = example_sample();
    sample.pre_memory.clear();
    sample.pre_registers.insert("high".into(), json!({"bits":"0"}));
    sample.checks.written_registers = ["a".into(), "b".into()].into();
    sample.checks.nondeterministic_registers = ["a".into(), "b".into()].into();
    for (a, b, valid) in [
        ("00", "00", true),
        ("01", "01", true),
        ("10", "00", false),
        ("10", "10", false),
        ("00", "01", false),
        ("00", "00", true),
    ] {
        sample.post_registers.insert("a".into(), json!({"bits":a}));
        sample.post_registers.insert("b".into(), json!({"bits":b}));
        let mut managed = isla_lib::smt::ManagedContext::new(Config::for_model());
        let result = super::classifier::classify_input(
            &sample,
            super::classifier::Classification::ExternalCorpus,
            &paths,
            &mut managed,
            &facts,
            &shared,
            &RV64::default(),
            None,
        );
        if valid {
            let row = result.unwrap().unwrap();
            assert_eq!(row["sample"]["post_registers"], json!({"a":{"bits":a},"b":{"bits":b}}));
        } else {
            assert!(
                matches!(result, Err(ExecError::Type(reason, _)) if reason == "非确定寄存器的联合见证不可达"),
                "{a}, {b}"
            );
        }
    }

    // 单路径在一批内只恢复一次检查点，快档和认证交替绑定不同的输入。
    TEST_SCAN.set((0, 0, 0));
    for round in 1..=2 {
        with_campaign_classifier(&paths, &facts, &shared, &RV64::default(), None, |classify| {
            for bit in ["0", "1", "0"] {
                sample.pre_registers.insert("high".into(), json!({"bits":bit}));
                for mode in [Classification::Fast, Classification::Certified] {
                    let row = classify(&sample, mode).unwrap().unwrap();
                    let value = row["sample"]["post_registers"]["a"]["bits"].as_str().unwrap();
                    assert!(value.starts_with(bit));
                    assert_eq!(TEST_SCAN.get(), (1, 1, round));
                }
            }
        });
        assert_eq!(TEST_SCAN.get(), (0, 1, round));
    }

    check_duplicate_paths(&sample, paths, facts, &shared);
}

pub(super) fn two_bit_input_path() -> ([ResidentPath<B64>; 1], [FastFacts; 1]) {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let input = solver.declare_bitvector(2, loc);
    let high = solver.define_bitvector(Exp::Extract(1, 1, Box::new(Exp::Var(input))), loc);
    let path = SamplePath {
        terminal: Default::default(),
        pre: [("x".into(), Val::Symbolic(input))].into(),
        post: [("high".into(), Val::Symbolic(high))].into(),
        register_write_guards: [("high".into(), Exp::Bool(true))].into(),
        result: Val::Symbolic(high),
        memory: vec![],
        memory_guards: Default::default(),
    };
    let facts = FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(facts.is_complete());
    let facts = [facts];
    let paths = [ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(1),
        clause_id: String::new(),
        signature: 123,
        checkpoint: checkpoint(&mut solver),
        path,
        records: Vec::new().into(),
        pure_definitions: vec![],
    }];
    (paths, facts)
}

#[test]
fn 快档与认证档跨批次绑定确定的后态并在批末释放求解器() {
    let (paths, facts) = two_bit_input_path();
    let shared = SharedState::empty(Symtab::new());
    let mut sample = example_sample();
    sample.pre_memory.clear();
    TEST_SCAN.set((0, 0, 0));
    for (round, inputs) in [(1, [("00", "0"), ("10", "1")]), (2, [("01", "0"), ("11", "1")])] {
        with_campaign_classifier(&paths, &facts, &shared, &RV64::default(), None, |classify| {
            for (bits, expected) in inputs {
                sample.pre_registers.insert("x".into(), json!({"bits":bits}));
                profile::reset();
                let fast = classify(&sample, Classification::Fast).unwrap().unwrap();
                assert_eq!(profile::take()["fast_bind"].calls, 1);
                assert_eq!(TEST_SCAN.get(), (1, 1, round));
                let certified = classify(&sample, Classification::Certified).unwrap().unwrap();
                assert_eq!(fast, certified);
                assert_eq!(fast["sample"]["pre_registers"], json!({"x":{"bits":bits}}));
                assert_eq!(fast["sample"]["post_registers"], json!({"high":{"bits":expected}}));
                assert_eq!(fast["sample"]["result"], json!({"bits":expected}));
                assert_eq!(TEST_SCAN.get(), (1, 1, round));
            }
        });
        assert_eq!(TEST_SCAN.get(), (0, 1, round));
    }
    check_duplicate_paths(&sample, paths, facts, &shared);
}

fn check_duplicate_paths(
    sample: &Sample,
    paths: [ResidentPath<B64>; 1],
    facts: [FastFacts; 1],
    shared: &SharedState<B64>,
) {
    // 两条路径都接纳此输入。独立扫描逐条释放，生产批次保留两个求解器并重复检查歧义。
    let [first] = paths;
    let second = ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(2),
        clause_id: first.clause_id.clone(),
        signature: 124,
        checkpoint: first.checkpoint.clone(),
        path: first.path.clone(),
        records: first.records.clone(),
        pure_definitions: first.pure_definitions.clone(),
    };
    let paths = [first, second];
    let [fact] = facts;
    let facts = [fact.clone(), fact];
    let mut managed = isla_lib::smt::ManagedContext::new(Config::for_model());
    for mode in [Classification::Fast, Classification::Certified, Classification::ExternalCorpus] {
        TEST_SCAN.set((0, 0, 0));
        let result = super::classifier::classify_input(
            sample,
            mode,
            &paths,
            &mut managed,
            &facts,
            shared,
            &RV64::default(),
            None,
        );
        assert!(
            matches!(result, Err(ExecError::Type(message, _)) if message == format!("输入 {} 被多条路径接纳", sample.sample_id))
        );
        assert_eq!(TEST_SCAN.get(), (0, 1, 2));
        TEST_SCAN.set((0, 0, 0));
        with_campaign_classifier(&paths, &facts, shared, &RV64::default(), None, |classify| {
            for _ in 0..2 {
                assert!(
                    matches!(classify(sample, mode), Err(ExecError::Type(message, _)) if message == format!("输入 {} 被多条路径接纳", sample.sample_id))
                );
            }
        });
        assert_eq!(TEST_SCAN.get(), (0, 2, 2));
    }
}

#[test]
fn reconfirm_rejects_changed_path_and_state() {
    let sample = example_sample();
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/reconfirm");
    std::fs::create_dir_all(&output).unwrap();
    let row = json!({"path_signature":123,"guard_vector":"0","guard_unique":true,"post_unique":true,"sample":sample});
    super::corpus::Directory::reconfirm(
        "场景",
        &[sample.clone()],
        &[Some(row.clone())],
        &output,
        Some(&Riscv64Isa::new()),
    )
    .unwrap();
    for (field, expected) in [
        ("path_signature", "样本 10 的路径签名改变"),
        ("result", "样本 10 的 result 改变"),
        ("terminal", "样本 10 的 terminal 改变"),
        ("unaccepted", "样本 10 未被任何路径接纳"),
    ] {
        let mut changed = row.clone();
        let parent = sample.clone();
        match field {
            "path_signature" => changed["path_signature"] = json!(124),
            "result" => changed["sample"]["result"] = json!({"bool":false}),
            "terminal" => changed["sample"]["terminal"] = json!({"SailException":{"throw_location":"fixture:42"}}),
            "unaccepted" => (),
            _ => unreachable!(),
        }
        let error = super::corpus::Directory::reconfirm(
            "场景",
            &[parent],
            &[(field != "unaccepted").then_some(changed)],
            &output,
            Some(&Riscv64Isa::new()),
        )
        .err()
        .unwrap();
        assert_eq!(error, format!("语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：{expected}"));
    }
}

#[test]
fn reconfirm_导入子集时重排原始类号() {
    let mut sample = example_sample();
    sample.class_id = Some(3);
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/reconfirm-subset");
    std::fs::create_dir_all(&output).unwrap();
    let row = json!({"path_signature":123,"guard_vector":"0","guard_unique":true,"post_unique":true,"sample":sample});

    let directory = super::corpus::Directory::reconfirm("场景", &[sample], &[Some(row)], &output, None).unwrap();
    assert_eq!(directory.classes.values().collect::<Vec<_>>(), vec![&(0, 10)]);
    let seed_map: Value = serde_json::from_reader(std::fs::File::open(output.join("seed-map.json")).unwrap()).unwrap();
    assert_eq!(
        seed_map,
        json!([{"scene":"场景","identity":{"scenario_config_id":"场景","clause_id":"","path_signature":123,"guard_vector":"0"},"path_signature":123,"guard_vector":"0","class_id":0,"source_class_id":3,"corpus_sample_id":10}])
    );
}

#[test]
fn reconfirm_拒绝同一路径复用源类号() {
    let mut first = example_sample();
    first.class_id = Some(3);
    let mut second = first.clone();
    second.sample_id = 11;
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/reconfirm-source-class");
    std::fs::create_dir_all(&output).unwrap();
    let first_row =
        json!({"path_signature":123,"guard_vector":"0","guard_unique":true,"post_unique":true,"sample":first});
    let second_row =
        json!({"path_signature":123,"guard_vector":"1","guard_unique":true,"post_unique":true,"sample":second});

    let error = super::corpus::Directory::reconfirm(
        "场景",
        &[first, second],
        &[Some(first_row), Some(second_row)],
        &output,
        None,
    )
    .err()
    .unwrap();

    assert_eq!(error, "语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：样本 11 的源类号重复");
}

#[test]
fn replay_按源类号定位父样本后记录本地类号() {
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/replay-local-class");
    std::fs::create_dir_all(&output).unwrap();
    let mutations = output.join("mutations.json");
    let inputs = output.join("mutants.jsonl");
    let record = json!({"sample_id":0,"operator":"M1","parent_path_signature":123,"parent_class_id":3,
        "address":4096,"old_value":1,"new_value":129,"bits":[7]});
    super::io::write_json(&mutations, &json!([record]));

    let mut source = example_sample();
    source.class_id = Some(3);
    source.pre_registers.insert("fcsr".into(), json!({"bits":"0"}));
    source.isa_state.insert("fcsr".into(), "0".into());
    let mut local = source.clone();
    local.class_id = Some(0);
    let mut witness = local.clone();
    witness.sample_id = 0;
    witness.pre_registers.remove("fcsr");
    witness.isa_state.remove("fcsr");
    witness.pre_memory[0].value = Some(129);
    super::io::write_lines(&inputs, &[witness]);
    let options = Options {
        mode: Mode::ReplayLog,
        scenario: "场景".into(),
        corpus: Some("unused".into()),
        inputs: Some(inputs),
        mutations: Some(mutations),
        output,
        random_seed: 0,
        budget: Some(1),
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: Default::default(),
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::None,
        feedback_mode: Default::default(),
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: None,
    };

    let (samples, records, audit) = super::replay::prepare(&options, &[local], &[source], Some(&Riscv64Isa::new()));
    assert_eq!(audit["fcsr_patched"], 1);
    assert_eq!(samples[0].isa_state["fcsr"], "0");
    assert_eq!(samples[0].pre_memory[0].value, Some(129));
    assert_eq!(audit["pre_memory_unchanged"], true);

    assert_eq!(samples.len(), 1);
    assert_eq!(records[0]["parent_class_id"], 0);
}

#[test]
fn corpus_rejects_changed_pma_count_and_record_fields() {
    use isla_lib::{
        bitvector::b64::B64,
        ir::{SharedState, Symtab, Val},
    };
    use std::collections::BTreeMap;
    let mut symtab = Symtab::new();
    let field_name = isla_lib::zencode::encode("readable");
    let field = symtab.intern(&field_name);
    let shared = SharedState::<B64>::empty(symtab);
    let pre = BTreeMap::from([(
        "pma_regions".into(),
        Val::List(vec![Val::Struct([(field, Val::Bool(true))].into_iter().collect())]),
    )]);
    let mut sample = example_sample();
    for (value, expected) in [
        (None, "样本 10 的 pre_registers.pma_regions 应有 1 项，实际为 缺失或格式错误"),
        (Some(json!({"list":[]})), "样本 10 的 pre_registers.pma_regions 应有 1 项，实际为 0"),
        (
            Some(json!({"list":[{"struct":{"old_name":{"bool":true}}}]})),
            "样本 10 的 pre_registers.pma_regions 结构与当前 IR 不同",
        ),
    ] {
        sample.pre_registers = value.map(|value| BTreeMap::from([("pma_regions".into(), value)])).unwrap_or_default();
        assert_eq!(
            super::corpus::validate_input(&sample, &pre, &shared, Some(&Riscv64Isa::new()), true),
            Err(format!("语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：{expected}"))
        );
    }
    sample.pre_registers.insert("pma_regions".into(), json!({"list":[{"struct":{"readable":{"bool":true}}}]}));
    assert_eq!(super::corpus::validate_input(&sample, &pre, &shared, Some(&Riscv64Isa::new()), true), Ok(()));
}

#[test]
fn session_rejects_old_corpus_missing_isa_state() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/old-corpus");
    std::fs::create_dir_all(&root).unwrap();
    let path = root.join("initial-corpus.jsonl");
    let mut row = serde_json::to_value(example_sample()).unwrap();
    row.as_object_mut().unwrap().remove("isa_state");
    io::write_lines(&path, &[row]);
    let options = Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: Some(path),
        inputs: None,
        mutations: None,
        output: root.join("run"),
        random_seed: 0,
        budget: Some(1),
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: Default::default(),
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::All,
        feedback_mode: Default::default(),
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: None,
    };
    let error = Session::new(&options).err().unwrap();
    assert_eq!(error.split_once('：').unwrap().0, "语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus");
    assert!(!options.output.exists());
}

#[test]
fn replay_copies_page_and_changes_only_recorded_bits() {
    use isla_lib::executor::samples::MemoryCell;
    let mut parent = example_sample();
    parent.pre_memory[1].value = Some(8);
    parent.pre_memory.push(MemoryCell { address: 8192, value: Some(9), bytes: 1 });
    let mut witness = parent.clone();
    witness.pre_memory[1].value = Some(12);
    witness.pre_memory.push(MemoryCell { address: 12288, value: Some(9), bytes: 1 });
    let mutator =
        super::replay::ReplayMutator { isa: &Riscv64Isa::new(), witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M2","address":4096,"old_value":2049,"new_value":3073,"ppn":3,"m2_mode":"move","old_page":8192,"new_page":12288});
    let actual = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(actual.pre_memory.last().unwrap().value, Some(9));
    let parent = example_sample();
    let mut witness = parent.clone();
    witness.pre_memory[0].value = Some(33);
    witness.pre_memory[1].value = Some(3);
    let mutator =
        super::replay::ReplayMutator { isa: &Riscv64Isa::new(), witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M5","address":4096,"old_value":1,"new_value":801,"free_mask":7});
    let actual = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(actual.pre_memory[0].value, Some(33));
    assert_eq!(actual.pre_memory[1].value, Some(3));
}

#[test]
fn mutation_metadata_identifies_current_corpus_entry() {
    use super::corpus::{ClassIdentity, Directory};
    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: "01".into(),
    };
    let directory = Directory {
        entries: [(10, identity.clone())].into_iter().collect(),
        classes: [(identity.clone(), (0, 10))].into_iter().collect(),
    };
    let record = json!({"sample_id":0,"parent_sample_id":11,"parent_path_signature":123,"parent_class_id":0,"prediction_seconds":1.2});
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/metadata");
    std::fs::create_dir_all(&output).unwrap();
    let options = Options {
        mode: Mode::ReplayLog,
        scenario: "场景".into(),
        corpus: Some("unused".into()),
        inputs: None,
        mutations: None,
        output: output.clone(),
        random_seed: 0,
        budget: Some(20),
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: Default::default(),
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::All,
        feedback_mode: Default::default(),
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: None,
    };
    let mut record = record;
    record["operator"] = json!("M1");
    let judged = json!({"path_signature":123,"guard_vector":"01","sample":example_sample()});
    super::report::write(
        &options,
        Some(&Riscv64Isa::new()),
        &directory,
        &[example_sample()],
        &[record],
        &[Some(judged)],
    );
    let text = std::fs::read_to_string(output.join("mutations.jsonl")).unwrap();
    let row: serde_json::Value = serde_json::from_str(text.trim()).unwrap();
    assert_eq!(row["parent_sample_id"], 11);
    assert_eq!(row["parent_corpus_entry"]["sample_id"], 10);
    assert_eq!(row["parent_corpus_entry"]["identity"], serde_json::to_value(identity).unwrap());
    assert!(row.get("prediction_seconds").is_none());
}

#[test]
fn judge_only_does_not_invent_a_parent_class_transition() {
    use super::corpus::{ClassIdentity, Directory};
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/judge-only");
    std::fs::create_dir_all(&output).unwrap();
    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: "0".into(),
    };
    let directory = Directory {
        entries: [(10, identity.clone())].into_iter().collect(),
        classes: [(identity, (0, 10))].into_iter().collect(),
    };
    let options = Options {
        mode: Mode::JudgeOnly,
        scenario: "场景".into(),
        corpus: Some("unused".into()),
        inputs: None,
        mutations: None,
        output: output.clone(),
        random_seed: 0,
        budget: Some(20),
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::TargetScope::default(),
        control_percent: 0,
        certify_all: false,
        #[cfg(feature = "fuzz-ablation")]
        ablation: Default::default(),
        #[cfg(feature = "fuzz-drvfuzz")]
        drvfuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-divefuzz")]
        divefuzz_mode: Default::default(),
        #[cfg(feature = "fuzz-mab")]
        mab_mode: Default::default(),
        #[cfg(feature = "fuzz-simfuzz")]
        simfuzz_mode: Default::default(),
        path_jump_mode: Default::default(),
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::All,
        feedback_mode: Default::default(),
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy: KnownBugPolicy::Filter,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: None,
    };
    let sample = example_sample();
    let row = json!({"path_signature":123,"guard_vector":"0","sample":sample});
    super::report::write(
        &options,
        Some(&Riscv64Isa::new()),
        &directory,
        &[sample],
        &[json!({"operator":"given"})],
        &[Some(row)],
    );
    let ledger: serde_json::Value =
        serde_json::from_reader(std::fs::File::open(output.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(ledger[0]["status"], "accepted");
    assert_eq!(ledger[0]["judge_cause"], Value::Null);
}

fn observed_trap(dut_cause: u64) -> super::platform::DifftestObservation {
    use super::platform::{
        observation::{ObservedSideOutcome, RunStatus},
        DifftestObservation, SideObservation,
    };
    use crate::isarch::isa::{ExpectedOutcome, Privilege};
    let side = |name, cause| {
        SideObservation::new(
            name,
            ObservedSideOutcome::SyncTrap { cause, tval: None, trap_priv: None, source_priv: None },
        )
    };
    let mut observation = DifftestObservation::from_sides(
        10,
        "dut!=ref".into(),
        Some(&ExpectedOutcome::SyncTrap {
            cause: 15,
            tval: None,
            source_privilege: Privilege::User,
            partial_checks: Default::default(),
        }),
        side("DUT", dut_cause),
        side("REF", 15),
        RunStatus::Completed,
    );
    observation.evidence.insert("phase".into(), json!("execute"));
    observation
}

#[test]
fn difftest_oracle_keeps_unknown_causes_and_counts_rule_identity() {
    use super::platform::observation::MismatchCategory;
    let oracle = super::oracle::ThreeWayOracle;
    let mut observed = observed_trap(7);
    assert_eq!(oracle.compare(&observed).unwrap()["rule_id"], Value::Null);

    observed.mismatch.category = MismatchCategory::KnownBug;
    observed.mismatch.filtered = true;
    observed.mismatch.details.insert("policy".into(), json!("filter"));
    let exact = oracle.compare(&observed).unwrap();
    assert_eq!(exact["classification"], "suspected-known");
    assert_eq!(exact["filtered"], true);
    assert_eq!(exact["rule_id"], Value::Null);

    observed.mismatch.rule_id = Some("R-XS-001".into());
    let finding = oracle.compare(&observed).unwrap();
    assert_eq!(finding["fields"], json!(["cause"]));
    assert_eq!(finding["rule_id"], "R-XS-001");
    assert!(oracle.compare(&observed_trap(15)).is_none());
}

#[test]
fn difftest_groups_identical_programs_without_hiding_distinct_elfs_or_causes() {
    let oracle = super::oracle::ThreeWayOracle;
    let identity = json!({"scenario_config_id":"场景","path_signature":123,"guard_vector":"0"});
    let mut groups = std::collections::BTreeMap::new();
    for (id, elf, cause, repeated, category) in [
        (10, "甲", 13, Value::Null, "disagreement"),
        (11, "甲", 13, json!(10), "duplicate"),
        (12, "乙", 13, Value::Null, "disagreement"),
        (13, "甲", 5, Value::Null, "disagreement"),
    ] {
        let mut observed = observed_trap(cause);
        observed.evidence.insert("elf_sha256".into(), json!(elf));
        let mut finding = oracle.compare(&observed).unwrap();
        super::report::group_finding(&mut groups, &mut finding, &identity, id);
        assert_eq!(finding["duplicate_of"], repeated);
        assert_eq!(finding["classification"], category);
    }
    assert_eq!(groups.len(), 3);
}

#[test]
fn corpus_input_key_distinguishes_shadow_variants_of_same_parent_sample() {
    use isla_lib::executor::samples::ShadowSpec;
    let base = example_sample();
    let mut with_raw = base.clone();
    with_raw.shadow = Some(ShadowSpec {
        topology: "linear_raw".into(),
        prelude: Vec::new(),
        fallthrough: vec![vec![0x25, 0x9c]],
        untaken_target: Vec::new(),
        ..Default::default()
    });
    let mut with_diamond = base.clone();
    with_diamond.shadow = Some(ShadowSpec {
        topology: "diamond_raw".into(),
        prelude: Vec::new(),
        fallthrough: vec![vec![0x25, 0x9c]],
        untaken_target: Vec::new(),
        ..Default::default()
    });
    let mut with_different_bytes = with_raw.clone();
    with_different_bytes.shadow.as_mut().unwrap().fallthrough.push(vec![0x33, 0x05, 0xf4, 0x02]);

    let k0 = super::corpus::input_key(&base);
    let k1 = super::corpus::input_key(&with_raw);
    let k2 = super::corpus::input_key(&with_diamond);
    let k3 = super::corpus::input_key(&with_different_bytes);
    assert_ne!(k0, k1);
    assert_eq!(k1, k2); // 拓扑标签不改变执行输入。
    assert_ne!(k1, k3);

    // P1-14: 输入去重键必须区分不同 prelude、prelude 顺序以及空 prelude 与无 shadow。
    let fence_i = 0x0000_100fu32.to_le_bytes().to_vec();
    let fence_rw = 0x0330_000fu32.to_le_bytes().to_vec();
    let mut with_prelude_a = with_raw.clone();
    with_prelude_a.shadow.as_mut().unwrap().prelude = vec![fence_i.clone()];
    let mut with_prelude_b = with_raw.clone();
    with_prelude_b.shadow.as_mut().unwrap().prelude = vec![fence_rw.clone()];
    let mut with_prelude_ab = with_raw.clone();
    with_prelude_ab.shadow.as_mut().unwrap().prelude = vec![fence_i.clone(), fence_rw.clone()];
    let mut with_prelude_ba = with_raw.clone();
    with_prelude_ba.shadow.as_mut().unwrap().prelude = vec![fence_rw, fence_i];

    let ka = super::corpus::input_key(&with_prelude_a);
    let kb = super::corpus::input_key(&with_prelude_b);
    let kab = super::corpus::input_key(&with_prelude_ab);
    let kba = super::corpus::input_key(&with_prelude_ba);
    assert_ne!(k1, ka);
    assert_ne!(ka, kb);
    assert_ne!(kab, kba);
    assert_ne!(k0, ka);
}

#[test]
fn verilator_line_only_filter_positively_selects_line_points() {
    use super::difftest::is_verilator_line_point;
    assert!(is_verilator_line_point("v_line/top"));
    assert!(is_verilator_line_point("\x01t\x02line\x01page\x02v_line/top"));
    assert!(!is_verilator_line_point("v_branch/top"));
    assert!(!is_verilator_line_point("v_user/top"));
    assert!(!is_verilator_line_point("v_toggle/top"));
    assert!(!is_verilator_line_point("\x01t\x02toggle\x01page\x02v_toggle/top"));
}

#[cfg(feature = "fuzz-simfuzz")]
#[test]
fn simfuzz_mode_cli_flag_defaults_to_off_and_parses_all_modes() {
    use getopts::Options as GetOpts;
    let mut opts = GetOpts::new();
    for name in [
        "fuzz-mode",
        "fuzz-scenario",
        "fuzz-corpus",
        "fuzz-inputs",
        "fuzz-mutations",
        "fuzz-output",
        "fuzz-seed",
        "fuzz-budget",
        "fuzz-producers",
        "fuzz-class-limit",
        "fuzz-control-percent",
        "fuzz-known-bug-policy",
        "difftest-known-bugs",
        "fuzz-simfuzz-mode",
    ] {
        opts.optopt("", name, "", "");
    }
    for flag in [
        "fuzz-certify-all",
        "check-samples",
        "check-samples-judge",
        "judge-resident",
        "judge-resident-out",
        "judge-resident-fast",
        "judge-resident-batch-size",
    ] {
        opts.optflag("", flag, "");
    }

    let base_args =
        ["--fuzz-mode", "campaign", "--fuzz-scenario", "test-scen", "--fuzz-output", "/tmp/simfuzz-cli-test"];
    let m_default = opts.parse(&base_args).unwrap();
    let parsed_default = Options::parse(&m_default).unwrap();
    assert_eq!(parsed_default.simfuzz_mode, SimFuzzMode::Off);

    let off_args = [
        "--fuzz-mode",
        "campaign",
        "--fuzz-scenario",
        "test-scen",
        "--fuzz-output",
        "/tmp/simfuzz-cli-test",
        "--fuzz-simfuzz-mode",
        "off",
    ];
    let matches = opts.parse(&off_args).unwrap();
    let parsed = Options::parse(&matches).unwrap();
    assert_eq!(parsed.simfuzz_mode, SimFuzzMode::Off);

    // P1-5: 硬件专用/混合策略模式 `hybrid` 与 `only` 在纯模型模式下（缺少 --executor difftest）必须被拒绝。
    for mode in ["hybrid", "only"] {
        let no_diff = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "test-scen",
            "--fuzz-output",
            "/tmp/simfuzz-cli-test",
            "--fuzz-simfuzz-mode",
            mode,
        ];
        let no_diff_matches = opts.parse(&no_diff).unwrap();
        let err = Options::parse(&no_diff_matches).unwrap_err();
        assert!(err.contains("difftest"), "mode={mode} unexpected error: {err}");
    }

    let bad_args = [
        "--fuzz-mode",
        "campaign",
        "--fuzz-scenario",
        "test-scen",
        "--fuzz-output",
        "/tmp/simfuzz-cli-test",
        "--fuzz-simfuzz-mode",
        "bogus",
    ];
    let bad_matches = opts.parse(&bad_args).unwrap();
    assert!(Options::parse(&bad_matches).is_err());
}

#[test]
fn 链式序列外部标志一律失效且不参与输入去重() {
    let mut sample = example_sample();
    let mut raw = serde_json::to_value(&sample).unwrap();
    raw["shadow"] = json!({"topology":"任意标签","chained_suffix":[[1,2,3,4],[4,3,2,1]],
        "main_certified":true,"chain_certified":true,"actual_certified":true,"installed":true});
    sample = serde_json::from_value(raw).unwrap();
    let key = super::corpus::input_key(&sample);
    let spec = sample.shadow.as_mut().unwrap();
    assert_eq!(
        (spec.main_certified, spec.chain_certified, spec.actual_certified, spec.installed),
        (false, false, false, false)
    );
    spec.main_certified = true;
    spec.chain_certified = true;
    spec.actual_certified = true;
    spec.installed = true;
    assert_eq!(key, super::corpus::input_key(&sample));
    let mut child = example_sample();
    assert!(!super::path_jump::inherit_compatible_shadow(&sample, &mut child, Some(&Riscv64Isa::new())));
    assert!(child.shadow.is_none());
    sample.shadow.as_mut().unwrap().chained_suffix.reverse();
    assert_ne!(key, super::corpus::input_key(&sample));
}

#[test]
fn target_scope_cli_parsing_prefix_matching_and_fail_fast_validation() {
    use super::TargetScope;
    use crate::isarch::resident::ResidentPath;
    use isla_lib::{
        bitvector::b64::B64,
        executor::samples::{SamplePath, Terminal},
        smt::{checkpoint, Config, Context, Solver},
    };

    let mut opts = getopts::Options::new();
    for flag in [
        "fuzz-mode",
        "fuzz-scenario",
        "fuzz-corpus",
        "fuzz-inputs",
        "fuzz-mutations",
        "fuzz-output",
        "fuzz-seed",
        "fuzz-budget",
        "fuzz-producers",
        "fuzz-class-limit",
        "fuzz-control-percent",
        "fuzz-known-bug-policy",
        "difftest-known-bugs",
        "path-cache-read",
    ] {
        opts.optopt("", flag, "", "");
    }
    opts.optmulti("", "fuzz-target-scope", "", "");
    opts.optflag("", "fuzz-certify-all", "");
    for flag in [
        "check-samples",
        "check-samples-judge",
        "judge-resident",
        "judge-resident-out",
        "judge-resident-fast",
        "judge-resident-batch-size",
    ] {
        opts.optflag("", flag, "");
    }

    // 1. 缺省为空：全部子句均在被测范围内。
    let base_args =
        ["--fuzz-mode", "campaign", "--fuzz-scenario", "scope-cli", "--fuzz-output", "/tmp/target-scope-cli-test"];
    let parsed_default = Options::parse(&opts.parse(&base_args).unwrap()).unwrap();
    assert!(parsed_default.target_scope.is_empty());
    assert!(parsed_default.target_scope.matches_clause("zLOAD"));
    assert!(parsed_default.target_scope.matches_clause("zMUL"));

    // 2. 支持逗号分隔与重复传参，且按规范名去重并兼容带/不带 Sail `z` 前缀。
    let multi_args = [
        "--fuzz-mode",
        "campaign",
        "--fuzz-scenario",
        "scope-cli",
        "--fuzz-output",
        "/tmp/target-scope-cli-test",
        "--fuzz-target-scope",
        "LOAD,zSTORE",
        "--fuzz-target-scope",
        "zLOAD",
    ];
    let parsed = Options::parse(&opts.parse(&multi_args).unwrap()).unwrap();
    assert_eq!(parsed.target_scope.specs(), &["LOAD".to_owned(), "zSTORE".to_owned()]);
    assert!(parsed.target_scope.matches_clause("zLOAD"));
    assert!(parsed.target_scope.matches_clause("LOAD"));
    assert!(parsed.target_scope.matches_clause("zSTORE"));
    assert!(parsed.target_scope.matches_clause("STORE"));
    assert!(!parsed.target_scope.matches_clause("zMUL"));
    assert!(!parsed.target_scope.matches_clause("zLOAD_FP"));

    // 3. 空目标项必须立即报错。
    for bad in ["", " , ", "LOAD,,STORE"] {
        let bad_args = [
            "--fuzz-mode",
            "campaign",
            "--fuzz-scenario",
            "scope-cli",
            "--fuzz-output",
            "/tmp/target-scope-cli-test",
            "--fuzz-target-scope",
            bad,
        ];
        assert!(Options::parse(&opts.parse(&bad_args).unwrap()).is_err(), "bad spec={bad:?} should fail");
    }

    // 4. validate_against_paths 对无效目标或仅含 ExecutionError 的目标 fail-fast 报错。
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cp = checkpoint(&mut solver);
    let make_path = |clause_id: &str, sig: u64, terminal: Terminal| -> ResidentPath<B64> {
        ResidentPath {
            coverage: Default::default(),
            clause_id: clause_id.to_owned(),
            signature: sig,
            checkpoint: cp.clone(),
            path: SamplePath {
                terminal,
                pre: Default::default(),
                post: Default::default(),
                result: isla_lib::ir::Val::Unit,
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        }
    };
    let paths = vec![
        make_path("zLOAD", 1, Terminal::Normal),
        make_path("zSTORE", 2, Terminal::Normal),
        make_path("zBROKEN", 3, Terminal::ExecutionError { message: "bad".into(), location: String::new() }),
    ];
    assert!(parsed.target_scope.validate_against_paths(&paths).is_ok());

    let missing_scope = TargetScope::from_specs(["LOAD", "NO_SUCH_CLAUSE"]).unwrap();
    let err = missing_scope.validate_against_paths(&paths).unwrap_err();
    assert!(err.contains("NO_SUCH_CLAUSE"), "unexpected error: {err}");

    let non_exec_scope = TargetScope::from_specs(["BROKEN"]).unwrap();
    let err = non_exec_scope.validate_against_paths(&paths).unwrap_err();
    assert!(err.contains("BROKEN"), "unexpected error: {err}");

    let empty_paths: Vec<ResidentPath<B64>> = Vec::new();
    assert!(parsed.target_scope.validate_against_paths(&empty_paths).is_err());
}
