use super::*;
use crate::isarch::isa::riscv::Riscv64Isa;
use rand::RngCore;
use serde_json::{json, Value};

#[test]
fn feedback_tracks_actual_class_buckets_and_only_unknown_signatures_are_novel() {
    use super::feedback::{CoverageFeedback, Feature};
    let mut feedback = CoverageFeedback::default();
    let mut feature = Feature::example("0", "[0,\"PPN\",\"other\"]");
    assert!(feedback.is_novel(&feature));
    feedback.observe(0, &feature);
    assert!(!feedback.is_novel(&feature));
    feature.mismatch = Some(
        json!({"fields":["cause"],"phase":"execute","filtered":true,"rule_id":"R-XS-001","infrastructure":false,"observation":{"status":{"kind":"completed"}},"mismatch_category":"known_bug"}),
    );
    assert!(!feedback.is_novel(&feature));
    feedback.observe(1, &feature);
    feature.mismatch.as_mut().unwrap()["filtered"] = json!(false);
    feature.mismatch.as_mut().unwrap()["rule_id"] = Value::Null;
    feature.mismatch.as_mut().unwrap()["mismatch_category"] = json!("unknown");
    assert!(feedback.is_novel(&feature));
    feedback.observe(2, &feature);
    assert!(!feedback.is_novel(&feature));
    feature.identity.guard_vector = "1".into();
    assert!(feedback.is_novel(&feature));
}

#[test]
fn feedback_known_bug_guide_or_seed_does_not_occupy_unknown_signature() {
    use super::feedback::{CoverageFeedback, Feature};
    let mut feedback = CoverageFeedback::default();
    let mut known = Feature::example("0", "");
    known.mismatch = Some(json!({
        "fields":["cause"],"phase":"execute","filtered":false,"duplicate":false,"infrastructure":false,"observation":{"status":{"kind":"completed"}},
        "mismatch_category":"known_bug","known_bug_policy":"guide"
    }));
    feedback.observe(0, &known);
    assert_eq!(feedback.summary()["unknown_signatures"], 0);

    let mut unknown = known;
    unknown.mismatch.as_mut().unwrap()["mismatch_category"] = json!("unknown");
    unknown.mismatch.as_mut().unwrap()["known_bug_policy"] = Value::Null;
    assert!(feedback.is_novel(&unknown), "已知缺陷不能阻止同签名的未知分歧入池");
    feedback.observe(1, &unknown);
    assert_eq!(feedback.summary()["unknown_signatures"], 1);
}

#[test]
fn feedback_downweights_only_known_stale_classes_and_rewards_missing_buckets() {
    use super::feedback::{CoverageFeedback, Feature};
    let mut feedback = CoverageFeedback::default();
    let mut known = Feature::example("0", "a");
    let normal = Feature::example("1", "a");
    feedback.observe(0, &known);
    feedback.observe(1, &normal);
    known.mismatch = Some(
        json!({"fields":["cause"],"phase":"execute","filtered":true,"rule_id":"R-XS-001","infrastructure":false,"observation":{"status":{"kind":"completed"}}}),
    );
    feedback.observe(2, &known);
    feedback.end_batch();
    feedback.end_batch();
    assert_eq!(
        (feedback.score(&known), feedback.score(&normal)),
        (0.5694444444444444, 4.555555555555555),
        "降权后的已知类与普通类反馈分数"
    );
    known.buckets.insert("b".into());
    feedback.observe(3, &known);
    assert_eq!(feedback.score(&known), 0.5694444444444444, "疑似已知差异不增加覆盖");
    known.mismatch.as_mut().unwrap()["duplicate"] = json!(true);
    assert!(!feedback.is_novel(&known));
    feedback.observe(4, &known);
    assert_eq!(feedback.score(&known), 0.5694444444444444, "重复 R-XS-001 不增加覆盖分数");
    known.mismatch = None;
    feedback.observe(5, &known);
    assert_eq!(feedback.score(&known), 4.111111111111111, "可信观测新增覆盖后恢复调度分数");
    let previous = feedback.score(&normal);
    let mut more = normal.clone();
    more.buckets.insert("b".into());
    feedback.observe(6, &more);
    assert_eq!(
        (feedback.score(&more), previous),
        (4.111111111111111, 4.555555555555555),
        "最后一轮中更新后的分数与更新前分数"
    );
}

#[test]
fn feedback_scheduler_scores_are_frozen_until_batch_commit() {
    use super::campaign::FeedbackScheduler;
    let mut scheduler = FeedbackScheduler::new(vec![1.0, 4.0], Some(20));
    let batch = scheduler.next_batch(10);
    assert_eq!(batch, scheduler.next_batch(10));
    assert_eq!(batch, [1, 1, 1, 0, 1, 1, 1, 1, 0, 1], "提交前按旧分数分配的调度批次");
    scheduler.on_batch_end(10);
    scheduler.set_scores(vec![8.0, 1.0]);
    let next = scheduler.next_batch(10);
    assert_eq!(next, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "提交后按新分数分配的调度批次");
    scheduler.on_batch_end(10);
    assert!(scheduler.next_batch(1).is_empty());
}

#[test]
fn feedback_infrastructure_without_buckets_is_not_coverage() {
    use super::feedback::{CoverageFeedback, Feature};
    let feedback = CoverageFeedback::default();
    let mut feature = Feature::example("0", "a");
    feature.buckets.clear();
    feature.mismatch = Some(
        json!({"fields":["infrastructure"],"phase":"worker","filtered":false,"rule_id":null,"infrastructure":true}),
    );
    assert!(!feedback.is_novel(&feature));
}

#[test]
fn feedback_excludes_untrusted_buckets_and_preserves_the_next_valid_observation() {
    use super::feedback::{CoverageFeedback, Feature};
    let mut coverage = CoverageFeedback::default();
    let mut feature = Feature::example("0", "a");
    coverage.observe(0, &feature);
    feature.buckets.insert("b".into());
    for (id, finding) in [
        (
            1,
            json!({"fields":["cause"],"phase":"execute","filtered":true,"infrastructure":false,"observation":{"status":{"kind":"completed"}}}),
        ),
        (2, json!({"fields":["infrastructure"],"phase":"worker","filtered":false,"infrastructure":true})),
        (
            3,
            json!({"fields":["cause"],"phase":"execute","filtered":false,"infrastructure":false,"observation":{"status":{"kind":"completed"}},"duplicate":true}),
        ),
    ] {
        feature.mismatch = Some(finding);
        assert!(!coverage.is_novel(&feature), "{id}");
        coverage.observe(id, &feature);
    }
    assert_eq!(coverage.summary()["class_value_buckets"], 1);
    feature.mismatch = None;
    assert!(coverage.is_novel(&feature));
    coverage.observe(4, &feature);
    assert_eq!(coverage.summary()["class_value_buckets"], 2);
}

#[test]
fn feedback_never_credits_allowed_mismatches() {
    use super::feedback::{CoverageFeedback, Feature};
    let mut feedback = CoverageFeedback::default();
    let mut feature = Feature::example("0", "a");
    feedback.observe(0, &feature);
    feature.buckets.insert("b".into());
    for policy in ["filter", "guide", "seed"] {
        feature.mismatch = Some(json!({
            "mismatch_category":"allowed_mismatch","filtered":true,"infrastructure":false,"observation":{"status":{"kind":"completed"}},
            "known_bug_policy":policy
        }));
        assert!(!feedback.is_novel(&feature), "{policy}");
        feedback.observe(1, &feature);
    }
    assert_eq!(feedback.summary()["class_value_buckets"], 1);
}

#[test]
fn campaign_scheduler_rotates_and_balances_class_attempts() {
    let mut scheduler = super::campaign::ClassScheduler::new(3, Some(8));
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    assert_eq!(scheduler.next_batch(2), vec![0, 1]);
    scheduler.on_batch_end(2);
    assert_eq!(scheduler.next_batch(4), vec![2, 0, 1, 2]);
    scheduler.on_batch_end(4);
    assert_eq!(scheduler.next_batch(4), vec![0, 1]);
    scheduler.on_batch_end(2);
    assert!(scheduler.next_batch(1).is_empty());
}

#[test]
fn campaign_schedulers_with_no_budget_continue_across_batches() {
    let mut balanced = super::campaign::ClassScheduler::new(2, None);
    let mut weighted = super::campaign::FeedbackScheduler::new(vec![1.0, 1.0], None);
    for scheduler in [&mut balanced as &mut dyn Scheduler, &mut weighted] {
        for _ in 0..3 {
            assert_eq!(scheduler.next_batch(1000).len(), 1000);
            scheduler.on_batch_end(1000);
        }
    }
}

#[test]
fn campaign_neighbor_distance_precedes_hit_count_and_excludes_other_dags() {
    use super::corpus::ClassIdentity;
    let key = |path, guards: &str| ClassIdentity {
        scenario_config_id: "场景".into(),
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
fn feedback_observes_without_admitting_or_scoring_features() {
    let mut feedback = LogFeedback::default();
    let feature = json!({"任意特征": [1, 2]});
    feedback.observe(3, &feature);
    assert!(!feedback.is_novel(&feature));
    assert_eq!(feedback.score(&feature), 1.0);
    feedback.on_corpus_add(3);
    feedback.on_mismatch(3, &json!({"字段":"x2"}));
    assert_eq!(feedback.rows[0], json!({"sample_id":3,"features":feature}));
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
fn replay_mutator_applies_record_and_rejects_wrong_old_value() {
    let parent = example_sample();
    let mut witness = parent.clone();
    witness.pre_memory[0].value = Some(0x81);
    let mutator = super::replay::ReplayMutator { witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M1","address":4096,"old_value":1,"new_value":129,"bits":[7]});
    let mutant = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(mutant.sample_id, 0);
    assert_eq!(mutant.pre_memory[0].value, Some(129));
    let mut wrong = record;
    wrong["old_value"] = json!(2);
    assert!(std::panic::catch_unwind(|| mutator.mutate(&parent, &wrong, &mut random_stream(0, "场景", 0))).is_err());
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
    let identity = ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: "0".into() };
    let directory = Directory { classes: [(identity, (0, 10))].into_iter().collect() };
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
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: true,
        known_bug_policy: KnownBugPolicy::Filter,
        difftest: None,
    };
    let record = json!({"sample_id":0,"operator":"M1","parent_path_signature":123,"parent_class_id":0});
    let mut certified = sample.clone();
    certified.result = json!({"ctor":"Retire_Success","value":{"unit":true}});
    certified.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}", 0x80001004u64)}));
    certified.post_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    let judged = json!({"path_signature":123,"guard_vector":"0","sample":certified});
    super::report::write(
        &options,
        Some(&Riscv64Isa::new()),
        &directory,
        &[sample],
        &[record],
        &[Some(judged)],
        &mut LogFeedback::default(),
    );
    let ledger: serde_json::Value =
        serde_json::from_reader(std::fs::File::open(output.join("ledger.json")).unwrap()).unwrap();
    assert_eq!(ledger[0]["parent_path_alias"], "P01");
    assert_eq!(ledger[0]["actual_path_alias"], "P01");
    assert_eq!(ledger[0]["judge_cause"], Value::Null);
}

#[test]
fn reconfirm_rejects_changed_path_and_state() {
    let sample = example_sample();
    let output = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/reconfirm");
    std::fs::create_dir_all(&output).unwrap();
    let row = json!({"path_signature":123,"guard_vector":"0","guard_unique":true,"post_unique":true,"sample":sample});
    super::corpus::Directory::reconfirm("场景", &[sample.clone()], &[Some(row.clone())], &output).unwrap();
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

    let directory = super::corpus::Directory::reconfirm("场景", &[sample], &[Some(row)], &output).unwrap();
    assert_eq!(directory.classes.values().collect::<Vec<_>>(), vec![&(0, 10)]);
    let seed_map: Value = serde_json::from_reader(std::fs::File::open(output.join("seed-map.json")).unwrap()).unwrap();
    assert_eq!(
        seed_map,
        json!([{"scene":"场景","identity":{"scenario_config_id":"场景","path_signature":123,"guard_vector":"0"},"path_signature":123,"guard_vector":"0","class_id":0,"source_class_id":3,"corpus_sample_id":10}])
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

    let error =
        super::corpus::Directory::reconfirm("场景", &[first, second], &[Some(first_row), Some(second_row)], &output)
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
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: false,
        known_bug_policy: KnownBugPolicy::Filter,
        difftest: None,
    };

    let (samples, records, _) = super::replay::prepare(&options, &[local], &[source]);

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
            super::corpus::validate_input(&sample, &pre, &shared),
            Err(format!("语料与当前 IR 不兼容，请使用当前 IR 重新导出 corpus：{expected}"))
        );
    }
    sample.pre_registers.insert("pma_regions".into(), json!({"list":[{"struct":{"readable":{"bool":true}}}]}));
    assert_eq!(super::corpus::validate_input(&sample, &pre, &shared), Ok(()));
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
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: true,
        known_bug_policy: KnownBugPolicy::Filter,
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
    let mutator = super::replay::ReplayMutator { witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M2","address":4096,"old_value":2049,"new_value":3073,"ppn":3,"m2_mode":"move","old_page":8192,"new_page":12288});
    let actual = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(actual.pre_memory.last().unwrap().value, Some(9));
    let parent = example_sample();
    let mut witness = parent.clone();
    witness.pre_memory[0].value = Some(33);
    witness.pre_memory[1].value = Some(3);
    let mutator = super::replay::ReplayMutator { witnesses: [(0, witness)].into_iter().collect() };
    let record = json!({"sample_id":0,"operator":"M5","address":4096,"old_value":1,"new_value":801,"free_mask":7});
    let actual = mutator.mutate(&parent, &record, &mut random_stream(0, "场景", 0));
    assert_eq!(actual.pre_memory[0].value, Some(33));
    assert_eq!(actual.pre_memory[1].value, Some(3));
}

#[test]
fn mutation_metadata_identifies_current_corpus_entry() {
    use super::corpus::{ClassIdentity, Directory};
    let identity =
        ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: "01".into() };
    let directory = Directory { classes: [(identity.clone(), (0, 10))].into_iter().collect() };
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
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: true,
        known_bug_policy: KnownBugPolicy::Filter,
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
        &mut LogFeedback::default(),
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
    let identity = ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: "0".into() };
    let directory = Directory { classes: [(identity, (0, 10))].into_iter().collect() };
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
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: true,
        known_bug_policy: KnownBugPolicy::Filter,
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
        &mut LogFeedback::default(),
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
    use crate::isarch::isa::ExpectedOutcome;
    let side = |name, cause| {
        SideObservation::new(
            name,
            ObservedSideOutcome::SyncTrap { cause, tval: None, trap_priv: None, source_priv: None },
        )
    };
    let mut observation = DifftestObservation::from_sides(
        10,
        "dut!=ref".into(),
        Some(&ExpectedOutcome::SyncTrap { cause: 15, tval: None, partial_checks: Default::default() }),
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
