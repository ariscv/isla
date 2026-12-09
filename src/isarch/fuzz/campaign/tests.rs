use super::*;
use crate::isarch::fuzz::LogFeedback;
use crate::isarch::{fuzz::KnownBugPolicy, target::PreStateCtx};
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::SamplePath,
    ir::{Symtab, Val},
    smt::{checkpoint, Config, Context, SmtResult, Solver, Sym},
    source_loc::SourceLoc,
};
use std::{path::Path, time::Duration};

struct NoModel;
impl Executor for NoModel {
    type Input = super::super::classifier::Job;
    type Output = super::super::classifier::Outcome;
    fn submit(&mut self, _: Vec<Self::Input>) {
        panic!("存在常驻路径时应在生产者内判定")
    }
    fn drain(&mut self) -> Vec<Self::Output> {
        panic!("存在常驻路径时应在生产者内判定")
    }
}

fn prepared_for_reassignment(sample_id: u64) -> Prepared {
    let mut sample = super::super::tests::example_sample();
    sample.sample_id = sample_id;
    let row = json!({"sample_id":sample_id,"sample":sample});
    Prepared {
        sample: serde_json::from_value(row["sample"].clone()).unwrap(),
        record: json!({"sample_id":sample_id}),
        judged: Some(row.clone()),
        certificate: Some(row),
        feature: None,
        parent_entry: None,
    }
}

#[test]
fn campaign_reassigns_all_sample_ids_after_out_of_order_completion() {
    let mut prepared = prepared_for_reassignment(9);

    prepared.assign_sample_id(0);

    assert_eq!(prepared.sample.sample_id, 0);
    assert_eq!(prepared.record["sample_id"], 0);
    for row in [prepared.judged.as_ref().unwrap(), prepared.certificate.as_ref().unwrap()] {
        assert_eq!(row["sample_id"], 0);
        assert_eq!(row["sample"]["sample_id"], 0);
    }
}

fn test_schedule(pending: usize) -> CampaignSchedule {
    CampaignSchedule {
        state: Mutex::new(Schedule {
            entries: vec![Vec::new()],
            coverage: CoverageFeedback::default(),
            hits: vec![0],
            weighted: FeedbackScheduler::new(vec![1.0], None),
            baseline: ClassScheduler::new(1, None),
            pending,
            idle_producers: Vec::new(),
        }),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
    }
}

#[test]
fn campaign_disconnect_stops_all_producers_before_exiting_sender() {
    let schedule = test_schedule(0);
    let (sender, receiver) = crossbeam::channel::bounded(1);
    drop(receiver);

    assert!(!send_prepared(&sender, prepared_for_reassignment(9), &schedule));
    assert!(schedule.producer_stop.requested());
    assert_eq!(schedule.producer_stop.reason(), Some("prepared-disconnected"));
}

#[test]
fn campaign_producer_panic_broadcasts_stop_before_join() {
    let schedule = test_schedule(0);
    std::thread::scope(|scope| {
        let producer = scope.spawn(|| {
            let _guard = CampaignStopGuard::new(&schedule, "producer-panic");
            panic!("测试生产者异常");
        });
        wait_until(|| schedule.producer_stop.requested(), "生产者异常后必须先广播停止，避免 join 等待其他生产者");
        assert_eq!(schedule.producer_stop.reason(), Some("producer-panic"));
        assert!(producer.join().is_err());
    });
}

#[test]
fn campaign_stop_wakes_schedule_and_full_prepared_queue() {
    let schedule = test_schedule(0);
    let (prepared_tx, prepared_rx) = crossbeam::channel::bounded(1);
    assert!(prepared_tx.send(prepared_for_reassignment(9)).is_ok());
    let (waiting_tx, waiting_rx) = crossbeam::channel::bounded(0);
    let (sent_tx, sent_rx) = crossbeam::channel::bounded(1);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let state = schedule.state.lock().unwrap();
            waiting_tx.send(()).unwrap();
            let (state, wait_result) = schedule
                .changed
                .wait_timeout_while(state, Duration::from_secs(5), |_| !schedule.producer_stop.requested())
                .unwrap();
            drop(state);
            assert_eq!(wait_result.timed_out(), false);
        });
        scope.spawn(|| {
            sent_tx.send(send_prepared(&prepared_tx, prepared_for_reassignment(10), &schedule)).unwrap();
        });
        waiting_rx.recv().unwrap();
        schedule.stop("测试取消");
        let sent = sent_rx.recv_timeout(Duration::from_secs(5));
        assert_eq!(prepared_rx.recv().unwrap().sample.sample_id, 9);
        drop(prepared_rx);
        assert_eq!(sent, Ok(false));
    });
}

#[test]
fn campaign_prepared_capacity_covers_workers_and_producers() {
    assert_eq!(prepared_capacity(5, 2), 5);
    assert_eq!(prepared_capacity(2, 17), 17);
    assert_eq!(prepared_capacity(1, 4), 4);
    assert_eq!(prepared_capacity(0, 0), 1);
}

#[test]
fn program_stop_notifies_waiters_and_preserves_first_reason() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::program_stop_notifies_waiters_and_preserves_first_reason"
    )) {
        return;
    }
    let mut control = program_control::ProgramControl::install();
    let (sender, receiver) = crossbeam::channel::bounded(1);
    let listener = program_control::StopListener::new(move || sender.send(program_control::reason()).unwrap());
    control.set_timeout(Instant::now() - Duration::from_secs(2), Duration::from_secs(1));
    assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
    assert_eq!(receiver.recv_timeout(Duration::from_secs(5)).unwrap(), Some("program-timeout"));
    drop(listener);
}

// 活动限时和信号是进程级状态，单独运行会安装活动控制的夹具。
fn run_in_program_control_process(test_path: &str) -> bool {
    let (_, name) = test_path.split_once("::").unwrap();
    let args = ["--exact", name, "--nocapture", "--test-threads=1"];
    if std::env::args().skip(1).eq(args) {
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    false
}

#[test]
fn campaign_records_candidate_exhaustion_before_hardware_or_model_judging() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_records_candidate_exhaustion_before_hardware_or_model_judging"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let output = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/candidates-exhausted");
    std::fs::create_dir_all(&output).unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: output.clone(),
        random_seed: 0,
        budget: Some(4),
        fuzz_producers: None,
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: false,
        known_bug_policy: KnownBugPolicy::Filter,
        difftest: None,
    };
    let sample = super::super::tests::example_sample();
    let identity =
        ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: String::new() };
    let directory = Directory { classes: BTreeMap::from([(identity, (0, sample.sample_id))]) };
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let path = ResidentPath {
        signature: 123,
        checkpoint: checkpoint(&mut solver),
        path: SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        },
        records: Vec::new().into(),
        pure_definitions: Vec::new(),
    };
    let shared = SharedState::empty(Symtab::new());
    let execute = || {
        let (samples, records, judged, timing) = run(
            &options,
            std::slice::from_ref(&sample),
            std::slice::from_ref(&sample),
            &directory,
            std::slice::from_ref(&path),
            &[],
            &shared,
            &crate::isarch::target::RV64::default(),
            &mut NoModel,
            1,
        );
        assert_eq!((samples.len(), records.len(), judged.len()), (0, 0, 0));
        timing
    };
    let timing = execute();
    assert_eq!(timing["stop_reason"], "candidates-exhausted");
    assert_eq!(timing["exhausted_requests"], 1);
    assert_eq!(timing["cancelled"], false);

    let mut control = isla_lib::executor::program_control::ProgramControl::install();
    control.set_timeout(Instant::now() - std::time::Duration::from_secs(2), std::time::Duration::from_secs(1));
    let timing = execute();
    assert_eq!(timing["stop_reason"], "program-timeout");
    assert_eq!(timing["stop_signal"], Value::Null);
    assert_eq!(timing["exhausted_requests"], 0);
    assert_eq!(timing["cancelled"], true);
    drop(control);

    let control = isla_lib::executor::program_control::ProgramControl::install();
    unsafe { libc::raise(libc::SIGINT) };
    let timing = execute();
    assert_eq!(timing["stop_reason"], "signal");
    assert_eq!(timing["stop_signal"], "SIGINT");
    assert_eq!(timing["exhausted_requests"], 0);
    assert_eq!(timing["cancelled"], true);
    drop(control);
}

#[test]
fn campaign_reaches_available_class_after_more_than_256_candidate_misses() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_reaches_available_class_after_more_than_256_candidate_misses"
    )) {
        return;
    }
    let timing = check_candidate_history("long-candidate-gap", 258, Some(258), false);
    assert_eq!(timing["exhausted_requests"], 257);
    assert_eq!(timing["stop_reason"], "budget-exhausted");
}

#[test]
fn campaign_exhausts_history_after_its_only_mutant_without_budget() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_exhausts_history_after_its_only_mutant_without_budget"
    )) {
        return;
    }
    let timing = check_candidate_history("history-exhausted", 1, None, false);
    assert_eq!(timing["solver_attempts"], 2);
    assert_eq!(timing["exhausted_requests"], 1);
    assert_eq!(timing["stop_reason"], "candidates-exhausted");
    assert_eq!(timing["cancelled"], false);
}

#[test]
fn campaign_producer_smt_inherits_the_callers_stop_domain() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_producer_smt_inherits_the_callers_stop_domain"
    )) {
        return;
    }
    let _control = program_control::ProgramControl::install();
    let timing = check_candidate_history("stop-during-model-eval", 1, None, true);
    assert_eq!(timing["solver_attempts"], 1);
    assert_eq!(timing["exhausted_requests"], 0);
    assert_eq!(timing["stop_reason"], "signal");
    assert_eq!(timing["stop_signal"], "SIGINT");
    assert_eq!(timing["cancelled"], true);
}

struct StopOnModelEvaluation {
    pre_state: PreStateCtx<B64>,
    bindings: [(String, Sym); 1],
}

impl Target<B64> for StopOnModelEvaluation {
    fn arch_name(&self) -> &'static str {
        "测试"
    }
    fn xlen_name(&self) -> &'static str {
        "测试"
    }
    fn xlen(&self) -> &'static str {
        "64"
    }
    fn reg_list(&self) -> Vec<String> {
        Vec::new()
    }
    fn pre_state(&self) -> &PreStateCtx<B64> {
        &self.pre_state
    }
    fn pre_state_mut(&mut self) -> &mut PreStateCtx<B64> {
        &mut self.pre_state
    }
    fn model_bindings(&self) -> &[(String, Sym)] {
        assert_eq!(unsafe { libc::raise(libc::SIGINT) }, 0);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Error(SmtError::ProgramStopped));
        &self.bindings
    }
}

fn check_candidate_history(case: &str, class_count: u64, budget: Option<usize>, stop_on_model: bool) -> Value {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit").join(case);
    std::fs::create_dir_all(&output).unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output,
        random_seed: 0,
        budget,
        fuzz_producers: Some(1),
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: false,
        known_bug_policy: KnownBugPolicy::Filter,
        difftest: None,
    };
    let shared = SharedState::empty(Symtab::new());
    let context = Context::new(Config::new());
    let (mut corpus, mut paths, mut facts) = (Vec::new(), Vec::new(), Vec::new());
    let mut classes = BTreeMap::new();
    for id in 0..class_count {
        let mut solver = Solver::<B64>::new(&context);
        let value = if id == class_count - 1 {
            Val::Symbolic(solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown()))
        } else {
            Val::Bool(false)
        };
        let selector = B64::new(id, 9);
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("selector".into(), Val::Bits(selector)), ("value".into(), value.clone())]),
            post: BTreeMap::new(),
            result: value,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        facts.push(FastFacts::analyze(&path, &mut solver, &[]).unwrap());
        paths.push(ResidentPath {
            signature: id,
            checkpoint: checkpoint(&mut solver),
            path,
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        });
        let mut sample = super::super::tests::example_sample();
        sample.sample_id = id;
        sample.path_signature = id;
        sample.pre_memory.clear();
        sample.pre_registers = BTreeMap::from([
            ("selector".into(), json!({"bits":format!("{id:09b}")})),
            ("value".into(), json!({"bool":false})),
        ]);
        corpus.push(sample);
        let identity = ClassIdentity {
            scenario_config_id: options.scenario.clone(),
            path_signature: id,
            guard_vector: String::new(),
        };
        classes.insert(identity, (0, id));
    }
    let Val::Symbolic(symbol) = paths.last().unwrap().path.result else {
        panic!("最后一条路径必须有可变异的父本")
    };
    let normal_target = crate::isarch::target::RV64::default();
    let stopping_target = StopOnModelEvaluation { pre_state: PreStateCtx::new(), bindings: [("value".into(), symbol)] };
    let target: &dyn Target<B64> = if stop_on_model { &stopping_target } else { &normal_target };
    let (samples, records, _, timing) =
        run(&options, &corpus, &corpus, &Directory { classes }, &paths, &facts, &shared, target, &mut NoModel, 1);
    if stop_on_model {
        assert!(samples.is_empty());
        assert!(records.is_empty());
    } else {
        assert_eq!(samples.len(), 1);
        assert_eq!(samples[0].pre_registers["value"], json!({"bool":true}));
        assert_eq!(records[0]["parent_sample_id"], class_count - 1);
    }
    timing
}

fn wait_until(mut ready: impl FnMut() -> bool, message: &str) {
    let started = Instant::now();
    while !ready() {
        assert!(started.elapsed() < Duration::from_secs(8), "{message}");
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn lines(path: &Path) -> Vec<Value> {
    std::fs::read_to_string(path).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

pub(in crate::isarch::fuzz) fn write_golden_reports(output: &Path, samples: Vec<Sample>, observations: Vec<Value>) {
    let _signal_lock = difftest::SIGNAL_TEST_LOCK.lock().unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "黄金回归".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: output.to_path_buf(),
        random_seed: 0,
        budget: None,
        fuzz_producers: None,
        class_limit: None,
        control_percent: 0,
        certify_all: false,
        feedback: false,
        known_bug_policy: KnownBugPolicy::Filter,
        difftest: None,
    };
    let identity =
        ClassIdentity { scenario_config_id: options.scenario.clone(), path_signature: 123, guard_vector: "0".into() };
    let directory = Directory { classes: BTreeMap::from([(identity.clone(), (0, 0))]) };
    let schedule = test_schedule(samples.len());
    let mut feedback = LogFeedback::default();
    let mut results = Results {
        samples: Vec::new(),
        records: Vec::new(),
        judged: Vec::new(),
        certificates: Vec::new(),
        parent_entries: Vec::new(),
        mutant_buckets: BTreeSet::new(),
        observations: Vec::new(),
        corpus_log: BufWriter::new(std::fs::File::create(output.join("corpus-added.jsonl")).unwrap()),
        difftest: DifftestResults::default(),
    };
    let (sender, prepared) = crossbeam::channel::unbounded();
    for sample in samples {
        let row = json!({"sample_id":sample.sample_id,"sample":sample,"path_signature":123,"guard_vector":"0"});
        sender
            .send(Prepared {
                sample,
                record: json!({"operator":"given","actual_certified":true,"actual_identity":identity}),
                judged: Some(row.clone()),
                certificate: Some(row),
                feature: Some(Feature { identity: identity.clone(), ..Feature::example("0", "访存") }),
                parent_entry: None,
            })
            .unwrap();
    }
    drop(sender);

    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (mut hardware, submissions) = DifftestExecutor::with_mock_observations(observations);
    results.receive_hardware(&options, &[identity], &schedule, &mut hardware, prepared, 1);
    drop(hardware);
    assert_eq!(
        submissions.into_iter().map(|(index, sample)| (index, sample.sample_id)).collect::<Vec<_>>(),
        [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)]
    );
    results.difftest.write_summary(output);
    super::super::report::write(
        &options,
        Some(&isa),
        &directory,
        &results.samples,
        &results.records,
        &results.judged,
        &mut feedback,
    );
}

#[test]
fn root_cause_groups_merge_distinct_pte_keys() {
    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/root-cause-groups");
    std::fs::create_dir_all(&output).unwrap();
    let key = json!({"isla_cause":5,"dut_cause":13,"ref_cause":13,"isla_consistent_side":"nemu","known_rule":null,
        "leaf_level":2,"leaf_rsw60t59b_nonzero":true,"leaf_pa_region":"hole"});
    let mut results = DifftestResults::default();
    for pte in ["0x0123456789abcdef", "0xfedcba9876543210"] {
        let mut verdict = super::super::platform::MismatchVerdict { group_key: key.clone(), ..Default::default() };
        verdict.details.insert("ptes".into(), json!([{"value":pte}]));
        results.record_root_cause_group(&verdict, 7);
    }
    assert_eq!(results.groups.len(), 0);
    assert_eq!(results.root_cause_groups.len(), 1);
    results.write_summary(&output);
    let summary: Value =
        serde_json::from_reader(std::fs::File::open(output.join("findings-summary.json")).unwrap()).unwrap();
    assert_eq!(summary["groups"].as_array().unwrap().len(), 0);
    assert_eq!(summary["root_cause_groups"].as_array().unwrap().len(), 1);
    assert_eq!(summary["root_cause_groups"][0]["count"], 2);
}

#[test]
fn no_feedback_rotates_among_entries_in_the_same_class() {
    let sample = super::super::tests::example_sample();
    let entries = [2, 0, 0]
        .into_iter()
        .enumerate()
        .map(|(index, selections)| CorpusEntry {
            sample: sample.clone(),
            feature: Feature::example("0", ""),
            input_id: format!("entry:{index}"),
            origin: "initial",
            selections,
            children_executed: 0,
            children_novel_buckets: 0,
            children_known_bugs: 0,
            children_new_disagreements: 0,
        })
        .collect::<Vec<_>>();
    assert_eq!(select_corpus_entry(&entries, None, |_| true), Some(1));
    let mut entries = entries;
    entries[1].selections += 1;
    assert_eq!(select_corpus_entry(&entries, None, |_| true), Some(2));
}

#[test]
fn corpus_lineage_groups_known_bug_seed_entry_and_children() {
    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/corpus-lineage");
    std::fs::create_dir_all(&output).unwrap();
    let identity = ClassIdentity { scenario_config_id: "场景".into(), path_signature: 7, guard_vector: "0".into() };
    let entry = CorpusEntry {
        sample: super::super::tests::example_sample(),
        feature: Feature::example("0", ""),
        input_id: "mutant:7".into(),
        origin: "known_bug_seed",
        selections: 2,
        children_executed: 0,
        children_novel_buckets: 0,
        children_known_bugs: 0,
        children_new_disagreements: 0,
    };
    let mut schedule = Schedule {
        entries: vec![vec![entry]],
        coverage: CoverageFeedback::default(),
        hits: vec![0],
        weighted: FeedbackScheduler::new(vec![1.0], None),
        baseline: ClassScheduler::new(1, None),
        pending: 0,
        idle_producers: Vec::new(),
    };
    let known_bug = Feature {
        identity: identity.clone(),
        buckets: ["known".into()].into_iter().collect(),
        potential: 2,
        mismatch: Some(
            json!({"mismatch_category":"known_bug","infrastructure":false,"observation":{"status":{"kind":"completed"}},"duplicate":false}),
        ),
    };
    record_child_lineage(&mut schedule, Some((0, 0)), Some(&known_bug));
    schedule.coverage.observe(0, &known_bug);
    let new_disagreement = Feature {
        identity: identity.clone(),
        buckets: ["unknown".into()].into_iter().collect(),
        potential: 2,
        mismatch: Some(
            json!({"mismatch_category":"unknown","infrastructure":false,"observation":{"status":{"kind":"completed"}},"duplicate":false}),
        ),
    };
    record_child_lineage(&mut schedule, Some((0, 0)), Some(&new_disagreement));
    schedule.coverage.observe(1, &new_disagreement);

    write_corpus_lineage(&output, &schedule.entries);

    let summary: Value =
        serde_json::from_reader(std::fs::File::open(output.join("corpus-lineage.json")).unwrap()).unwrap();
    let seed = summary["origins"].as_array().unwrap().iter().find(|group| group["origin"] == "known_bug_seed").unwrap();
    assert_eq!(seed["entries"], 1);
    assert_eq!(seed["entries_selected"], 1);
    assert_eq!(seed["total_selections"], 2);
    assert_eq!(seed["children_executed"], 2);
    assert_eq!(seed["children_novel_buckets"], 2);
    assert_eq!(seed["children_known_bugs"], 1);
    assert_eq!(seed["children_new_disagreements"], 1);
}

#[test]
fn corpus_lineage_does_not_count_fast_path_miss() {
    let mut schedule = Schedule {
        entries: vec![vec![CorpusEntry {
            sample: super::super::tests::example_sample(),
            feature: Feature::example("0", ""),
            input_id: "initial:0".into(),
            origin: "initial",
            selections: 1,
            children_executed: 0,
            children_novel_buckets: 0,
            children_known_bugs: 0,
            children_new_disagreements: 0,
        }]],
        coverage: CoverageFeedback::default(),
        hits: vec![0],
        weighted: FeedbackScheduler::new(vec![1.0], None),
        baseline: ClassScheduler::new(1, None),
        pending: 0,
        idle_producers: Vec::new(),
    };

    record_child_lineage(&mut schedule, Some((0, 0)), None);

    assert_eq!(schedule.entries[0][0].children_executed, 0);
}

#[test]
fn corpus_lineage_does_not_count_recorded_control() {
    let identity = ClassIdentity { scenario_config_id: "场景".into(), path_signature: 7, guard_vector: "0".into() };
    let mut schedule = Schedule {
        entries: vec![vec![CorpusEntry {
            sample: super::super::tests::example_sample(),
            feature: Feature::example("0", ""),
            input_id: "initial:0".into(),
            origin: "initial",
            selections: 0,
            children_executed: 0,
            children_novel_buckets: 0,
            children_known_bugs: 0,
            children_new_disagreements: 0,
        }]],
        coverage: CoverageFeedback::default(),
        hits: vec![0],
        weighted: FeedbackScheduler::new(vec![1.0], None),
        baseline: ClassScheduler::new(1, None),
        pending: 0,
        idle_producers: Vec::new(),
    };
    let feature = Feature { identity, buckets: ["bucket".into()].into_iter().collect(), potential: 1, mismatch: None };

    record_child_lineage(&mut schedule, None, Some(&feature));

    assert_eq!(schedule.entries[0][0].children_executed, 0);
}

#[test]
fn rule_counts_include_known_bug_under_all_policies() {
    let mut results = DifftestResults::default();
    for (policy, filtered) in [("filter", true), ("guide", false), ("seed", false)] {
        results.record_finding(&json!({
            "mismatch_category":"known_bug","known_bug_policy":policy,"filtered":filtered,
            "duplicate":false,"infrastructure":false,"observation":{"status":{"kind":"completed"}},"rule_id":"R-XS-001"
        }));
    }
    assert_eq!(results.rules["R-XS-001"], 3);
    assert_eq!(results.filtered, 1);
}

struct TestModel<'a> {
    rows: Vec<super::super::classifier::Outcome>,
    calls: Vec<(u64, bool)>,
    result: Value,
    fast_result: Option<Value>,
    output: &'a Path,
    streaming: bool,
    cancel: Option<(&'static str, &'a mut isla_lib::executor::program_control::ProgramControl)>,
}

impl Executor for TestModel<'_> {
    type Input = super::super::classifier::Job;
    type Output = super::super::classifier::Outcome;

    fn submit(&mut self, batch: Vec<Self::Input>) {
        for (index, mut sample, certify) in batch {
            self.calls.push((sample.sample_id, certify));
            match (&mut self.cancel, sample.sample_id, certify) {
                (None, 2, true) if self.streaming => {
                    wait_until(
                        || {
                            ["difftest-results.jsonl", "corpus-added.jsonl"].iter().all(|name| {
                                std::fs::read_to_string(self.output.join(name)).is_ok_and(|text| text.ends_with('\n'))
                            })
                        },
                        "第 2 号输入认证时，第 1 号硬件结果与语料接纳应已落盘",
                    );
                    assert_eq!(lines(&self.output.join("difftest-results.jsonl"))[0]["sample_id"], 1);
                    assert_eq!(lines(&self.output.join("corpus-added.jsonl"))[0]["input_id"], "mutant:1");
                }
                (Some((reason, control)), 3, true) => {
                    wait_until(
                        || (0..2).all(|id| self.output.join(format!("difftest/input-{id:06}/child.pid")).exists()),
                        "取消时应有两条已启动的硬件输入",
                    );
                    if *reason == "program-timeout" {
                        control.set_timeout(Instant::now() - Duration::from_secs(2), Duration::from_secs(1));
                    } else {
                        assert_eq!(unsafe { libc::raise(libc::SIGINT) }, 0);
                    }
                }
                _ => (),
            }
            sample.result = if certify {
                self.result.clone()
            } else {
                self.fast_result.clone().unwrap_or_else(|| self.result.clone())
            };
            sample.post_memory.clone_from(&sample.pre_memory);
            self.rows.push((index, Some(json!({"sample":sample,"path_signature":123,"guard_vector":""}))));
        }
    }

    fn drain(&mut self) -> Vec<Self::Output> {
        std::mem::take(&mut self.rows)
    }
}

#[test]
fn campaign_persists_fast_results_and_refills_before_the_slow_result() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_persists_fast_results_and_refills_before_the_slow_result"
    )) {
        check_hardware_campaign(None, 1, None, 1, true, KnownBugPolicy::Filter, false, false);
    }
}

#[test]
fn campaign_drains_only_dispatched_inputs_on_timeout_or_signal() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_drains_only_dispatched_inputs_on_timeout_or_signal"
    )) {
        check_hardware_campaign(Some("program-timeout"), 1, None, 1, true, KnownBugPolicy::Filter, false, false);
        check_hardware_campaign(Some("signal"), 1, None, 1, true, KnownBugPolicy::Filter, false, false);
    }
}

#[test]
fn campaign_multi_producer_budget_uses_continuous_sample_ids() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_multi_producer_budget_uses_continuous_sample_ids"
    )) {
        check_hardware_campaign(None, 2, Some(4), 4, false, KnownBugPolicy::Filter, false, false);
    }
}

#[test]
fn campaign_known_bug_guide_preserves_feedback_and_seed_adds_one_entry() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_known_bug_guide_preserves_feedback_and_seed_adds_one_entry"
    )) {
        check_hardware_campaign(None, 1, None, 1, false, KnownBugPolicy::Guide, false, false);
        check_hardware_campaign(None, 1, None, 1, false, KnownBugPolicy::Seed, false, false);
    }
}

#[test]
#[should_panic(expected = "快档与认证档结果不同")]
fn campaign_certify_all_compares_fast_and_certified_results() {
    check_hardware_campaign(None, 1, None, 1, false, KnownBugPolicy::Filter, true, true);
}

struct MockCampaignRunner {
    worker: std::path::PathBuf,
    policy: KnownBugPolicy,
}

impl super::super::platform::PlatformRunner for MockCampaignRunner {
    fn emit_case(
        &self,
        _: &crate::isarch::isa::GeneratedCase,
    ) -> Result<super::super::platform::runners::PreparedCase, crate::isarch::isa::CaseGenerationError> {
        Ok(super::super::platform::runners::PreparedCase {
            assembly: ".text\n.globl _start\n_start: nop\n".into(),
            linker: "ENTRY(_start)\nSECTIONS { .text 0x80000000 : { *(.text) } }\n".into(),
            linker_name: "test.ld",
            gcc_flags: &[],
        })
    }

    fn verify_elf(
        &self,
        _: &super::super::platform::runners::BuiltArtifact,
        _: &crate::isarch::isa::GeneratedCase,
    ) -> Result<(), String> {
        Ok(())
    }

    fn execute(
        &self,
        sample: &Sample,
        case: &crate::isarch::isa::GeneratedCase,
        _: &super::super::platform::runners::BuiltArtifact,
        directory: &Path,
        stop: &std::sync::atomic::AtomicBool,
    ) -> Result<super::super::platform::runners::ExecutionResult, String> {
        use super::super::platform::{
            observation::{MismatchCategory, ObservedSideOutcome, RunStatus},
            runners::{process::run_command, ExecutionResult},
            DifftestObservation, SideObservation,
        };
        let log_path = directory.join("emu.log");
        let log = std::fs::File::create(&log_path).unwrap();
        let mut command = std::process::Command::new("python3");
        command
            .arg(&self.worker)
            .arg(sample.sample_id.to_string())
            .current_dir(directory)
            .stdout(log.try_clone().unwrap())
            .stderr(log);
        let outcome = run_command(&mut command, Some(stop), Duration::from_secs(8))?;
        let trap = |name, cause, tval| {
            SideObservation::new(
                name,
                ObservedSideOutcome::SyncTrap { cause, tval, trap_priv: None, source_priv: None },
            )
        };
        let (dut, reference, bucket, status) = if outcome.cancelled {
            let side = |name| SideObservation::unobserved(name, "execute", "批次取消");
            (side("DUT"), side("REF"), "cancelled", RunStatus::Cancelled)
        } else {
            assert_eq!(outcome.code(), Some(7));
            (trap("DUT", 5, None), trap("REF", 13, Some(0x20000000)), "dut!=ref", RunStatus::Completed)
        };
        let mut observation = DifftestObservation::from_sides(
            sample.sample_id,
            bucket.into(),
            Some(&case.expected),
            dut,
            reference,
            status,
        );
        if !outcome.cancelled && std::fs::read_to_string(directory.join("known.json")).unwrap() == "true" {
            observation.mismatch.category = MismatchCategory::KnownBug;
            observation.mismatch.filtered = self.policy == KnownBugPolicy::Filter;
            observation.mismatch.rule_id = Some("R-XS-001".into());
            observation.mismatch.details.insert("policy".into(), json!(self.policy));
        }
        observation.evidence = outcome.evidence().as_object().unwrap().clone();
        observation.evidence.extend(json!({"phase":"execute","reason":"cause","log":log_path,"elf_sha256":"相同的测试程序","log_complete":true})
            .as_object().unwrap().clone());
        Ok(ExecutionResult { observation })
    }
}

fn check_hardware_campaign(
    cancel: Option<&'static str>,
    threads: usize,
    fuzz_producers: Option<usize>,
    expected_producers: usize,
    streaming: bool,
    known_bug_policy: KnownBugPolicy,
    certify_all: bool,
    disagree_between_fast_and_certified: bool,
) {
    use super::super::{
        golden_regression::certify_fixture,
        io,
        platform::{Platform, PlatformConfig},
    };
    use crate::isarch::isa::riscv::Riscv64Isa;
    let mut control = isla_lib::executor::program_control::ProgramControl::install();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("output/fuzz-unit/stream-{nonce}"));
    std::fs::create_dir_all(&output).unwrap();
    let worker = output.join("fake.py");
    std::fs::write(
        &worker,
        r#"import json,pathlib,signal,subprocess,sys,time
d=pathlib.Path.cwd()
root=d.parent.parent
i=int(sys.argv[1])
policy=(root/'policy').read_text()
if (root/'stop').exists():
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 c=subprocess.Popen([sys.executable,'-c','import time;time.sleep(300)'],start_new_session=True)
 print('已启动\n标准错误',file=sys.stderr,flush=True)
 (d/'child.tmp').write_text(str(c.pid))
 (d/'child.tmp').rename(d/'child.pid')
 time.sleep(300)
if i==0:
 while '"sample_id":2' not in (root/'difftest-results.jsonl').read_text():time.sleep(.01)
print("标准输出",flush=True)
print("标准错误",file=sys.stderr,flush=True)
known=(i==1) if policy=="seed" else (i==2)
(d/"known.json").write_text(json.dumps(known))
sys.exit(7)
"#,
    )
    .unwrap();
    let policy = match known_bug_policy {
        KnownBugPolicy::Filter => "filter",
        KnownBugPolicy::Guide => "guide",
        KnownBugPolicy::Seed => "seed",
    };
    std::fs::write(output.join("policy"), policy).unwrap();
    if cancel.is_some() {
        std::fs::write(output.join("stop"), "").unwrap();
    }
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut parent: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    for region in parent.pre_registers.get_mut("pma_regions").unwrap()["list"].as_array_mut().unwrap() {
        region["struct"]["attributes"]["struct"]["atomic_support"] = json!({"enum":"AMONone"});
    }
    certify_fixture(&mut parent, 0x0000b103);
    let config_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let config = Arc::new(PlatformConfig::load(&config_path, None).unwrap().unwrap());
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let platform = Platform::new(
        config,
        Arc::new(Riscv64Isa::with_replay(replay)),
        Arc::new(MockCampaignRunner { worker, policy: known_bug_policy }),
    )
    .unwrap();
    parent.path_signature = 123;
    parent.class_id = Some(0);
    let mut witness = parent.clone();
    witness.sample_id = 0;
    witness.pre_memory[0].value = Some(1);
    let inputs = output.join("control.jsonl");
    let mutations = output.join("control.json");
    io::write_lines(&inputs, &[witness]);
    io::write_json(
        &mutations,
        &json!([{"sample_id":0,"operator":"M1","address":2149580800u64,"old_value":0x6cd8d05321u64,"new_value":0x6cd8d05301u64,"bits":[5],
            "parent_path_signature":123,"parent_class_id":0}]),
    );
    let options = Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: None,
        inputs: Some(inputs),
        mutations: Some(mutations),
        output: output.clone(),
        random_seed: 0,
        budget: Some(if cancel.is_some() { 6 } else { 3 }),
        fuzz_producers,
        class_limit: None,
        control_percent: 100,
        certify_all,
        feedback: true,
        known_bug_policy,
        difftest: Some(Selection { platform: Arc::new(platform), workers: 2 }),
    };
    let identity =
        ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: String::new() };
    let directory = Directory { classes: BTreeMap::from([(identity, (0, parent.sample_id))]) };
    let mut model = TestModel {
        rows: Vec::new(),
        calls: Vec::new(),
        result: parent.result.clone(),
        fast_result: disagree_between_fast_and_certified.then(|| Value::String("快档结果".into())),
        output: &output,
        streaming,
        cancel: cancel.map(|reason| (reason, &mut control)),
    };
    let shared = SharedState::<B64>::empty(Symtab::new());
    let (samples, records, judged, timing) = run(
        &options,
        std::slice::from_ref(&parent),
        std::slice::from_ref(&parent),
        &directory,
        &[],
        &[],
        &shared,
        &crate::isarch::target::RV64::default(),
        &mut model,
        threads,
    );
    let rows = lines(&output.join("difftest-results.jsonl"));
    if cancel.is_none() && threads == 1 && streaming {
        assert_eq!(model.calls, vec![(0, true), (1, true), (2, true)]);
    }
    let ids = rows.iter().map(|row| row["sample_id"].as_u64().unwrap()).collect::<Vec<_>>();
    assert_eq!(timing["stop_reason"], cancel.unwrap_or("budget-exhausted"));
    assert_eq!(timing["stop_signal"], if cancel == Some("signal") { json!("SIGINT") } else { Value::Null });
    assert_eq!(timing["cancelled"], cancel.is_some());
    assert_eq!(timing["producers"], expected_producers);
    assert_eq!(timing["prepared_capacity"], if expected_producers == 1 { 2 } else { expected_producers });
    let executed = if cancel.is_some() { 2 } else { 3 };
    assert_eq!((samples.len(), records.len(), judged.len(), rows.len()), (executed, executed, executed, executed));
    assert_eq!(
        samples.iter().map(|sample| sample.sample_id).collect::<Vec<_>>(),
        (0..executed as u64).collect::<Vec<_>>()
    );
    let read_summary =
        |name| -> Value { serde_json::from_reader(std::fs::File::open(output.join(name)).unwrap()).unwrap() };
    assert_eq!(read_summary("findings-summary.json")["executed"], executed);
    let feedback = read_summary("feedback-summary.json");
    assert_eq!(feedback["mode"], "coverage");
    assert_eq!(feedback["initial"]["class_value_buckets"], 42);
    assert_eq!(feedback["initial"]["classes"][0]["potential"], 204);
    let expected_corpus_added = if cancel.is_some() {
        0
    } else if known_bug_policy == KnownBugPolicy::Seed {
        2
    } else {
        1
    };
    assert_eq!(feedback["final"]["corpus_added"], expected_corpus_added);
    assert_eq!(std::fs::read_dir(output.join("difftest")).unwrap().count(), executed);
    for row in &rows {
        let id = row["sample_id"].as_u64().unwrap() as usize;
        assert_eq!(row["sample"], judged[id].as_ref().unwrap()["sample"]);
        assert_eq!(records[id]["actual_certified"], true);
        assert_eq!(row["log_complete"], true);
        let log = std::fs::read_to_string(row["log"].as_str().unwrap()).unwrap();
        if cancel.is_some() {
            assert_eq!(row["bucket"], "cancelled");
            assert_eq!(row["exit_code"], Value::Null);
            assert_eq!(row["signal"], 9);
            assert_eq!(row["terminated"], true);
            assert_eq!(log, "已启动\n标准错误\n");
            let pid = std::fs::read_to_string(output.join(format!("difftest/input-{id:06}/child.pid")))
                .unwrap()
                .parse::<i32>()
                .unwrap();
            assert_eq!(unsafe { libc::kill(pid, 0) }, -1);
        } else {
            assert_eq!(row["exit_code"], 7);
            assert_eq!(row["terminated"], false);
            assert_eq!(log, "标准输出\n标准错误\n");
        }
    }
    if cancel.is_some() {
        assert_eq!(ids.into_iter().collect::<BTreeSet<_>>(), BTreeSet::from([0, 1]));
    } else {
        assert_eq!(ids, vec![1, 2, 0]);
        let observations = lines(&output.join("feedback-observations.jsonl"));
        assert_eq!(observations[0]["novel"], true);
        let known = observations
            .iter()
            .find(|observation| observation["feature"]["mismatch"]["mismatch_category"] == "known_bug")
            .unwrap();
        assert_eq!(known["feature"]["mismatch"]["rule_id"], "R-XS-001");
        assert_eq!(known["feature"]["mismatch"]["known_bug_policy"], policy);
        assert_eq!(feedback["final"]["classes"][0]["known"], usize::from(known_bug_policy == KnownBugPolicy::Filter));
        let summary = read_summary("findings-summary.json");
        assert_eq!(summary["known_bugs"], 1);
        assert_eq!(summary["allowed_mismatches"], 0);
        assert_eq!(summary["new_disagreements"], 1);
        assert_eq!(lines(&output.join("corpus-added.jsonl")).len(), expected_corpus_added);
        if known_bug_policy == KnownBugPolicy::Seed {
            assert_eq!(lines(&output.join("corpus-added.jsonl"))[0]["input_id"], "mutant:1");
            assert_eq!(lines(&output.join("corpus-added.jsonl"))[1]["input_id"], "mutant:2");
            assert_eq!(lines(&output.join("corpus-added.jsonl"))[0]["origin"], "known_bug_seed");
            let lineage = read_summary("corpus-lineage.json");
            let seed = lineage["origins"]
                .as_array()
                .unwrap()
                .iter()
                .find(|group| group["origin"] == "known_bug_seed")
                .unwrap();
            assert_eq!(seed["entries"], 1);
            assert_eq!(seed["total_selections"], 0);
            assert_eq!(seed["children_executed"], 0);
        }
    }
    drop(control);
}
