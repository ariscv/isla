use super::*;
use crate::isarch::{
    fuzz::platform::{
        observation::{MismatchCategory, ObservedSideOutcome, RunStatus},
        SideObservation,
    },
    isa::{ExpectedOutcome, Privilege},
};

pub(in crate::isarch::fuzz) fn mock_comparison(index: usize, sample_id: u64, bucket: &str) -> DifftestObservation {
    let trap = |name, cause| {
        SideObservation::new(
            name,
            ObservedSideOutcome::SyncTrap { cause, tval: None, trap_priv: None, source_priv: None },
        )
    };
    let expected = ExpectedOutcome::SyncTrap {
        cause: 13,
        tval: None,
        source_privilege: Privilege::User,
        partial_checks: Default::default(),
    };
    let (dut, reference, status) = match bucket {
        "agree" => (trap("DUT", 13), trap("REF", 13), RunStatus::Completed),
        "dut!=ref" => (trap("DUT", 5), trap("REF", 13), RunStatus::Completed),
        "cancelled" => (
            SideObservation::unobserved("DUT", "execute", "批次取消"),
            SideObservation::unobserved("REF", "execute", "批次取消"),
            RunStatus::Cancelled,
        ),
        _ => panic!("替身分桶无效：{bucket}"),
    };
    let mut observation =
        DifftestObservation::from_sides(sample_id, bucket.into(), Some(&expected), dut, reference, status);
    observation
        .evidence
        .extend([("phase".into(), json!("execute")), ("elf_sha256".into(), json!(format!("elf-{index}")))]);
    observation
}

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
            input_rx: None,
            built_tx: None,
            built_rx: None,
            output_tx: None,
            output,
            pending: 0,
            stop: Arc::new(AtomicBool::new(false)),
            core_pool: None,
            build_fn: None,
            sim_fn: None,
            build_workers: Vec::new(),
            sim_workers: vec![worker],
            cancellation: CampaignCancellation::new(),
            subreaper,
        }
    }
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
    let mut packet = ExecutionResult::new(1, mock_comparison(1, 1, "dut!=ref"));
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
            let mut observation = mock_comparison(index, sample.sample_id, "dut!=ref");
            observation.mismatch.category = MismatchCategory::KnownBug;
            observation.mismatch.rule_id = Some("fixture".into());
            observation.mismatch.details.insert("policy".into(), json!("seed"));
            let packet = ExecutionResult::new(index, observation);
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
    parent.pre_memory.clear();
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
    assert_eq!(row["new_coverage"], 3);
    assert_eq!(row["feature"]["buckets"], json!(["cause:2", "outcome:Illegal_Instruction", "privilege:User"]));
    assert_eq!(super::super::io::read_lines::<Value>(&root.join("difftest-results.jsonl")).count(), 0);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn invalid_attempts_do_not_consume_alu_novelty_or_rounds_across_journal_batches() {
    use super::super::{campaign::tests::record_sample_feedback, io::read_lines};
    let root = std::env::temp_dir().join(format!("alu-feedback-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    parent.clause_id = "ADDI".into();
    parent.pre_memory.clear();
    parent.result = json!({"ctor":"Retire_Success","value":{"unit":true}});
    parent.post_registers.insert("nextPC".into(), json!({"bits":format!("{:064b}",0x1004)}));
    parent.post_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    parent.pre_registers.insert("$encoding".into(), json!({"bits":"00000000000100001000000100010011"}));
    parent.pre_registers.insert("x1".into(), json!({"bits":"0".repeat(64)}));
    let cases = (1..=257)
        .map(|index| {
            let mut child = parent.clone();
            child.sample_id = index as u64;
            child.pre_registers.insert("x1".into(), json!({"bits":"1".repeat(64)}));
            let mut observation = mock_comparison(index, child.sample_id, "agree");
            if index <= 255 {
                observation.agree = false;
                observation.status = if index % 2 == 1 {
                    RunStatus::Unreplayable("不可回放".into())
                } else {
                    RunStatus::InfraError("执行中断".into())
                };
            }
            (child, Some(ExecutionResult::new(index, observation)))
        })
        .collect();
    record_sample_feedback(&root, &parent, cases, "model_semantic".parse().unwrap());
    let summary = |name| -> Value { serde_json::from_reader(std::fs::File::open(root.join(name)).unwrap()).unwrap() };
    let feedback = summary("feedback-summary.json");
    assert_eq!(feedback["attempts"], 257);
    assert_eq!(feedback["completed_samples"], 2);
    assert_eq!(feedback["rounds"], 2);
    assert_eq!(feedback["stalled"], 1);
    assert_eq!(feedback["corpus_added"], 1);
    let findings = summary("findings-summary.json");
    assert_eq!(findings["unreplayable"], 128);
    assert_eq!(findings["infrastructure_failures"], 127);
    assert_eq!(findings["executed"], 2);
    assert_eq!(
        read_lines::<Value>(&root.join("feedback-state.jsonl")).filter(|row| row["sample_id"].is_u64()).count(),
        257
    );
    assert_eq!(read_lines::<Value>(&root.join("corpus-added.jsonl")).next().unwrap()["sample_id"], 256);
    assert_eq!(summary("corpus-lineage.json")["origins"][0]["children_executed"], 2);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn worker_prefetches_verilator_coverage_dat_before_returning_to_consumer() {
    let _lock = super::SIGNAL_TEST_LOCK.lock().unwrap();
    let root = std::env::temp_dir().join(format!("isla-worker-cov-prefetch-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    let dat_path = root.join("coverage.dat");
    std::fs::write(
        &dat_path,
        "# SystemC::Coverage-3\nC '\x01t\x02line\x01h\x02top.alu.add' 7\nC '\x01t\x02toggle\x01h\x02top.alu.zero' 3\n",
    )
    .unwrap();
    let dat_for_worker = dat_path.clone();
    let mut exec = super::DifftestExecutor::spawn(1, move |index, sample, _| {
        let mut res = ExecutionResult::new(index, mock_comparison(index, sample.sample_id, "agree"));
        res.coverage_file = Some(dat_for_worker.clone());
        res
    });
    assert!(exec.submit_one(0, super::super::tests::example_sample()));
    let (idx, res) = exec.recv_timeout(std::time::Duration::from_secs(5)).unwrap();
    let mut res = res.unwrap();
    assert_eq!(idx, 0);
    // Worker 线程已提前完成解析并清理文件，消费线程无需再做磁盘 I/O
    assert!(res.coverage_file.is_none());
    assert!(res.parsed_coverage.is_some());
    assert!(!dat_path.exists());
    let points = res.read_coverage().unwrap();
    assert_eq!(points.len(), 2);
    assert_eq!(points["\x01t\x02line\x01h\x02top.alu.add"], 7);
    assert_eq!(points["\x01t\x02toggle\x01h\x02top.alu.zero"], 3);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
#[should_panic(expected = "硬件 worker 异常退出")]
fn recv_timeout_panics_when_all_workers_exited_even_with_kept_channel_handles() {
    let (input_tx, input_rx) = crossbeam::channel::unbounded::<(usize, Sample)>();
    let (output_tx, output) = crossbeam::channel::unbounded::<WorkerCompletion>();
    let worker = std::thread::spawn(|| {
        // 模拟 worker 未回传结果即异常退出，而执行器仍持有 input_rx/output_tx 以便热扩容。
    });
    while !worker.is_finished() {
        std::thread::yield_now();
    }
    let mut subreaper = 0;
    assert_eq!(unsafe { libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper) }, 0);
    let mut exec = DifftestExecutor {
        input: Some(input_tx),
        input_rx: Some(input_rx),
        built_tx: None,
        built_rx: None,
        output_tx: Some(output_tx),
        output,
        pending: 1,
        stop: Arc::new(AtomicBool::new(false)),
        core_pool: None,
        build_fn: None,
        sim_fn: None,
        build_workers: Vec::new(),
        sim_workers: vec![worker],
        cancellation: CampaignCancellation::new(),
        subreaper,
    };
    let _ = exec.recv_timeout(std::time::Duration::from_millis(50));
}

#[test]
fn build_stage_early_exits_unreplayable_without_consuming_simulate_slot() {
    use std::sync::atomic::AtomicUsize;
    let _lock = super::SIGNAL_TEST_LOCK.lock().unwrap();
    let pool = SharedCorePool::new_auto(8, Some(350.0), None, None, None);
    let sim_calls = Arc::new(AtomicUsize::new(0));
    let sim_calls_inner = Arc::clone(&sim_calls);
    let build_fn: BuildFn = Arc::new(|index, sample, _| {
        if index % 2 == 0 {
            let mut obs = mock_comparison(index, sample.sample_id, "agree");
            obs.agree = false;
            obs.status = RunStatus::Unreplayable("不可回放".into());
            Err(ExecutionResult::new(index, obs))
        } else {
            Ok(BuiltItem::Direct(index, sample))
        }
    });
    let sim_fn: SimFn = Arc::new(move |item, _| {
        sim_calls_inner.fetch_add(1, Ordering::SeqCst);
        match item {
            BuiltItem::Direct(index, sample) => {
                ExecutionResult::new(index, mock_comparison(index, sample.sample_id, "agree"))
            }
            BuiltItem::Platform(_) => unreachable!(),
        }
    });
    let mut exec = DifftestExecutor::spawn_two_stage(2, 2, 8, Some(Arc::clone(&pool)), build_fn, sim_fn);
    let sample = super::super::tests::example_sample();
    for i in 0..6 {
        assert!(exec.submit_one(i, sample.clone()));
    }
    let mut unreplayable = 0usize;
    let mut completed = 0usize;
    for _ in 0..6 {
        let (_, res) = exec.recv_timeout(Duration::from_secs(5)).unwrap();
        let res = res.unwrap();
        match res.observation.status {
            RunStatus::Unreplayable(_) => unreplayable += 1,
            RunStatus::Completed => completed += 1,
            other => panic!("意外状态：{other:?}"),
        }
    }
    assert_eq!(unreplayable, 3);
    assert_eq!(completed, 3);
    assert_eq!(sim_calls.load(Ordering::SeqCst), 3);
    drop(exec);
}
