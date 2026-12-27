use super::*;
use crate::isarch::{
    fuzz::{platform::observation::RunStatus, KnownBugPolicy},
    target::PreStateCtx,
};
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::SamplePath,
    ir::{Symtab, Val},
    smt::{checkpoint, Config, Context, SmtResult, Solver, Sym},
    source_loc::SourceLoc,
};
use std::{path::Path, time::Duration};

#[test]
fn budget_warning_requires_less_than_the_initial_corpus_size() {
    let warning = budget_warning(Some(7), 12).unwrap();
    assert_eq!(
        warning,
        "[FUZZ_WARNING] 警告：初始 corpus 共 12 条，当前 --fuzz-budget 7 不足以完整覆盖初始 corpus；建议常规测试的预算至少从 12 或 10,000 起步。"
    );
    for budget in [Some(12), Some(13), None] {
        assert_eq!(budget_warning(budget, 12), None);
    }
}

#[test]
fn feedback_channel_diagnostics_warns_without_silent_downgrade() {
    // 1. Runner 支持 dut_native_perf 时，所有反馈模式与显式选择均不产生告警。
    let supported_with_perf = ["dut_native_perf", "model_semantic", "data_diversity"];
    for mode in [
        FeedbackMode::Scalar,
        FeedbackMode::VectorUarch,
        FeedbackMode::FcovIsa,
        FeedbackMode::DataDiversity,
        FeedbackMode::FcovData,
    ] {
        let diag = feedback_channel_diagnostics(&FeedbackSelection::All, mode, Some("cva6"), &supported_with_perf);
        assert!(diag.is_empty(), "mode={mode:?} diag={diag:?}");
        assert!(!diag.missing_dut_native_perf);
        assert!(diag.dropped_explicit.is_empty());
    }

    // 2. Runner 不支持 dut_native_perf 时，依赖它的模式在默认 FeedbackSelection::All 下必须产生降级告警。
    let supported_no_perf = ["model_semantic", "data_diversity"];
    for mode in [FeedbackMode::VectorUarch, FeedbackMode::FcovIsa, FeedbackMode::FcovData] {
        let diag = feedback_channel_diagnostics(&FeedbackSelection::All, mode, Some("vexriscv"), &supported_no_perf);
        assert!(!diag.is_empty(), "mode={mode:?} 应产生降级告警");
        assert!(diag.missing_dut_native_perf);
        assert!(diag.dropped_explicit.is_empty());
        assert_eq!(diag.warnings.len(), 1);
        assert!(diag.warnings[0].contains("[FUZZ_WARNING]"));
        assert!(diag.warnings[0].contains("vexriscv"));
        assert!(diag.warnings[0].contains("dut_native_perf"));
        assert!(diag.warnings[0].contains(mode.as_str()));
        let meta = diag.metadata_json(mode, Some("vexriscv"), &supported_no_perf);
        assert_eq!(meta["runner"], json!("vexriscv"));
        assert_eq!(meta["feedback_mode"], json!(mode));
        assert_eq!(meta["missing_dut_native_perf"], json!(true));
        assert_eq!(meta["supported"], json!(["model_semantic", "data_diversity"]));
        assert_eq!(meta["dropped_explicit"], json!([]));
    }

    // 3. 不依赖 dut_native_perf 的模式（Scalar / DataDiversity）或用户主动禁用时，不误报。
    for (sel, mode, runner) in [
        (FeedbackSelection::All, FeedbackMode::Scalar, Some("vexriscv")),
        (FeedbackSelection::All, FeedbackMode::DataDiversity, Some("vexriscv")),
        (FeedbackSelection::None, FeedbackMode::FcovData, Some("vexriscv")),
        ("model_semantic".parse().unwrap(), FeedbackMode::FcovData, Some("vexriscv")),
        (FeedbackSelection::All, FeedbackMode::FcovData, None),
    ] {
        let diag = feedback_channel_diagnostics(&sel, mode, runner, &supported_no_perf);
        assert!(diag.is_empty(), "sel={sel:?} mode={mode:?} runner={runner:?} diag={diag:?}");
    }

    // 4. 用户显式请求不被支持的通道（dut_native_perf 或 verilator_cov）时，任何模式下都必须告警。
    let explicit_perf: FeedbackSelection = "model_semantic,dut_native_perf".parse().unwrap();
    let diag_scalar =
        feedback_channel_diagnostics(&explicit_perf, FeedbackMode::Scalar, Some("vexriscv"), &supported_no_perf);
    assert_eq!(diag_scalar.dropped_explicit, vec!["dut_native_perf"]);
    assert!(diag_scalar.missing_dut_native_perf);
    assert_eq!(diag_scalar.warnings.len(), 1);
    assert!(diag_scalar.warnings[0].contains("反馈通道裁剪告警"));
    assert!(diag_scalar.warnings[0].contains("dut_native_perf"));

    let diag_model_only = feedback_channel_diagnostics(&explicit_perf, FeedbackMode::Scalar, None, &["model_semantic"]);
    assert_eq!(diag_model_only.dropped_explicit, vec!["dut_native_perf"]);
    assert!(diag_model_only.missing_dut_native_perf);
    assert!(diag_model_only.warnings[0].contains("纯模型模式"));

    let diag_fcov =
        feedback_channel_diagnostics(&explicit_perf, FeedbackMode::FcovData, Some("vexriscv"), &supported_no_perf);
    assert_eq!(diag_fcov.dropped_explicit, vec!["dut_native_perf"]);
    assert!(diag_fcov.missing_dut_native_perf);
    assert_eq!(diag_fcov.warnings.len(), 2);

    let explicit_cov: FeedbackSelection = "verilator_cov".parse().unwrap();
    let diag_cov =
        feedback_channel_diagnostics(&explicit_cov, FeedbackMode::Scalar, Some("cva6"), &["dut_native_perf"]);
    assert_eq!(diag_cov.dropped_explicit, vec!["verilator_cov"]);
    assert!(!diag_cov.missing_dut_native_perf);
    assert_eq!(diag_cov.warnings.len(), 1);
    assert!(diag_cov.warnings[0].contains("verilator_cov"));

    // 5. write_stop 与 CampaignOutput::finish 元数据落盘验证。
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-feedback-diag-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let opts = test_options(&root);
    let diag_meta = diag_fcov.metadata_json(FeedbackMode::FcovData, Some("vexriscv"), &supported_no_perf);
    let empty_dir = Directory { classes: BTreeMap::new(), entries: BTreeMap::new() };
    let effective_sel = explicit_perf.supported(&supported_no_perf);
    let (mut writer, state, _) = CampaignOutput::open(
        &opts,
        None,
        &empty_dir,
        &[],
        &[],
        FeedbackState::with_mode(&effective_sel, FeedbackMode::FcovData),
        &effective_sel,
        (None, false),
        Instant::now(),
        false,
    );
    writer.set_feedback_diagnostics(diag_meta.clone());
    let _ = writer.finish(&opts, &effective_sel, &json!({}), &state);
    write_stop(
        &opts,
        &json!({
            "stages": {},
            "outcome_execution": output::OutcomeExecutionStats::default().summary_json(),
            "feedback_diagnostics": diag_meta,
        }),
    );
    let summary: Value =
        serde_json::from_reader(std::fs::File::open(root.join("feedback-summary.json")).unwrap()).unwrap();
    let stop: Value = serde_json::from_reader(std::fs::File::open(root.join("campaign-stop.json")).unwrap()).unwrap();
    let manifest: Value =
        serde_json::from_reader(std::fs::File::open(root.join("run-manifest.json")).unwrap()).unwrap();
    assert_eq!(stop["feedback_diagnostics"]["missing_dut_native_perf"], json!(true));
    assert_eq!(stop["feedback_diagnostics"]["dropped_explicit"], json!(["dut_native_perf"]));
    assert_eq!(manifest["feedback_diagnostics"], stop["feedback_diagnostics"]);
    assert_eq!(summary["feedback_diagnostics"], stop["feedback_diagnostics"]);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn outcome_execution_zero_generated_emits_no_warning() {
    let summary = output::OutcomeExecutionStats::default().summary_json();
    assert_eq!(
        summary,
        json!({
            "by_ctor": {},
            "retire": {"generated":0,"hardware_executed":0,"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}
        })
    );
    assert_eq!(retire_unobserved_stop_warning(&summary), None);
}

#[test]
fn outcome_execution_all_completed_emits_no_warning() {
    let mut stats = output::OutcomeExecutionStats::default();
    for _ in 0..20 {
        assert_eq!(stats.record("Retire_Success", true, &RunStatus::Completed), None);
    }
    let summary = stats.summary_json();
    assert_eq!(
        summary,
        json!({
            "by_ctor": {"Retire_Success":{"can_retire":true,"generated":20,"hardware_executed":20,"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}},
            "retire": {"generated":20,"hardware_executed":20,"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}
        })
    );
    assert_eq!(retire_unobserved_stop_warning(&summary), None);
}

#[test]
fn outcome_execution_warns_once_at_threshold_with_top_reason() {
    let mut stats = output::OutcomeExecutionStats::default();
    let blocked = RunStatus::Unreplayable("U 态测试桩取指映射".into());
    let other = RunStatus::Unreplayable("其他原因".into());
    for _ in 0..10 {
        assert_eq!(stats.record("Retire_Success", true, &blocked), None);
    }
    for _ in 0..5 {
        assert_eq!(stats.record("Retire_Success", true, &other), None);
    }
    assert_eq!(
        stats.record("Retire_Success", true, &blocked).as_deref(),
        Some("[FUZZ_WARNING] 警告：已生成 16 条可退休结果样本（Retire_Success），但实际进入硬件执行为 0 条（16 条 unobserved/unreplayable）；Top 1 拦截原因：U 态测试桩取指映射（11 条）。fuzz 可能未按预期在硬件上执行目标指令。")
    );
    assert_eq!(stats.record("Retire_Success", true, &blocked), None);
    let summary = stats.summary_json();
    assert_eq!(
        summary,
        json!({
            "by_ctor": {"Retire_Success":{"can_retire":true,"generated":17,"hardware_executed":0,"unobserved":17,
                "top_rejection_reason":"U 态测试桩取指映射","top_rejection_count":12}},
            "retire": {"generated":17,"hardware_executed":0,"unobserved":17,
                "top_rejection_reason":"U 态测试桩取指映射","top_rejection_count":12}
        })
    );
    assert_eq!(
        retire_unobserved_stop_warning(&summary).as_deref(),
        Some("[FUZZ_WARNING] 停机警告：本次共生成 17 条可退休结果样本，但实际进入硬件执行为 0 条（17 条 unobserved/unreplayable）；Top 1 拦截原因：U 态测试桩取指映射（12 条）。")
    );
}

#[test]
fn outcome_execution_low_execution_rate_warns_only_at_stop() {
    let mut stats = output::OutcomeExecutionStats::default();
    assert_eq!(stats.record("Retire_Success", true, &RunStatus::Completed), None);
    let blocked = RunStatus::Unreplayable("U 态测试桩取指映射".into());
    for _ in 0..19 {
        assert_eq!(stats.record("Retire_Success", true, &blocked), None);
    }
    assert_eq!(
        retire_unobserved_stop_warning(&stats.summary_json()).as_deref(),
        Some("[FUZZ_WARNING] 停机警告：本次共生成 20 条可退休结果样本，但实际进入硬件执行仅 1 条（19 条 unobserved/unreplayable，执行率低于 10%）；Top 1 拦截原因：U 态测试桩取指映射（19 条）。")
    );
}

#[test]
fn outcome_execution_non_retire_unreplayable_does_not_trigger_retire_warning() {
    let mut stats = output::OutcomeExecutionStats::default();
    let blocked = RunStatus::Unreplayable("缺少内存映射".into());
    for _ in 0..20 {
        assert_eq!(stats.record("Memory_Exception", false, &blocked), None);
    }
    let summary = stats.summary_json();
    assert_eq!(
        summary,
        json!({
            "by_ctor": {"Memory_Exception":{"can_retire":false,"generated":20,"hardware_executed":0,"unobserved":20,
                "top_rejection_reason":"缺少内存映射","top_rejection_count":20}},
            "retire": {"generated":0,"hardware_executed":0,"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}
        })
    );
    assert_eq!(retire_unobserved_stop_warning(&summary), None);
}

#[test]
fn outcome_execution_merges_reasons_and_breaks_ties_in_lexical_order() {
    let mut stats = output::OutcomeExecutionStats::default();
    assert_eq!(stats.record("C", false, &RunStatus::Completed), None);
    for (ctor, reason, count) in [("B", "y", 4), ("B", "x", 4), ("A", "y", 4), ("A", "x", 3)] {
        for _ in 0..count {
            assert_eq!(stats.record(ctor, true, &RunStatus::Unreplayable(reason.into())), None);
        }
    }
    assert_eq!(
        stats.record("A", true, &RunStatus::Unreplayable("x".into())).as_deref(),
        Some("[FUZZ_WARNING] 警告：已生成 16 条可退休结果样本（A、B），但实际进入硬件执行为 0 条（16 条 unobserved/unreplayable）；Top 1 拦截原因：x（8 条）。fuzz 可能未按预期在硬件上执行目标指令。")
    );
    let summary = stats.summary_json();
    assert_eq!(summary["by_ctor"]["B"]["top_rejection_reason"], "x");
    assert_eq!(summary["retire"]["top_rejection_reason"], "x");
    assert_eq!(summary["retire"]["top_rejection_count"], 8);
}

#[test]
fn outcome_execution_counts_cancelled_and_infra_only_as_generated() {
    let mut stats = output::OutcomeExecutionStats::default();
    for _ in 0..8 {
        assert_eq!(stats.record("A", true, &RunStatus::Cancelled), None);
        assert_eq!(stats.record("A", true, &RunStatus::InfraError("超时".into())), None);
    }
    assert_eq!(
        retire_unobserved_stop_warning(&stats.summary_json()).as_deref(),
        Some("[FUZZ_WARNING] 停机警告：本次共生成 16 条可退休结果样本，但实际进入硬件执行为 0 条（0 条 unobserved/unreplayable）；Top 1 拦截原因：无。")
    );
    assert_eq!(
        stats.record("A", true, &RunStatus::Unreplayable(String::new())).as_deref(),
        Some("[FUZZ_WARNING] 警告：已生成 17 条可退休结果样本（A），但实际进入硬件执行为 0 条（1 条 unobserved/unreplayable）；Top 1 拦截原因：<empty>（1 条）。fuzz 可能未按预期在硬件上执行目标指令。")
    );
}

#[test]
fn outcome_execution_low_rate_excludes_small_batches_and_exactly_ten_percent() {
    let mut stats = output::OutcomeExecutionStats::default();
    assert_eq!(stats.record("A", true, &RunStatus::Completed), None);
    for _ in 0..14 {
        assert_eq!(stats.record("A", true, &RunStatus::Cancelled), None);
    }
    assert_eq!(retire_unobserved_stop_warning(&stats.summary_json()), None);
    assert_eq!(stats.record("A", true, &RunStatus::Completed), None);
    for _ in 0..4 {
        assert_eq!(stats.record("A", true, &RunStatus::Cancelled), None);
    }
    assert_eq!(retire_unobserved_stop_warning(&stats.summary_json()), None);
}

#[test]
fn 空路径停机也记录空的未决原因() {
    let root = std::env::temp_dir().join(format!("isla-empty-reasons-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    finish_empty::<B64>(&test_options(&root), &Default::default(), &[], "no-paths", Duration::ZERO).unwrap();
    let stop: Value = serde_json::from_reader(std::fs::File::open(root.join("campaign-stop.json")).unwrap()).unwrap();
    assert_eq!(stop["deferred_smt"], 0);
    assert_eq!(stop["deferred_smt_reasons"], json!({}));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn write_stop_persists_outcome_execution_summary() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-outcome-execution-{nonce}"));
    std::fs::create_dir(&root).unwrap();
    let mut stats = output::OutcomeExecutionStats::default();
    assert_eq!(stats.record("Retire_Success", true, &RunStatus::Unreplayable("拦截".into())), None);
    let summary = stats.summary_json();
    assert_eq!(
        retire_unobserved_stop_warning(&summary).as_deref(),
        Some("[FUZZ_WARNING] 停机警告：本次共生成 1 条可退休结果样本，但实际进入硬件执行为 0 条（1 条 unobserved/unreplayable）；Top 1 拦截原因：拦截（1 条）。")
    );
    write_stop(&test_options(&root), &json!({"stages":{}, "outcome_execution":summary}));
    let stop: Value = serde_json::from_reader(std::fs::File::open(root.join("campaign-stop.json")).unwrap()).unwrap();
    assert_eq!(
        stop["outcome_execution"],
        json!({
            "by_ctor": {"Retire_Success":{"can_retire":true,"generated":1,"hardware_executed":0,"unobserved":1,
                "top_rejection_reason":"拦截","top_rejection_count":1}},
            "retire": {"generated":1,"hardware_executed":0,"unobserved":1,
                "top_rejection_reason":"拦截","top_rejection_count":1}
        })
    );
    std::fs::remove_dir_all(root).unwrap();
}

pub(in crate::isarch::fuzz) struct NoModel;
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
        judged_sample: Some(sample.clone()),
        sample,
        record: json!({"sample_id":sample_id}),
        judged: Some(row.clone()),
        certificate: Some(row),
        payload_chain_classes: Vec::new(),
        hardware_only: false,
        extraction: Duration::ZERO,
        feature: None,
        parent_entry: None,
        #[cfg(feature = "fuzz-mab")]
        mab_arm: None,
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
    let mut state =
        Schedule::new(vec![Vec::new()], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
    state.pending = pending;
    state.rounds.in_flight[0] = pending;
    CampaignSchedule {
        state: Mutex::new(state),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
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
    if !run_in_program_control_process(concat!(module_path!(), "::campaign_producer_panic_broadcasts_stop_before_join"))
    {
        return;
    }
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
pub(in crate::isarch::fuzz) fn run_in_program_control_process(test_path: &str) -> bool {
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
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
    let sample = super::super::tests::example_sample();
    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: String::new(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(sample.sample_id, identity.clone())]),
        classes: BTreeMap::from([(identity, (0, sample.sample_id))]),
    };
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let path = ResidentPath {
        coverage: Default::default(),
        clause_id: String::new(),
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
        let timing = run(
            &options,
            (None, false),
            std::slice::from_ref(&sample),
            std::slice::from_ref(&sample),
            &directory,
            std::slice::from_ref(&path),
            &[],
            &shared,
            &crate::isarch::target::RV64::default(),
            &[],
            &mut NoModel,
            1,
            Duration::ZERO,
        )
        .unwrap();
        assert_eq!(timing["mutants"], 0);
        timing
    };
    let timing = execute();
    assert_eq!(timing["stop_reason"], "candidates-exhausted");
    assert_eq!(timing["exhausted_requests"], 1);
    assert_eq!(timing["deferred_smt"], 0);
    assert_eq!(timing["shadow_unknown"], 0);
    assert_eq!(timing["shadow_uninstallable"], 0);
    assert_eq!(timing["chain_certify_rejected"], 0);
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
    assert_eq!(timing["completed_samples"], 1);
    assert_eq!(timing["exhausted_requests"], 258);
    assert_eq!(timing["solver_attempts"], 259);
    assert_eq!(timing["stop_reason"], "candidates-exhausted");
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
    let shared_signature = case == "shared-signature";
    let round_limit = case == "round-after-exhaustion";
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
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
        max_rounds: round_limit.then_some(1),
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
    let shared = SharedState::empty(Symtab::new());
    let context = Context::new(Config::new());
    let (mut corpus, mut paths, mut facts) = (Vec::new(), Vec::new(), Vec::new());
    let mut classes = BTreeMap::new();
    for id in 0..class_count {
        let mut solver = Solver::<B64>::new(&context);
        let value = if shared_signature || id == if round_limit { 0 } else { class_count - 1 } {
            Val::Symbolic(solver.declare_const(isla_lib::smt::smtlib::Ty::Bool, SourceLoc::unknown()))
        } else {
            Val::Bool(false)
        };
        let selector = if shared_signature { 42 } else { id };
        let signature = if shared_signature { 42 } else { id };
        let clause = if shared_signature || round_limit { ["A", "B", "C"][id as usize] } else { "" };
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([
                ("selector".into(), Val::Bits(B64::new(selector, 9))),
                ("value".into(), value.clone()),
            ]),
            post: BTreeMap::new(),
            result: value,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        facts.push(FastFacts::analyze(&path, &mut solver, &[]).unwrap());
        paths.push(ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(if shared_signature || round_limit {
                1
            } else {
                class_count as usize
            }),
            clause_id: clause.into(),
            signature,
            checkpoint: checkpoint(&mut solver),
            path,
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        });
        let mut sample = super::super::tests::example_sample();
        sample.sample_id = id;
        sample.clause_id = clause.into();
        sample.path_signature = signature;
        sample.pre_memory.clear();
        sample.pre_registers = BTreeMap::from([
            ("selector".into(), json!({"bits":format!("{selector:09b}")})),
            ("value".into(), json!({"bool":false})),
        ]);
        corpus.push(sample);
        let identity = ClassIdentity {
            scenario_config_id: options.scenario.clone(),
            clause_id: clause.into(),
            path_signature: signature,
            guard_vector: String::new(),
        };
        classes.insert(identity, (0, id));
    }
    let Val::Symbolic(symbol) = paths[if round_limit { 0 } else { paths.len() - 1 }].path.result else {
        panic!("测试路径必须有可变异的父本")
    };
    let normal_target = crate::isarch::target::RV64::default();
    let stopping_target = StopOnModelEvaluation { pre_state: PreStateCtx::new(), bindings: [("value".into(), symbol)] };
    let target: &dyn Target<B64> = if stop_on_model { &stopping_target } else { &normal_target };
    let entries = classes.iter().map(|(identity, (_, id))| (*id, identity.clone())).collect();
    let directory = Directory { classes, entries };
    if shared_signature {
        for _ in 0..2 {
            super::super::dag::export(&paths, &shared, &options.output, 2);
        }
        let manifest: Value =
            serde_json::from_reader(std::fs::File::open(options.output.join("dag-manifest.json")).unwrap()).unwrap();
        let files = manifest["entries"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                let file = entry["file"].as_str().unwrap();
                let dag: Value =
                    serde_json::from_reader(std::fs::File::open(options.output.join(file)).unwrap()).unwrap();
                (file, dag["clause_id"].as_str().unwrap().to_owned())
            })
            .collect::<Vec<_>>();
        assert_eq!(
            files,
            [
                ("dag/path-42-0.json", "A".to_owned()),
                ("dag/path-42-1.json", "B".to_owned()),
                ("dag/path-42-2.json", "C".to_owned())
            ]
        );
    }
    let timing = run(
        &options,
        (None, false),
        &corpus,
        &corpus,
        &directory,
        &paths,
        &facts,
        &shared,
        target,
        &[],
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    let samples = lines(&options.output.join("mutants.jsonl"));
    let records = lines(&options.output.join("mutations.jsonl"));
    if stop_on_model {
        assert!(samples.is_empty());
        assert!(records.is_empty());
    } else if shared_signature {
        assert_eq!(samples.iter().map(|row| row["clause_id"].as_str().unwrap()).collect::<Vec<_>>(), ["A", "B", "C"]);
        assert_eq!(
            records.iter().map(|row| row["actual_identity"]["path_signature"].as_u64().unwrap()).collect::<Vec<_>>(),
            [42, 42, 42]
        );
        assert_eq!(records.iter().map(|row| row["parent_sample_id"].as_u64().unwrap()).collect::<Vec<_>>(), [0, 1, 2]);
    } else {
        assert_eq!(samples.len(), 1);
        assert_eq!(samples[0]["pre_registers"]["value"], json!({"bool":true}));
        assert_eq!(records[0]["parent_sample_id"], if round_limit { 0 } else { class_count - 1 });
    }
    timing
}

#[test]
fn campaign_stops_at_round_limit_when_second_class_exhausts() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_stops_at_round_limit_when_second_class_exhausts"
    )) {
        let timing = check_candidate_history("round-after-exhaustion", 2, None, false);
        assert_eq!(timing["stop_reason"], "max-rounds");
        assert_eq!(timing["rounds"], 1);
        assert_eq!(timing["completed_samples"], 1);
        assert_eq!(timing["solver_attempts"], 2);
        assert_eq!(timing["exhausted_requests"], 1);
    }
}

#[test]
fn campaign_mutators_and_classifiers_keep_three_clauses_with_one_signature() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_mutators_and_classifiers_keep_three_clauses_with_one_signature"
    )) {
        let timing = check_candidate_history("shared-signature", 3, Some(3), false);
        assert_eq!(timing["stop_reason"], "budget-exhausted");
        assert_eq!(timing["rounds"], 1);
    }
}

#[test]
fn lazy_prestate_首轮竞争认证软超时将原路径入队() {
    let schedule = test_schedule(0);
    let mut preparation = Preparation::default();
    preparation.defer_certification(UnknownReason::SoftTimeout, &schedule, Some((7, false)));

    assert_eq!(preparation.deferred_smt, 1);
    assert_eq!(preparation.deferred_smt_reasons[&UnknownReason::SoftTimeout], 1);
    assert_eq!(preparation.lazy_prestate.deferred, 1);
    assert_eq!(preparation.lazy_prestate.retry_deferred, 0);
    let state = schedule.state.lock().unwrap();
    assert_eq!(state.lazy_retry_queue, [7]);
    assert_eq!(state.lazy_retry_enqueued, BTreeSet::from([7]));
}

#[test]
fn lazy_prestate_重试竞争认证软超时不再入队() {
    let schedule = test_schedule(0);
    let mut preparation = Preparation::default();
    preparation.defer_certification(UnknownReason::SoftTimeout, &schedule, Some((7, false)));
    assert_eq!(schedule.state.lock().unwrap().pop_lazy_retry(), Some(7));
    preparation.defer_certification(UnknownReason::SoftTimeout, &schedule, Some((7, true)));

    assert_eq!(preparation.deferred_smt, 2);
    assert_eq!(preparation.deferred_smt_reasons[&UnknownReason::SoftTimeout], 2);
    assert_eq!(preparation.lazy_prestate.deferred, 2);
    assert_eq!(preparation.lazy_prestate.retry_deferred, 1);
    assert!(schedule.state.lock().unwrap().lazy_retry_queue.is_empty());
}

#[test]
fn 竞争证明复用保留本次阴影窗口与样本编号() {
    use super::super::classifier::{live_clauses, ResidentView, TEST_CLASSIFY_PATHS};
    use isla_lib::executor::samples::ShadowSpec;
    let (paths, facts) = super::super::tests::two_bit_input_path();
    let shared = SharedState::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let certifier = CandidateCertifier::new(view, &shared, &target, None);
    let ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    let mut input = super::super::tests::example_sample();
    input.pre_memory.clear();
    input.pre_registers.insert("x".into(), json!({"bits":"01"}));
    TEST_CLASSIFY_PATHS.set(0);
    for id in [1, 2, 3] {
        input.sample_id = id;
        input.class_id = Some(id as usize);
        input.shadow = (id != 3).then(|| ShadowSpec {
            topology: "independent".into(),
            fallthrough: vec![vec![id as u8]],
            untaken_target: vec![vec![10 + id as u8]],
            ..Default::default()
        });
        let mut record = json!({"rematerialized_dst": id == 2});
        let outcome = certifier
            .certify_candidate(&input, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
            .unwrap();
        let CertifyOutcome::Accepted((row, actual)) = outcome else { panic!("相同入口应通过认证") };
        assert_eq!(record["actual_certified"], true);
        assert_eq!(row["sample_id"], id);
        assert_eq!(actual.sample_id, id);
        assert_eq!(actual.shadow, input.shadow);
        assert_eq!(row["sample"], json!(actual));
        assert_eq!(row["guard_vector"], "");
        assert_eq!(row["guard_unique"], true);
        assert_eq!(row["post_unique"], true);
        assert_eq!(actual.post_registers["high"], json!({"bits":"0"}));
        assert_eq!(TEST_CLASSIFY_PATHS.get(), 1);
    }
    // 无效的前导或链式序列不得借用主指令证明。
    for spec in [
        ShadowSpec { prelude: vec![vec![]], ..Default::default() },
        ShadowSpec { chained_suffix: vec![vec![1]; 6], ..Default::default() },
    ] {
        input.shadow = Some(spec);
        let mut record = json!({"actual_certified":true});
        let outcome = certifier
            .certify_candidate(&input, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
            .unwrap();
        assert!(matches!(outcome, CertifyOutcome::Rejected(_)));
        assert_eq!(record["actual_certified"], false);
    }
}

#[test]
fn 竞争证明复用区分安装输入与入口配置() {
    use super::super::classifier::{live_clauses, ResidentView, TEST_CLASSIFY_PATHS};
    use crate::isarch::{isa::riscv::EntryMode, target::RV64};
    use isla_lib::executor::samples::{MemoryCell, Terminal};
    let (mut paths, facts) = super::super::tests::two_bit_input_path();
    paths[0].path.pre.insert("$encoding".into(), Val::Bits(B64::new(5, 8)));
    paths[0].path.memory.push(isla_lib::smt::Event::ReadMem {
        value: Val::Bits(B64::new(7, 8)),
        read_kind: Val::Unit,
        address: Val::Bits(B64::new(42, 64)),
        bytes: 1,
        tag_value: None,
        opts: Default::default(),
        region: "ram",
    });
    let shared = SharedState::empty(Symtab::new());
    let target = RV64::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let ctx = Context::new(Config::for_model());
    let mut base = super::super::tests::example_sample();
    base.pre_memory.clear();
    base.pre_registers.insert("x".into(), json!({"bits":"01"}));
    base.pre_registers.insert("$encoding".into(), json!({"bits":"00000101"}));
    base.pre_memory.push(MemoryCell { address: 42, bytes: 1, value: Some(7) });
    base.post_memory.clone_from(&base.pre_memory);
    let other = RV64 { entry_mode: EntryMode::S, ..Default::default() };
    for field in ["寄存器", "编码", "初值", "写入字节", "写集合", "标签", "终态", "子句", "entry_mode"]
    {
        let mut changed = base.clone();
        match field {
            "寄存器" => changed.pre_registers.get_mut("x").unwrap()["bits"] = json!("10"),
            "编码" => changed.pre_registers.get_mut("$encoding").unwrap()["bits"] = json!("00000110"),
            "初值" => changed.pre_memory[0].value = Some(9),
            "写入字节" => changed.post_memory[0].value = Some(8),
            "写集合" => {
                changed.checks.written_memory.insert(42);
            }
            "标签" => {
                changed.pre_tags.insert(42, false);
            }
            "终态" => changed.terminal = Terminal::SailException { throw_location: "hardware_only".into() },
            "子句" => changed.clause_id = "other".into(),
            "entry_mode" => (),
            _ => unreachable!(),
        }
        let mut cache = SolverCache::for_scan();
        TEST_CLASSIFY_PATHS.set(0);
        let certifier = CandidateCertifier::new(view, &shared, &target, None);
        let other_certifier = CandidateCertifier::new(view, &shared, &other, None);
        let mut run = |input: &Sample, config: &CandidateCertifier<B64>| {
            config
                .certify_candidate(input, &mut json!({}), Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
                .unwrap()
        };
        assert!(matches!(run(&base, &certifier), CertifyOutcome::Accepted(_)));
        let outcome = run(&changed, if field == "entry_mode" { &other_certifier } else { &certifier });
        if matches!(field, "编码" | "初值") {
            assert!(matches!(outcome, CertifyOutcome::Rejected(_)));
        }
        assert_eq!(TEST_CLASSIFY_PATHS.get(), 2, "{field}");
    }
}

#[test]
fn 竞争证明复用不保留未决和拒绝() {
    use super::super::classifier::{live_clauses, ResidentView, TEST_CLASSIFY_PATHS};
    use isla_lib::executor::samples::JudgeReject;
    let (paths, facts) = super::super::tests::two_bit_input_path();
    let shared = SharedState::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let certifier = CandidateCertifier::new(view, &shared, &target, None);
    let ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    let mut input = super::super::tests::example_sample();
    input.pre_memory.clear();
    for missing in [true, false] {
        if !missing {
            input.pre_registers.insert("$encoding".into(), json!({"bits":"00000101"}));
        }
        TEST_CLASSIFY_PATHS.set(0);
        for _ in 0..2 {
            let mut record = json!({"actual_certified":true});
            let outcome = certifier
                .certify_candidate(&input, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
                .unwrap();
            if missing {
                assert!(matches!(outcome, CertifyOutcome::Unknown(UnknownReason::MissingInput)));
            } else {
                assert!(matches!(outcome, CertifyOutcome::Rejected(JudgeReject::NoMatch)));
            }
            assert_eq!(record["actual_certified"], false);
        }
        assert_eq!(TEST_CLASSIFY_PATHS.get(), 2);
    }
}

#[test]
fn 竞争认证局部软超时不打开求解器且不签发证书() {
    use super::super::classifier::{live_clauses, ResidentView, TEST_SCAN};
    let (paths, facts) = super::super::tests::two_bit_input_path();
    let shared = SharedState::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(Config::for_model());
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let certifier = CandidateCertifier::new(view, &shared, &target, None);
    let mut cache = SolverCache::for_scan();
    let mut sample = super::super::tests::example_sample();
    sample.pre_memory.clear();
    sample.pre_registers.insert("x".into(), json!({"bits":"01"}));
    let mut record = json!({"actual_certified":true});
    TEST_SCAN.set((0, 0, 0));
    let mut run = |limit| {
        let outcome =
            certifier.certify_candidate(&sample, &mut record, Solvers::Cached(&ctx, &mut cache), limit).unwrap();
        (outcome, record["actual_certified"].clone())
    };
    let (expired, certified) = run(Duration::ZERO);
    assert!(matches!(expired, CertifyOutcome::Unknown(UnknownReason::SoftTimeout)));
    assert_eq!(certified, false);
    assert_eq!(TEST_SCAN.get(), (0, 0, 0));
    isla_lib::smt::check_interruptible_query().unwrap();
    let (accepted, certified) = run(Duration::from_secs(3));
    assert!(matches!(accepted, CertifyOutcome::Accepted(_)));
    assert_eq!(certified, true);
    assert_eq!(TEST_SCAN.get(), (1, 1, 1));
    let (expired, certified) =
        isla_lib::smt::with_interruptible_timeout(Duration::ZERO, || run(Duration::from_secs(3)));
    assert!(matches!(expired, CertifyOutcome::Unknown(UnknownReason::SoftTimeout)));
    assert_eq!(certified, false);
    assert_eq!(TEST_SCAN.get(), (1, 1, 1));
}

#[test]
fn 末条路径证伪期间软超时不得签发先前见证() {
    use super::super::classifier::{live_clauses, ResidentView, TEST_CLASSIFY_PATHS, TEST_ON_BIND, TEST_SCAN};
    use isla_lib::smt::smtlib::{bits64, Exp};
    let ([first], [fact]) = super::super::tests::two_bit_input_path();
    let mut last = first.clone();
    last.signature = 124;
    let Val::Symbolic(high) = last.path.result else { unreachable!() };
    last.checkpoint =
        last.checkpoint.with_extra_assertions(vec![Exp::Eq(Box::new(Exp::Var(high)), Box::new(bits64(1, 1)))]);
    let paths = [first, last];
    let facts = [fact.clone(), fact];
    let shared = SharedState::empty(Symtab::new());
    let target = crate::isarch::input_plan_tests::TestTarget::default();
    let clauses = live_clauses(&paths, &shared, &target);
    let view = ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let certifier = CandidateCertifier::new(view, &shared, &target, None);
    let ctx = Context::new(Config::for_model());
    let mut cache = SolverCache::for_scan();
    let mut input = super::super::tests::example_sample();
    input.pre_memory.clear();
    input.pre_registers.insert("x".into(), json!({"bits":"01"}));
    let mut record = json!({});
    TEST_SCAN.set((0, 0, 0));
    let mut run = |input: &Sample, limit| {
        let result = certifier.certify_candidate(input, &mut record, Solvers::Cached(&ctx, &mut cache), limit).unwrap();
        (result, record["actual_certified"].clone())
    };
    let (normal, signed) = run(&input, Duration::from_secs(3));
    assert!(matches!(normal, CertifyOutcome::Accepted(_)));
    assert_eq!(signed, true);
    assert_eq!(TEST_SCAN.get(), (1, 1, 1));
    // 首条路径已接纳，末条路径准备证伪输入时耗尽本次预算。
    TEST_ON_BIND.set(Some(|| {
        TEST_ON_BIND.set(Some(|| {
            std::thread::sleep(Duration::from_millis(200));
            assert!(matches!(
                isla_lib::smt::check_interruptible_query(),
                Err(ExecError::Smt(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. }))
            ));
        }))
    }));
    // 换一个尚未认证的入口，使末条路径仍须证伪。
    input.pre_registers.insert("x".into(), json!({"bits":"00"}));
    TEST_CLASSIFY_PATHS.set(0);
    let (expired, signed) = run(&input, Duration::from_millis(200));
    assert!(TEST_ON_BIND.take().is_none());
    assert!(matches!(expired, CertifyOutcome::Unknown(UnknownReason::SoftTimeout)));
    assert_eq!(signed, false);
    assert_eq!(TEST_SCAN.get(), (1, 1, 1));
    let (retried, signed) = run(&input, Duration::from_secs(3));
    assert!(matches!(retried, CertifyOutcome::Accepted(_)));
    assert_eq!(signed, true);
    assert_eq!(TEST_CLASSIFY_PATHS.get(), 2);
}

#[test]
fn 默认调度拒绝懒生成和原地变异的双路径见证() {
    use isla_lib::{bitvector::BV, executor::samples::CertifyOutcome, smt::Model};
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let options = test_options(&std::env::temp_dir());
    assert!(!options.certify_all);
    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::new(&ctx);
    let x = solver.declare_bitvector(8, SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("$encoding".into(), Val::Bits(B64::new(0x13, 32))), ("x".into(), Val::Symbolic(x))]),
        post: Default::default(),
        result: Val::Symbolic(x),
        memory: vec![],
        memory_guards: Default::default(),
        register_write_guards: Default::default(),
    };
    let fact = FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    let point = checkpoint(&mut solver);
    let paths = [1, 2].map(|signature| ResidentPath {
        coverage: crate::isarch::resident::ClauseCoverage::complete(2),
        clause_id: "C".into(),
        signature,
        checkpoint: point.clone(),
        path: path.clone(),
        records: Default::default(),
        pure_definitions: vec![],
    });
    let facts = [fact.clone(), fact.clone()];
    let clauses = super::super::classifier::live_clauses(&paths, &shared, &target);
    let view =
        super::super::classifier::ResidentView { paths: &paths, facts: &facts, clauses: &clauses, decode_env: None };
    let certifier = CandidateCertifier::new(view, &shared, &target, None);
    let mut cache = SolverCache::for_scan();
    for lazy in [true, false] {
        assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
        sample.clause_id = "C".into();
        let witness = if lazy {
            path.judge_typed(&mut solver, &shared, &sample, &[], 1, None, |_, _| Ok(())).unwrap()
        } else {
            path.certify_materialized_typed(
                &mut solver,
                &shared,
                sample.clone(),
                String::new(),
                &[],
                1,
                Some(&fact),
                |_, _| Ok(()),
            )
            .unwrap()
        };
        let CertifyOutcome::Accepted(witness) = witness else { panic!("单路径应能给出见证") };
        if lazy {
            sample.path_signature = 0;
            sample.post_registers.clear();
            sample.post_tags.clear();
            sample.result = Value::Null;
            sample.ret_val.clear();
        } else {
            sample = witness.sample;
        }
        let mut record = json!({"operator":if lazy {"lazy_prestate"}else{"smt"}});
        let mut single = clauses.clone();
        single.get_mut("C").unwrap().coverage.path_count = 1;
        for filtered in [false, true] {
            single.get_mut("C").unwrap().coverage.filtered = filtered;
            let pool = super::super::classifier::ResidentView {
                paths: &paths[..1],
                facts: &facts[..1],
                clauses: &single,
                decode_env: None,
            };
            let proof = CandidateCertifier::new(pool, &shared, &target, None)
                .certify_candidate(&sample, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
                .unwrap();
            if filtered {
                assert!(matches!(
                    proof,
                    CertifyOutcome::Unknown(isla_lib::executor::samples::UnknownReason::IncompleteCoverage)
                ));
            } else {
                assert!(matches!(proof, CertifyOutcome::Accepted(_)));
            }
            assert_eq!(record["actual_certified"], !filtered);
        }
        let certified = certifier
            .certify_candidate(&sample, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
            .unwrap();
        assert!(matches!(
            certified,
            CertifyOutcome::Rejected(isla_lib::executor::samples::JudgeReject::AmbiguousCrossPath)
        ));
        assert_eq!(record["actual_certified"], false);
        sample.shadow = Some(isla_lib::executor::samples::ShadowSpec {
            topology: "independent".into(),
            fallthrough: vec![vec![0x13, 0, 0, 0]],
            ..Default::default()
        });
        let inherited = certifier
            .certify_candidate(&sample, &mut record, Solvers::Cached(&ctx, &mut cache), Duration::from_secs(3))
            .unwrap();
        assert!(matches!(
            inherited,
            CertifyOutcome::Rejected(isla_lib::executor::samples::JudgeReject::AmbiguousCrossPath)
        ));
        assert_eq!(record["actual_certified"], false);
    }
}

#[test]
fn 默认生产者不提交懒生成或原地变异的竞争候选() {
    use isla_lib::smt::smtlib::{Exp, Ty};
    if !run_in_program_control_process(concat!(module_path!(), "::默认生产者不提交懒生成或原地变异的竞争候选"))
    {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let ctx = Context::new(Config::for_model());
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    for (lazy, source_matches) in [(true, false), (true, true), (false, true)] {
        let root = std::env::temp_dir().join(format!("isla-competition-{nonce}-{lazy}-{source_matches}"));
        std::fs::create_dir(&root).unwrap();
        let mut options = test_options(&root);
        options.fuzz_producers = Some(if source_matches { 1 } else { 2 });
        options.budget = Some(1);
        assert!(!options.certify_all);
        let mut solver = Solver::new(&ctx);
        let x = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("value".into(), Val::Symbolic(x))]),
            post: Default::default(),
            result: Val::Symbolic(x),
            memory: vec![],
            memory_guards: Default::default(),
            register_write_guards: Default::default(),
        };
        // 配置哈希变化时，加载器会清除覆盖记录的来源匹配标记，单路径仍可生成见证。
        let mut coverage = crate::isarch::resident::ClauseCoverage::complete(2);
        coverage.source_matches = source_matches;
        if !source_matches {
            // 固定见证，重试时由候选去重拦截，避免认证次数依赖随机种子。
            solver.assert(Exp::Var(x));
        }
        // 原地变异的父本为假，唯一替代值为真，两条路径均接纳。懒生成时两条路径完全相同。
        let paths = [1, 2].map(|signature| {
            if !lazy && signature == 2 {
                solver.assert(Exp::Var(x));
            }
            ResidentPath {
                coverage,
                clause_id: "C".into(),
                signature,
                checkpoint: checkpoint(&mut solver),
                path: path.clone(),
                records: Default::default(),
                pure_definitions: vec![],
            }
        });
        let facts = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
        let mut corpus = Vec::new();
        let mut directory = Directory { classes: BTreeMap::new(), entries: BTreeMap::new() };
        let mut seeds = vec![];
        if lazy {
            seeds = super::super::classifier::order_lazy_seed_paths(&paths, None);
            assert_eq!(seeds, [0, 1]);
        } else {
            let mut sample = super::super::tests::example_sample();
            sample.sample_id = 0;
            sample.path_signature = 1;
            sample.clause_id = "C".into();
            sample.pre_memory.clear();
            sample.pre_registers = BTreeMap::from([("value".into(), json!({"bool":false}))]);
            let id = ClassIdentity {
                scenario_config_id: options.scenario.clone(),
                clause_id: "C".into(),
                path_signature: 1,
                guard_vector: String::new(),
            };
            directory.entries.insert(0, id.clone());
            directory.classes.insert(id, (0, 0));
            corpus.push(sample);
        }
        let timing = run(
            &options,
            (None, false),
            &corpus,
            &corpus,
            &directory,
            &paths,
            &facts,
            &shared,
            &target,
            &seeds,
            &mut NoModel,
            1,
            Duration::ZERO,
        )
        .unwrap();
        assert_eq!(timing["stop_reason"], "candidates-exhausted");
        assert_eq!(timing["completed_samples"], 0);
        assert_eq!(timing["corpus_added"], 0);
        let stop: Value =
            serde_json::from_reader(std::fs::File::open(root.join("campaign-stop.json")).unwrap()).unwrap();
        if source_matches {
            assert_eq!(stop["deferred_smt_reasons"], json!({}));
        } else {
            assert_eq!(stop["stages"]["certify"]["count"], 2);
            assert_eq!(stop["deferred_smt"], 2);
            assert_eq!(stop["deferred_smt_reasons"], json!({"IncompleteCoverage": 2}));
        }
        if lazy {
            assert_eq!(timing["lazy_prestate"]["attempts"], if source_matches { 2 } else { 4 });
            assert_eq!(timing["lazy_prestate"]["deferred"], if source_matches { 0 } else { 2 });
            assert_eq!(timing["lazy_prestate"]["retried"], if source_matches { 0 } else { 2 });
            assert_eq!(timing["lazy_prestate"]["succeeded"], 0);
        } else {
            assert_eq!(timing["solver_attempts"], 2);
        }
        assert_eq!(lines(&root.join("mutations.jsonl")), Vec::<Value>::new());
        std::fs::remove_dir_all(root).unwrap();
    }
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
    let mut options = test_options(output);
    options.scenario = "黄金回归".into();
    let identity = ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: "LOAD".into(),
        path_signature: 123,
        guard_vector: "0".into(),
    };
    let directory = Directory { classes: BTreeMap::from([(identity.clone(), (0, 0))]), entries: BTreeMap::new() };
    let selection = FeedbackSelection::None;
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (mut writer, mut state, _) = CampaignOutput::open(
        &options,
        Some(&isa),
        &directory,
        &[],
        std::slice::from_ref(&identity),
        FeedbackState::new(&selection),
        &selection,
        (None, false),
        Instant::now(),
        false,
    );
    state.pending = samples.len();
    state.rounds.in_flight[0] = samples.len();
    let schedule = Arc::new(CampaignSchedule {
        state: Mutex::new(state),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
    });
    let classes = [identity.clone()];
    for (sample, observed) in samples.into_iter().zip(observations) {
        let index = sample.sample_id as usize;
        let row = json!({"sample_id":sample.sample_id,"sample":sample,"clause_id":sample.clause_id,"path_signature":123,"guard_vector":"0"});
        let input = Prepared {
            judged_sample: Some(sample.clone()),
            sample,
            record: json!({"operator":"given","actual_certified":true,"actual_identity":identity}),
            judged: Some(row.clone()),
            certificate: Some(row),
            payload_chain_classes: Vec::new(),
            hardware_only: false,
            extraction: Duration::ZERO,
            feature: None,
            parent_entry: None,
            #[cfg(feature = "fuzz-mab")]
            mab_arm: None,
        };
        writer.record(
            &options,
            &classes,
            &schedule,
            Submission {
                input,
                cluster_id: Some(0),
                reservation: Reservation {
                    schedule: schedule.clone(),
                    class: Some(0),
                    is_lazy_retry: false,
                    mutation: None,
                },
            },
            Some(ExecutionResult::from_json(index, observed)),
        );
    }
    writer.finish(&options, &selection, &json!({}), &schedule.state.lock().unwrap());
}

pub(super) fn test_options(output: &Path) -> Options {
    Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: output.to_owned(),
        random_seed: 0,
        budget: None,
        fuzz_producers: None,
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
    }
}

#[test]
fn rule_counts_include_known_bug_under_all_policies() {
    let mut results = output::DifftestResults::default();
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
                    assert_eq!(lines(&self.output.join("difftest-results.jsonl"))[0]["sample_id"], 2);
                    assert_eq!(lines(&self.output.join("corpus-added.jsonl"))[0]["input_id"], "mutant:2");
                }
                (Some((reason, control)), 3, true) => {
                    wait_until(
                        || (1..=2).all(|id| self.output.join(format!("difftest/input-{id:06}/child.pid")).exists()),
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
fn campaign_certify_all_compares_fast_and_certified_results() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_certify_all_compares_fast_and_certified_results"
    )) {
        let panic = std::panic::catch_unwind(|| {
            check_hardware_campaign(None, 1, None, 1, false, KnownBugPolicy::Filter, true, true);
        })
        .unwrap_err();
        assert!(panic.downcast_ref::<String>().unwrap().contains("快档与认证档结果不同"));
    }
}

struct MockCampaignRunner {
    worker: std::path::PathBuf,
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
        request: super::super::platform::runners::ExecutionRequest<'_>,
    ) -> ExecutionResult {
        use super::super::platform::{
            observation::{ObservedSideOutcome, RunStatus},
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
        let outcome = run_command(&mut command, Some(request.stop), Duration::from_secs(8)).unwrap();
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
            let known = std::fs::read_to_string(directory.join("known.json")).unwrap() == "true";
            (
                trap("DUT", 5, known.then_some(0x20000000)),
                trap("REF", 13, Some(0x20000000)),
                "dut!=ref",
                RunStatus::Completed,
            )
        };
        let mut observation = DifftestObservation::from_sides(
            sample.sample_id,
            bucket.into(),
            Some(&case.expected),
            dut,
            reference,
            status,
        );
        observation.evidence = outcome.evidence().as_object().unwrap().clone();
        observation.evidence.extend(json!({"phase":"execute","reason":"cause","log":log_path,"elf_sha256":"相同的测试程序","log_complete":true})
            .as_object().unwrap().clone());
        ExecutionResult::new(request.submit_index, observation)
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
if i==1:
 while '"sample_id":3' not in (root/'difftest-results.jsonl').read_text():time.sleep(.01)
print("标准输出",flush=True)
print("标准错误",file=sys.stderr,flush=True)
known=(i==2) if policy=="seed" else (i==3)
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
    let mut config = PlatformConfig::load(&config_path, None).unwrap().unwrap();
    // 替身仅产生两侧观测，由平台公共入口匹配完整根因键、应用策略并写回证据。
    config.rules = Default::default();
    config.rules.known_bug_policy = known_bug_policy;
    config.rules.known_bugs.push(json!({"rule_id":"R-XS-001","reason":"测试用已知异常","key":{
        "direction":"ref","isla":{"trap":13},"dut_check":null,"ref_check":null,
        "dut":{"kind":"sync_trap","cause":5,"tval":536870912,"trap_priv":null,"source_priv":null},
        "ref":{"kind":"sync_trap","cause":13,"tval":536870912,"trap_priv":null,"source_priv":null}
    }}));
    let config = Arc::new(config);
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let platform =
        Platform::new(config, Arc::new(Riscv64Isa::with_replay(replay)), Arc::new(MockCampaignRunner { worker }))
            .unwrap();
    parent.path_signature = 123;
    parent.sample_id = 0;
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
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
        control_percent: 100,
        certify_all,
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: None,
        feedback: crate::isarch::fuzz::FeedbackSelection::All,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
        max_rounds: None,
        stop_on_bugs: None,
        stall_samples: None,
        stall_seconds: None,
        time_limit_seconds: None,
        known_bug_policy,
        dag_cov_enabled: false,
        dag_cov_interval_secs: 120,
        dag_cov_output: None,
        dag_cov_protected_paths: Vec::new(),
        difftest: Some(Selection { platform: Arc::new(platform), workers: 2 }),
    };
    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: String::new(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(parent.sample_id, identity.clone())]),
        classes: BTreeMap::from([(identity, (0, parent.sample_id))]),
    };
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
    let timing = run(
        &options,
        (None, false),
        std::slice::from_ref(&parent),
        std::slice::from_ref(&parent),
        &directory,
        &[],
        &[],
        &shared,
        &crate::isarch::target::RV64::default(),
        &[],
        &mut model,
        threads,
        Duration::from_nanos(77),
    )
    .unwrap();
    let samples = lines(&output.join("mutants.jsonl"));
    let records = lines(&output.join("mutations.jsonl"));
    let judged = lines(&output.join("judged.jsonl"));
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
        samples.iter().map(|sample| sample["sample_id"].as_u64().unwrap()).collect::<BTreeSet<_>>(),
        (1..=executed as u64).collect::<BTreeSet<_>>()
    );
    let read_summary =
        |name| -> Value { serde_json::from_reader(std::fs::File::open(output.join(name)).unwrap()).unwrap() };
    assert_eq!(read_summary("findings-summary.json")["attempts"], executed);
    assert_eq!(read_summary("findings-summary.json")["executed"], if cancel.is_some() { 0 } else { 3 });
    assert_eq!(timing["stages"]["execute_test"]["count"], executed);
    assert_eq!(timing["stages"]["update_corpus"]["count"], executed);
    assert_eq!(timing["stages"]["mutate"]["count"], 0);
    assert_eq!(timing["stages"]["initial_corpus_solve"], json!({"total_ns":77,"count":1,"mean_ns":77.0}));
    if cancel.is_none() {
        assert_eq!(timing["stages"]["certify"]["count"], 3);
    }
    let stages = read_summary("campaign-stop.json");
    assert_eq!(
        stages["outcome_execution"],
        json!({
            "by_ctor": {"Memory_Exception":{"can_retire":false,"generated":executed,
                "hardware_executed":if cancel.is_some() { 0 } else { 3 },"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}},
            "retire": {"generated":0,"hardware_executed":0,"unobserved":0,
                "top_rejection_reason":null,"top_rejection_count":0}
        })
    );
    assert_eq!(read_summary("run-manifest.json")["stages"], stages["stages"]);
    assert_eq!(read_summary("feedback-summary.json")["stages"], stages["stages"]);
    let feedback = read_summary("feedback-summary.json");
    assert_eq!(feedback["selection"], "all");
    assert_eq!(feedback["initial"]["model_semantic"]["class_value_buckets"], 42);
    assert_eq!(feedback["initial"]["model_semantic"]["classes"][0]["potential"], 204);
    // 多个对照重放同一前态，语料只入账一次。
    let expected_corpus_added = usize::from(cancel.is_none());
    assert_eq!(feedback["corpus_added"], expected_corpus_added);
    assert_eq!(std::fs::read_dir(output.join("difftest")).unwrap().count(), executed);
    for row in &rows {
        let id = row["sample_id"].as_u64().unwrap() as usize;
        assert_eq!(row["sample"], judged.iter().find(|row| row["sample_id"] == id).unwrap()["sample"]);
        assert_eq!(records.iter().find(|row| row["sample_id"] == id).unwrap()["actual_certified"], true);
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
        assert_eq!(ids.into_iter().collect::<BTreeSet<_>>(), BTreeSet::from([1, 2]));
    } else {
        assert_eq!(ids, vec![2, 3, 1]);
        let observations = lines(&output.join("feedback-observations.jsonl"));
        assert_eq!(observations[0]["novel"], true);
        let known =
            observations.iter().find(|observation| observation["finding"]["mismatch_category"] == "known_bug").unwrap();
        assert_eq!(known["finding"]["rule_id"], "R-XS-001");
        assert_eq!(known["finding"]["known_bug_policy"], policy);
        let evidence = read_summary(if known_bug_policy == KnownBugPolicy::Seed {
            "difftest/input-000002/result.json"
        } else {
            "difftest/input-000003/result.json"
        });
        assert_eq!(evidence["mismatch"]["rule_id"], "R-XS-001");
        assert_eq!(evidence["mismatch"]["policy"], policy);
        let summary = read_summary("findings-summary.json");
        assert_eq!(summary["known_bugs"], 1);
        assert_eq!(summary["allowed_mismatches"], 0);
        assert_eq!(summary["new_disagreements"], 1);
        assert_eq!(lines(&output.join("corpus-added.jsonl")).len(), expected_corpus_added);
        if known_bug_policy == KnownBugPolicy::Seed {
            assert_eq!(lines(&output.join("corpus-added.jsonl"))[0]["input_id"], "mutant:2");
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

#[test]
fn shared_signature_is_scoped_to_clause_and_round_requires_every_class() {
    let identities = [("A", "0"), ("A", "1"), ("B", "0"), ("C", "0")].map(|(clause, guard)| ClassIdentity {
        scenario_config_id: "scenario".into(),
        clause_id: clause.into(),
        path_signature: 42,
        guard_vector: guard.into(),
    });
    assert_eq!(neighbors(&identities[0], &identities, &[0, 0, 0, 0]), [1]);
    assert_eq!(neighbors(&identities[2], &identities, &[0, 0, 0, 0]), Vec::<usize>::new());
    assert_eq!(
        targets_by_path(&identities),
        BTreeMap::from([(("A", 42), vec![0, 1]), (("B", 42), vec![2]), (("C", 42), vec![3])])
    );
    let mut rounds = RoundProgress::new(4);
    for _ in 0..20 {
        rounds.complete(0);
    }
    assert_eq!(rounds.completed, 0);
    rounds.complete(2);
    rounds.complete(3);
    assert_eq!(rounds.completed, 0);
    rounds.complete(1);
    assert_eq!(rounds.completed, 1);
}

#[test]
fn stop_thresholds_count_rounds_and_sample_stalls() {
    let now = Instant::now();
    let mut stop = StopProgress::new(now);
    stop.record(false, false, now);
    stop.record(false, false, now);
    assert_eq!(stop.reason(Some(1), None, None, None, 1, now), Some("max-rounds"));
    assert_eq!(stop.reason(None, None, Some(2), None, 0, now), Some("stall-samples"));
    assert_eq!(stop.reason(None, None, None, Some(1), 0, now + Duration::from_secs(1)), Some("stall-seconds"));
}

struct StubMutator;
impl super::super::Mutator for StubMutator {
    fn mutate(&self, parent: &Sample, record: &Value, _: &mut rand_chacha::ChaCha8Rng) -> Sample {
        let mut sample = parent.clone();
        sample.pre_registers.insert("test".into(), json!({"i64":record["sample_id"].to_string()}));
        sample
    }
}

struct StubRunner {
    broken: std::path::PathBuf,
    coverage: std::path::PathBuf,
}

impl StubRunner {
    fn execute(&self, index: usize, sample: Sample) -> ExecutionResult {
        let ordinal = index - 1;
        let (bucket, reason) = match ordinal {
            1 | 2 => ("agree", None),
            3 => ("dut!=ref", Some("rd")),
            4 => ("dut!=ref", Some("memory")),
            5 => ("cancelled", None),
            6 => ("dut!=ref", Some("cause")),
            _ => panic!("替身收到未预期样本"),
        };
        let mut observation = difftest::tests::mock_comparison(index, sample.sample_id, bucket);
        observation.evidence.insert("reason".into(), json!(reason));
        observation.mismatch.group_key["fixture"] = json!(reason);
        if ordinal == 6 {
            use super::super::platform::observation::MismatchCategory;
            observation.mismatch.category = MismatchCategory::KnownBug;
            observation.mismatch.rule_id = Some("R-TEST".into());
            observation.mismatch.details.insert("policy".into(), json!("seed"));
        }
        let mut result = ExecutionResult::new(index, observation);
        if ordinal == 4 {
            result.coverage_file = Some(self.broken.clone());
        }
        if ordinal == 2 {
            result.coverage_file = Some(self.coverage.clone());
        }
        result.perf_counters.insert("hardware_cycles".into(), ordinal as u64);
        result
    }
}

#[test]
fn campaign_round_limit_drains_in_flight_and_restores_corpus_and_feedback() {
    if run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_round_limit_drains_in_flight_and_restores_corpus_and_feedback"
    )) {
        check_stub_campaign(true);
    }
}

#[test]
fn stub_campaign_drains_reverse_results_after_stall_limit() {
    check_stub_campaign(false);
}

fn check_stub_campaign(stop_on_round: bool) {
    use super::super::{feedback::FeedbackSource, Mutator, Session};
    let _signals = difftest::SIGNAL_TEST_LOCK.lock().unwrap();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-stub-campaign-{stop_on_round}-{nonce}"));
    std::fs::create_dir(&root).unwrap();
    let mut options = test_options(&root);
    options.feedback = "model_semantic,verilator_cov,dut_native_perf".parse().unwrap();
    options.known_bug_policy = KnownBugPolicy::Seed;
    options.max_rounds = stop_on_round.then_some(1);
    options.stall_samples = (!stop_on_round).then_some(1);
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let mut second = parent.clone();
    second.sample_id = 1;
    second.pre_memory[0].value = Some(2);
    let parents = [parent, second];
    let identity = ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: String::new(),
        path_signature: parents[0].path_signature,
        guard_vector: "0".into(),
    };
    let directory = Directory {
        classes: BTreeMap::from([(identity.clone(), (0, 0))]),
        entries: BTreeMap::from([(0, identity.clone()), (1, identity.clone())]),
    };
    let classes = [identity.clone()];
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (mut writer, mut state, _) = CampaignOutput::open(
        &options,
        Some(&isa),
        &directory,
        &parents,
        &classes,
        FeedbackState::with_mode(&options.feedback, options.feedback_mode),
        &options.feedback,
        (None, false),
        Instant::now(),
        false,
    );
    let initial = state.feedback.snapshot();
    state.pending = 7;
    state.rounds.in_flight[0] = 7;
    let schedule = Arc::new(CampaignSchedule {
        state: Mutex::new(state),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
    });
    let (sender, receiver) = crossbeam::channel::bounded(7);
    for index in 2..=7 {
        let parent_index = usize::from(index == 2);
        let parent = &parents[parent_index];
        let mut record = json!({"sample_id":index,"operator":"A","actual_certified":true,"actual_identity":identity,
            "parent_corpus_entry":{"identity":identity,"input_id":format!("initial:{}",parent.sample_id)}});
        let mut sample = StubMutator.mutate(parent, &record, &mut random_stream(0, "fixture", index));
        sample.sample_id = index;
        record["parent_sample_id"] = json!(parent.sample_id);
        let row = json!({"sample_id":index,"path_signature":sample.path_signature,"guard_vector":"0","sample":sample});
        let feature = (index == 3).then(|| Feature {
            identity: identity.clone(),
            buckets: BTreeSet::from(["new-point".into()]),
            potential: 4,
            context: Default::default(),
        });
        sender
            .send(Submission {
                input: Prepared {
                    judged_sample: Some(sample.clone()),
                    sample,
                    record,
                    judged: Some(row.clone()),
                    certificate: Some(row),
                    payload_chain_classes: Vec::new(),
                    hardware_only: false,
                    extraction: Duration::ZERO,
                    feature,
                    parent_entry: Some((0, parent_index)),
                    #[cfg(feature = "fuzz-mab")]
                    mab_arm: None,
                },
                cluster_id: Some(schedule.state.lock().unwrap().baseline.next_batch(1)[0]),
                reservation: Reservation {
                    schedule: schedule.clone(),
                    class: Some(0),
                    is_lazy_retry: false,
                    mutation: None,
                },
            })
            .unwrap();
    }
    // 此条只占待发队列，达标后取消，不属于替身要执行的六条样本。
    sender
        .send(Submission {
            input: prepared_for_reassignment(8),
            cluster_id: Some(0),
            reservation: Reservation {
                schedule: schedule.clone(),
                class: Some(0),
                is_lazy_retry: false,
                mutation: None,
            },
        })
        .unwrap();
    drop(sender);
    let broken = root.join("broken.dat");
    let coverage = root.join("complete.dat");
    std::fs::write(&broken, "COVERAGE-3\nC 'bad").unwrap();
    std::fs::write(&coverage, "COVERAGE-3\nC 'point' 5\n").unwrap();
    let stub = StubRunner { broken: broken.clone(), coverage: coverage.clone() };
    let mut hardware = Some(DifftestExecutor::stub_batch(6, move |index, sample| stub.execute(index, sample)));
    assert_eq!(
        consume(&options, &classes, &schedule, &mut writer, &mut hardware, receiver, 6, None, None, 2).1.is_none(),
        true
    );
    drop(hardware);
    let state = schedule.state.lock().unwrap();
    assert_eq!(state.pending, 0);
    assert_eq!(state.progress.completed, 5);
    assert_eq!(state.admitted, 4);
    assert_eq!(state.entries[0][0].children_executed, 4);
    assert_eq!(state.entries[0][1].children_executed, 1);
    assert_eq!(state.entries[0][1].children_novel_buckets, 0);
    assert_eq!(state.entries[0][0].children_known_bugs, 1);
    assert_eq!(state.entries[0][0].children_new_disagreements, 2);
    assert_eq!(state.entries[0][0].children_novel_buckets, 2);
    assert_eq!(schedule.producer_stop.reason(), Some(if stop_on_round { "max-rounds" } else { "stall-samples" }));
    if stop_on_round {
        writer.finish(&options, &options.feedback, &initial, &state);
    }
    let rows = lines(&root.join("difftest-results.jsonl"));
    assert_eq!(rows.iter().map(|row| row["sample_id"].as_u64().unwrap()).collect::<Vec<_>>(), [7, 6, 5, 4, 3, 2]);
    assert_eq!(rows[2]["classification"], "disagreement");
    assert_eq!(rows[2]["coverage_errors"], json!([{"path":broken,"error":"覆盖文件末行不完整"}]));
    assert_eq!((broken.exists(), coverage.exists()), (false, false));
    let observations = lines(&root.join("observations.jsonl"));
    assert_eq!(
        observations.iter().map(|row| row["new_coverage"].as_u64().unwrap()).collect::<Vec<_>>(),
        [0, 0, 0, 0, 2, 0]
    );
    assert_eq!(state.feedback.verilator.as_ref().unwrap().snapshot(), json!({"hits":{"point":5}}));
    assert_eq!(state.feedback.dut_perf.as_ref().unwrap().snapshot(), json!({"counters":{"hardware_cycles":16}}));
    drop(state);
    drop(writer);

    if !stop_on_round {
        let ledger = lines(&root.join("ledger.jsonl"));
        assert_eq!(ledger.iter().map(|row| row["sample_id"].as_u64().unwrap()).collect::<Vec<_>>(), [7, 6, 5, 4, 3, 2]);
        std::fs::remove_dir_all(root).unwrap();
        return;
    }
    let logs = [
        "corpus.jsonl",
        "corpus-added.jsonl",
        "feedback-state.jsonl",
        "coverage-points.dict.jsonl",
        "hardware-only-corpus.jsonl",
        "mutants.jsonl",
        "mutations.jsonl",
        "ledger.jsonl",
        "judged.jsonl",
        "classified.jsonl",
        "certified.jsonl",
        "observations.jsonl",
        "feedback-observations.jsonl",
        "difftest-results.jsonl",
        "findings.jsonl",
        "hardware-timing.jsonl",
        "schedule-scores.jsonl",
    ];
    let history = logs.map(|name| std::fs::read_to_string(root.join(name)).unwrap());
    let link_dir = root.join("links");
    std::fs::create_dir(&link_dir).unwrap();
    let link = link_dir.join("alias.jsonl");
    std::os::unix::fs::symlink("../corpus.jsonl", &link).unwrap();
    options.corpus = Some(link);
    for (name, complete) in logs.iter().zip(&history) {
        let text = match *name {
            "feedback-state.jsonl" => format!("{complete}{{\"sample_id\":"),
            "coverage-points.dict.jsonl" => format!("{complete}[1,\"孤立点\"]\n[2,"),
            _ => format!("{complete}{{\"sample_id\":8}}\n{{\"sample_id\":"),
        };
        std::fs::write(root.join(name), text).unwrap();
    }
    let session = Session::new(&options).unwrap();
    let samples = &session.corpus;
    let judged = samples
        .iter()
        .map(|sample| {
            Some(json!({"sample":sample,"path_signature":sample.path_signature,
        "guard_vector":"0","guard_unique":true,"post_unique":true}))
        })
        .collect::<Vec<_>>();
    let directory = Directory::reconfirm(&options.scenario, &samples, &judged, &root, Some(&isa)).unwrap();
    assert_eq!(directory.classes.len(), 1);
    assert_eq!(directory.entries.len(), 6);
    let (writer, resumed, _) = CampaignOutput::open(
        &options,
        Some(&isa),
        &directory,
        samples,
        &classes,
        FeedbackState::with_mode(&options.feedback, options.feedback_mode),
        &options.feedback,
        session.campaign_history(),
        Instant::now(),
        false,
    );
    assert_eq!(resumed.keys.len(), 6);
    assert_eq!(samples.iter().map(|sample| sample.sample_id).collect::<Vec<_>>(), [0, 1, 7, 5, 4, 3]);
    assert_eq!(resumed.entries[0][2].origin, "known_bug_seed");
    assert_eq!(resumed.entries[0][2].input_id, "mutant:7");
    assert_eq!(resumed.feedback.model.unwrap().snapshot()["class_value_buckets"], 5);
    assert_eq!(resumed.feedback.verilator.unwrap().snapshot(), json!({"hits":{"point":5}}));
    assert_eq!(resumed.feedback.dut_perf.unwrap().snapshot(), json!({"counters":{"hardware_cycles":16}}));
    drop(writer);
    drop(session);
    // 单独模拟只有完整输出、尚未开始写提交行的中断。
    std::fs::write(
        root.join("ledger.jsonl"),
        format!("{}{{}}\n", std::fs::read_to_string(root.join("ledger.jsonl")).unwrap()),
    )
    .unwrap();
    for _ in 0..2 {
        Session::new(&options).unwrap();
        for (name, expected) in logs.iter().zip(&history) {
            let actual = std::fs::read_to_string(root.join(name)).unwrap();
            assert!(actual.lines().eq(expected.lines()), "{name} 历史逐行恢复结果不同");
            assert_eq!(&actual, expected, "{name} 历史原始字节发生变化");
        }
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_rolls_back_first_write_and_rejects_committed_damage() {
    let root = std::env::temp_dir().join(format!("compact-crash-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let mut child = parent.clone();
    child.sample_id = 1;
    record_sample_feedback(&root, &parent, vec![(child, None)], FeedbackSelection::None);
    let journal = root.join("feedback-state.jsonl");
    let history = std::fs::read_to_string(&journal).unwrap();
    let (initial, commit) = history.split_once('\n').unwrap();
    let ledger = root.join("ledger.jsonl");
    let original = std::fs::read_to_string(&ledger).unwrap();
    let corpus = root.join("corpus.jsonl");
    let seed = std::fs::read_to_string(&corpus).unwrap();
    let identity = json!({"scenario_config_id":"场景","clause_id":"","path_signature":123,"guard_vector":"0"});
    let ledger_line = |id| {
        format!(
            "{}\n",
            json!({
                "scene":"场景","sample_id":id,"mutant":"mutant-0001","operator":"A","parent_sample_id":0,
                "parent_path":123,"parent_path_alias":"P01","parent_class_id":null,
                "actual_path":123,"actual_path_alias":"P01","actual_class_id":0,"guard_vector":"0",
                "status":"stay","result":{"unit":true},"judge_cause":null,"parent_identity":identity,"actual_identity":identity
            })
        )
    };
    assert_eq!(original, ledger_line(1));
    for damaged in [String::new(), ledger_line(9)] {
        std::fs::write(&ledger, &damaged).unwrap();
        assert!(std::panic::catch_unwind(|| recover_history(&root)).is_err());
        assert_eq!(std::fs::read_to_string(&ledger).unwrap(), damaged);
    }
    std::fs::write(&ledger, original).unwrap();
    // 提交行即使已经是合法 JSON，缺少换行也必须撤回本次样本。
    std::fs::write(&journal, format!("{initial}\n{}", commit.trim_end())).unwrap();
    std::fs::write(&corpus, format!("{seed}{{}}\n")).unwrap();
    for _ in 0..2 {
        recover_history(&root);
        assert_eq!(std::fs::read_to_string(&journal).unwrap(), format!("{initial}\n"));
        assert_eq!(std::fs::read_to_string(&corpus).unwrap(), seed);
        assert_eq!(std::fs::read(&ledger).unwrap(), b"");
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_imports_legacy_rows_and_replays_all_feedback_modes() {
    use super::super::{feedback::FeedbackMode, io};
    let root = std::env::temp_dir().join(format!("compact-legacy-{}", std::process::id()));
    let source = root.join("old");
    let output = root.join("new");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::create_dir(&output).unwrap();
    let selection = FeedbackSelection::All;
    let feature = Feature::example("0", "cause:2");
    let classes = [feature.identity.clone()];
    let directory = Directory { classes: BTreeMap::from([(classes[0].clone(), (0, 0))]), entries: BTreeMap::new() };
    let modes = [
        FeedbackMode::Scalar,
        FeedbackMode::VectorUarch,
        FeedbackMode::FcovIsa,
        FeedbackMode::DataDiversity,
        FeedbackMode::FcovData,
    ];
    let mut expected = modes.map(|mode| FeedbackState::with_mode(&selection, mode));
    let name = |id| {
        format!(
            "\x01f\x02../rtl/encarsia_boom_all30.sv\x01l\x02{id:05}\x01h\x02TOP.core.frontend.{}",
            "level.".repeat(23)
        )
    };
    let base: BTreeMap<_, _> = (0..2048).map(|id| (name(id), 3u64)).collect();
    let mut legacy = io::JsonLines::open(&source.join("feedback-state.jsonl"), false);
    let mut rows = String::new();
    for id in 0..32u64 {
        let mut points = base.clone();
        if id != 0 {
            points.remove(&name(id));
            points.insert(name(0), id + 3);
            points.insert(name(2048 + id % 2), id);
        }
        let perf = BTreeMap::from([("hardware_cycles".to_owned(), id + 1)]);
        for state in &mut expected {
            state.record_observation(Some(&feature), None, Some(&points), Some(&perf));
        }
        let row = json!({"sample_id":id,"text":"历史记录"}).to_string();
        legacy.record(&json!({"sample_id":id,"model":feature,"points":points,"perf":perf,
            "rows":{"mutants.jsonl":[rows.len(),row]}}));
        rows.push_str(&row);
        rows.push('\n');
    }
    legacy.flush();
    let old_bytes = legacy.len();
    drop(legacy);
    let mutants = source.join("mutants.jsonl");
    std::fs::write(&mutants, &rows[..rows.len() - 2]).unwrap();
    for _ in 0..2 {
        recover_history(&source);
        assert_eq!(std::fs::read_to_string(&mutants).unwrap(), rows);
    }
    let options = test_options(&output);
    let open = |mode, source: &Path, resume| {
        let (writer, state, last) = CampaignOutput::open(
            &options,
            None,
            &directory,
            &[],
            &classes,
            FeedbackState::with_mode(&selection, mode),
            &selection,
            (Some(source), resume),
            Instant::now(),
            false,
        );
        assert_eq!(last, Some(31));
        drop(writer);
        state.feedback.snapshot()
    };
    // 32 轮中 1..=31 各缺席一次，两个新增点分别累加偶数和奇数。
    let hits: BTreeMap<_, _> = (0..2050)
        .map(|id| {
            (
                name(id),
                match id {
                    0 => 592,
                    1..=31 => 93,
                    32..=2047 => 96,
                    2048 => 240,
                    2049 => 256,
                    _ => unreachable!(),
                },
            )
        })
        .collect();
    let fixed = |mode| {
        let mut snapshot = json!({
            "model_semantic":{"rounds":0,"class_value_buckets":1,"classes":[{
                "identity":{"scenario_config_id":"场景","clause_id":"","path_signature":1,"guard_vector":"0"},
                "buckets":["cause:2"],"potential":9,"last_new_round":0
            }]},
            "verilator_cov":{"hits":hits},"dut_native_perf":{"counters":{"hardware_cycles":528}}
        });
        let dims = |front, decode, rename| {
            json!({"frontend_bp":front,"decode_ctrl_csr":decode,
            "rename_dispatch_rob":rename,"exu_arith_fp_vec":0,"lsu_mem_queue":0,"mmu_ptw_pmp":0,
            "cache_mshr":0,"core_other":0})
        };
        match mode {
            FeedbackMode::Scalar => (),
            FeedbackMode::VectorUarch => {
                snapshot["vector_uarch"] = json!({
                    "mode":"vector_uarch","subspace_discoveries":dims(2050,0,2),
                    "verilator_subspace_points":dims(2050,0,0),"perf_subspace_hazard_tiers":dims(0,0,0),
                    "dim_weights":{"frontend_bp":0.021609,"decode_ctrl_csr":1.0,"rename_dispatch_rob":0.414214,
                        "exu_arith_fp_vec":1.0,"lsu_mem_queue":1.0,"mmu_ptw_pmp":1.0,"cache_mshr":1.0,"core_other":1.0},
                    "hazard_tiers_discovered":0,"concurrent_hazard_pairs":0,"stall_tiers_discovered":2,
                    "uncore_filtered_points":0,"total_point_observations":32,"total_perf_observations":32
                })
            }
            FeedbackMode::FcovIsa => {
                snapshot["fcov_isa"] = json!({
                    "mode":"fcov_isa","unique_signatures":1,"unique_obligations":2,
                    "total_observations":32,"semantic_subspace_discoveries":dims(0,2,1),
                    "hazard_tiers_discovered":0,"concurrent_hazard_pairs":0,
                    "stall_tiers_discovered":2,"total_perf_observations":32
                })
            }
            FeedbackMode::DataDiversity => {
                snapshot["data_diversity"] = json!({
                    "unique_state_fingerprints":0,"unique_boundary_buckets":0,"unique_reg_transitions":0,
                    "unique_mem_fingerprints":0,"tracked_reg_bitmaps":0,"total_observations":0,
                    "subspace_discoveries":dims(0,0,0)
                })
            }
            FeedbackMode::FcovData => {
                snapshot["fcov_isa"] = json!({
                    "mode":"fcov_data","unique_signatures":1,"unique_obligations":2,
                    "total_observations":32,"semantic_subspace_discoveries":dims(0,2,1),
                    "stall_tiers_discovered":2
                });
                snapshot["data_diversity"] = json!({
                    "unique_state_fingerprints":0,"unique_boundary_buckets":0,"unique_reg_transitions":0,
                    "unique_mem_fingerprints":0,"tracked_reg_bitmaps":0,"total_observations":0,
                    "subspace_discoveries":dims(0,0,0)
                });
            }
        }
        snapshot
    };
    let imported = open(modes[0], &source, false);
    assert_eq!(imported, expected[0].snapshot());
    assert_eq!(imported, fixed(modes[0]));
    let journal = output.join("feedback-state.jsonl");
    let dict = output.join("coverage-points.dict.jsonl");
    let records = lines(&journal);
    assert_eq!(records[0]["point_baseline"].as_array().unwrap().len(), 2048);
    assert_eq!(records[1]["point_set"], json!([[0, 4], [2048, 1]]));
    assert_eq!(records[1]["point_drop"], json!([1]));
    assert_eq!(lines(&dict).len(), 2050);
    assert!(records.iter().all(|row| row.get("rows").is_none() && row.get("points").is_none()));
    for (mode, state) in modes.into_iter().zip(expected) {
        recover_history(&output);
        let resumed = open(mode, &output, true);
        assert_eq!(resumed, state.snapshot());
        assert_eq!(resumed, fixed(mode));
        assert_eq!(std::fs::read(output.join("mutants.jsonl")).unwrap(), b"");
    }
    assert_eq!(
        (old_bytes, journal.metadata().unwrap().len(), dict.metadata().unwrap().len()),
        (15_344_340, 25_337, 488_840)
    );
    for (path, from, to) in
        [(&journal, r#""point_set":[[0,4],[2048,1]]"#, r#""point_set":[[0,9],[2048,1]]"#), (&dict, "00000", "90000")]
    {
        let original = std::fs::read_to_string(path).unwrap();
        assert_eq!(original.matches(from).count(), 1);
        let damaged = original.replace(from, to);
        std::fs::write(path, &damaged).unwrap();
        assert!(std::panic::catch_unwind(|| recover_history(&output)).is_err());
        assert_eq!(std::fs::read_to_string(path).unwrap(), damaged);
        std::fs::write(path, original).unwrap();
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_resume_rejects_damage_between_complete_rows() {
    use super::super::{io, Session};
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_resume_rejects_damage_between_complete_rows"
    )) {
        return;
    }
    let root = std::env::temp_dir().join(format!("damaged-campaign-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let corpus = root.join("corpus.jsonl");
    io::write_lines(&corpus, &[super::super::tests::example_sample()]);
    let mut options = test_options(&root);
    options.corpus = Some(corpus);
    let content = "{\"sample_id\":7}\n{\"sample_id\":\n{\"sample_id\":9}\n";
    for name in ["ledger.jsonl", "feedback-state.jsonl", "corpus.jsonl"] {
        let path = root.join(name);
        std::fs::write(&path, content).unwrap();
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Session::new(&options)))
            .err()
            .expect("中段损坏必须报错");
        let message = panic.downcast_ref::<String>().unwrap();
        assert!(message.contains(name) && message.contains("第 2 行损坏"), "{message}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), content);
        std::fs::remove_file(path).unwrap();
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_import_uses_history_maximum_and_attributes_control_to_mutant_parent() {
    use super::super::{io, Session};
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_import_uses_history_maximum_and_attributes_control_to_mutant_parent"
    )) {
        return;
    }
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("imported-campaign-{nonce}"));
    let source = root.join("source");
    let output = root.join("run");
    std::fs::create_dir_all(&source).unwrap();
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut parent: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    parent.path_signature = 123;
    parent.sample_id = 7;
    parent.class_id = Some(0);
    let mut representative = parent.clone();
    representative.sample_id = 0;
    representative.pre_memory[0].value = Some(2);
    io::write_lines(&source.join("corpus.jsonl"), &[representative, parent.clone()]);
    io::write_lines(
        &source.join("corpus-added.jsonl"),
        &[json!({"sample_id":7,"input_id":"mutant:7","origin":"novel"})],
    );
    io::write_lines(&source.join("ledger.jsonl"), &[json!({"sample_id":41})]);
    assert_eq!(super::super::report::recorded_max_sample_id(&source, &source.join("difftest")), Some(41));
    io::write_json(&source.join("rejected-chained-sequence.json"), &[json!({"sample_id":99,"reason":"拒绝签发"})]);
    let inputs = root.join("control.jsonl");
    let mutations = root.join("control.json");
    let mut witness = parent.clone();
    witness.sample_id = 0;
    witness.pre_memory[0].value = Some(1);
    io::write_lines(&inputs, &[witness]);
    io::write_json(
        &mutations,
        &json!([{"sample_id":0,"operator":"M1","address":2149580800u64,
        "old_value":0x6cd8d05321u64,"new_value":0x6cd8d05301u64,"bits":[5],
        "parent_path_signature":123,"parent_class_id":0,"parent_sample_id":7}]),
    );
    let mut options = test_options(&output);
    options.corpus = Some(source.join("corpus.jsonl"));
    options.inputs = Some(inputs);
    options.mutations = Some(mutations);
    options.budget = Some(1);
    options.control_percent = 100;
    let identity = ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: String::new(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(0, identity.clone()), (7, identity.clone())]),
        classes: BTreeMap::from([(identity.clone(), (0, 0))]),
    };
    let session = Session::new(&options).unwrap();
    let mut model = TestModel {
        rows: Vec::new(),
        calls: Vec::new(),
        result: parent.result.clone(),
        fast_result: None,
        output: &output,
        streaming: false,
        cancel: None,
    };
    let timing = run(
        &session.options,
        session.campaign_history(),
        &session.corpus,
        &session.corpus,
        &directory,
        &[],
        &[],
        &SharedState::<B64>::empty(Symtab::new()),
        &crate::isarch::target::RV64::default(),
        &[],
        &mut model,
        1,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(timing["completed_samples"], 1);
    let rows = lines(&output.join("mutations.jsonl"));
    assert_eq!(rows[0]["sample_id"], 100);
    assert_eq!(rows[0]["parent_sample_id"], 7);
    assert_eq!(rows[0]["parent_corpus_entry"], json!({"identity":identity,"input_id":"mutant:7"}));
    let lineage: Value = serde_json::from_slice(&std::fs::read(output.join("corpus-lineage.json")).unwrap()).unwrap();
    let origins = lineage["origins"].as_array().unwrap();
    assert_eq!(origins.iter().find(|group| group["origin"] == "initial").unwrap()["children_executed"], 0);
    assert_eq!(origins.iter().find(|group| group["origin"] == "novel").unwrap()["children_executed"], 1);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn weighted_scheduler_keeps_service_bounded_with_twenty_high_rewards() {
    let mut scheduler = FeedbackScheduler::new(vec![1.0, 1.0, 1.0]);
    let mut last = [0; 3];
    let mut longest = [0; 3];
    for time in 1..=20 {
        scheduler.set_scores(vec![10000.0, 1.0, 1.0]);
        let class = scheduler.order()[0];
        scheduler.scheduled(class);
        longest[class] = longest[class].max(time - last[class]);
        last[class] = time;
    }
    assert_eq!(scheduler.counts, [16, 2, 2]);
    assert_eq!(longest, [3, 7, 8]);
}

#[test]
fn feedback_scheduler_overdue_and_shared_last_served_stay_in_sync() {
    let assert_matches_full_sort = |scheduler: &FeedbackScheduler| {
        let mut expected: Vec<usize> = (0..scheduler.counts.len()).collect();
        expected.sort_by(|&a, &b| scheduler.cmp_classes(a, b));
        assert_eq!(scheduler.order(), expected);
    };

    let mut scheduler = FeedbackScheduler::new(vec![100.0, 1.0, 1.0]);
    assert_matches_full_sort(&scheduler);

    // 第 1 步调度 class 0（position = 1），随后同轮两次 grow() 产生共享 last_served == 1 的类 3、4。
    let first = scheduler.order()[0];
    assert_eq!(first, 0);
    scheduler.scheduled(first);
    assert_matches_full_sort(&scheduler);

    scheduler.grow(1.0);
    assert_matches_full_sort(&scheduler);
    scheduler.grow(1.0);
    assert_matches_full_sort(&scheduler);
    assert_eq!(scheduler.last_served, vec![1, 0, 0, 1, 1]);

    // 连续调度 25 步：覆盖 threshold == 0（pos=10）以及 pos=11 时过期类被调度且类 3、4 同时新晋过期。
    let mut observed_overdue_with_shared_threshold = false;
    for _ in 0..25 {
        let len2 = 2 * scheduler.counts.len();
        let next = scheduler.order()[0];
        let next_was_overdue = scheduler.position.saturating_sub(scheduler.last_served[next]) >= len2;
        let next_threshold = (scheduler.position + 1).checked_sub(len2);
        let shared_newly_overdue = next_threshold
            .filter(|&t| t > 0)
            .map_or(0, |t| scheduler.last_served.iter().filter(|&&ls| ls == t).count());
        if next_was_overdue && shared_newly_overdue >= 2 {
            observed_overdue_with_shared_threshold = true;
        }
        scheduler.scheduled(next);
        assert_matches_full_sort(&scheduler);
    }
    assert!(observed_overdue_with_shared_threshold);
    assert_eq!(scheduler.counts, vec![18, 2, 2, 2, 2]);
    assert_eq!(scheduler.order(), vec![0, 1, 2, 3, 4]);
}

pub(in crate::isarch::fuzz) fn record_sample_feedback(
    output: &Path,
    parent: &Sample,
    cases: Vec<(Sample, Option<ExecutionResult>)>,
    selection: FeedbackSelection,
) {
    let mut options = test_options(output);
    options.feedback = selection;
    options.known_bug_policy = KnownBugPolicy::Seed;
    record_feedback_cases(&options, parent, cases, |_| {});
}

fn record_feedback_cases(
    options: &Options,
    parent: &Sample,
    cases: Vec<(Sample, Option<ExecutionResult>)>,
    configure: impl FnOnce(&mut Schedule),
) -> Schedule {
    let classes = [ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: parent.clause_id.clone(),
        path_signature: parent.path_signature,
        guard_vector: "0".into(),
    }];
    let identity = &classes[0];
    let directory = Directory {
        classes: BTreeMap::from([(identity.clone(), (0, parent.sample_id))]),
        entries: BTreeMap::from([(parent.sample_id, identity.clone())]),
    };
    let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
    let (mut writer, mut state, _) = CampaignOutput::open(
        options,
        Some(&isa),
        &directory,
        std::slice::from_ref(parent),
        &classes,
        FeedbackState::with_mode(&options.feedback, options.feedback_mode),
        &options.feedback,
        (None, false),
        Instant::now(),
        options.difftest.is_some(),
    );
    configure(&mut state);
    let initial = state.feedback.snapshot();
    state.pending = cases.len();
    state.rounds.in_flight[0] = cases.len();
    let schedule = Arc::new(CampaignSchedule {
        state: Mutex::new(state),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now(),
    });
    for (sample, result) in cases {
        let record = json!({"sample_id":sample.sample_id,"operator":"A","actual_identity":identity,
            "parent_sample_id":parent.sample_id,"parent_corpus_entry":{"identity":identity,"input_id":"initial:0"}});
        let row = json!({"sample_id":sample.sample_id,"clause_id":sample.clause_id,
            "path_signature":sample.path_signature,"guard_vector":"0","sample":sample});
        let feature = options
            .feedback
            .enabled("model_semantic")
            .then(|| super::super::feedback::extract(&sample, identity, &isa));
        writer.record(
            options,
            &classes,
            &schedule,
            Submission {
                input: Prepared {
                    judged_sample: Some(sample.clone()),
                    sample,
                    record,
                    judged: Some(row.clone()),
                    certificate: Some(row),
                    payload_chain_classes: Vec::new(),
                    hardware_only: false,
                    extraction: Duration::ZERO,
                    feature,
                    parent_entry: Some((0, 0)),
                    #[cfg(feature = "fuzz-mab")]
                    mab_arm: None,
                },
                cluster_id: Some(0),
                reservation: Reservation {
                    schedule: schedule.clone(),
                    class: Some(0),
                    is_lazy_retry: false,
                    mutation: None,
                },
            },
            result,
        );
    }
    let state = Arc::into_inner(schedule).unwrap().state.into_inner().unwrap();
    assert_eq!(state.pending, 0);
    write_corpus_lineage(&options.output, &state.entries);
    writer.finish(options, &options.feedback, &initial, &state);
    state
}

#[test]
fn concurrent_candidates_are_claimed_once_before_certification() {
    let schedule = test_schedule(0);
    let mut sample = super::super::tests::example_sample();
    sample.path_signature = 0;
    std::thread::scope(|scope| {
        let jobs = (0..16).map(|_| scope.spawn(|| schedule.claim_candidate(&sample, 123))).collect::<Vec<_>>();
        assert_eq!(jobs.into_iter().map(|job| usize::from(job.join().unwrap())).sum::<usize>(), 1);
    });
    assert!(schedule.claim_candidate(&sample, 124));
    assert_eq!(schedule.state.lock().unwrap().pending, 0);
}

#[test]
fn invalid_attempts_leave_effective_progress_unchanged_and_have_a_separate_limit() {
    let now = Instant::now();
    let mut progress = StopProgress::new(now);
    for _ in 0..1023 {
        progress.invalid_attempt();
    }
    assert_eq!(progress.reason(None, None, Some(1), None, 0, now), None);
    progress.record(false, false, now);
    for _ in 0..1024 {
        progress.invalid_attempt();
    }
    assert_eq!((progress.completed, progress.stalled, progress.bugs), (1, 1, 0));
    assert_eq!(progress.reason(None, None, Some(2), None, 0, now), Some("consecutive-invalid-attempts"));
}

#[test]
fn stage_totals_merge_and_zero_counts_are_well_defined() {
    let mut stage = Stage::default();
    assert_eq!(stage.snapshot(), json!({"total_ns":0,"count":0,"mean_ns":0.0}));
    stage.record(Duration::from_nanos(2));
    let mut other = Stage::default();
    other.record(Duration::from_nanos(5));
    stage.merge(other);
    assert_eq!(stage.snapshot(), json!({"total_ns":7,"count":2,"mean_ns":3.5}));
}

#[test]
fn 硬件专用样本只奖励父条目且不写入模型认证账本() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-hardware-only-{nonce}"));
    std::fs::create_dir(&root).unwrap();
    let mut options = test_options(&root);
    options.feedback = "verilator_cov".parse().unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let identity = ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: parent.clause_id.clone(),
        path_signature: parent.path_signature,
        guard_vector: "0".into(),
    };
    let directory = Directory {
        classes: BTreeMap::from([(identity.clone(), (0, 0))]),
        entries: BTreeMap::from([(0, identity.clone())]),
    };
    let classes = [identity.clone()];
    let (mut writer, mut state, _) = CampaignOutput::open(
        &options,
        None,
        &directory,
        std::slice::from_ref(&parent),
        &classes,
        FeedbackState::with_mode(&options.feedback, options.feedback_mode),
        &options.feedback,
        (None, false),
        Instant::now(),
        false,
    );
    state.pending = 1;
    state.rounds.in_flight[0] = 1;
    let schedule = Arc::new(CampaignSchedule { state: Mutex::new(state), ..test_schedule(1) });
    let mut input = prepared_for_reassignment(1);
    input.hardware_only = true;
    input.judged = None;
    input.certificate = None;
    input.parent_entry = Some((0, 0));
    input.record = json!({"operator":"generic_mut","parent_corpus_entry":{"identity":identity,"input_id":"initial:0"},"actual_identity":null});
    input.sample.class_id = None;
    input.sample.pre_registers.insert("test".into(), json!({"i64":"1"}));
    input.sample.terminal =
        isla_lib::executor::samples::Terminal::SailException { throw_location: "hardware_only".into() };
    let mut result = ExecutionResult::new(1, difftest::tests::mock_comparison(1, 1, "agree"));
    let coverage = root.join("coverage.dat");
    std::fs::write(&coverage, "COVERAGE-3\nC 'point' 5\n").unwrap();
    result.coverage_file = Some(coverage);
    writer.record(
        &options,
        &classes,
        &schedule,
        Submission {
            input,
            cluster_id: Some(0),
            reservation: Reservation {
                schedule: schedule.clone(),
                class: Some(0),
                is_lazy_retry: false,
                mutation: None,
            },
        },
        Some(result),
    );
    let state = schedule.state.lock().unwrap();
    writer.finish(&options, &options.feedback, &json!({}), &state);
    assert_eq!((state.admitted, state.hw_only_admitted, state.hits[0]), (0, 1, 0));
    assert_eq!(state.entries[0][0].children_executed, 1);
    assert!(!state.entries[0][1].smt_parent_eligible);
    let ledger = lines(&root.join("ledger.jsonl"));
    assert_eq!(ledger.len(), 1);
    assert!(ledger[0]["actual_identity"].is_null() && ledger[0]["actual_class_id"].is_null());
    assert_eq!(lines(&root.join("hardware-only-corpus.jsonl")).len(), 1);
    assert!(lines(&root.join("certified.jsonl")).is_empty());
    assert!(lines(&root.join("judged.jsonl")).is_empty());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn sdmodel_hardware_only_entries_are_excluded_from_smt_parent_selection() {
    let certified_sample = super::super::tests::example_sample();
    assert!(!is_hardware_only_sample(&certified_sample));

    let mut sd_sample = certified_sample.clone();
    #[cfg(feature = "fuzz-drvfuzz")]
    {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let mut rng = super::super::random_stream(7, "sdmodel-isolation-test", 0);
        super::super::drvfuzz::apply_sdmodel_mutation(&mut sd_sample, &isa, &mut rng, true);
    }
    #[cfg(not(feature = "fuzz-drvfuzz"))]
    {
        sd_sample.terminal =
            isla_lib::executor::samples::Terminal::SailException { throw_location: "hardware_only".to_owned() };
        sd_sample.result = serde_json::Value::Null;
        sd_sample.ret_val.clear();
        sd_sample.post_registers.clear();
    }
    assert!(is_hardware_only_sample(&sd_sample));

    let mut certified_entry =
        CorpusEntry::new(certified_sample, "initial:1".into(), "initial", ShadowSlots::Unreplayable, true);
    // Give the certified entry higher selection count so an unfiltered scheduler would prefer sd_entry.
    certified_entry.selections = 10;
    let sd_entry = CorpusEntry::new(sd_sample, "mutant:99".into(), "novel", ShadowSlots::Unreplayable, false);

    let mut state = Schedule::new(
        vec![vec![certified_entry, sd_entry]],
        FeedbackState::new(&FeedbackSelection::All),
        true,
        Instant::now(),
    );

    let targets = [0usize];
    // SMT parent selection MUST pick entry 0 (certified), never entry 1 (SDModel).
    assert_eq!(state.select_parent_entry(0, &targets, MutationOperator::Smt, None, true, false), Some(0));
    assert!(!state.shadow_eligible(0, 1, true));

    // Concrete/SDModel parent selection CAN pick entry 1 (lower selections).
    #[cfg(feature = "fuzz-drvfuzz")]
    assert_eq!(state.select_parent_entry(0, &targets, MutationOperator::DrvFuzz, None, false, false), Some(1));

    // When all SMT-eligible entries are exhausted, SMT parent selection returns None instead of
    // falling back to the SDModel entry (preventing sample_mutation.rs invariant panics).
    state.exhausted.insert((0, 0, 0, MutationOperator::Smt));
    assert_eq!(state.select_parent_entry(0, &targets, MutationOperator::Smt, None, true, false), None);
    state.shadow_enabled = true;
    let eligibility = RoundEligibility {
        options: &test_options(Path::new(".")),
        control_classes: &BTreeSet::new(),
        quota: None,
        enabled_ops: &[MutationOperator::Smt],
    };
    assert!(!state.class_active(0, &eligibility));
    #[cfg(feature = "fuzz-drvfuzz")]
    assert!(state.class_active(0, &RoundEligibility { enabled_ops: &[MutationOperator::DrvFuzz], ..eligibility }));
}

#[test]
fn campaign_deadline_uses_soft_stop_without_internal_error() {
    let _guard = program_control::SoftStopGuard::new();
    let schedule = CampaignSchedule {
        state: Mutex::new(Schedule::new(
            vec![Vec::new()],
            FeedbackState::new(&FeedbackSelection::None),
            false,
            Instant::now(),
        )),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now() - Duration::from_secs(5),
    };
    schedule.trigger_deadline();
    assert!(schedule.producer_stop.requested());
    assert_eq!(schedule.producer_stop.reason(), Some("time-limit"));
    assert!(program_control::soft_stop_active());
    // 正常时间预算截止不得污染全局 program_control::reason()（避免被判为 internal-error / exit 124）。
    assert_eq!(program_control::reason(), None);
    assert!(!difftest::cancelled_requested());
    // 首次停止原因保留：先发生其他停止原因时，后续截止不覆盖。
    let schedule2 = CampaignSchedule {
        state: Mutex::new(Schedule::new(
            vec![Vec::new()],
            FeedbackState::new(&FeedbackSelection::None),
            false,
            Instant::now(),
        )),
        changed: Condvar::new(),
        producer_stop: ProducerStop::default(),
        deadline_reached: std::sync::atomic::AtomicBool::new(false),
        campaign_started: Instant::now() - Duration::from_secs(5),
    };
    schedule2.stop("stop-on-bugs");
    schedule2.trigger_deadline();
    assert_eq!(schedule2.producer_stop.reason(), Some("stop-on-bugs"));
    assert_eq!(program_control::reason(), None);
}

#[cfg(feature = "fuzz-drvfuzz")]
#[test]
fn drvfuzz_only_scores_ignore_model_feedback_and_use_parent_credit() {
    let classes = vec![
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c0".into(),
            path_signature: 1,
            guard_vector: "0".into(),
        },
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c1".into(),
            path_signature: 2,
            guard_vector: "1".into(),
        },
    ];
    let mut e0 = CorpusEntry::new(
        super::super::tests::example_sample(),
        "initial:0".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    let mut e1 = CorpusEntry::new(
        super::super::tests::example_sample(),
        "initial:1".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    e0.children_novel_buckets = 0;
    e1.children_novel_buckets = 4; // DRVFuzz transition credit

    let mut state =
        Schedule::new(vec![vec![e0], vec![e1]], FeedbackState::new(&FeedbackSelection::All), true, Instant::now());
    state.drvfuzz_mode = super::super::drvfuzz::DrvFuzzMode::Only;
    // Mark class 0 as known-bug in findings (which model_semantic would penalize), and verify
    // drvfuzz_only still gives class 0 base=1.0 and class 1 base=1.0*(1+4/8)=1.5 purely from credit.
    state.findings[0] = (true, false);
    state.update_scores(&classes);
    let scores = &state.weighted.as_ref().unwrap().scores;
    assert_eq!(scores[0], 1.0);
    assert_eq!(scores[1], 1.5);
}

#[test]
fn path_jump_cli_options_parse_and_validate() {
    use crate::isarch::fuzz::PathJumpMode;
    assert_eq!("off".parse::<PathJumpMode>().unwrap(), PathJumpMode::Off);
    assert_eq!("near75_far25".parse::<PathJumpMode>().unwrap(), PathJumpMode::Near75Far25);
    assert_eq!("NEAR75_FAR25".parse::<PathJumpMode>().unwrap(), PathJumpMode::Near75Far25);
    assert!("unknown".parse::<PathJumpMode>().is_err());

    let mut opts = getopts::Options::new();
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
        "fuzz-path-jump-mode",
        "fuzz-shadow-prob",
        "fuzz-mut-smt-timeout",
    ] {
        opts.optopt("", name, "", "");
    }
    for flag in [
        "fuzz-certify-all",
        "fuzz-generic-mut",
        "check-samples",
        "check-samples-judge",
        "judge-resident",
        "judge-resident-out",
        "judge-resident-fast",
        "judge-resident-batch-size",
    ] {
        opts.optflag("", flag, "");
    }
    let base_args = ["--fuzz-mode", "campaign", "--fuzz-scenario", "s", "--fuzz-output", "output/fuzz-unit/parse-only"];
    let default_matches = opts.parse(base_args).unwrap();
    let parsed_default = Options::parse(&default_matches).unwrap();
    assert_eq!(parsed_default.path_jump_mode, PathJumpMode::Near75Far25Guided);
    assert_eq!(parsed_default.shadow_prob, None);

    let mut args = base_args.to_vec();
    args.extend(["--fuzz-path-jump-mode", "near75_far25", "--fuzz-shadow-prob", "35"]);
    let parsed = Options::parse(&opts.parse(args).unwrap()).unwrap();
    assert_eq!(parsed.path_jump_mode, PathJumpMode::Near75Far25);
    assert_eq!(parsed.shadow_prob, Some(35));

    let mut guided_args = base_args.to_vec();
    guided_args.extend(["--fuzz-path-jump-mode", "near75_far25_guided"]);
    assert_eq!(
        Options::parse(&opts.parse(guided_args).unwrap()).unwrap().path_jump_mode,
        PathJumpMode::Near75Far25Guided
    );

    for (mode, control) in [("campaign", "100"), ("judge-only", "0"), ("replay-log", "0")] {
        let mut conflict = base_args.to_vec();
        conflict[1] = mode;
        conflict.extend(["--fuzz-path-jump-mode", "guided", "--fuzz-control-percent", control]);
        assert!(Options::parse(&opts.parse(conflict).unwrap()).err().unwrap().contains("--fuzz-path-jump-mode"));
    }

    #[cfg(feature = "fuzz-ablation")]
    {
        let mut conflict = base_args.to_vec();
        conflict.extend(["--fuzz-path-jump-mode", "near75_far25", "--fuzz-generic-mut"]);
        assert!(Options::parse(&opts.parse(conflict).unwrap()).err().unwrap().contains("--fuzz-path-jump-mode"));
    }

    let mut bad = base_args.to_vec();
    bad.extend(["--fuzz-shadow-prob", "101"]);
    assert!(Options::parse(&opts.parse(bad).unwrap()).is_err());

    let mut smt_to = base_args.to_vec();
    smt_to.extend(["--fuzz-mut-smt-timeout", "5"]);
    assert_eq!(Options::parse(&opts.parse(smt_to).unwrap()).unwrap().mut_smt_timeout_secs, Some(5));

    let mut bad_to = base_args.to_vec();
    bad_to.extend(["--fuzz-mut-smt-timeout", "0"]);
    assert!(Options::parse(&opts.parse(bad_to).unwrap()).is_err());
}

fn jump_guard(record_id: usize, condition: Sym) -> isla_lib::executor::RegionMergeRecord<B64> {
    use isla_lib::{
        executor::{RegionMergeRecord, RegionRecordOutcome},
        ir::{regions::RegionPoint, Name},
    };
    use std::collections::HashSet;

    RegionMergeRecord {
        record_id,
        parent_record: None,
        arm: "root",
        function: Name::from_u32(0),
        branch_pc: record_id,
        join: RegionPoint::Instruction(record_id + 1),
        condition,
        source_loc: SourceLoc::unknown(),
        depth: 0,
        outcome: RegionRecordOutcome::Merged,
        value_symbols: Arc::new(HashSet::new()),
        input_symbols: Arc::new(HashSet::new()),
        single_arm_reads: Arc::from([]),
        memory_reads: Arc::from([]),
    }
}

#[test]
fn campaign_类内耗尽后仍可翻转守卫的父类不得提前结束首轮() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_类内耗尽后仍可翻转守卫的父类不得提前结束首轮"
    )) {
        return;
    }
    use isla_lib::smt::smtlib::{bits64, Exp};

    // A 可在类内变异。B 的守卫为 x != 00，守卫为 0 时只有种子本身可满足。
    let ([mut a], [a_facts]) = super::super::tests::two_bit_input_path();
    a.clause_id = "A".into();
    let mut b = a.clone();
    b.clause_id = "B".into();
    b.signature = 124;
    let context = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&context, b.checkpoint.clone());
    let Val::Symbolic(x) = b.path.pre["x"] else { unreachable!() };
    let guard = solver
        .define_const(Exp::Not(Box::new(Exp::Eq(Box::new(Exp::Var(x)), Box::new(bits64(0, 2))))), SourceLoc::unknown());
    b.records = vec![jump_guard(0, guard)].into();
    let b_facts = FastFacts::analyze(&b.path, &mut solver, &b.records).unwrap();
    b.checkpoint = checkpoint(&mut solver);

    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/round-within-exhausted");
    std::fs::create_dir_all(&output).unwrap();
    let mut options = test_options(&output);
    options.path_jump_mode = super::super::PathJumpMode::Near75Far25;
    options.max_rounds = Some(1);
    // 单生产者先后选择 A、B、A 的类内变异，随后从 B 近跳。
    options.random_seed = 11;
    options.budget = Some(3);
    let paths = [a, b];
    let mut directory = Directory { classes: BTreeMap::new(), entries: BTreeMap::new() };
    let corpus = [0, 1].map(|i| {
        let mut seed = super::super::tests::example_sample();
        seed.sample_id = i as u64;
        seed.clause_id.clone_from(&paths[i].clause_id);
        seed.path_signature = paths[i].signature;
        seed.pre_memory.clear();
        seed.pre_registers.insert("x".into(), json!({"bits":"00"}));
        let identity = ClassIdentity {
            scenario_config_id: options.scenario.clone(),
            clause_id: seed.clause_id.clone(),
            path_signature: seed.path_signature,
            guard_vector: ["", "0"][i].into(),
        };
        directory.entries.insert(seed.sample_id, identity.clone());
        directory.classes.insert(identity, (0, seed.sample_id));
        seed
    });
    let timing = run(
        &options,
        (None, false),
        &corpus,
        &corpus,
        &directory,
        &paths,
        &[a_facts, b_facts],
        &SharedState::empty(Symtab::new()),
        &crate::isarch::target::RV64::default(),
        &[],
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(timing["exhausted_requests"], 1);
    assert_eq!(timing["stop_reason"], "budget-exhausted");
    assert_eq!(timing["completed_samples"], 3);
    let summary: Value =
        serde_json::from_reader(std::fs::File::open(output.join("feedback-summary.json")).unwrap()).unwrap();
    assert_eq!(summary["path_jump"]["within_class_dispatches"], 3);
    assert_eq!(summary["path_jump"]["near_jump_dispatches"], 1);
    let rows = lines(&output.join("mutations.jsonl"));
    for row in &rows[..2] {
        assert_eq!(row["parent_sample_id"], 0);
        assert_eq!(row["form"], "within_class");
    }
    assert_eq!(rows[2]["parent_sample_id"], 1);
    assert_eq!(rows[2]["parent_corpus_entry"]["identity"]["guard_vector"], "0");
    assert_eq!(rows[2]["jump_kind"], "same_path_guard_flip_1_2_new");
    assert_eq!(rows[2]["actual_identity"]["guard_vector"], "1");
    assert_eq!(rows[2]["actual_certified"], true);
}

#[test]
fn campaign_path_jump_无阴影槽位时直接调度类内变异并竞争认证() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_path_jump_无阴影槽位时直接调度类内变异并竞争认证"
    )) {
        return;
    }
    use isla_lib::smt::smtlib::{bits64, Exp};

    // 高位是可翻转的守卫，低位是类内唯一的自由位。首次调度就应从 00 变为 01。
    let ([mut path], _) = super::super::tests::two_bit_input_path();
    let context = Context::new(Config::new());
    let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
    let Val::Symbolic(high) = path.path.result else { unreachable!() };
    let guard = solver.define_const(Exp::Eq(Box::new(Exp::Var(high)), Box::new(bits64(1, 1))), SourceLoc::unknown());
    path.records = vec![jump_guard(0, guard)].into();
    let facts = FastFacts::analyze(&path.path, &mut solver, &path.records).unwrap();
    path.checkpoint = checkpoint(&mut solver);

    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/path-jump-within");
    std::fs::create_dir_all(&output).unwrap();
    let mut options = test_options(&output);
    options.path_jump_mode = super::super::PathJumpMode::Near75Far25Guided;
    options.random_seed = 3;
    options.budget = Some(1);
    let mut seed = super::super::tests::example_sample();
    seed.pre_memory.clear();
    seed.pre_registers.insert("x".into(), json!({"bits":"00"}));
    let identity = ClassIdentity {
        scenario_config_id: options.scenario.clone(),
        clause_id: seed.clause_id.clone(),
        path_signature: seed.path_signature,
        guard_vector: "0".into(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(seed.sample_id, identity.clone())]),
        classes: BTreeMap::from([(identity.clone(), (0, seed.sample_id))]),
    };
    let timing = run(
        &options,
        (None, false),
        std::slice::from_ref(&seed),
        std::slice::from_ref(&seed),
        &directory,
        &[path],
        &[facts],
        &SharedState::empty(Symtab::new()),
        &crate::isarch::target::RV64::default(),
        &[],
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    let summary: Value =
        serde_json::from_reader(std::fs::File::open(output.join("feedback-summary.json")).unwrap()).unwrap();
    assert_eq!(summary["path_jump"]["near_jump_dispatches"], 0);
    assert_eq!(summary["path_jump"]["far_jump_dispatches"], 0);
    assert_eq!(summary["path_jump"]["within_class_dispatches"], 1);
    assert_eq!(timing["stages"]["mutate"]["count"], 1);
    assert_eq!(timing["stages"]["certify"]["count"], 1);
    let mutations = lines(&output.join("mutations.jsonl"));
    assert_eq!(mutations.len(), 1);
    let row = &mutations[0];
    assert_eq!(row["operator"], "A");
    assert_eq!(row["form"], "within_class");
    assert_eq!(row["target_identity"], json!(identity));
    assert_eq!(row["actual_identity"], row["target_identity"]);
    assert_eq!(row["actual_certified"], true);
    let certs = lines(&output.join("certified.jsonl"));
    assert_eq!(certs.len(), 1);
    assert_eq!(certs[0]["sample"]["sample_id"], row["sample_id"]);
    assert_eq!(certs[0]["guard_vector"], "0");
    assert_eq!(certs[0]["guard_unique"], true);
    assert_eq!(certs[0]["post_unique"], true);
    assert_eq!(certs[0]["sample"]["pre_registers"]["x"]["bits"], "01");
}

#[test]
fn campaign_near75_far25_unlocks_unseeded_paths_guard_flips_dynamic_admission_and_75_25_ratio() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_near75_far25_unlocks_unseeded_paths_guard_flips_dynamic_admission_and_75_25_ratio"
    )) {
        return;
    }
    use crate::isarch::fuzz::PathJumpMode;
    use isla_lib::{
        executor::samples::{fast::FastFacts, ShadowSpec},
        smt::smtlib::{bits64, Exp},
    };

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

    let run_fixture = |mode: PathJumpMode, case_dir: &str| -> (Value, Value, Vec<Value>) {
        let output = Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit").join(case_dir);
        let _ = std::fs::remove_dir_all(&output);
        std::fs::create_dir_all(&output).unwrap();

        let shared = SharedState::empty(Symtab::new());
        let context = Context::new(Config::new());

        // Build 3 solved ResidentPaths across 2 clauses, with ONLY 1 initial seed on (zLOAD, sig=10, guard="00"):
        // 1) (zLOAD, sig=10): 2 guards (4 guard classes: "00", "01", "10", "11") + 6-bit operand + 64-bit passive `satp`
        // 2) (zLOAD, sig=20): unseeded sibling path in same clause (1 guard: "0", "1")
        // 3) (zSTORE, sig=30): unseeded path in another clause (1 guard: "0", "1")
        let build_path = |clause: &str, sig: u64, sel: u64, num_guards: usize| -> (ResidentPath<B64>, FastFacts) {
            let mut solver = Solver::<B64>::new(&context);
            let selector = solver.declare_bitvector(4, SourceLoc::unknown());
            let flags = solver.declare_bitvector(2, SourceLoc::unknown());
            let operand = solver.declare_bitvector(6, SourceLoc::unknown());
            let satp = solver.declare_bitvector(64, SourceLoc::unknown());
            solver.assert_eq(Exp::Var(selector), bits64(sel, 4));
            let mut recs = Vec::new();
            for b in 0..num_guards {
                let g = solver.define_const(
                    Exp::Eq(
                        Box::new(Exp::Extract(b as u32, b as u32, Box::new(Exp::Var(flags)))),
                        Box::new(bits64(1, 1)),
                    ),
                    SourceLoc::unknown(),
                );
                recs.push(jump_guard(b, g));
            }
            let path = SamplePath {
                terminal: Default::default(),
                pre: BTreeMap::from([
                    ("selector".into(), Val::Symbolic(selector)),
                    ("flags".into(), Val::Symbolic(flags)),
                    ("x1".into(), Val::Symbolic(operand)),
                    ("satp".into(), Val::Symbolic(satp)),
                    ("PC".into(), Val::Bits(B64::new(0x8000_1000, 64))),
                ]),
                post: BTreeMap::from([
                    ("nextPC".into(), Val::Bits(B64::new(0x8000_1004, 64))),
                    ("x2".into(), Val::Symbolic(operand)),
                ]),
                result: Val::Unit,
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
            };
            let fact = FastFacts::analyze(&path, &mut solver, &recs).unwrap();
            let resident = ResidentPath {
                coverage: crate::isarch::resident::ClauseCoverage::complete(if clause == "zLOAD" { 2 } else { 1 }),
                clause_id: clause.to_owned(),
                signature: sig,
                checkpoint: checkpoint(&mut solver),
                path,
                records: recs.into(),
                pure_definitions: Vec::new(),
            };
            (resident, fact)
        };

        let (p1, f1) = build_path("zLOAD", 10, 1, 2);
        let (p2, f2) = build_path("zLOAD", 20, 2, 1);
        let (p3, f3) = build_path("zSTORE", 30, 3, 1);
        let paths = vec![p1, p2, p3];
        let facts = vec![f1, f2, f3];

        let mut seed = super::super::tests::example_sample();
        seed.sample_id = 1;
        seed.clause_id = "zLOAD".into();
        seed.path_signature = 10;
        seed.class_id = Some(0);
        seed.pre_memory.clear();
        seed.pre_registers = BTreeMap::from([
            ("selector".into(), json!({"bits": "0001"})),
            ("flags".into(), json!({"bits": "00"})),
            ("x1".into(), json!({"bits": "000000"})),
            ("satp".into(), json!({"bits": format!("{:064b}", 0x8000_0000_0008_0200u64)})),
            ("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)})),
        ]);
        seed.post_registers = BTreeMap::from([
            ("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)})),
            ("x2".into(), json!({"bits": "000000"})),
        ]);
        seed.shadow = Some(ShadowSpec {
            topology: "linear_raw".into(),
            prelude: if cfg!(feature = "fuzz-prelude") { vec![vec![0x0f, 0x10, 0x00, 0x00]] } else { Vec::new() },
            fallthrough: vec![vec![0x13, 0x05, 0x15, 0x00]],
            untaken_target: Vec::new(),
            ..Default::default()
        });

        let seed_identity = ClassIdentity {
            scenario_config_id: "dag-jump-test".into(),
            clause_id: "zLOAD".into(),
            path_signature: 10,
            guard_vector: "00".into(),
        };
        let directory = Directory {
            entries: BTreeMap::from([(seed.sample_id, seed_identity.clone())]),
            classes: BTreeMap::from([(seed_identity, (0, seed.sample_id))]),
        };

        let mut options = test_options(&output);
        options.scenario = "dag-jump-test".into();
        options.random_seed = 42;
        options.budget = Some(60);
        options.fuzz_producers = Some(1);
        options.path_jump_mode = mode;
        options.feedback = FeedbackSelection::None;

        let target = crate::isarch::target::RV64::default();
        use super::super::classifier::{with_campaign_classifier, Classification};
        let certify = |samples: &[Sample]| {
            with_campaign_classifier(&paths, &facts, &shared, &target, None, |classify| {
                samples
                    .iter()
                    .map(|sample| classify(sample, Classification::ExternalCorpus).unwrap())
                    .collect::<Vec<_>>()
            })
        };
        let initial = certify(std::slice::from_ref(&seed)).pop().unwrap().unwrap();
        seed = serde_json::from_value(initial["sample"].clone()).unwrap();
        seed.class_id = Some(0);

        run(
            &options,
            (None, false),
            std::slice::from_ref(&seed),
            std::slice::from_ref(&seed),
            &directory,
            &paths,
            &facts,
            &shared,
            &crate::isarch::target::RV64::default(),
            &[],
            &mut NoModel,
            1,
            Duration::ZERO,
        )
        .unwrap();

        if mode.is_enabled() {
            let corpus: Vec<Sample> = super::super::io::read_lines(&output.join("corpus.jsonl")).collect();
            assert_eq!(corpus.len(), 8);
            let rows = certify(&corpus);
            let restored = Directory::reconfirm(&options.scenario, &corpus, &rows, &output, None).unwrap();
            assert_eq!(restored.classes.len(), 8);
            for sample in &corpus {
                assert_eq!(sample.class_id, Some(restored.local_class_id(sample.sample_id)));
            }
            let ids = corpus.iter().map(|s| (s.path_signature, s.class_id.unwrap())).collect::<BTreeSet<_>>();
            assert_eq!(ids, BTreeSet::from([(10, 0), (10, 1), (10, 2), (10, 3), (20, 0), (20, 1), (30, 0), (30, 1)]));
            let certs: Vec<Value> = super::super::io::read_lines(&output.join("certified.jsonl")).collect();
            let ledger: Vec<Value> = super::super::io::read_lines(&output.join("ledger.jsonl")).collect();
            for row in ledger {
                let identity: ClassIdentity = serde_json::from_value(row["actual_identity"].clone()).unwrap();
                assert_eq!(row["actual_class_id"], restored.classes[&identity].0);
            }
            for sample in corpus.iter().skip(1) {
                let cert = certs.iter().find(|row| row["sample"]["sample_id"] == sample.sample_id).unwrap();
                assert_eq!(cert["sample"], json!(sample));
            }
        }

        let fb: Value =
            serde_json::from_reader(std::fs::File::open(output.join("feedback-summary.json")).unwrap()).unwrap();
        let stats: Value =
            serde_json::from_reader(std::fs::File::open(output.join("statistics.json")).unwrap()).unwrap();
        let mutations: Vec<Value> = crate::isarch::fuzz::io::read_lines(&output.join("mutations.jsonl")).collect();
        (fb, stats, mutations)
    };

    // Default `Off` stays strictly frozen on the single initial class (zLOAD, sig=10, guard="00").
    let (fb_off, _, mutations_off) = run_fixture(PathJumpMode::Off, "path-jump-off");
    assert_eq!(fb_off["path_jump"]["mode"], "off");
    assert_eq!(fb_off["path_jump"]["newly_discovered_paths"], 0);
    assert_eq!(fb_off["path_jump"]["dynamically_admitted_classes"], 0);
    assert!(mutations_off
        .iter()
        .all(|m| m["actual_identity"]["path_signature"] == 10 && m["actual_identity"]["guard_vector"] == "00"));

    // `Near75Far25` unlocks all 3 ResidentPaths, synthesizes unseeded guard vectors ("01", "10", "11"),
    // dynamically admits them into the live Schedule, preserves parent `satp` + `ShadowSpec`,
    // and schedules `near_jump` / `far_jump` at ~75% / ~25%!
    let (fb_on, stats_on, mutations_on) = run_fixture(PathJumpMode::Near75Far25, "path-jump-near75-far25");
    assert_eq!(fb_on["path_jump"]["mode"], "near75_far25");
    // 隔离求解返回的样本经过判定后仍须命中两个没有初始种子的驻留路径。
    let cross_paths = mutations_on
        .iter()
        .filter(|row| {
            row["actual_identity"]["path_signature"] != 10
                && row["parent_path_signature"] != row["actual_identity"]["path_signature"]
        })
        .map(|row| {
            assert_eq!(row["target_identity"], row["actual_identity"]);
            row["actual_identity"]["path_signature"].as_u64().unwrap()
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(cross_paths, BTreeSet::from([20, 30]));
    assert_eq!(fb_on["path_jump"]["total_solved_paths"], 3);
    assert_eq!(fb_on["path_jump"]["initial_seeded_paths"], 1);
    assert_eq!(fb_on["path_jump"]["visited_paths_total"], 3);
    assert_eq!(fb_on["path_jump"]["newly_discovered_paths"], 2);
    // Total semantic classes across the 3 paths = 4 (on sig=10) + 2 (on sig=20) + 2 (on sig=30) = 8; initial was 1.
    assert_eq!(fb_on["path_jump"]["dynamically_admitted_classes"], 7);
    assert_eq!(fb_on["path_jump"]["shadow_inherits"], 60);

    let near_count = stats_on["dag-jump-test/near_jump"]["total"].as_u64().unwrap();
    let far_count = stats_on["dag-jump-test/far_jump"]["total"].as_u64().unwrap();
    assert_eq!((near_count, far_count), (50, 10));
    assert_eq!(mutations_on.iter().filter(|m| m["inherited_shadow"] == true).count(), 60);
    assert_eq!(
        mutations_on
            .iter()
            .map(|m| (
                m["actual_identity"]["clause_id"].as_str().unwrap(),
                m["actual_identity"]["path_signature"].as_u64().unwrap()
            ))
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([("zLOAD", 10), ("zLOAD", 20), ("zSTORE", 30)])
    );

    // `Near75Far25Guided` (`FineGrainedFuzz` Sail-DAG rarity+proximity + `HScheduler` history throttling):
    // unlocks all 3 paths and shifts stale Near parents toward 50/50 Far exploration once local guards saturate.
    let (fb_guided, stats_guided, _) = run_fixture(PathJumpMode::Near75Far25Guided, "path-jump-near75-far25-guided");
    assert_eq!(fb_guided["path_jump"]["mode"], "near75_far25_guided");
    assert_eq!(fb_guided["path_jump"]["visited_paths_total"], 3);
    assert_eq!(fb_guided["path_jump"]["hscheduler_throttled_pulls"], 45);
    assert_eq!(stats_guided["dag-jump-test/near_jump"]["total"], 37);
    assert_eq!(stats_guided["dag-jump-test/far_jump"]["total"], 23);
}

#[test]
fn vector_uarch_schedule_weights_rare_subspaces_without_min8_saturation() {
    use super::super::feedback::{FeedbackMode, UarchSubspace};
    let classes = vec![
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c_exu".into(),
            path_signature: 1,
            guard_vector: "0".into(),
        },
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c_mmu".into(),
            path_signature: 2,
            guard_vector: "1".into(),
        },
    ];
    let mut feedback = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    // Exu dimension is heavily saturated (99 discoveries -> weight = 1/(1+sqrt(99)) ~= 0.0913),
    // while MmuPtwPmp is rare (0 discoveries -> weight = 1.0).
    feedback.global_dim_discoveries[UarchSubspace::ExuArithFpVec as usize] = 99;
    feedback.global_dim_discoveries[UarchSubspace::MmuPtwPmp as usize] = 0;

    let mut p_exu = CorpusEntry::new(
        super::super::tests::example_sample(),
        "p_exu".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    p_exu.selections = 2;
    p_exu.children_novel_buckets = 12;
    p_exu.children_vector_gain[UarchSubspace::ExuArithFpVec as usize] = 12.0;

    let mut p_mmu = CorpusEntry::new(
        super::super::tests::example_sample(),
        "p_mmu".into(),
        "novel",
        ShadowSlots::Unreplayable,
        true,
    );
    p_mmu.selections = 2;
    p_mmu.children_novel_buckets = 3;
    p_mmu.children_vector_gain[UarchSubspace::MmuPtwPmp as usize] = 3.0;

    let e_c0 = p_exu.clone();
    let e_c1 = p_mmu.clone();
    let mut state = Schedule::new(vec![vec![p_exu, p_mmu], vec![e_c1]], feedback, true, Instant::now());
    state.class_vector_gain[0] = e_c0.children_vector_gain;
    state.class_vector_gain[1][UarchSubspace::MmuPtwPmp as usize] = 3.0;

    // Within class 0, p_mmu (3 rare MMU discoveries, weighted 3.0) dominates p_exu (12 saturated Exu discoveries, weighted ~1.10).
    assert_eq!(state.select_parent_entry(0, &[0, 1], MutationOperator::Smt, None, false, false), Some(1));

    // Across classes, class 1 (3 rare MMU discoveries) scores higher than if we replace it with 12 saturated Exu discoveries.
    let mut state_cmp = Schedule::new(
        vec![
            vec![e_c0],
            vec![CorpusEntry::new(
                super::super::tests::example_sample(),
                "m".into(),
                "initial",
                ShadowSlots::Unreplayable,
                true,
            )],
        ],
        {
            let mut fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
            fb.global_dim_discoveries[UarchSubspace::ExuArithFpVec as usize] = 99;
            fb
        },
        true,
        Instant::now(),
    );
    state_cmp.class_vector_gain[0][UarchSubspace::ExuArithFpVec as usize] = 12.0;
    state_cmp.entries[1][0].children_vector_gain[UarchSubspace::MmuPtwPmp as usize] = 3.0;
    state_cmp.class_vector_gain[1][UarchSubspace::MmuPtwPmp as usize] = 3.0;
    state_cmp.update_scores(&classes);
    let scores = &state_cmp.weighted.as_ref().unwrap().scores;
    assert_eq!(scores.as_slice(), &[1.0 + (1.0 + 12.0 / (1.0 + 99.0_f64.sqrt())).ln(), 1.0 + 4.0_f64.ln()]);
}

#[test]
fn ensure_class_grows_vector_gain_and_round_tracking_in_lockstep() {
    use super::super::feedback::{FeedbackMode, UarchSubspace, CORE_SUBSPACE_COUNT};

    let c0 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "c0".into(),
        path_signature: 1,
        guard_vector: "0".into(),
    };
    let c1 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "c1".into(),
        path_signature: 2,
        guard_vector: "1".into(),
    };
    let e0 = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:0".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    let fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let mut state = Schedule::new(vec![vec![e0]], fb, true, Instant::now());
    let directory = Directory { classes: BTreeMap::from([(c0.clone(), (7, 10))]), entries: BTreeMap::new() };
    state.init_classes(std::slice::from_ref(&c0), &directory);
    state.rounds.completed = 3;

    let (idx, newly_registered) = state.ensure_class(&c1);
    assert_eq!(idx, 1);
    assert!(newly_registered);
    assert_eq!(state.classes.len(), 2);
    assert_eq!(state.entries.len(), 2);
    assert_eq!(state.hits.len(), 2);
    assert_eq!(state.findings.len(), 2);
    assert_eq!(state.class_vector_gain.len(), 2);
    assert_eq!(state.last_vector_gain_round.len(), 2);
    assert_eq!(state.last_vector_gain_round[1], 3);
    assert_eq!(state.rounds.active.len(), 2);
    assert_eq!(state.rounds.in_flight.len(), 2);
    assert_eq!(state.rounds.served.len(), 2);

    let mut gain = [0.0; CORE_SUBSPACE_COUNT];
    gain[UarchSubspace::MmuPtwPmp as usize] = 4.0;
    state.record_class_vector_gain(idx, &gain, false);
    state.update_scores(&[c0.clone()]);
    let scores = &state.weighted.as_ref().unwrap().scores;
    assert_eq!(scores.len(), 2);
    // 未完成过尝试的冷门类 c0 绝不施加停滞衰减（decay == 1.0）。
    assert_eq!(scores.as_slice(), &[1.0, 1.0 + 3.0_f64.ln()]);
    // 一旦 c0 首次尝试完成回传（锚定 last_vector_gain_round=3），再经过 3 轮无新增益后正常衰减。
    state.record_class_attempt_completed(0);
    assert_eq!(state.last_vector_gain_round[0], 3);
    state.rounds.completed = 6;
    state.record_class_vector_gain(idx, &[0.0; CORE_SUBSPACE_COUNT], true);
    state.update_scores(&[c0]);
    let scores = &state.weighted.as_ref().unwrap().scores;
    assert_eq!(scores.as_slice(), &[(-0.75_f64).exp(), 1.0 + 3.0_f64.ln()]);
    let sibling = ClassIdentity { guard_vector: "1".into(), ..state.classes[0].clone() };
    assert_eq!(state.ensure_class(&sibling), (2, true));
    assert_eq!(state.ensure_class(&sibling), (2, false));
    assert_eq!(state.class_ids, [7, 0, 8]);
}

#[test]
fn shadow_born_entry_stays_smt_eligible_and_passes_shadow_spec_across_path_jump() {
    use isla_lib::executor::samples::ShadowSpec;

    let mut shadow_parent = super::super::tests::example_sample();
    shadow_parent.shadow = Some(ShadowSpec {
        topology: "linear_raw".into(),
        prelude: vec![0x0000_000fu32.to_le_bytes().to_vec()],
        fallthrough: vec![0x0000_0013u32.to_le_bytes().to_vec()],
        untaken_target: Vec::new(),
        ..Default::default()
    });
    assert!(!is_hardware_only_sample(&shadow_parent));

    let entry =
        CorpusEntry::new(shadow_parent.clone(), "mutant:shadow".into(), "novel", ShadowSlots::Unreplayable, true);
    assert!(entry.smt_parent_eligible);

    let mut jumped_child = super::super::tests::example_sample();
    jumped_child.shadow = None;
    let inherited = super::super::path_jump::inherit_compatible_shadow(&entry.sample, &mut jumped_child, None);
    assert!(inherited, "Shadow-born SMT-eligible parent must pass ShadowSpec across PathJump");
    let spec = jumped_child.shadow.as_ref().expect("child must inherit ShadowSpec");
    assert_eq!(spec.topology, "unverified_inherited");
    assert_eq!(spec.prelude, vec![0x0000_000fu32.to_le_bytes().to_vec()]);
    assert_eq!(spec.fallthrough, vec![0x0000_0013u32.to_le_bytes().to_vec()]);
}

#[cfg(all(feature = "fuzz-shadow", feature = "fuzz-prelude"))]
#[test]
fn 跨路径阴影使用认证后态和真实回放配置() {
    use super::super::{golden_regression::certify_fixture, platform::PlatformConfig};
    use crate::isarch::isa::{riscv::Riscv64Isa, SampleCodec};
    use isla_lib::executor::samples::ShadowSpec;
    let config =
        PlatformConfig::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml"), None)
            .unwrap()
            .unwrap();
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let isa = Riscv64Isa::with_replay(replay);
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut child: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    certify_fixture(&mut child, 0x0000b103);
    let mut small = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    small.harness.reserved[1] = 0x8000_1108;
    let small = Riscv64Isa::with_replay(small);
    assert!(small.generate_case(&child).is_ok());
    let mut parent = child.clone();
    parent.shadow = Some(ShadowSpec {
        topology: "linear_raw".into(),
        prelude: vec![0x0330_000fu32.to_le_bytes().to_vec(); 2],
        fallthrough: vec![0x0000_0013u32.to_le_bytes().to_vec()],
        untaken_target: vec![],
        ..Default::default()
    });
    assert!(matches!(ShadowSlots::inspect(&child, None), ShadowSlots::Unreplayable));
    assert!(matches!(ShadowSlots::inspect(&child, Some(&isa)), ShadowSlots::FlushSlots(_)));
    let mut no_room = child.clone();
    assert!(!super::super::path_jump::inherit_compatible_shadow(&parent, &mut no_room, Some(&small)));
    assert_eq!(no_room.shadow, None);
    let mut raw = child.clone();
    raw.post_registers.clear();
    raw.result = Value::Null;
    let schedule = test_schedule(0);
    let original = schedule.claim_candidate(&child, child.path_signature);
    let mut judged = Some(json!({"sample":child}));
    let mut certificate = judged.clone();
    assert!(super::super::path_jump::inherit_judged_shadow(
        &parent,
        &mut raw,
        &mut judged,
        &mut certificate,
        Some(&isa)
    ));
    // 保留继承字节，原路径的依赖拓扑在新路径上尚未验证。
    let mut expected = parent.shadow.clone().unwrap();
    expected.topology = "unverified_inherited".into();
    assert_eq!(raw.shadow.as_ref(), Some(&expected));
    assert_eq!(judged, certificate);
    child.shadow = Some(expected);
    assert_eq!(judged.unwrap()["sample"], json!(child));
    assert_eq!(corpus::input_key(&raw), corpus::input_key(&child));
    assert_eq!(
        [
            original,
            schedule.claim_candidate(&raw, child.path_signature),
            schedule.claim_candidate(&child, child.path_signature)
        ],
        [true, true, false]
    );
    isa.generate_case(&child).unwrap();
    let spec = parent.shadow.as_mut().unwrap();
    spec.prelude.clear();
    spec.chained_suffix = vec![0x33u32.to_le_bytes().to_vec(); 2];
    spec.main_certified = true;
    spec.chain_certified = true;
    spec.actual_certified = true;
    spec.installed = true;
    let mut raw = parent.clone();
    let mut judged = Some(json!({"sample":raw}));
    let mut certificate = judged.clone();
    assert!(!super::super::path_jump::inherit_judged_shadow(
        &parent,
        &mut raw,
        &mut judged,
        &mut certificate,
        Some(&isa)
    ));
    assert_eq!(raw.shadow, None);
    assert_eq!(judged, certificate);
    assert_eq!(judged.unwrap()["sample"].get("shadow"), None);
}

#[test]
fn 跳转计划共享截止时间且不启动已超时的目标() {
    let started = Instant::now();
    let deadline = started + Duration::from_secs(10);
    let mut invoked = Vec::new();
    // 前两个目标依次耗尽，第三个目标和类内回退到达时预算已用完。
    for (target, elapsed) in [(0, 0), (1, 6), (2, 10), (3, 11)] {
        let now = started + Duration::from_secs(elapsed);
        let attempt: Attempt<(), ()> = solve_jump_target(deadline, now, || {
            invoked.push(target);
            Ok(Err(MutationMiss::Exhausted(())))
        });
        match target {
            0 | 1 => assert!(matches!(attempt, Attempt::ProvenExhausted(()))),
            2 | 3 => assert!(matches!(attempt, Attempt::Deferred)),
            _ => unreachable!(),
        }
    }
    // 读取剩余预算后发生调度延迟，实际进入求解时绝对截止时间已过。
    let delayed: Attempt<(), ()> = solve_jump_target(started, started - Duration::from_secs(1), || {
        invoked.push(4);
        Ok(Ok(()))
    });
    assert!(matches!(delayed, Attempt::Deferred));
    assert_eq!(invoked, [0, 1]);
}

#[test]
fn 类内耗尽只关闭任务且软超时释放预约() {
    let schedule = Arc::new(test_schedule(2));
    let key = (0, 0, 0, MutationOperator::Smt);
    {
        let mut state = schedule.state.lock().unwrap();
        state.path_exhausted = vec![false];
        state.entries[0].push(CorpusEntry::new(
            super::super::tests::example_sample(),
            "父本".into(),
            "initial",
            ShadowSlots::Unreplayable,
            true,
        ));
        state.generating.insert(key);
    }
    let request =
        || Reservation { schedule: schedule.clone(), class: Some(0), is_lazy_retry: false, mutation: Some(key) };
    let first = request();
    let timed_out: Attempt<(), ()> = solve_attempt(Instant::now(), || {
        Err(ExecError::Unproven(SmtError::DeferredQuery {
            source_loc: SourceLoc::unknown(),
            purpose: "interruptible_timeout",
        }))
    });
    assert!(matches!(timed_out, Attempt::Deferred));
    drop(first);
    {
        let mut state = schedule.state.lock().unwrap();
        assert_eq!((state.generating.len(), state.exhausted.len()), (0, 0));
        state.generating.insert(key);
    }
    let mut second = request();
    second.generated(Some(&RoundEligibility {
        options: &test_options(Path::new(".")),
        control_classes: &BTreeSet::new(),
        quota: None,
        enabled_ops: &[MutationOperator::Smt],
    }));
    drop(second);
    let state = schedule.state.lock().unwrap();
    assert_eq!(state.exhausted, BTreeSet::from([key]));
    assert_eq!(state.path_exhausted, [false]);
    assert_eq!((state.unvisited_near_exhausted.len(), state.all_near_exhausted.len()), (0, 0));
}

#[test]
fn 两种字长按架构能力选择阴影指令() {
    use crate::isarch::isa::{
        riscv::{Riscv32Isa, Riscv64Isa},
        FuzzIsa,
    };
    let mut sample = super::super::tests::example_sample();
    let rv32 = Riscv32Isa::new();
    let rv64 = Riscv64Isa::new();
    for (width, isa) in [(32, &rv32 as &dyn FuzzIsa), (64, &rv64 as &dyn FuzzIsa)] {
        sample.pre_registers.remove("misa");
        assert_eq!(isa.shadow_bank_enablement(&sample), (false, false, false));
        for (value, enabled) in [(0, false), (4, true)] {
            sample.pre_registers.insert("misa".into(), json!({"struct":{"bits":{"bits":format!("{value:0width$b}")}}}));
            assert_eq!(isa.shadow_bank_enablement(&sample), (enabled, false, false));
        }
        assert_eq!([16, 32, 64].map(|bits| isa.is_valid_shadow_encoding_width(bits)), [true, true, false]);
        assert_eq!([16, 32].map(|bits| isa.is_compressed_encoding_width(bits)), [true, false]);
        assert_eq!(
            isa.serialization_prelude_candidates(&sample),
            [0x0330_000fu32, 0x0000_100f].map(|word| word.to_le_bytes().to_vec())
        );
    }
}

#[test]
fn 死路径机器码按长度标记和两侧扩展校验() {
    use crate::isarch::isa::{riscv::Riscv64Isa, FuzzIsa};
    let mut sample = super::super::tests::example_sample();
    let isa = Riscv64Isa::new();
    let compressed = 0x0085u16.to_le_bytes();
    assert!(!isa.shadow_encoding_allowed(&sample, &compressed));
    sample.pre_registers.insert("mstatus".into(), json!("0x2200"));
    for (name, value) in [("vlenb", 16), ("vtype", 0), ("vl", 1), ("vstart", 0), ("vcsr", 0)] {
        sample.pre_registers.insert(name.into(), json!({"bits": format!("{value:064b}")}));
    }
    for (misa, expected) in [
        ("0x0", [false, false, false, false]),
        ("0x24", [true, true, false, false]),
        ("0x20002c", [true, true, true, true]),
    ] {
        sample.pre_registers.insert("misa".into(), json!(misa));
        assert_eq!(
            [
                compressed.as_slice(),
                &0x0031_00d3u32.to_le_bytes(),
                &0x0231_00d3u32.to_le_bytes(),
                &0x0200_0057u32.to_le_bytes()
            ]
            .map(|b| isa.shadow_encoding_allowed(&sample, b)),
            expected
        );
    }
    for bytes in [&[0u8, 0][..], &[3, 0], &[1, 0, 0, 0], &[0xff; 4], &[0x13; 3]] {
        assert!(!isa.shadow_encoding_allowed(&sample, bytes));
    }
    let rv32 = crate::isarch::isa::riscv::Riscv32Isa::new();
    for word in [0x0200_003b_u32, 0x0000_3003, 0x0000_3023] {
        assert!(!rv32.shadow_encoding_allowed(&sample, &word.to_le_bytes()));
    }
    assert!(!isa.shadow_encoding_allowed(&sample, &0x0004u16.to_le_bytes()));
    sample.pre_registers.insert("mstatus".into(), json!("0x0"));
    assert_eq!(
        [0x0031_00d3u32, 0x0200_0057].map(|w| isa.shadow_encoding_allowed(&sample, &w.to_le_bytes())),
        [false, false]
    );
    sample.pre_registers.insert("mstatus".into(), json!("0x2200"));
    sample.pre_registers.insert("misa".into(), json!("0x0"));
    let integer_extensions = [0x0200_0033u32, 0x0000_202f];
    assert_eq!(integer_extensions.map(|w| isa.shadow_encoding_allowed(&sample, &w.to_le_bytes())), [false, false]);
    sample.pre_registers.insert("misa".into(), json!("0x1001"));
    assert_eq!(integer_extensions.map(|w| isa.shadow_encoding_allowed(&sample, &w.to_le_bytes())), [true, true]);
    sample.pre_registers.remove("misa");
    let config = super::super::testcase::tests::config("xiangshan");
    let mut replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    assert!(Riscv64Isa::with_replay(replay.clone()).shadow_encoding_allowed(&sample, &compressed));
    sample.pre_registers.insert("misa".into(), json!("0x20002c"));
    replay.mstatus_clear_mask = 0x6600;
    let cleared = Riscv64Isa::with_replay(replay.clone());
    assert_eq!(cleared.shadow_bank_enablement(&sample), (true, false, false));
    replay.mstatus_clear_mask = 0;
    replay.csr_init["misa"] = json!({"dut":"0x20002c","reference":"0x20"});
    replay.writable_misa_mask = 0;
    replay.zifencei = false;
    let isa = Riscv64Isa::with_replay(replay);
    assert_eq!(
        [
            compressed.as_slice(),
            &0x0031_00d3u32.to_le_bytes(),
            &0x0231_00d3u32.to_le_bytes(),
            &0x0200_0057u32.to_le_bytes(),
            &0x100fu32.to_le_bytes()
        ]
        .map(|b| isa.shadow_encoding_allowed(&sample, b)),
        [false, true, false, false, false]
    );
}

#[test]
fn 死路径机器码拒绝保留编码错误字长和越权系统指令() {
    use crate::isarch::isa::{
        riscv::{Riscv32Isa, Riscv64Isa},
        FuzzIsa,
    };

    let mut sample = super::super::tests::example_sample();
    sample.pre_registers.insert("misa".into(), json!("0x200024"));
    sample.pre_registers.insert("mstatus".into(), json!("0x2200"));
    let rv64 = Riscv64Isa::new();
    let rv32 = Riscv32Isa::new();

    // C.ADDIW x0, 0、SYSTEM funct3=4 和 U 态 MRET/SFENCE.VMA 都是编码或特权层面不可执行的候选。
    assert_eq!(
        [
            0x2001u16.to_le_bytes().as_slice(),
            0x0000_4073u32.to_le_bytes().as_slice(),
            0x3020_0073u32.to_le_bytes().as_slice(),
            0x1200_0073u32.to_le_bytes().as_slice()
        ]
        .map(|bytes| rv64.shadow_encoding_allowed(&sample, bytes)),
        [false, false, false, false]
    );
    assert!(!rv32.shadow_encoding_allowed(&sample, &0x0200_1013u32.to_le_bytes()));

    sample.pre_registers.insert("cur_privilege".into(), json!({"enum":"Machine"}));
    assert!(rv64.shadow_encoding_allowed(&sample, &0x3020_0073u32.to_le_bytes()));
}

#[test]
fn 向量死路径仅在已恢复的有效配置下允许依赖配置的运算() {
    use crate::isarch::isa::{riscv::Riscv64Isa, FuzzIsa};

    let mut sample = super::super::tests::example_sample();
    sample.pre_registers.insert("misa".into(), json!("0x200000"));
    sample.pre_registers.insert("mstatus".into(), json!("0x600"));
    let isa = Riscv64Isa::new();
    let dependent = 0x0000_0057u32.to_le_bytes();
    let configuration = 0x0000_7057u32.to_le_bytes();

    assert!(!isa.shadow_encoding_allowed(&sample, &dependent));
    assert!(isa.shadow_encoding_allowed(&sample, &configuration));

    for (name, value) in [("vlenb", 16), ("vtype", 0), ("vl", 1), ("vstart", 0), ("vcsr", 0)] {
        sample.pre_registers.insert(name.into(), json!({"bits": format!("{value:064b}")}));
    }
    assert!(isa.shadow_encoding_allowed(&sample, &dependent));
    sample.pre_registers.insert("vtype".into(), json!({"bits": format!("{:064b}", 1u64 << 63)}));
    assert!(!isa.shadow_encoding_allowed(&sample, &dependent));
}

#[cfg(all(feature = "fuzz-prelude", feature = "fuzz-shadow"))]
#[test]
fn 活前导和死路径分别耗尽() {
    let slots = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true };
    let mut entry = CorpusEntry::new(
        super::super::tests::example_sample(),
        "fixture".into(),
        "initial",
        ShadowSlots::FlushSlots(slots),
        true,
    );
    entry.chain_available = true;
    let mut no_dead = entry.clone();
    no_dead.configure_shadow(false, 0, None);
    assert_eq!(no_dead.shadow_choices(), (false, false));
    assert_eq!(entry.shadow_choices(), (true, true));
    let mut rng = rand::rngs::mock::StepRng::new(1, 0);
    assert!(matches!(entry.choose_shadow(&mut rng), ShadowAttempt::Chained));
    for _ in 0..SHADOW_EXHAUST_LIMIT {
        *entry.failures(ShadowAttempt::Chained, true) += 1;
    }
    assert_eq!(
        (entry.shadow_failures, entry.prepend_chain_failures, entry.forward_chain_failures),
        (0, SHADOW_EXHAUST_LIMIT, 0)
    );
    assert!(matches!(entry.choose_shadow(&mut rng), ShadowAttempt::Dead(_)));
    assert_eq!(entry.shadow_choices(), (true, false));
    entry.shadow_failures = SHADOW_EXHAUST_LIMIT;
    assert_eq!(entry.shadow_choices(), (false, false));
    entry.prepend_chain_failures = 0;
    entry.slots = ShadowSlots::ChainedOnly;
    assert_eq!(entry.shadow_choices(), (false, true));
    entry.slots = ShadowSlots::Unreplayable;
    assert_eq!(entry.shadow_choices(), (false, false));
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 链式序列重复执行获得信用只唤醒可继续生长的非纯对照类() {
    use super::super::{
        golden_regression::certify_fixture,
        platform::{CliOverrides, Platform, PlatformConfig},
    };
    let config =
        PlatformConfig::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml"), None)
            .unwrap()
            .unwrap();
    let platform = Arc::new(Platform::from_config(config, &CliOverrides::default()).unwrap());
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut parent: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    certify_fixture(&mut parent, 0x0000b103);
    parent.sample_id = 0;
    parent.shadow = Some(isla_lib::executor::samples::ShadowSpec {
        chained_suffix: vec![0x33u32.to_le_bytes().to_vec(); 2],
        ..Default::default()
    });
    super::super::classifier::record_chain_proof(&mut parent, true);
    for (limit, control, active) in [(6, 0, true), (6, 100, false), (3, 0, false)] {
        let root = std::env::temp_dir().join(format!("chain-wakeup-{}-{limit}-{control}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let mut options = test_options(&root);
        options.control_percent = control;
        options.feedback = "verilator_cov".parse().unwrap();
        options.difftest = Some(Selection { platform: platform.clone(), workers: 1 });
        let mut child = parent.clone();
        child.sample_id = 1;
        let mut result = ExecutionResult::new(1, difftest::tests::mock_comparison(1, 1, "agree"));
        let coverage = root.join("1.dat");
        std::fs::write(&coverage, "COVERAGE-3\nC 'A' 1\n").unwrap();
        result.coverage_file = Some(coverage);
        let state = record_feedback_cases(&options, &parent, vec![(child, Some(result))], |state| {
            state.chain_limit = limit;
            // 000.json 为异常锚点，需启用倒接模式才允许继续生长。
            state.prepend_enabled = true;
            state.rounds.active[0] = false;
            let entry = &mut state.entries[0][0];
            entry.configure_shadow(false, limit, Some(platform.isa()));
            assert_eq!((entry.chain_credit, entry.chain_available), (0, false));
        });
        std::fs::remove_dir_all(root).unwrap();
        assert_eq!(state.entries[0].len(), 1);
        let entry = &state.entries[0][0];
        assert_eq!((entry.chain_credit, entry.shadow_choices()), (1, (false, limit > 3)));
        assert_eq!(state.rounds.active, vec![active]);
    }
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 链式序列只累计自身有效反馈并记录重复执行增量() {
    use isla_lib::executor::samples::ShadowSpec;
    let root = std::env::temp_dir().join(format!("chain-credit-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    let mut child = parent.clone();
    child.shadow = Some(ShadowSpec {
        chained_suffix: vec![0x33u32.to_le_bytes().to_vec(); 2],
        main_certified: true,
        chain_certified: true,
        actual_certified: true,
        installed: true,
        ..Default::default()
    });
    let cases = [("cancelled", "A"), ("agree", "A"), ("agree", "B"), ("agree", "B")]
        .into_iter()
        .enumerate()
        .map(|(i, (bucket, point))| {
            let id = i + 1;
            child.sample_id = id as u64;
            let mut result = ExecutionResult::new(id, difftest::tests::mock_comparison(id, child.sample_id, bucket));
            let coverage = root.join(format!("{id}.dat"));
            std::fs::write(&coverage, format!("COVERAGE-3\nC '{point}' 1\n")).unwrap();
            result.coverage_file = Some(coverage);
            (child.clone(), Some(result))
        })
        .collect();
    record_sample_feedback(&root, &parent, cases, "verilator_cov".parse().unwrap());
    let admitted = lines(&root.join("corpus-added.jsonl"));
    assert_eq!(admitted.len(), 1);
    assert_eq!((&admitted[0]["sample_id"], &admitted[0]["chain_credit"]), (&json!(2), &json!(1)));
    let journal = lines(&root.join("feedback-state.jsonl"));
    assert!(journal[0].get("sample_id").is_none() && journal[0]["stream_ends"].is_object());
    assert_eq!(journal[3]["sample_id"], 3);
    assert!(journal[3]["point_set"].is_array());
    assert_eq!(
        journal[1..].iter().map(|row| row["chain_gain"].clone()).collect::<Vec<_>>(),
        vec![Value::Null, Value::Null, json!([2, 1]), Value::Null]
    );

    // 续跑和跨目录导入都应恰好恢复一次首次接纳信用和后续增量。
    let identity: ClassIdentity = serde_json::from_value(admitted[0]["identity"].clone()).unwrap();
    child.sample_id = 2;
    let directory = Directory {
        classes: BTreeMap::from([(identity.clone(), (0, parent.sample_id))]),
        entries: BTreeMap::from([(parent.sample_id, identity.clone()), (child.sample_id, identity.clone())]),
    };
    let imported = root.join("imported");
    std::fs::create_dir(&imported).unwrap();
    for (source, output, resume) in [(&root, &root, true), (&root, &imported, false), (&imported, &imported, true)] {
        recover_history(source);
        let mut options = test_options(output);
        options.feedback = "verilator_cov".parse().unwrap();
        let (writer, state, last) = CampaignOutput::open(
            &options,
            None,
            &directory,
            &[parent.clone(), child.clone()],
            std::slice::from_ref(&identity),
            FeedbackState::with_mode(&options.feedback, options.feedback_mode),
            &options.feedback,
            (Some(source), resume),
            Instant::now(),
            false,
        );
        assert_eq!(last, Some(4));
        assert_eq!((state.entries[0][0].chain_credit, state.entries[0][1].chain_credit), (0, 2));
        drop(writer);
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn schedule_update_scores_applies_semantic_prior_and_efficiency_calibration_with_toggle() {
    use super::super::prior::SemanticPriorClass;

    let classes = [
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c_exc".into(),
            path_signature: 1,
            guard_vector: "0".into(),
        },
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c_mem".into(),
            path_signature: 2,
            guard_vector: "0".into(),
        },
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "c_alu".into(),
            path_signature: 3,
            guard_vector: "0".into(),
        },
    ];
    let make_entry = |id: &str| {
        CorpusEntry::new(super::super::tests::example_sample(), id.into(), "initial", ShadowSlots::Unreplayable, true)
    };
    let mut state = Schedule::new(
        vec![vec![make_entry("e0")], vec![make_entry("e1")], vec![make_entry("e2")]],
        FeedbackState::new(&FeedbackSelection::None),
        true,
        Instant::now(),
    );
    state.class_priors =
        vec![SemanticPriorClass::ExceptionTrap, SemanticPriorClass::MemoryPtw, SemanticPriorClass::PlainAlu];

    // 1. w/o prior_table (disabled): all classes receive exact baseline score 1.0.
    state.prior_tracker.set_enabled(false);
    state.update_scores(&classes);
    assert_eq!(state.weighted.as_ref().unwrap().scores.as_slice(), &[1.0, 1.0, 1.0]);

    // 2. Full (prior_table enabled, cold start): exact semantic prior weights [3.0, 2.0, 1.0].
    state.prior_tracker.set_enabled(true);
    state.update_scores(&classes);
    assert_eq!(state.weighted.as_ref().unwrap().scores.as_slice(), &[3.0, 2.0, 1.0]);

    // 3. After 4 zero-gain attempts on ExceptionTrap (eff = 4/8 = 0.5 -> 1.5) and
    //    4 productive attempts on PlainAlu (eff = 20/8 = 2.5 -> 2.5):
    //    PlainAlu adapts above saturated ExceptionTrap while ExceptionTrap stays > 0.
    for _ in 0..4 {
        state.prior_tracker.record(SemanticPriorClass::ExceptionTrap, 0.0);
        state.prior_tracker.record(SemanticPriorClass::PlainAlu, 1.0);
    }
    state.update_scores(&classes);
    assert_eq!(state.weighted.as_ref().unwrap().scores.as_slice(), &[1.5, 2.0, 2.5]);
}

#[test]
fn leave_one_out_feedback_and_prior_cli_combinations_parse_cleanly() {
    use crate::isarch::fuzz::{FeedbackMode, PriorTableMode};

    let mut opts = getopts::Options::new();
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
        "fuzz-path-jump-mode",
        "fuzz-prior-table",
        "fuzz-shadow-prob",
        "fuzz-mut-smt-timeout",
        "fuzz-feedback",
        "fuzz-feedback-mode",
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
    let base = ["--fuzz-mode", "campaign", "--fuzz-scenario", "s", "--fuzz-output", "output/fuzz-unit/loo-parse"];

    // Default enables FcovData + PriorTableMode::Auto (effective_prior_table == true) matching the paper system.
    let default_opts = Options::parse(&opts.parse(base).unwrap()).unwrap();
    assert_eq!(default_opts.feedback_mode, FeedbackMode::FcovData);
    assert_eq!(default_opts.prior_table_mode, PriorTableMode::Auto);
    assert!(default_opts.effective_prior_table());

    // Arm 1: fcov_isa only
    let mut arm1 = base.to_vec();
    arm1.extend(["--fuzz-feedback-mode", "fcov_isa", "--fuzz-feedback", "model_semantic", "--fuzz-prior-table", "on"]);
    let p1 = Options::parse(&opts.parse(arm1).unwrap()).unwrap();
    assert_eq!(p1.feedback_mode, FeedbackMode::FcovIsa);
    assert_eq!(p1.feedback, "model_semantic".parse().unwrap());
    assert!(p1.effective_prior_table());

    // Arm 2: data_diversity only
    let mut arm2 = base.to_vec();
    arm2.extend(["--fuzz-feedback-mode", "data_diversity", "--fuzz-feedback", "data_diversity"]);
    let p2 = Options::parse(&opts.parse(arm2).unwrap()).unwrap();
    assert_eq!(p2.feedback_mode, FeedbackMode::DataDiversity);
    assert_eq!(p2.feedback, "data_diversity".parse().unwrap());
    assert!(p2.effective_prior_table());

    // Arm 3: fcov_isa + data_diversity (Full default, prior enabled via Auto)
    for alias in ["fcov_data", "fcov_isa+data_diversity", "full"] {
        let mut arm3 = base.to_vec();
        arm3.extend(["--fuzz-feedback-mode", alias, "--fuzz-feedback", "model_semantic,data_diversity"]);
        let p3 = Options::parse(&opts.parse(arm3).unwrap()).unwrap();
        assert_eq!(p3.feedback_mode, FeedbackMode::FcovData);
        assert!(p3.effective_prior_table());
    }

    // Arm 3 w/o prior_table
    let mut arm3_no_prior = base.to_vec();
    arm3_no_prior.extend(["--fuzz-feedback-mode", "fcov_data", "--fuzz-prior-table", "off"]);
    let p3_no_prior = Options::parse(&opts.parse(arm3_no_prior).unwrap()).unwrap();
    assert_eq!(p3_no_prior.feedback_mode, FeedbackMode::FcovData);
    assert_eq!(p3_no_prior.prior_table_mode, PriorTableMode::Off);
    assert!(!p3_no_prior.effective_prior_table());

    // Arm 4: vector_uarch (instrumented RTL comparison arm)
    let mut arm4 = base.to_vec();
    arm4.extend(["--fuzz-feedback-mode", "vector_uarch", "--fuzz-feedback", "all"]);
    let p4 = Options::parse(&opts.parse(arm4).unwrap()).unwrap();
    assert_eq!(p4.feedback_mode, FeedbackMode::VectorUarch);
    assert_eq!(p4.feedback, FeedbackSelection::All);

    // Invalid values rejected
    let mut bad_mode = base.to_vec();
    bad_mode.extend(["--fuzz-feedback-mode", "unknown_mode"]);
    assert!(Options::parse(&opts.parse(bad_mode).unwrap()).is_err());

    let mut bad_prior = base.to_vec();
    bad_prior.extend(["--fuzz-prior-table", "maybe"]);
    assert!(Options::parse(&opts.parse(bad_prior).unwrap()).is_err());
}

#[test]
fn campaign_output_admits_novel_sample_under_data_diversity_only_mode_and_replays_journal() {
    use super::super::feedback::FeedbackMode;

    let root = std::env::temp_dir().join(format!("data-div-admit-replay-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir(&root).unwrap();

    let mut parent = super::super::tests::example_sample();
    parent.sample_id = 0;
    parent.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 3u64)}));
    parent.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 5u64)}));

    // Distinct concrete operand/writeback boundary values within the EXACT SAME class as parent.
    let mut child = parent.clone();
    child.sample_id = 1;
    child.pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", 0x7fff_ffff_ffff_ffffu64)}));
    child.post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 1u64 << 63)}));

    let mut options = test_options(&root);
    options.feedback = "data_diversity".parse().unwrap();
    options.feedback_mode = FeedbackMode::DataDiversity;

    // Without model_semantic / dut_native_perf / verilator_cov / path_jump_active,
    // DataDiversity-only mode must still set can_admit=true and admit child to corpus.jsonl!
    let state = record_feedback_cases(&options, &parent, vec![(child.clone(), None)], |_| {});
    assert_eq!(state.admitted, 1);
    assert_eq!(state.entries[0].len(), 2);
    let expected_snapshot = state.feedback.snapshot();
    assert_eq!(expected_snapshot["data_diversity"]["unique_state_fingerprints"], 2);
    assert_eq!(expected_snapshot["data_diversity"]["total_observations"], 2);

    // Verify journal committed data_obs with 32-char lowercase hex u128 fingerprint.
    let admitted = lines(&root.join("corpus-added.jsonl"));
    assert_eq!(admitted.len(), 1);
    assert_eq!(admitted[0]["sample_id"], 1);
    let journal = lines(&root.join("feedback-state.jsonl"));
    let data_obs_row = journal.iter().find(|row| row.get("data_obs").is_some()).expect("journal must record data_obs");
    let fp_hex = data_obs_row["data_obs"]["state_transition_fingerprint"]
        .as_str()
        .expect("state_transition_fingerprint must serialize as hex string");
    assert_eq!(fp_hex.len(), 32);

    // SHA-256 recover_history + CampaignOutput::open(..., true) resume must reproduce exact snapshot.
    recover_history(&root);
    let identity: ClassIdentity = serde_json::from_value(admitted[0]["identity"].clone()).unwrap();
    let directory = Directory {
        classes: BTreeMap::from([(identity.clone(), (0, parent.sample_id))]),
        entries: BTreeMap::from([(parent.sample_id, identity.clone()), (child.sample_id, identity.clone())]),
    };
    let (writer, resumed, last) = CampaignOutput::open(
        &options,
        None,
        &directory,
        std::slice::from_ref(&parent),
        std::slice::from_ref(&identity),
        FeedbackState::with_mode(&options.feedback, options.feedback_mode),
        &options.feedback,
        (Some(&root), true),
        Instant::now(),
        false,
    );
    assert_eq!(last, Some(1));
    assert_eq!(resumed.feedback.snapshot(), expected_snapshot);
    drop(writer);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_zero_startup_smt_concurrent_producers_admit_corpus_and_resume() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_zero_startup_smt_concurrent_producers_admit_corpus_and_resume"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-prestate-{nonce}"));
    let run_dir = root.join("run1");
    std::fs::create_dir_all(&run_dir).unwrap();

    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());
    let paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        [
            ("clause_a", 101u64, false),
            ("clause_a", 102u64, true),
            ("clause_b", 201u64, false),
            ("clause_b", 202u64, true),
        ]
        .into_iter()
        .map(|(clause, sig, high_bit)| {
            let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
            let x = solver.declare_bitvector(4, SourceLoc::unknown());
            let bit = isla_lib::smt::smtlib::Exp::Extract(3, 3, Box::new(isla_lib::smt::smtlib::Exp::Var(x)));
            let expected = isla_lib::smt::smtlib::bits64(u64::from(high_bit), 1);
            solver.assert_eq(bit, expected);
            let point = checkpoint(&mut solver);
            ResidentPath {
                coverage: crate::isarch::resident::ClauseCoverage::complete(2),
                clause_id: clause.into(),
                signature: sig,
                checkpoint: point,
                path: SamplePath {
                    terminal: isla_lib::executor::samples::Terminal::Normal,
                    pre: [("x".into(), Val::Symbolic(x))].into(),
                    post: Default::default(),
                    result: Val::Symbolic(x),
                    memory: Vec::new(),
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                },
                records: Vec::new().into(),
                pure_definitions: Vec::new(),
            }
        })
        .collect()
    });
    let facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();

    // 1. 启动阶段空 corpus + 空 directory 零 SMT 认证。
    super::super::classifier::TEST_SCAN.set((0, 0, 0));
    let directory = Directory::reconfirm("lazy-scene", &[], &[], &run_dir, None).unwrap();
    assert_eq!(super::super::classifier::TEST_SCAN.get(), (0, 0, 0));
    assert_eq!(directory.classes.len(), 0);

    let lazy_seed_paths = super::super::classifier::order_lazy_seed_paths(&paths, None);
    assert_eq!(lazy_seed_paths, vec![0, 2, 1, 3]);

    let options = Options {
        mode: Mode::Campaign,
        scenario: "lazy-scene".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: run_dir.clone(),
        random_seed: 7,
        budget: Some(8),
        fuzz_producers: Some(4),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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

    let timing = run(
        &options,
        (None, false),
        &[],
        &[],
        &directory,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        4,
        Duration::ZERO,
    )
    .unwrap();

    // 2. 验证启动零 SMT、多 producer 按需并发求 pre_state 并推进后续变异。
    assert_eq!(timing["stages"]["initial_corpus_solve"], json!({"count": 0, "total_ns": 0, "mean_ns": 0.0}));
    assert_eq!(timing["lazy_prestate"]["enabled"], true);
    assert_eq!(timing["lazy_prestate"]["skipped_pre_enumeration"], true);
    assert_eq!(timing["lazy_prestate"]["symbolic_seed_paths"], 4);
    assert_eq!(timing["lazy_prestate"]["remaining_symbolic_paths"], 0);
    assert_eq!(timing["lazy_prestate"]["succeeded"], 4);
    assert_eq!(timing["lazy_prestate"]["unsat"], 0);
    assert_eq!(timing["lazy_prestate"]["deferred"], 0);
    assert_eq!(timing["completed_samples"], 8);
    assert_eq!(timing["stop_reason"], "budget-exhausted");
    assert_eq!(timing["corpus_added"], 4);

    let admitted_corpus: Vec<Sample> = super::super::io::read_lines(&run_dir.join("corpus.jsonl")).collect();
    assert_eq!(admitted_corpus.len(), 4);
    let admitted_keys: BTreeSet<(String, u64)> =
        admitted_corpus.iter().map(|s| (s.clause_id.clone(), s.path_signature)).collect();
    assert_eq!(
        admitted_keys,
        BTreeSet::from([
            ("clause_a".to_owned(), 101),
            ("clause_a".to_owned(), 102),
            ("clause_b".to_owned(), 201),
            ("clause_b".to_owned(), 202),
        ])
    );
    let admissions = lines(&run_dir.join("corpus-added.jsonl"));
    assert_eq!(admissions.len(), 4);
    assert!(admissions.iter().all(|row| row["origin"] == "lazy_seed"));

    // 3. 验证 --fuzz-corpus 续跑（独立目录导入）保持既有正确行为。
    let resume_dir = root.join("run2");
    let mut resume_options = options.clone();
    resume_options.corpus = Some(run_dir.join("corpus.jsonl"));
    resume_options.output = resume_dir.clone();
    resume_options.budget = Some(2);
    resume_options.fuzz_producers = Some(2);
    let session = super::super::Session::new(&resume_options).unwrap();
    assert_eq!(session.corpus.len(), 4);
    let mut ctx = ManagedContext::new(Config::for_model());
    let rows: Vec<Option<Value>> = session
        .corpus
        .iter()
        .map(|s| {
            super::super::classifier::classify_input(
                s,
                super::super::classifier::Classification::ExternalCorpus,
                &paths,
                &mut ctx,
                &facts,
                &shared,
                &target,
                None,
            )
            .unwrap()
        })
        .collect();
    let resumed_dir =
        Directory::reconfirm(&resume_options.scenario, &session.corpus, &rows, &resume_dir, None).unwrap();
    assert_eq!(resumed_dir.classes.len(), 4);
    let resumed_timing = run(
        &session.options,
        session.campaign_history(),
        &session.corpus,
        &session.corpus,
        &resumed_dir,
        &paths,
        &facts,
        &shared,
        &target,
        &[],
        &mut NoModel,
        2,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(resumed_timing["lazy_prestate"]["enabled"], false);
    assert_eq!(resumed_timing["lazy_prestate"]["attempts"], 0);
    assert_eq!(resumed_timing["completed_samples"], 2);
    assert_eq!(resumed_timing["stop_reason"], "budget-exhausted");

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_with_control_percent_terminates_without_deadlock() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_with_control_percent_terminates_without_deadlock"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-prestate-control-{nonce}"));

    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());
    let paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        [("clause_a", 101u64, false), ("clause_b", 201u64, true)]
            .into_iter()
            .map(|(clause, sig, high_bit)| {
                let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
                let x = solver.declare_bitvector(4, SourceLoc::unknown());
                let bit = isla_lib::smt::smtlib::Exp::Extract(3, 3, Box::new(isla_lib::smt::smtlib::Exp::Var(x)));
                let expected = isla_lib::smt::smtlib::bits64(u64::from(high_bit), 1);
                solver.assert_eq(bit, expected);
                let point = checkpoint(&mut solver);
                ResidentPath {
                    coverage: crate::isarch::resident::ClauseCoverage::complete(1),
                    clause_id: clause.into(),
                    signature: sig,
                    checkpoint: point,
                    path: SamplePath {
                        terminal: isla_lib::executor::samples::Terminal::Normal,
                        pre: [("x".into(), Val::Symbolic(x))].into(),
                        post: Default::default(),
                        result: Val::Symbolic(x),
                        memory: Vec::new(),
                        memory_guards: Default::default(),
                        register_write_guards: Default::default(),
                    },
                    records: Vec::new().into(),
                    pure_definitions: Vec::new(),
                }
            })
            .collect()
    });
    let facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let lazy_seed_paths = super::super::classifier::order_lazy_seed_paths(&paths, None);
    assert_eq!(lazy_seed_paths, vec![0, 1]);

    // 1. control_percent = 50 且无对照样本时，不得被 use_control 误拦截死锁，应正常完成预算。
    let run50_dir = root.join("control50");
    std::fs::create_dir_all(&run50_dir).unwrap();
    let empty_inputs = root.join("empty-controls.jsonl");
    let empty_mutations = root.join("empty-controls.json");
    std::fs::write(&empty_inputs, "").unwrap();
    std::fs::write(&empty_mutations, "[]").unwrap();
    let dir50 = Directory::reconfirm("lazy-control-50", &[], &[], &run50_dir, None).unwrap();
    let opts50 = Options {
        mode: Mode::Campaign,
        scenario: "lazy-control-50".into(),
        corpus: None,
        inputs: Some(empty_inputs),
        mutations: Some(empty_mutations),
        output: run50_dir.clone(),
        random_seed: 11,
        budget: Some(4),
        fuzz_producers: Some(2),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
        control_percent: 50,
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
    let timing50 = run(
        &opts50,
        (None, false),
        &[],
        &[],
        &dir50,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        2,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(timing50["stop_reason"], "budget-exhausted");
    assert_eq!(timing50["completed_samples"], 4);
    assert_eq!(timing50["lazy_prestate"]["succeeded"], 2);
    assert_eq!(timing50["lazy_prestate"]["remaining_symbolic_paths"], 0);
    assert_eq!(timing50["corpus_added"], 2);

    // 2. control_percent = 100 且无对照样本时，不得在 lazy_seed_queue 非空时永久 wait 死锁，应以 candidates-exhausted 退出。
    let run100_dir = root.join("control100");
    std::fs::create_dir_all(&run100_dir).unwrap();
    let dir100 = Directory::reconfirm("lazy-control-100", &[], &[], &run100_dir, None).unwrap();
    let mut opts100 = opts50;
    opts100.scenario = "lazy-control-100".into();
    opts100.output = run100_dir;
    opts100.control_percent = 100;
    let timing100 = run(
        &opts100,
        (None, false),
        &[],
        &[],
        &dir100,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        2,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(timing100["stop_reason"], "candidates-exhausted");
    assert_eq!(timing100["completed_samples"], 0);
    assert_eq!(timing100["lazy_prestate"]["succeeded"], 0);
    assert_eq!(timing100["lazy_prestate"]["remaining_symbolic_paths"], 2);
    assert_eq!(timing100["corpus_added"], 0);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_unsat_path_marks_exhausted_and_continues_sat_paths() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_unsat_path_marks_exhausted_and_continues_sat_paths"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-prestate-unsat-{nonce}"));
    let run_dir = root.join("run1");
    std::fs::create_dir_all(&run_dir).unwrap();

    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());
    let paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        [("clause_a", 101u64, Some(0u64)), ("clause_b", 201u64, None), ("clause_c", 301u64, Some(1u64))]
            .into_iter()
            .map(|(clause, sig, high_bit)| {
                let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
                let x = solver.declare_bitvector(4, SourceLoc::unknown());
                let bit = isla_lib::smt::smtlib::Exp::Extract(3, 3, Box::new(isla_lib::smt::smtlib::Exp::Var(x)));
                match high_bit {
                    Some(v) => solver.assert_eq(bit, isla_lib::smt::smtlib::bits64(v, 1)),
                    None => {
                        solver.assert_eq(bit.clone(), isla_lib::smt::smtlib::bits64(0, 1));
                        solver.assert_eq(bit, isla_lib::smt::smtlib::bits64(1, 1));
                    }
                }
                let point = checkpoint(&mut solver);
                ResidentPath {
                    coverage: crate::isarch::resident::ClauseCoverage::complete(1),
                    clause_id: clause.into(),
                    signature: sig,
                    checkpoint: point,
                    path: SamplePath {
                        terminal: isla_lib::executor::samples::Terminal::Normal,
                        pre: [("x".into(), Val::Symbolic(x))].into(),
                        post: Default::default(),
                        result: Val::Symbolic(x),
                        memory: Vec::new(),
                        memory_guards: Default::default(),
                        register_write_guards: Default::default(),
                    },
                    records: Vec::new().into(),
                    pure_definitions: Vec::new(),
                }
            })
            .collect()
    });
    let facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let lazy_seed_paths = super::super::classifier::order_lazy_seed_paths(&paths, None);
    assert_eq!(lazy_seed_paths, vec![0, 1, 2]);

    let directory = Directory::reconfirm("lazy-unsat", &[], &[], &run_dir, None).unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "lazy-unsat".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: run_dir.clone(),
        random_seed: 13,
        budget: Some(2),
        fuzz_producers: Some(1),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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

    let timing = run(
        &options,
        (None, false),
        &[],
        &[],
        &directory,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();

    assert_eq!(timing["stop_reason"], "budget-exhausted");
    assert_eq!(timing["completed_samples"], 2);
    assert_eq!(timing["lazy_prestate"]["symbolic_seed_paths"], 3);
    assert_eq!(timing["lazy_prestate"]["remaining_symbolic_paths"], 0);
    assert_eq!(timing["lazy_prestate"]["attempts"], 3);
    assert_eq!(timing["lazy_prestate"]["succeeded"], 2);
    assert_eq!(timing["lazy_prestate"]["unsat"], 1);
    assert_eq!(timing["lazy_prestate"]["deferred"], 0);
    assert_eq!(timing["exhausted_requests"], 1);
    assert_eq!(timing["corpus_added"], 2);

    let admitted_corpus: Vec<Sample> = super::super::io::read_lines(&run_dir.join("corpus.jsonl")).collect();
    let admitted_keys: BTreeSet<(String, u64)> =
        admitted_corpus.iter().map(|s| (s.clause_id.clone(), s.path_signature)).collect();
    assert_eq!(admitted_keys, BTreeSet::from([("clause_a".to_owned(), 101), ("clause_c".to_owned(), 301)]));

    // 校验 P2-1：仅由 lazy_prestate 命中的路径不计入 visited_paths_by_mutants。
    let feedback_summary: Value =
        serde_json::from_str(&std::fs::read_to_string(run_dir.join("feedback-summary.json")).unwrap()).unwrap();
    assert_eq!(feedback_summary["path_jump"]["visited_paths_total"], 2);
    assert_eq!(feedback_summary["path_jump"]["visited_paths_by_mutants"], 0);

    // 校验 path_exhausted 置位：开启 PathJumpMode::Near75Far25 且仅有 1 条 UNSAT + 1 条 SAT(单点 x==0) 时，
    // 先求解 UNSAT 路径并标为 path_exhausted，再求解 SAT 路径，后续不再将 UNSAT 路径作为 far_jump 目标派发。
    let jump_dir = root.join("run_jump");
    std::fs::create_dir_all(&jump_dir).unwrap();
    let jump_paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        [("clause_a_unsat", 401u64, false), ("clause_b_sat", 402u64, true)]
            .into_iter()
            .map(|(clause, sig, sat)| {
                let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
                let x = solver.declare_bitvector(4, SourceLoc::unknown());
                if sat {
                    solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(0, 4));
                } else {
                    solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(0, 4));
                    solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(1, 4));
                }
                let point = checkpoint(&mut solver);
                ResidentPath {
                    coverage: crate::isarch::resident::ClauseCoverage::complete(1),
                    clause_id: clause.into(),
                    signature: sig,
                    checkpoint: point,
                    path: SamplePath {
                        terminal: isla_lib::executor::samples::Terminal::Normal,
                        pre: [("x".into(), Val::Symbolic(x))].into(),
                        post: Default::default(),
                        result: Val::Symbolic(x),
                        memory: Vec::new(),
                        memory_guards: Default::default(),
                        register_write_guards: Default::default(),
                    },
                    records: Vec::new().into(),
                    pure_definitions: Vec::new(),
                }
            })
            .collect()
    });
    let jump_facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&jump_paths, &mut Default::default()).unwrap();
    let jump_seeds = super::super::classifier::order_lazy_seed_paths(&jump_paths, None);
    assert_eq!(jump_seeds, vec![0, 1]);
    let jump_directory = Directory::reconfirm("lazy-unsat-jump", &[], &[], &jump_dir, None).unwrap();
    let mut jump_options = options;
    jump_options.scenario = "lazy-unsat-jump".into();
    jump_options.output = jump_dir.clone();
    jump_options.budget = None;
    jump_options.path_jump_mode = crate::isarch::fuzz::PathJumpMode::Near75Far25;
    let jump_timing = run(
        &jump_options,
        (None, false),
        &[],
        &[],
        &jump_directory,
        &jump_paths,
        &jump_facts,
        &shared,
        &target,
        &jump_seeds,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(jump_timing["stop_reason"], "candidates-exhausted");
    assert_eq!(jump_timing["completed_samples"], 1);
    assert_eq!(jump_timing["lazy_prestate"]["succeeded"], 1);
    assert_eq!(jump_timing["lazy_prestate"]["unsat"], 1);
    let jump_summary: Value =
        serde_json::from_str(&std::fs::read_to_string(jump_dir.join("feedback-summary.json")).unwrap()).unwrap();
    assert_eq!(jump_summary["path_jump"]["far_jump_dispatches"], 0);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_retries_unreplayable_with_fresh_seed_and_stops_when_all_unsat() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_retries_unreplayable_with_fresh_seed_and_stops_when_all_unsat"
    )) {
        return;
    }
    use super::super::{
        difftest::Selection,
        golden_regression::certify_fixture,
        platform::{
            observation::{ObservedSideOutcome, RunStatus},
            runners::{BuiltArtifact, ExecutionRequest, ExecutionResult, PreparedCase},
            DifftestObservation, Platform, PlatformConfig, PlatformRunner, SideObservation,
        },
    };
    use crate::isarch::isa::{
        riscv::Riscv64Isa, CaseGenerationError, ExpectedOutcome, FeedbackExtractor, FuzzIsa, GeneratedCase,
        SampleCodec, ValueCoverage,
    };
    use isla_lib::{
        executor::samples::{fast::FastFacts, SamplePath},
        ir::{SharedState, Symtab, Val},
        smt::{checkpoint, Config, ManagedContext},
        source_loc::SourceLoc,
    };
    use std::sync::{Arc, Mutex};

    struct MockRetryIsa {
        inner: Riscv64Isa,
        fixture: Sample,
        seen_x: Arc<Mutex<Vec<Value>>>,
    }
    impl SampleCodec for MockRetryIsa {
        fn generate_case(&self, sample: &Sample) -> Result<GeneratedCase, CaseGenerationError> {
            let mut seen = self.seen_x.lock().unwrap();
            let val = sample.pre_registers.get("x").cloned().unwrap_or(Value::Null);
            seen.push(val);
            if seen.len() == 1 {
                return Err(CaseGenerationError::OutsideCommonRam(0x800));
            }
            self.inner.generate_case(&self.fixture)
        }
        fn expected_outcome(&self, _sample: &Sample) -> Result<ExpectedOutcome, CaseGenerationError> {
            self.inner.expected_outcome(&self.fixture)
        }
        fn replay_fill_words(&self) -> &[u64] {
            self.inner.replay_fill_words()
        }
        fn align_replay_registers(
            &self,
            pre: &mut BTreeMap<String, Value>,
            isa_state: &mut BTreeMap<String, String>,
            parent: &Sample,
        ) -> bool {
            self.inner.align_replay_registers(pre, isa_state, parent)
        }
        fn replay_patch_counter(&self) -> &'static str {
            self.inner.replay_patch_counter()
        }
    }
    impl FeedbackExtractor for MockRetryIsa {
        fn extract_coverage(&self, sample: &Sample) -> ValueCoverage {
            self.inner.extract_coverage(sample)
        }
    }
    impl FuzzIsa for MockRetryIsa {
        fn shadow_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
            self.inner.shadow_encoding_allowed(sample, bytes)
        }
    }

    struct MockAgreeRunner;
    impl PlatformRunner for MockAgreeRunner {
        fn emit_case(&self, _: &GeneratedCase) -> Result<PreparedCase, CaseGenerationError> {
            Ok(PreparedCase {
                assembly: ".text\n.globl _start\n_start: nop\n".into(),
                linker: "ENTRY(_start)\nSECTIONS { .text 0x80000000 : { *(.text) } }\n".into(),
                linker_name: "test.ld",
                gcc_flags: &[],
            })
        }
        fn verify_elf(&self, _: &BuiltArtifact, _: &GeneratedCase) -> Result<(), String> {
            Ok(())
        }
        fn execute(
            &self,
            sample: &Sample,
            case: &GeneratedCase,
            _: &BuiltArtifact,
            _: &Path,
            request: ExecutionRequest<'_>,
        ) -> ExecutionResult {
            let side = |name| {
                SideObservation::new(
                    name,
                    ObservedSideOutcome::SyncTrap {
                        cause: 13,
                        tval: Some(0x2000_0000),
                        trap_priv: None,
                        source_priv: None,
                    },
                )
            };
            let observation = DifftestObservation::from_sides(
                sample.sample_id,
                "agree".into(),
                Some(&case.expected),
                side("DUT"),
                side("REF"),
                RunStatus::Completed,
            );
            ExecutionResult::new(request.submit_index, observation)
        }
    }

    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-prestate-retry-{nonce}"));
    let retry_dir = root.join("retry");
    let unsat_dir = root.join("all_unsat");
    std::fs::create_dir_all(&retry_dir).unwrap();
    std::fs::create_dir_all(&unsat_dir).unwrap();

    let fixture_json: Value =
        serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut fixture: Sample = serde_json::from_value(fixture_json["sample"].clone()).unwrap();
    for region in fixture.pre_registers.get_mut("pma_regions").unwrap()["list"].as_array_mut().unwrap() {
        region["struct"]["attributes"]["struct"]["atomic_support"] = json!({"enum":"AMONone"});
    }
    certify_fixture(&mut fixture, 0x0000b103);

    let config_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let mut config = PlatformConfig::load(&config_path, None).unwrap().unwrap();
    config.rules = Default::default();
    let config = Arc::new(config);
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let seen_x = Arc::new(Mutex::new(Vec::new()));
    let mock_isa = Arc::new(MockRetryIsa { inner: Riscv64Isa::with_replay(replay), fixture, seen_x: seen_x.clone() });
    let platform = Platform::new(config, mock_isa, Arc::new(MockAgreeRunner)).unwrap();

    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());

    // 1. 单条 SAT 路径（16 位自由位向量 x）：首例被 difftest 判 unreplayable 后，
    //    lazy_prestate 重新入队并以新随机种子产出不同模型，第 2 次成功入库。
    let sat_paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
        let x = solver.declare_bitvector(16, SourceLoc::unknown());
        let y = solver.declare_bitvector(16, SourceLoc::unknown());
        solver.assert(isla_lib::smt::smtlib::Exp::Bvugt(
            Box::new(isla_lib::smt::smtlib::Exp::Var(x)),
            Box::new(isla_lib::smt::smtlib::bits64(0, 16)),
        ));
        solver.assert(isla_lib::smt::smtlib::Exp::Bvugt(
            Box::new(isla_lib::smt::smtlib::Exp::Var(y)),
            Box::new(isla_lib::smt::smtlib::bits64(0, 16)),
        ));
        solver.assert_eq(
            isla_lib::smt::smtlib::Exp::Bvadd(
                Box::new(isla_lib::smt::smtlib::Exp::Var(x)),
                Box::new(isla_lib::smt::smtlib::Exp::Var(y)),
            ),
            isla_lib::smt::smtlib::bits64(0x1234, 16),
        );
        let point = checkpoint(&mut solver);
        vec![ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "clause_retry".into(),
            signature: 701,
            checkpoint: point,
            path: SamplePath {
                terminal: isla_lib::executor::samples::Terminal::Normal,
                pre: [("x".into(), Val::Symbolic(x)), ("y".into(), Val::Symbolic(y))].into(),
                post: Default::default(),
                result: Val::Symbolic(x),
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        }]
    });
    let sat_facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&sat_paths, &mut Default::default()).unwrap();
    let sat_seeds = super::super::classifier::order_lazy_seed_paths(&sat_paths, None);
    assert_eq!(sat_seeds, vec![0]);

    let directory = Directory::reconfirm("lazy-retry", &[], &[], &retry_dir, None).unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "lazy-retry".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: retry_dir.clone(),
        random_seed: 29,
        budget: Some(1),
        fuzz_producers: Some(1),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
        difftest: Some(Selection { platform: Arc::new(platform), workers: 1 }),
    };

    let timing = run(
        &options,
        (None, false),
        &[],
        &[],
        &directory,
        &sat_paths,
        &sat_facts,
        &shared,
        &target,
        &sat_seeds,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();

    assert_eq!(timing["stop_reason"], "budget-exhausted");
    assert_eq!(timing["completed_samples"], 1);
    assert_eq!(timing["corpus_added"], 1);
    assert_eq!(timing["lazy_prestate"]["attempts"], 2);
    assert_eq!(timing["lazy_prestate"]["succeeded"], 2);
    assert_eq!(timing["lazy_prestate"]["unsat"], 0);
    let seen = seen_x.lock().unwrap();
    assert_eq!(seen.len(), 2);
    assert_ne!(seen[0], seen[1], "重采样应使用新随机种子产出不同模型");

    // 2. 全部路径均为 ProvenExhausted (UNSAT) 时，立即以 candidates-exhausted 退出，绝不死循环。
    let unsat_paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        [("clause_u1", 801u64), ("clause_u2", 802u64)]
            .into_iter()
            .map(|(clause, sig)| {
                let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
                let x = solver.declare_bitvector(8, SourceLoc::unknown());
                solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(0, 8));
                solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(1, 8));
                let point = checkpoint(&mut solver);
                ResidentPath {
                    coverage: crate::isarch::resident::ClauseCoverage::complete(1),
                    clause_id: clause.into(),
                    signature: sig,
                    checkpoint: point,
                    path: SamplePath {
                        terminal: isla_lib::executor::samples::Terminal::Normal,
                        pre: [("x".into(), Val::Symbolic(x))].into(),
                        post: Default::default(),
                        result: Val::Symbolic(x),
                        memory: Vec::new(),
                        memory_guards: Default::default(),
                        register_write_guards: Default::default(),
                    },
                    records: Vec::new().into(),
                    pure_definitions: Vec::new(),
                }
            })
            .collect()
    });
    let unsat_facts: Vec<FastFacts> =
        crate::isarch::path_cache::analyze(&unsat_paths, &mut Default::default()).unwrap();
    let unsat_seeds = super::super::classifier::order_lazy_seed_paths(&unsat_paths, None);
    assert_eq!(unsat_seeds, vec![0, 1]);

    let unsat_directory = Directory::reconfirm("lazy-all-unsat", &[], &[], &unsat_dir, None).unwrap();
    let mut unsat_options = options;
    unsat_options.scenario = "lazy-all-unsat".into();
    unsat_options.output = unsat_dir.clone();
    unsat_options.difftest = None;
    let unsat_timing = run(
        &unsat_options,
        (None, false),
        &[],
        &[],
        &unsat_directory,
        &unsat_paths,
        &unsat_facts,
        &shared,
        &target,
        &unsat_seeds,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();

    assert_eq!(unsat_timing["stop_reason"], "candidates-exhausted");
    assert_eq!(unsat_timing["completed_samples"], 0);
    assert_eq!(unsat_timing["corpus_added"], 0);
    assert_eq!(unsat_timing["lazy_prestate"]["attempts"], 2);
    assert_eq!(unsat_timing["lazy_prestate"]["succeeded"], 0);
    assert_eq!(unsat_timing["lazy_prestate"]["unsat"], 2);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_retries_deferred_once_and_stops_without_loop() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_retries_deferred_once_and_stops_without_loop"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    use isla_lib::{
        executor::samples::SamplePath,
        ir::{SharedState, Symtab, Val},
        smt::{checkpoint, Config, ManagedContext},
        source_loc::SourceLoc,
    };

    struct DeferredModeGuard(String);
    impl DeferredModeGuard {
        fn set(scenario: &str, mode: u8) -> Self {
            super::test_lazy_deferred_modes().lock().unwrap().insert(scenario.to_owned(), mode);
            Self(scenario.to_owned())
        }
    }
    impl Drop for DeferredModeGuard {
        fn drop(&mut self) {
            super::test_lazy_deferred_modes().lock().unwrap().remove(&self.0);
        }
    }

    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-retry-deferred-{nonce}"));
    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());

    let paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        (0..2usize)
            .map(|idx| {
                let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
                let x = solver.declare_bitvector(16, SourceLoc::unknown());
                solver.assert_eq(
                    isla_lib::smt::smtlib::Exp::Var(x),
                    isla_lib::smt::smtlib::bits64(0x2000 + idx as u64, 16),
                );
                let point = checkpoint(&mut solver);
                ResidentPath {
                    coverage: crate::isarch::resident::ClauseCoverage::complete(1),
                    clause_id: format!("clause_deferred_{idx}"),
                    signature: 800 + idx as u64,
                    checkpoint: point,
                    path: SamplePath {
                        terminal: isla_lib::executor::samples::Terminal::Normal,
                        pre: [("x".into(), Val::Symbolic(x))].into(),
                        post: Default::default(),
                        result: Val::Symbolic(x),
                        memory: Vec::new(),
                        memory_guards: Default::default(),
                        register_write_guards: Default::default(),
                    },
                    records: Vec::new().into(),
                    pure_definitions: Vec::new(),
                }
            })
            .collect()
    });
    let facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let lazy_seed_paths = super::super::classifier::order_lazy_seed_paths(&paths, None);
    assert_eq!(lazy_seed_paths, vec![0, 1]);

    // 1. 第 1 阶段全部 Deferred 后进入 lazy_retry_queue，第 2 阶段全部成功进入 corpus。
    let ok_dir = root.join("retry-ok");
    std::fs::create_dir_all(&ok_dir).unwrap();
    let ok_scenario = "lazy-retry-stage2-ok";
    let _ok_guard = DeferredModeGuard::set(ok_scenario, 1);
    let ok_directory = Directory::reconfirm(ok_scenario, &[], &[], &ok_dir, None).unwrap();
    let ok_options = Options {
        mode: Mode::Campaign,
        scenario: ok_scenario.into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: ok_dir.clone(),
        random_seed: 31,
        budget: Some(2),
        fuzz_producers: Some(1),
        fuzz_init_workers: None,
        fuzz_core_budget: None,
        fuzz_core_budget_disabled: false,
        fuzz_control_file: None,
        class_limit: None,
        target_scope: super::super::TargetScope::default(),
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
        path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
        prior_table_mode: Default::default(),
        shadow_prob: None,
        mut_smt_timeout_secs: Some(5),
        feedback: FeedbackSelection::None,
        feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
    let ok_timing = run(
        &ok_options,
        (None, false),
        &[],
        &[],
        &ok_directory,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(ok_timing["stop_reason"], "budget-exhausted");
    assert_eq!(ok_timing["corpus_added"], 2);
    assert_eq!(ok_timing["lazy_prestate"]["attempts"], 4);
    assert_eq!(ok_timing["lazy_prestate"]["deferred"], 2);
    assert_eq!(ok_timing["lazy_prestate"]["retried"], 2);
    assert_eq!(ok_timing["lazy_prestate"]["retry_succeeded"], 2);
    assert_eq!(ok_timing["lazy_prestate"]["retry_deferred"], 0);
    assert_eq!(ok_timing["lazy_prestate"]["succeeded"], 2);
    assert_eq!(ok_timing["lazy_prestate"]["remaining_symbolic_paths"], 0);
    assert_eq!(ok_timing["lazy_prestate"]["remaining_retry_paths"], 0);

    // 2. 两阶段全部 Deferred 时，每条路径只重试 1 次即以 candidates-exhausted 退出，绝不死循环。
    let stop_dir = root.join("retry-stop");
    std::fs::create_dir_all(&stop_dir).unwrap();
    let stop_scenario = "lazy-retry-stage2-deferred";
    let _stop_guard = DeferredModeGuard::set(stop_scenario, 2);
    let stop_directory = Directory::reconfirm(stop_scenario, &[], &[], &stop_dir, None).unwrap();
    let stop_options = Options { scenario: stop_scenario.into(), output: stop_dir.clone(), ..ok_options };
    let stop_timing = run(
        &stop_options,
        (None, false),
        &[],
        &[],
        &stop_directory,
        &paths,
        &facts,
        &shared,
        &target,
        &lazy_seed_paths,
        &mut NoModel,
        1,
        Duration::ZERO,
    )
    .unwrap();
    assert_eq!(stop_timing["stop_reason"], "candidates-exhausted");
    assert_eq!(stop_timing["corpus_added"], 0);
    assert_eq!(stop_timing["lazy_prestate"]["attempts"], 4);
    assert_eq!(stop_timing["lazy_prestate"]["deferred"], 4);
    assert_eq!(stop_timing["lazy_prestate"]["retried"], 2);
    assert_eq!(stop_timing["lazy_prestate"]["retry_succeeded"], 0);
    assert_eq!(stop_timing["lazy_prestate"]["retry_deferred"], 2);
    assert_eq!(stop_timing["lazy_prestate"]["succeeded"], 0);
    assert_eq!(stop_timing["lazy_prestate"]["remaining_symbolic_paths"], 0);
    assert_eq!(stop_timing["lazy_prestate"]["remaining_retry_paths"], 0);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn campaign_lazy_prestate_retry_passes_scaled_timeout_to_certify_candidate() {
    if !run_in_program_control_process(concat!(
        module_path!(),
        "::campaign_lazy_prestate_retry_passes_scaled_timeout_to_certify_candidate"
    )) {
        return;
    }
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    use isla_lib::{
        executor::samples::SamplePath,
        ir::{SharedState, Symtab, Val},
        smt::{checkpoint, Config, ManagedContext},
        source_loc::SourceLoc,
    };

    struct ScenarioHooksGuard(String);
    impl ScenarioHooksGuard {
        fn new(scenario: &str, deferred_mode: u8) -> Self {
            if deferred_mode != 0 {
                super::test_lazy_deferred_modes().lock().unwrap().insert(scenario.to_owned(), deferred_mode);
            }
            super::test_certify_timeouts().lock().unwrap().insert(scenario.to_owned(), Vec::new());
            Self(scenario.to_owned())
        }
        fn take_timeouts(&self) -> Vec<Duration> {
            super::test_certify_timeouts().lock().unwrap().get(&self.0).cloned().unwrap_or_default()
        }
    }
    impl Drop for ScenarioHooksGuard {
        fn drop(&mut self) {
            super::test_lazy_deferred_modes().lock().unwrap().remove(&self.0);
            super::test_certify_timeouts().lock().unwrap().remove(&self.0);
        }
    }

    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("isla-lazy-certify-timeout-{nonce}"));
    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let mut managed = ManagedContext::new(Config::for_model());

    let paths: Vec<ResidentPath<B64>> = managed.with_context(|ctx| {
        let mut solver = isla_lib::smt::Solver::<B64>::new(ctx);
        let x = solver.declare_bitvector(16, SourceLoc::unknown());
        solver.assert_eq(isla_lib::smt::smtlib::Exp::Var(x), isla_lib::smt::smtlib::bits64(0x2345, 16));
        let point = checkpoint(&mut solver);
        vec![ResidentPath {
            coverage: crate::isarch::resident::ClauseCoverage::complete(1),
            clause_id: "clause_certify_timeout".into(),
            signature: 901,
            checkpoint: point,
            path: SamplePath {
                terminal: isla_lib::executor::samples::Terminal::Normal,
                pre: [("x".into(), Val::Symbolic(x))].into(),
                post: Default::default(),
                result: Val::Symbolic(x),
                memory: Vec::new(),
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Vec::new().into(),
            pure_definitions: Vec::new(),
        }]
    });
    let facts: Vec<FastFacts> = crate::isarch::path_cache::analyze(&paths, &mut Default::default()).unwrap();
    let lazy_seed_paths = super::super::classifier::order_lazy_seed_paths(&paths, None);
    assert_eq!(lazy_seed_paths, vec![0]);

    let run_case = |name: &str, mut_smt_timeout_secs: Option<u64>, deferred_mode: u8| -> Vec<Duration> {
        let dir = root.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        let scenario = format!("lazy-certify-timeout-{name}");
        let guard = ScenarioHooksGuard::new(&scenario, deferred_mode);
        let directory = Directory::reconfirm(&scenario, &[], &[], &dir, None).unwrap();
        let options = Options {
            mode: Mode::Campaign,
            scenario,
            corpus: None,
            inputs: None,
            mutations: None,
            output: dir,
            random_seed: 17,
            budget: Some(1),
            fuzz_producers: Some(1),
            fuzz_init_workers: None,
            fuzz_core_budget: None,
            fuzz_core_budget_disabled: false,
            fuzz_control_file: None,
            class_limit: None,
            target_scope: super::super::TargetScope::default(),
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
            path_jump_mode: crate::isarch::fuzz::PathJumpMode::Off,
            prior_table_mode: Default::default(),
            shadow_prob: None,
            mut_smt_timeout_secs,
            feedback: FeedbackSelection::None,
            feedback_mode: crate::isarch::fuzz::FeedbackMode::Scalar,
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
        let timing = run(
            &options,
            (None, false),
            &[],
            &[],
            &directory,
            &paths,
            &facts,
            &shared,
            &target,
            &lazy_seed_paths,
            &mut NoModel,
            1,
            Duration::ZERO,
        )
        .unwrap();
        assert_eq!(timing["corpus_added"], 1);
        guard.take_timeouts()
    };

    // 1. 缺省 mut_smt_timeout_secs (3s)：首轮传递 3s（统一外层 unwrap_or(3)），重试轮放大并夹紧至 30s。
    assert_eq!(run_case("default-initial", None, 0), vec![Duration::from_secs(3)]);
    assert_eq!(run_case("default-retry", None, 1), vec![Duration::from_secs(30)]);

    // 2. 显式 mut_smt_timeout_secs = 60s：首轮传递 60s，重试轮传递 360s（消除原遮蔽导致的 60s 回落）。
    assert_eq!(run_case("60s-initial", Some(60), 0), vec![Duration::from_secs(60)]);
    assert_eq!(run_case("60s-retry", Some(60), 1), vec![Duration::from_secs(360)]);

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn fuzz_core_budget_cli_validation_and_initial_values() {
    let mut opts = getopts::Options::new();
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
        "fuzz-core-budget",
        "fuzz-control-file",
        "difftest-workers",
        "fuzz-class-limit",
        "fuzz-control-percent",
        "fuzz-known-bug-policy",
        "difftest-known-bugs",
        "config",
        "executor",
        "difftest-host",
        "difftest-scheduler",
        "difftest-scheduler-config",
        "difftest-node",
        "difftest-remote-bundle",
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
    let base = ["--fuzz-mode", "campaign", "--fuzz-scenario", "s", "--fuzz-output", "output/fuzz-unit/core-budget"];

    let default_opts = Options::parse(&opts.parse(base).unwrap()).unwrap();
    assert_eq!(default_opts.fuzz_core_budget, None);
    assert_eq!(default_opts.fuzz_core_budget_disabled, false);
    assert_eq!(default_opts.fuzz_producers, None);
    assert_eq!(default_opts.fuzz_init_workers, None);
    assert_eq!(default_opts.fuzz_control_file, None);

    // 正常解析 >= 2 及自定义控制文件路径
    let mut ok_args = base.to_vec();
    ok_args.extend(["--fuzz-core-budget", "12", "--fuzz-control-file", "/tmp/custom-fuzz-control.toml"]);
    let parsed = Options::parse(&opts.parse(ok_args).unwrap()).unwrap();
    assert_eq!(parsed.fuzz_core_budget, Some(12));
    assert_eq!(parsed.fuzz_core_budget_disabled, false);
    assert_eq!(parsed.fuzz_control_file, Some(std::path::PathBuf::from("/tmp/custom-fuzz-control.toml")));

    // 0、1 或非数字报错
    for bad in ["0", "1", "abc"] {
        let mut args = base.to_vec();
        args.extend(["--fuzz-core-budget", bad]);
        let err = Options::parse(&opts.parse(args).unwrap()).unwrap_err();
        assert!(err.contains("--fuzz-core-budget"), "预期报错包含 --fuzz-core-budget，实际：{err}");
    }

    // < 0（如 -1）表示关闭自平衡，并可同时指定手动 producers / workers
    let mut disabled = base.to_vec();
    disabled.extend(["--fuzz-core-budget", "-1", "--fuzz-producers", "4", "--difftest-workers", "6"]);
    let parsed_disabled = Options::parse(&opts.parse(disabled).unwrap()).unwrap();
    assert_eq!(parsed_disabled.fuzz_core_budget, None);
    assert_eq!(parsed_disabled.fuzz_core_budget_disabled, true);
    assert_eq!(parsed_disabled.fuzz_producers, Some(4));
    assert_eq!(parsed_disabled.fuzz_init_workers, Some(6));

    // >= 2 与 --fuzz-producers / --difftest-workers 同传：作为自平衡起跑初值正常生效
    let mut with_inits = base.to_vec();
    with_inits.extend(["--fuzz-core-budget", "12", "--fuzz-producers", "4", "--difftest-workers", "4"]);
    let parsed_inits = Options::parse(&opts.parse(with_inits).unwrap()).unwrap();
    assert_eq!(parsed_inits.fuzz_core_budget, Some(12));
    assert_eq!(parsed_inits.fuzz_producers, Some(4));
    assert_eq!(parsed_inits.fuzz_init_workers, Some(4));

    // scheduler 模式下，--fuzz-core-budget 与仅传 --fuzz-control-file 均须拒绝
    let config = format!("{}/configs/riscv64_xiangshan.toml", env!("CARGO_MANIFEST_DIR"));
    let dummy_file = format!("{}/Cargo.toml", env!("CARGO_MANIFEST_DIR"));
    let scheduler_base = [
        "--fuzz-mode",
        "campaign",
        "--fuzz-scenario",
        "s",
        "--fuzz-output",
        "output/fuzz-unit/core-budget",
        "--config",
        config.as_str(),
        "--executor",
        "difftest",
        "--difftest-host",
        "scheduler",
        "--difftest-scheduler",
        dummy_file.as_str(),
        "--difftest-scheduler-config",
        dummy_file.as_str(),
        "--difftest-node",
        "public-4090server",
        "--difftest-remote-bundle",
        "/tmp/bundle",
    ];
    let mut sched_control = scheduler_base.to_vec();
    sched_control.extend(["--fuzz-control-file", "/tmp/custom-fuzz-control.toml"]);
    let err = Options::parse(&opts.parse(sched_control).unwrap()).unwrap_err();
    assert!(
        err.contains("--fuzz-control-file") && err.contains("scheduler"),
        "预期 scheduler 拒绝 --fuzz-control-file，实际：{err}"
    );
    let mut sched_budget = scheduler_base.to_vec();
    sched_budget.extend(["--fuzz-core-budget", "4"]);
    let err = Options::parse(&opts.parse(sched_budget).unwrap()).unwrap_err();
    assert!(
        err.contains("--fuzz-core-budget") && err.contains("scheduler"),
        "预期 scheduler 拒绝 --fuzz-core-budget，实际：{err}"
    );
}

#[test]
fn campaign_auto_balance_stub_completes_and_writes_summary() {
    use super::super::{
        golden_regression::certify_fixture,
        io,
        platform::{Platform, PlatformConfig},
    };
    use crate::isarch::isa::riscv::Riscv64Isa;
    let _guard = super::difftest::SIGNAL_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("output/fuzz-unit/autobalance-{nonce}"));
    std::fs::create_dir_all(&output).unwrap();
    let worker = output.join("fake.py");
    std::fs::write(
        &worker,
        r#"import pathlib,sys,time
d=pathlib.Path.cwd()
time.sleep(0.2)
(d/"known.json").write_text("false")
sys.exit(7)
"#,
    )
    .unwrap();
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();
    let mut parent: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    for region in parent.pre_registers.get_mut("pma_regions").unwrap()["list"].as_array_mut().unwrap() {
        region["struct"]["attributes"]["struct"]["atomic_support"] = json!({"enum":"AMONone"});
    }
    certify_fixture(&mut parent, 0x0000b103);
    let config_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
    let mut config = PlatformConfig::load(&config_path, None).unwrap().unwrap();
    config.rules = Default::default();
    let config = Arc::new(config);
    let replay = Riscv64Isa::replay_config(&config.architecture, &config.harness).unwrap();
    let platform =
        Platform::new(config, Arc::new(Riscv64Isa::with_replay(replay)), Arc::new(MockCampaignRunner { worker }))
            .unwrap();
    parent.path_signature = 123;
    parent.sample_id = 0;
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
    let control_file = std::env::temp_dir().join(format!("isla-fuzz-control-e2e-{nonce}.toml"));
    // 初始 core_budget=2（线程池初始仅 1 生产 + 1 执行），运行时通过自定义路径热重载扩容并切换到手动配比。
    std::fs::write(&control_file, "producers = 2\nworkers = 4\n").unwrap();
    let mut options = test_options(&output);
    options.inputs = Some(inputs);
    options.mutations = Some(mutations);
    options.budget = Some(6);
    options.control_percent = 100;
    options.fuzz_core_budget = Some(2);
    options.fuzz_control_file = Some(control_file.clone());
    options.feedback = crate::isarch::fuzz::FeedbackSelection::All;
    options.difftest = Some(Selection { platform: Arc::new(platform), workers: 1 });

    let identity = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: String::new(),
        path_signature: 123,
        guard_vector: String::new(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(parent.sample_id, identity.clone())]),
        classes: BTreeMap::from([(identity, (0, parent.sample_id))]),
    };
    let mut model = TestModel {
        rows: Vec::new(),
        calls: Vec::new(),
        result: parent.result.clone(),
        fast_result: None,
        output: &output,
        streaming: false,
        cancel: None,
    };
    let shared = SharedState::<B64>::empty(Symtab::new());
    let target = crate::isarch::target::RV64::default();
    let timing = run(
        &options,
        (None, false),
        &[parent.clone()],
        &[parent],
        &directory,
        &[],
        &[],
        &shared,
        &target,
        &[],
        &mut model,
        4,
        Duration::ZERO,
    )
    .unwrap();

    assert_eq!(timing["stop_reason"], "budget-exhausted");
    assert_eq!(timing["completed_samples"], 6);
    let ab = &timing["auto_balance"];
    assert_eq!(ab["mode"], "manual");
    assert_eq!(ab["core_budget"], 6);
    assert_eq!(ab["final_producers"], 2);
    assert_eq!(ab["final_workers"], 4);
    assert_eq!(ab["hot_reloads"], 1);
    assert!(ab["ema_produce_ms"].as_f64().unwrap() > 0.0);
    assert!(ab["ema_execute_ms"].as_f64().unwrap() > ab["ema_produce_ms"].as_f64().unwrap());

    // 验证 campaign-stop.json 落盘一致。
    let stop_json: Value =
        serde_json::from_str(&std::fs::read_to_string(output.join("campaign-stop.json")).unwrap()).unwrap();
    assert_eq!(stop_json["auto_balance"], timing["auto_balance"]);
    let _ = std::fs::remove_file(control_file);
    std::fs::remove_dir_all(output).unwrap();
}

#[test]
fn unscheduled_class_decay_is_one_and_scheduled_stagnant_decays() {
    use super::super::feedback::UarchSubspace;
    use crate::isarch::fuzz::FeedbackMode;
    let c0 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zLOAD".into(),
        path_signature: 1,
        guard_vector: "0".into(),
    };
    let c1 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zSTORE".into(),
        path_signature: 2,
        guard_vector: "0".into(),
    };
    let e0 = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:0".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    let e1 = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:1".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    let fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let mut state = Schedule::new(vec![vec![e0], vec![e1]], fb, true, Instant::now());
    let directory =
        Directory { classes: BTreeMap::from([(c0.clone(), (0, 0)), (c1.clone(), (1, 1))]), entries: BTreeMap::new() };
    state.init_classes(&[c0.clone(), c1.clone()], &directory);

    // 1. 全局已跑满 20 轮：c0 从未调度，decay 必须为 1.0。
    state.rounds.completed = 20;
    assert_eq!(state.compute_class_score(0, &c0), 1.0, "从未被调度的类 decay 必须为 1.0，绝不能误罚为 0.25");

    // 2. 回归 P0-1/P1-1：c0 首次派发且 item.selections 已自增、weighted.scheduled(0) 已调用，
    //    同时并发线程将 rounds.completed 推进到 30，但 c0 首跑结果尚未回传 -> decay 仍恒为 1.0。
    state.entries[0][0].selections += 1;
    state.weighted.as_mut().unwrap().scheduled(0);
    state.rounds.completed = 30;
    assert_eq!(state.class_completed_attempts[0], 0);
    assert_eq!(state.compute_class_score(0, &c0), 1.0, "首次派发在途（尚未完成结果回传）时绝不能被提前衰减");

    // 3. 首次结果在第 30 轮完成回传且无增益：锚定 last_vector_gain_round = 30，当轮 decay 仍为 1.0。
    state.record_class_attempt_completed(0);
    assert_eq!(state.class_completed_attempts[0], 1);
    assert_eq!(state.last_vector_gain_round[0], 30);
    assert_eq!(state.compute_class_score(0, &c0), 1.0);

    // 4. 完成后再推进 4 轮无增益 -> 正常衰减 exp(-1.0)；推进 10 轮 -> 衰减至 0.25 下限。
    state.rounds.completed = 34;
    assert!((state.compute_class_score(0, &c0) - (-1.0_f64).exp()).abs() < 1e-12);
    state.rounds.completed = 40;
    assert_eq!(state.compute_class_score(0, &c0), 0.25, "已完成尝试且长期停滞的类应正常衰减至 0.25");

    // 5. 当 c0 在第 40 轮获得向量增益后，衰减立即复位为 1.0 且分数升高。
    let mut gain = [0.0; CORE_SUBSPACE_COUNT];
    gain[UarchSubspace::MmuPtwPmp as usize] = 2.0;
    state.record_class_vector_gain(0, &gain, false);
    let score_recovered = state.compute_class_score(0, &c0);
    assert!(score_recovered > 1.0, "获得新增益后衰减应清零，实际分数={score_recovered}");
}

#[test]
fn in_place_resume_with_narrower_target_scope_never_reuses_filtered_sample_ids() {
    use crate::isarch::fuzz::io;
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let source_dir = std::env::temp_dir().join(format!("isla-scope-resume-src-{nonce}"));
    let import_dir = std::env::temp_dir().join(format!("isla-scope-resume-dst-{nonce}"));
    std::fs::create_dir_all(&source_dir).unwrap();
    std::fs::create_dir_all(&import_dir).unwrap();

    let mut s_load = super::super::tests::example_sample();
    s_load.sample_id = 0;
    s_load.clause_id = "zLOAD".into();
    let mut s_mul = super::super::tests::example_sample();
    s_mul.sample_id = 42;
    s_mul.clause_id = "zMUL".into();

    // 磁盘 corpus.jsonl 含 0(zLOAD) 与 42(zMUL)，而 ledger.jsonl 尚无 42。
    io::write_lines(&source_dir.join("corpus.jsonl"), &[s_load.clone(), s_mul.clone()]);
    io::write_lines(
        &source_dir.join("corpus-added.jsonl"),
        &[
            json!({"sample_id": 0, "origin": "novel", "input_id": "novel:0"}),
            json!({"sample_id": 42, "origin": "novel", "input_id": "novel:42"}),
        ],
    );

    // 1. 模拟原地 --resume 叠加更窄 --fuzz-target-scope LOAD（内存中仅保留 s_load）。
    let filtered_corpus = vec![s_load.clone()];
    let next_id =
        super::super::report::next_sample_id(&source_dir, &source_dir.join("difftest"), &filtered_corpus, None);
    assert_eq!(next_id, 43, "原地续跑叠加更窄 scope 绝不能复用被过滤掉的磁盘 sample_id=42");

    // 2. 模拟跨目录导入（resume = false）：新目录 corpus-added.jsonl 仅保留过滤后样本 0，
    //    且 history_max 仍记录源目录最大 sample_id=42。
    let id_load = ClassIdentity {
        scenario_config_id: "场景".into(),
        clause_id: "zLOAD".into(),
        path_signature: 123,
        guard_vector: String::new(),
    };
    let directory = Directory {
        entries: BTreeMap::from([(0u64, id_load.clone())]),
        classes: BTreeMap::from([(id_load.clone(), (0, 0))]),
    };
    let options = test_options(&import_dir);
    let selection = FeedbackSelection::None;
    let feedback = FeedbackState::with_mode(&selection, super::super::FeedbackMode::Scalar);
    let (_writer, _state, history_max) = CampaignOutput::open(
        &options,
        None,
        &directory,
        &filtered_corpus,
        &[id_load],
        feedback,
        &selection,
        (Some(source_dir.as_path()), false),
        Instant::now(),
        false,
    );
    assert_eq!(history_max, Some(42));
    let imported_admissions: Vec<Value> = io::read_lines(&import_dir.join("corpus-added.jsonl")).collect();
    assert_eq!(imported_admissions.len(), 1);
    assert_eq!(imported_admissions[0]["sample_id"], 0);

    let _ = std::fs::remove_dir_all(&source_dir);
    let _ = std::fs::remove_dir_all(&import_dir);
}

#[test]
fn combined_score_multiplier_is_bounded_and_scheduler_never_starves_after_grow() {
    use crate::isarch::fuzz::FeedbackMode;
    // 1. 验证合成反馈倍率严格钳制在 [0.25, 32.0]，防止极端热类产生失控马太效应，同时为热点留足长程预算空间。
    let hot = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zSTORE".into(),
        path_signature: 10,
        guard_vector: "0".into(),
    };
    let cold = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zLOAD".into(),
        path_signature: 11,
        guard_vector: "0".into(),
    };
    let mut hot_entry = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:hot".into(),
        "initial",
        ShadowSlots::FlushSlots(super::super::FlushSlots {
            fallthrough: true,
            untaken_target: false,
            is_sync_trap: false,
        }),
        true,
    );
    hot_entry.children_new_disagreements = 500;
    hot_entry.children_vector_gain = [1000.0; CORE_SUBSPACE_COUNT];
    let cold_entry = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:cold".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    let fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let mut state = Schedule::new(vec![vec![hot_entry], vec![cold_entry]], fb, true, Instant::now());
    let directory = Directory {
        classes: BTreeMap::from([(hot.clone(), (0, 0)), (cold.clone(), (1, 1))]),
        entries: BTreeMap::new(),
    };
    state.init_classes(&[hot.clone(), cold.clone()], &directory);
    state.shadow_enabled = true;
    state.dead_enabled = true;
    state.entries[0][0].configure_shadow(true, 0, None);
    state.class_vector_gain[0] = [10_000.0; CORE_SUBSPACE_COUNT];
    let hot_score = state.compute_class_score(0, &hot);
    let cold_score = state.compute_class_score(1, &cold);
    assert!(
        hot_score <= COMBINED_FEEDBACK_MULT_MAX + 1e-9,
        "热类合成倍率必须有上界 {COMBINED_FEEDBACK_MULT_MAX}，实际={hot_score}"
    );
    assert_eq!(cold_score, 1.0, "未调度冷类不应被误罚");
    assert!(hot_score / cold_score <= COMBINED_FEEDBACK_MULT_MAX + 1e-9);

    // 2. 验证动态 grow() 扩类数百次后，FeedbackScheduler 仍保持缓存同步且所有初始冷类均被探底（无一饿死），
    //    且完成 MIN_PROBE_COUNT=2 次探底后退回常规窗口，不再反复插队抢占热点预算。
    let assert_matches_full_sort = |scheduler: &FeedbackScheduler| {
        let mut expected: Vec<usize> = (0..scheduler.counts.len()).collect();
        expected.sort_by(|&a, &b| scheduler.cmp_classes(a, b));
        assert_eq!(scheduler.order(), expected);
    };

    let initial_len = 12;
    let mut initial_scores = vec![1.0; initial_len];
    initial_scores[0] = 1000.0;
    initial_scores[1] = 1000.0;
    let mut scheduler = FeedbackScheduler::new(initial_scores);
    assert_matches_full_sort(&scheduler);

    for step in 0..250 {
        if step < 150 {
            // 每步动态新增 2 个高分新类，总计扩充 300 个动态类（总类数达到 312）。
            scheduler.grow(16.0);
            scheduler.grow(16.0);
            assert_matches_full_sort(&scheduler);
        }
        let next = scheduler.order()[0];
        scheduler.scheduled(next);
        assert_matches_full_sort(&scheduler);
    }
    assert_eq!(scheduler.counts.len(), initial_len + 300);
    assert_eq!(
        scheduler.initial_overdue_window(),
        64,
        "动态扩类 300 次后初始类探底窗口应锚定在 64，而非膨胀到 2*312=624"
    );
    for cold_idx in 2..initial_len {
        assert!(scheduler.counts[cold_idx] >= 1, "初始冷门类 {cold_idx} 在 250 步调度后仍被饿死（counts == 0）");
        assert!(
            scheduler.counts[cold_idx] <= MIN_PROBE_COUNT,
            "初始冷门类 {cold_idx} 完成 {MIN_PROBE_COUNT} 次探底后不应持续插队，实际 counts={}",
            scheduler.counts[cold_idx]
        );
        if scheduler.counts[cold_idx] >= MIN_PROBE_COUNT {
            assert_eq!(scheduler.overdue_threshold(cold_idx), 2 * scheduler.counts.len());
        }
    }
}

#[test]
fn vector_mode_three_factor_scoring_omits_flush_boost_and_sliding_prior() {
    use crate::isarch::fuzz::FeedbackMode;
    let make_class = |clause: &str, sig: u64| ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: clause.into(),
        path_signature: sig,
        guard_vector: "0".into(),
    };
    let c_flush = make_class("zBTYPE", 20);
    let c_plain = make_class("zADD", 21);

    let entry_flush = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:flush".into(),
        "initial",
        ShadowSlots::FlushSlots(super::super::FlushSlots {
            fallthrough: true,
            untaken_target: false,
            is_sync_trap: false,
        }),
        true,
    );
    let entry_plain = CorpusEntry::new(
        super::super::tests::example_sample(),
        "seed:plain".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );

    let fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let mut state = Schedule::new(vec![vec![entry_flush], vec![entry_plain]], fb, true, Instant::now());
    let directory = Directory {
        classes: BTreeMap::from([(c_flush.clone(), (0, 0)), (c_plain.clone(), (1, 1))]),
        entries: BTreeMap::new(),
    };
    state.init_classes(&[c_flush.clone(), c_plain.clone()], &directory);
    state.shadow_enabled = true;
    state.dead_enabled = true;
    state.entries[0][0].configure_shadow(true, 0, None);
    state.class_priors = vec![SemanticPriorClass::ExceptionTrap, SemanticPriorClass::PlainAlu];

    // 1. prior_tracker 关闭时：向量模式不叠加 flush_boost（两类无能量增益时均精确等于 1.0）。
    state.prior_tracker.set_enabled(false);
    assert_eq!(state.compute_class_score(0, &c_flush), 1.0, "向量模式不应叠加重复 flush_boost");
    assert_eq!(state.compute_class_score(1, &c_plain), 1.0);

    // 2. prior_tracker 开启时：向量模式接入滑窗动态先验 prior_tracker.weight(cat)。
    state.prior_tracker.set_enabled(true);
    assert_eq!(state.compute_class_score(0, &c_flush), SemanticPriorClass::ExceptionTrap.prior_weight());
    assert_eq!(state.compute_class_score(1, &c_plain), SemanticPriorClass::PlainAlu.prior_weight());

    // 向滑窗写入 8 次零增益 ExceptionTrap 与正增益 PlainAlu 后，零增益异常自然退权，向量分数精确同步。
    for _ in 0..8 {
        state.prior_tracker.record(SemanticPriorClass::ExceptionTrap, 0.0);
        state.prior_tracker.record(SemanticPriorClass::PlainAlu, 1.0);
    }
    let decayed_exc = state.prior_tracker.weight(SemanticPriorClass::ExceptionTrap);
    let boosted_alu = state.prior_tracker.weight(SemanticPriorClass::PlainAlu);
    assert!(decayed_exc < SemanticPriorClass::ExceptionTrap.prior_weight());
    assert_eq!(state.compute_class_score(0, &c_flush), decayed_exc);
    assert_eq!(state.compute_class_score(1, &c_plain), boosted_alu);

    // 3. 合成倍率上限放宽至 32.0，且对 NaN / 负能量 / Inf 能量做防御性归零而不透传 NaN。
    state.class_vector_gain[1] = [1_000_000.0; CORE_SUBSPACE_COUNT];
    let capped = state.compute_class_score(1, &c_plain);
    assert!((capped - COMBINED_FEEDBACK_MULT_MAX).abs() < 1e-9);
    assert_eq!(COMBINED_FEEDBACK_MULT_MAX, 32.0);
    for bad_energy in [f64::NAN, f64::NEG_INFINITY, f64::INFINITY, -10.0] {
        let (s, d) = compute_vector_feedback_score(1.0, 0, 5, 0, bad_energy, 1.0, 1.0);
        assert!(s.is_finite() && (s - 1.0).abs() < 1e-12, "bad_energy={bad_energy:?} -> score={s}");
        assert_eq!(d, 1.0);
    }
}

#[test]
fn feedback_scheduler_probe_threshold_transition_stays_in_sync_and_protects_hot_budget() {
    let assert_matches_full_sort = |scheduler: &FeedbackScheduler| {
        let mut expected: Vec<usize> = (0..scheduler.counts.len()).collect();
        expected.sort_by(|&a, &b| scheduler.cmp_classes(a, b));
        assert_eq!(scheduler.order(), expected);
    };

    // 2 个高分热类 + 2 个低分冷类，随后动态扩充 100 个类使常规窗口 2*104 = 208 >> 64。
    let mut scheduler = FeedbackScheduler::new(vec![32.0, 32.0, 0.25, 0.25]);
    assert_matches_full_sort(&scheduler);
    for _ in 0..100 {
        scheduler.grow(4.0);
        assert_matches_full_sort(&scheduler);
    }
    assert_eq!(scheduler.initial_overdue_window(), 64);
    assert_eq!(scheduler.overdue_threshold(2), 64);
    assert_eq!(scheduler.overdue_threshold(3), 64);

    let mut saw_transition_1_to_2 = [false; 2];
    for _ in 0..260 {
        let next = scheduler.order()[0];
        let prev_cnt = scheduler.count(next);
        scheduler.scheduled(next);
        assert_matches_full_sort(&scheduler);
        if (next == 2 || next == 3) && prev_cnt == 1 {
            assert_eq!(scheduler.count(next), MIN_PROBE_COUNT);
            assert_eq!(
                scheduler.overdue_threshold(next),
                2 * scheduler.len(),
                "跨过 MIN_PROBE_COUNT 后必须立即退回常规窗口 2*len"
            );
            saw_transition_1_to_2[next - 2] = true;
        }
    }
    assert_eq!(saw_transition_1_to_2, [true, true]);
    assert_eq!(scheduler.count(2), MIN_PROBE_COUNT);
    assert_eq!(scheduler.count(3), MIN_PROBE_COUNT);
}

#[test]
fn target_scope_separates_payload_from_full_auxiliary_context_pool() {
    use crate::isarch::fuzz::{
        classifier::order_lazy_seed_paths_in_scope,
        path_jump::{DagCatalog, PathJumpStep},
        TargetScope,
    };
    use isla_lib::{
        executor::samples::{SamplePath, Terminal},
        smt::{checkpoint, Config, Context, Solver},
    };
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let mut solver = Solver::<B64>::new(&ctx);
    let cp = checkpoint(&mut solver);

    let make_path = |clause_id: &str, signature: u64, terminal: Terminal| -> ResidentPath<B64> {
        ResidentPath {
            coverage: Default::default(),
            clause_id: clause_id.to_owned(),
            signature,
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
        make_path("zFADD", 1, Terminal::Normal),
        make_path("zLOAD", 2, Terminal::Normal),
        make_path("zLOAD", 3, Terminal::ExecutionError { message: "err".into(), location: String::new() }),
        make_path("zMUL", 4, Terminal::Normal),
        make_path("zSTORE", 5, Terminal::Normal),
        make_path("zSTORE", 6, Terminal::Normal),
        make_path("zSUBW", 7, Terminal::Normal),
    ];

    let scope = TargetScope::from_specs(["LOAD", "zSTORE"]).unwrap();
    scope.validate_against_paths(&paths).unwrap();

    // 1. 全量路径池仍保留全部 7 条路径供辅助上下文（ShadowCatalog）使用。
    assert_eq!(paths.len(), 7);

    // 2. DagCatalog 保持与全量 paths 严格 1:1 下标映射，但 executable_indices/by_clause 仅含目标范围。
    let dag = DagCatalog::from_paths_with_scope(&paths, &scope);
    assert_eq!(dag.paths.len(), paths.len());
    assert_eq!(dag.by_key.len(), paths.len());
    for (idx, meta) in dag.paths.iter().enumerate() {
        assert_eq!(meta.path_index, idx);
        assert_eq!(dag.path_index(&paths[idx].clause_id, paths[idx].signature), Some(idx));
    }
    assert_eq!(dag.executable_indices, vec![1, 4, 5]);
    for &idx in &dag.executable_indices {
        assert!(
            scope.matches_clause(&paths[idx].clause_id),
            "executable_indices 泄漏了辅助路径 {}",
            paths[idx].clause_id
        );
    }
    assert!(dag.by_clause.keys().all(|cid| scope.matches_clause(cid)));

    // 3. plan_near_jump 与 plan_far_jump 绝不跳转到辅助路径（zFADD/zMUL/zSUBW）。
    let parent = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zLOAD".into(),
        path_signature: 2,
        guard_vector: String::new(),
    };
    let path_hits = vec![0usize; paths.len()];
    let path_exhausted: Vec<bool> = dag.paths.iter().map(|m| !m.executable).collect();
    let empty_set = BTreeSet::new();
    for seed in 0..16u64 {
        let mut rng = crate::isarch::fuzz::random_stream(seed, "scope-test", seed);
        let near_steps = dag.plan_near_jump(&parent, &path_hits, &path_exhausted, &empty_set, &empty_set, &mut rng);
        let far_steps = dag.plan_far_jump(&parent, &path_hits, &path_exhausted, &empty_set, &mut rng);
        assert!(!near_steps.is_empty());
        assert!(!far_steps.is_empty());
        for step in near_steps.into_iter().chain(far_steps) {
            let pidx = match step {
                PathJumpStep::SamePathGuardFlip { path_index, .. }
                | PathJumpStep::CrossResidentPath { path_index, .. } => path_index,
            };
            assert!(
                scope.matches_clause(&paths[pidx].clause_id),
                "path_jump 越界跳到了辅助路径 {} (idx={pidx})",
                paths[pidx].clause_id
            );
        }
    }

    // 4. lazy_seed_paths 仅产出目标范围内的可执行路径下标，且严格指向全量 paths 位置。
    let lazy_seeds = order_lazy_seed_paths_in_scope(&paths, None, &scope);
    assert_eq!(lazy_seeds, vec![1, 4, 5]);
    assert!(lazy_seeds.iter().all(|&idx| scope.matches_clause(&paths[idx].clause_id)));
}

#[test]
fn round_progress_stop_progress_and_replay_scheduler_exact_boundaries() {
    // 1. RoundProgress: 非活跃且无在途的类绝不阻塞轮次推进。
    let mut rp = RoundProgress::new(3);
    rp.active[2] = false;
    rp.in_flight[2] = 0;
    rp.complete(0);
    assert_eq!(rp.completed, 0);
    rp.complete(1);
    assert_eq!(rp.completed, 1);
    assert_eq!(rp.served, vec![false, false, false]);

    // 2. StopProgress: 精确覆盖阈值前一刻、等于阈值、进度重置后。
    let t0 = Instant::now();
    let mut sp = StopProgress::new(t0);
    for _ in 0..1023 {
        sp.invalid_attempt();
    }
    assert_eq!(sp.reason(None, None, None, None, 0, t0), None, "1023 次连续无效不应提前熔断");
    sp.invalid_attempt();
    assert_eq!(sp.reason(None, None, None, None, 0, t0), Some("consecutive-invalid-attempts"));
    // 任意有效记录清零连续无效计数
    sp.record(false, false, t0);
    assert_eq!(sp.consecutive_invalid, 0);
    assert_eq!(sp.stalled, 1);
    assert_eq!(sp.reason(None, None, Some(3), None, 0, t0), None);
    sp.record(false, false, t0);
    assert_eq!(sp.stalled, 2);
    assert_eq!(sp.reason(None, None, Some(3), None, 0, t0), None, "stall=2 < 3 不得提前停机");
    sp.record(false, false, t0);
    assert_eq!(sp.stalled, 3);
    assert_eq!(sp.reason(None, None, Some(3), None, 0, t0), Some("stall-samples"));
    // 新覆盖进展清零 stall 并刷新 last_progress
    let t1 = t0 + Duration::from_secs(5);
    sp.record(true, false, t1);
    assert_eq!(sp.stalled, 0);
    assert_eq!(sp.reason(None, None, Some(3), Some(10), 0, t1 + Duration::from_secs(9)), None);
    assert_eq!(sp.reason(None, None, Some(3), Some(10), 0, t1 + Duration::from_secs(10)), Some("stall-seconds"));
    // max_rounds / stop_on_bugs 边界
    assert_eq!(sp.reason(Some(2), None, None, None, 1, t1), None);
    assert_eq!(sp.reason(Some(2), None, None, None, 2, t1), Some("max-rounds"));
    assert_eq!(sp.reason(None, Some(1), None, None, 0, t1), None);
    sp.record(false, true, t1);
    assert_eq!(sp.reason(None, Some(1), None, None, 0, t1), Some("stop-on-bugs"));

    // 3. ReplayScheduler: 顺序批处理、轮询与动态扩容
    use super::super::{ReplayScheduler, Scheduler};
    let mut seq = ReplayScheduler::new(5);
    assert_eq!(seq.next_batch(3), vec![0, 1, 2]);
    seq.on_batch_end(3);
    assert_eq!(seq.next_batch(3), vec![3, 4]);
    seq.on_batch_end(2);
    assert_eq!(seq.next_batch(3), Vec::<usize>::new());

    let mut rr = ReplayScheduler::round_robin(2);
    assert_eq!(rr.next_batch(3), vec![0, 1, 0]);
    rr.advance_round_robin(0);
    assert_eq!(rr.next_batch(2), vec![1, 0]);
    rr.grow_round_robin(3);
    assert_eq!(rr.next_batch(3), vec![1, 2, 0]);
}

#[test]
fn inflight_uncompleted_class_preserves_unit_decay_across_advanced_rounds_until_completion() {
    use super::super::feedback::FeedbackState;
    use crate::isarch::fuzz::FeedbackMode;

    let c0 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zADD".into(),
        path_signature: 1,
        guard_vector: "0".into(),
    };
    let c1 = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zSTORE".into(),
        path_signature: 2,
        guard_vector: "0".into(),
    };
    let mk_entry = |id: &str| {
        CorpusEntry::new(super::super::tests::example_sample(), id.into(), "initial", ShadowSlots::Unreplayable, true)
    };
    let fb = FeedbackState::with_mode(&FeedbackSelection::All, FeedbackMode::VectorUarch);
    let mut state = Schedule::new(vec![vec![mk_entry("seed:0")], vec![mk_entry("seed:1")]], fb, true, Instant::now());
    let directory =
        Directory { classes: BTreeMap::from([(c0.clone(), (0, 0)), (c1.clone(), (1, 1))]), entries: BTreeMap::new() };
    state.init_classes(&[c0.clone(), c1.clone()], &directory);

    // 锁定 ffcc23e8 核心不变量：
    // 即使全局已完成 >= 7 轮且 c0 已被派发在途（selections > 0, scheduled(0) 已调用, in_flight = 1），
    // 只要 class_completed_attempts[0] == 0（首次结果尚未完成回传），其 decay 必须精确保持 1.0。
    state.rounds.completed = 7;
    state.entries[0][0].selections += 1;
    state.weighted.as_mut().unwrap().scheduled(0);
    state.rounds.in_flight[0] = 1;
    assert_eq!(state.class_completed_attempts[0], 0);
    assert_eq!(state.compute_class_score(0, &c0), 1.0);

    state.rounds.completed = 12;
    assert_eq!(state.compute_class_score(0, &c0), 1.0, "在途未完成类在 completed_rounds=12 时仍不得提前衰减");

    // 首次零增益完成回传后，锚定 last_vector_gain_round = 12；再推进 1 轮即精确按 exp(-0.25) 衰减。
    state.rounds.in_flight[0] = 0;
    state.record_class_attempt_completed(0);
    assert_eq!(state.class_completed_attempts[0], 1);
    assert_eq!(state.last_vector_gain_round[0], 12);
    assert_eq!(state.compute_class_score(0, &c0), 1.0);

    state.rounds.completed = 13;
    let decayed = state.compute_class_score(0, &c0);
    assert!(
        (decayed - (-0.25_f64).exp()).abs() < 1e-12,
        "首次零增益完成并推进 1 轮后应精确衰减至 exp(-0.25)，实际={decayed}"
    );
}

#[test]
fn 初始语料跳过仅后缀可达的路径并保留下一条路径() {
    use crate::isarch::{
        fuzz, path_cache,
        resident::{ClauseCoverage, PathPositionSemantics},
        target::{riscv::RiscvPlatformConfig, RV64},
    };
    use isla_lib::smt::smtlib::{bits64, Exp};
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let root = std::env::temp_dir().join(format!("isla-initial-slot-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let shared = SharedState::<B64>::empty(Symtab::new());
    let mut target = RV64::default();
    target.platform =
        RiscvPlatformConfig::from_merged_toml(&"[platform.harness]\npayload_addr = 4096".parse().unwrap()).unwrap();
    let context = Context::new(Config::for_model());
    let mut coverage = ClauseCoverage::complete(2);
    coverage.position = PathPositionSemantics::Independent;
    let paths = [(1, 0x1004), (2, 0x1000)].map(|(signature, address)| {
        let mut solver = Solver::new(&context);
        let pc = solver.declare_bitvector(64, SourceLoc::unknown());
        solver.assert_eq(Exp::Var(pc), bits64(address, 64));
        ResidentPath {
            coverage,
            clause_id: "zTEST".into(),
            signature,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Default::default(),
                pre: [("PC".into(), Val::Symbolic(pc))].into(),
                post: Default::default(),
                result: Val::Bool(true),
                memory: vec![],
                memory_guards: Default::default(),
                register_write_guards: Default::default(),
            },
            records: Default::default(),
            pure_definitions: vec![],
        }
    });
    let dir = root.join("cache");
    let mut timing = path_cache::Timing::default();
    let facts = path_cache::analyze(&paths, &mut timing).unwrap();
    path_cache::save(
        &path_cache::Options {
            write: Some(dir.clone()),
            format: vec![path_cache::Encoding::Bin],
            ..Default::default()
        },
        "zTEST",
        coverage,
        &paths,
        &facts,
        &shared,
        &target,
        None,
        &crate::isarch::solve_summary::SolveSummary::default().json(),
        &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}}),
        &mut timing,
        &path_cache::Stages::new(None, Instant::now()),
    );
    std::fs::write(root.join("inputs.jsonl"), "").unwrap();
    std::fs::write(root.join("mutations.json"), "[]").unwrap();
    for mode in [Mode::JudgeOnly, Mode::ReplayLog] {
        let output = root.join(format!("{mode:?}"));
        let mut options = test_options(&output);
        options.mode = mode;
        options.inputs = Some(root.join("inputs.jsonl"));
        options.mutations = Some(root.join("mutations.json"));
        options.class_limit = Some(1);
        let session = fuzz::Session::new(&options).unwrap();
        let mut cache = path_cache::Run::new(&Default::default(), "zTEST", &output);
        let mut loaded = path_cache::load(
            &dir,
            &path_cache::Options::test_read(path_cache::Encoding::Bin, false),
            &shared,
            "zTEST",
            None,
            &cache.stages,
        );
        // 合成检查点没有外部模型和配置文件，使用本次生成的覆盖记录。
        loaded.clauses.get_mut("zTEST").unwrap().coverage = coverage;
        for path in &mut loaded.paths {
            path.coverage = coverage;
        }
        let paths = std::mem::take(&mut loaded.paths);
        cache.loaded = Some(loaded);
        let regs = isla_lib::register::RegisterBindings::new();
        let lets = isla_lib::ir::Bindings::default();
        fuzz::run(&session, paths, &shared, &regs, &lets, &target, 1, 0.0, cache, &Default::default(), None).unwrap();
        let rows = lines(&output.join("initial-corpus.jsonl"));
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["path_signature"], 2);
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn schedule_boosts_rare_entry_mode_and_priv_outcome_context_buckets() {
    use crate::isarch::isa::ContextBucketKey;

    let make_class = |gv: &str| ClassIdentity {
        scenario_config_id: "scen".into(),
        clause_id: "op_mem".into(),
        path_signature: 11,
        guard_vector: gv.into(),
    };
    let c_hot = make_class("0");
    let c_rare = make_class("1");
    let classes = vec![c_hot.clone(), c_rare.clone()];

    let ctx_hot = ContextBucketKey {
        entry_mode: Some("mode_proxy".into()),
        privilege: Some("lvl_u".into()),
        outcome: Some("out_err".into()),
    };
    let ctx_rare = ContextBucketKey {
        entry_mode: Some("mode_direct".into()),
        privilege: Some("lvl_s".into()),
        outcome: Some("out_ok".into()),
    };

    let mut feedback = FeedbackState::new(&"model_semantic".parse().unwrap());
    let f_hot = Feature {
        identity: c_hot.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ctx_hot.clone(),
    };
    let f_rare = Feature {
        identity: c_rare.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: ctx_rare.clone(),
    };
    for _ in 0..4 {
        feedback.record(Some(&f_hot), None, None);
    }
    feedback.record(Some(&f_rare), None, None);

    let mut e_hot = CorpusEntry::new(
        super::super::tests::example_sample(),
        "e_hot".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    );
    e_hot.context = ctx_hot;
    e_hot.selections = 2;

    let mut e_rare = CorpusEntry::new(
        super::super::tests::example_sample(),
        "e_rare".into(),
        "novel",
        ShadowSlots::Unreplayable,
        true,
    );
    e_rare.context = ctx_rare;
    e_rare.selections = 2;

    let mut state = Schedule::new(vec![vec![e_hot.clone()], vec![e_rare.clone()]], feedback, true, Instant::now());
    state.classes = classes.clone();

    let base_coverage = 1.0 + 4.0 * 7.0 / 8.0; // potential=8, buckets.len()=1
    let expected_hot = base_coverage * (1.0 + 1.0 / 4.0_f64.sqrt()).powi(3);
    let expected_rare = base_coverage * (1.0 + 1.0 / 1.0_f64.sqrt()).powi(3);
    assert_eq!(state.compute_class_score(0, &c_hot), expected_hot);
    assert_eq!(state.compute_class_score(1, &c_rare), expected_rare);

    // Within a single class holding both saturated and rare entries at equal selection counts,
    // select_parent_entry prefers the rare-context entry (index 1).
    let mut mixed_feedback = FeedbackState::new(&"model_semantic".parse().unwrap());
    let f_mixed_hot = Feature {
        identity: c_hot.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: e_hot.context.clone(),
    };
    let f_mixed_rare = Feature {
        identity: c_hot.clone(),
        buckets: ["b:shared".into()].into_iter().collect(),
        potential: 8,
        context: e_rare.context.clone(),
    };
    for _ in 0..4 {
        mixed_feedback.record(Some(&f_mixed_hot), None, None);
    }
    mixed_feedback.record(Some(&f_mixed_rare), None, None);
    let mut mixed_state = Schedule::new(vec![vec![e_hot, e_rare]], mixed_feedback, true, Instant::now());
    mixed_state.classes = vec![c_hot];
    assert_eq!(mixed_state.select_parent_entry(0, &[0], MutationOperator::Smt, None, false, false), Some(1));
    assert_eq!(mixed_state.select_path_jump_entry(0, false, false), Some(1));
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 前向链父本只从可顺序退休样本中选择且不破坏死路径阴影() {
    use super::super::{
        golden_regression::certify_fixture,
        platform::{CliOverrides, Platform, PlatformConfig},
    };
    let config =
        PlatformConfig::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml"), None)
            .unwrap()
            .unwrap();
    let platform = Platform::from_config(config, &CliOverrides::default()).unwrap();
    let isa = platform.isa();
    let fixture: Value = serde_json::from_str(include_str!("../../../../tests/difftest_fixtures/000.json")).unwrap();

    let mut exc_sample: Sample = serde_json::from_value(fixture["sample"].clone()).unwrap();
    certify_fixture(&mut exc_sample, 0x0000b103);
    exc_sample.sample_id = 10;
    exc_sample.result = json!({"ctor": "Memory_Exception", "value": {"unit": true}});

    let mut exc_chain_only_sample = exc_sample.clone();
    exc_chain_only_sample.sample_id = 11;

    let mut retire_sample = exc_sample.clone();
    retire_sample.sample_id = 12;
    retire_sample.result = json!({"ctor": "Retire_Success", "value": {"unit": true}});

    let flush = FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true };
    let mut exc_dead = CorpusEntry::new(exc_sample, "exc:dead".into(), "initial", ShadowSlots::FlushSlots(flush), true);
    exc_dead.configure_shadow(true, 6, Some(isa));

    let mut exc_chain_only =
        CorpusEntry::new(exc_chain_only_sample, "exc:chain".into(), "novel", ShadowSlots::ChainedOnly, true);
    exc_chain_only.configure_shadow(true, 6, Some(isa));

    let mut retire_entry = CorpusEntry::new(retire_sample, "retire:ok".into(), "novel", ShadowSlots::ChainedOnly, true);
    retire_entry.selections = 5;
    retire_entry.configure_shadow(true, 6, Some(isa));

    assert!(!exc_dead.forward_chain_available);
    assert!(!exc_chain_only.forward_chain_available);
    assert!(retire_entry.forward_chain_available);

    let exc_only_dead = exc_dead.clone();
    let exc_only_chain = exc_chain_only.clone();

    let make_class = |sig: u64| ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "STORE".into(),
        path_signature: sig,
        guard_vector: "0".into(),
    };
    let c_mixed = make_class(1);
    let c_exc = make_class(2);
    let mut state = Schedule::new(
        vec![vec![exc_dead, exc_chain_only, retire_entry], vec![exc_only_dead, exc_only_chain]],
        FeedbackState::new(&FeedbackSelection::All),
        false,
        Instant::now(),
    );
    state.classes = vec![c_mixed, c_exc];
    state.shadow_enabled = true;
    state.dead_enabled = true;
    state.chain_limit = 6;

    // 混合类：即使异常样本 selections=0 < 退休样本 selections=5，前向链父本选择也必须跳过异常样本并选中 retire_entry（索引 2）。
    assert_eq!(state.select_forward_chain_entry(0, false), Some(2));
    // 异常样本的死路径投机阴影（Dead）资格不受影响，与 ChainedOnly 异常样本区分开。
    assert_eq!(state.entry_shadow_choices(&state.entries[0][0]), (true, false));
    assert_eq!(state.entry_shadow_choices(&state.entries[0][1]), (false, false));
    assert_eq!(state.entry_shadow_choices(&state.entries[0][2]), (false, true));
    assert!(state.shadow_eligible(0, 0, true));
    assert!(!state.shadow_eligible(0, 1, true));
    assert!(state.shadow_eligible(0, 2, true));

    // 对混合类的 ChainedOnly 退休样本调度阴影时，直接选中 retire_entry 进行前向链合成。
    let mut rng_chain = random_stream(1, "s", 0);
    let (scheduled, _, _) = state
        .schedule_shadow(
            0,
            2,
            100,
            &mut rng_chain,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .expect("退休样本应可调度前向链");
    match scheduled {
        Scheduled::Shadow { job, slots, prepend, parent_entry, .. } => {
            assert!(matches!(slots, ShadowAttempt::Chained));
            assert!(!prepend);
            assert_eq!(parent_entry, (0, 2));
            assert_eq!(job.parent.sample_id, 12);
        }
        _ => panic!("必须调度 Scheduled::Shadow"),
    }

    // 即便启用 prepend（70%）且首先选中了带 FlushSlots 的异常样本（索引 0），
    // 一旦决定走前向链（!want_prepend），也必须切换到同类的 Retire_Success 样本（索引 2）而非抛给 ChainState::from_parent 丢弃。
    state.prepend_enabled = true;
    state.prefix_chain_percent = 70;
    let mut rng_forward = random_stream(0, "s", 0);
    let mut picked_forward_parent = None;
    for attempt in 0..64 {
        let Some((scheduled, _, _)) = state.schedule_shadow(
            0,
            0,
            attempt,
            &mut rng_forward,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        ) else {
            continue;
        };
        if let Scheduled::Shadow { job, slots: ShadowAttempt::Chained, prepend: false, parent_entry, .. } = scheduled {
            picked_forward_parent = Some((parent_entry, job.parent.sample_id));
            break;
        }
    }
    assert_eq!(picked_forward_parent, Some(((0, 2), 12)));

    // 纯异常类：前向链不可用（None），无 FlushSlots 的条目直接判定不可调度；
    // 带 FlushSlots 的异常样本仍可调度 Dead 阴影且绝不误选 Chained。
    state.prepend_enabled = false;
    assert_eq!(state.select_forward_chain_entry(1, false), None);
    assert!(state.shadow_eligible(1, 0, true));
    assert!(!state.shadow_eligible(1, 1, true));
    assert_eq!(state.entry_shadow_choices(&state.entries[1][0]), (true, false));
    for attempt in 0..8 {
        let (scheduled, _, _) = state
            .schedule_shadow(
                1,
                0,
                attempt,
                &mut rng_forward,
                false,
                false,
                &[],
                #[cfg(feature = "fuzz-mab")]
                None,
            )
            .expect("带 FlushSlots 的异常样本应可调度 Dead");
        match scheduled {
            Scheduled::Shadow { slots, prepend, parent_entry, .. } => {
                assert!(matches!(slots, ShadowAttempt::Dead(_)));
                assert!(!prepend);
                assert_eq!(parent_entry, (1, 0));
            }
            _ => panic!("纯异常类带 FlushSlots 只允许调度 Dead"),
        }
    }

    // 耗尽 Dead 与类内 SMT 后，纯异常类必须干净报告不活跃，不再空转挑选异常样本丢弃。
    state.entries[1][0].shadow_failures = SHADOW_EXHAUST_LIMIT;
    for e in 0..2 {
        state.exhausted.insert((1, e, 1, MutationOperator::Smt));
    }
    let eligibility = RoundEligibility {
        options: &test_options(Path::new(".")),
        control_classes: &BTreeSet::new(),
        quota: None,
        enabled_ops: &[MutationOperator::Smt],
    };
    assert!(!state.class_active(1, &eligibility));
}

#[test]
fn 父本调度权重按路径签名次线性阻尼防止单路径守卫膨胀滚雪球() {
    let mut classes = Vec::with_capacity(101);
    let mut entries = Vec::with_capacity(101);
    let mut dir_classes = BTreeMap::new();
    for i in 0..100usize {
        let class = ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "shared_clause".into(),
            path_signature: 1001,
            guard_vector: format!("{i:07b}"),
        };
        dir_classes.insert(class.clone(), (i, i as u64));
        classes.push(class);
        entries.push(vec![CorpusEntry::new(
            super::super::tests::example_sample(),
            format!("a:{i}"),
            "initial",
            ShadowSlots::Unreplayable,
            true,
        )]);
    }
    let path_b = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "shared_clause".into(),
        path_signature: 2002,
        guard_vector: "0".into(),
    };
    dir_classes.insert(path_b.clone(), (0, 100));
    classes.push(path_b);
    entries.push(vec![CorpusEntry::new(
        super::super::tests::example_sample(),
        "b:0".into(),
        "initial",
        ShadowSlots::Unreplayable,
        true,
    )]);

    let mut state = Schedule::new(entries, FeedbackState::new(&FeedbackSelection::None), true, Instant::now());
    let directory = Directory { classes: dir_classes, entries: BTreeMap::new() };
    state.init_classes(&classes, &directory);
    state.update_scores(&classes);

    // 路径 A 有 100 个同分 class，每类除以 sqrt(100) = 10 得 0.1，总权重 10.0；
    // 路径 B 有 1 个同分 class，权重 1.0；总权重比为 10:1（而非 100:1 滚雪球）。
    let scores = &state.weighted.as_ref().unwrap().scores;
    assert_eq!(scores.len(), 101);
    for &s in &scores[..100] {
        assert_eq!(s, 0.1);
    }
    assert_eq!(scores[100], 1.0);
    assert_eq!(scores[0] * 100.0, 10.0 * scores[100]);

    // 路径内保留相对反馈权重，同时单类更新与动态扩类保持 sqrt(N) 阻尼口径一致。
    state.entries[0][0].children_novel_buckets = 8; // reward_mult = 2.0
    state.update_class_score(0, &classes);
    let scores = &state.weighted.as_ref().unwrap().scores;
    assert_eq!(scores[0], 0.2);
    assert_eq!(scores[1], 0.1);

    let path_a_extra = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "shared_clause".into(),
        path_signature: 1001,
        guard_vector: "1111111".into(),
    };
    let (new_idx, newly_registered) = state.ensure_class(&path_a_extra);
    assert_eq!((new_idx, newly_registered), (101, true));
    assert_eq!(state.weighted.as_ref().unwrap().scores[101], 2.0 / 101.0_f64.sqrt());
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn schedule_shadow根据链方向实测计数自适应下调倒接配比() {
    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zLOAD".into(),
        path_signature: 1,
        guard_vector: "1".into(),
    };
    let mut entry =
        CorpusEntry::new(super::super::tests::example_sample(), "0".into(), "initial", ShadowSlots::ChainedOnly, true);
    entry.chain_available = true;
    entry.forward_chain_available = true;

    let mut state =
        Schedule::new(vec![vec![entry]], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
    state.classes = vec![class];
    state.shadow_enabled = true;
    state.chain_limit = 4;
    state.prepend_enabled = true;
    state.prefix_chain_percent = 70;

    let count_prepend = |state: &mut Schedule| {
        let mut rng = random_stream(0, "adaptive", 0);
        let mut prepends = 0usize;
        for attempt in 0..100 {
            let (scheduled, _, _) = state
                .schedule_shadow(
                    0,
                    0,
                    attempt,
                    &mut rng,
                    false,
                    false,
                    &[],
                    #[cfg(feature = "fuzz-mab")]
                    None,
                )
                .expect("可前向延伸样本应可调度 Chained");
            match scheduled {
                Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend, .. } => {
                    if prepend {
                        prepends += 1;
                    }
                }
                _ => panic!("仅有链式可用时必须调度 Chained"),
            }
        }
        prepends
    };

    // 冷启动保持 70% 先验（含首轮 forward_chain_probed 保底强制前向的 1 次）。
    let cold_prepends = count_prepend(&mut state);
    assert_eq!(cold_prepends, 66);

    // 记入 0/68 倒接与 5/12 前向后，自适应配比降至 7%，前向链占比大幅提升。
    for _ in 0..68 {
        state.record_chain_direction_outcome(true, false);
    }
    for i in 0..12 {
        state.record_chain_direction_outcome(false, i < 5);
    }
    assert_eq!(state.prepend_attempts, 68);
    assert_eq!(state.prepend_successes, 0);
    assert_eq!(state.forward_attempts, 12);
    assert_eq!(state.forward_successes, 5);

    let adapted_prepends = count_prepend(&mut state);
    assert_eq!(adapted_prepends, 8);
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn prepend_concrete_timeout与纯异常类未命中倒接配额时不强塞倒接() {
    assert_eq!(Schedule::prepend_concrete_timeout(Duration::from_secs(60)), Duration::from_secs(15));
    assert_eq!(Schedule::prepend_concrete_timeout(Duration::from_secs(20)), Duration::from_secs(5));
    assert_eq!(Schedule::prepend_concrete_timeout(Duration::from_secs(4)), Duration::from_secs(2));
    assert_eq!(Schedule::prepend_concrete_timeout(Duration::from_secs(1)), Duration::from_secs(1));

    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zSTORE".into(),
        path_signature: 2,
        guard_vector: "0".into(),
    };
    let mut exc_only =
        CorpusEntry::new(super::super::tests::example_sample(), "0".into(), "initial", ShadowSlots::ChainedOnly, true);
    exc_only.chain_available = true;
    exc_only.forward_chain_available = false;

    let mut state =
        Schedule::new(vec![vec![exc_only]], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
    state.classes = vec![class];
    state.shadow_enabled = true;
    state.chain_limit = 4;
    state.prepend_enabled = true;
    state.prefix_chain_percent = 70;
    for _ in 0..68 {
        state.record_chain_direction_outcome(true, false);
    }
    for i in 0..12 {
        state.record_chain_direction_outcome(false, i < 5);
    }

    let mut rng = random_stream(0, "exc-no-fallback", 0);
    let mut prepends = 0usize;
    let mut skipped = 0usize;
    for attempt in 0..100 {
        match state.schedule_shadow(
            0,
            0,
            attempt,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        ) {
            Some((Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend: true, .. }, _, _)) => prepends += 1,
            None => skipped += 1,
            _ => panic!("纯异常类只应按配额走倒接或返回 None"),
        }
    }
    assert_eq!(prepends, 8);
    assert_eq!(skipped, 92);
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn shadow_skip_无smt目标或mab阴影臂必须跳过且全池仅剩倒接类回退不误判耗尽() {
    // 1. 无 SMT 目标时（!has_smt_target）必须跳过，绝不落入 neighbor.expect(...) panic；
    //    MAB 选中 Shadow 臂时也必须跳过，绝不落入 SMT 路径造成错账。
    assert!(Schedule::should_continue_after_shadow_skip(
        false,
        #[cfg(feature = "fuzz-mab")]
        None,
    ));
    assert!(!Schedule::should_continue_after_shadow_skip(
        true,
        #[cfg(feature = "fuzz-mab")]
        None,
    ));
    #[cfg(feature = "fuzz-mab")]
    {
        assert!(Schedule::should_continue_after_shadow_skip(true, Some(super::super::mab::MutationArm::Shadow)));
        assert!(!Schedule::should_continue_after_shadow_skip(true, Some(super::super::mab::MutationArm::WithinClass)));
        assert!(Schedule::should_continue_after_shadow_skip(false, Some(super::super::mab::MutationArm::Neighbor)));
    }

    // 2. 全池仅剩 1 个纯异常 ChainedOnly 可倒接类（无 SMT 目标、无前向延伸父本）：
    //    扫描期间未命中倒接配额时记录 skipped_prepend 并跳过（不 panic），整轮无其他目标时回退调度该倒接任务，
    //    绝不误判 candidates-exhausted。
    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zSTORE".into(),
        path_signature: 9,
        guard_vector: "0".into(),
    };
    let mut exc_only =
        CorpusEntry::new(super::super::tests::example_sample(), "0".into(), "initial", ShadowSlots::ChainedOnly, true);
    exc_only.chain_available = true;
    exc_only.forward_chain_available = false;

    let mut state =
        Schedule::new(vec![vec![exc_only]], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
    state.classes = vec![class];
    state.shadow_enabled = true;
    state.chain_limit = 4;
    state.prepend_enabled = true;
    state.prefix_chain_percent = 70;
    for _ in 0..68 {
        state.record_chain_direction_outcome(true, false);
    }
    for i in 0..12 {
        state.record_chain_direction_outcome(false, i < 5);
    }

    let mut rng = random_stream(0, "only-prepend-class", 0);
    let mut direct_prepends = 0usize;
    let mut fallback_prepends = 0usize;
    for attempt in 0..20u64 {
        let mut selected = None;
        let mut skipped_prepend: Option<(usize, usize)> = None;
        for parent in 0..state.classes.len() {
            let entry = 0;
            let has_smt_target = false;
            if let Some(sched) = state.schedule_shadow(
                parent,
                entry,
                attempt,
                &mut rng,
                false,
                true,
                &[],
                #[cfg(feature = "fuzz-mab")]
                None,
            ) {
                selected = Some(sched);
                direct_prepends += 1;
                break;
            }
            skipped_prepend.get_or_insert((parent, entry));
            if Schedule::should_continue_after_shadow_skip(
                has_smt_target,
                #[cfg(feature = "fuzz-mab")]
                None,
            ) {
                continue;
            }
            panic!("无 SMT 目标时绝不应落入 SMT/neighbor 调度分支");
        }
        if selected.is_none() {
            let (parent, entry) = skipped_prepend.expect("全池仅剩倒接类时必须记录 skipped_prepend");
            selected = Some(state.schedule_skipped_prepend(
                parent,
                entry,
                attempt,
                &rng,
                true,
                #[cfg(feature = "fuzz-mab")]
                None,
            ));
            fallback_prepends += 1;
        }
        match selected {
            Some((
                Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend: true, parent_entry: (0, 0), .. },
                Some(0),
                None,
            )) => {}
            _ => panic!("回退后必须调度 (0, 0) 的倒接任务，绝不为空"),
        }
    }
    assert_eq!(direct_prepends, 1);
    assert_eq!(fallback_prepends, 19);
    assert_eq!(state.entries[0][0].selections, 20);
}

#[test]
fn check_sat_with_sparse_preference_不吞掉取消信号() {
    if !run_in_program_control_process(concat!(module_path!(), "::check_sat_with_sparse_preference_不吞掉取消信号"))
    {
        return;
    }
    let _control = program_control::ProgramControl::install();
    use isla_lib::smt::smtlib::{Exp, Ty};
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let ctx = Context::new(Config::for_model());
    let info = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new_for_randomized_witness(&ctx, 13);
    let g1 = solver.declare_const(Ty::Bool, info);
    let g2 = solver.declare_const(Ty::Bool, info);
    let prefs = [Exp::Not(Box::new(Exp::Var(g1))), Exp::Not(Box::new(Exp::Var(g2)))];

    let _soft = program_control::SoftStopGuard;
    let _checks = program_control::CheckScope::enter(true);
    program_control::request_soft_stop();
    let res = crate::isarch::samples::check_sat_with_sparse_preference(
        &mut solver,
        &None,
        &prefs,
        Some(Instant::now() + Duration::from_secs(10)),
    );
    assert!(matches!(res, Err(ExecError::ProgramStopped)));
}

#[test]
fn feedback_scheduler_未产出探底退还计数且受总派发上限约束不死循环() {
    let assert_matches_full_sort = |scheduler: &FeedbackScheduler| {
        let mut expected: Vec<usize> = (0..scheduler.counts.len()).collect();
        expected.sort_by(|&a, &b| scheduler.cmp_classes(a, b));
        assert_eq!(scheduler.order(), expected);
    };

    // 2 个高分热类 + 1 个低分冷类（idx=2），并动态扩充 100 个类使常规窗口 2*103 = 206 >> 64。
    let mut scheduler = FeedbackScheduler::new(vec![32.0, 32.0, 0.25]);
    for _ in 0..100 {
        scheduler.grow(4.0);
    }
    assert_eq!(scheduler.initial_overdue_window(), 64);
    assert_eq!(scheduler.overdue_threshold(2), 64);

    // 连续模拟 idx=2 每次被选中均因 deferred_smt/shadow_unknown 退还探底计数：
    // 前 3 次失败后 counts[2] 保持 0 且 dispatches[2] < MAX_PROBE_DISPATCHES(4)，仍保留紧凑窗口 64；
    // 第 4 次（达到 MAX_PROBE_DISPATCHES=4）即使退还，也必须立即退回常规窗口 2*len=206，绝不死循环霸占队首。
    let mut cold_dispatches = 0usize;
    for _ in 0..320 {
        let next = scheduler.order()[0];
        scheduler.scheduled(next);
        if next == 2 {
            cold_dispatches += 1;
            scheduler.refund_unproductive_probe(2);
            assert_matches_full_sort(&scheduler);
            assert_eq!(scheduler.count(2), 0);
            assert_eq!(scheduler.dispatch_count(2), cold_dispatches);
            if cold_dispatches < MAX_PROBE_DISPATCHES {
                assert_eq!(scheduler.overdue_threshold(2), 64);
            } else {
                assert_eq!(scheduler.overdue_threshold(2), 2 * scheduler.len());
            }
        }
    }
    assert_eq!(cold_dispatches, MAX_PROBE_DISPATCHES);
    assert_eq!(scheduler.overdue_threshold(2), 2 * scheduler.len());
}

#[test]
fn pick_shadow_for_path_jump_探底期奇偶交替并在完成后恢复概率() {
    // 1. 仅一侧可用或 shadow_pct == 0 时严格按可用性决定，且不消费 RNG。
    assert!(!pick_shadow_for_path_jump(false, true, 35, Some(1), || panic!("不可用时不应消费 RNG")));
    assert!(!pick_shadow_for_path_jump(true, true, 0, Some(1), || panic!("shadow_pct=0 不应消费 RNG")));
    assert!(pick_shadow_for_path_jump(true, false, 35, Some(0), || panic!("无 path_move 不应消费 RNG")));

    // 2. 探底期内（dispatch 0 和 1）双算子均可用时，不消费 RNG，严格奇偶交替：0 -> path_jump，1 -> shadow。
    assert!(!pick_shadow_for_path_jump(true, true, 35, Some(0), || panic!("探底期不应消费 RNG")));
    assert!(pick_shadow_for_path_jump(true, true, 35, Some(1), || panic!("探底期不应消费 RNG")));

    // 3. 探底完成后（dispatch >= MIN_PROBE_COUNT=2）恢复按 shadow_pct 判定。
    assert!(pick_shadow_for_path_jump(true, true, 35, Some(2), || 34));
    assert!(!pick_shadow_for_path_jump(true, true, 35, Some(2), || 35));
    assert!(pick_shadow_for_path_jump(true, true, 35, None, || 10));
    assert!(!pick_shadow_for_path_jump(true, true, 35, None, || 80));
}

#[test]
fn classify_until_stop_and_solve_jump_target_defer_nonfatal_smt_errors() {
    use isla_lib::error::{Z3QueryFailure, Z3Timeout};
    let loc = SourceLoc::unknown();
    let failure = || Z3QueryFailure {
        reason: "rlimit".into(),
        source_loc: loc,
        purpose: "test",
        wall: Duration::ZERO,
        limit: None,
    };
    for err in [
        ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
        ExecError::Smt(SmtError::DeferredQuery { source_loc: loc, purpose: "interruptible_timeout" }),
        ExecError::Unproven(SmtError::Z3ResourceExhausted(failure())),
        ExecError::Smt(SmtError::Z3ResourceExhausted(failure())),
        ExecError::Smt(SmtError::Z3Timeout(Z3Timeout::Native(failure()))),
        ExecError::Smt(SmtError::Z3Unknown(failure())),
    ] {
        assert!(matches!(classify_until_stop::<()>(Err(err), "test"), ClassifyStep::Deferred(_)));
    }
    assert!(matches!(classify_until_stop::<()>(Err(ExecError::ProgramStopped), "test"), ClassifyStep::Stopped));

    let now = Instant::now();
    let jump_outcome: Attempt<bool, ()> = solve_jump_target(now + Duration::from_secs(60), now, || {
        Err(ExecError::Unproven(SmtError::DeferredQuery { source_loc: loc, purpose: "guard_retry_budget" }))
    });
    assert!(matches!(jump_outcome, Attempt::Deferred));
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 前向链配额跨类沿order_slice精确选中合格父类且只记账实际派发父类() {
    let mut classes = Vec::with_capacity(10);
    let mut entries = Vec::with_capacity(10);
    for idx in 0..10usize {
        classes.push(ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: format!("C{idx}"),
            path_signature: idx as u64 + 1,
            guard_vector: "0".into(),
        });
        let mut sample = super::super::tests::example_sample();
        sample.sample_id = 100 + idx as u64;
        let mut entry = CorpusEntry::new(sample, format!("in:{idx}"), "initial", ShadowSlots::ChainedOnly, true);
        entry.chain_available = true;
        // 前 9 个类（0..9）仅支持倒接、不可前向延伸；仅最后一个类（9）支持前向延伸。
        entry.forward_chain_available = idx == 9;
        entries.push(vec![entry]);
    }

    let mut state = Schedule::new(entries, FeedbackState::new(&FeedbackSelection::None), true, Instant::now());
    state.classes = classes;
    state.shadow_enabled = true;
    state.chain_limit = 6;
    state.prepend_enabled = true;
    // 严格把 9 个不可前向类排在 order_slice() 前面，唯一可前向类（9）排在末尾。
    state.weighted.as_mut().unwrap().set_scores((0..10).map(|i| (10 - i) as f64).collect());
    assert_eq!(state.weighted.as_ref().unwrap().order_slice(), &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);

    // 1. 配额归属前向（prefix_chain_percent = 0）时，从队首不可前向类 0 发起调度，
    //    必须沿 order_slice() 跨类精确选中类 9，且仅更新实际派发父类 9 的 selections / scheduled / in_flight。
    state.prefix_chain_percent = 0;
    let mut rng = random_stream(0, "cross-class-forward", 0);
    let (scheduled, dispatched_parent, mutation) = state
        .schedule_shadow(
            0,
            0,
            1,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .expect("跨类前向链配额必须命中唯一可前向延伸类 9");
    assert_eq!(dispatched_parent, Some(9));
    assert_eq!(mutation, None);
    match scheduled {
        Scheduled::Shadow { job, slots, prepend, parent_entry, identity, .. } => {
            assert!(matches!(slots, ShadowAttempt::Chained));
            assert!(!prepend);
            assert_eq!(parent_entry, (9, 0));
            assert_eq!(identity.clause_id, "C9");
            assert_eq!(job.parent.sample_id, 109);
        }
        _ => panic!("必须调度 Scheduled::Shadow"),
    }
    let actual = dispatched_parent.unwrap();
    state.weighted.as_mut().unwrap().scheduled(actual);
    state.rounds.in_flight[actual] += 1;

    for c in 0..9usize {
        assert_eq!(state.entries[c][0].selections, 0);
        assert_eq!(state.weighted.as_ref().unwrap().count(c), 0);
        assert_eq!(state.rounds.in_flight[c], 0);
    }
    assert_eq!(state.entries[9][0].selections, 1);
    assert_eq!(state.weighted.as_ref().unwrap().count(9), 1);
    assert_eq!(state.rounds.in_flight[9], 1);

    // 2. 显式 100% 倒接（prefix_chain_percent = 100）严格保留原语义：仍在类 0 派发倒接，不跨类抢占类 9。
    state.prefix_chain_percent = 100;
    let (scheduled, dispatched_parent, _) = state
        .schedule_shadow(
            0,
            0,
            2,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .expect("prefix_chain_percent=100 必须直接在类 0 派发倒接");
    assert_eq!(dispatched_parent, Some(0));
    match scheduled {
        Scheduled::Shadow { slots, prepend, parent_entry, .. } => {
            assert!(matches!(slots, ShadowAttempt::Chained));
            assert!(prepend);
            assert_eq!(parent_entry, (0, 0));
        }
        _ => panic!("必须调度倒接 Scheduled::Shadow"),
    }
    assert_eq!(state.entries[0][0].selections, 1);
    assert_eq!(state.entries[9][0].selections, 1);
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 倒接确定性失败耗尽不污染同一条目的前向链调度资格() {
    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zADDI".into(),
        path_signature: 42,
        guard_vector: "0".into(),
    };
    let mut entry = CorpusEntry::new(
        super::super::tests::example_sample(),
        "both".into(),
        "initial",
        ShadowSlots::ChainedOnly,
        true,
    );
    entry.chain_available = true;
    entry.forward_chain_available = true;

    let mut state =
        Schedule::new(vec![vec![entry]], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
    state.classes = vec![class];
    state.shadow_enabled = true;
    state.chain_limit = 6;
    state.prepend_enabled = true;
    state.prefix_chain_percent = 100;

    // 倒接方向累计确定性失败达到耗尽上限：绝不能耗尽同一条目的前向链资格。
    for _ in 0..SHADOW_EXHAUST_LIMIT {
        *state.entries[0][0].failures(ShadowAttempt::Chained, true) += 1;
    }
    assert!(!state.entries[0][0].prepend_chain_eligible());
    assert!(state.entries[0][0].forward_chain_eligible());
    assert_eq!(state.entry_shadow_choices(&state.entries[0][0]), (false, true));
    assert!(state.shadow_eligible(0, 0, true));

    // 即使 prefix_chain_percent=100，因倒接已耗尽，同一条目仍必须正常调度前向链。
    let mut rng = random_stream(0, "prepend-exhaust-forward-alive", 0);
    let (scheduled, dispatched_parent, _) = state
        .schedule_shadow(
            0,
            0,
            1,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .expect("倒接耗尽后前向链方向仍必须可调度");
    assert_eq!(dispatched_parent, Some(0));
    match scheduled {
        Scheduled::Shadow { slots, prepend, parent_entry, .. } => {
            assert!(matches!(slots, ShadowAttempt::Chained));
            assert!(!prepend);
            assert_eq!(parent_entry, (0, 0));
        }
        _ => panic!("必须调度前向链 Scheduled::Shadow"),
    }

    // 前向链失败只增加 forward_chain_failures，前向链成功只清除 forward_chain_failures，不污染 prepend_chain_failures。
    *state.entries[0][0].failures(ShadowAttempt::Chained, false) += 3;
    assert_eq!(state.entries[0][0].forward_chain_failures, 3);
    assert_eq!(state.entries[0][0].prepend_chain_failures, SHADOW_EXHAUST_LIMIT);
    *state.entries[0][0].failures(ShadowAttempt::Chained, false) = 0;
    assert_eq!(state.entries[0][0].forward_chain_failures, 0);
    assert_eq!(state.entries[0][0].prepend_chain_failures, SHADOW_EXHAUST_LIMIT);
}

#[cfg(feature = "fuzz-shadow")]
#[test]
fn 紧凑探底overdue类不被跨类前向劫持且flush_slots死阴影优先保留原生份额() {
    let classes = vec![
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "COLD_TRAP".into(),
            path_signature: 1,
            guard_vector: "0".into(),
        },
        ClassIdentity {
            scenario_config_id: "s".into(),
            clause_id: "HOT_RETIRE".into(),
            path_signature: 2,
            guard_vector: "0".into(),
        },
    ];
    let mut cold = CorpusEntry::new(
        super::super::tests::example_sample(),
        "cold".into(),
        "initial",
        ShadowSlots::ChainedOnly,
        true,
    );
    cold.chain_available = true;
    cold.forward_chain_available = false;

    let mut hot = CorpusEntry::new(
        super::super::tests::example_sample(),
        "hot".into(),
        "initial",
        ShadowSlots::ChainedOnly,
        true,
    );
    hot.chain_available = true;
    hot.forward_chain_available = true;

    let mut state =
        Schedule::new(vec![vec![cold], vec![hot]], FeedbackState::new(&FeedbackSelection::None), true, Instant::now());
    state.classes = classes;
    state.shadow_enabled = true;
    state.dead_enabled = true;
    state.chain_limit = 6;
    state.prepend_enabled = true;
    state.prefix_chain_percent = 0;

    // 1. 推动类 1 连续调度直至类 0 进入紧凑探底保底窗口（counts=0 < MIN_PROBE_COUNT && is_overdue）。
    let win = state.weighted.as_ref().unwrap().initial_overdue_window();
    for _ in 0..win {
        state.weighted.as_mut().unwrap().scheduled(1);
    }
    assert!(state.weighted.as_ref().unwrap().in_compact_probe_overdue(0));
    assert_eq!(state.weighted.as_ref().unwrap().order_slice()[0], 0);

    // 队首类 0 正处于紧凑探底 overdue 窗口时，绝不得被跨类劫持到类 1（返回 None 留给类 0 原地完成探底）。
    let mut rng = random_stream(0, "compact-probe-guard", 0);
    assert!(state
        .schedule_shadow(
            0,
            0,
            1,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .is_none());
    assert_eq!(state.entries[1][0].selections, 0);

    // 2. 类 0 离开紧凑探底 overdue 后，若具备 FlushSlots，Chained->!want_prepend 优先走本类 Dead 阴影，
    //    保留 FlushSlots 原生死阴影份额而非被类 1 跨类抢占。
    state.weighted.as_mut().unwrap().scheduled(0);
    assert!(!state.weighted.as_ref().unwrap().in_compact_probe_overdue(0));
    state.entries[0][0].slots =
        ShadowSlots::FlushSlots(FlushSlots { fallthrough: true, untaken_target: false, is_sync_trap: true });
    let (scheduled, dispatched_parent, _) = state
        .schedule_shadow(
            0,
            0,
            2,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .expect("带 FlushSlots 的类 0 必须保留本类 Dead 阴影份额");
    assert_eq!(dispatched_parent, Some(0));
    match scheduled {
        Scheduled::Shadow { slots, prepend, parent_entry, .. } => {
            assert!(matches!(slots, ShadowAttempt::Dead(_)));
            assert!(!prepend);
            assert_eq!(parent_entry, (0, 0));
        }
        _ => panic!("必须优先调度本类 Dead 阴影"),
    }
    assert_eq!(state.entries[0][0].selections, 1);
    assert_eq!(state.entries[1][0].selections, 0);
}

#[test]
fn forward_chain_probed_forces_first_chained_to_forward_unless_prefix_locked_100() {
    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "zLOAD".into(),
        path_signature: 1,
        guard_vector: "1".into(),
    };
    let make_state = |prefix_chain_percent: u64| {
        let mut entry = CorpusEntry::new(
            super::super::tests::example_sample(),
            "0".into(),
            "initial",
            ShadowSlots::ChainedOnly,
            true,
        );
        entry.chain_available = true;
        entry.forward_chain_available = true;
        let mut state =
            Schedule::new(vec![vec![entry]], FeedbackState::new(&FeedbackSelection::None), false, Instant::now());
        state.classes = vec![class.clone()];
        state.shadow_enabled = true;
        state.chain_limit = 4;
        state.prepend_enabled = true;
        state.prefix_chain_percent = prefix_chain_percent;
        state
    };

    // 1. prefix_chain_percent = 99（未显式锁死 100）：即便极高倒接占比，首次 Chained 必走前向链并置 forward_chain_probed=true。
    let mut state = make_state(99);
    let mut rng = random_stream(0, "forward_probe", 0);
    assert!(!state.entries[0][0].forward_chain_probed);
    let (first, _, _) = state
        .schedule_shadow(
            0,
            0,
            0,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .unwrap();
    match first {
        Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend, .. } => assert!(!prepend),
        _ => panic!("首次 Chained 必须走前向链"),
    }
    assert!(state.entries[0][0].forward_chain_probed);

    // 后续 Chained 恢复正常概率路由（99% 下命中倒接）。
    let (second, _, _) = state
        .schedule_shadow(
            0,
            0,
            1,
            &mut rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .unwrap();
    match second {
        Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend, .. } => assert!(prepend),
        _ => panic!("后续 Chained 应恢复概率路由命中倒接"),
    }

    // 2. prefix_chain_percent = 100（显式锁死倒接）：严格尊重开关，首轮仍走倒接且不置位 forward_chain_probed。
    let mut locked = make_state(100);
    let mut locked_rng = random_stream(0, "forward_probe", 0);
    let (locked_first, _, _) = locked
        .schedule_shadow(
            0,
            0,
            0,
            &mut locked_rng,
            false,
            false,
            &[],
            #[cfg(feature = "fuzz-mab")]
            None,
        )
        .unwrap();
    match locked_first {
        Scheduled::Shadow { slots: ShadowAttempt::Chained, prepend, .. } => assert!(prepend),
        _ => panic!("prefix_chain_percent == 100 时必须走倒接"),
    }
    assert!(!locked.entries[0][0].forward_chain_probed);
}

#[test]
fn rank_parent_candidates_unprobed_prefers_rare_path_over_fifo() {
    let make_entry = |id: usize, sig: u64| {
        let mut sample = super::super::tests::example_sample();
        sample.sample_id = id as u64;
        sample.path_signature = sig;
        CorpusEntry::new(sample, format!("entry:{id}"), "novel", ShadowSlots::ChainedOnly, true)
    };

    // 前 5 条来自同一高频 path_signature=100，第 6 条（索引 5）来自新稀有 path_signature=200，均 selections == 0。
    let entries = vec![
        make_entry(0, 100),
        make_entry(1, 100),
        make_entry(2, 100),
        make_entry(3, 100),
        make_entry(4, 100),
        make_entry(5, 200),
    ];
    let class = ClassIdentity {
        scenario_config_id: "s".into(),
        clause_id: "STORE".into(),
        path_signature: 100,
        guard_vector: "0".into(),
    };
    let mut state = Schedule::new(vec![entries], FeedbackState::new(&FeedbackSelection::All), false, Instant::now());
    state.classes = vec![class];

    let all: Vec<usize> = (0..6).collect();
    // 1. 非 plain_cost 下，未探条目按 path_count 更稀缺优先选中索引 5，而非盲目 FIFO 选索引 0。
    assert_eq!(state.rank_parent_candidates(0, all.clone(), false, false), Some(5));
    assert_eq!(state.rank_parent_candidates(0, all.clone(), false, true), Some(5));

    // 2. plain_cost（feedback_none=true 且非 dag_guided_sched）保持原有确定性 FIFO 行为，选索引 0。
    assert_eq!(state.rank_parent_candidates(0, all.clone(), true, false), Some(0));
    assert_eq!(state.rank_parent_candidates(0, all.clone(), true, true), Some(0));

    // 3. 若索引 5 已被选中 1 次，剩余未探条目（索引 0..5）仍严格优先于已探条目（索引 5）。
    state.entries[0][5].selections = 1;
    assert_eq!(state.rank_parent_candidates(0, all.clone(), false, false), Some(0));

    // 4. 再加入一条同属于 path_signature=200 的未探条目（索引 6）：
    //    此时 sig=100（path_selections=0, path_count=5）与 sig=200（path_selections=1, path_count=2）均有未探条目，
    //    path_selections_in_class 最小（0 < 1）优先选中 sig=100 的首个未探条目（索引 0）；
    //    若将 sig=100 的条目 0 也设为 selections=2，则 sig=200（path_selections=1 < 2）的未探条目（索引 6）胜出。
    state.entries[0].push(make_entry(6, 200));
    let all7: Vec<usize> = (0..7).collect();
    assert_eq!(state.rank_parent_candidates(0, all7.clone(), false, false), Some(0));
    state.entries[0][0].selections = 2;
    assert_eq!(state.rank_parent_candidates(0, all7, false, false), Some(6));
}
