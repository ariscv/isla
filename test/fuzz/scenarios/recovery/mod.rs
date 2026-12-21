//! 领域 4：窄范围续跑编号唯一最大值与完整日志恢复语义（P1-5 + P1-6）。
//! - P1-5：磁盘 corpus=42 为**唯一最大值**（内存过滤后仅剩 0，ledger/difftest 均 < 42），
//!         通过真实续跑入口验证下一个真实写入编号精确为 `43`（随后 `44`），跨目录导入精确过滤 `corpus-added.jsonl`；
//! - P1-6：通过真实 `Session::new` + `fuzz::run` 续跑入口验证 `PointTable` 字典加载回放、崩溃尾部截断恢复、
//!         恢复后继续追加、二次恢复、反馈状态一致，以及真实篡改已提交日志被明确完整性错误拒绝且全部文件零修改。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{
        build_replayable_path_from_seed, build_symbolic_path, make_replayable_riscv_seed, make_shared_state,
        make_symbolic_seed,
    },
    observations::{write_jsonl, CampaignArtifacts},
    registry::ScenarioResult,
};
use isla::isarch::fuzz::{
    platform::runners::ExecutionResult, FeedbackMode, Selection, Session, TargetScope,
};
use isla_lib::executor::samples::Terminal;
use serde_json::json;
use std::{
    collections::BTreeMap,
    fs::OpenOptions,
    io::Write,
    path::Path,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

/// P1-5：窄范围原地续跑与跨目录导入，确保磁盘 corpus=42 作为唯一最大值时，下一个编号严格等于 43。
pub fn test_narrow_scope_resume_unique_disk_max_sample_id() {
    let tmp = TempDirGuard::new("recovery-narrow-scope-id");
    let source_dir = tmp.child("source");
    let import_dir = tmp.child("import");
    std::fs::create_dir_all(&source_dir).unwrap();

    let (shared, _syms) = make_shared_state();
    let paths_for = || {
        vec![
            build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 1),
            build_symbolic_path("zMUL", 20, 2, Terminal::Normal, 1),
        ]
    };

    // 构造源目录：磁盘 corpus.jsonl 含 0 (zLOAD) 与 42 (zMUL)，而 ledger 仅到 10，difftest 仅到 15。
    // 磁盘 corpus=42 是全目录**唯一最大值**！
    let s_load = make_symbolic_seed(0, "zLOAD", 10, 1, 1, 0, 1);
    let s_mul = make_symbolic_seed(42, "zMUL", 20, 2, 1, 0, 2);
    write_jsonl(&source_dir.join("corpus.jsonl"), &[s_load, s_mul]);
    write_jsonl(
        &source_dir.join("corpus-added.jsonl"),
        &[
            json!({"sample_id": 0, "origin": "novel", "input_id": "novel:0"}),
            json!({"sample_id": 42, "origin": "novel", "input_id": "novel:42"}),
        ],
    );
    std::fs::create_dir_all(source_dir.join("difftest/input-000015")).unwrap();

    let mut result = ScenarioResult::new("narrow_scope_resume_unique_disk_max_sample_id");

    // 1. 跨目录导入（target_scope = LOAD，内存中过滤后仅剩 sample_id=0）：
    //    新目录 corpus-added.jsonl 仅保留 sample_id=0，且首个新生成样本编号必须精确为 43！
    {
        let mut options = default_campaign_options(
            import_dir.clone(),
            Some(source_dir.join("corpus.jsonl")),
            None,
        );
        options.target_scope = TargetScope::parse_raw(&["LOAD".into()]).unwrap();
        options.budget = Some(2);
        run_real_campaign(&options, paths_for(), &shared, 1).expect("跨目录窄范围导入必须成功");

        let imported = CampaignArtifacts::load(&import_dir);
        let added_ids: Vec<u64> = imported
            .corpus_added
            .iter()
            .map(|row| row["sample_id"].as_u64().unwrap())
            .collect();
        result.assert_eq("cross_dir_import::filtered_corpus_added_ids", &added_ids, &vec![0u64]);

        let new_mut_ids: Vec<u64> = imported
            .mutations
            .iter()
            .map(|row| row["sample_id"].as_u64().unwrap())
            .collect();
        result.assert_eq("cross_dir_import::new_sample_ids_start_at_43", &new_mut_ids, &vec![43u64, 44u64]);
    }

    // 2. 原地续跑（in-place resume + target_scope = LOAD）：
    //    磁盘仍含 sample_id=42，内存过滤后仅剩 sample_id=0，真实新写入编号必须精确从 43 起步！
    {
        let mut options = default_campaign_options(
            source_dir.clone(),
            Some(source_dir.join("corpus.jsonl")),
            None,
        );
        options.target_scope = TargetScope::parse_raw(&["LOAD".into()]).unwrap();
        options.budget = Some(2);
        run_real_campaign(&options, paths_for(), &shared, 1).expect("原地窄范围续跑必须成功");

        let resumed = CampaignArtifacts::load(&source_dir);
        let new_mut_ids: Vec<u64> = resumed
            .mutations
            .iter()
            .map(|row| row["sample_id"].as_u64().unwrap())
            .collect();
        result.assert_eq("in_place_resume::new_sample_ids_start_at_43", &new_mut_ids, &vec![43u64, 44u64]);
    }

    result.assert_all_passed();
}

fn snapshot_dir_files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut map = BTreeMap::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_file() {
            map.insert(entry.file_name().to_string_lossy().into_owned(), std::fs::read(&path).unwrap());
        }
    }
    map
}

/// P1-6：通过正常续跑入口 `Session::new` + `fuzz::run` 验证：
/// 1. 首次运行写入 PointTable 字典与覆盖点日志；
/// 2. 模拟崩溃尾部损坏（向 ledger / journal / dictionary 追加半截垃圾字节）后正常续跑；
/// 3. 验证 PointTable 字典已加载回放（旧覆盖点不再重复计新颖）、恢复后继续追加、二次恢复状态一致；
/// 4. 负向测试：篡改已提交 ledger 行后，`Session::new` 以明确完整性错误拒绝且全部文件字节级不变。
pub fn test_full_journal_recovery_resume_and_tamper_rejection() {
    let tmp = TempDirGuard::new("recovery-journal-full");
    let output = tmp.child("campaign");
    let initial_corpus = tmp.child("initial.jsonl");

    let (shared, syms) = make_shared_state();
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 60, 0x0000_b103);
    let (path0, seed0) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 60, 1, 1);
    write_jsonl(&initial_corpus, &[seed0]);

    let make_runner = |cov_points: BTreeMap<String, u64>| {
        let step = Arc::new(AtomicUsize::new(0));
        MockPlatformRunner::new(move |sample, case, req| {
            let _ = step.fetch_add(1, Ordering::SeqCst);
            let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
            res.parsed_coverage = Some(cov_points.clone());
            res
        })
    };

    let mut result = ScenarioResult::new("full_journal_recovery_resume_and_tamper_rejection");

    // 阶段 1：首次运行（产出 2 个覆盖点 pt_a, pt_b，建立 PointTable 字典与检查点）
    let cov_phase1 = BTreeMap::from([
        ("TOP.core.memBlock.lsq.pt_a".to_owned(), 1u64),
        ("TOP.core.memBlock.lsq.pt_b".to_owned(), 2u64),
    ]);
    {
        let platform = build_mock_platform(|_| {}, make_runner(cov_phase1.clone()));
        let mut options = default_campaign_options(
            output.clone(),
            Some(initial_corpus),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.budget = Some(2);
        run_real_campaign(&options, vec![path0], &shared, 1).expect("阶段 1 运行失败");
    }

    let after_phase1 = CampaignArtifacts::load(&output);
    result.assert_eq("phase1::ledger_len", &after_phase1.ledger.len(), &2usize);
    let dict_before = std::fs::read_to_string(output.join("coverage-points.dict.jsonl")).expect("应生成覆盖点字典");
    result.record(
        "phase1::point_table_populated",
        dict_before.contains("TOP.core.memBlock.lsq.pt_a") && dict_before.contains("TOP.core.memBlock.lsq.pt_b"),
        "dictionary contains pt_a and pt_b",
        dict_before,
    );

    // 阶段 2：向多个日志尾部追加未提交的半截崩溃垃圾字节，通过正常续跑入口恢复并追加 2 条新样本
    for tail_file in ["ledger.jsonl", "feedback-state.jsonl", "coverage-points.dict.jsonl"] {
        OpenOptions::new()
            .append(true)
            .open(output.join(tail_file))
            .unwrap()
            .write_all(b"{\"corrupted_tail\": ")
            .unwrap();
    }

    {
        // 续跑阶段第 1 条返回与阶段 1 完全相同的覆盖点（验证 PointTable 正确回放 -> 不应判新颖），
        // 第 2 条返回全新覆盖点 pt_c（验证恢复后可继续向字典与日志追加）。
        let seq = Arc::new(AtomicUsize::new(0));
        let seq_cb = Arc::clone(&seq);
        let cov_old = cov_phase1.clone();
        let platform = build_mock_platform(
            |_| {},
            MockPlatformRunner::new(move |sample, case, req| {
                let idx = seq_cb.fetch_add(1, Ordering::SeqCst);
                let mut res = ExecutionResult::new(req.submit_index, agreeing_observation(sample, case));
                let mut cov = cov_old.clone();
                if idx == 1 {
                    cov.insert("TOP.core.backend.rob.pt_c".to_owned(), 1);
                }
                res.parsed_coverage = Some(cov);
                res
            }),
        );
        let (path1, _) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 60, 1, 1);
        let mut options = default_campaign_options(
            output.clone(),
            Some(output.join("corpus.jsonl")),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.budget = Some(2);
        run_real_campaign(&options, vec![path1], &shared, 1).expect("崩溃尾截断后正常续跑必须成功");
    }

    let after_phase2 = CampaignArtifacts::load(&output);
    result.assert_eq("phase2::ledger_accumulated_to_4", &after_phase2.ledger.len(), &4usize);
    // 阶段 2 第 1 条（index 2）重复旧覆盖点 -> novel == false；第 2 条（index 3）新增 pt_c -> novel == true。
    result.assert_eq(
        "phase2::replayed_old_points_not_novel",
        &after_phase2.feedback_observations[2]["novel"].as_bool().unwrap(),
        &false,
    );
    result.assert_eq(
        "phase2::new_point_after_recovery_is_novel",
        &after_phase2.feedback_observations[3]["novel"].as_bool().unwrap(),
        &true,
    );

    // 阶段 3：二次恢复续跑 1 条，验证连续恢复与反馈状态完全一致。
    {
        let platform = build_mock_platform(|_| {}, make_runner(cov_phase1));
        let (path2, _) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 60, 1, 1);
        let mut options = default_campaign_options(
            output.clone(),
            Some(output.join("corpus.jsonl")),
            Some(Selection { platform, workers: 1 }),
        );
        options.feedback = "verilator_cov".parse().unwrap();
        options.feedback_mode = FeedbackMode::VectorUarch;
        options.budget = Some(1);
        run_real_campaign(&options, vec![path2], &shared, 1).expect("二次续跑必须成功");
    }
    let after_phase3 = CampaignArtifacts::load(&output);
    result.assert_eq("phase3::second_resume_ledger_len", &after_phase3.ledger.len(), &5usize);
    result.assert_eq(
        "phase3::second_resume_old_points_still_not_novel",
        &after_phase3.feedback_observations[4]["novel"].as_bool().unwrap(),
        &false,
    );

    // 阶段 4（真实负向测试）：篡改已提交 ledger.jsonl 中的一个字节 -> Session::new 必须以明确完整性错误拒绝，
    // 且整个输出目录所有文件保持字节级完全不变！
    let ledger_path = output.join("ledger.jsonl");
    let mut tampered = std::fs::read(&ledger_path).unwrap();
    tampered[0] = if tampered[0] == b'{' { b'[' } else { b'{' };
    std::fs::write(&ledger_path, &tampered).unwrap();

    let before_tamper_check = snapshot_dir_files(&output);
    let options_tampered = default_campaign_options(
        output.clone(),
        Some(output.join("corpus.jsonl")),
        None,
    );
    let panic_err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = Session::new(&options_tampered);
    }))
    .expect_err("已提交日志被篡改时必须拒绝恢复");
    let panic_msg = panic_err
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic_err.downcast_ref::<&str>().copied())
        .unwrap_or("");
    let is_integrity_err = panic_msg.contains("摘要")
        || panic_msg.contains("损坏")
        || panic_msg.contains("校验")
        || panic_msg.contains("不匹配")
        || panic_msg.contains("不符")
        || panic_msg.contains("行尾");
    result.record(
        "negative::tampered_committed_ledger_rejected_with_integrity_error",
        is_integrity_err,
        "explicit integrity error message (摘要/损坏/校验/不匹配)",
        panic_msg.to_owned(),
    );
    let after_tamper_check = snapshot_dir_files(&output);
    result.assert_eq(
        "negative::tamper_rejection_leaves_all_files_unchanged",
        &after_tamper_check,
        &before_tamper_check,
    );

    result.assert_all_passed();
}
