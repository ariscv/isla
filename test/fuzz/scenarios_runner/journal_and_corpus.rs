use super::{bv_json, make_abstract_sample, unique_temp_dir};
use super::super::{CheckRow, ScenarioReport};
use isla::isarch::fuzz::{
    input_key_on_path, next_sample_id, recorded_max_sample_id, recover_history, Directory, FeedbackRecord, Journal,
    PointTable,
};
use isla_lib::executor::samples::{MemoryCell, ShadowSpec};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Debug, Deserialize)]
pub struct CompactJournalScenario {
    pub name: String,
    pub description: String,
    pub baseline_points: BTreeMap<String, u64>,
    pub delta_points: BTreeMap<String, u64>,
    pub unchanged_points: BTreeMap<String, u64>,
}

pub fn run_compact_journal(spec: &CompactJournalScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<26} | {:<44}", "phase", "detail"));
    trace.push(format!("{:-<26}-+-{:-<44}", "", ""));

    let mut checks = Vec::new();
    let dir = unique_temp_dir("journal");

    // 1. PointTable baseline + sparse point_set / point_drop lossless round-trip
    let mut encoder = PointTable::default();
    let mut rec1 = FeedbackRecord::default();
    let d1 = encoder.encode(&mut rec1, &spec.baseline_points);
    let mut rec2 = FeedbackRecord::default();
    let d2 = encoder.encode(&mut rec2, &spec.delta_points);
    let mut rec3 = FeedbackRecord::default();
    let d3 = encoder.encode(&mut rec3, &spec.unchanged_points);

    let sparse_ok = !rec1.point_baseline.is_empty()
        && rec1.point_set.is_none()
        && rec2.point_baseline.is_empty()
        && rec2.point_set.as_ref().is_some_and(|v| !v.is_empty())
        && !rec2.point_drop.is_empty()
        && rec3.point_set.as_ref().is_some_and(|v| v.is_empty())
        && rec3.point_drop.is_empty();

    let mut dict_bytes = Vec::new();
    dict_bytes.extend_from_slice(&d1);
    dict_bytes.extend_from_slice(&d2);
    dict_bytes.extend_from_slice(&d3);
    std::fs::write(dir.join("coverage-points.dict.jsonl"), &dict_bytes).unwrap();

    let mut decoder = PointTable::load(&dir);
    let dec1 = decoder.decode(&mut rec1).unwrap();
    let dec2 = decoder.decode(&mut rec2).unwrap();
    let dec3 = decoder.decode(&mut rec3).unwrap();
    let lossless = !simulate_broken
        && dec1 == spec.baseline_points
        && dec2 == spec.delta_points
        && dec3 == spec.unchanged_points;
    trace.push(format!("point_table_sparse         | sparse={sparse_ok}, lossless={lossless}"));
    checks.push(CheckRow {
        rule: "point_table_sparse_lossless_roundtrip".into(),
        expected: "sparse=true, lossless=true".into(),
        actual: format!("sparse={sparse_ok}, lossless={lossless}"),
        passed: sparse_ok && lossless,
    });

    // 2. Journal commits + crash recovery (uncommitted stream tail + truncated journal tail)
    let jdir = unique_temp_dir("journal-crash");
    std::fs::write(jdir.join("corpus.jsonl"), b"").unwrap();
    {
        let mut journal = Journal::open(&jdir, true);
        journal.checkpoint(&jdir);

        let mut r1 = FeedbackRecord::default();
        r1.sample_id = Some(1);
        let rows1 = BTreeMap::from([
            ("ledger.jsonl", json!({"sample_id": 1, "status": "ok"})),
            ("corpus.jsonl", json!({"sample_id": 1, "clause_id": "op_a"})),
        ]);
        journal.commit(r1, Some(&spec.baseline_points), &rows1);
        journal.sync();
    }
    let journal_after_1 = std::fs::read_to_string(jdir.join("feedback-state.jsonl")).unwrap();
    let corpus_after_1 = std::fs::read_to_string(jdir.join("corpus.jsonl")).unwrap();
    let ledger_after_1 = std::fs::read_to_string(jdir.join("ledger.jsonl")).unwrap();

    {
        let mut journal = Journal::open(&jdir, true);
        let mut r2 = FeedbackRecord::default();
        r2.sample_id = Some(2);
        let rows2 = BTreeMap::from([
            ("ledger.jsonl", json!({"sample_id": 2, "status": "ok"})),
            ("corpus.jsonl", json!({"sample_id": 2, "clause_id": "op_b"})),
        ]);
        journal.commit(r2, Some(&spec.delta_points), &rows2);
        journal.sync();
    }
    let journal_after_2 = std::fs::read_to_string(jdir.join("feedback-state.jsonl")).unwrap();
    let corpus_after_2 = std::fs::read_to_string(jdir.join("corpus.jsonl")).unwrap();

    // Simulate crash: drop trailing newline of commit 2 in journal + append uncommitted line to corpus
    std::fs::write(jdir.join("feedback-state.jsonl"), journal_after_2.trim_end_matches('\n')).unwrap();
    std::fs::write(jdir.join("corpus.jsonl"), format!("{corpus_after_2}{{\"uncommitted\":true}}\n")).unwrap();

    if !simulate_broken {
        recover_history(&jdir);
        // Second call must be idempotent
        recover_history(&jdir);
    }

    let j_rec = std::fs::read_to_string(jdir.join("feedback-state.jsonl")).unwrap();
    let c_rec = std::fs::read_to_string(jdir.join("corpus.jsonl")).unwrap();
    let l_rec = std::fs::read_to_string(jdir.join("ledger.jsonl")).unwrap();
    let recovered_exact = j_rec == journal_after_1 && c_rec == corpus_after_1 && l_rec == ledger_after_1;
    trace.push(format!(
        "crash_recovery             | exact_boundary={recovered_exact} (corpus_len={} vs exp={})",
        c_rec.len(),
        corpus_after_1.len()
    ));
    checks.push(CheckRow {
        rule: "crash_recovery_truncates_to_last_commit".into(),
        expected: "exact match to commit #1".into(),
        actual: format!("exact={recovered_exact}"),
        passed: recovered_exact,
    });

    // 3. Tamper detection: mutating committed stream bytes must fail-fast
    let tampered = ledger_after_1.replace("\"ok\"", "\"XX\"");
    std::fs::write(jdir.join("ledger.jsonl"), &tampered).unwrap();
    let tamper_rejected = if simulate_broken {
        false
    } else {
        std::panic::catch_unwind(|| recover_history(&jdir)).is_err()
            && std::fs::read_to_string(jdir.join("ledger.jsonl")).unwrap() == tampered
    };
    trace.push(format!("tamper_fail_fast           | rejected={tamper_rejected}"));
    checks.push(CheckRow {
        rule: "tamper_committed_stream_fails_fast".into(),
        expected: "panic & file untouched".into(),
        actual: format!("rejected={tamper_rejected}"),
        passed: tamper_rejected,
    });

    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&jdir);

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}

#[derive(Debug, Deserialize)]
pub struct CorpusDedupScenario {
    pub name: String,
    pub description: String,
    pub scenario_id: String,
    pub clause: String,
    pub path_sig: u64,
    pub sparse_source_class_ids: Vec<usize>,
    pub disk_corpus_max_id: u64,
    pub disk_ledger_max_id: u64,
    pub disk_difftest_max_id: u64,
    pub narrow_in_memory_max_id: u64,
}

fn judged_row_for(sample: &isla_lib::executor::samples::Sample, guard_vector: &str) -> Option<Value> {
    Some(json!({
        "clause_id": sample.clause_id,
        "path_signature": sample.path_signature,
        "guard_vector": guard_vector,
        "guard_unique": true,
        "post_unique": true,
        "sample": serde_json::to_value(sample).unwrap(),
    }))
}

pub fn run_corpus_dedup(spec: &CorpusDedupScenario, simulate_broken: bool) -> ScenarioReport {
    let mut trace = Vec::new();
    trace.push(format!("Description: {}", spec.description));
    trace.push(format!("{:<26} | {:<44}", "phase", "detail"));
    trace.push(format!("{:-<26}-+-{:-<44}", "", ""));

    let mut checks = Vec::new();

    // 1. input_key_on_path invariance & sensitivity
    let mut s0 = make_abstract_sample(&spec.clause, spec.path_sig, 1, Some(0));
    s0.pre_registers.insert("r0".into(), json!({"struct": {"a": bv_json(1, 8), "b": bv_json(2, 8)}}));
    s0.pre_memory.push(MemoryCell { address: 0x100, bytes: 1, value: Some(0xaa) });
    s0.post_registers.insert("r1".into(), bv_json(3, 8));

    let mut s_meta = s0.clone();
    s_meta.sample_id = 99;
    s_meta.class_id = Some(7);
    s_meta.post_registers.insert("r1".into(), bv_json(99, 8));
    s_meta.post_memory.push(MemoryCell { address: 0x200, bytes: 1, value: Some(0xbb) });
    // Different JSON object key insertion order
    let mut map = serde_json::Map::new();
    map.insert("b".into(), bv_json(2, 8));
    map.insert("a".into(), bv_json(1, 8));
    s_meta.pre_registers.insert("r0".into(), Value::Object(serde_json::Map::from_iter([("struct".into(), Value::Object(map))])));

    let mut s_pre_reg = s0.clone();
    s_pre_reg.pre_registers.insert("r0".into(), json!({"struct": {"a": bv_json(9, 8), "b": bv_json(2, 8)}}));
    let mut s_pre_mem = s0.clone();
    s_pre_mem.pre_memory[0].value = Some(0x55);
    let mut s_shadow = s0.clone();
    s_shadow.shadow = Some(ShadowSpec { fallthrough: vec![vec![1, 2, 3, 4]], ..Default::default() });

    let k0 = input_key_on_path(&s0, spec.path_sig);
    let k_meta = if simulate_broken { k0 ^ 1 } else { input_key_on_path(&s_meta, spec.path_sig) };
    let k_pre_reg = input_key_on_path(&s_pre_reg, spec.path_sig);
    let k_pre_mem = input_key_on_path(&s_pre_mem, spec.path_sig);
    let k_shadow = input_key_on_path(&s_shadow, spec.path_sig);

    let key_inv_ok = k0 == k_meta;
    let key_sens_ok = k0 != k_pre_reg && k0 != k_pre_mem && k0 != k_shadow;
    trace.push(format!("input_key_on_path          | inv_meta={key_inv_ok}, sens_pre_shadow={key_sens_ok}"));
    checks.push(CheckRow {
        rule: "input_key_invariant_to_metadata".into(),
        expected: "k0 == k_meta".into(),
        actual: format!("equal={key_inv_ok}"),
        passed: key_inv_ok,
    });
    checks.push(CheckRow {
        rule: "input_key_sensitive_to_pre_and_shadow".into(),
        expected: "all 3 differ from k0".into(),
        actual: format!("differ={key_sens_ok}"),
        passed: key_sens_ok,
    });

    // 2. Directory::reconfirm subset class_id compaction & drift rejection
    let dir = unique_temp_dir("reconfirm");
    let c0 = make_abstract_sample(&spec.clause, spec.path_sig, 10, Some(spec.sparse_source_class_ids[0]));
    let c1 = make_abstract_sample(&spec.clause, spec.path_sig, 11, Some(spec.sparse_source_class_ids[1]));
    let judged = vec![judged_row_for(&c0, "01"), judged_row_for(&c1, "10")];
    let directory = Directory::reconfirm(&spec.scenario_id, &[c0.clone(), c1.clone()], &judged, &dir, None).unwrap();
    let local_ids = if simulate_broken {
        spec.sparse_source_class_ids.clone()
    } else {
        vec![directory.local_class_id(10), directory.local_class_id(11)]
    };
    let compacted_ok = local_ids == vec![0, 1];
    trace.push(format!("reconfirm_compaction       | src={:?} -> local={:?}", spec.sparse_source_class_ids, local_ids));
    checks.push(CheckRow {
        rule: "reconfirm_compacts_subset_class_ids".into(),
        expected: "[0, 1]".into(),
        actual: format!("{local_ids:?}"),
        passed: compacted_ok,
    });

    // Drift rejection: post_registers altered in judged row
    let mut drifted = c0.clone();
    drifted.post_registers.insert("r1".into(), bv_json(7, 8));
    let drift_err = Directory::reconfirm(&spec.scenario_id, &[c0.clone()], &[judged_row_for(&drifted, "01")], &dir, None).is_err();
    // Duplicate source_class_id with different guard vectors
    let mut dup_src = c1.clone();
    dup_src.class_id = c0.class_id;
    let dup_err = Directory::reconfirm(&spec.scenario_id, &[c0.clone(), dup_src], &judged, &dir, None).is_err();
    checks.push(CheckRow {
        rule: "reconfirm_rejects_drift_and_dup_class".into(),
        expected: "drift_err=true, dup_err=true".into(),
        actual: format!("drift_err={drift_err}, dup_err={dup_err}"),
        passed: drift_err && dup_err,
    });

    // 3. Narrow-scope in-place resume never reuses disk sample_id
    let rdir = unique_temp_dir("resume-ids");
    let diff_dir = rdir.join("difftest");
    std::fs::create_dir_all(&diff_dir).unwrap();
    std::fs::write(rdir.join("corpus.jsonl"), format!("{{\"sample_id\":{}}}\n", spec.disk_corpus_max_id)).unwrap();
    std::fs::write(rdir.join("ledger.jsonl"), format!("{{\"sample_id\":{}}}\n", spec.disk_ledger_max_id)).unwrap();
    std::fs::write(diff_dir.join(format!("input-{}", spec.disk_difftest_max_id)), b"").unwrap();

    let rec_max = recorded_max_sample_id(&rdir, &diff_dir);
    let narrow_corpus = vec![make_abstract_sample(&spec.clause, spec.path_sig, spec.narrow_in_memory_max_id, Some(0))];
    let next_id = if simulate_broken {
        spec.narrow_in_memory_max_id + 1
    } else {
        next_sample_id(&rdir, &diff_dir, &narrow_corpus, None)
    };
    let expected_max = spec.disk_corpus_max_id.max(spec.disk_ledger_max_id).max(spec.disk_difftest_max_id);
    trace.push(format!("resume_sample_id           | disk_max={rec_max:?}, next_id={next_id} (exp={})", expected_max + 1));
    checks.push(CheckRow {
        rule: "narrow_scope_resume_never_reuses_disk_id".into(),
        expected: format!("disk_max=Some({expected_max}), next={}", expected_max + 1),
        actual: format!("disk_max={rec_max:?}, next={next_id}"),
        passed: rec_max == Some(expected_max) && next_id == expected_max + 1,
    });

    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&rdir);

    ScenarioReport {
        name: spec.name.clone(),
        mode: if simulate_broken { "simulate-broken" } else { "production" },
        trace_lines: trace,
        checks,
    }
}
