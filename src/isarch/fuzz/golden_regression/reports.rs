use super::read_json;
use crate::isarch::fuzz::{campaign::tests::write_golden_reports, difftest, tests::example_sample};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const DIFFERENT_ELF: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0001";

struct ReportDirectory(PathBuf);

impl Drop for ReportDirectory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn read_rows(path: &Path) -> Vec<Value> {
    fs::read_to_string(path).unwrap().lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

fn project(rows: &[Value], fields: &[&str]) -> Value {
    Value::Array(rows.iter().map(|row| fields.iter().map(|field| row[*field].clone()).collect()).collect())
}

fn mismatch(cause: u64, dut_cause: u64, rule: Option<&str>, category: &str, filtered: bool, elf: &str) -> Value {
    json!({"agree":false,"bucket":"dut!=ref","reason":"cause","phase":"execute",
        "isla_cause":cause,"dut_cause":dut_cause,"ref_cause":cause,"isla_consistent_side":"ref","elf_sha256":elf,
        "mismatch":{"category":category,"filtered":filtered,"known_rule":rule,
            "root_cause_key":{"isla_cause":cause,"dut_cause":dut_cause,"ref_cause":cause,"isla_consistent_side":"ref",
                "known_rule":rule,"leaf_level":0,"leaf_rsw60t59b_nonzero":false,"leaf_pa_region":"ram"}}})
}

#[test]
fn golden_difftest_oracle_and_reports_exact() {
    let path = std::env::temp_dir().join(format!("golden-difftest-report-{}", std::process::id()));
    fs::create_dir(&path).unwrap();
    let output = ReportDirectory(path);
    let path = &output.0;

    let agree = json!({"agree":true,"bucket":"agree","reason":null,"phase":"execute",
        "isla_cause":13,"dut_cause":13,"ref_cause":13,"isla_consistent_side":"both"});
    let mut known_filtered = mismatch(
        13,
        5,
        Some("xs_leaf_ppn_af_over_permission_pf"),
        "known_bug",
        true,
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0001",
    );
    known_filtered["mismatch"]["policy"] = json!("filter");
    known_filtered["mismatch"]["rule_id"] = json!("R-XS-001");
    let mut known_kept = known_filtered.clone();
    known_kept["mismatch"]["policy"] = json!("keep");
    known_kept["mismatch"]["filtered"] = json!(false);
    known_kept["elf_sha256"] = json!("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0002");
    let mut allowed = mismatch(
        4,
        5,
        Some(difftest::FAULT_PRIORITY_RULE),
        "allowed_mismatch",
        true,
        "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0001",
    );
    allowed["mismatch"]["rule_id"] = json!("R-DIFF-001");
    allowed["mismatch"]["classification"] = json!("suspected-fault-priority");
    let unknown = mismatch(13, 4, None, "unknown", false, DIFFERENT_ELF);
    let outside = difftest::failure_result(6, "outside-common-ram", "访存在共同 RAM 区域外".into());
    let timeout = difftest::failure_result(7, "timeout", "模拟执行超时".into());
    let mut observations = vec![agree, known_filtered, known_kept, allowed, unknown.clone(), unknown, outside, timeout];
    for row in &mut observations {
        row["dut_name"] = json!("XiangShan");
        row["ref_name"] = json!("NEMU");
    }
    let samples = observations
        .iter_mut()
        .enumerate()
        .map(|(index, raw)| {
            raw["sample_id"] = json!(index);
            let mut sample = example_sample();
            sample.sample_id = index as u64;
            sample.clause_id = "LOAD".into();
            let exception = if index == 3 { "E_Load_Addr_Align" } else { "E_Load_Page_Fault" };
            sample.result = json!({"ctor":"Memory_Exception","value":{"struct":{
            "tuple#%bv64_%union zExceptionType1":{"ctor":exception,"value":{"unit":true}}}}});
            sample
        })
        .collect();
    write_golden_reports(path, samples, observations);

    let rows = read_rows(&path.join("difftest-results.jsonl"));
    let mut buckets = BTreeMap::<&str, usize>::new();
    let mut classifications = BTreeMap::<&str, usize>::new();
    for row in &rows {
        *buckets.entry(row["bucket"].as_str().unwrap()).or_default() += 1;
        let classification = if row["agree"] == true { "agree" } else { row["classification"].as_str().unwrap() };
        *classifications.entry(classification).or_default() += 1;
    }
    assert_eq!(rows.len(), 8);
    assert_eq!(buckets, BTreeMap::from([("agree", 1), ("outside-common-ram", 1), ("timeout", 1), ("dut!=ref", 5)]));
    assert_eq!(
        classifications,
        BTreeMap::from([
            ("agree", 1),
            ("disagreement", 1),
            ("duplicate", 1),
            ("suspected-known", 2),
            ("suspected-fault-priority", 1),
            ("outside-common-ram", 1),
            ("infrastructure", 1),
        ])
    );
    assert_eq!(
        project(
            &rows,
            &["sample_id", "isla_consistent_side", "classification", "duplicate_of", "timed_out", "terminated"]
        ),
        json!([
            [0, "both", null, null, false, false],
            [1, "ref", "suspected-known", null, false, false],
            [2, "ref", "suspected-known", null, false, false],
            [3, "ref", "suspected-fault-priority", null, false, false],
            [4, "ref", "disagreement", null, false, false],
            [5, "ref", "duplicate", 4, false, false],
            [6, "unobserved", "outside-common-ram", null, false, false],
            [7, "unobserved", "infrastructure", null, true, true],
        ])
    );

    assert_eq!(
        project(&rows, &["dut_name", "ref_name"]),
        json!([
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"],
            ["XiangShan", "NEMU"]
        ]),
    );
    let findings = read_rows(&path.join("findings.jsonl"));
    assert_eq!(
        project(
            &findings,
            &[
                "sample_id",
                "rule_id",
                "filtered",
                "mismatch_category",
                "classification",
                "duplicate",
                "duplicate_of",
                "isla_cause",
                "dut_cause",
                "ref_cause",
                "infrastructure",
                "known_bug_policy",
            ]
        ),
        json!([
            [1, "R-XS-001", true, "known_bug", "suspected-known", false, null, 13, 5, 13, false, "filter"],
            [2, "R-XS-001", false, "known_bug", "suspected-known", false, null, 13, 5, 13, false, "keep"],
            [3, "R-DIFF-001", true, "allowed_mismatch", "suspected-fault-priority", false, null, 4, 5, 4, false, null],
            [4, null, false, "unknown", "disagreement", false, null, 13, 4, 13, false, null],
            [5, null, false, "unknown", "duplicate", true, 4, 13, 4, 13, false, null],
            [6, null, false, "unknown", "outside-common-ram", false, null, 13, null, null, true, null],
            [7, null, false, "unknown", "infrastructure", false, null, 13, null, null, true, null],
        ])
    );

    let mut summary: BTreeMap<String, Value> = read_json(&path.join("findings-summary.json"));
    let root_groups = summary.remove("root_cause_groups").unwrap();
    assert_eq!(
        root_groups,
        json!([
            {"key":{"isla_cause":13,"dut_cause":4,"ref_cause":13,"isla_consistent_side":"ref",
                "known_rule":null,"leaf_level":0,"leaf_rsw60t59b_nonzero":false,"leaf_pa_region":"ram"},
                "clause_id":"LOAD","count":2,"filtered_samples":0,"representative":4},
            {"key":{"isla_cause":13,"dut_cause":5,"ref_cause":13,"isla_consistent_side":"ref",
                "known_rule":"xs_leaf_ppn_af_over_permission_pf","leaf_level":0,"leaf_rsw60t59b_nonzero":false,"leaf_pa_region":"ram"},
                "clause_id":"LOAD","count":2,"filtered_samples":1,"representative":1},
            {"key":{"isla_cause":4,"dut_cause":5,"ref_cause":4,"isla_consistent_side":"ref",
                "known_rule":"misaligned_access_fault_priority","leaf_level":0,"leaf_rsw60t59b_nonzero":false,"leaf_pa_region":"ram"},
                "clause_id":"LOAD","count":1,"filtered_samples":1,"representative":3},
        ])
    );
    let groups = summary.remove("groups").unwrap();
    let groups = groups.as_array().unwrap();
    let counts: BTreeMap<_, _> = groups
        .iter()
        .map(|group| (group["representative"].as_u64().unwrap(), group["count"].as_u64().unwrap()))
        .collect();
    assert_eq!(groups.len(), 5);
    assert_eq!(counts, BTreeMap::from([(1, 1), (2, 1), (3, 1), (4, 2), (6, 2)]));
    let duplicate_group = groups.iter().find(|group| group["representative"] == 4).unwrap();
    let key = json!({"target_class":{"scenario_config_id":"黄金回归","clause_id":"LOAD","path_signature":123,"guard_vector":"0"},
        "fields":["cause"],"phase":"execute","elf_sha256":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0001",
        "outcome":["dut!=ref","cause",13,4,13,null]});
    assert_eq!(duplicate_group, &json!({"key":key,"count":2,"representative":4}));
    assert_eq!(findings[3]["group_key"], key);
    assert_eq!(findings[4]["group_key"], key);
    assert_eq!(
        json!(summary),
        json!({"executed":8,"agree":1,"mismatch":5,"filtered":2,"duplicate_unknown":1,
        "allowed_mismatches":1,"known_bugs":2,"new_disagreements":1,"infrastructure_failures":2,
        "rule_counts":{"R-XS-001":2,"R-DIFF-001":1}})
    );

    let stats: Value = read_json(&path.join("statistics.json"));
    let expected_stats = json!({"total":8,"accepted":8,"stay":0,"jump":0,"new":0,"unaccepted":0,
        "stay_ratio":0.0,"jump_ratio":0.0,"total_classes":1,"hit_classes":1,"unhit_classes":0,"hit_ratio":1.0});
    assert_eq!(stats, json!({"黄金回归":expected_stats,"黄金回归/given":expected_stats}));
    let coverage: Value = read_json(&path.join("coverage.json"));
    assert_eq!(
        coverage,
        json!([{"scene":"黄金回归","identity":{"scenario_config_id":"黄金回归","clause_id":"LOAD","path_signature":123,"guard_vector":"0"},
        "path_signature":123,"class_id":0,"operators":{"given":8},"hit":true}])
    );
    let transitions: Value = read_json(&path.join("transitions.json"));
    assert_eq!(transitions, json!([]));
    let ledger: Vec<Value> = read_json(&path.join("ledger.json"));
    assert_eq!(
        project(&ledger, &["sample_id", "status", "judge_cause"]),
        json!([
            [0, "accepted", 13],
            [1, "accepted", 13],
            [2, "accepted", 13],
            [3, "accepted", 4],
            [4, "accepted", 13],
            [5, "accepted", 13],
            [6, "accepted", 13],
            [7, "accepted", 13],
        ])
    );
}
