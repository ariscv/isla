//! 执行后端提供三方判定；这里保留规则编号、基础设施分类与去重维度。
use super::Oracle;
use serde_json::{json, Value};

pub struct ThreeWayOracle;
impl Oracle for ThreeWayOracle {
    fn compare(&self, expected: &Value, observed: &Value) -> Option<Value> {
        if observed["agree"] == true && observed["isla_consistent_side"] == "both" {
            if !expected["isla_cause"].is_null() {
                assert_eq!(expected["isla_cause"], observed["dut_cause"]);
                assert_eq!(expected["isla_cause"], observed["ref_cause"]);
            }
            return None;
        }
        let infrastructure = matches!(
            observed["bucket"].as_str().unwrap(),
            "timeout"
                | "limit"
                | "framework-abort"
                | "other-failure"
                | "worker-error"
                | "cancelled"
                | "outside-common-ram"
        );
        let fields = if infrastructure {
            vec!["infrastructure"]
        } else if !expected["isla_cause"].is_null()
            && (observed["dut_cause"] != expected["isla_cause"] || observed["ref_cause"] != expected["isla_cause"])
        {
            vec!["cause"]
        } else {
            vec![observed["reason"].as_str().unwrap_or("state")]
        };
        let rule_id = observed["mismatch"]["rule_id"].as_str();
        let category = observed["mismatch"]["category"].as_str().unwrap_or("unknown");
        assert!(matches!(category, "allowed_mismatch" | "known_bug" | "unknown"), "未知差分分类");
        assert_eq!(
            observed["mismatch"]["filtered"] == true,
            category == "allowed_mismatch" || (category == "known_bug" && observed["mismatch"]["policy"] == "filter"),
            "差分分类与过滤标记不一致"
        );
        let classification = match (category, observed["bucket"].as_str().unwrap()) {
            ("allowed_mismatch", _) => observed["mismatch"]["classification"].as_str().unwrap_or("allowed-mismatch"),
            ("known_bug", _) => "suspected-known",
            ("unknown", "outside-common-ram") => "outside-common-ram",
            ("unknown", _) if infrastructure => "infrastructure",
            ("unknown", _) => "disagreement",
            _ => panic!("未知差分分类"),
        };
        let mut finding = json!({"fields":fields,"phase":observed["phase"],"rule_id":rule_id,"filtered":observed["mismatch"]["filtered"],"infrastructure":infrastructure,
            "classification":classification,"mismatch_category":category,"isla_cause":expected["isla_cause"],"dut_name":observed["dut_name"],"dut_cause":observed["dut_cause"],"ref_name":observed["ref_name"],"ref_cause":observed["ref_cause"],"observation":observed});
        if category == "known_bug" {
            finding["known_bug_policy"] = observed["mismatch"]["policy"].clone();
        }
        Some(finding)
    }
}
