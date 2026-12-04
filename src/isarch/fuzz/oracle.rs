//! 执行后端提供三方判定；这里保留规则编号、基础设施分类与去重维度。
use super::Oracle;
use serde_json::{json, Value};

pub struct ThreeWayOracle;
impl Oracle for ThreeWayOracle {
    fn compare(&self, expected: &Value, observed: &Value) -> Option<Value> {
        if observed["agree"] == true && observed["isla_consistent_side"] == "both" {
            assert_eq!(expected["isla_cause"], observed["xs_cause"]);
            assert_eq!(expected["isla_cause"], observed["nemu_cause"]);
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
        } else if observed["xs_cause"] != expected["isla_cause"] || observed["nemu_cause"] != expected["isla_cause"] {
            vec!["cause"]
        } else {
            vec![observed["reason"].as_str().unwrap_or("state")]
        };
        let rule_id = match observed["mismatch"]["known_rule"].as_str() {
            None => None,
            Some("xs_leaf_ppn_af_over_permission_pf") => Some("R-XS-001"),
            Some(super::difftest::FAULT_PRIORITY_RULE) => Some("R-DIFF-001"),
            Some(rule) => panic!("未登记编号的窄规则：{rule}"),
        };
        let category = observed["mismatch"]["category"].as_str().unwrap_or("unknown");
        assert!(matches!(category, "allowed_mismatch" | "known_bug" | "unknown"), "未知差分分类");
        assert_eq!(
            observed["mismatch"]["filtered"] == true,
            category == "allowed_mismatch" || (category == "known_bug" && observed["mismatch"]["policy"] == "filter"),
            "差分分类与过滤标记不一致"
        );
        let classification = match (category, rule_id, observed["bucket"].as_str().unwrap()) {
            ("allowed_mismatch", Some("R-DIFF-001"), _) => "suspected-fault-priority",
            ("allowed_mismatch", _, _) => "allowed-mismatch",
            ("known_bug", _, _) => "suspected-known",
            ("unknown", _, "outside-common-ram") => "outside-common-ram",
            ("unknown", _, _) if infrastructure => "infrastructure",
            ("unknown", _, _) => "disagreement",
            _ => panic!("未知差分分类"),
        };
        let mut finding = json!({"fields":fields,"phase":observed["phase"],"rule_id":rule_id,"filtered":observed["mismatch"]["filtered"],"infrastructure":infrastructure,
            "classification":classification,"mismatch_category":category,"isla_cause":expected["isla_cause"],"xs_cause":observed["xs_cause"],"nemu_cause":observed["nemu_cause"],"observation":observed});
        if category == "known_bug" {
            finding["known_bug_policy"] = observed["mismatch"]["policy"].clone();
        }
        Some(finding)
    }
}
