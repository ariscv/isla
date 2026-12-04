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
        assert!(
            observed["mismatch"]["filtered"] != true
                || rule_id.is_some()
                || observed["mismatch"]["known_rule"].is_null(),
            "精确 key 过滤不得伪造规则编号"
        );
        assert!(rule_id.is_none() || observed["mismatch"]["filtered"] == true, "登记规则必须过滤分歧");
        let classification = match (rule_id, observed["bucket"].as_str().unwrap()) {
            (Some("R-DIFF-001"), _) => "suspected-fault-priority",
            (Some(_), _) => "suspected-known",
            (None, _) if observed["mismatch"]["filtered"] == true => "suspected-known",
            (None, "outside-common-ram") => "outside-common-ram",
            (None, _) if infrastructure => "infrastructure",
            (None, _) => "disagreement",
        };
        Some(
            json!({"fields":fields,"phase":observed["phase"],"rule_id":rule_id,"filtered":observed["mismatch"]["filtered"],"infrastructure":infrastructure,
            "classification":classification,"isla_cause":expected["isla_cause"],"xs_cause":observed["xs_cause"],"nemu_cause":observed["nemu_cause"],"observation":observed}),
        )
    }
}
