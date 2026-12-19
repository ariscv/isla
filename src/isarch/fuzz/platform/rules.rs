//! 各平台共用差分规则。命名谓词由执行器注册，精确键按规范 JSON 比较。
use super::{
    config::RulesConfig,
    observation::{MismatchCategory, RunStatus},
    DifftestObservation,
};
use crate::isarch::{
    fuzz::{io::canonical_json, KnownBugPolicy},
    isa::GeneratedCase,
};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeMap;

type Predicate = fn(&GeneratedCase, &DifftestObservation) -> bool;

pub struct MismatchPredicate {
    pub category: MismatchCategory,
    pub definition: Value,
    pub matches: Predicate,
    pub enabled_by_default: bool,
}

pub(super) struct MismatchRules {
    allowed: MismatchEntries,
    known_bugs: MismatchEntries,
    known_bug_policy: KnownBugPolicy,
}

#[derive(Default)]
struct MismatchEntries {
    exact: BTreeMap<String, Rule>,
    predicates: BTreeMap<String, (Predicate, Rule)>,
}

#[derive(serde::Deserialize)]
struct Rule {
    rule: Option<String>,
    rule_id: Option<String>,
    reason: String,
    classification: Option<String>,
}

impl MismatchEntries {
    fn load(category: MismatchCategory, items: &[Value], predicates: &[MismatchPredicate]) -> Self {
        let mut entries = Self::default();
        let registered = predicates.iter().filter(|p| p.category == category);
        let defaults = registered.clone().filter(|p| p.enabled_by_default).map(|p| &p.definition);
        for item in defaults.chain(items) {
            let object = item.as_object().expect("差分规则必须为对象");
            assert_ne!(object.contains_key("rule"), object.contains_key("key"), "差分规则必须恰有 rule 或 key");
            assert!(object.keys().all(|key| matches!(
                key.as_str(),
                "rule" | "key" | "reason" | "issue" | "rule_id" | "predicate" | "classification"
            )));
            assert!(object.get("issue").is_none_or(|issue| issue.as_str().is_some_and(|v| !v.is_empty())));
            let mut rule: Rule = serde_json::from_value(item.clone()).expect("差分规则定义损坏");
            assert!(!rule.reason.is_empty(), "差分规则缺少原因");
            if let Some(exact_key) = object.get("key") {
                assert!(!object.contains_key("predicate"));
                if exact_key.get("direction").is_some() {
                    // 非访存分歧可直接使用三方观测的完整根因键，禁止字段子集匹配。
                    assert!(["isla", "dut", "ref", "dut_check", "ref_check"]
                        .iter()
                        .all(|field| exact_key.get(field).is_some()));
                } else {
                    let key = exact_key.as_object().unwrap();
                    let ptes = exact_key["ptes"].as_array().unwrap();
                    assert_eq!(key.len(), if ptes.is_empty() { 6 } else { 4 });
                    assert!(["ptes", "dut_cause", "ref_cause", "isla_consistent_side"]
                        .iter()
                        .all(|name| key.contains_key(*name)));
                    if ptes.is_empty() {
                        static HEX8: std::sync::LazyLock<Regex> =
                            std::sync::LazyLock::new(|| Regex::new(r"^0x[0-9a-f]{8}$").unwrap());
                        static HEX16: std::sync::LazyLock<Regex> =
                            std::sync::LazyLock::new(|| Regex::new(r"^0x[0-9a-f]{16}$").unwrap());
                        let instruction = exact_key["instruction"].as_str().unwrap();
                        let effective_address = exact_key["effective_address"].as_str().unwrap();
                        assert!(HEX8.is_match(instruction));
                        assert!(HEX16.is_match(effective_address));
                    }
                    assert!(exact_key["dut_cause"].is_number() && exact_key["ref_cause"].is_number());
                    assert!(matches!(
                        exact_key["isla_consistent_side"].as_str().unwrap(),
                        "dut" | "ref" | "both" | "neither"
                    ));
                    static HEX16_PTE: std::sync::LazyLock<Regex> =
                        std::sync::LazyLock::new(|| Regex::new(r"^0x[0-9a-f]{16}$").unwrap());
                    for pte in ptes {
                        assert_eq!(pte.as_object().unwrap().len(), 3);
                        assert!(
                            pte["level"].is_u64()
                                && pte["address"].is_u64()
                                && HEX16_PTE.is_match(pte["value"].as_str().unwrap())
                        );
                    }
                }
                assert!(entries.exact.insert(canonical_json(exact_key), rule).is_none(), "重复的差分精确键");
            } else {
                let name = rule.rule.as_deref().expect("差分规则名无效");
                let predicate = registered
                    .clone()
                    .find(|p| {
                        let definition = &p.definition;
                        let matcher = definition.get("predicate").unwrap_or(&definition["rule"]);
                        match item.get("predicate") {
                            Some(requested) => requested == matcher,
                            None => definition["rule"] == name || matcher == name,
                        }
                    })
                    .unwrap_or_else(|| panic!("未登记的{category:?}判定：{name}"));
                let definition = &predicate.definition;
                if rule.rule_id.is_none() {
                    rule.rule_id = Some(definition["rule_id"].as_str().unwrap().to_owned());
                }
                if rule.classification.is_none() {
                    rule.classification = definition["classification"].as_str().map(str::to_owned);
                }
                let matcher = definition.get("predicate").unwrap_or(&definition["rule"]).as_str().unwrap();
                assert!(
                    entries.predicates.insert(matcher.into(), (predicate.matches, rule)).is_none(),
                    "重复差分谓词：{matcher}"
                );
            }
        }
        entries
    }
}

fn mismatch_key(case: &GeneratedCase, observation: &DifftestObservation) -> Option<Value> {
    let access = case.riscv().scalar_access?;
    let ptes: Vec<_> = case
        .riscv()
        .pte_addresses
        .iter()
        .zip(&case.riscv().pte_levels)
        .map(|(address, level)| {
            let word = case.memory_writes.iter().find(|word| word.address == *address).expect("实际 PTE 不在初始化表");
            json!({"level":level,"address":address,"value":format!("0x{:016x}",word.value)})
        })
        .collect();
    let mut key = json!({"ptes":ptes,"dut_cause":observation.dut_cause,"ref_cause":observation.ref_cause,
        "isla_consistent_side":observation.isla_consistent_side});
    if ptes.is_empty() {
        let mut bytes = [0; 4];
        bytes[..case.instruction_bytes.len()].copy_from_slice(&case.instruction_bytes);
        key["instruction"] = json!(format!("0x{:08x}", u32::from_le_bytes(bytes)));
        key["effective_address"] = json!(format!("0x{:016x}", access.va));
    }
    Some(key)
}

impl MismatchRules {
    pub(super) fn new(config: &RulesConfig, predicates: Vec<MismatchPredicate>) -> Self {
        Self {
            allowed: MismatchEntries::load(MismatchCategory::AllowedMismatch, &config.allowed_mismatches, &predicates),
            known_bugs: MismatchEntries::load(MismatchCategory::KnownBug, &config.known_bugs, &predicates),
            known_bug_policy: config.known_bug_policy,
        }
    }

    pub(super) fn apply(&self, case: &GeneratedCase, observation: &mut DifftestObservation) {
        if observation.status != RunStatus::Completed || observation.agree {
            return;
        }
        let exact = !self.allowed.exact.is_empty() || !self.known_bugs.exact.is_empty();
        let key = if exact && observation.synchronous_causes_only() {
            mismatch_key(case, observation).as_ref().map(canonical_json)
        } else {
            None
        };
        let group = exact.then(|| canonical_json(&observation.mismatch.group_key));
        let find = |entries| {
            let entries: &MismatchEntries = entries;
            entries
                .predicates
                .values()
                .find(|(test, _)| test(case, observation))
                .map(|(_, rule)| rule)
                .or_else(|| key.as_ref().and_then(|key| entries.exact.get(key)))
                .or_else(|| group.as_ref().and_then(|key| entries.exact.get(key)))
        };
        let (category, rule) = if let Some(rule) = find(&self.allowed) {
            (MismatchCategory::AllowedMismatch, rule)
        } else if let Some(rule) = find(&self.known_bugs) {
            (MismatchCategory::KnownBug, rule)
        } else {
            return;
        };
        let verdict = &mut observation.mismatch;
        verdict.category = category;
        verdict.known_rule = rule.rule.clone();
        verdict.rule_id = rule.rule_id.clone();
        verdict.details.insert("known_reason".into(), json!(rule.reason));
        if verdict.category == MismatchCategory::AllowedMismatch {
            verdict.filtered = true;
            if let Some(classification) = &rule.classification {
                verdict.details.insert("classification".into(), json!(classification));
            }
        } else {
            verdict.filtered = self.known_bug_policy == KnownBugPolicy::Filter;
            verdict.details.insert("policy".into(), json!(self.known_bug_policy));
        }
        verdict.group_key["known_rule"] = json!(verdict.known_rule);
    }
}
