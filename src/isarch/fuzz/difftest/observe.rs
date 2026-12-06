//! 独立 NEMU 观察、三方判定和精确输入分组；仅恢复窄规则需要的页表信息。
use super::super::testcase::{pte_ppn, Access, Generated, Platform};
use crate::isarch::fuzz::options::KnownBugPolicy;
use crate::isarch::target::RiscvPte;
use isla_lib::executor::samples::Sample;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub(super) const KNOWN_RULE: &str = "xs_leaf_ppn_af_over_permission_pf";
pub(in crate::isarch::fuzz) const FAULT_PRIORITY_RULE: &str = "misaligned_access_fault_priority";

pub(super) fn known_bug_rules() -> Vec<Value> {
    vec![
        json!({"rule":KNOWN_RULE,"reason":"已上报的 XiangShan 真发现：规范按遍历顺序应报 PF；XiangShan TLB.scala 的 !af 掩码使第 6-9 步的权限/A/D PF 让位于叶 PPN 溢出 AF，已上报。"}),
    ]
}

pub(super) fn mismatch_key(sample: &Sample, generated: &Generated, observation: &Value) -> Value {
    let ptes: Vec<_> = generated
        .pte_addresses
        .iter()
        .zip(&generated.pte_levels)
        .map(|(address, level)| {
            let word = generated.writes.iter().find(|word| word.address == *address).expect("实际 PTE 不在初始化表");
            json!({"level":level,"address":address,"value":format!("0x{:016x}",word.value)})
        })
        .collect();
    let no_page_table_walk = ptes.is_empty();
    let mut key = json!({"ptes":ptes,"xs_cause":observation["xs_cause"],"nemu_cause":observation["nemu_cause"],"isla_consistent_side":observation["isla_consistent_side"]});
    if no_page_table_walk {
        key["instruction"] = json!(format!("0x{:08x}", generated.instruction.word));
        key["effective_address"] = json!(format!(
            "0x{:016x}",
            generated.instruction.effective_address(&sample.pre_registers).expect("样本缺少空 PTE 指令的有效地址")
        ));
    }
    key
}

pub(super) fn root_cause_key(
    generated: &Generated,
    platform: &Platform,
    observation: &Value,
    known_rule: Option<&str>,
) -> Value {
    let leaf = generated.pte_addresses.last().map(|address| {
        let level = *generated.pte_levels.last().expect("PTE 地址与层级数不一致");
        let pte = RiscvPte {
            bits: generated.writes.iter().find(|word| word.address == *address).expect("实际 PTE 不在初始化表").value,
        };
        let page_shift = 12 + 9 * level;
        let physical_address = (pte_ppn(&pte) << 12) | (generated.expected.tval & ((1u64 << page_shift) - 1));
        let region = platform
            .regions
            .iter()
            .find(|region| {
                region.base <= physical_address && physical_address < region.base.saturating_add(region.size)
            })
            .map(|region| {
                assert!(matches!(region.kind.as_str(), "ram" | "device" | "hole"), "未知叶 PTE 物理区域种类");
                region.kind.as_str()
            })
            .unwrap_or("hole");
        json!({"leaf_level":level,"leaf_rsw60t59b_nonzero":pte.bits & (3 << 59) != 0,"leaf_pa_region":region})
    });
    json!({
        "isla_cause":generated.expected.cause, "xs_cause":observation["xs_cause"], "nemu_cause":observation["nemu_cause"],
        "isla_consistent_side":observation["isla_consistent_side"], "known_rule":known_rule,
        "leaf_level":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_level"].clone()),
        "leaf_rsw60t59b_nonzero":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_rsw60t59b_nonzero"].clone()),
        "leaf_pa_region":leaf.as_ref().map_or(Value::Null, |leaf| leaf["leaf_pa_region"].clone()),
    })
}

pub(super) fn mismatch_entries(mut built_in: Vec<Value>, path: Option<&Path>, name: &str) -> Vec<Value> {
    if let Some(path) = path {
        let external: Value =
            serde_json::from_reader(std::fs::File::open(path).unwrap_or_else(|_| panic!("无法读取外部{name}表")))
                .unwrap_or_else(|_| panic!("外部{name}表 JSON 损坏"));
        built_in.extend(external.as_array().unwrap_or_else(|| panic!("外部{name}表必须是 JSON 数组")).iter().cloned());
    }
    built_in
}

fn reported_xs_ppn_fault(sample: &Sample, generated: &Generated, platform: &Platform, observation: &Value) -> bool {
    let (af, pf) = match generated.instruction.access {
        Access::Load => (5, 13),
        Access::Store => (7, 15),
    };
    if observation["isla_consistent_side"] != "nemu"
        || observation["xs_cause"] != af
        || observation["nemu_cause"] != pf
        || generated.expected.cause != pf
    {
        return false;
    }
    let status = &sample.pre_registers["mstatus"]["struct"]["bits"]["bits"];
    let status = u64::from_str_radix(status.as_str().expect("mstatus 位串缺失"), 2).unwrap();
    let privilege = sample.pre_registers["cur_privilege"]["enum"].as_str().unwrap();
    for (index, (address, level)) in generated.pte_addresses.iter().zip(&generated.pte_levels).enumerate() {
        let pte = RiscvPte { bits: generated.writes.iter().find(|word| word.address == *address).unwrap().value };
        let (invalid, nonleaf) = platform.isa.pte_kind(&pte, *level, generated.menvcfg);
        if invalid || (nonleaf && *level == 0) {
            return false;
        }
        if nonleaf {
            continue;
        }
        let ppn = pte_ppn(&pte);
        if ppn & ((1 << (9 * level)) - 1) != 0 {
            return false;
        }
        // 跨页访问的首叶已通过时，故障可能发生在尾叶；只在实际故障路径的末叶应用 R-XS-001 规则。
        if index + 1 != generated.pte_addresses.len() {
            continue;
        }
        let user = pte.bits & (1 << 4) != 0;
        let privilege_failure =
            (privilege == "User" && !user) || (privilege == "Supervisor" && user && status & (1 << 18) == 0);
        let permission = match generated.instruction.access {
            Access::Load => pte.has_read() || (pte.has_execute() && status & (1 << 19) != 0),
            Access::Store => pte.has_write(),
        };
        // 只接受访问权限或软件 A/D 引起的 PF。
        let hardware_ad = platform.isa.svadu && generated.menvcfg & (1 << 61) != 0;
        let ad_failure = !hardware_ad
            && (pte.bits & (1 << 6) == 0
                || (generated.instruction.access == Access::Store && pte.bits & (1 << 7) == 0));
        return (privilege_failure || !permission || ad_failure) && ppn >= 1 << platform.harness.xs_leaf_ppn_bits();
    }
    false
}

pub(super) struct MismatchTable {
    allowed: MismatchEntries,
    known_bugs: MismatchEntries,
    known_bug_policy: KnownBugPolicy,
    groups: BTreeMap<String, Value>,
    group_order: Vec<String>,
}

#[derive(Default)]
struct MismatchEntries {
    exact: BTreeMap<String, String>,
    rules: BTreeMap<String, String>,
}

impl MismatchTable {
    pub(super) fn new(allowed: &[Value], known_bugs: &[Value], known_bug_policy: KnownBugPolicy) -> Self {
        let mut table = Self {
            allowed: MismatchEntries::default(),
            known_bugs: MismatchEntries::default(),
            known_bug_policy,
            groups: BTreeMap::new(),
            group_order: Vec::new(),
        };
        Self::load_entries(&mut table.allowed, allowed, FAULT_PRIORITY_RULE, "规范允许差异");
        Self::load_entries(&mut table.known_bugs, known_bugs, KNOWN_RULE, "已知硬件缺陷");
        table
    }

    fn load_entries(entries: &mut MismatchEntries, items: &[Value], expected_rule: &str, name: &str) {
        for item in items {
            let object = item.as_object().unwrap();
            assert!(matches!(object.len(), 2 | 3));
            assert!(object.contains_key("reason"));
            assert_ne!(object.contains_key("rule"), object.contains_key("key"), "{name}条目必须恰有 rule 或 key");
            assert!(object.keys().all(|key| key == "rule" || key == "key" || key == "reason" || key == "issue"));
            assert!(object.get("issue").is_none_or(|issue| issue.as_str().is_some_and(|issue| !issue.is_empty())));
            let reason = item["reason"].as_str().unwrap_or_else(|| panic!("{name}缺少原因"));
            assert!(!reason.is_empty());
            if let Some(rule) = object.get("rule") {
                let rule = rule.as_str().unwrap();
                assert_eq!(rule, expected_rule, "未登记的{name}规则");
                assert!(entries.rules.insert(rule.into(), reason.into()).is_none());
            } else {
                assert!(object.contains_key("key"));
                let key = item["key"].as_object().unwrap();
                let ptes = item["key"]["ptes"].as_array().unwrap();
                assert_eq!(key.len(), if ptes.is_empty() { 6 } else { 4 });
                assert!(["ptes", "xs_cause", "nemu_cause", "isla_consistent_side"]
                    .iter()
                    .all(|name| key.contains_key(*name)));
                if ptes.is_empty() {
                    let instruction = item["key"]["instruction"].as_str().unwrap();
                    let effective_address = item["key"]["effective_address"].as_str().unwrap();
                    assert!(Regex::new(r"^0x[0-9a-f]{8}$").unwrap().is_match(instruction));
                    assert!(Regex::new(r"^0x[0-9a-f]{16}$").unwrap().is_match(effective_address));
                }
                assert!(item["key"]["xs_cause"].is_number() && item["key"]["nemu_cause"].is_number());
                assert!(matches!(
                    item["key"]["isla_consistent_side"].as_str().unwrap(),
                    "xs" | "nemu" | "both" | "neither"
                ));
                let hex = Regex::new(r"^0x[0-9a-f]{16}$").unwrap();
                for pte in ptes {
                    assert_eq!(pte.as_object().unwrap().len(), 3);
                    assert!(
                        pte["level"].is_u64()
                            && pte["address"].is_u64()
                            && hex.is_match(pte["value"].as_str().unwrap())
                    );
                }
                assert!(entries.exact.insert(super::io::canonical_json(&item["key"]), reason.into()).is_none());
            }
        }
    }

    pub(super) fn record(
        &mut self,
        sample: &Sample,
        generated: &Generated,
        platform: &Platform,
        observation: &Value,
        sample_ref: &str,
    ) -> Value {
        let key = mismatch_key(sample, generated, observation);
        let identity = super::io::canonical_json(&key);
        let allowed_rule = (observation["suspected_fault_priority"] == true)
            .then_some(FAULT_PRIORITY_RULE)
            .filter(|rule| self.allowed.rules.contains_key(*rule));
        let known_rule = reported_xs_ppn_fault(sample, generated, platform, observation)
            .then_some(KNOWN_RULE)
            .filter(|rule| self.known_bugs.rules.contains_key(*rule));
        let allowed_reason = allowed_rule
            .and_then(|rule| self.allowed.rules.get(rule).map(String::as_str))
            .or_else(|| self.allowed.exact.get(&identity).map(String::as_str));
        let known_reason = known_rule
            .and_then(|rule| self.known_bugs.rules.get(rule).map(String::as_str))
            .or_else(|| self.known_bugs.exact.get(&identity).map(String::as_str));
        let (category, rule, reason, filtered) = if let Some(reason) = allowed_reason {
            ("allowed_mismatch", allowed_rule, Some(reason), true)
        } else if let Some(reason) = known_reason {
            ("known_bug", known_rule, Some(reason), matches!(self.known_bug_policy, KnownBugPolicy::Filter))
        } else {
            ("unknown", None, None, false)
        };
        if !self.groups.contains_key(&identity) {
            self.group_order.push(identity.clone());
        }
        let group = self.groups.entry(identity).or_insert_with(|| {
            let mut group =
                json!({"key":key,"count":0,"filtered_samples":0,"representative":sample_ref,"known_reason":reason,
                    "category":category});
            if let Some(rule) = rule {
                group["known_rule"] = json!(rule);
            }
            group
        });
        group["count"] = json!(group["count"].as_u64().unwrap() + 1);
        group["filtered_samples"] = json!(group["filtered_samples"].as_u64().unwrap() + u64::from(filtered));
        let mut result = json!({"category":category,"filtered":filtered,"group_key":key,"known_rule":rule,
            "root_cause_key":root_cause_key(generated, platform, observation, rule)});
        if category == "known_bug" {
            result["policy"] = json!(match self.known_bug_policy {
                KnownBugPolicy::Filter => "filter",
                KnownBugPolicy::Guide => "guide",
                KnownBugPolicy::Seed => "seed",
            });
        }
        result
    }

    pub(super) fn summary(&self) -> Value {
        let groups: Vec<_> = self.group_order.iter().map(|identity| &self.groups[identity]).collect();
        json!({"groups":groups,"mismatch_samples":groups.iter().map(|g|g["count"].as_u64().unwrap()).sum::<u64>(),
            "filtered_samples":groups.iter().map(|g|g["filtered_samples"].as_u64().unwrap()).sum::<u64>(),
            "allowed_entries":self.allowed.exact.len()+self.allowed.rules.len(),
            "known_bug_entries":self.known_bugs.exact.len()+self.known_bugs.rules.len()})
    }
}

pub(super) fn observe_run(
    symbols: &BTreeMap<String, u64>,
    expected_cause: u64,
    result: &Value,
    trace: &[Value],
    log: &str,
) -> Value {
    assert!(Regex::new(r"ECFG3_NATIVE child_status=0\b").unwrap().is_match(log), "独立 NEMU 子进程未正常完成");
    let starts: Vec<_> = trace.iter().filter(|entry| entry["event"] == "start").collect();
    assert_eq!(starts.len(), 1, "NEMU 起点必须唯一");
    assert_eq!(starts[0]["pc"], symbols["payload_ins"]);
    assert_eq!(starts[0]["guided_exec"], false);
    let last = trace.last().expect("独立 NEMU 追踪为空");
    assert_eq!(last["event"], "step");
    let names: Vec<_> =
        symbols.iter().filter(|(_, pc)| Some(**pc) == last["pc"].as_u64()).map(|(name, _)| name.as_str()).collect();
    assert_eq!(names.len(), 1, "NEMU 出口必须唯一");
    let symbol = names[0];
    assert!(
        symbol == "good_trap_ins"
            || super::super::testcase::FAILURE_REASONS.iter().any(|reason| symbol == format!("fail_{reason}_trap")),
        "NEMU 未到登记出口"
    );
    let s_return = symbols.get("s_return").copied();
    let payload_cause = |cause, mepc| {
        // 真 S 态正常指令通过固定的 ecall 回到 M 态检查程序。
        if expected_cause == 0 && cause == 9 && s_return.is_some() && s_return == mepc {
            0
        } else {
            cause
        }
    };
    let nemu_cause = payload_cause(last["mcause"].as_u64().expect("独立 NEMU 缺少 cause"), last["mepc"].as_u64());
    let nemu_agrees = symbol == "good_trap_ins" && nemu_cause == expected_cause;
    let mut xs_agrees = if result["agree"] == true {
        Some(true)
    } else if result["bucket"] == "xs!=expected" {
        Some(false)
    } else {
        None
    };
    let mut xs_cause = if result["abort"] == true {
        Regex::new(r"mcause different at pc = 0x[0-9a-f]+, right = 0x[0-9a-f]+, wrong = 0x([0-9a-f]+)")
            .unwrap()
            .captures(log)
            .map(|c| u64::from_str_radix(&c[1], 16).unwrap())
    } else {
        let refs =
            Regex::new(r"ECFG3_REF pc=0x[0-9a-f]+ mcause=(\d+)(?: mtval=0x[0-9a-f]+ mepc=0x([0-9a-f]+))?").unwrap();
        let last_ref = refs.captures_iter(log).last().expect("缺少参考寄存器观测");
        let mepc = last_ref.get(2).map(|pc| u64::from_str_radix(pc.as_str(), 16).unwrap());
        Some(payload_cause(last_ref[1].parse::<u64>().unwrap(), mepc))
    };
    let guides = Regex::new(r"ECFG3_GUIDE force=1 cause=(\d+)").unwrap();
    if let Some(guide) = guides.captures_iter(log).last() {
        let guide_cause = guide[1].parse().unwrap();
        // 成功出口已验证固定返回点；该 ecall 也可能在 guided 记录中出现。
        if !(expected_cause == 0 && s_return.is_some() && guide_cause == 9 && xs_cause == Some(0)) {
            xs_cause = Some(guide_cause);
        }
    }
    if xs_cause.is_some() && xs_cause != Some(expected_cause) {
        xs_agrees = Some(false);
    }
    let side = match (xs_agrees, nemu_agrees) {
        (None, _) => "unobserved",
        (Some(true), true) => "both",
        (Some(true), false) => "xs",
        (Some(false), true) => "nemu",
        (Some(false), false) => "neither",
    };
    json!({"xs_cause":xs_cause,"nemu_cause":nemu_cause,"isla_consistent_side":side,
        "native_exit_symbol":symbol,"native_guided_exec":false,"native_result":last,
        "xs_result_observed":matches!(result["bucket"].as_str().unwrap(),"agree"|"xs!=expected")})
}

pub(super) fn finish_result(
    sample: &Sample,
    generated: &Generated,
    platform: &Platform,
    symbols: &BTreeMap<String, u64>,
    mut result: Value,
    trace: &[Value],
    log: &str,
    id: &str,
    external_allowed_mismatches: Option<&Path>,
    external_known_bugs: Option<&Path>,
    known_bug_policy: KnownBugPolicy,
) -> Value {
    let status =
        u64::from_str_radix(sample.pre_registers["mstatus"]["struct"]["bits"]["bits"].as_str().unwrap(), 2).unwrap();
    let privilege = &sample.pre_registers["cur_privilege"]["enum"];
    let fields = json!({"sample_id":sample.sample_id,"isla_cause":generated.expected.cause,"xs_cause":null,"nemu_cause":null,
        "isla_consistent_side":"unobserved","mismatch":{"category":"unknown","filtered":false,"known_rule":null,"group_key":null},
        "prestate_context":{"privilege":privilege,"effective_privilege":privilege,"sum":status&(1<<18)!=0,"mxr":status&(1<<19)!=0,"mprv":false,"mpp":(status>>11)&3}});
    result.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
    if !super::classify::requires_observation(&result) {
        return result;
    }
    let mut observation = observe_run(symbols, generated.expected.cause, &result, trace, log);
    result.as_object_mut().unwrap().extend(observation.as_object().unwrap().clone());
    result["agree"] = json!(result["agree"] == true && observation["isla_consistent_side"] == "both");
    if result["agree"] != true {
        if result["bucket"] == "agree" {
            result["bucket"] = json!("three-way-mismatch");
        }
        let (misaligned, access_fault) = match generated.instruction.access {
            Access::Load => (4, 5),
            Access::Store => (6, 7),
        };
        let xs = observation["xs_cause"].as_u64();
        let nemu = observation["nemu_cause"].as_u64();
        // fail_cause 的入口已通过包装代码的 mepc 检查；仅对可定位到同一条被测指令的差异应用规则。
        let payload_pc_verified = result["trap_symbol"] == "fail_cause_trap"
            || (result["xs_result_observed"] == true && result["bucket"] == "three-way-mismatch");
        if generated.instruction.effective_address(&sample.pre_registers).expect("样本缺少未对齐指令的有效地址")
            & (generated.instruction.width - 1)
            != 0
            && (generated.expected.cause == misaligned || generated.expected.cause == access_fault)
            && payload_pc_verified
            && observation["native_result"]["mepc"] == symbols["payload_ins"]
            && ((xs == Some(misaligned) && nemu == Some(access_fault))
                || (xs == Some(access_fault) && nemu == Some(misaligned)))
        {
            observation["suspected_fault_priority"] = json!(true);
        }
        let allowed = mismatch_entries(
            vec![json!({"rule":FAULT_PRIORITY_RULE,"reason":"疑似两侧对同一非对齐访存使用不同的异常优先级"})],
            external_allowed_mismatches,
            "规范允许差异",
        );
        let known_bugs = mismatch_entries(known_bug_rules(), external_known_bugs, "已知硬件缺陷");
        let mut table = MismatchTable::new(&allowed, &known_bugs, known_bug_policy);
        result["mismatch"] = table.record(sample, generated, platform, &observation, id);
        result["mismatch_summary"] = table.summary();
    }
    result["observation"] = observation;
    result
}
