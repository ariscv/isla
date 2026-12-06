//! 实际类的字段桶、不一致签名及批次评分；不把已知规则当成整类过滤器。
use super::corpus::ClassIdentity;
use super::testcase::{
    memory_cause, pte_ppn,
    sample::{bits, instruction, is_canonical, memory, pte_address, read_word, Platform},
    Access, PagingExtension, PagingIsa,
};
use super::Feedback;
use crate::isarch::target::RiscvPte;
use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Feature {
    pub identity: ClassIdentity,
    pub buckets: BTreeSet<String>,
    pub potential: usize,
    pub mismatch: Option<Value>,
}
#[derive(Default)]
struct ClassCoverage {
    buckets: BTreeSet<String>,
    potential: usize,
    last_new_batch: usize,
    known: usize,
    unknown: usize,
}
#[derive(Default)]
pub struct CoverageFeedback {
    classes: BTreeMap<ClassIdentity, ClassCoverage>,
    signatures: BTreeSet<String>,
    unknown_signatures: BTreeSet<String>,
    batch: usize,
    pub additions: Vec<u64>,
}
impl Feature {
    fn can_credit_coverage(&self) -> bool {
        self.mismatch.as_ref().is_none_or(|finding| {
            finding["infrastructure"] != true && finding["filtered"] != true && finding["duplicate"] != true
        })
    }

    fn signature(&self) -> Option<String> {
        self.mismatch.as_ref().filter(|m| m["infrastructure"] == false).map(|m| {
            serde_json::to_string(&json!({"target_class":self.identity,"fields":m["fields"],"phase":m["phase"]}))
                .unwrap()
        })
    }
    #[cfg(test)]
    pub fn example(guards: &str, bucket: &str) -> Self {
        Self {
            identity: ClassIdentity {
                scenario_config_id: "场景".into(),
                path_signature: 1,
                guard_vector: guards.into(),
            },
            buckets: [bucket.into()].into_iter().collect(),
            potential: 9,
            mismatch: None,
        }
    }
}
impl Feedback for CoverageFeedback {
    type Feature = Feature;
    fn is_novel(&self, feature: &Feature) -> bool {
        if !feature.can_credit_coverage() {
            return false;
        }
        let new_bucket = !feature.buckets.is_empty()
            && self.classes.get(&feature.identity).is_none_or(|state| !feature.buckets.is_subset(&state.buckets));
        new_bucket
            || feature.signature().is_some_and(|key| {
                let mismatch = feature.mismatch.as_ref().unwrap();
                mismatch["filtered"] == false
                    && mismatch["mismatch_category"] == "unknown"
                    && !self.unknown_signatures.contains(&key)
            })
    }
    fn observe(&mut self, sample_id: u64, feature: &Feature) {
        let _ = sample_id;
        let state = self.classes.entry(feature.identity.clone()).or_default();
        if feature.can_credit_coverage() {
            if !feature.buckets.is_subset(&state.buckets) {
                state.last_new_batch = self.batch;
            }
            state.buckets.extend(feature.buckets.iter().cloned());
            state.potential = state.potential.max(feature.potential);
        }
        if let Some(key) = feature.signature().filter(|_| feature.mismatch.as_ref().unwrap()["duplicate"] != true) {
            self.signatures.insert(key.clone());
            let mismatch = feature.mismatch.as_ref().unwrap();
            if mismatch["filtered"] == true {
                state.known += 1;
            } else if mismatch["mismatch_category"] == "unknown" {
                state.unknown += 1;
                self.unknown_signatures.insert(key);
            }
        }
    }
    fn score(&self, feature: &Feature) -> f64 {
        let state = self.classes.get(&feature.identity).expect("调度类尚未登记反馈");
        let remaining = state.potential.saturating_sub(state.buckets.len());
        let coverage = 1.0 + 4.0 * remaining as f64 / state.potential.max(1) as f64;
        if state.known > 0 && state.unknown == 0 && self.batch >= state.last_new_batch + 2 {
            coverage / 8.0
        } else {
            coverage
        }
    }
    fn on_corpus_add(&mut self, sample_id: u64) {
        self.additions.push(sample_id);
    }
}
impl CoverageFeedback {
    pub fn new_bucket_count(&self, feature: &Feature) -> usize {
        if !feature.can_credit_coverage() {
            return 0;
        }
        self.classes
            .get(&feature.identity)
            .map_or_else(|| feature.buckets.len(), |state| feature.buckets.difference(&state.buckets).count())
    }

    pub fn end_batch(&mut self) {
        self.batch += 1;
    }
    pub fn summary(&self) -> Value {
        json!({"batches":self.batch,"class_value_buckets":self.classes.values().map(|s|s.buckets.len()).sum::<usize>(),
            "mismatch_signatures":self.signatures.len(),"unknown_signatures":self.unknown_signatures.len(),
            "corpus_added":self.additions.len(),"classes":self.classes.iter().map(|(key,state)|json!({"identity":key,"buckets":state.buckets,"potential":state.potential,
                "last_new_batch":state.last_new_batch,"known":state.known,"unknown":state.unknown})).collect::<Vec<_>>()})
    }
}

fn default_isa() -> PagingIsa {
    PagingIsa {
        standard_paging: true,
        svrsw60t59b: false,
        nonleaf_reserved: None,
        svnapot: None,
        svpbmt: Some(PagingExtension { platform: true, model: true }),
        svadu: false,
    }
}

fn ppn_bucket(entries: &[(usize, u64, u64, u64)], root: u64, ppn: u64, platform: Option<&Platform>) -> &'static str {
    let address = ppn << 12;
    if let Some(platform) = platform {
        if address >= 1 << (12 + platform.harness.xs_leaf_ppn_bits()) {
            "ge_xs_leaf_ppn"
        } else if address == root {
            "root_table"
        } else if entries.iter().any(|&(_, table, _, _)| table == address) {
            "page_tables"
        } else if (platform.harness.reserved[0]..platform.harness.reserved[1]).contains(&address) {
            "harness"
        } else if platform.regions.iter().any(|region| {
            region.kind == "ram"
                && region.base <= address
                && u128::from(address) < u128::from(region.base) + u128::from(region.size)
        }) {
            "ram"
        } else {
            "outside_ram"
        }
    } else {
        match address {
            a if a >= 1 << 48 => "ge_2p48",
            a if a >= 1 << 43 => "ge_2p43",
            a if a == root => "root_table",
            a if entries.iter().any(|&(_, table, _, _)| table == a) => "page_tables",
            0..0x80000000 => "below_dram",
            0x80000000..0x80100000 => "harness",
            a if a >= (1 << 43) - (1 << 20) => "dram_top",
            a if a < 1 << 32 => "dram_low",
            _ => "dram_middle",
        }
    }
}

pub fn extract(sample: &Sample, identity: &ClassIdentity, platform: Option<&Platform>) -> Feature {
    const FIELDS: [(&str, u32, u32); 13] = [
        ("V", 0, 1),
        ("R", 1, 1),
        ("W", 2, 1),
        ("X", 3, 1),
        ("U", 4, 1),
        ("G", 5, 1),
        ("A", 6, 1),
        ("D", 7, 1),
        ("RSW", 8, 2),
        ("reserved", 54, 5),
        ("RSW_60t59b", 59, 2),
        ("PBMT", 61, 2),
        ("N", 63, 1),
    ];
    let mut feature = Feature { identity: identity.clone(), buckets: BTreeSet::new(), potential: 0, mismatch: None };
    let fallback_isa = default_isa();
    let isa = platform.map_or(&fallback_isa, |platform| &platform.isa);
    let pre = &sample.pre_registers;
    let menvcfg = match pre.get("menvcfg") {
        Some(menvcfg) => bits(&menvcfg["struct"]["bits"], 64).expect("menvcfg 必须为具体 64 位值"),
        None => 0,
    };
    let instruction = instruction(sample).unwrap();
    let va = instruction.effective_address(pre).unwrap();
    let satp = bits(&pre["satp"], 64).unwrap();
    let levels = match satp >> 60 {
        0 => 0,
        8 => 3,
        9 => 4,
        10 => 5,
        // 保留编码不具备可归类的分页层级；样本仍由完整认证档判定，反馈仅不记覆盖桶。
        _ => return feature,
    };
    let status = bits(&pre["mstatus"]["struct"]["bits"], 64).unwrap();
    let machine = if status & (1 << 17) != 0 {
        match (status >> 11) & 3 {
            0 | 1 => false,
            3 => true,
            _ => panic!("mstatus.MPP 为保留值"),
        }
    } else {
        match pre["cur_privilege"]["enum"].as_str().unwrap() {
            "User" | "Supervisor" => false,
            "Machine" => true,
            privilege => panic!("不支持的特权级：{privilege}"),
        }
    };
    if levels == 0 || machine || !is_canonical(va, 12 + 9 * levels) {
        return feature;
    }

    let root = (satp & ((1 << 44) - 1)) << 12;
    let memory = memory(&sample.pre_memory).unwrap();
    let regions = pre.get("pma_regions").map(|pma| pma["list"].as_array().expect("PMA 区域必须为列表"));
    let access_fault = match instruction.access {
        Access::Load => 5,
        Access::Store => 7,
    };
    let mut entries = Vec::with_capacity(levels * 2);
    let mut page_vas = vec![va];
    if (va & 0xfff) + instruction.width > 4096 {
        page_vas.push(va.wrapping_add(4096 - (va & 0xfff)));
    }
    let fault_tval = memory_cause(&sample.result).filter(|&cause| cause != 0).map(|_| {
        bits(&sample.result["value"]["struct"]["tuple#%bv64_%union zExceptionType0"], 64)
            .expect("访存异常地址必须为具体 64 位值")
    });
    for page_va in page_vas {
        let stop_after_page = fault_tval == Some(page_va);
        if !is_canonical(page_va, 12 + 9 * levels) {
            if stop_after_page {
                break;
            }
            continue;
        }
        let mut table = root;
        for level in (0..levels).rev() {
            let address = pte_address(table, page_va, level);
            let no_bytes = || (0..8).all(|offset| !memory.contains_key(&(address + offset)));
            let readable = regions.map_or_else(
                || !no_bytes(),
                |regions| {
                    regions
                        .iter()
                        .find_map(|value| {
                            let region = &value["struct"];
                            let base = bits(&region["base"], 64).unwrap();
                            let end = u128::from(base) + u128::from(bits(&region["size"], 64).unwrap());
                            (base <= address && u128::from(address) + 8 <= end && end <= 1 << 64).then(|| {
                                region["attributes"]["struct"]["readable"]["bool"]
                                    .as_bool()
                                    .expect("PMA readable 必须为布尔值")
                            })
                        })
                        .unwrap_or(false)
                },
            );
            if !readable {
                assert!(no_bytes(), "PMA 拒绝读取的 PTE 地址出现在 pre_memory：{address:#x}");
                break;
            }
            let value = match read_word(&memory, address) {
                Ok(value) => value,
                // 访问异常可以在实际读取之前结束遍历，例如 PTE 位于不能用于页表的设备区域。
                Err(_)
                    if no_bytes()
                        && matches!(memory_cause(&sample.result), Some(cause) if cause == access_fault || cause == 4 || cause == 6) =>
                {
                    break
                }
                Err(error) => panic!("无法读取 {level} 级 PTE：{error}"),
            };
            let pte = RiscvPte { bits: value };
            let (invalid, nonleaf) = isa.pte_kind(&pte, level, menvcfg);
            let ppn = pte_ppn(&pte);
            entries.push((level, table, value, ppn));
            if invalid || !nonleaf {
                break;
            }
            table = ppn << 12;
        }
        if stop_after_page {
            break;
        }
    }

    let ppn_potential = if platform.is_some() { 6 } else { 9 };
    let mut potential_levels = BTreeSet::new();
    for &(level, _, value, ppn) in &entries {
        for (field, shift, width) in FIELDS {
            let bucket = (value >> shift) & ((1 << width) - 1);
            feature.buckets.insert(format!(r#"[{level},"{field}",{bucket}]"#));
        }
        let bucket = ppn_bucket(&entries, root, ppn, platform);
        feature.buckets.insert(format!(r#"[{level},"PPN","{bucket}"]"#));
        if potential_levels.insert(level) {
            feature.potential += FIELDS.iter().map(|&(_, _, width)| 1 << width).sum::<usize>() + ppn_potential;
        }
    }
    feature
}

#[cfg(test)]
#[path = "feedback/tests.rs"]
mod tests;
