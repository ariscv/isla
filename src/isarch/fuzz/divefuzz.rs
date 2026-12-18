//! DiveFuzz (CCS'25) StatefulXORCache dynamic writeback/execution-result hash diversity feedback
//! (strictly feature-gated behind `--features fuzz-divefuzz`).
//!
//! Implements DiveFuzz's `StatefulXORCache`:
//! 1. `DiveFuzzMode` (`off` / `only` / `hybrid`) CLI switch;
//! 2. Deterministic rolling XOR-folded state-diversity hashes over `(op/clause/PC context, writeback/outcome)`
//!    observations extracted from executed architectural samples and hardware/difftest observations;
//! 3. Global seen XOR hash tracking, per-class/per-seed novelty counts, redundant-writeback filtering,
//!    and diversity-weighted energy scheduling / dampening.

use isla_lib::executor::samples::Sample;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashSet},
    str::FromStr,
};

/// DiveFuzz execution feedback mode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DiveFuzzMode {
    /// Complete no-op; zero behavioral difference from compiling without `fuzz-divefuzz`.
    #[default]
    Off,
    /// Uses `StatefulXORCache` diversity novelty as the primary feedback signal for corpus
    /// admission and energy scheduling (while keeping bug detection/oracle intact).
    Only,
    /// Combines IsArchFuzz's native feedback with `StatefulXORCache` (admits candidates that
    /// achieve EITHER native feedback novelty OR novel XOR-cache state diversity, and applies
    /// diversity-weighted energy boost / redundant-writeback dampening).
    Hybrid,
}

impl DiveFuzzMode {
    pub fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }

    pub fn is_only(self) -> bool {
        matches!(self, Self::Only)
    }

    pub fn is_hybrid(self) -> bool {
        matches!(self, Self::Hybrid)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Only => "only",
            Self::Hybrid => "hybrid",
        }
    }
}

impl FromStr for DiveFuzzMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "off" => Ok(Self::Off),
            "only" => Ok(Self::Only),
            "hybrid" => Ok(Self::Hybrid),
            other => Err(format!("--fuzz-divefuzz-mode 必须为 off、only 或 hybrid，收到 {other:?}")),
        }
    }
}

/// Result of evaluating a single executed candidate against `StatefulXORCache`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DiveFuzzOutcome {
    /// Number of newly discovered unique XOR-folded state-diversity hashes.
    pub novel_hashes: usize,
    /// Total XOR-folded hashes emitted by this candidate execution.
    pub total_hashes: usize,
    /// True if this execution yielded zero novel XOR hashes (redundant writeback/outcome).
    pub redundant: bool,
}

/// Deterministic SplitMix64 finalizer for hash mixing.
#[inline]
fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Deterministic 64-bit FNV-1a hash over a byte slice.
#[inline]
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Deterministic hash of an arbitrary `serde_json::Value` (maps in `serde_json` default to `BTreeMap`,
/// so key traversal order is deterministic).
fn hash_json_value(val: &Value) -> u64 {
    match val {
        Value::Null => mix64(0x1001),
        Value::Bool(b) => mix64(0x2002 ^ u64::from(*b)),
        Value::Number(n) => {
            if let Some(u) = n.as_u64() {
                mix64(0x3003 ^ u)
            } else if let Some(i) = n.as_i64() {
                mix64(0x3004 ^ (i as u64))
            } else {
                mix64(0x3005 ^ fnv1a_64(n.to_string().as_bytes()))
            }
        }
        Value::String(s) => mix64(0x4004 ^ fnv1a_64(s.as_bytes())),
        Value::Array(items) => {
            let mut acc = mix64(0x5005 ^ (items.len() as u64));
            for (idx, item) in items.iter().enumerate() {
                acc = mix64(acc ^ hash_json_value(item).rotate_left(((idx as u32) * 11) & 63));
            }
            acc
        }
        Value::Object(map) => {
            let mut acc = mix64(0x6006 ^ (map.len() as u64));
            for (k, v) in map {
                let kh = fnv1a_64(k.as_bytes());
                let vh = hash_json_value(v);
                acc = mix64(acc ^ mix64(kh ^ vh.rotate_left(17)));
            }
            acc
        }
    }
}

/// Extract a bitvector value as `u64` if `val` encodes a `{"bits": "..."}` or
/// `{"struct": {"bits": {"bits": "..."}}}` bitstring (matching Isla's sample schema).
fn read_bitvec_u64(val: &Value) -> Option<u64> {
    let s = val
        .get("bits")
        .and_then(Value::as_str)
        .or_else(|| {
            val.get("struct")
                .and_then(|st| st.get("bits"))
                .and_then(|b| b.get("bits"))
                .and_then(Value::as_str)
        })?;
    if s.is_empty() || s.len() > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    u64::from_str_radix(s, 2).ok()
}

/// Deterministic fingerprint of a register value.
fn fingerprint_reg_value(val: &Value) -> u64 {
    read_bitvec_u64(val).unwrap_or_else(|| hash_json_value(val))
}

/// Extract the `(context_hash, writeback_observations)` for a single executed candidate.
///
/// Each element in the returned vector is a `(tag_hash, value_hash)` pair representing an
/// observable writeback or execution outcome (register/CSR writeback delta, memory write,
/// retired/trap outcome, hardware/NEMU `retired_poststate`, shadow topology).
fn extract_execution_observations(
    sample: &Sample,
    judged: Option<&Value>,
    observed: Option<&Value>,
) -> (u64, Vec<(u64, u64)>) {
    // Prefer the judged concrete sample if available, because uncertified samples clear
    // `post_registers` / `post_memory` / `result` prior to classification.
    let concrete_sample: Option<Sample> = judged
        .and_then(|row| row.get("sample"))
        .and_then(|s| serde_json::from_value::<Sample>(s.clone()).ok());
    let s = concrete_sample.as_ref().unwrap_or(sample);

    // 1. Instruction / clause / PC context hash
    let clause_h = fnv1a_64(s.clause_id.as_bytes());
    let enc_h = s
        .pre_registers
        .get("$encoding")
        .map(fingerprint_reg_value)
        .unwrap_or(0);
    let pre_pc = s
        .pre_registers
        .get("PC")
        .or_else(|| s.pre_registers.get("pc"))
        .map(fingerprint_reg_value)
        .unwrap_or(0);
    let context_hash = mix64(clause_h ^ s.path_signature.rotate_left(13) ^ enc_h.rotate_left(29) ^ pre_pc.rotate_left(7));

    let mut obs: Vec<(u64, u64)> = Vec::new();

    // 2. Architectural register/CSR writebacks (delta against pre_registers when present)
    // BTreeMap iteration is deterministic.
    for (reg, post_val) in &s.post_registers {
        let changed = match s.pre_registers.get(reg) {
            Some(pre_val) => pre_val != post_val,
            None => true,
        };
        if changed {
            let tag = mix64(0x0100_0001 ^ fnv1a_64(reg.as_bytes()));
            let val_h = fingerprint_reg_value(post_val);
            obs.push((tag, val_h));
        }
    }

    // 3. Architectural memory writebacks
    if !s.post_memory.is_empty() {
        let pre_mem: BTreeMap<u64, Option<u8>> =
            s.pre_memory.iter().map(|c| (c.address, c.value)).collect();
        for cell in &s.post_memory {
            let changed = pre_mem.get(&cell.address).copied().flatten() != cell.value;
            if changed {
                let tag = mix64(0x0200_0002 ^ cell.address);
                let val_h = mix64(u64::from(cell.value.unwrap_or(0)) ^ ((cell.bytes as u64) << 48));
                obs.push((tag, val_h));
            }
        }
    }

    // 4. Architectural execution outcome (Retired / Trap / writeback checks)
    if !s.result.is_null() {
        obs.push((mix64(0x0300_0003), hash_json_value(&s.result)));
    }
    if !s.ret_val.is_empty() {
        obs.push((mix64(0x0300_0004), fnv1a_64(s.ret_val.as_bytes())));
    }
    for reg in &s.checks.written_registers {
        let val_h = s.post_registers.get(reg).map(fingerprint_reg_value).unwrap_or(0);
        obs.push((mix64(0x0300_0005 ^ fnv1a_64(reg.as_bytes())), val_h));
    }
    for &addr in &s.checks.written_memory {
        obs.push((mix64(0x0300_0006), addr));
    }
    if let Some(shadow) = &s.shadow {
        let shadow_h = mix64(
            fnv1a_64(format!("{:?}", shadow.topology).as_bytes())
                ^ ((shadow.fallthrough.len() as u64) << 16)
                ^ ((shadow.untaken_target.len() as u64) << 32),
        );
        obs.push((mix64(0x0300_0008), shadow_h));
    }

    // 5. Dynamic hardware / difftest observations (DUT & REF outcomes + retired_poststate writebacks)
    if let Some(hw) = observed {
        for (side_idx, side_key) in [(0u64, "dut"), (1u64, "reference")] {
            if let Some(side) = hw.get(side_key) {
                if let Some(outcome) = side.get("outcome") {
                    obs.push((mix64(0x0400_0001 ^ side_idx), hash_json_value(outcome)));
                }
                if let Some(fc) = side.get("failed_check").filter(|v| !v.is_null()) {
                    obs.push((mix64(0x0400_0002 ^ side_idx), hash_json_value(fc)));
                }
                if let Some(words) = side.get("retired_poststate").and_then(Value::as_array) {
                    for (word_idx, word) in words.iter().enumerate() {
                        let tag = mix64(0x0400_0100 ^ (side_idx << 32) ^ (word_idx as u64));
                        obs.push((tag, hash_json_value(word)));
                    }
                }
            }
        }
        if let Some(dut_cause) = hw.get("dut_cause").and_then(Value::as_u64) {
            obs.push((mix64(0x0400_0003), dut_cause));
        }
        if let Some(ref_cause) = hw.get("ref_cause").and_then(Value::as_u64) {
            obs.push((mix64(0x0400_0004), ref_cause));
        }
    }

    // Fallback: if no explicit post-state or hardware writebacks were present (e.g. hardware_only
    // sample before difftest), fold pre-register operand fingerprint so every execution still yields
    // a deterministic state hash.
    if obs.is_empty() {
        for (reg, pre_val) in &s.pre_registers {
            if reg.starts_with('x') || reg.starts_with('f') || reg == "$encoding" {
                let tag = mix64(0x0500_0001 ^ fnv1a_64(reg.as_bytes()));
                obs.push((tag, fingerprint_reg_value(pre_val)));
            }
        }
    }

    (context_hash, obs)
}

/// DiveFuzz's `StatefulXORCache` tracking dynamic writeback/execution-result hash diversity.
#[derive(Debug, Default)]
pub struct StatefulXORCache {
    seen_hashes: HashSet<u64>,
    total_evaluated: u64,
    total_novel_hashes: u64,
    redundant_filtered: u64,
    novel_admitted: u64,
    per_class_novel: BTreeMap<usize, u64>,
    per_class_redundant: BTreeMap<usize, u64>,
    per_seed_novel: BTreeMap<(usize, usize), u64>,
}

impl StatefulXORCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Observe an executed candidate, compute its rolling XOR-folded state-diversity hashes,
    /// update global and per-class/per-seed counters, and return novelty/redundancy outcome.
    pub fn observe(
        &mut self,
        sample: &Sample,
        judged: Option<&Value>,
        observed: Option<&Value>,
        class_idx: Option<usize>,
        parent_entry: Option<(usize, usize)>,
    ) -> DiveFuzzOutcome {
        let (context_hash, observations) = extract_execution_observations(sample, judged, observed);
        self.observe_pairs(context_hash, &observations, class_idx, parent_entry)
    }

    /// Core rolling XOR-folding algorithm over `(tag_hash, value_hash)` pairs.
    pub fn observe_pairs(
        &mut self,
        context_hash: u64,
        observations: &[(u64, u64)],
        class_idx: Option<usize>,
        parent_entry: Option<(usize, usize)>,
    ) -> DiveFuzzOutcome {
        self.total_evaluated += 1;

        let mut rolling_xor: u64 = mix64(context_hash);
        let mut novel_hashes = 0usize;
        let mut total_hashes = 0usize;

        for (step, &(tag_h, val_h)) in observations.iter().enumerate() {
            let obs_h = mix64(tag_h ^ mix64(val_h));
            let step_h = mix64(context_hash ^ obs_h);
            rolling_xor ^= step_h.rotate_left(((step as u32) * 7) & 63);
            let stateful_hash = mix64(rolling_xor ^ step_h);
            total_hashes += 1;
            if self.seen_hashes.insert(stateful_hash) {
                novel_hashes += 1;
            }
        }

        // Final execution-level folded XOR signature
        let final_hash = mix64(context_hash ^ rolling_xor ^ ((observations.len() as u64) << 1));
        total_hashes += 1;
        if self.seen_hashes.insert(final_hash) {
            novel_hashes += 1;
        }

        let redundant = novel_hashes == 0;
        if redundant {
            self.redundant_filtered += 1;
            if let Some(c) = class_idx {
                *self.per_class_redundant.entry(c).or_default() += 1;
            }
        } else {
            self.total_novel_hashes += novel_hashes as u64;
            if let Some(c) = class_idx {
                *self.per_class_novel.entry(c).or_default() += novel_hashes as u64;
            }
            if let Some(pe) = parent_entry {
                *self.per_seed_novel.entry(pe).or_default() += novel_hashes as u64;
            }
        }

        DiveFuzzOutcome { novel_hashes, total_hashes, redundant }
    }

    /// Record that a candidate with novel XOR hashes was admitted to the corpus.
    pub fn record_admitted(&mut self) {
        self.novel_admitted += 1;
    }

    /// Diversity-weighted scheduling score for `DiveFuzzMode::Only` (replaces model coverage score).
    /// Always returns a finite positive `f64` suitable for `FeedbackScheduler`.
    pub fn class_energy(&self, class_idx: usize) -> f64 {
        let novel = self.per_class_novel.get(&class_idx).copied().unwrap_or(0) as f64;
        let redundant = self.per_class_redundant.get(&class_idx).copied().unwrap_or(0) as f64;
        // Boost classes that produce novel writeback hashes; dampen classes that yield redundant writebacks.
        let boost = 1.0 + (novel.min(32.0) / 8.0); // [1.0, 5.0]
        let dampen = 1.0 / (1.0 + (redundant / 8.0)); // (0, 1.0]
        (boost * dampen).max(0.125)
    }

    /// Diversity-weighted energy multiplier for `DiveFuzzMode::Hybrid`.
    /// Boosts classes with high XOR-hash novelty and dampens classes dominated by redundant writebacks.
    pub fn class_energy_multiplier(&self, class_idx: usize) -> f64 {
        let novel = self.per_class_novel.get(&class_idx).copied().unwrap_or(0) as f64;
        let redundant = self.per_class_redundant.get(&class_idx).copied().unwrap_or(0) as f64;
        if novel == 0.0 && redundant == 0.0 {
            return 1.0;
        }
        let novelty_ratio = (novel + 1.0) / (novel + redundant + 1.0);
        // Range: [0.5, 2.0]
        (0.5 + 1.5 * novelty_ratio).clamp(0.5, 2.0)
    }

    pub fn unique_xor_hashes(&self) -> usize {
        self.seen_hashes.len()
    }

    #[allow(dead_code)]
    pub fn total_evaluated(&self) -> u64 {
        self.total_evaluated
    }

    #[allow(dead_code)]
    pub fn total_novel_hashes(&self) -> u64 {
        self.total_novel_hashes
    }

    #[allow(dead_code)]
    pub fn redundant_filtered(&self) -> u64 {
        self.redundant_filtered
    }

    #[allow(dead_code)]
    pub fn novel_admitted(&self) -> u64 {
        self.novel_admitted
    }

    #[allow(dead_code)]
    pub fn seed_novel_count(&self, parent_entry: (usize, usize)) -> u64 {
        self.per_seed_novel.get(&parent_entry).copied().unwrap_or(0)
    }

    /// Telemetry snapshot written into `feedback-summary.json` when DiveFuzz is enabled.
    pub fn telemetry_json(&self, mode: DiveFuzzMode) -> Value {
        json!({
            "divefuzz_mode": mode.as_str(),
            "divefuzz_unique_xor_hashes": self.unique_xor_hashes(),
            "divefuzz_total_evaluated": self.total_evaluated,
            "divefuzz_total_novel_hashes": self.total_novel_hashes,
            "divefuzz_redundant_filtered": self.redundant_filtered,
            "divefuzz_novel_admitted": self.novel_admitted,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::executor::samples::{ExpectedStateChecks, Sample};
    use std::collections::BTreeMap;

    fn make_sample(clause: &str, x1_pre: u64, x1_post: u64, x2_post: u64) -> Sample {
        let mut pre_registers = BTreeMap::new();
        pre_registers.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x0020_80b3u32)}));
        pre_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre_registers.insert("x1".into(), json!({"bits": format!("{:064b}", x1_pre)}));
        pre_registers.insert("x2".into(), json!({"bits": format!("{:064b}", 0u64)}));

        let mut post_registers = BTreeMap::new();
        post_registers.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        post_registers.insert("x1".into(), json!({"bits": format!("{:064b}", x1_post)}));
        post_registers.insert("x2".into(), json!({"bits": format!("{:064b}", x2_post)}));

        Sample {
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 1,
            mode: "fuzz".into(),
            clause_id: clause.into(),
            path_signature: 42,
            class_id: Some(0),
            truncated: false,
            pre_registers,
            pre_memory: Vec::new(),
            post_registers,
            post_memory: Vec::new(),
            result: json!({"ctor": "RETIRE_SUCCESS"}),
            ret_val: "RETIRE_SUCCESS".into(),
            isa_state: BTreeMap::new(),
            checks: ExpectedStateChecks::default(),
            shadow: None,
        }
    }

    #[test]
    fn divefuzz_mode_parses_cli_values() {
        assert_eq!("off".parse::<DiveFuzzMode>().unwrap(), DiveFuzzMode::Off);
        assert_eq!("only".parse::<DiveFuzzMode>().unwrap(), DiveFuzzMode::Only);
        assert_eq!("hybrid".parse::<DiveFuzzMode>().unwrap(), DiveFuzzMode::Hybrid);
        assert_eq!("HYBRID".parse::<DiveFuzzMode>().unwrap(), DiveFuzzMode::Hybrid);
        assert!("invalid".parse::<DiveFuzzMode>().is_err());

        assert!(!DiveFuzzMode::Off.is_enabled());
        assert!(DiveFuzzMode::Only.is_enabled() && DiveFuzzMode::Only.is_only() && !DiveFuzzMode::Only.is_hybrid());
        assert!(
            DiveFuzzMode::Hybrid.is_enabled() && !DiveFuzzMode::Hybrid.is_only() && DiveFuzzMode::Hybrid.is_hybrid()
        );
    }

    #[test]
    fn stateful_xor_cache_detects_novelty_and_filters_redundancy() {
        let mut cache = StatefulXORCache::new();
        let s1 = make_sample("RTYPE", 1, 10, 0);

        // First observation of s1 must be novel
        let out1 = cache.observe(&s1, None, None, Some(0), Some((0, 0)));
        assert!(out1.novel_hashes > 0);
        assert!(!out1.redundant);
        assert_eq!(cache.redundant_filtered(), 0);
        assert_eq!(cache.unique_xor_hashes(), out1.novel_hashes);

        // Repeating identical execution must be flagged redundant
        let out2 = cache.observe(&s1, None, None, Some(0), Some((0, 0)));
        assert_eq!(out2.novel_hashes, 0);
        assert!(out2.redundant);
        assert_eq!(cache.redundant_filtered(), 1);
        assert_eq!(cache.unique_xor_hashes(), out1.novel_hashes);

        // Distinct writeback value produces novel XOR hashes
        let s2 = make_sample("RTYPE", 1, 99, 0);
        let out3 = cache.observe(&s2, None, None, Some(0), Some((0, 0)));
        assert!(out3.novel_hashes > 0);
        assert!(!out3.redundant);
        assert!(cache.unique_xor_hashes() > out1.novel_hashes);
        assert!(cache.seed_novel_count((0, 0)) > out1.novel_hashes as u64);
    }

    #[test]
    fn stateful_xor_cache_incorporates_difftest_retired_poststate() {
        let mut cache = StatefulXORCache::new();
        let s1 = make_sample("RTYPE", 1, 10, 0);
        let hw1 = json!({
            "dut": {"outcome": {"kind": "retired"}, "retired_poststate": [0x1111, 0x2222]},
            "reference": {"outcome": {"kind": "retired"}, "retired_poststate": [0x1111, 0x2222]},
        });
        let hw2 = json!({
            "dut": {"outcome": {"kind": "retired"}, "retired_poststate": [0x1111, 0x3333]},
            "reference": {"outcome": {"kind": "retired"}, "retired_poststate": [0x1111, 0x3333]},
        });

        let o1 = cache.observe(&s1, None, Some(&hw1), Some(0), None);
        assert!(o1.novel_hashes > 0);
        let o1_dup = cache.observe(&s1, None, Some(&hw1), Some(0), None);
        assert!(o1_dup.redundant);
        // Same sample, different hardware retired_poststate -> novel!
        let o2 = cache.observe(&s1, None, Some(&hw2), Some(0), None);
        assert!(o2.novel_hashes > 0);
        assert!(!o2.redundant);
    }

    #[test]
    fn stateful_xor_cache_energy_boosts_novel_and_dampens_redundant() {
        let mut cache = StatefulXORCache::new();
        let s_a1 = make_sample("RTYPE", 1, 10, 0);
        let s_a2 = make_sample("RTYPE", 1, 20, 0);
        let s_b = make_sample("ITYPE", 5, 50, 0);

        // Class 0: high novelty, zero redundancy
        cache.observe(&s_a1, None, None, Some(0), None);
        cache.observe(&s_a2, None, None, Some(0), None);

        // Class 1: 1 novel then 20 redundant executions
        cache.observe(&s_b, None, None, Some(1), None);
        for _ in 0..20 {
            cache.observe(&s_b, None, None, Some(1), None);
        }

        assert!(cache.class_energy(0) > cache.class_energy(1));
        assert!(cache.class_energy_multiplier(0) > cache.class_energy_multiplier(1));
        assert!(cache.class_energy(1) > 0.0 && cache.class_energy(1).is_finite());
        assert!(cache.class_energy_multiplier(1) >= 0.5 && cache.class_energy_multiplier(0) <= 2.0);
    }

    #[test]
    fn stateful_xor_cache_is_deterministic() {
        let samples = [
            make_sample("RTYPE", 0, 1, 2),
            make_sample("RTYPE", 0, 1, 2),
            make_sample("LOAD", 10, 20, 30),
        ];
        let mut c1 = StatefulXORCache::new();
        let mut c2 = StatefulXORCache::new();
        for (i, s) in samples.iter().enumerate() {
            let o1 = c1.observe(s, None, None, Some(i % 2), Some((0, 0)));
            let o2 = c2.observe(s, None, None, Some(i % 2), Some((0, 0)));
            assert_eq!(o1, o2);
        }
        assert_eq!(c1.telemetry_json(DiveFuzzMode::Hybrid), c2.telemetry_json(DiveFuzzMode::Hybrid));
    }
}
