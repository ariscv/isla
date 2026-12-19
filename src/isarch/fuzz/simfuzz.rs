//! SimFuzz (DATE'26, arXiv:2601.11838v1) coverage-free similarity-guided block-level mutation
//! and input-space diversity scheduling (strictly feature-gated behind `--features fuzz-simfuzz`).
//!
//! Faithfully implements SimFuzz's core algorithm:
//! 1. `SimFuzzMode` (`off` / `only` / `hybrid`) CLI switch with strict novelty isolation in `only`;
//! 2. RISC-V 32-bit 4-component instruction similarity (Eq. 1 & Eq. 2):
//!    - Type similarity ($S_{tp}$): encoding format structural layout overlap
//!    - Opcode similarity ($S_{op}$): functional opcode category relatedness
//!    - Sub-semantic similarity ($S_{sm}$): execution unit & operational refinement
//!    - Field similarity ($S_F$): normalized Hamming similarity across funct3/funct7/rd/rs1/rs2/imm
//! 3. Control-Transfer-Instruction (CTI) preserving basic-block segmentation & block similarity
//!    (Sec. III-B-1, Algorithm 1, Fig. 1);
//! 4. Similarity-guided block-level mutation (Algorithm 2) with threshold $T = 0.5$ and retry
//!    budget $R = 8$;
//! 5. `SimFuzzTracker`: coverage-free similarity-guided novelty admission and class energy
//!    scheduling with zero `verilator_cov` / `model_semantic` feedback leakage in `only` mode.

use crate::isarch::isa::{DecodedSimInsn, Isa, RegBank};
use isla_lib::executor::samples::{ExpectedStateChecks, Sample, Terminal};
use rand::RngCore;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, VecDeque},
    str::FromStr,
};

/// Default similarity threshold $T$ from SimFuzz Sec. IV-A-3.
pub const DEFAULT_SIMILARITY_THRESHOLD: f64 = 0.5;
/// Default per-block retry budget $R$ from SimFuzz Algorithm 2.
pub const DEFAULT_BLOCK_RETRIES: usize = 8;

/// Eq. (1) component weights: $w_1 + w_2 + w_3 + w_4 = 1.0$.
const W_TYPE: f64 = 0.20;
const W_OPCODE: f64 = 0.25;
const W_SUBSEM: f64 = 0.30;
const W_FIELD: f64 = 0.25;

/// Eq. (2) field weights: $\sum_{i \in F} w_i = 1.0$.
/// Bounded anchor bank limits for O(1)-amortized similarity lookup.
const MAX_ANCHORS_PER_CLASS: usize = 64;
const MAX_GLOBAL_ANCHORS: usize = 256;

/// SimFuzz execution mode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SimFuzzMode {
    /// Complete no-op; zero behavioral difference from compiling without `fuzz-simfuzz`.
    #[default]
    Off,
    /// Pure SimFuzz (DATE'26): coverage-free similarity-guided block-level mutation,
    /// similarity-only novelty admission, and similarity-only class scheduling (zero
    /// `verilator_cov` / `model_semantic` feedback leak).
    Only,
    /// Combined IsArchFuzz + SimFuzz: preserves full Isla DAG/SMT/Shadow/coverage pipeline
    /// while interleaving SimFuzz block-level mutations, additive similarity novelty, and
    /// similarity-modulated class energy.
    Hybrid,
}

impl SimFuzzMode {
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

    /// Combines native feedback novelty (`model_semantic` / `verilator_cov`) with SimFuzz
    /// input-space similarity novelty according to the active mode:
    /// - `Off`: preserves native coverage untouched;
    /// - `Only`: isolates admission/credit strictly to SimFuzz novelty (zero coverage leakage);
    /// - `Hybrid`: combines both native and SimFuzz novelty.
    pub fn combine_novelty(self, native_coverage: usize, simfuzz_novel: usize) -> usize {
        match self {
            Self::Off => native_coverage,
            Self::Only => simfuzz_novel,
            Self::Hybrid => native_coverage + simfuzz_novel,
        }
    }
}

impl FromStr for SimFuzzMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "off" => Ok(Self::Off),
            "only" => Ok(Self::Only),
            "hybrid" => Ok(Self::Hybrid),
            other => Err(format!("--fuzz-simfuzz-mode 必须为 off、only 或 hybrid，收到 {other:?}")),
        }
    }
}

/// Returns true iff `word` is a Control Transfer Instruction (CTI) according to `isa`.
pub fn is_cti(word: u64, isa: &dyn Isa) -> bool {
    isa.decode_simfuzz_word(word).is_some_and(|d| d.is_cti)
}

/// Type similarity $S_{tp}(I_a, I_b)$ via encoding layout field-mask Jaccard overlap.
fn type_similarity(a: &DecodedSimInsn, b: &DecodedSimInsn) -> f64 {
    if a.format_id == b.format_id {
        return if a.format_field_mask == 0 { 0.5 } else { 1.0 };
    }
    let union = (a.format_field_mask | b.format_field_mask).count_ones();
    if union == 0 {
        0.0
    } else {
        (a.format_field_mask & b.format_field_mask).count_ones() as f64 / union as f64
    }
}

/// Opcode similarity $S_{op}(I_a, I_b)$.
fn opcode_similarity(a: &DecodedSimInsn, b: &DecodedSimInsn) -> f64 {
    if a.opcode == b.opcode {
        1.0
    } else if a.category_id == b.category_id && a.category_id != 0 {
        0.5
    } else {
        0.0
    }
}

/// Sub-semantic similarity $S_{sm}(I_a, I_b)$ modeled across processor execution units.
fn sub_semantic_similarity(a: &DecodedSimInsn, b: &DecodedSimInsn) -> f64 {
    if a.unit_id != b.unit_id || a.unit_id == 0 {
        return 0.0;
    }
    let mut score = 0.5;
    if a.sub_op_id == b.sub_op_id {
        score += 0.3;
    }
    if a.is_word_or_single == b.is_word_or_single {
        score += 0.2;
    }
    score
}

/// Normalized Hamming similarity $1 - H(x, y) = 1 - \text{HammingDist}(x, y) / \text{bits}$.
#[inline]
fn norm_hamming_sim(x: u64, y: u64, bits: u32) -> f64 {
    debug_assert!(bits > 0 && bits <= 64);
    let mask = if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let dist = ((x ^ y) & mask).count_ones();
    1.0 - (dist as f64 / bits as f64)
}

/// Field-level similarity $S_F(I_a, I_b)$ (SimFuzz Eq. 2), computed over ISA-provided field descriptors.
fn field_similarity(a: &DecodedSimInsn, b: &DecodedSimInsn, fallback_bits: u32) -> f64 {
    if a.fields.is_empty() || a.fields.len() != b.fields.len() {
        return norm_hamming_sim(a.raw, b.raw, fallback_bits);
    }
    let mut weight_sum = 0u32;
    let mut weighted_sim = 0.0;
    for (fa, fb) in a.fields.iter().zip(&b.fields) {
        let bits = fa.bits.min(fb.bits).max(1) as u32;
        let w = u32::from(fa.weight_milli);
        weight_sum = weight_sum.saturating_add(w);
        weighted_sim += (w as f64) * norm_hamming_sim(fa.value, fb.value, bits);
    }
    if weight_sum == 0 {
        norm_hamming_sim(a.raw, b.raw, fallback_bits)
    } else {
        weighted_sim / (weight_sum as f64)
    }
}

/// 4-component instruction similarity $S(I_a, I_b) \in [0.0, 1.0]$ (SimFuzz Eq. 1).
pub fn instruction_similarity(a: u64, b: u64, isa: &dyn Isa) -> f64 {
    if a == b {
        return 1.0;
    }
    let fallback_bits = isa.simfuzz_insn_width_bits().unwrap_or(64).clamp(1, 64);
    let (Some(da), Some(db)) = (isa.decode_simfuzz_word(a), isa.decode_simfuzz_word(b)) else {
        return norm_hamming_sim(a, b, fallback_bits);
    };
    let sim = W_TYPE * type_similarity(&da, &db)
        + W_OPCODE * opcode_similarity(&da, &db)
        + W_SUBSEM * sub_semantic_similarity(&da, &db)
        + W_FIELD * field_similarity(&da, &db, fallback_bits);
    sim.clamp(0.0, 1.0)
}

/// Segments an instruction stream into basic blocks terminated by Control Transfer
/// Instructions (CTIs), per SimFuzz Sec. III-B-1.
pub fn segment_into_blocks(insns: &[u64], isa: &dyn Isa) -> Vec<Vec<u64>> {
    let mut blocks = Vec::new();
    let mut current = Vec::new();
    for &word in insns {
        current.push(word);
        if is_cti(word, isa) {
            blocks.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    blocks
}

/// Block-level mutation similarity `BlockSimilarity(B_1, B_2)` (SimFuzz Alg. 1 & Fig. 1).
pub fn block_similarity(b1: &[u64], b2: &[u64], isa: &dyn Isa) -> f64 {
    let size = b1.len().min(b2.len());
    if size == 0 {
        return 0.0;
    }
    let mut sim_sum = 0.0;
    let mut mutated_count = 0usize;
    for i in 0..size {
        if b1[i] != b2[i] {
            sim_sum += instruction_similarity(b1[i], b2[i], isa);
            mutated_count += 1;
        }
    }
    if mutated_count == 0 {
        if b1.len() == b2.len() {
            1.0
        } else {
            size as f64 / b1.len().max(b2.len()) as f64
        }
    } else {
        (sim_sum / mutated_count as f64).clamp(0.0, 1.0)
    }
}

/// Full-block similarity between two arbitrary corpus blocks (for `SimFuzzTracker` novelty).
pub fn corpus_block_similarity(b1: &[u64], b2: &[u64], isa: &dyn Isa) -> f64 {
    let max_len = b1.len().max(b2.len());
    if max_len == 0 {
        return 1.0;
    }
    let min_len = b1.len().min(b2.len());
    let mut sim_sum = 0.0;
    for i in 0..min_len {
        sim_sum += instruction_similarity(b1[i], b2[i], isa);
    }
    (sim_sum / max_len as f64).clamp(0.0, 1.0)
}

/// Mutates a single non-CTI instruction word via `isa`, guaranteeing the result is non-CTI.
fn mutate_non_cti_word(word: u64, isa: &dyn Isa, rng: &mut impl RngCore) -> u64 {
    isa.mutate_simfuzz_word(word, rng.next_u64(), rng.next_u64(), rng.next_u64())
}

/// Statistics for one similarity-guided block mutation invocation.
#[derive(Clone, Copy, Debug, Default)]
pub struct SimFuzzMutationStats {
    pub blocks_total: usize,
    pub blocks_mutated: usize,
    pub blocks_accepted_below_threshold: usize,
    pub blocks_fallback: usize,
    pub cti_preserved: usize,
    pub mean_block_similarity: f64,
}

/// Runs SimFuzz Algorithm 2 on a single basic block:
/// preserves all CTIs, mutates non-CTI instructions up to `retries` attempts, and accepts
/// the first mutant achieving `block_similarity(block, cand) < threshold`.
pub fn mutate_block_similarity_guided(
    block: &[u64],
    isa: &dyn Isa,
    rng: &mut impl RngCore,
    threshold: f64,
    retries: usize,
) -> (Vec<u64>, f64, bool) {
    let non_cti_positions: Vec<usize> =
        block.iter().enumerate().filter_map(|(i, &w)| (!is_cti(w, isa)).then_some(i)).collect();
    if non_cti_positions.is_empty() {
        return (block.to_vec(), 1.0, false);
    }

    let mut best_block = block.to_vec();
    let mut best_sim = 1.0_f64;
    let attempts = retries.max(1);

    for _ in 0..attempts {
        let mut cand = block.to_vec();
        let count = 1 + ((rng.next_u64() as usize) % non_cti_positions.len());
        for k in 0..count {
            let pos = non_cti_positions[(k + (rng.next_u64() as usize)) % non_cti_positions.len()];
            cand[pos] = mutate_non_cti_word(block[pos], isa, rng);
        }
        let sim = block_similarity(block, &cand, isa);
        if sim < threshold {
            return (cand, sim, true);
        }
        if sim < best_sim {
            best_sim = sim;
            best_block = cand;
        }
    }

    (best_block, best_sim, false)
}

fn read_bitvec(val: &Value) -> Option<(u64, usize, bool)> {
    let (s, wrapped_struct) = if let Some(s) = val.get("bits").and_then(Value::as_str) {
        (s, false)
    } else if let Some(s) =
        val.get("struct").and_then(|st| st.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str)
    {
        (s, true)
    } else {
        return None;
    };
    let width = s.len();
    if width == 0 || width > 64 || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let v = u64::from_str_radix(s, 2).ok()?;
    Some((v, width, wrapped_struct))
}

fn write_bitvec(val: u64, width: usize, wrapped_struct: bool) -> Value {
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    let bits_str = format!("{:0width$b}", val & mask, width = width);
    if wrapped_struct {
        json!({"struct": {"bits": {"bits": bits_str}}})
    } else {
        json!({"bits": bits_str})
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InsnSlot {
    Encoding,
    Fallthrough(usize),
    UntakenTarget(usize),
}

fn extract_sample_insns_with_slots(sample: &Sample, isa: &dyn Isa) -> Vec<(InsnSlot, u64)> {
    let Some(target_bits) = isa.simfuzz_insn_width_bits() else {
        return Vec::new();
    };
    let target_bytes = (target_bits / 8) as usize;
    let mut insns = Vec::new();
    if let Some((bits, width, _)) = sample.pre_registers.get("$encoding").and_then(read_bitvec) {
        if width == target_bits as usize {
            insns.push((InsnSlot::Encoding, bits));
        }
    }
    if let Some(spec) = &sample.shadow {
        for (idx, bytes) in spec.fallthrough.iter().enumerate() {
            if bytes.len() == target_bytes {
                if let Some(w) = isa.encoding_le_bytes_to_word(bytes) {
                    insns.push((InsnSlot::Fallthrough(idx), w));
                }
            }
        }
        for (idx, bytes) in spec.untaken_target.iter().enumerate() {
            if bytes.len() == target_bytes {
                if let Some(w) = isa.encoding_le_bytes_to_word(bytes) {
                    insns.push((InsnSlot::UntakenTarget(idx), w));
                }
            }
        }
    }
    insns
}

/// Extracts the ordered instruction stream from a `Sample` using the ISA's SimFuzz word width
/// (primary `$encoding` + `shadow.fallthrough` + `shadow.untaken_target`).
/// `shadow.prelude` is intentionally excluded so SimFuzz never mutates validated prelude barriers.
pub fn extract_sample_insns(sample: &Sample, isa: &dyn Isa) -> Vec<u64> {
    extract_sample_insns_with_slots(sample, isa).into_iter().map(|(_, w)| w).collect()
}

/// Perturbs 1–2 mutable GPRs in `sample.pre_registers` to diversify data-flow operands
/// (especially useful when the sole instruction in a block is a CTI).
fn perturb_gpr_operands(sample: &mut Sample, isa: &dyn Isa, rng: &mut impl RngCore) -> Vec<Value> {
    let gprs: Vec<String> = sample
        .pre_registers
        .keys()
        .filter(|k| matches!(isa.classify_register(k), Some((RegBank::Gpr, _))) && !isa.is_zero_register(k))
        .cloned()
        .collect();
    if gprs.is_empty() {
        return Vec::new();
    }
    let count = (1 + (rng.next_u64() as usize % 2)).min(gprs.len());
    let mut ops = Vec::with_capacity(count);
    for _ in 0..count {
        let name = &gprs[(rng.next_u64() as usize) % gprs.len()];
        if let Some((old, width, wrapped)) = sample.pre_registers.get(name).and_then(read_bitvec) {
            let new_val = match rng.next_u64() % 4 {
                0 => old ^ (1u64 << (rng.next_u64() % width.max(1) as u64)),
                1 => rng.next_u64(),
                2 => old.wrapping_add((rng.next_u64() % 17).wrapping_sub(8)),
                _ => !old,
            };
            sample.pre_registers.insert(name.clone(), write_bitvec(new_val, width, wrapped));
            ops.push(json!({"simfuzz_reg_op": name, "old": old, "new": new_val}));
        }
    }
    ops
}

/// Applies SimFuzz similarity-guided block-level mutation (Algorithm 2) to a `Sample`.
///
/// - Segments the sample's instructions into CTI-terminated blocks;
/// - Preserves all CTIs verbatim;
/// - Mutates non-CTI instructions up to `retries` attempts until `block_similarity < threshold`;
/// - Writes mutated instructions back into `shadow` and `$encoding`;
/// - When `switch_hardware_only == true`, switches the sample to hardware-only differential mode
///   (`Terminal::SailException { throw_location: "hardware_only" }`, cleared `post_registers`/`checks`) so DUT vs REF validates it.
pub fn apply_simfuzz_block_mutation(
    sample: &mut Sample,
    isa: &dyn Isa,
    rng: &mut impl RngCore,
    threshold: f64,
    retries: usize,
    switch_hardware_only: bool,
) -> (Value, SimFuzzMutationStats) {
    let target_bits = isa.simfuzz_insn_width_bits();
    let slotted_insns = extract_sample_insns_with_slots(sample, isa);
    let orig_insns: Vec<u64> = slotted_insns.iter().map(|&(_, w)| w).collect();
    let mut stats = SimFuzzMutationStats::default();
    let mut ops = Vec::new();

    if let (Some(target_bits), false) = (target_bits, orig_insns.is_empty()) {
        let hex_width = (target_bits as usize).div_ceil(4);
        let blocks = segment_into_blocks(&orig_insns, isa);
        stats.blocks_total = blocks.len();
        let mut mutated_stream = Vec::with_capacity(orig_insns.len());
        let mut sim_sum = 0.0;

        for block in &blocks {
            stats.cti_preserved += block.iter().filter(|&&w| is_cti(w, isa)).count();
            let (mutated_block, sim, accepted) = mutate_block_similarity_guided(block, isa, rng, threshold, retries);
            if mutated_block != *block {
                stats.blocks_mutated += 1;
                if accepted {
                    stats.blocks_accepted_below_threshold += 1;
                } else {
                    stats.blocks_fallback += 1;
                }
            }
            sim_sum += sim;
            mutated_stream.extend(mutated_block);
        }
        stats.mean_block_similarity = sim_sum / blocks.len() as f64;

        // 按提取时记录的原始槽位写回，确保解码失败被跳过的条目保持原值、不发生位置错配。
        for (&(slot, old_word), &new_word) in slotted_insns.iter().zip(mutated_stream.iter()) {
            match slot {
                InsnSlot::Encoding => {
                    if let Some((_, width, wrapped)) = sample.pre_registers.get("$encoding").and_then(read_bitvec) {
                        if new_word != old_word {
                            sample.pre_registers.insert("$encoding".to_owned(), write_bitvec(new_word, width, wrapped));
                            ops.push(json!({
                                "simfuzz_encoding": true,
                                "old": format!("0x{:0hex_width$x}", old_word),
                                "new": format!("0x{:0hex_width$x}", new_word),
                                "mean_block_sim": stats.mean_block_similarity,
                            }));
                        }
                    }
                }
                InsnSlot::Fallthrough(idx) => {
                    if let Some(spec) = sample.shadow.as_mut() {
                        if let Some(bytes) = spec.fallthrough.get_mut(idx) {
                            if let Some(encoded) = isa.encoding_word_to_le_bytes(new_word, target_bits) {
                                *bytes = encoded;
                            }
                        }
                    }
                }
                InsnSlot::UntakenTarget(idx) => {
                    if let Some(spec) = sample.shadow.as_mut() {
                        if let Some(bytes) = spec.untaken_target.get_mut(idx) {
                            if let Some(encoded) = isa.encoding_word_to_le_bytes(new_word, target_bits) {
                                *bytes = encoded;
                            }
                        }
                    }
                }
            }
        }
    }

    if ops.is_empty() || rng.next_u64() % 2 == 0 {
        ops.extend(perturb_gpr_operands(sample, isa, rng));
    }

    if switch_hardware_only {
        // 硬件专用样本失去 Sail 结局，不能证明任何死路径冲刷条件；仅保留已经单独认证的前导屏障。
        let choices = isa.serialization_prelude_candidates(sample);
        if let Some(shadow) = sample.shadow.take() {
            let mut prelude = shadow.prelude;
            if !(1..=6).contains(&prelude.len())
                || isa.validate_prelude(sample, &prelude).is_err()
                || !prelude.iter().all(|bytes| choices.contains(bytes))
            {
                prelude.clear();
            }
            sample.shadow = Some(isla_lib::executor::samples::ShadowSpec {
                prelude,
                topology: "unverified_hardware_only".to_owned(),
                ..Default::default()
            });
        }
        sample.sample_id = 0;
        sample.terminal = Terminal::SailException { throw_location: "hardware_only".to_owned() };
        sample.result = Value::Null;
        sample.ret_val.clear();
        sample.checks = ExpectedStateChecks::default();
        sample.post_registers.clear();
        for cell in &mut sample.post_memory {
            if cell.value.is_none() {
                cell.value = Some(0);
            }
        }
    } else if !ops.is_empty() {
        // ops 只记录主指令编码和通用寄存器变异，两者都会使原活前导证明失效。
        if let Some(spec) = &mut sample.shadow {
            spec.live_prefix.clear();
            spec.main_certified = false;
            spec.live_prefix_certified = false;
            spec.actual_certified = false;
            spec.installed = false;
        }
    }

    (Value::Array(ops), stats)
}

/// Outcome of evaluating an executed sample against `SimFuzzTracker`.
#[derive(Clone, Copy, Debug, Default)]
pub struct SimFuzzOutcome {
    /// `1` if the sample expands the explored input space (`max_sim < threshold`), else `0`.
    pub novel: usize,
    /// Maximum similarity to any existing anchor block in the corpus (`[0.0, 1.0]`).
    #[allow(dead_code)]
    pub max_similarity: f64,
}

#[derive(Clone, Debug, Default)]
struct ClassSimStats {
    anchors: VecDeque<Vec<u64>>,
    executions: usize,
    novel_expansions: usize,
    sum_dissimilarity: f64,
}

/// Coverage-free similarity-guided novelty & class energy tracker for SimFuzz.
///
/// Tracks explored instruction blocks per class and globally, admitting candidates whose
/// maximum similarity to existing anchors is strictly below `threshold` ($T = 0.5$), and
/// scheduling classes purely by their input-space expansion rate and dissimilarity.
#[derive(Clone, Debug)]
pub struct SimFuzzTracker {
    threshold: f64,
    global_anchors: VecDeque<Vec<u64>>,
    per_class: BTreeMap<usize, ClassSimStats>,
    evaluated: usize,
    novel_expansions: usize,
    rejected_redundant: usize,
    admitted: usize,
    sum_max_similarity: f64,
    mutations_accepted: usize,
    mutations_fallback: usize,
    cti_preserved: usize,
}

impl Default for SimFuzzTracker {
    fn default() -> Self {
        Self::new(DEFAULT_SIMILARITY_THRESHOLD)
    }
}

impl SimFuzzTracker {
    pub fn new(threshold: f64) -> Self {
        Self {
            threshold: threshold.clamp(0.05, 0.99),
            global_anchors: VecDeque::new(),
            per_class: BTreeMap::new(),
            evaluated: 0,
            novel_expansions: 0,
            rejected_redundant: 0,
            admitted: 0,
            sum_max_similarity: 0.0,
            mutations_accepted: 0,
            mutations_fallback: 0,
            cti_preserved: 0,
        }
    }

    #[allow(dead_code)]
    pub fn threshold(&self) -> f64 {
        self.threshold
    }

    /// Evaluates an executed `Sample` for coverage-free similarity novelty.
    pub fn observe(&mut self, sample: &Sample, class_idx: Option<usize>, isa: &dyn Isa) -> SimFuzzOutcome {
        let block = extract_sample_insns(sample, isa);
        self.evaluated += 1;

        let max_sim = if block.is_empty() {
            1.0
        } else {
            let class_max = class_idx
                .and_then(|c| self.per_class.get(&c))
                .map(|st| {
                    st.anchors.iter().map(|anchor| corpus_block_similarity(&block, anchor, isa)).fold(0.0_f64, f64::max)
                })
                .unwrap_or(0.0);
            if class_max > 0.0 {
                class_max
            } else {
                self.global_anchors
                    .iter()
                    .map(|anchor| corpus_block_similarity(&block, anchor, isa))
                    .fold(0.0_f64, f64::max)
            }
        };

        let is_novel = !block.is_empty() && (self.global_anchors.is_empty() || max_sim < self.threshold);

        self.sum_max_similarity += max_sim;
        let dissim = (1.0 - max_sim).clamp(0.0, 1.0);

        if is_novel {
            self.novel_expansions += 1;
            if self.global_anchors.len() >= MAX_GLOBAL_ANCHORS {
                self.global_anchors.pop_front();
            }
            self.global_anchors.push_back(block.clone());
        } else {
            self.rejected_redundant += 1;
        }

        if let Some(c) = class_idx {
            let entry = self.per_class.entry(c).or_default();
            entry.executions += 1;
            entry.sum_dissimilarity += dissim;
            if is_novel {
                entry.novel_expansions += 1;
                if entry.anchors.len() >= MAX_ANCHORS_PER_CLASS {
                    entry.anchors.pop_front();
                }
                entry.anchors.push_back(block);
            }
        }

        SimFuzzOutcome { novel: usize::from(is_novel), max_similarity: max_sim }
    }

    pub fn record_admitted(&mut self) {
        self.admitted += 1;
    }

    pub fn record_mutation_stats(&mut self, stats: SimFuzzMutationStats) {
        self.mutations_accepted += stats.blocks_accepted_below_threshold;
        self.mutations_fallback += stats.blocks_fallback;
        self.cti_preserved += stats.cti_preserved;
    }

    /// Pure coverage-free class energy for `SimFuzzMode::Only` scheduling.
    ///
    /// Rewards classes with higher input-space expansion rate and higher mean dissimilarity,
    /// without consulting any coverage metric (`verilator_cov` or `model_semantic`).
    pub fn class_energy(&self, class_idx: usize) -> f64 {
        let Some(st) = self.per_class.get(&class_idx) else {
            return 1.5;
        };
        if st.executions == 0 {
            return 1.5;
        }
        let expansion_rate = (st.novel_expansions as f64 + 1.0) / (st.executions as f64 + 2.0);
        let mean_dissim = st.sum_dissimilarity / st.executions as f64;
        (expansion_rate * (1.0 + mean_dissim) * 2.0).clamp(0.25, 4.0)
    }

    /// Bounded class energy multiplier in `[0.5, 2.0]` for `SimFuzzMode::Hybrid`.
    pub fn class_energy_multiplier(&self, class_idx: usize) -> f64 {
        let Some(st) = self.per_class.get(&class_idx) else {
            return 1.0;
        };
        if st.executions == 0 {
            return 1.0;
        }
        let expansion_rate = (st.novel_expansions as f64 + 1.0) / (st.executions as f64 + 2.0);
        (0.5 + 1.5 * expansion_rate).clamp(0.5, 2.0)
    }

    /// Telemetry snapshot written to `feedback-summary.json`.
    pub fn telemetry_json(&self, mode: SimFuzzMode) -> Value {
        let mean_max_sim = if self.evaluated == 0 { 0.0 } else { self.sum_max_similarity / self.evaluated as f64 };
        json!({
            "simfuzz_mode": mode.as_str(),
            "simfuzz_threshold": self.threshold,
            "simfuzz_evaluated": self.evaluated,
            "simfuzz_novel_expansions": self.novel_expansions,
            "simfuzz_rejected_redundant": self.rejected_redundant,
            "simfuzz_admitted": self.admitted,
            "simfuzz_mean_max_similarity": (mean_max_sim * 10000.0).round() / 10000.0,
            "simfuzz_mutations_accepted": self.mutations_accepted,
            "simfuzz_mutations_fallback": self.mutations_fallback,
            "simfuzz_cti_preserved": self.cti_preserved,
            "simfuzz_global_anchors": self.global_anchors.len(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::executor::samples::ShadowSpec;
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    fn sample_with_insns(encoding: u32, prelude: Vec<u32>, fallthrough: Vec<u32>) -> Sample {
        let mut sample: Sample = serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "merge",
            "path_signature": 42,
            "class_id": 0,
            "truncated": false,
            "pre_registers": {
                "$encoding": {"bits": format!("{:032b}", encoding)},
                "x1": {"bits": format!("{:064b}", 0x1234u64)},
                "x2": {"bits": format!("{:064b}", 0x5678u64)}
            },
            "post_registers": {
                "x1": {"bits": format!("{:064b}", 0x9999u64)}
            },
            "isa_state": {},
            "pre_memory": [],
            "post_memory": [],
            "result": {"unit": true},
            "ret_val": "()"
        }))
        .unwrap();
        if !prelude.is_empty() || !fallthrough.is_empty() {
            sample.shadow = Some(ShadowSpec {
                topology: "fallthrough".to_owned(),
                prelude: prelude.into_iter().map(|w| w.to_le_bytes().to_vec()).collect(),
                fallthrough: fallthrough.into_iter().map(|w| w.to_le_bytes().to_vec()).collect(),
                untaken_target: Vec::new(),
                ..Default::default()
            });
        }
        sample
    }

    #[test]
    fn simfuzz_mode_parsing_and_default() {
        assert_eq!(SimFuzzMode::default(), SimFuzzMode::Off);
        assert!(!SimFuzzMode::Off.is_enabled());
        assert_eq!("off".parse::<SimFuzzMode>().unwrap(), SimFuzzMode::Off);
        assert_eq!("ONLY".parse::<SimFuzzMode>().unwrap(), SimFuzzMode::Only);
        assert_eq!("Hybrid".parse::<SimFuzzMode>().unwrap(), SimFuzzMode::Hybrid);
        assert!("invalid".parse::<SimFuzzMode>().is_err());
        assert!(SimFuzzMode::Only.is_only());
        assert!(SimFuzzMode::Hybrid.is_hybrid());
    }

    #[test]
    fn simfuzz_only_isolates_novelty_from_native_coverage() {
        // Off preserves native coverage untouched
        assert_eq!(SimFuzzMode::Off.combine_novelty(7, 1), 7);
        // Only discards native coverage (verilator_cov / model_semantic) completely
        assert_eq!(SimFuzzMode::Only.combine_novelty(7, 0), 0);
        assert_eq!(SimFuzzMode::Only.combine_novelty(7, 1), 1);
        // Hybrid combines native and SimFuzz novelty additively
        assert_eq!(SimFuzzMode::Hybrid.combine_novelty(7, 1), 8);
    }

    #[test]
    fn instruction_similarity_is_symmetric_bounded_and_semantically_ordered() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let add_x1_x2_x3: u64 = 0x0031_00b3;
        let add_x1_x2_x4: u64 = 0x0041_00b3;
        let sub_x1_x2_x3: u64 = 0x4031_00b3;
        let mul_x1_x2_x3: u64 = 0x0231_00b3;
        let ld_x5_x6: u64 = 0x0083_3283;
        let fadd_d: u64 = 0x0241_80d3;

        assert_eq!(instruction_similarity(add_x1_x2_x3, add_x1_x2_x3, &isa), 1.0);
        let s_near = instruction_similarity(add_x1_x2_x3, add_x1_x2_x4, &isa);
        let s_sub = instruction_similarity(add_x1_x2_x3, sub_x1_x2_x3, &isa);
        let s_mul = instruction_similarity(add_x1_x2_x3, mul_x1_x2_x3, &isa);
        let s_ld = instruction_similarity(add_x1_x2_x3, ld_x5_x6, &isa);
        let s_fp = instruction_similarity(add_x1_x2_x3, fadd_d, &isa);

        assert!((s_ld - instruction_similarity(ld_x5_x6, add_x1_x2_x3, &isa)).abs() < 1e-12);
        assert!((s_fp - instruction_similarity(fadd_d, add_x1_x2_x3, &isa)).abs() < 1e-12);

        for s in [s_near, s_sub, s_mul, s_ld, s_fp] {
            assert!((0.0..=1.0).contains(&s), "similarity out of [0,1]: {s}");
        }
        assert!(s_near > 0.85, "expected near-identical add to have high sim, got {s_near}");
        assert!(s_sub > s_mul, "expected add vs sub ({s_sub}) > add vs mul ({s_mul})");
        assert!(s_mul > s_ld, "expected add vs mul ({s_mul}) > add vs ld ({s_ld})");
        assert!(s_ld < 0.5, "expected cross-unit add vs ld ({s_ld}) < 0.5");
    }

    #[test]
    fn cti_detection_and_block_segmentation() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let addi = 0x0010_8093;
        let add = 0x0020_81b3;
        let beq = 0x0020_8463;
        let jalr = 0x0000_8067;
        let ecall = 0x0000_0073;

        assert!(!is_cti(addi, &isa));
        assert!(!is_cti(add, &isa));
        assert!(is_cti(beq, &isa));
        assert!(is_cti(jalr, &isa));
        assert!(is_cti(ecall, &isa));

        let blocks = segment_into_blocks(&[addi, add, beq, addi, jalr, add], &isa);
        assert_eq!(blocks.len(), 3);
        assert_eq!(blocks[0], vec![addi, add, beq]);
        assert_eq!(blocks[1], vec![addi, jalr]);
        assert_eq!(blocks[2], vec![add]);
    }

    #[test]
    fn block_mutation_preserves_ctis_prelude_and_switches_hardware_only() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let fence_i = 0x0000_100f;
        let addi = 0x0010_8093;
        let jalr = 0x0000_8067;
        let mut sample = sample_with_insns(addi, vec![fence_i], vec![jalr]);
        let spec = sample.shadow.as_mut().unwrap();
        spec.live_prefix = vec![0x33u32.to_le_bytes().to_vec(); 2];
        spec.main_certified = true;
        spec.live_prefix_certified = true;
        spec.actual_certified = true;
        spec.installed = true;
        let mut rng = ChaCha8Rng::seed_from_u64(0x51aF_u64);

        // 转为硬件专用样本前，窗口里的控制流指令必须逐字保留。
        let mut retained = sample.clone();
        apply_simfuzz_block_mutation(
            &mut retained,
            &isa,
            &mut rng.clone(),
            DEFAULT_SIMILARITY_THRESHOLD,
            DEFAULT_BLOCK_RETRIES,
            false,
        );
        let insns = extract_sample_insns(&retained, &isa);
        assert_eq!(insns.len(), 2);
        assert_eq!(insns[1], u64::from(jalr));

        let (_ops, stats) = apply_simfuzz_block_mutation(
            &mut sample,
            &isa,
            &mut rng,
            DEFAULT_SIMILARITY_THRESHOLD,
            DEFAULT_BLOCK_RETRIES,
            true,
        );

        assert_eq!(stats.blocks_total, 1);
        assert_eq!(stats.cti_preserved, 1);
        assert!(stats.blocks_mutated >= 1);

        let spec = sample.shadow.as_ref().unwrap();
        assert_eq!(spec.live_prefix, Vec::<Vec<u8>>::new());
        assert_eq!(
            (spec.main_certified, spec.live_prefix_certified, spec.actual_certified, spec.installed),
            (false, false, false, false)
        );
        assert_eq!(spec.prelude, vec![fence_i.to_le_bytes().to_vec()]);
        assert!(sample.shadow.as_ref().unwrap().fallthrough.is_empty());
        assert!(sample.shadow.as_ref().unwrap().untaken_target.is_empty());
        let after = extract_sample_insns(&sample, &isa);
        assert_eq!(after.len(), 1);
        assert_ne!(after[0], u64::from(addi), "非控制流主指令必须变异");

        assert!(
            matches!(sample.terminal, Terminal::SailException { ref throw_location } if throw_location == "hardware_only")
        );
        assert!(sample.post_registers.is_empty());
    }

    #[test]
    fn 主指令或寄存器变异均清除活前导及认证() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        for (word, register_only) in [(0x0010_8093, false), (0x0000_8067, true)] {
            let mut sample = sample_with_insns(word, vec![], vec![]);
            if !register_only {
                sample.pre_registers.retain(|name, _| name == "$encoding");
            }
            sample.shadow = Some(ShadowSpec {
                live_prefix: vec![0x33u32.to_le_bytes().to_vec(); 2],
                main_certified: true,
                live_prefix_certified: true,
                actual_certified: true,
                installed: true,
                ..Default::default()
            });
            let before = sample.pre_registers.clone();
            let mut rng = ChaCha8Rng::seed_from_u64(0x51af);
            apply_simfuzz_block_mutation(
                &mut sample,
                &isa,
                &mut rng,
                DEFAULT_SIMILARITY_THRESHOLD,
                DEFAULT_BLOCK_RETRIES,
                false,
            );
            assert_ne!(sample.pre_registers, before);
            assert_eq!(sample.pre_registers["$encoding"] == before["$encoding"], register_only);
            assert_eq!(sample.shadow, Some(ShadowSpec::default()));
        }
    }

    #[test]
    fn tracker_novelty_and_coverage_free_energy_behave_faithfully() {
        let isa = crate::isarch::isa::riscv::Riscv64Isa::new();
        let mut tracker = SimFuzzTracker::new(DEFAULT_SIMILARITY_THRESHOLD);
        let add = sample_with_insns(0x0031_00b3, vec![], vec![]);
        let add_near = sample_with_insns(0x0041_00b3, vec![], vec![]);
        let ld = sample_with_insns(0x0083_3283, vec![], vec![]);

        let o1 = tracker.observe(&add, Some(0), &isa);
        assert_eq!(o1.novel, 1);

        let o2 = tracker.observe(&add_near, Some(0), &isa);
        assert_eq!(o2.novel, 0);
        assert!(o2.max_similarity > 0.8);

        let o3 = tracker.observe(&ld, Some(0), &isa);
        assert_eq!(o3.novel, 1);
        assert!(o3.max_similarity < DEFAULT_SIMILARITY_THRESHOLD);

        let _ = tracker.observe(&add, Some(1), &isa);
        for _ in 0..8 {
            let _ = tracker.observe(&add, Some(1), &isa);
        }
        assert!(
            tracker.class_energy(0) > tracker.class_energy(1),
            "expanding class 0 ({}) should have higher energy than saturated class 1 ({})",
            tracker.class_energy(0),
            tracker.class_energy(1)
        );
        assert!(tracker.class_energy_multiplier(0) > tracker.class_energy_multiplier(1));

        tracker.record_admitted();
        let telem = tracker.telemetry_json(SimFuzzMode::Only);
        assert_eq!(telem["simfuzz_mode"], "only");
        assert_eq!(telem["simfuzz_evaluated"], 12);
        assert_eq!(telem["simfuzz_admitted"], 1);
    }

    #[test]
    fn undecodable_shadow_slot_is_preserved_in_place_without_shifting() {
        use crate::isarch::isa::{
            CaseGenerationError, DecodedSimInsn, ExpectedOutcome, FeedbackExtractor, FuzzIsa, GeneratedCase, RegBank,
            SampleCodec, ValueCoverage,
        };
        use rand::SeedableRng;
        use rand_chacha::ChaCha8Rng;

        struct RejectZeroIsa(crate::isarch::isa::riscv::Riscv64Isa);

        impl SampleCodec for RejectZeroIsa {
            fn generate_case(&self, s: &Sample) -> Result<GeneratedCase, CaseGenerationError> {
                self.0.generate_case(s)
            }
            fn expected_outcome(&self, s: &Sample) -> Result<ExpectedOutcome, CaseGenerationError> {
                self.0.expected_outcome(s)
            }
            fn replay_fill_words(&self) -> &[u64] {
                self.0.replay_fill_words()
            }
            fn align_replay_registers(
                &self,
                pre: &mut std::collections::BTreeMap<String, Value>,
                isa_state: &mut std::collections::BTreeMap<String, String>,
                parent: &Sample,
            ) -> bool {
                self.0.align_replay_registers(pre, isa_state, parent)
            }
            fn replay_patch_counter(&self) -> &'static str {
                self.0.replay_patch_counter()
            }
        }

        impl FeedbackExtractor for RejectZeroIsa {
            fn extract_coverage(&self, s: &Sample) -> ValueCoverage {
                self.0.extract_coverage(s)
            }
        }

        impl FuzzIsa for RejectZeroIsa {
            fn classify_register(&self, name: &str) -> Option<(RegBank, u8)> {
                self.0.classify_register(name)
            }
            fn is_generically_mutable_register(&self, name: &str) -> bool {
                self.0.is_generically_mutable_register(name)
            }
            fn outcome_ctor_can_retire(&self, ctor: &str) -> bool {
                self.0.outcome_ctor_can_retire(ctor)
            }
            fn shadow_encoding_allowed(&self, sample: &Sample, bytes: &[u8]) -> bool {
                self.0.shadow_encoding_allowed(sample, bytes)
            }
            fn is_valid_shadow_encoding_width(&self, width: u32) -> bool {
                self.0.is_valid_shadow_encoding_width(width)
            }
            fn encoding_le_bytes_to_word(&self, bytes: &[u8]) -> Option<u64> {
                if bytes == [0, 0, 0, 0] {
                    None
                } else {
                    self.0.encoding_le_bytes_to_word(bytes)
                }
            }
            fn encoding_word_to_le_bytes(&self, word: u64, width: u32) -> Option<Vec<u8>> {
                self.0.encoding_word_to_le_bytes(word, width)
            }
            fn simfuzz_insn_width_bits(&self) -> Option<u32> {
                self.0.simfuzz_insn_width_bits()
            }
            fn decode_simfuzz_word(&self, word: u64) -> Option<DecodedSimInsn> {
                self.0.decode_simfuzz_word(word)
            }
            fn mutate_simfuzz_word(&self, word: u64, a: u64, b: u64, c: u64) -> u64 {
                self.0.mutate_simfuzz_word(word, a, b, c)
            }
        }

        let isa = RejectZeroIsa(crate::isarch::isa::riscv::Riscv64Isa::new());
        let mut rng = ChaCha8Rng::seed_from_u64(0x51a0_0001);
        let undecodable_word = 0x0000_0000u32;
        let undecodable_bytes = undecodable_word.to_le_bytes().to_vec();
        assert!(isa.encoding_le_bytes_to_word(&undecodable_bytes).is_none());
        let valid_addi = 0x0011_0093u32; // addi x1, x2, 1
        let valid_bytes = valid_addi.to_le_bytes().to_vec();
        let jal = 0x0040_006fu32; // CTI 主指令，保持不变

        let mut sample = sample_with_insns(jal, vec![], vec![undecodable_word, valid_addi]);
        let (_, stats) = apply_simfuzz_block_mutation(
            &mut sample,
            &isa,
            &mut rng,
            DEFAULT_SIMILARITY_THRESHOLD,
            DEFAULT_BLOCK_RETRIES,
            false,
        );
        assert!(stats.blocks_mutated >= 1);
        let shadow = sample.shadow.as_ref().unwrap();
        assert_eq!(shadow.fallthrough.len(), 2);
        assert_eq!(shadow.fallthrough[0], undecodable_bytes, "不可解码的首槽位必须保持原值且不被后续槽位覆盖");
        assert_ne!(shadow.fallthrough[1], valid_bytes, "可解码的第二槽位必须在原槽位完成变异写回");
    }
}
