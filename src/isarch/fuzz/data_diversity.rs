//! 第 1 层零插桩通用反馈：执行后具体数据与架构状态多样性追踪器（打破 `fcov_isa` DAG 自参考闭环）。
//!
//! 完全模型无关、零 RTL 插桩、零 ISA 助记符/寄存器名硬编码，仅从观测/认证后的具体 `Sample` 提取：
//! 1. 操作数/写回位级 XOR 翻转与 0/1 覆盖位图（per `(clause_id, reg_name)`）；
//! 2. 仅由位宽与位模式推导的特殊边界值桶（zero、one、all-ones、sign-bit、max-signed、
//!    power-of-two、alternating，以及按 16/32/64 位宽识别的 IEEE-754 subnormal/Inf/qNaN/sNaN）；
//! 3. 具体寄存器/CSR/内存状态迁移指纹（单寄存器迁移与联合状态迁移 SHA-256 指纹）。

use super::feedback::{UarchSubspace, CORE_SUBSPACE_COUNT};
use isla_lib::executor::samples::{Sample, Terminal};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

const BOUNDARY_COUNT: u32 = 12;
const BIT_ZERO: u32 = 1 << 0;
const BIT_ONE: u32 = 1 << 1;
const BIT_ALL_ONES: u32 = 1 << 2;
const BIT_SIGN_BIT: u32 = 1 << 3;
const BIT_MAX_SIGNED: u32 = 1 << 4;
const BIT_NEAR_ALL_ONES: u32 = 1 << 5;
const BIT_POWER_OF_TWO: u32 = 1 << 6;
const BIT_ALTERNATING: u32 = 1 << 7;
const BIT_IEEE_SUBNORMAL: u32 = 1 << 8;
const BIT_IEEE_INF: u32 = 1 << 9;
const BIT_IEEE_QNAN: u32 = 1 << 10;
const BIT_IEEE_SNAN: u32 = 1 << 11;

#[inline]
fn bit_mask(width: u16) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn msb_tier(val: u64) -> u8 {
    if val == 0 {
        0
    } else {
        (64 - val.leading_zeros()) as u8
    }
}

/// 从 Isla JSON 样本值提取位向量 `(width, low64)`；若非位向量返回 `None`。
fn extract_bitvec(val: &Value) -> Option<(u16, u64)> {
    let s = val.get("bits").and_then(Value::as_str).or_else(|| {
        val.get("struct").and_then(|st| st.get("bits")).and_then(|b| b.get("bits")).and_then(Value::as_str)
    })?;
    if s.is_empty() || !s.bytes().all(|b| b == b'0' || b == b'1') {
        return None;
    }
    let width = s.len().min(u16::MAX as usize) as u16;
    let tail = if s.len() > 64 { &s[s.len() - 64..] } else { s };
    let low = u64::from_str_radix(tail, 2).ok()?;
    Some((width, low))
}

fn hash_json_64(val: &Value) -> u64 {
    let mut h = Sha256::new();
    h.input(b"data-div-json-v1");
    let canonical = serde_json::to_string(val).unwrap_or_default();
    h.input((canonical.len() as u64).to_le_bytes());
    h.input(canonical.as_bytes());
    let digest = h.result();
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&digest[..8]);
    u64::from_le_bytes(bytes)
}

fn hash128(parts: &[&[u8]]) -> u128 {
    let mut h = Sha256::new();
    for part in parts {
        h.input((part.len() as u64).to_le_bytes());
        h.input(part);
    }
    let digest = h.result();
    let mut raw = [0u8; 16];
    raw.copy_from_slice(&digest[..16]);
    u128::from_le_bytes(raw)
}

/// 仅凭位宽 `width` 和位模式 `value` 判定特殊边界值桶（零 ISA 硬编码）。
pub fn classify_boundary_mask(width: u16, value: u64) -> u32 {
    if width == 0 {
        return 0;
    }
    let eff_w = width.min(64);
    let mask = bit_mask(eff_w);
    let v = value & mask;
    let mut out = 0u32;

    if v == 0 {
        out |= BIT_ZERO;
    }
    if v == 1 {
        out |= BIT_ONE;
    }
    if v == mask {
        out |= BIT_ALL_ONES;
    }
    if eff_w >= 2 {
        let sign = 1u64 << (eff_w - 1);
        if v == sign {
            out |= BIT_SIGN_BIT;
        }
        if v == sign - 1 {
            out |= BIT_MAX_SIGNED;
        }
        if v != 0 && (v & (v - 1)) == 0 && v != 1 && v != sign {
            out |= BIT_POWER_OF_TWO;
        }
    }
    if eff_w >= 3 && v == mask.wrapping_sub(1) {
        out |= BIT_NEAR_ALL_ONES;
    }
    if eff_w >= 4 {
        let alt_a = 0x5555_5555_5555_5555u64 & mask;
        let alt_b = 0xAAAA_AAAA_AAAA_AAAAu64 & mask;
        if v == alt_a || v == alt_b {
            out |= BIT_ALTERNATING;
        }
    }

    // 仅由标准位宽（16 / 32 / 64 及 64 位中 NaN-boxed 32 位）推导 IEEE-754 特殊模式。
    let check_ieee = |bits: u64, exp_bits: u32, frac_bits: u32| -> u32 {
        let frac_mask = (1u64 << frac_bits) - 1;
        let exp_mask = (1u64 << exp_bits) - 1;
        let exp = (bits >> frac_bits) & exp_mask;
        let frac = bits & frac_mask;
        let qnan_bit = 1u64 << (frac_bits - 1);
        if exp == 0 && frac != 0 {
            BIT_IEEE_SUBNORMAL
        } else if exp == exp_mask && frac == 0 {
            BIT_IEEE_INF
        } else if exp == exp_mask && (frac & qnan_bit) != 0 {
            BIT_IEEE_QNAN
        } else if exp == exp_mask && frac != 0 {
            BIT_IEEE_SNAN
        } else {
            0
        }
    };
    match width {
        16 => out |= check_ieee(v, 5, 10),
        32 => out |= check_ieee(v, 8, 23),
        64 => {
            if (v >> 32) == 0xFFFF_FFFF {
                out |= check_ieee(v & 0xFFFF_FFFF, 8, 23);
            } else {
                out |= check_ieee(v, 11, 52);
            }
        }
        _ => {}
    }
    out
}

/// 单个寄存器/状态在一次执行后的具体数据观测摘要。
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegDataObs {
    pub name: String,
    pub is_bitvec: bool,
    pub width: u16,
    pub post_val: u64,
    pub xor_delta: u64,
    pub boundary_mask: u32,
    pub transition_code: u64,
}

mod hex_u128 {
    use super::*;

    pub fn serialize<S: Serializer>(value: &u128, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&format!("{value:032x}"))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
        let hex = String::deserialize(deserializer)?;
        if hex.len() != 32 {
            return Err(serde::de::Error::custom(format!("expected 32-char hex u128, got len {}", hex.len())));
        }
        u128::from_str_radix(&hex, 16).map_err(serde::de::Error::custom)
    }
}

/// 可序列化的执行后具体数据与状态迁移观测（可随紧凑日志持久化重放）。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DataObservation {
    pub clause_id: String,
    pub path_signature: u64,
    pub pre_boundaries: Vec<(String, u32)>,
    pub reg_writes: Vec<RegDataObs>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mem_write_fingerprint: Option<u64>,
    #[serde(with = "hex_u128")]
    pub state_transition_fingerprint: u128,
}

impl DataObservation {
    /// 从观测/认证后的具体 `Sample` 提取模型无关的数据与状态多样性摘要。
    pub fn from_sample(sample: &Sample) -> Self {
        let mut pre_boundaries = Vec::new();
        for (name, val) in &sample.pre_registers {
            if name.starts_with('$') {
                continue;
            }
            if let Some((w, v)) = extract_bitvec(val) {
                let mask = classify_boundary_mask(w, v);
                if mask != 0 {
                    pre_boundaries.push((name.clone(), mask));
                }
            }
        }

        let mut reg_writes = Vec::new();
        let mut fp_hasher = Sha256::new();
        fp_hasher.input(b"data-div-state-fp-v1");
        fp_hasher.input((sample.clause_id.len() as u64).to_le_bytes());
        fp_hasher.input(sample.clause_id.as_bytes());
        fp_hasher.input(sample.path_signature.to_le_bytes());
        let term_tag: u8 = match &sample.terminal {
            Terminal::Normal => 0,
            Terminal::SailException { .. } => 1,
            Terminal::ExecutionError { .. } => 2,
        };
        fp_hasher.input([term_tag]);
        fp_hasher.input(hash_json_64(&sample.result).to_le_bytes());

        for (name, post_val_json) in &sample.post_registers {
            if name.starts_with('$') {
                continue;
            }
            let pre_val_json = sample.pre_registers.get(name);
            let obs = match (pre_val_json.and_then(extract_bitvec), extract_bitvec(post_val_json)) {
                (Some((pre_w, pre_v)), Some((post_w, post_v))) => {
                    let eff_w = post_w.min(64);
                    let mask = bit_mask(eff_w);
                    let pv = post_v & mask;
                    let pre_masked = pre_v & bit_mask(pre_w.min(64));
                    let xor_delta = pre_masked ^ pv;
                    let pre_b = classify_boundary_mask(pre_w, pre_v);
                    let post_b = classify_boundary_mask(post_w, post_v);
                    let sign_bit = if eff_w >= 2 { 1u64 << (eff_w - 1) } else { 0 };
                    let sign_flipped = u64::from(sign_bit != 0 && ((pre_masked ^ pv) & sign_bit) != 0);
                    let zero_crossed = u64::from((pre_masked == 0) != (pv == 0));
                    let delta_msb = msb_tier(xor_delta) as u64;
                    let transition_code = ((pre_b as u64) & 0xfff)
                        | (((post_b as u64) & 0xfff) << 12)
                        | ((delta_msb & 0x7f) << 24)
                        | (sign_flipped << 31)
                        | (zero_crossed << 32)
                        | (u64::from(xor_delta != 0) << 33);
                    RegDataObs {
                        name: name.clone(),
                        is_bitvec: true,
                        width: post_w,
                        post_val: pv,
                        xor_delta,
                        boundary_mask: post_b,
                        transition_code,
                    }
                }
                (None, Some((post_w, post_v))) => {
                    let eff_w = post_w.min(64);
                    let pv = post_v & bit_mask(eff_w);
                    let post_b = classify_boundary_mask(post_w, post_v);
                    let delta_msb = msb_tier(pv) as u64;
                    let transition_code = (((post_b as u64) & 0xfff) << 12) | ((delta_msb & 0x7f) << 24) | (1u64 << 34);
                    RegDataObs {
                        name: name.clone(),
                        is_bitvec: true,
                        width: post_w,
                        post_val: pv,
                        xor_delta: pv,
                        boundary_mask: post_b,
                        transition_code,
                    }
                }
                (_, None) => {
                    let post_h = hash_json_64(post_val_json);
                    let pre_h = pre_val_json.map_or(0, hash_json_64);
                    let xor_delta = pre_h ^ post_h;
                    let transition_code = hash128(&[b"nonbv", &pre_h.to_le_bytes(), &post_h.to_le_bytes()]) as u64;
                    RegDataObs {
                        name: name.clone(),
                        is_bitvec: false,
                        width: 0,
                        post_val: post_h,
                        xor_delta,
                        boundary_mask: 0,
                        transition_code,
                    }
                }
            };
            fp_hasher.input((obs.name.len() as u64).to_le_bytes());
            fp_hasher.input(obs.name.as_bytes());
            fp_hasher.input(obs.transition_code.to_le_bytes());
            reg_writes.push(obs);
        }

        let mem_write_fingerprint = if !sample.post_memory.is_empty() {
            let mut xor_acc: u64 = 0;
            let mut any_zero = false;
            let mut any_ff = false;
            for (idx, cell) in sample.post_memory.iter().enumerate() {
                if let Some(b) = cell.value {
                    any_zero |= b == 0;
                    any_ff |= b == 0xff;
                    xor_acc ^= (b as u64).rotate_left(((idx as u32) * 8) & 63);
                }
            }
            let len_tier = msb_tier(sample.post_memory.len() as u64) as u64;
            let val_tier = msb_tier(xor_acc) as u64;
            let flags = u64::from(any_zero) | (u64::from(any_ff) << 1);
            let fp = (len_tier << 16) | (val_tier << 8) | flags;
            fp_hasher.input(b"mem");
            fp_hasher.input(fp.to_le_bytes());
            Some(fp)
        } else {
            None
        };

        let digest = fp_hasher.result();
        let mut raw = [0u8; 16];
        raw.copy_from_slice(&digest[..16]);
        let state_transition_fingerprint = u128::from_le_bytes(raw);

        Self {
            clause_id: sample.clause_id.clone(),
            path_signature: sample.path_signature,
            pre_boundaries,
            reg_writes,
            mem_write_fingerprint,
            state_transition_fingerprint,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.pre_boundaries.is_empty() && self.reg_writes.is_empty() && self.mem_write_fingerprint.is_none()
    }
}

#[derive(Clone, Debug, Default)]
struct RegXorBitmap {
    seen_delta_xor: u64,
    seen_wb_ones: u64,
    seen_wb_zeros: u64,
}

/// 零插桩执行后具体数据与状态多样性反馈追踪器。
#[derive(Default)]
pub(super) struct DataDiversityTracker {
    reg_bitmaps: BTreeMap<(String, String), RegXorBitmap>,
    seen_boundaries: BTreeSet<u128>,
    seen_reg_transitions: BTreeSet<u128>,
    seen_state_fingerprints: BTreeSet<u128>,
    seen_mem_fingerprints: BTreeSet<u128>,
    total_observations: u64,
    subspace_discoveries: [u64; CORE_SUBSPACE_COUNT],
}

impl DataDiversityTracker {
    fn reg_dim(obs: &RegDataObs) -> usize {
        if obs.is_bitvec {
            UarchSubspace::ExuArithFpVec as usize
        } else {
            UarchSubspace::DecodeCtrlCsr as usize
        }
    }

    /// 只读检查该具体观测是否包含尚未见过的位图翻转、边界桶或状态迁移指纹。
    pub fn is_novel(&self, obs: &DataObservation) -> bool {
        if obs.is_empty() {
            return false;
        }
        let cid = obs.clause_id.as_bytes();
        let sig = obs.path_signature.to_le_bytes();

        if !self.seen_state_fingerprints.contains(&obs.state_transition_fingerprint) {
            return true;
        }
        for (name, mask) in &obs.pre_boundaries {
            for bit in 0..BOUNDARY_COUNT {
                if (mask & (1 << bit)) != 0 {
                    let h = hash128(&[b"pre_b", cid, &sig, name.as_bytes(), &bit.to_le_bytes()]);
                    if !self.seen_boundaries.contains(&h) {
                        return true;
                    }
                }
            }
        }
        for reg in &obs.reg_writes {
            let key = (obs.clause_id.clone(), reg.name.clone());
            let bm = self.reg_bitmaps.get(&key);
            if reg.is_bitvec {
                let mask = bit_mask(reg.width.min(64));
                let ones = reg.post_val & mask;
                let zeros = (!reg.post_val) & mask;
                let delta = reg.xor_delta & mask;
                let has_new_bits = match bm {
                    None => delta != 0 || ones != 0 || zeros != 0,
                    Some(b) => {
                        (delta & !b.seen_delta_xor) != 0
                            || (ones & !b.seen_wb_ones) != 0
                            || (zeros & !b.seen_wb_zeros) != 0
                    }
                };
                if has_new_bits {
                    return true;
                }
                for bit in 0..BOUNDARY_COUNT {
                    if (reg.boundary_mask & (1 << bit)) != 0 {
                        let h = hash128(&[b"post_b", cid, &sig, reg.name.as_bytes(), &bit.to_le_bytes()]);
                        if !self.seen_boundaries.contains(&h) {
                            return true;
                        }
                    }
                }
            }
            let th = hash128(&[b"trans", cid, &sig, reg.name.as_bytes(), &reg.transition_code.to_le_bytes()]);
            if !self.seen_reg_transitions.contains(&th) {
                return true;
            }
        }
        if let Some(mem_fp) = obs.mem_write_fingerprint {
            let mh = hash128(&[b"mem_fp", cid, &sig, &mem_fp.to_le_bytes()]);
            if !self.seen_mem_fingerprints.contains(&mh) {
                return true;
            }
        }
        false
    }

    /// 记录一次执行后具体数据观测，返回 `(strict_subspace_novelty, vector_gain)`。
    pub fn record_observation(
        &mut self,
        obs: &DataObservation,
    ) -> ([usize; CORE_SUBSPACE_COUNT], [f64; CORE_SUBSPACE_COUNT]) {
        let mut strict_novel = [0usize; CORE_SUBSPACE_COUNT];
        let mut gain = [0.0f64; CORE_SUBSPACE_COUNT];
        if obs.is_empty() {
            return (strict_novel, gain);
        }
        self.total_observations += 1;
        let cid = obs.clause_id.as_bytes();
        let sig = obs.path_signature.to_le_bytes();

        // 1. 前态操作数特殊边界值桶
        for (name, mask) in &obs.pre_boundaries {
            for bit in 0..BOUNDARY_COUNT {
                if (mask & (1 << bit)) != 0 {
                    let h = hash128(&[b"pre_b", cid, &sig, name.as_bytes(), &bit.to_le_bytes()]);
                    if self.seen_boundaries.insert(h) {
                        let d = UarchSubspace::ExuArithFpVec as usize;
                        strict_novel[d] += 1;
                        self.subspace_discoveries[d] += 1;
                        gain[d] += 0.5;
                    }
                }
            }
        }

        // 2. 写回位级 XOR/0/1 覆盖位图 + 后态边界值桶 + 单寄存器状态迁移
        for reg in &obs.reg_writes {
            let d = Self::reg_dim(reg);
            if reg.is_bitvec {
                let mask = bit_mask(reg.width.min(64));
                let ones = reg.post_val & mask;
                let zeros = (!reg.post_val) & mask;
                let delta = reg.xor_delta & mask;
                let bm = self.reg_bitmaps.entry((obs.clause_id.clone(), reg.name.clone())).or_default();
                let new_delta = (delta & !bm.seen_delta_xor) != 0;
                let new_wb = (ones & !bm.seen_wb_ones) != 0 || (zeros & !bm.seen_wb_zeros) != 0;
                bm.seen_delta_xor |= delta;
                bm.seen_wb_ones |= ones;
                bm.seen_wb_zeros |= zeros;
                if new_delta || new_wb {
                    strict_novel[d] += 1;
                    self.subspace_discoveries[d] += 1;
                    gain[d] += if new_delta { 0.5 } else { 0.25 };
                }
                for bit in 0..BOUNDARY_COUNT {
                    if (reg.boundary_mask & (1 << bit)) != 0 {
                        let h = hash128(&[b"post_b", cid, &sig, reg.name.as_bytes(), &bit.to_le_bytes()]);
                        if self.seen_boundaries.insert(h) {
                            strict_novel[d] += 1;
                            self.subspace_discoveries[d] += 1;
                            gain[d] += 0.5;
                        }
                    }
                }
            }
            let th = hash128(&[b"trans", cid, &sig, reg.name.as_bytes(), &reg.transition_code.to_le_bytes()]);
            if self.seen_reg_transitions.insert(th) {
                strict_novel[d] += 1;
                self.subspace_discoveries[d] += 1;
                gain[d] += 0.5;
            }
        }

        // 3. 具体内存写回迁移指纹
        if let Some(mem_fp) = obs.mem_write_fingerprint {
            let mh = hash128(&[b"mem_fp", cid, &sig, &mem_fp.to_le_bytes()]);
            if self.seen_mem_fingerprints.insert(mh) {
                let d = UarchSubspace::LsuMemQueue as usize;
                strict_novel[d] += 1;
                self.subspace_discoveries[d] += 1;
                gain[d] += 0.75;
            }
        }

        // 4. 联合架构状态迁移指纹
        if self.seen_state_fingerprints.insert(obs.state_transition_fingerprint) {
            let primary = if obs.mem_write_fingerprint.is_some() {
                UarchSubspace::LsuMemQueue as usize
            } else if obs.reg_writes.iter().any(|r| !r.is_bitvec) {
                UarchSubspace::DecodeCtrlCsr as usize
            } else {
                UarchSubspace::ExuArithFpVec as usize
            };
            strict_novel[primary] += 1;
            self.subspace_discoveries[primary] += 1;
            gain[primary] += 1.0;
        }

        (strict_novel, gain)
    }

    pub fn snapshot(&self) -> Value {
        let subspaces = Value::Object(
            UarchSubspace::CORE_NAMES
                .iter()
                .zip(&self.subspace_discoveries)
                .map(|(&name, &v)| (name.to_owned(), json!(v)))
                .collect(),
        );
        json!({
            "unique_state_fingerprints": self.seen_state_fingerprints.len(),
            "unique_boundary_buckets": self.seen_boundaries.len(),
            "unique_reg_transitions": self.seen_reg_transitions.len(),
            "unique_mem_fingerprints": self.seen_mem_fingerprints.len(),
            "tracked_reg_bitmaps": self.reg_bitmaps.len(),
            "total_observations": self.total_observations,
            "subspace_discoveries": subspaces,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::executor::samples::MemoryCell;

    fn bv(value: u64, width: usize) -> Value {
        json!({"bits": format!("{value:0width$b}")})
    }

    fn sample_with_regs(pre_x1: u64, post_x2: u64) -> Sample {
        Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: 1,
            mode: "merge".into(),
            path_signature: 77,
            clause_id: "opaque_op".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: BTreeMap::from([("r1".into(), bv(pre_x1, 64)), ("r2".into(), bv(0, 64))]),
            post_registers: BTreeMap::from([("r2".into(), bv(post_x2, 64))]),
            checks: Default::default(),
            isa_state: BTreeMap::new(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: String::new(),
            shadow: None,
        }
    }

    #[test]
    fn boundary_classifier_detects_integer_and_ieee754_patterns_purely_from_bitwidth() {
        assert_eq!(classify_boundary_mask(64, 0), BIT_ZERO);
        assert_eq!(classify_boundary_mask(64, 1), BIT_ONE | BIT_IEEE_SUBNORMAL);
        assert_eq!(classify_boundary_mask(64, u64::MAX), BIT_ALL_ONES | BIT_IEEE_QNAN);
        assert_eq!(classify_boundary_mask(64, u64::MAX - 1), BIT_NEAR_ALL_ONES | BIT_IEEE_QNAN);
        assert_eq!(classify_boundary_mask(64, 1u64 << 63), BIT_SIGN_BIT);
        assert_eq!(classify_boundary_mask(64, (1u64 << 63) - 1), BIT_MAX_SIGNED | BIT_IEEE_QNAN);
        assert_eq!(classify_boundary_mask(64, 1u64 << 10), BIT_POWER_OF_TWO | BIT_IEEE_SUBNORMAL);
        assert_eq!(classify_boundary_mask(64, 0x5555_5555_5555_5555), BIT_ALTERNATING);
        assert_eq!(classify_boundary_mask(64, 0xaaaa_aaaa_aaaa_aaaa), BIT_ALTERNATING);
        assert_eq!(classify_boundary_mask(64, 0x7ff0_0000_0000_0000), BIT_IEEE_INF);
        assert_eq!(classify_boundary_mask(64, 0x7ff8_0000_0000_0000), BIT_IEEE_QNAN);
        assert_eq!(classify_boundary_mask(64, 0x7ff0_0000_0000_0001), BIT_IEEE_SNAN);
        // NaN-boxed 32-bit float inside 64-bit register
        assert_eq!(classify_boundary_mask(64, 0xffff_ffff_7f80_0000), BIT_IEEE_INF);
        assert_eq!(classify_boundary_mask(32, 0x5555_5555), BIT_ALTERNATING);
        assert_eq!(classify_boundary_mask(32, u32::MAX as u64 - 1), BIT_NEAR_ALL_ONES | BIT_IEEE_QNAN);
        assert_eq!(classify_boundary_mask(32, 1u64 << 16), BIT_POWER_OF_TWO | BIT_IEEE_SUBNORMAL);
        assert_eq!(classify_boundary_mask(16, 0x7c00), BIT_IEEE_INF);
    }

    #[test]
    fn tracker_rewards_distinct_concrete_data_within_same_class_and_rejects_duplicates() {
        let mut tracker = DataDiversityTracker::default();

        let s1 = sample_with_regs(3, 5);
        let obs1 = DataObservation::from_sample(&s1);
        assert!(tracker.is_novel(&obs1));
        let (strict1, gain1) = tracker.record_observation(&obs1);
        // pre r1=3 (ieee_subnormal) + pre r2=0 (zero) + post r2=5 (bitmap + ieee_subnormal + trans) + joint fp = 6
        let mut expected_strict1 = [0usize; CORE_SUBSPACE_COUNT];
        let mut expected_gain1 = [0.0f64; CORE_SUBSPACE_COUNT];
        expected_strict1[UarchSubspace::ExuArithFpVec as usize] = 6;
        expected_gain1[UarchSubspace::ExuArithFpVec as usize] = 3.5;
        assert_eq!(strict1, expected_strict1);
        assert_eq!(gain1, expected_gain1);

        // Exact duplicate yields 0 novelty
        assert!(!tracker.is_novel(&obs1));
        let (strict1_dup, gain1_dup) = tracker.record_observation(&obs1);
        assert_eq!(strict1_dup, [0; CORE_SUBSPACE_COUNT]);
        assert_eq!(gain1_dup, [0.0; CORE_SUBSPACE_COUNT]);

        // Same (clause_id, path_signature) with boundary sign-bit writeback (1 << 63) -> novel!
        // pre r1=0x7fff.. (max_signed + ieee_qnan = 2) + post r2=1<<63 (bitmap + sign_bit + trans = 3) + joint fp = 6
        let s2 = sample_with_regs(0x7fff_ffff_ffff_ffff, 1u64 << 63);
        let obs2 = DataObservation::from_sample(&s2);
        assert!(tracker.is_novel(&obs2));
        let (strict2, gain2) = tracker.record_observation(&obs2);
        assert_eq!(strict2, expected_strict1);
        assert_eq!(gain2, expected_gain1);

        // Memory write fingerprint adds LSU subspace novelty (and leaves all other subspaces strictly 0)
        let mut s3 = s2.clone();
        s3.post_memory.push(MemoryCell { address: 0x8000_0000, bytes: 1, value: Some(0xff) });
        let obs3 = DataObservation::from_sample(&s3);
        let (strict3, gain3) = tracker.record_observation(&obs3);
        let mut expected_strict3 = [0usize; CORE_SUBSPACE_COUNT];
        let mut expected_gain3 = [0.0f64; CORE_SUBSPACE_COUNT];
        expected_strict3[UarchSubspace::LsuMemQueue as usize] = 2;
        expected_gain3[UarchSubspace::LsuMemQueue as usize] = 1.75;
        assert_eq!(strict3, expected_strict3);
        assert_eq!(gain3, expected_gain3);
    }

    #[test]
    fn data_observation_u128_fingerprint_roundtrips_losslessly_through_serde_json_value() {
        let mut obs = DataObservation::from_sample(&sample_with_regs(3, 5));
        obs.state_transition_fingerprint = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128;
        let val = serde_json::to_value(&obs).expect("serde_json::to_value must succeed for u128 hex");
        assert_eq!(val["state_transition_fingerprint"], json!("0123456789abcdeffedcba9876543210"));
        let decoded: DataObservation = serde_json::from_value(val).expect("serde_json::from_value must succeed");
        assert_eq!(decoded, obs);
    }
}
