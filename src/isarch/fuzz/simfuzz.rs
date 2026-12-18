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

use isla_lib::executor::samples::{ExpectedStateChecks, Sample};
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
const W_FUNCT3: f64 = 0.20;
const W_FUNCT7: f64 = 0.20;
const W_RD: f64 = 0.15;
const W_RS1: f64 = 0.15;
const W_RS2: f64 = 0.15;
const W_IMM: f64 = 0.15;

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

/// RISC-V 32-bit instruction encoding formats (Table I + R4 for FP FMA).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RiscvFormat {
    R,
    R4,
    I,
    S,
    B,
    U,
    J,
    Other,
}

impl RiscvFormat {
    /// Bitmask of structural fields present in each format:
    /// bit0=rd, bit1=rs1, bit2=rs2, bit3=rs3, bit4=imm, bit5=funct3, bit6=funct7.
    fn field_mask(self) -> u8 {
        match self {
            Self::R => 0b110_0111,  // rd, rs1, rs2, funct3, funct7
            Self::R4 => 0b010_1111, // rd, rs1, rs2, rs3, funct3
            Self::I => 0b011_0011,  // rd, rs1, imm, funct3
            Self::S => 0b011_0110,  // rs1, rs2, imm, funct3
            Self::B => 0b011_0110,  // rs1, rs2, imm, funct3
            Self::U => 0b001_0001,  // rd, imm
            Self::J => 0b001_0001,  // rd, imm
            Self::Other => 0,
        }
    }
}

/// Coarse functional opcode category for $S_{op}$.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpcodeCategory {
    IntAlu,
    Memory,
    Float,
    Control,
    System,
    Other,
}

/// Primary processor execution unit for $S_{sm}$.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecUnit {
    Alu,
    MulDiv,
    Lsu,
    Fpu,
    Bru,
    CsrSys,
    Fence,
    Other,
}

/// Fine-grained sub-semantic operation class within an execution unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubOp {
    AddSub,
    Bitwise,
    Shift,
    Compare,
    UpperImm,
    Mul,
    DivRem,
    Load,
    Store,
    Atomic,
    FpLoad,
    FpStore,
    FpArith,
    FpFma,
    FpConvCmp,
    Branch,
    Jump,
    Csr,
    SysTrap,
    Fence,
    Other,
}

/// Decoded RISC-V 32-bit instruction metadata for similarity calculation.
#[derive(Clone, Copy, Debug)]
pub struct DecodedRv32 {
    #[allow(dead_code)]
    pub raw: u32,
    pub opcode: u8,
    pub format: RiscvFormat,
    pub category: OpcodeCategory,
    pub unit: ExecUnit,
    pub sub_op: SubOp,
    pub is_word_or_single: bool,
    pub rd: u8,
    pub funct3: u8,
    pub rs1: u8,
    pub rs2: u8,
    pub funct7: u8,
    pub imm20: u32,
}

/// Returns true iff `word` is a RISC-V Control Transfer Instruction (CTI):
/// conditional branches (`0x63`), indirect jumps (`0x67`), direct jumps (`0x6f`),
/// or system traps/returns (`0x73`).
pub fn is_cti(word: u32) -> bool {
    let opcode = (word & 0x7f) as u8;
    matches!(opcode, 0x63 | 0x67 | 0x6f | 0x73)
}

/// Extracts a normalized 20-bit immediate representation from a 32-bit RISC-V instruction.
fn extract_imm20(word: u32, format: RiscvFormat) -> u32 {
    match format {
        RiscvFormat::I => (word >> 20) & 0xfff,
        RiscvFormat::S => (((word >> 25) & 0x7f) << 5) | ((word >> 7) & 0x1f),
        RiscvFormat::B => {
            let b12 = (word >> 31) & 1;
            let b10_5 = (word >> 25) & 0x3f;
            let b4_1 = (word >> 8) & 0xf;
            let b11 = (word >> 7) & 1;
            (b12 << 11) | (b11 << 10) | (b10_5 << 4) | b4_1
        }
        RiscvFormat::U => (word >> 12) & 0x000f_ffff,
        RiscvFormat::J => {
            let b20 = (word >> 31) & 1;
            let b10_1 = (word >> 21) & 0x3ff;
            let b11 = (word >> 20) & 1;
            let b19_12 = (word >> 12) & 0xff;
            (b20 << 19) | (b19_12 << 11) | (b11 << 10) | b10_1
        }
        RiscvFormat::R | RiscvFormat::R4 | RiscvFormat::Other => 0,
    }
}

/// Decodes a 32-bit RISC-V instruction into format, opcode category, execution unit,
/// sub-semantic operation, and encoding fields.
pub fn decode_rv32(word: u32) -> DecodedRv32 {
    let opcode = (word & 0x7f) as u8;
    let rd = ((word >> 7) & 0x1f) as u8;
    let funct3 = ((word >> 12) & 0x7) as u8;
    let rs1 = ((word >> 15) & 0x1f) as u8;
    let rs2 = ((word >> 20) & 0x1f) as u8;
    let funct7 = ((word >> 25) & 0x7f) as u8;

    let (format, category, unit, sub_op, is_word_or_single) = match opcode {
        // OP (RV64I/M) & OP-32 (RV64I/M)
        0x33 | 0x3b => {
            let is_w = opcode == 0x3b;
            if funct7 == 0x01 {
                let sub = if funct3 < 4 { SubOp::Mul } else { SubOp::DivRem };
                (RiscvFormat::R, OpcodeCategory::IntAlu, ExecUnit::MulDiv, sub, is_w)
            } else {
                let sub = match funct3 {
                    0 => SubOp::AddSub,
                    1 | 5 => SubOp::Shift,
                    2 | 3 => SubOp::Compare,
                    _ => SubOp::Bitwise,
                };
                (RiscvFormat::R, OpcodeCategory::IntAlu, ExecUnit::Alu, sub, is_w)
            }
        }
        // OP-IMM & OP-IMM-32
        0x13 | 0x1b => {
            let is_w = opcode == 0x1b;
            let sub = match funct3 {
                0 => SubOp::AddSub,
                1 | 5 => SubOp::Shift,
                2 | 3 => SubOp::Compare,
                _ => SubOp::Bitwise,
            };
            (RiscvFormat::I, OpcodeCategory::IntAlu, ExecUnit::Alu, sub, is_w)
        }
        // LUI / AUIPC
        0x37 | 0x17 => (RiscvFormat::U, OpcodeCategory::IntAlu, ExecUnit::Alu, SubOp::UpperImm, false),
        // LOAD
        0x03 => (RiscvFormat::I, OpcodeCategory::Memory, ExecUnit::Lsu, SubOp::Load, (funct3 & 0x3) < 3),
        // STORE
        0x23 => (RiscvFormat::S, OpcodeCategory::Memory, ExecUnit::Lsu, SubOp::Store, (funct3 & 0x3) < 3),
        // AMO
        0x2f => (RiscvFormat::R, OpcodeCategory::Memory, ExecUnit::Lsu, SubOp::Atomic, funct3 == 2),
        // LOAD-FP
        0x07 => (RiscvFormat::I, OpcodeCategory::Memory, ExecUnit::Lsu, SubOp::FpLoad, funct3 == 2),
        // STORE-FP
        0x27 => (RiscvFormat::S, OpcodeCategory::Memory, ExecUnit::Lsu, SubOp::FpStore, funct3 == 2),
        // MADD / MSUB / NMSUB / NMADD
        0x43 | 0x47 | 0x4b | 0x4f => {
            let fmt_bits = (word >> 25) & 0x3;
            (RiscvFormat::R4, OpcodeCategory::Float, ExecUnit::Fpu, SubOp::FpFma, fmt_bits == 0)
        }
        // OP-FP
        0x53 => {
            let fmt_bits = funct7 & 0x3;
            let sub = match funct7 >> 2 {
                0x00..=0x03 | 0x0b => SubOp::FpArith,
                _ => SubOp::FpConvCmp,
            };
            (RiscvFormat::R, OpcodeCategory::Float, ExecUnit::Fpu, sub, fmt_bits == 0)
        }
        // BRANCH
        0x63 => (RiscvFormat::B, OpcodeCategory::Control, ExecUnit::Bru, SubOp::Branch, false),
        // JALR
        0x67 => (RiscvFormat::I, OpcodeCategory::Control, ExecUnit::Bru, SubOp::Jump, false),
        // JAL
        0x6f => (RiscvFormat::J, OpcodeCategory::Control, ExecUnit::Bru, SubOp::Jump, false),
        // MISC-MEM (FENCE / FENCE.I)
        0x0f => (RiscvFormat::I, OpcodeCategory::System, ExecUnit::Fence, SubOp::Fence, funct3 == 1),
        // SYSTEM (CSR / ECALL / EBREAK / MRET / SRET / SFENCE.VMA)
        0x73 => {
            let sub = if funct3 == 0 { SubOp::SysTrap } else { SubOp::Csr };
            (RiscvFormat::I, OpcodeCategory::System, ExecUnit::CsrSys, sub, funct3 >= 4)
        }
        _ => (RiscvFormat::Other, OpcodeCategory::Other, ExecUnit::Other, SubOp::Other, false),
    };

    let imm20 = extract_imm20(word, format);
    DecodedRv32 { raw: word, opcode, format, category, unit, sub_op, is_word_or_single, rd, funct3, rs1, rs2, funct7, imm20 }
}

/// Type similarity $S_{tp}(I_a, I_b)$ via encoding layout field-mask Jaccard overlap.
fn type_similarity(a: &DecodedRv32, b: &DecodedRv32) -> f64 {
    if a.format == b.format {
        return if a.format == RiscvFormat::Other { 0.5 } else { 1.0 };
    }
    let ma = a.format.field_mask();
    let mb = b.format.field_mask();
    let union = (ma | mb).count_ones();
    if union == 0 {
        0.0
    } else {
        (ma & mb).count_ones() as f64 / union as f64
    }
}

/// Opcode similarity $S_{op}(I_a, I_b)$.
fn opcode_similarity(a: &DecodedRv32, b: &DecodedRv32) -> f64 {
    if a.opcode == b.opcode {
        1.0
    } else if a.category == b.category && a.category != OpcodeCategory::Other {
        0.5
    } else {
        0.0
    }
}

/// Sub-semantic similarity $S_{sm}(I_a, I_b)$ modeled across processor execution units.
fn sub_semantic_similarity(a: &DecodedRv32, b: &DecodedRv32) -> f64 {
    if a.unit != b.unit || a.unit == ExecUnit::Other {
        return 0.0;
    }
    let mut score = 0.5;
    if a.sub_op == b.sub_op {
        score += 0.3;
    }
    if a.is_word_or_single == b.is_word_or_single {
        score += 0.2;
    }
    score
}

/// Normalized Hamming similarity $1 - H(x, y) = 1 - \text{HammingDist}(x, y) / \text{bits}$.
#[inline]
fn norm_hamming_sim(x: u32, y: u32, bits: u32) -> f64 {
    debug_assert!(bits > 0 && bits <= 32);
    let mask = if bits == 32 { u32::MAX } else { (1u32 << bits) - 1 };
    let dist = ((x ^ y) & mask).count_ones();
    1.0 - (dist as f64 / bits as f64)
}

/// Field-level similarity $S_F(I_a, I_b)$ (SimFuzz Eq. 2).
fn field_similarity(a: &DecodedRv32, b: &DecodedRv32) -> f64 {
    W_FUNCT3 * norm_hamming_sim(a.funct3 as u32, b.funct3 as u32, 3)
        + W_FUNCT7 * norm_hamming_sim(a.funct7 as u32, b.funct7 as u32, 7)
        + W_RD * norm_hamming_sim(a.rd as u32, b.rd as u32, 5)
        + W_RS1 * norm_hamming_sim(a.rs1 as u32, b.rs1 as u32, 5)
        + W_RS2 * norm_hamming_sim(a.rs2 as u32, b.rs2 as u32, 5)
        + W_IMM * norm_hamming_sim(a.imm20, b.imm20, 20)
}

/// 4-component RISC-V instruction similarity $S(I_a, I_b) \in [0.0, 1.0]$ (SimFuzz Eq. 1).
pub fn instruction_similarity(a: u32, b: u32) -> f64 {
    if a == b {
        return 1.0;
    }
    let da = decode_rv32(a);
    let db = decode_rv32(b);
    let sim = W_TYPE * type_similarity(&da, &db)
        + W_OPCODE * opcode_similarity(&da, &db)
        + W_SUBSEM * sub_semantic_similarity(&da, &db)
        + W_FIELD * field_similarity(&da, &db);
    sim.clamp(0.0, 1.0)
}

/// Segments an instruction stream into basic blocks terminated by Control Transfer
/// Instructions (CTIs), per SimFuzz Sec. III-B-1.
pub fn segment_into_blocks(insns: &[u32]) -> Vec<Vec<u32>> {
    let mut blocks = Vec::new();
    let mut current = Vec::new();
    for &word in insns {
        current.push(word);
        if is_cti(word) {
            blocks.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    blocks
}

/// Block-level mutation similarity `BlockSimilarity(B_1, B_2)` (SimFuzz Alg. 1 & Fig. 1).
///
/// Computes the mean `instruction_similarity` over mutated positions (`B_1[i] != B_2[i]`),
/// matching Fig. 1 (`(0.88 + 0.90) / 2 = 0.89`) while returning `1.0` when `B_1 == B_2`
/// so an unmutated block is never erroneously accepted as `< T`.
pub fn block_similarity(b1: &[u32], b2: &[u32]) -> f64 {
    let size = b1.len().min(b2.len());
    if size == 0 {
        return 0.0;
    }
    let mut sim_sum = 0.0;
    let mut mutated_count = 0usize;
    for i in 0..size {
        if b1[i] != b2[i] {
            sim_sum += instruction_similarity(b1[i], b2[i]);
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
pub fn corpus_block_similarity(b1: &[u32], b2: &[u32]) -> f64 {
    let max_len = b1.len().max(b2.len());
    if max_len == 0 {
        return 1.0;
    }
    let min_len = b1.len().min(b2.len());
    let mut sim_sum = 0.0;
    for i in 0..min_len {
        sim_sum += instruction_similarity(b1[i], b2[i]);
    }
    (sim_sum / max_len as f64).clamp(0.0, 1.0)
}

/// Curated non-CTI RV64GC instruction templates for cross-unit / cross-format mutation.
/// Format: `(opcode, funct3_mask_or_val, funct7_val, format)`.
const NON_CTI_TEMPLATES: &[(u8, u8, u8, RiscvFormat)] = &[
    // RV64I ALU reg-reg (ADD/SUB/SLL/SLT/SLTU/XOR/SRL/SRA/OR/AND)
    (0x33, 0, 0x00, RiscvFormat::R),
    (0x33, 0, 0x20, RiscvFormat::R),
    (0x33, 1, 0x00, RiscvFormat::R),
    (0x33, 2, 0x00, RiscvFormat::R),
    (0x33, 4, 0x00, RiscvFormat::R),
    (0x33, 5, 0x20, RiscvFormat::R),
    (0x33, 6, 0x00, RiscvFormat::R),
    (0x33, 7, 0x00, RiscvFormat::R),
    // RV64I ALU word
    (0x3b, 0, 0x00, RiscvFormat::R),
    (0x3b, 0, 0x20, RiscvFormat::R),
    (0x3b, 1, 0x00, RiscvFormat::R),
    (0x3b, 5, 0x20, RiscvFormat::R),
    // RV64M MUL/DIV/REM
    (0x33, 0, 0x01, RiscvFormat::R),
    (0x33, 1, 0x01, RiscvFormat::R),
    (0x33, 4, 0x01, RiscvFormat::R),
    (0x33, 6, 0x01, RiscvFormat::R),
    (0x3b, 0, 0x01, RiscvFormat::R),
    (0x3b, 4, 0x01, RiscvFormat::R),
    // RV64I ALU imm & imm-32
    (0x13, 0, 0x00, RiscvFormat::I),
    (0x13, 2, 0x00, RiscvFormat::I),
    (0x13, 4, 0x00, RiscvFormat::I),
    (0x13, 6, 0x00, RiscvFormat::I),
    (0x13, 7, 0x00, RiscvFormat::I),
    (0x1b, 0, 0x00, RiscvFormat::I),
    // LUI / AUIPC
    (0x37, 0, 0x00, RiscvFormat::U),
    (0x17, 0, 0x00, RiscvFormat::U),
    // LOAD (LB/LH/LW/LD/LBU/LHU/LWU)
    (0x03, 0, 0x00, RiscvFormat::I),
    (0x03, 2, 0x00, RiscvFormat::I),
    (0x03, 3, 0x00, RiscvFormat::I),
    (0x03, 6, 0x00, RiscvFormat::I),
    // STORE (SB/SH/SW/SD)
    (0x23, 0, 0x00, RiscvFormat::S),
    (0x23, 2, 0x00, RiscvFormat::S),
    (0x23, 3, 0x00, RiscvFormat::S),
    // AMO (AMOADD.W/D, AMOSWAP.D, LR.D/SC.D)
    (0x2f, 2, 0x00, RiscvFormat::R),
    (0x2f, 3, 0x00, RiscvFormat::R),
    (0x2f, 3, 0x04, RiscvFormat::R),
    // FP Load / Store / Op (FLW/FLD, FSW/FSD, FADD.S/D, FMUL.D, FDIV.D)
    (0x07, 2, 0x00, RiscvFormat::I),
    (0x07, 3, 0x00, RiscvFormat::I),
    (0x27, 2, 0x00, RiscvFormat::S),
    (0x27, 3, 0x00, RiscvFormat::S),
    (0x53, 0, 0x00, RiscvFormat::R),
    (0x53, 0, 0x01, RiscvFormat::R),
    (0x53, 0, 0x09, RiscvFormat::R),
    (0x53, 0, 0x0d, RiscvFormat::R),
    // FENCE
    (0x0f, 0, 0x00, RiscvFormat::I),
];

/// Synthesizes a valid non-CTI 32-bit RISC-V instruction from a template and RNG.
fn synthesize_non_cti(rng: &mut impl RngCore) -> u32 {
    let idx = (rng.next_u64() as usize) % NON_CTI_TEMPLATES.len();
    let (opcode, funct3, funct7, format) = NON_CTI_TEMPLATES[idx];
    let rd = ((rng.next_u64() % 31) + 1) as u32; // x1..x31
    let rs1 = (rng.next_u64() % 32) as u32;
    let rs2 = (rng.next_u64() % 32) as u32;
    let imm = rng.next_u32();
    let word = match format {
        RiscvFormat::R => {
            ((funct7 as u32) << 25)
                | (rs2 << 20)
                | (rs1 << 15)
                | ((funct3 as u32) << 12)
                | (rd << 7)
                | (opcode as u32)
        }
        RiscvFormat::I => {
            let imm12 = if opcode == 0x0f { 0x0ff } else { imm & 0xfff };
            (imm12 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (rd << 7) | (opcode as u32)
        }
        RiscvFormat::S => {
            let imm12 = imm & 0xfff;
            let hi = (imm12 >> 5) & 0x7f;
            let lo = imm12 & 0x1f;
            (hi << 25) | (rs2 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (lo << 7) | (opcode as u32)
        }
        RiscvFormat::U => (imm & 0xffff_f000) | (rd << 7) | (opcode as u32),
        _ => ((funct7 as u32) << 25) | (rs2 << 20) | (rs1 << 15) | ((funct3 as u32) << 12) | (rd << 7) | 0x33,
    };
    debug_assert!(!is_cti(word));
    word
}

/// Mutates a single non-CTI RISC-V 32-bit instruction, guaranteeing the result is non-CTI.
fn mutate_non_cti_word(word: u32, rng: &mut impl RngCore) -> u32 {
    debug_assert!(!is_cti(word));
    let choice = rng.next_u64() % 10;
    let candidate = if choice < 6 {
        // Cross-unit / cross-format instruction substitution (expands input space strongly)
        synthesize_non_cti(rng)
    } else if choice < 8 {
        // Opcode-preserving field mutation (operands + funct3/imm bits)
        let decoded = decode_rv32(word);
        let flip_mask = match decoded.format {
            RiscvFormat::R => {
                let rd = ((rng.next_u64() % 31) + 1) as u32;
                let rs1 = (rng.next_u64() % 32) as u32;
                let rs2 = (rng.next_u64() % 32) as u32;
                let f3 = (rng.next_u64() % 8) as u32;
                return (word & 0xfe00_007f) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7);
            }
            RiscvFormat::I | RiscvFormat::S => 0xffff_f000 | (0x1f << 7),
            RiscvFormat::U => 0xffff_ff80,
            _ => 0xffff_ff80,
        };
        let rand_bits = rng.next_u32();
        (word & !flip_mask) | (rand_bits & flip_mask)
    } else {
        // Operand-only flip while keeping opcode and funct fields
        let rd = ((rng.next_u64() % 31) + 1) as u32;
        let rs1 = (rng.next_u64() % 32) as u32;
        let rs2 = (rng.next_u64() % 32) as u32;
        (word & 0xfe00_707f) | (rs2 << 20) | (rs1 << 15) | (rd << 7)
    };
    if is_cti(candidate) || candidate == word {
        synthesize_non_cti(rng)
    } else {
        candidate
    }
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
    block: &[u32],
    rng: &mut impl RngCore,
    threshold: f64,
    retries: usize,
) -> (Vec<u32>, f64, bool) {
    let non_cti_positions: Vec<usize> =
        block.iter().enumerate().filter_map(|(i, &w)| (!is_cti(w)).then_some(i)).collect();
    if non_cti_positions.is_empty() {
        return (block.to_vec(), 1.0, false);
    }

    let mut best_block = block.to_vec();
    let mut best_sim = 1.0_f64;
    let attempts = retries.max(1);

    for _ in 0..attempts {
        let mut cand = block.to_vec();
        // Select 1..=non_cti_positions.len() non-CTI instructions to mutate
        let count = 1 + ((rng.next_u64() as usize) % non_cti_positions.len());
        for k in 0..count {
            let pos = non_cti_positions[(k + (rng.next_u64() as usize)) % non_cti_positions.len()];
            cand[pos] = mutate_non_cti_word(block[pos], rng);
        }
        let sim = block_similarity(block, &cand);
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

fn decode_le_word(bytes: &[u8]) -> Option<u32> {
    (bytes.len() >= 4).then(|| u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
}

/// Extracts the ordered 32-bit RISC-V instruction stream from a `Sample`
/// (`shadow.prelude` + primary `$encoding` + `shadow.fallthrough` + `shadow.untaken_target`).
pub fn extract_sample_insns(sample: &Sample) -> Vec<u32> {
    let mut insns = Vec::new();
    if let Some(spec) = &sample.shadow {
        for bytes in &spec.prelude {
            if let Some(w) = decode_le_word(bytes) {
                insns.push(w);
            }
        }
    }
    if let Some((bits, width, _)) = sample.pre_registers.get("$encoding").and_then(read_bitvec) {
        if width == 32 {
            insns.push(bits as u32);
        }
    }
    if let Some(spec) = &sample.shadow {
        for bytes in &spec.fallthrough {
            if let Some(w) = decode_le_word(bytes) {
                insns.push(w);
            }
        }
        for bytes in &spec.untaken_target {
            if let Some(w) = decode_le_word(bytes) {
                insns.push(w);
            }
        }
    }
    insns
}

/// Perturbs 1–2 mutable GPRs in `sample.pre_registers` to diversify data-flow operands
/// (especially useful when the sole instruction in a block is a CTI).
fn perturb_gpr_operands(sample: &mut Sample, rng: &mut impl RngCore) -> Vec<Value> {
    let gprs: Vec<String> = sample
        .pre_registers
        .keys()
        .filter(|k| {
            k.strip_prefix('x')
                .and_then(|n| n.parse::<u8>().ok())
                .is_some_and(|idx| (1..=31).contains(&idx))
        })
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
///   (`Ext_CSR_Check_Failure(())`, cleared `post_registers`/`checks`) so DUT vs REF validates it.
pub fn apply_simfuzz_block_mutation(
    sample: &mut Sample,
    rng: &mut impl RngCore,
    threshold: f64,
    retries: usize,
    switch_hardware_only: bool,
) -> (Value, SimFuzzMutationStats) {
    let orig_insns = extract_sample_insns(sample);
    let mut stats = SimFuzzMutationStats::default();
    let mut ops = Vec::new();

    if !orig_insns.is_empty() {
        let blocks = segment_into_blocks(&orig_insns);
        stats.blocks_total = blocks.len();
        let mut mutated_stream = Vec::with_capacity(orig_insns.len());
        let mut sim_sum = 0.0;

        for block in &blocks {
            stats.cti_preserved += block.iter().filter(|&&w| is_cti(w)).count();
            let (mutated_block, sim, accepted) = mutate_block_similarity_guided(block, rng, threshold, retries);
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

        // Write mutated instructions back in the exact same order as `extract_sample_insns`.
        let mut cursor = 0usize;
        if let Some(spec) = sample.shadow.as_mut() {
            for bytes in &mut spec.prelude {
                if bytes.len() >= 4 && cursor < mutated_stream.len() {
                    let w = mutated_stream[cursor];
                    bytes[..4].copy_from_slice(&w.to_le_bytes());
                    cursor += 1;
                }
            }
        }
        if let Some((old_bits, width, wrapped)) = sample.pre_registers.get("$encoding").and_then(read_bitvec) {
            if width == 32 && cursor < mutated_stream.len() {
                let new_word = mutated_stream[cursor];
                cursor += 1;
                if new_word as u64 != old_bits {
                    sample
                        .pre_registers
                        .insert("$encoding".to_owned(), write_bitvec(new_word as u64, 32, wrapped));
                    ops.push(json!({
                        "simfuzz_encoding": true,
                        "old": format!("0x{:08x}", old_bits as u32),
                        "new": format!("0x{:08x}", new_word),
                        "mean_block_sim": stats.mean_block_similarity,
                    }));
                }
            }
        }
        if let Some(spec) = sample.shadow.as_mut() {
            for bytes in &mut spec.fallthrough {
                if bytes.len() >= 4 && cursor < mutated_stream.len() {
                    let w = mutated_stream[cursor];
                    bytes[..4].copy_from_slice(&w.to_le_bytes());
                    cursor += 1;
                }
            }
            for bytes in &mut spec.untaken_target {
                if bytes.len() >= 4 && cursor < mutated_stream.len() {
                    let w = mutated_stream[cursor];
                    bytes[..4].copy_from_slice(&w.to_le_bytes());
                    cursor += 1;
                }
            }
        }
    }

    // Perturb GPR operands as well (guarantees diversity even for single-CTI blocks)
    if ops.is_empty() || rng.next_u64() % 2 == 0 {
        ops.extend(perturb_gpr_operands(sample, rng));
    }

    if switch_hardware_only {
        sample.sample_id = 0;
        sample.result = json!({"ctor": "Ext_CSR_Check_Failure", "value": {"unit": true}});
        sample.ret_val = "Ext_CSR_Check_Failure(())".to_owned();
        sample.checks = ExpectedStateChecks::default();
        sample.post_registers.clear();
        for cell in &mut sample.post_memory {
            if cell.value.is_none() {
                cell.value = Some(0);
            }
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
    anchors: VecDeque<Vec<u32>>,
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
    global_anchors: VecDeque<Vec<u32>>,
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
    pub fn observe(&mut self, sample: &Sample, class_idx: Option<usize>) -> SimFuzzOutcome {
        let block = extract_sample_insns(sample);
        self.evaluated += 1;

        let max_sim = if block.is_empty() {
            1.0
        } else {
            let class_max = class_idx
                .and_then(|c| self.per_class.get(&c))
                .map(|st| {
                    st.anchors
                        .iter()
                        .map(|anchor| corpus_block_similarity(&block, anchor))
                        .fold(0.0_f64, f64::max)
                })
                .unwrap_or(0.0);
            if class_max > 0.0 {
                class_max
            } else {
                self.global_anchors
                    .iter()
                    .map(|anchor| corpus_block_similarity(&block, anchor))
                    .fold(0.0_f64, f64::max)
            }
        };

        let is_novel = !block.is_empty()
            && (self.global_anchors.is_empty() || max_sim < self.threshold);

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
        let mean_max_sim = if self.evaluated == 0 {
            0.0
        } else {
            self.sum_max_similarity / self.evaluated as f64
        };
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
        let add_x1_x2_x3: u32 = 0x0031_00b3; // add x1, x2, x3
        let add_x1_x2_x4: u32 = 0x0041_00b3; // add x1, x2, x4 (same opcode/unit/subop, 1 reg diff)
        let sub_x1_x2_x3: u32 = 0x4031_00b3; // sub x1, x2, x3 (same opcode/unit/subop, funct7 bit)
        let mul_x1_x2_x3: u32 = 0x0231_00b3; // mul x1, x2, x3 (same opcode/format, diff unit MulDiv)
        let ld_x5_x6: u32 = 0x0083_3283; // ld x5, 8(x6) (I-type, Memory, LSU)
        let fadd_d: u32 = 0x0241_80d3; // fadd.d f1, f3, f4 (R-type, Float, FPU)

        assert_eq!(instruction_similarity(add_x1_x2_x3, add_x1_x2_x3), 1.0);
        let s_near = instruction_similarity(add_x1_x2_x3, add_x1_x2_x4);
        let s_sub = instruction_similarity(add_x1_x2_x3, sub_x1_x2_x3);
        let s_mul = instruction_similarity(add_x1_x2_x3, mul_x1_x2_x3);
        let s_ld = instruction_similarity(add_x1_x2_x3, ld_x5_x6);
        let s_fp = instruction_similarity(add_x1_x2_x3, fadd_d);

        // Symmetry
        assert!((s_ld - instruction_similarity(ld_x5_x6, add_x1_x2_x3)).abs() < 1e-12);
        assert!((s_fp - instruction_similarity(fadd_d, add_x1_x2_x3)).abs() < 1e-12);

        // Bounds & semantic ordering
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
        let addi = 0x0010_8093; // addi x1, x1, 1 (non-CTI)
        let add = 0x0020_81b3; // add x3, x1, x2 (non-CTI)
        let beq = 0x0020_8463; // beq x1, x2, 8 (CTI)
        let jalr = 0x0000_8067; // jalr x0, 0(x1) (CTI)
        let ecall = 0x0000_0073; // ecall (CTI)

        assert!(!is_cti(addi));
        assert!(!is_cti(add));
        assert!(is_cti(beq));
        assert!(is_cti(jalr));
        assert!(is_cti(ecall));

        let blocks = segment_into_blocks(&[addi, add, beq, addi, jalr, add]);
        assert_eq!(blocks.len(), 3);
        assert_eq!(blocks[0], vec![addi, add, beq]);
        assert_eq!(blocks[1], vec![addi, jalr]);
        assert_eq!(blocks[2], vec![add]);
    }

    #[test]
    fn block_mutation_preserves_ctis_and_switches_hardware_only() {
        let addi = 0x0010_8093;
        let auipc = 0x0000_0117;
        let jalr = 0x0000_8067; // CTI
        let mut sample = sample_with_insns(addi, vec![auipc], vec![jalr]);
        let mut rng = ChaCha8Rng::seed_from_u64(0x51aF_u64);

        let (_ops, stats) =
            apply_simfuzz_block_mutation(&mut sample, &mut rng, DEFAULT_SIMILARITY_THRESHOLD, DEFAULT_BLOCK_RETRIES, true);

        assert_eq!(stats.blocks_total, 1);
        assert_eq!(stats.cti_preserved, 1);
        assert!(stats.blocks_mutated >= 1);

        // CTI in fallthrough MUST remain bit-for-bit identical
        let after = extract_sample_insns(&sample);
        assert_eq!(after.len(), 3);
        assert_eq!(after[2], jalr, "CTI instruction must never be mutated");
        assert!(after[0] != auipc || after[1] != addi, "at least one non-CTI instruction must mutate");

        // Hardware-only switch
        assert_eq!(sample.ret_val, "Ext_CSR_Check_Failure(())");
        assert!(sample.post_registers.is_empty());
    }

    #[test]
    fn tracker_novelty_and_coverage_free_energy_behave_faithfully() {
        let mut tracker = SimFuzzTracker::new(DEFAULT_SIMILARITY_THRESHOLD);
        let add = sample_with_insns(0x0031_00b3, vec![], vec![]); // add x1, x2, x3
        let add_near = sample_with_insns(0x0041_00b3, vec![], vec![]); // add x1, x2, x4 (sim > 0.85)
        let ld = sample_with_insns(0x0083_3283, vec![], vec![]); // ld x5, 8(x6) (sim < 0.5)

        // First sample is always novel
        let o1 = tracker.observe(&add, Some(0));
        assert_eq!(o1.novel, 1);

        // Identical / very similar sample is rejected as redundant
        let o2 = tracker.observe(&add_near, Some(0));
        assert_eq!(o2.novel, 0);
        assert!(o2.max_similarity > 0.8);

        // Cross-unit dissimilar sample expands input space (< 0.5) -> novel
        let o3 = tracker.observe(&ld, Some(0));
        assert_eq!(o3.novel, 1);
        assert!(o3.max_similarity < DEFAULT_SIMILARITY_THRESHOLD);

        // Class 1 with repeated identical samples should have lower energy than expanding class 0
        let _ = tracker.observe(&add, Some(1));
        for _ in 0..8 {
            let _ = tracker.observe(&add, Some(1));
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
}
