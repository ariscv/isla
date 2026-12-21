//! 离线 ELF 重放预处理子命令（`isarch replay-dag-cov`）：
//! - 调用 `spike --log-commits`（要求 Spike 构建时启用 `--enable-commitlog`）抓取逐步指令与前态；
//! - 通过静态编码掩码快速定位候选 `clause_id` / `ResidentPath`（零 Z3 求解）；
//! - 通过纯具体常量代入求值 `ResidentPath` 的路径断言与激活守卫树，生成规范 `DagClassKey`；
//! - 复用 `OfflineDagCovTagger` 与 `DagCoverageTracker` 核心，保证在线与离线口径严格一致；
//! - 对不支持的极端表达式（如浮点原语、未解释函数）或未绑定符号做显式统计记录，绝不静默误判。

use super::dag_coverage::{
    aggregate_replay_timeseries, parse_replay_manifest, DagClassKey, DagCoverageTracker, GuardArm, OfflineDagCovTagger,
    OfflineElfTagRecord,
};
use crate::isarch::resident::ResidentPath;
use goblin::elf::{program_header as ph, Elf};
use isla_lib::bitvector::BV;
use isla_lib::executor::RegionRecordOutcome;
use isla_lib::ir::{BitsSegment, SharedState, Val};
use isla_lib::smt::smtlib::{bits64, Def, Exp};
use isla_lib::smt::{Event, Sym};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// `isarch replay-dag-cov` 运行配置。
#[derive(Clone, Debug)]
pub struct ReplayDagCovConfig {
    pub manifest_path: PathBuf,
    pub output_path: PathBuf,
    pub interval_secs: Option<f64>,
    pub timeseries_output_path: Option<PathBuf>,
    pub spike_bin: PathBuf,
    pub spike_isa: String,
    pub spike_timeout: Duration,
    pub max_steps_per_elf: usize,
}

impl ReplayDagCovConfig {
    pub fn resolved_timeseries_output(&self) -> PathBuf {
        if let Some(path) = &self.timeseries_output_path {
            return path.clone();
        }
        let stem =
            self.output_path.file_stem().and_then(|s| s.to_str()).filter(|s| !s.is_empty()).unwrap_or("replay-dag-cov");
        let parent = self.output_path.parent().unwrap_or_else(|| Path::new("."));
        parent.join(format!("{stem}.timeseries.jsonl"))
    }
}

/// 离线求值诊断统计：明确记录不支持表达式与未绑定符号，绝不静默误判。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayEvalDiagnostics {
    pub total_steps: usize,
    pub matched_steps: usize,
    pub unmatched_encoding_steps: usize,
    pub assertion_rejected_paths: usize,
    pub unsupported_expr_events: usize,
    pub unbound_symbol_events: usize,
    pub spike_failures: usize,
}

/// Spike 单步执行前的具体架构状态快照。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcreteStepPreState {
    pub pc: u64,
    pub privilege: u8,
    pub encoding: u32,
    pub width: u32,
    pub xregs: [u64; 32],
    pub fregs: [u64; 32],
    pub csrs: BTreeMap<String, u64>,
    pub memory: BTreeMap<u64, u8>,
}

/// 解析单行 Spike `--log-commits` 文本后的提交事件。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpikeCommit {
    XReg(usize, u64),
    FReg(usize, u64),
    Csr(String, u64),
    MemRead(u64),
    MemWrite(u64, u64, usize),
}

/// 单行 Spike commitlog 指令条目。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpikeCommitLine {
    pub privilege: u8,
    pub pc: u64,
    pub encoding: u32,
    pub width: u32,
    pub commits: Vec<SpikeCommit>,
}

fn parse_hex_u64(token: &str) -> Option<u64> {
    let hex = token.strip_prefix("0x").or_else(|| token.strip_prefix("0X"))?;
    if hex.is_empty() || hex.len() > 16 {
        return None;
    }
    u64::from_str_radix(hex, 16).ok()
}

/// 解析 Spike `--log-commits` 单行输出：
/// 形如 `core   0: 3 0x0000000080000000 (0x00100093) x1  0x0000000000000001`。
pub fn parse_spike_commit_line(line: &str) -> Option<SpikeCommitLine> {
    let trimmed = line.trim();
    let after_colon = trimmed.strip_prefix("core")?.split_once(':')?.1.trim();
    let mut tokens = after_colon.split_whitespace();
    let priv_tok = tokens.next()?;
    let privilege: u8 = priv_tok.parse().ok()?;
    let pc = parse_hex_u64(tokens.next()?)?;
    let enc_tok = tokens.next()?;
    let enc_inner = enc_tok.strip_prefix('(')?.strip_suffix(')')?;
    let enc_hex = enc_inner.strip_prefix("0x").or_else(|| enc_inner.strip_prefix("0X"))?;
    let width = if enc_hex.len() <= 4 { 16 } else { 32 };
    let encoding = u32::from_str_radix(enc_hex, 16).ok()?;

    let rest: Vec<&str> = tokens.collect();
    let mut commits = Vec::new();
    let mut i = 0usize;
    while i < rest.len() {
        let tok = rest[i];
        if let Some(reg_idx_str) = tok.strip_prefix('x') {
            if let Ok(reg_idx) = reg_idx_str.parse::<usize>() {
                if reg_idx < 32 {
                    if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                        commits.push(SpikeCommit::XReg(reg_idx, val));
                        i += 2;
                        continue;
                    }
                }
            }
        } else if let Some(reg_idx_str) = tok.strip_prefix('f') {
            if let Ok(reg_idx) = reg_idx_str.parse::<usize>() {
                if reg_idx < 32 {
                    if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                        commits.push(SpikeCommit::FReg(reg_idx, val));
                        i += 2;
                        continue;
                    }
                }
            }
        } else if tok == "mem" {
            if let Some(addr) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                if let Some(val_tok) = rest.get(i + 2) {
                    if let Some(val) = parse_hex_u64(val_tok) {
                        let hex_digits = val_tok.trim_start_matches("0x").trim_start_matches("0X").len();
                        let byte_len = (hex_digits / 2).clamp(1, 8);
                        commits.push(SpikeCommit::MemWrite(addr, val, byte_len));
                        i += 3;
                        continue;
                    }
                }
                commits.push(SpikeCommit::MemRead(addr));
                i += 2;
                continue;
            }
        } else if let Some(rest_csr) = tok.strip_prefix('c') {
            if let Some((num_part, csr_name)) = rest_csr.split_once('_') {
                if num_part.bytes().all(|b| b.is_ascii_digit()) && !csr_name.is_empty() {
                    if let Some(val) = rest.get(i + 1).and_then(|v| parse_hex_u64(v)) {
                        commits.push(SpikeCommit::Csr(csr_name.to_owned(), val));
                        i += 2;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }

    Some(SpikeCommitLine { privilege, pc, encoding, width, commits })
}

/// 从 ELF 的 `PT_LOAD` 段加载初始内存镜像（用于具体求值访存前态）。
pub fn load_elf_initial_memory(elf_path: &Path) -> Result<BTreeMap<u64, u8>, String> {
    let bytes = fs::read(elf_path).map_err(|e| format!("读取 ELF {} 失败：{e}", elf_path.display()))?;
    let elf = Elf::parse(&bytes).map_err(|e| format!("解析 ELF {} 失败：{e}", elf_path.display()))?;
    let mut mem = BTreeMap::new();
    for phdr in &elf.program_headers {
        if phdr.p_type != ph::PT_LOAD {
            continue;
        }
        let file_offset = phdr.p_offset as usize;
        let file_size = phdr.p_filesz as usize;
        let mem_size = phdr.p_memsz as usize;
        let base_addr = phdr.p_vaddr;
        if file_offset.saturating_add(file_size) > bytes.len() {
            return Err(format!("ELF {} 的 PT_LOAD 段越界", elf_path.display()));
        }
        for (i, &b) in bytes[file_offset..file_offset + file_size].iter().enumerate() {
            mem.insert(base_addr.wrapping_add(i as u64), b);
        }
        for i in file_size..mem_size {
            mem.insert(base_addr.wrapping_add(i as u64), 0);
        }
    }
    Ok(mem)
}

/// 从 Spike commitlog 文本与初始内存构建逐步执行前态序列。
pub fn build_step_prestates(
    commitlog: &str,
    initial_memory: BTreeMap<u64, u8>,
    max_steps: usize,
) -> Vec<ConcreteStepPreState> {
    let mut xregs = [0u64; 32];
    let mut fregs = [0u64; 32];
    let mut csrs = BTreeMap::new();
    let mut memory = initial_memory;
    let mut steps = Vec::new();

    for line in commitlog.lines() {
        if steps.len() >= max_steps {
            break;
        }
        let Some(parsed) = parse_spike_commit_line(line) else {
            continue;
        };
        steps.push(ConcreteStepPreState {
            pc: parsed.pc,
            privilege: parsed.privilege,
            encoding: parsed.encoding,
            width: parsed.width,
            xregs,
            fregs,
            csrs: csrs.clone(),
            memory: memory.clone(),
        });
        for commit in parsed.commits {
            match commit {
                SpikeCommit::XReg(idx, val) => {
                    if idx != 0 && idx < 32 {
                        xregs[idx] = val;
                    }
                }
                SpikeCommit::FReg(idx, val) => {
                    if idx < 32 {
                        fregs[idx] = val;
                    }
                }
                SpikeCommit::Csr(name, val) => {
                    csrs.insert(name, val);
                }
                SpikeCommit::MemRead(_) => {}
                SpikeCommit::MemWrite(addr, val, byte_len) => {
                    for b in 0..byte_len {
                        memory.insert(addr.wrapping_add(b as u64), ((val >> (b * 8)) & 0xff) as u8);
                    }
                }
            }
        }
    }
    steps
}

/// 静态编码掩码：用于在零 Z3 下 O(1) 过滤候选 `ResidentPath`。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticEncodingMask {
    pub width: u32,
    pub fixed_mask: u32,
    pub fixed_value: u32,
}

impl StaticEncodingMask {
    #[inline]
    pub fn matches(&self, encoding: u32, width: u32) -> bool {
        self.width == width && (encoding & self.fixed_mask) == self.fixed_value
    }
}

/// 从 `Exp<Sym>` 提取静态位掩码（返回 `(width, fixed_mask, fixed_value)`，低位在 LSB）。
fn exp_encoding_mask(exp: &Exp<Sym>, defs: &HashMap<Sym, Exp<Sym>>, depth: usize) -> Option<(u32, u32, u32)> {
    if depth > 64 {
        return None;
    }
    match exp {
        Exp::Bits64(bv) => {
            let w = bv.len();
            if w == 0 || w > 32 {
                return None;
            }
            let mask = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
            Some((w, mask, (bv.lower_u64() as u32) & mask))
        }
        Exp::Bits(bits) => {
            let w = bits.len() as u32;
            if w == 0 || w > 32 {
                return None;
            }
            let mut val = 0u32;
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    val |= 1u32 << i;
                }
            }
            let mask = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
            Some((w, mask, val))
        }
        Exp::Var(sym) => {
            if let Some(def) = defs.get(sym) {
                exp_encoding_mask(def, defs, depth + 1)
            } else {
                None
            }
        }
        Exp::Concat(hi, lo) => {
            let (hw, hm, hv) = exp_encoding_mask(hi, defs, depth + 1)?;
            let (lw, lm, lv) = exp_encoding_mask(lo, defs, depth + 1)?;
            let w = hw + lw;
            if w > 32 {
                return None;
            }
            Some((w, (hm << lw) | lm, (hv << lw) | lv))
        }
        Exp::Extract(hi, lo, inner) => {
            let w = hi.checked_sub(*lo)?.checked_add(1)?;
            if w > 32 {
                return None;
            }
            if let Some((_, im, iv)) = exp_encoding_mask(inner, defs, depth + 1) {
                let mask = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
                Some((w, (im >> lo) & mask, (iv >> lo) & mask))
            } else {
                Some((w, 0, 0))
            }
        }
        Exp::ZeroExtend(ext, inner) => {
            let (iw, im, iv) = exp_encoding_mask(inner, defs, depth + 1)?;
            let w = iw + ext;
            if w > 32 {
                return None;
            }
            let ext_mask = if *ext == 32 { u32::MAX } else { ((1u32 << ext) - 1) << iw };
            Some((w, im | ext_mask, iv))
        }
        _ => None,
    }
}

/// 从 `Val<B>` 与符号定义表提取静态编码掩码。
pub fn extract_static_encoding_mask<B: BV>(
    val: &Val<B>,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
) -> Option<StaticEncodingMask> {
    match val {
        Val::Bits(bv) => {
            let w = bv.len();
            if w != 16 && w != 32 {
                return None;
            }
            let mask = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
            Some(StaticEncodingMask { width: w, fixed_mask: mask, fixed_value: (bv.lower_u64() as u32) & mask })
        }
        Val::MixedBits(segments) => {
            // `MixedBits` 高位在前、低位在后。
            let mut total_w = 0u32;
            let mut fixed_mask = 0u32;
            let mut fixed_value = 0u32;
            for seg in segments {
                match seg {
                    BitsSegment::Concrete(bv) => {
                        let w = bv.len();
                        if total_w + w > 32 {
                            return None;
                        }
                        let m = if w == 32 { u32::MAX } else { (1u32 << w) - 1 };
                        fixed_mask = (fixed_mask << w) | m;
                        fixed_value = (fixed_value << w) | ((bv.lower_u64() as u32) & m);
                        total_w += w;
                    }
                    BitsSegment::Symbolic(sym) => {
                        if let Some((w, m, v)) = exp_encoding_mask(&Exp::Var(*sym), defs, 0) {
                            if total_w + w > 32 {
                                return None;
                            }
                            fixed_mask = (fixed_mask << w) | m;
                            fixed_value = (fixed_value << w) | v;
                            total_w += w;
                        } else if let Some(&w) = sym_lengths.get(sym) {
                            if total_w + w > 32 {
                                return None;
                            }
                            fixed_mask <<= w;
                            fixed_value <<= w;
                            total_w += w;
                        } else {
                            return None;
                        }
                    }
                }
            }
            if total_w == 16 || total_w == 32 {
                Some(StaticEncodingMask { width: total_w, fixed_mask, fixed_value })
            } else {
                None
            }
        }
        Val::Symbolic(sym) => {
            if let Some((w, m, v)) = exp_encoding_mask(&Exp::Var(*sym), defs, 0) {
                if w == 16 || w == 32 {
                    return Some(StaticEncodingMask { width: w, fixed_mask: m, fixed_value: v });
                }
            }
            if let Some(&w) = sym_lengths.get(sym) {
                if w == 16 || w == 32 {
                    return Some(StaticEncodingMask { width: w, fixed_mask: 0, fixed_value: 0 });
                }
            }
            None
        }
        _ => None,
    }
}

/// 纯具体常量求值结果：显式区分具体值、不支持表达式与未绑定符号。
#[derive(Clone, Debug, PartialEq)]
pub enum ConcreteEvalResult {
    Value(Exp<Sym>),
    Unsupported(&'static str),
    Unbound(Sym),
}

/// 纯具体常量代入求值器（零 Z3）：
/// - 递归/记忆化替换 `Exp::Var(sym)`（优先查具体绑定 `env`，再查 `DefineConst` 定义 `defs`）；
/// - 使用 `isla-lib` 内置 `Exp::eval()` 完成位向量与布尔常折叠；
/// - 遇到浮点原语、未解释函数 `App` 或数组读写 `Select`/`Store` 时显式返回 `Unsupported`，绝不静默猜值。
pub struct ConcreteEvaluator<'a> {
    defs: &'a HashMap<Sym, Exp<Sym>>,
    env: HashMap<Sym, Exp<Sym>>,
    cache: HashMap<Sym, ConcreteEvalResult>,
    visiting: HashSet<Sym>,
}

impl<'a> ConcreteEvaluator<'a> {
    pub fn new(defs: &'a HashMap<Sym, Exp<Sym>>, env: HashMap<Sym, Exp<Sym>>) -> Self {
        Self { defs, env, cache: HashMap::new(), visiting: HashSet::new() }
    }

    pub fn bind(&mut self, sym: Sym, val: Exp<Sym>) {
        self.env.insert(sym, val);
        self.cache.clear();
    }

    pub fn eval_sym(&mut self, sym: Sym) -> ConcreteEvalResult {
        if let Some(val) = self.env.get(&sym) {
            return ConcreteEvalResult::Value(val.clone());
        }
        if let Some(cached) = self.cache.get(&sym) {
            return cached.clone();
        }
        if !self.visiting.insert(sym) {
            return ConcreteEvalResult::Unsupported("cyclic_define_const");
        }
        let res = match self.defs.get(&sym) {
            Some(def) => self.eval_exp(def),
            None => ConcreteEvalResult::Unbound(sym),
        };
        self.visiting.remove(&sym);
        self.cache.insert(sym, res.clone());
        res
    }

    pub fn eval_bool(&mut self, exp: &Exp<Sym>) -> Result<bool, ConcreteEvalResult> {
        match self.eval_exp(exp) {
            ConcreteEvalResult::Value(Exp::Bool(b)) => Ok(b),
            ConcreteEvalResult::Value(_) => Err(ConcreteEvalResult::Unsupported("non_bool_guard")),
            other => Err(other),
        }
    }

    pub fn eval_exp(&mut self, exp: &Exp<Sym>) -> ConcreteEvalResult {
        match exp {
            Exp::Var(sym) => self.eval_sym(*sym),
            Exp::Bits(_) | Exp::Bits64(_) | Exp::Bool(_) | Exp::Enum(_) => ConcreteEvalResult::Value(exp.clone()),
            Exp::Not(inner) => match self.eval_exp(inner) {
                ConcreteEvalResult::Value(v) => ConcreteEvalResult::Value(Exp::Not(Box::new(v)).eval()),
                other => other,
            },
            Exp::And(a, b) => match self.eval_exp(a) {
                ConcreteEvalResult::Value(Exp::Bool(false)) => ConcreteEvalResult::Value(Exp::Bool(false)),
                ConcreteEvalResult::Value(va) => match self.eval_exp(b) {
                    ConcreteEvalResult::Value(vb) => {
                        ConcreteEvalResult::Value(Exp::And(Box::new(va), Box::new(vb)).eval())
                    }
                    other => other,
                },
                other => other,
            },
            Exp::Or(a, b) => match self.eval_exp(a) {
                ConcreteEvalResult::Value(Exp::Bool(true)) => ConcreteEvalResult::Value(Exp::Bool(true)),
                ConcreteEvalResult::Value(va) => match self.eval_exp(b) {
                    ConcreteEvalResult::Value(vb) => {
                        ConcreteEvalResult::Value(Exp::Or(Box::new(va), Box::new(vb)).eval())
                    }
                    other => other,
                },
                other => other,
            },
            Exp::Ite(c, t, e) => match self.eval_exp(c) {
                ConcreteEvalResult::Value(Exp::Bool(true)) => self.eval_exp(t),
                ConcreteEvalResult::Value(Exp::Bool(false)) => self.eval_exp(e),
                ConcreteEvalResult::Value(_) => ConcreteEvalResult::Unsupported("non_bool_ite_cond"),
                other => other,
            },
            Exp::App(..) => ConcreteEvalResult::Unsupported("uninterpreted_app"),
            Exp::Select(..) | Exp::Store(..) => ConcreteEvalResult::Unsupported("smt_array_op"),
            Exp::FPConstant(..)
            | Exp::FPRoundingMode(..)
            | Exp::FPUnary(..)
            | Exp::FPRoundingUnary(..)
            | Exp::FPBinary(..)
            | Exp::FPRoundingBinary(..)
            | Exp::FPfma(..) => ConcreteEvalResult::Unsupported("floating_point_op"),
            _ => self.substitute_and_fold(exp),
        }
    }

    fn substitute_and_fold(&mut self, exp: &Exp<Sym>) -> ConcreteEvalResult {
        match exp {
            Exp::Eq(a, b) => {
                let va = match self.eval_exp(a) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let vb = match self.eval_exp(b) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                match concrete_eq(&va, &vb) {
                    Some(eq) => ConcreteEvalResult::Value(Exp::Bool(eq)),
                    None => ConcreteEvalResult::Unsupported("incomparable_eq"),
                }
            }
            Exp::Neq(a, b) => {
                let va = match self.eval_exp(a) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let vb = match self.eval_exp(b) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                match concrete_eq(&va, &vb) {
                    Some(eq) => ConcreteEvalResult::Value(Exp::Bool(!eq)),
                    None => ConcreteEvalResult::Unsupported("incomparable_neq"),
                }
            }
            Exp::Bvnot(a) => self.eval_bv_unary(a, |v, w| (!v) & bv_mask(w)),
            Exp::Bvneg(a) => self.eval_bv_unary(a, |v, w| 0u128.wrapping_sub(v) & bv_mask(w)),
            Exp::Bvand(a, b) => self.eval_bv_bin(a, b, |x, y, w| (x & y) & bv_mask(w)),
            Exp::Bvor(a, b) => self.eval_bv_bin(a, b, |x, y, w| (x | y) & bv_mask(w)),
            Exp::Bvxor(a, b) => self.eval_bv_bin(a, b, |x, y, w| (x ^ y) & bv_mask(w)),
            Exp::Bvnand(a, b) => self.eval_bv_bin(a, b, |x, y, w| (!(x & y)) & bv_mask(w)),
            Exp::Bvnor(a, b) => self.eval_bv_bin(a, b, |x, y, w| (!(x | y)) & bv_mask(w)),
            Exp::Bvxnor(a, b) => self.eval_bv_bin(a, b, |x, y, w| (!(x ^ y)) & bv_mask(w)),
            Exp::Bvadd(a, b) => self.eval_bv_bin(a, b, |x, y, w| x.wrapping_add(y) & bv_mask(w)),
            Exp::Bvsub(a, b) => self.eval_bv_bin(a, b, |x, y, w| x.wrapping_sub(y) & bv_mask(w)),
            Exp::Bvmul(a, b) => self.eval_bv_bin(a, b, |x, y, w| x.wrapping_mul(y) & bv_mask(w)),
            Exp::Bvudiv(a, b) => {
                self.eval_bv_bin(a, b, |x, y, w| if y == 0 { bv_mask(w) } else { (x / y) & bv_mask(w) })
            }
            Exp::Bvurem(a, b) => {
                self.eval_bv_bin(a, b, |x, y, w| if y == 0 { x & bv_mask(w) } else { (x % y) & bv_mask(w) })
            }
            Exp::Bvsdiv(a, b) => self.eval_bv_bin(a, b, bv_sdiv),
            Exp::Bvsrem(a, b) => self.eval_bv_bin(a, b, bv_srem),
            Exp::Bvsmod(a, b) => self.eval_bv_bin(a, b, bv_smod),
            Exp::Bvult(a, b) => self.eval_bv_cmp(a, b, |x, y, _| x < y),
            Exp::Bvule(a, b) => self.eval_bv_cmp(a, b, |x, y, _| x <= y),
            Exp::Bvugt(a, b) => self.eval_bv_cmp(a, b, |x, y, _| x > y),
            Exp::Bvuge(a, b) => self.eval_bv_cmp(a, b, |x, y, _| x >= y),
            Exp::Bvslt(a, b) => self.eval_bv_cmp(a, b, |x, y, w| bv_signed(x, w) < bv_signed(y, w)),
            Exp::Bvsle(a, b) => self.eval_bv_cmp(a, b, |x, y, w| bv_signed(x, w) <= bv_signed(y, w)),
            Exp::Bvsgt(a, b) => self.eval_bv_cmp(a, b, |x, y, w| bv_signed(x, w) > bv_signed(y, w)),
            Exp::Bvsge(a, b) => self.eval_bv_cmp(a, b, |x, y, w| bv_signed(x, w) >= bv_signed(y, w)),
            Exp::Bvshl(a, b) => {
                self.eval_bv_bin(a, b, |x, y, w| if y >= u128::from(w) { 0 } else { (x << (y as u32)) & bv_mask(w) })
            }
            Exp::Bvlshr(a, b) => {
                self.eval_bv_bin(a, b, |x, y, w| if y >= u128::from(w) { 0 } else { (x >> (y as u32)) & bv_mask(w) })
            }
            Exp::Bvashr(a, b) => self.eval_bv_bin(a, b, |x, y, w| {
                let s = bv_signed(x, w);
                if y >= u128::from(w) {
                    if s < 0 {
                        bv_mask(w)
                    } else {
                        0
                    }
                } else {
                    ((s >> (y as u32)) as u128) & bv_mask(w)
                }
            }),
            Exp::Concat(hi, lo) => {
                let vhi = match self.eval_exp(hi) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let vlo = match self.eval_exp(lo) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                match (exp_to_bits_vec(&vhi), exp_to_bits_vec(&vlo)) {
                    (Some(hi_bits), Some(mut lo_bits)) => {
                        lo_bits.extend_from_slice(&hi_bits);
                        ConcreteEvalResult::Value(bits_vec_to_exp(lo_bits))
                    }
                    _ => ConcreteEvalResult::Unsupported("non_bv_concat"),
                }
            }
            Exp::Extract(hi, lo, a) => {
                let va = match self.eval_exp(a) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let Some(bits) = exp_to_bits_vec(&va) else {
                    return ConcreteEvalResult::Unsupported("non_bv_extract");
                };
                let (hi, lo) = (*hi as usize, *lo as usize);
                if lo > hi || hi >= bits.len() {
                    return ConcreteEvalResult::Unsupported("oob_extract");
                }
                ConcreteEvalResult::Value(bits_vec_to_exp(bits[lo..=hi].to_vec()))
            }
            Exp::ZeroExtend(ext, a) => {
                let va = match self.eval_exp(a) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let Some(mut bits) = exp_to_bits_vec(&va) else {
                    return ConcreteEvalResult::Unsupported("non_bv_zero_extend");
                };
                bits.resize(bits.len() + (*ext as usize), false);
                ConcreteEvalResult::Value(bits_vec_to_exp(bits))
            }
            Exp::SignExtend(ext, a) => {
                let va = match self.eval_exp(a) {
                    ConcreteEvalResult::Value(v) => v,
                    other => return other,
                };
                let Some(mut bits) = exp_to_bits_vec(&va) else {
                    return ConcreteEvalResult::Unsupported("non_bv_sign_extend");
                };
                let sign = bits.last().copied().unwrap_or(false);
                bits.resize(bits.len() + (*ext as usize), sign);
                ConcreteEvalResult::Value(bits_vec_to_exp(bits))
            }
            Exp::Distinct(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for item in items {
                    match self.eval_exp(item) {
                        ConcreteEvalResult::Value(v) => vals.push(v),
                        other => return other,
                    }
                }
                for i in 0..vals.len() {
                    for j in (i + 1)..vals.len() {
                        match concrete_eq(&vals[i], &vals[j]) {
                            Some(true) => return ConcreteEvalResult::Value(Exp::Bool(false)),
                            Some(false) => {}
                            None => return ConcreteEvalResult::Unsupported("incomparable_distinct"),
                        }
                    }
                }
                ConcreteEvalResult::Value(Exp::Bool(true))
            }
            _ => ConcreteEvalResult::Unsupported("unhandled_exp_variant"),
        }
    }

    fn eval_bv_unary(&mut self, a: &Exp<Sym>, op: impl FnOnce(u128, u32) -> u128) -> ConcreteEvalResult {
        let va = match self.eval_exp(a) {
            ConcreteEvalResult::Value(v) => v,
            other => return other,
        };
        let Some((x, w)) = exp_to_u128(&va) else {
            return ConcreteEvalResult::Unsupported("wide_or_non_bv_unary");
        };
        ConcreteEvalResult::Value(u128_to_exp(op(x, w), w))
    }

    fn eval_bv_bin(
        &mut self,
        a: &Exp<Sym>,
        b: &Exp<Sym>,
        op: impl FnOnce(u128, u128, u32) -> u128,
    ) -> ConcreteEvalResult {
        let va = match self.eval_exp(a) {
            ConcreteEvalResult::Value(v) => v,
            other => return other,
        };
        let vb = match self.eval_exp(b) {
            ConcreteEvalResult::Value(v) => v,
            other => return other,
        };
        let (Some((x, wx)), Some((y, wy))) = (exp_to_u128(&va), exp_to_u128(&vb)) else {
            return ConcreteEvalResult::Unsupported("wide_or_non_bv_binary");
        };
        if wx != wy || wx == 0 {
            return ConcreteEvalResult::Unsupported("bv_width_mismatch");
        }
        ConcreteEvalResult::Value(u128_to_exp(op(x, y, wx), wx))
    }

    fn eval_bv_cmp(
        &mut self,
        a: &Exp<Sym>,
        b: &Exp<Sym>,
        op: impl FnOnce(u128, u128, u32) -> bool,
    ) -> ConcreteEvalResult {
        let va = match self.eval_exp(a) {
            ConcreteEvalResult::Value(v) => v,
            other => return other,
        };
        let vb = match self.eval_exp(b) {
            ConcreteEvalResult::Value(v) => v,
            other => return other,
        };
        let (Some((x, wx)), Some((y, wy))) = (exp_to_u128(&va), exp_to_u128(&vb)) else {
            return ConcreteEvalResult::Unsupported("wide_or_non_bv_cmp");
        };
        if wx != wy || wx == 0 {
            return ConcreteEvalResult::Unsupported("bv_width_mismatch");
        }
        ConcreteEvalResult::Value(Exp::Bool(op(x, y, wx)))
    }
}

#[inline]
fn bv_mask(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else if width == 0 {
        0
    } else {
        (1u128 << width) - 1
    }
}

#[inline]
fn bv_signed(val: u128, width: u32) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        val as i128
    } else {
        let shift = 128 - width;
        ((val << shift) as i128) >> shift
    }
}

fn bv_sdiv(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return if sx < 0 { 1 } else { bv_mask(w) };
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let q = ax / ay;
    if (sx < 0) ^ (sy < 0) {
        0u128.wrapping_sub(q) & bv_mask(w)
    } else {
        q & bv_mask(w)
    }
}

fn bv_srem(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return x & bv_mask(w);
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let r = ax % ay;
    if sx < 0 {
        0u128.wrapping_sub(r) & bv_mask(w)
    } else {
        r & bv_mask(w)
    }
}

fn bv_smod(x: u128, y: u128, w: u32) -> u128 {
    let sx = bv_signed(x, w);
    let sy = bv_signed(y, w);
    if sy == 0 {
        return x & bv_mask(w);
    }
    let ax = sx.unsigned_abs();
    let ay = sy.unsigned_abs();
    let u = ax % ay;
    if u == 0 {
        return 0;
    }
    let res = match (sx < 0, sy < 0) {
        (false, false) => u,
        (true, false) => ay.wrapping_sub(u),
        (false, true) => u.wrapping_sub(ay),
        (true, true) => 0u128.wrapping_sub(u),
    };
    res & bv_mask(w)
}

fn exp_to_u128(exp: &Exp<Sym>) -> Option<(u128, u32)> {
    match exp {
        Exp::Bits64(bv) => Some((u128::from(bv.lower_u64()) & bv_mask(bv.len()), bv.len())),
        Exp::Bits(bits) if bits.len() <= 128 => {
            let mut val = 0u128;
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    val |= 1u128 << i;
                }
            }
            Some((val, bits.len() as u32))
        }
        _ => None,
    }
}

fn u128_to_exp(val: u128, width: u32) -> Exp<Sym> {
    if width <= 64 {
        bits64((val & bv_mask(width)) as u64, width)
    } else {
        let mut bits = Vec::with_capacity(width as usize);
        for i in 0..width {
            bits.push(((val >> i) & 1) == 1);
        }
        Exp::Bits(bits)
    }
}

fn exp_to_bits_vec(exp: &Exp<Sym>) -> Option<Vec<bool>> {
    match exp {
        Exp::Bits(bits) => Some(bits.clone()),
        Exp::Bits64(bv) => {
            let v = bv.lower_u64();
            Some((0..bv.len()).map(|i| ((v >> i) & 1) == 1).collect())
        }
        _ => None,
    }
}

fn bits_vec_to_exp(bits: Vec<bool>) -> Exp<Sym> {
    if bits.len() <= 64 {
        let mut val = 0u64;
        for (i, &b) in bits.iter().enumerate() {
            if b {
                val |= 1u64 << i;
            }
        }
        bits64(val, bits.len() as u32)
    } else {
        Exp::Bits(bits)
    }
}

fn concrete_eq(a: &Exp<Sym>, b: &Exp<Sym>) -> Option<bool> {
    match (a, b) {
        (Exp::Bool(x), Exp::Bool(y)) => Some(x == y),
        (Exp::Enum(x), Exp::Enum(y)) => Some(x == y),
        (Exp::Bits64(_) | Exp::Bits(_), Exp::Bits64(_) | Exp::Bits(_)) => {
            let ba = exp_to_bits_vec(a)?;
            let bb = exp_to_bits_vec(b)?;
            Some(ba == bb)
        }
        _ => None,
    }
}

fn bind_encoding_bits<B: BV>(
    val: &Val<B>,
    encoding: u32,
    width: u32,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    env: &mut HashMap<Sym, Exp<Sym>>,
) {
    match val {
        Val::Symbolic(sym) => {
            env.insert(*sym, bits64(u64::from(encoding), width));
            if let Some(def) = defs.get(sym) {
                bind_exp_from_bits(def, u64::from(encoding), width, defs, sym_lengths, env, 0);
            }
        }
        Val::MixedBits(segments) => {
            let mut shift = width;
            for seg in segments {
                let seg_w = match seg {
                    BitsSegment::Concrete(bv) => bv.len(),
                    BitsSegment::Symbolic(sym) => sym_lengths
                        .get(sym)
                        .copied()
                        .or_else(|| exp_encoding_mask(&Exp::Var(*sym), defs, 0).map(|(w, _, _)| w))
                        .unwrap_or(0),
                };
                if seg_w == 0 || seg_w > shift {
                    break;
                }
                shift -= seg_w;
                if let BitsSegment::Symbolic(sym) = seg {
                    let mask = if seg_w == 64 { u64::MAX } else { (1u64 << seg_w) - 1 };
                    let slice = (u64::from(encoding) >> shift) & mask;
                    env.insert(*sym, bits64(slice, seg_w));
                }
            }
        }
        _ => {}
    }
}

fn bind_exp_from_bits(
    exp: &Exp<Sym>,
    value: u64,
    width: u32,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    env: &mut HashMap<Sym, Exp<Sym>>,
    depth: usize,
) {
    if depth > 32 || width == 0 || width > 64 {
        return;
    }
    match exp {
        Exp::Var(sym) => {
            env.entry(*sym).or_insert_with(|| bits64(value, width));
        }
        Exp::Concat(hi, lo) => {
            let lw = exp_width(lo, defs, sym_lengths, depth + 1);
            let hw = exp_width(hi, defs, sym_lengths, depth + 1);
            if let (Some(hw), Some(lw)) = (hw, lw) {
                if hw + lw == width {
                    let lo_mask = if lw == 64 { u64::MAX } else { (1u64 << lw) - 1 };
                    bind_exp_from_bits(lo, value & lo_mask, lw, defs, sym_lengths, env, depth + 1);
                    bind_exp_from_bits(hi, value >> lw, hw, defs, sym_lengths, env, depth + 1);
                }
            }
        }
        _ => {}
    }
}

fn exp_width(
    exp: &Exp<Sym>,
    defs: &HashMap<Sym, Exp<Sym>>,
    sym_lengths: &HashMap<Sym, u32>,
    depth: usize,
) -> Option<u32> {
    if depth > 32 {
        return None;
    }
    match exp {
        Exp::Bits64(bv) => Some(bv.len()),
        Exp::Bits(bits) => Some(bits.len() as u32),
        Exp::Var(sym) => sym_lengths
            .get(sym)
            .copied()
            .or_else(|| defs.get(sym).and_then(|d| exp_width(d, defs, sym_lengths, depth + 1))),
        Exp::Extract(hi, lo, _) => hi.checked_sub(*lo)?.checked_add(1),
        Exp::Concat(a, b) => {
            Some(exp_width(a, defs, sym_lengths, depth + 1)? + exp_width(b, defs, sym_lengths, depth + 1)?)
        }
        Exp::ZeroExtend(ext, a) | Exp::SignExtend(ext, a) => Some(exp_width(a, defs, sym_lengths, depth + 1)? + *ext),
        _ => None,
    }
}

/// 预处理后的可零 Z3 具体求值路径索引项。
struct CompiledResidentPath<B: BV> {
    clause_id: String,
    signature: u64,
    encoding_mask: Option<StaticEncodingMask>,
    defs: HashMap<Sym, Exp<Sym>>,
    sym_lengths: HashMap<Sym, u32>,
    asserts: Vec<Exp<Sym>>,
    pre: BTreeMap<String, Val<B>>,
    /// 按规范前序（与 `PathDagModel` / `MergeHistory` 一致）排列的守卫条件。
    preorder_guards: Vec<(Option<(usize, GuardArm)>, bool, Sym)>,
}

impl<B: BV> CompiledResidentPath<B> {
    fn from_resident(path: &ResidentPath<B>) -> Self {
        let mut defs = HashMap::new();
        let mut sym_lengths = HashMap::new();
        let mut asserts = Vec::new();
        if let Some(trace) = path.checkpoint.trace() {
            for event in trace.to_vec().into_iter().rev() {
                if let Event::Smt(def, ..) = event {
                    match def {
                        Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::BitVec(w)) => {
                            sym_lengths.insert(*sym, *w);
                        }
                        Def::DefineConst(sym, exp) => {
                            defs.insert(*sym, exp.clone());
                        }
                        Def::Assert(exp) => {
                            asserts.push(exp.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
        let encoding_mask =
            path.path.pre.get("$encoding").and_then(|v| extract_static_encoding_mask(v, &defs, &sym_lengths));

        // 按与 PathDagModel 严格相同的显式栈前序构造守卫评估顺序。
        let n = path.records.len();
        let mut preorder_guards = Vec::with_capacity(n);
        if n > 0 {
            let mut id_to_idx = HashMap::with_capacity(n);
            for (idx, r) in path.records.iter().enumerate() {
                id_to_idx.insert(r.record_id, idx);
            }
            let mut roots = Vec::new();
            let mut children: Vec<Vec<(usize, GuardArm)>> = vec![Vec::new(); n];
            for (idx, r) in path.records.iter().enumerate() {
                match (r.parent_record, r.arm) {
                    (None, "root") => roots.push(idx),
                    (Some(pid), "then") => {
                        if let Some(&pidx) = id_to_idx.get(&pid) {
                            children[pidx].push((idx, GuardArm::Then));
                        }
                    }
                    (Some(pid), "else") => {
                        if let Some(&pidx) = id_to_idx.get(&pid) {
                            children[pidx].push((idx, GuardArm::Else));
                        }
                    }
                    _ => {}
                }
            }
            let mut stack: Vec<(usize, Option<(usize, GuardArm)>, bool)> = Vec::with_capacity(n);
            for &r in roots.iter().rev() {
                stack.push((r, None, true));
            }
            while let Some((idx, parent_coord, parent_live)) = stack.pop() {
                let rec = &path.records[idx];
                let live = parent_live && rec.outcome != RegionRecordOutcome::Dead;
                let coord = preorder_guards.len();
                preorder_guards.push((parent_coord, live, rec.condition));
                for &(cidx, arm) in children[idx].iter().rev() {
                    stack.push((cidx, Some((coord, arm)), live));
                }
            }
        }

        Self {
            clause_id: path.clause_id.clone(),
            signature: path.signature,
            encoding_mask,
            defs,
            sym_lengths,
            asserts,
            pre: path.path.pre.clone(),
            preorder_guards,
        }
    }

    /// 用具体前态对当前路径求值（零 Z3）：
    /// - 路径断言有任一求值为 `false`：返回 `Ok(None)`；
    /// - 路径断言全部为 `true` 且所有激活 live 守卫求值为具体布尔：返回 `Ok(Some(DagClassKey))`；
    /// - 遇到不支持表达式或未绑定符号：返回 `Err(ConcreteEvalResult)` 供显式记录。
    fn evaluate_step(&self, step: &ConcreteStepPreState, xlen: u32) -> Result<Option<DagClassKey>, ConcreteEvalResult> {
        let mut env = HashMap::new();
        if let Some(enc_val) = self.pre.get("$encoding") {
            bind_encoding_bits(enc_val, step.encoding, step.width, &self.defs, &self.sym_lengths, &mut env);
        }
        for (name, val) in &self.pre {
            if name == "$encoding" || name == "$instruction" {
                continue;
            }
            if let Val::Symbolic(sym) = val {
                if let Some(concrete) = lookup_prestate_register(name, step, xlen, self.sym_lengths.get(sym).copied()) {
                    env.insert(*sym, concrete);
                }
            }
        }

        let mut evaluator = ConcreteEvaluator::new(&self.defs, env);
        // 单轮轻量等式传播：若 Assert(Eq(Var(s), const)) 中一侧已具体，则绑定未绑定符号。
        for _ in 0..2 {
            let mut progressed = false;
            for assert_exp in &self.asserts {
                if let Exp::Eq(lhs, rhs) = assert_exp {
                    match (lhs.as_ref(), rhs.as_ref()) {
                        (Exp::Var(sym), other) if !evaluator.env.contains_key(sym) => {
                            if let ConcreteEvalResult::Value(v) = evaluator.eval_exp(other) {
                                evaluator.bind(*sym, v);
                                progressed = true;
                            }
                        }
                        (other, Exp::Var(sym)) if !evaluator.env.contains_key(sym) => {
                            if let ConcreteEvalResult::Value(v) = evaluator.eval_exp(other) {
                                evaluator.bind(*sym, v);
                                progressed = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !progressed {
                break;
            }
        }

        for assert_exp in &self.asserts {
            match evaluator.eval_bool(assert_exp) {
                Ok(true) => {}
                Ok(false) => return Ok(None),
                Err(err) => return Err(err),
            }
        }

        let n = self.preorder_guards.len();
        let mut active_nodes = vec![false; n];
        let mut values = vec![false; n];
        let mut gv = String::with_capacity(n);
        for (coord, &(parent, live, cond_sym)) in self.preorder_guards.iter().enumerate() {
            let parent_active = match parent {
                None => true,
                Some((pcoord, arm)) => {
                    active_nodes[pcoord]
                        && match arm {
                            GuardArm::Then => values[pcoord],
                            GuardArm::Else => !values[pcoord],
                        }
                }
            };
            if !live || !parent_active {
                gv.push('0');
                continue;
            }
            match evaluator.eval_bool(&Exp::Var(cond_sym)) {
                Ok(b) => {
                    active_nodes[coord] = true;
                    values[coord] = b;
                    gv.push(if b { '1' } else { '0' });
                }
                Err(err) => return Err(err),
            }
        }

        Ok(Some(DagClassKey::new(&self.clause_id, self.signature, gv)))
    }
}

fn lookup_prestate_register(
    reg_name: &str,
    step: &ConcreteStepPreState,
    xlen: u32,
    expected_width: Option<u32>,
) -> Option<Exp<Sym>> {
    let w = expected_width.unwrap_or(xlen);
    if reg_name == "PC" || reg_name == "pc" {
        return Some(bits64(step.pc, w));
    }
    if let Some(idx_str) = reg_name.strip_prefix('x') {
        if let Ok(idx) = idx_str.parse::<usize>() {
            if idx < 32 {
                return Some(bits64(step.xregs[idx], w));
            }
        }
    }
    if let Some(idx_str) = reg_name.strip_prefix('f') {
        if let Ok(idx) = idx_str.parse::<usize>() {
            if idx < 32 {
                return Some(bits64(step.fregs[idx], w));
            }
        }
    }
    if let Some(&val) = step.csrs.get(reg_name) {
        return Some(bits64(val, w));
    }
    None
}

/// 离线具体路径评估引擎（共享于全部待打标 ELF）。
pub struct OfflineReplayEvaluator<B: BV> {
    paths: Vec<CompiledResidentPath<B>>,
    xlen: u32,
}

impl<B: BV> OfflineReplayEvaluator<B> {
    pub fn new(resident_paths: &[ResidentPath<B>], xlen: u32) -> Self {
        let paths = resident_paths.iter().map(CompiledResidentPath::from_resident).collect();
        Self { paths, xlen }
    }

    pub fn evaluate_steps(&self, steps: &[ConcreteStepPreState], diag: &mut ReplayEvalDiagnostics) -> Vec<DagClassKey> {
        let mut observations = Vec::new();
        for step in steps {
            diag.total_steps += 1;
            let mut any_encoding_match = false;
            let mut matched = false;
            for path in &self.paths {
                if let Some(mask) = path.encoding_mask {
                    if !mask.matches(step.encoding, step.width) {
                        continue;
                    }
                }
                any_encoding_match = true;
                match path.evaluate_step(step, self.xlen) {
                    Ok(Some(class_key)) => {
                        observations.push(class_key);
                        matched = true;
                        break;
                    }
                    Ok(None) => {
                        diag.assertion_rejected_paths += 1;
                    }
                    Err(ConcreteEvalResult::Unsupported(_)) => {
                        diag.unsupported_expr_events += 1;
                    }
                    Err(ConcreteEvalResult::Unbound(_)) => {
                        diag.unbound_symbol_events += 1;
                    }
                    Err(ConcreteEvalResult::Value(_)) => {}
                }
            }
            if matched {
                diag.matched_steps += 1;
            } else if !any_encoding_match {
                diag.unmatched_encoding_steps += 1;
            }
        }
        observations
    }
}

/// 调用 `spike --isa=<isa> --log-commits --log=<tmp_log> <elf>` 抓取 commitlog。
fn run_spike_commitlog(config: &ReplayDagCovConfig, elf_path: &Path) -> Result<String, String> {
    let tmp_log = std::env::temp_dir().join(format!(
        "isla-replay-dag-cov-spike-{}-{}.log",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_nanos()
    ));
    let mut child = Command::new(&config.spike_bin)
        .arg(format!("--isa={}", config.spike_isa))
        .arg("--log-commits")
        .arg(format!("--log={}", tmp_log.display()))
        .arg(elf_path)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("启动 Spike ({}) 失败：{e}", config.spike_bin.display()))?;

    let started = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {
                if started.elapsed() >= config.spike_timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = fs::remove_file(&tmp_log);
                    return Err(format!("Spike 执行 {} 超时（{:?}）", elf_path.display(), config.spike_timeout));
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = fs::remove_file(&tmp_log);
                return Err(format!("等待 Spike 进程失败：{e}"));
            }
        }
    };

    let content = fs::read_to_string(&tmp_log).unwrap_or_default();
    let _ = fs::remove_file(&tmp_log);
    if content.is_empty() && !status.success() {
        let mut stderr_buf = String::new();
        if let Some(stderr) = child.stderr {
            let mut reader = BufReader::new(stderr);
            let _ = reader.read_line(&mut stderr_buf);
        }
        return Err(format!("Spike 执行 {} 失败（exit={}）：{}", elf_path.display(), status, stderr_buf.trim()));
    }
    Ok(content)
}

/// `isarch replay-dag-cov` 主入口：加载清单 -> 逐 ELF 运行 Spike & 具体求值 -> 写出 JSONL（可选 `--interval` 分桶）。
pub fn run_replay_dag_cov<B: BV>(
    config: &ReplayDagCovConfig,
    resident_paths: &[ResidentPath<B>],
    _shared: &SharedState<B>,
    xlen: u32,
) -> Result<(Vec<OfflineElfTagRecord>, ReplayEvalDiagnostics), String> {
    if let Some(interval) = config.interval_secs {
        if !interval.is_finite() || interval <= 0.0 {
            return Err(format!("--interval 必须为有限正数，收到 {interval}"));
        }
    }
    let manifest_text = fs::read_to_string(&config.manifest_path)
        .map_err(|e| format!("读取重放清单 {} 失败：{e}", config.manifest_path.display()))?;
    let entries = parse_replay_manifest(&manifest_text)?;

    let tracker = DagCoverageTracker::from_resident_paths(resident_paths)?;
    let mut tagger = OfflineDagCovTagger::new(tracker);
    let evaluator = OfflineReplayEvaluator::new(resident_paths, xlen);
    let mut diag = ReplayEvalDiagnostics::default();
    let mut records = Vec::with_capacity(entries.len());

    if let Some(parent) = config.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("创建输出目录 {} 失败：{e}", parent.display()))?;
        }
    }
    let mut out_file = File::create(&config.output_path)
        .map_err(|e| format!("创建输出文件 {} 失败：{e}", config.output_path.display()))?;

    for entry in &entries {
        let initial_mem = match load_elf_initial_memory(&entry.elf) {
            Ok(mem) => mem,
            Err(err) => {
                diag.spike_failures += 1;
                eprintln!("警告：跳过 ELF {}（{err}）", entry.elf.display());
                BTreeMap::new()
            }
        };
        let observations = match run_spike_commitlog(config, &entry.elf) {
            Ok(log_text) => {
                let steps = build_step_prestates(&log_text, initial_mem, config.max_steps_per_elf);
                evaluator.evaluate_steps(&steps, &mut diag)
            }
            Err(err) => {
                diag.spike_failures += 1;
                eprintln!("警告：Spike 重放失败（{}）：{err}", entry.elf.display());
                Vec::new()
            }
        };
        let record = tagger.tag_elf(&entry.id, entry.ts, entry.elf.display().to_string(), &observations);
        let line = serde_json::to_string(&record).map_err(|e| format!("序列化打标记录失败：{e}"))?;
        writeln!(out_file, "{line}").map_err(|e| format!("写入打标输出失败：{e}"))?;
        records.push(record);
    }
    out_file.flush().map_err(|e| format!("刷新打标输出失败：{e}"))?;

    if let Some(interval_secs) = config.interval_secs {
        let buckets = aggregate_replay_timeseries(&records, interval_secs)?;
        let ts_path = config.resolved_timeseries_output();
        if let Some(parent) = ts_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| format!("创建分桶输出目录 {} 失败：{e}", parent.display()))?;
            }
        }
        let mut ts_file =
            File::create(&ts_path).map_err(|e| format!("创建分桶输出文件 {} 失败：{e}", ts_path.display()))?;
        for point in &buckets {
            let line = serde_json::to_string(point).map_err(|e| format!("序列化时间分桶点失败：{e}"))?;
            writeln!(ts_file, "{line}").map_err(|e| format!("写入时间分桶输出失败：{e}"))?;
        }
        ts_file.flush().map_err(|e| format!("刷新时间分桶输出失败：{e}"))?;
    }

    Ok((records, diag))
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::smt::smtlib::{FPUnary, Ty};

    #[test]
    fn spike_commitlog_parser_extracts_gpr_csr_mem_and_rolling_prestates() {
        let log = "\
core   0: 3 0x0000000080000000 (0x00500093) x1  0x0000000000000005
core   0: 3 0x0000000080000004 (0x00108133) x2  0x000000000000000a
core   0: 3 0x0000000080000008 (0x00202023) mem 0x0000000080001000 0x0000000a
core   0: 3 0x000000008000000c (0x30001073) c768_mstatus 0x0000000a00000000
core   0: 3 0x0000000080000010 (0x0001) x0 0xdeadbeef
core   0: exception trap_illegal_instruction, epc 0x0000000080000012
";
        let steps = build_step_prestates(log, BTreeMap::new(), 100);
        assert_eq!(steps.len(), 5);

        // Step 0: before x1=5 commit, x1 == 0.
        assert_eq!(steps[0].pc, 0x8000_0000);
        assert_eq!(steps[0].privilege, 3);
        assert_eq!(steps[0].encoding, 0x0050_0093);
        assert_eq!(steps[0].width, 32);
        assert_eq!(steps[0].xregs[1], 0);

        // Step 1: sees x1 == 5 from step 0.
        assert_eq!(steps[1].xregs[1], 5);
        assert_eq!(steps[1].xregs[2], 0);

        // Step 2: sees x2 == 10.
        assert_eq!(steps[2].xregs[2], 10);

        // Step 3: sees little-endian mem write 0x0000000a at 0x80001000.
        assert_eq!(steps[3].memory.get(&0x8000_1000), Some(&0x0a));
        assert_eq!(steps[3].memory.get(&0x8000_1001), Some(&0x00));

        // Step 4: compressed 16-bit encoding, sees mstatus CSR, and x0 stays 0.
        assert_eq!(steps[4].width, 16);
        assert_eq!(steps[4].encoding, 0x0001);
        assert_eq!(steps[4].csrs.get("mstatus"), Some(&0x0000_000a_0000_0000));
        assert_eq!(steps[4].xregs[0], 0);
    }

    #[test]
    fn static_encoding_mask_extracts_mixed_bits_and_matches_concrete_instructions() {
        let mut sym_lengths = HashMap::new();
        let rd = Sym::from_u32(1);
        let imm = Sym::from_u32(2);
        sym_lengths.insert(rd, 5);
        sym_lengths.insert(imm, 12);
        // ADDI-like: [imm:12][rs1=0:5][funct3=0:3][rd:5][opcode=0x13:7]
        let val: Val<B64> = Val::MixedBits(vec![
            BitsSegment::Symbolic(imm),
            BitsSegment::Concrete(B64::new(0, 5)),
            BitsSegment::Concrete(B64::new(0, 3)),
            BitsSegment::Symbolic(rd),
            BitsSegment::Concrete(B64::new(0x13, 7)),
        ]);
        let mask = extract_static_encoding_mask(&val, &HashMap::new(), &sym_lengths).unwrap();
        assert_eq!(mask.width, 32);
        assert_eq!(mask.fixed_mask, (0b11111u32 << 15) | (0b111u32 << 12) | 0x7fu32);
        assert_eq!(mask.fixed_value, 0x13u32);
        assert!(mask.matches(0x0050_0093, 32)); // addi x1, x0, 5
        assert!(!mask.matches(0x0050_0093, 16)); // wrong width
        assert!(!mask.matches(0x0010_8133, 32)); // add (opcode 0x33)
    }

    #[test]
    fn concrete_evaluator_folds_bitvectors_and_explicitly_reports_unsupported_and_unbound() {
        let s_in = Sym::from_u32(1);
        let s_def = Sym::from_u32(2);
        let s_missing = Sym::from_u32(99);
        let mut defs = HashMap::new();
        // s_def = (bvadd s_in #x0000000000000003) == #x0000000000000008
        defs.insert(
            s_def,
            Exp::Eq(Box::new(Exp::Bvadd(Box::new(Exp::Var(s_in)), Box::new(bits64(3, 64)))), Box::new(bits64(8, 64))),
        );
        let mut env = HashMap::new();
        env.insert(s_in, bits64(5, 64));
        let mut eval = ConcreteEvaluator::new(&defs, env);

        assert_eq!(eval.eval_bool(&Exp::Var(s_def)), Ok(true));

        // Unbound symbol is explicitly reported, not silently false.
        assert_eq!(eval.eval_bool(&Exp::Var(s_missing)), Err(ConcreteEvalResult::Unbound(s_missing)));

        // Unsupported FP / uninterpreted App explicitly reported.
        let fp_exp = Exp::FPUnary(FPUnary::IsNaN, Box::new(Exp::Var(s_in)));
        assert_eq!(eval.eval_bool(&fp_exp), Err(ConcreteEvalResult::Unsupported("floating_point_op")));

        let app_exp = Exp::App(Sym::from_u32(5), vec![Exp::Var(s_in)]);
        assert_eq!(eval.eval_bool(&app_exp), Err(ConcreteEvalResult::Unsupported("uninterpreted_app")));
        let _ = Ty::Bool;
    }
}
