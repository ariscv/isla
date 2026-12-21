//! 模型无关的 Sail 语义先验权重表 × Laplace 平滑滑窗动态效率比调度器。
//!
//! 严格只依赖 Sail `ResidentPath` / `Sample` / `Isa` 能力接口提取的通用语义事实
//! （异常/同步陷入、特权/CSR 写、原子 RMW、访存/PTW、浮点/向量、控制流重定向 > 普通顺序整数 ALU），
//! 绝不硬编码任何 RTL 模块名或 ISA 指令助记符。

use super::feedback::Feature;
use crate::isarch::{
    isa::{ExpectedOutcome, Isa, RegBank},
    resident::ResidentPath,
};
use isla_lib::{
    bitvector::BV,
    executor::samples::{Sample, Terminal},
    smt::{smtlib::Exp, Event},
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::VecDeque, str::FromStr};

/// 语义先验表的默认滑窗大小（每个语义类别保留最近 $W$ 次有效执行观测）。
pub const DEFAULT_PRIOR_WINDOW_SIZE: usize = 64;

/// Laplace 平滑分子先验常数 $\alpha$。
pub const DEFAULT_LAPLACE_ALPHA: f64 = 1.0;

/// Laplace 平滑分母先验常数 $\beta$（与 $\alpha$ 共同决定冷启动归一基线与饱和衰减速率）。
pub const DEFAULT_LAPLACE_BETA: f64 = 4.0;

/// `--fuzz-prior-table` CLI 模式。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PriorTableMode {
    /// 自动：启用 `fcov_data` / `data_diversity` 或 `near75_far25_guided` 时开启；
    /// 旧默认 `scalar + off` 保持关闭，确保既有固定种子回归行为完全不变。
    #[default]
    Auto,
    /// 强制开启语义先验表 × 平滑动态效率比调度权重。
    On,
    /// 强制关闭（消融对比 `Full w/o prior_table`），所有类别权重恒为 `1.0`。
    Off,
}

impl PriorTableMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::On => "on",
            Self::Off => "off",
        }
    }
}

impl FromStr for PriorTableMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "on" | "true" | "1" => Ok(Self::On),
            "off" | "false" | "0" => Ok(Self::Off),
            other => Err(format!("--fuzz-prior-table 必须为 auto、on 或 off，收到 {other:?}")),
        }
    }
}

/// 纯模型无关的 Sail 语义先验类别（按先验优先级从高到低排列）。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SemanticPriorClass {
    /// 异常 / 同步陷入 / 非正常终态。
    ExceptionTrap = 0,
    /// 特权态 / CSR / 系统状态写。
    PrivilegeCsr = 1,
    /// 原子操作 / 读改写（同路径同时含有效读存与写存）。
    AtomicRmw = 2,
    /// 内存访问 / 页表遍历（PTW）。
    MemoryPtw = 3,
    /// 浮点 / 向量寄存器读写。
    FloatVector = 4,
    /// 控制流重定向（非顺序 PC 更新 / 分支跳转）。
    ControlFlow = 5,
    /// 普通顺序整数算术逻辑。
    #[default]
    PlainAlu = 6,
}

impl SemanticPriorClass {
    pub const COUNT: usize = 7;

    pub const ALL: [Self; Self::COUNT] = [
        Self::ExceptionTrap,
        Self::PrivilegeCsr,
        Self::AtomicRmw,
        Self::MemoryPtw,
        Self::FloatVector,
        Self::ControlFlow,
        Self::PlainAlu,
    ];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ExceptionTrap => "exception_trap",
            Self::PrivilegeCsr => "privilege_csr",
            Self::AtomicRmw => "atomic_rmw",
            Self::MemoryPtw => "memory_ptw",
            Self::FloatVector => "float_vector",
            Self::ControlFlow => "control_flow",
            Self::PlainAlu => "plain_alu",
        }
    }

    /// 静态语义先验权重 $P_d > 0$（完全模型无关）。
    #[inline]
    pub const fn prior_weight(self) -> f64 {
        match self {
            Self::ExceptionTrap => 3.0,
            Self::PrivilegeCsr => 2.5,
            Self::AtomicRmw => 2.25,
            Self::MemoryPtw => 2.0,
            Self::FloatVector => 1.75,
            Self::ControlFlow => 1.5,
            Self::PlainAlu => 1.0,
        }
    }

    /// 合并两个语义事实判定，取优先级更高（枚举序更小）的类别。
    #[inline]
    pub fn combine(self, other: Self) -> Self {
        if self <= other {
            self
        } else {
            other
        }
    }

    /// 仅从 Sail `ResidentPath` 符号事件与 `Isa` 能力接口提取语义先验类别。
    pub fn classify_path<B: BV>(resident: &ResidentPath<B>, isa: Option<&dyn Isa>) -> Self {
        if matches!(resident.path.terminal, Terminal::SailException { .. }) {
            return Self::ExceptionTrap;
        }
        let has_system_effects = resident.path.register_write_guards.iter().any(|(name, guard)| {
            !name.starts_with('$')
                && *guard != Exp::Bool(false)
                && isa.is_some_and(|i| i.classify_register(name).is_none() && !i.is_program_counter_register(name))
        });
        if has_system_effects {
            return Self::PrivilegeCsr;
        }
        let mut has_read_mem = false;
        let mut has_write_mem = false;
        let mut has_branch = false;
        for (index, event) in resident.path.memory.iter().enumerate() {
            let active = resident.path.memory_guards.get(&index) != Some(&Exp::Bool(false));
            if !active {
                continue;
            }
            match event {
                Event::ReadMem { .. } => has_read_mem = true,
                Event::WriteMem { .. } => has_write_mem = true,
                Event::Branch { .. } => has_branch = true,
                _ => {}
            }
        }
        if has_read_mem && has_write_mem {
            return Self::AtomicRmw;
        }
        if has_read_mem || has_write_mem {
            return Self::MemoryPtw;
        }
        let uses_fp_or_vec =
            isa.is_some_and(|i| {
                resident.path.pre.keys().chain(resident.path.post.keys()).any(|reg| {
                    i.classify_register(reg).is_some_and(|(bank, _)| matches!(bank, RegBank::Fpr | RegBank::Vr))
                })
            });
        if uses_fp_or_vec {
            return Self::FloatVector;
        }
        if has_branch {
            return Self::ControlFlow;
        }
        Self::PlainAlu
    }

    /// 仅从已执行/认证样本 `Sample`、可选语义 `Feature` 与 `Isa` 能力接口提取语义先验类别。
    pub fn classify_sample(sample: &Sample, feature: Option<&Feature>, isa: Option<&dyn Isa>) -> Self {
        if matches!(sample.terminal, Terminal::SailException { .. }) {
            return Self::ExceptionTrap;
        }
        if feature.is_some_and(|f| f.buckets.iter().any(|b| b.starts_with("cause:"))) {
            return Self::ExceptionTrap;
        }
        if isa.and_then(|i| i.expected_outcome(sample).ok()).is_some_and(|outcome| {
            matches!(outcome, ExpectedOutcome::SyncTrap { .. } | ExpectedOutcome::UnmodeledSailException { .. })
        }) {
            return Self::ExceptionTrap;
        }
        let has_csr_bucket =
            feature.is_some_and(|f| f.buckets.iter().any(|b| b.starts_with("csr:") || b.starts_with("priv:")));
        let has_sys_reg_write = isa.is_some_and(|i| {
            sample.checks.written_registers.iter().any(|reg| {
                !reg.starts_with('$') && i.classify_register(reg).is_none() && !i.is_program_counter_register(reg)
            })
        });
        if has_csr_bucket || has_sys_reg_write {
            return Self::PrivilegeCsr;
        }
        let has_mem_read = !sample.pre_memory.is_empty();
        let has_mem_write = !sample.post_memory.is_empty() || !sample.checks.written_memory.is_empty();
        let has_mem_bucket = feature.is_some_and(|f| {
            f.buckets.iter().any(|b| {
                b.starts_with("access:") || b.starts_with("address:") || b.starts_with("memory:") || b.starts_with('[')
            })
        });
        if has_mem_read && has_mem_write {
            // 若样本中既读取内存又写回同一地址（RMW），归为 AtomicRmw；否则若仅 PTW 读 + 写其他地址，仍归为 MemoryPtw。
            let pre_addrs: std::collections::BTreeSet<u64> = sample.pre_memory.iter().map(|c| c.address).collect();
            let rmw_overlap = sample.checks.written_memory.iter().any(|a| pre_addrs.contains(a))
                || sample.post_memory.iter().any(|c| pre_addrs.contains(&c.address));
            if rmw_overlap {
                return Self::AtomicRmw;
            }
            return Self::MemoryPtw;
        }
        if has_mem_read || has_mem_write || has_mem_bucket {
            return Self::MemoryPtw;
        }
        let uses_fp_or_vec =
            isa.is_some_and(|i| {
                sample.pre_registers.keys().chain(sample.post_registers.keys()).any(|reg| {
                    i.classify_register(reg).is_some_and(|(bank, _)| matches!(bank, RegBank::Fpr | RegBank::Vr))
                })
            });
        if uses_fp_or_vec {
            return Self::FloatVector;
        }
        let has_pc_redirect =
            feature.is_some_and(|f| f.buckets.iter().any(|b| b.starts_with("pc:") && b != "pc:sequential"));
        if has_pc_redirect {
            return Self::ControlFlow;
        }
        Self::PlainAlu
    }
}

#[derive(Clone, Debug)]
struct CategoryWindow {
    recent: VecDeque<f64>,
    total_active: u64,
    total_gain: f64,
}

impl Default for CategoryWindow {
    fn default() -> Self {
        Self { recent: VecDeque::new(), total_active: 0, total_gain: 0.0 }
    }
}

/// 语义先验表 × Laplace 平滑滑窗动态效率比追踪器。
///
/// 对每个语义类别 $d$：
/// - 滑窗内有效执行数 $C_{\text{active}, d} = |\text{window}_d|$
/// - 滑窗内边际发现收益 $\Delta C_d = \sum_{x \in \text{window}_d} x$
/// - Laplace 平滑边际效率比：$r_d = \frac{\Delta C_d + \alpha}{C_{\text{active}, d} + \beta}$
/// - 相对冷启动基线 $\alpha / \beta$ 归一化的效率乘子：$\text{eff}_d = r_d \cdot \frac{\beta}{\alpha}$
/// - 最终调度权重乘子：$w_d = P_d \cdot \text{eff}_d$（关闭时恒返回 `1.0`）。
#[derive(Clone, Debug)]
pub struct SemanticPriorTracker {
    enabled: bool,
    window_size: usize,
    alpha: f64,
    beta: f64,
    windows: [CategoryWindow; SemanticPriorClass::COUNT],
}

impl Default for SemanticPriorTracker {
    fn default() -> Self {
        Self::new(false)
    }
}

impl SemanticPriorTracker {
    pub fn new(enabled: bool) -> Self {
        Self::with_params(enabled, DEFAULT_PRIOR_WINDOW_SIZE, DEFAULT_LAPLACE_ALPHA, DEFAULT_LAPLACE_BETA)
    }

    pub fn with_params(enabled: bool, window_size: usize, alpha: f64, beta: f64) -> Self {
        assert!(window_size > 0, "先验效率滑窗大小必须大于零");
        assert!(alpha.is_finite() && alpha > 0.0, "Laplace alpha 必须为正有限数");
        assert!(beta.is_finite() && beta > 0.0, "Laplace beta 必须为正有限数");
        Self { enabled, window_size, alpha, beta, windows: std::array::from_fn(|_| CategoryWindow::default()) }
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    pub fn set_enabled(&mut self, enabled: bool) {
        self.enabled = enabled;
    }

    /// 记录一次归属于 `class` 的有效执行及其边际发现收益 `marginal_gain >= 0.0`。
    pub fn record(&mut self, class: SemanticPriorClass, marginal_gain: f64) {
        let gain = if marginal_gain.is_finite() && marginal_gain > 0.0 { marginal_gain } else { 0.0 };
        let win = &mut self.windows[class.index()];
        if win.recent.len() >= self.window_size {
            win.recent.pop_front();
        }
        win.recent.push_back(gain);
        win.total_active = win.total_active.saturating_add(1);
        win.total_gain += gain;
    }

    /// 滑窗内当前有效执行数 $C_{\text{active}, d}$ 与边际收益 $\Delta C_d$。
    pub fn window_stats(&self, class: SemanticPriorClass) -> (usize, f64) {
        let win = &self.windows[class.index()];
        let delta_c: f64 = win.recent.iter().copied().sum();
        (win.recent.len(), delta_c)
    }

    /// 原始 Laplace 平滑滑窗边际效率比 $\frac{\Delta C_d + \alpha}{C_{\text{active}, d} + \beta}$。
    pub fn raw_efficiency_ratio(&self, class: SemanticPriorClass) -> f64 {
        let (c_active, delta_c) = self.window_stats(class);
        (delta_c + self.alpha) / ((c_active as f64) + self.beta)
    }

    /// 相对冷启动基线 $\alpha / \beta$ 归一化的效率乘子（冷启动恒为 `1.0`，饱和后衰减但恒 $> 0$）。
    pub fn efficiency_multiplier(&self, class: SemanticPriorClass) -> f64 {
        self.raw_efficiency_ratio(class) * (self.beta / self.alpha)
    }

    /// 最终调度权重乘子：$P_d \times \text{eff}_d$；若关闭先验表则恒返回 `1.0`。
    pub fn weight(&self, class: SemanticPriorClass) -> f64 {
        if !self.enabled {
            return 1.0;
        }
        class.prior_weight() * self.efficiency_multiplier(class)
    }

    /// 导出到 `feedback-summary.json` 的遥测摘要。
    pub fn telemetry_json(&self) -> Value {
        let categories: serde_json::Map<String, Value> = SemanticPriorClass::ALL
            .iter()
            .map(|&class| {
                let win = &self.windows[class.index()];
                let (c_active, delta_c) = self.window_stats(class);
                (
                    class.as_str().to_owned(),
                    json!({
                        "prior_weight": class.prior_weight(),
                        "window_active": c_active,
                        "window_delta": delta_c,
                        "total_active": win.total_active,
                        "total_gain": win.total_gain,
                        "efficiency_multiplier": self.efficiency_multiplier(class),
                        "effective_weight": self.weight(class),
                    }),
                )
            })
            .collect();
        json!({
            "enabled": self.enabled,
            "window_size": self.window_size,
            "alpha": self.alpha,
            "beta": self.beta,
            "categories": categories,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::isa::riscv::Riscv64Isa;
    use isla_lib::executor::samples::MemoryCell;
    use std::collections::BTreeMap;

    fn bv(value: u64, width: usize) -> Value {
        json!({"bits": format!("{value:0width$b}")})
    }

    fn base_sample() -> Sample {
        Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: 1,
            mode: "merge".into(),
            path_signature: 10,
            clause_id: "opaque_clause".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: BTreeMap::from([("x1".into(), bv(1, 64)), ("x2".into(), bv(2, 64))]),
            post_registers: BTreeMap::from([("x3".into(), bv(3, 64))]),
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
    fn prior_table_strictly_orders_semantic_classes() {
        let expected_weights = [
            (SemanticPriorClass::ExceptionTrap, 3.0),
            (SemanticPriorClass::PrivilegeCsr, 2.5),
            (SemanticPriorClass::AtomicRmw, 2.25),
            (SemanticPriorClass::MemoryPtw, 2.0),
            (SemanticPriorClass::FloatVector, 1.75),
            (SemanticPriorClass::ControlFlow, 1.5),
            (SemanticPriorClass::PlainAlu, 1.0),
        ];
        for (class, expected) in expected_weights {
            assert_eq!(class.prior_weight(), expected);
        }
        for pair in expected_weights.windows(2) {
            assert!(pair[0].1 > pair[1].1);
        }
    }

    #[test]
    fn laplace_smoothed_sliding_window_calibrates_and_prevents_starvation() {
        // Window W=4, alpha=1.0, beta=4.0 -> baseline ratio = 1/4 = 0.25, multiplier = ratio * 4.0
        let mut tracker = SemanticPriorTracker::with_params(true, 4, 1.0, 4.0);

        // Cold start: eff == 1.0, weight == prior_weight
        assert_eq!(tracker.efficiency_multiplier(SemanticPriorClass::ExceptionTrap), 1.0);
        assert_eq!(tracker.weight(SemanticPriorClass::ExceptionTrap), 3.0);
        assert_eq!(tracker.weight(SemanticPriorClass::PlainAlu), 1.0);

        // Productive PlainAlu: 4 consecutive discoveries of 1.0 => (4 + 1) / (4 + 4) * 4 = 2.5
        for _ in 0..4 {
            tracker.record(SemanticPriorClass::PlainAlu, 1.0);
        }
        assert_eq!(tracker.window_stats(SemanticPriorClass::PlainAlu), (4, 4.0));
        assert_eq!(tracker.raw_efficiency_ratio(SemanticPriorClass::PlainAlu), 5.0 / 8.0);
        assert_eq!(tracker.efficiency_multiplier(SemanticPriorClass::PlainAlu), 2.5);
        assert_eq!(tracker.weight(SemanticPriorClass::PlainAlu), 2.5);

        // Diminishing returns on ExceptionTrap: 4 consecutive 0.0 => (0 + 1) / (4 + 4) * 4 = 0.5
        // Weight drops from 3.0 to 1.5 (below productive PlainAlu's 2.5!), yet strictly > 0 (no starvation).
        for _ in 0..4 {
            tracker.record(SemanticPriorClass::ExceptionTrap, 0.0);
        }
        assert_eq!(tracker.window_stats(SemanticPriorClass::ExceptionTrap), (4, 0.0));
        assert_eq!(tracker.efficiency_multiplier(SemanticPriorClass::ExceptionTrap), 0.5);
        assert_eq!(tracker.weight(SemanticPriorClass::ExceptionTrap), 1.5);
        assert!(tracker.weight(SemanticPriorClass::PlainAlu) > tracker.weight(SemanticPriorClass::ExceptionTrap));

        // Sliding window recovery: push 2 discoveries of 1.0 into ExceptionTrap -> evicts 2 old zeros,
        // window becomes [0, 0, 1, 1] => (2 + 1) / (4 + 4) * 4 = 1.5 => weight = 3.0 * 1.5 = 4.5.
        tracker.record(SemanticPriorClass::ExceptionTrap, 1.0);
        tracker.record(SemanticPriorClass::ExceptionTrap, 1.0);
        assert_eq!(tracker.window_stats(SemanticPriorClass::ExceptionTrap), (4, 2.0));
        assert_eq!(tracker.efficiency_multiplier(SemanticPriorClass::ExceptionTrap), 1.5);
        assert_eq!(tracker.weight(SemanticPriorClass::ExceptionTrap), 4.5);
    }

    #[test]
    fn disabled_prior_table_returns_exact_unit_weights() {
        let mut tracker = SemanticPriorTracker::new(false);
        tracker.record(SemanticPriorClass::ExceptionTrap, 3.0);
        tracker.record(SemanticPriorClass::PlainAlu, 0.0);
        for class in SemanticPriorClass::ALL {
            assert_eq!(tracker.weight(class), 1.0);
        }
    }

    #[test]
    fn classify_sample_uses_only_model_agnostic_semantic_facts() {
        let isa = Riscv64Isa::new();

        // 1. Plain integer ALU
        let alu = base_sample();
        assert_eq!(SemanticPriorClass::classify_sample(&alu, None, Some(&isa)), SemanticPriorClass::PlainAlu);

        // 2. Control-flow redirect (via Feature bucket, opaque clause_id)
        let cf_feat = Feature::example("1", "pc:backward");
        assert_eq!(
            SemanticPriorClass::classify_sample(&alu, Some(&cf_feat), Some(&isa)),
            SemanticPriorClass::ControlFlow
        );
        let seq_feat = Feature::example("1", "pc:sequential");
        assert_eq!(
            SemanticPriorClass::classify_sample(&alu, Some(&seq_feat), Some(&isa)),
            SemanticPriorClass::PlainAlu
        );

        // 3. Float/Vector register usage
        let mut fp = base_sample();
        fp.pre_registers.insert("f1".into(), bv(0x3ff0_0000_0000_0000, 64));
        assert_eq!(SemanticPriorClass::classify_sample(&fp, None, Some(&isa)), SemanticPriorClass::FloatVector);

        // 4. Memory/PTW access
        let mut mem = base_sample();
        mem.pre_memory.push(MemoryCell { address: 0x8000_0000, bytes: 1, value: Some(0xaa) });
        assert_eq!(SemanticPriorClass::classify_sample(&mem, None, Some(&isa)), SemanticPriorClass::MemoryPtw);

        // 5. Atomic RMW (read + write overlapping memory address)
        let mut rmw = mem.clone();
        rmw.checks.written_memory.insert(0x8000_0000);
        assert_eq!(SemanticPriorClass::classify_sample(&rmw, None, Some(&isa)), SemanticPriorClass::AtomicRmw);

        // 6. Privilege / CSR write
        let mut csr = base_sample();
        csr.checks.written_registers.insert("mstatus".into());
        assert_eq!(SemanticPriorClass::classify_sample(&csr, None, Some(&isa)), SemanticPriorClass::PrivilegeCsr);

        // 7. Exception / SyncTrap
        let mut exc = base_sample();
        exc.terminal = Terminal::SailException { throw_location: "trap".into() };
        assert_eq!(SemanticPriorClass::classify_sample(&exc, None, Some(&isa)), SemanticPriorClass::ExceptionTrap);
    }

    #[test]
    fn prior_table_mode_parses_cli_values() {
        assert_eq!("auto".parse::<PriorTableMode>().unwrap(), PriorTableMode::Auto);
        assert_eq!("on".parse::<PriorTableMode>().unwrap(), PriorTableMode::On);
        assert_eq!("off".parse::<PriorTableMode>().unwrap(), PriorTableMode::Off);
        assert_eq!("OFF".parse::<PriorTableMode>().unwrap(), PriorTableMode::Off);
        assert!("bogus".parse::<PriorTableMode>().is_err());
    }
}
