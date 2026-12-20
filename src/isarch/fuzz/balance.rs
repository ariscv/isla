//! fuzz 双层动态核数调度器（外圈宿主机可用范围 × 内圈供需比例平衡）、动态并发门控与运行时参数热重载。
//!
//! - 外圈（Effective Core Cap）：在用户主动上限 `user_budget` 内，周期采样宿主机 CPU 忙/闲增量，
//!   扣除本进程及活跃 `worker` 占用后估算其他进程占用核数，通过 EMA 平滑得到宿主机可用核数并计算
//!   `effective_budget = min(user_budget, max(floor, round(ema_host_avail)))`。
//! - 内圈（Internal Supply-Demand Ratio）：在 `effective_budget` 内，根据生产侧与执行侧的单样本耗时 EMA、
//!   单槽核数 EMA 与队列背压动态调节两侧并发度，满足 `P * c_p + W * c_w <= effective_budget`。
//! - 休眠线程通过 `DynamicConcurrencyGate` 在任务边界释放上下文并等待，避免线程反复创建销毁与 Z3 内存空占。
//! - 支持低开销 `mtime` 轮询控制文件（TOML），热更新 `core_budget` 或切换手动 `producers`/`workers` 覆盖。

use crossbeam::channel::{Receiver, Sender};
use isla_lib::log;
use serde::Deserialize;
use serde_json::{json, Value};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime};

const EMA_ALPHA: f64 = 0.2;
const HOST_AVAIL_EMA_ALPHA: f64 = 0.3;
const MIN_OBS_SECS: f64 = 1e-4;
const REBALANCE_INTERVAL_OBS: u64 = 4;
const CONTROL_POLL_INTERVAL: Duration = Duration::from_secs(1);
const HOST_POLL_INTERVAL: Duration = Duration::from_secs(2);
const MIN_PRODUCE_CORES: f64 = 0.5;
const MIN_EXECUTE_CORES: f64 = 0.25;
const MAX_CORES_PER_SLOT: f64 = 64.0;
pub(super) const MIN_CPU_GUARD_WALL_SECS: f64 = 3.0;
pub(super) const MIN_CPU_GUARD_CONSECUTIVE_LIMIT: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProcStatCpuSample {
    total_ticks: u64,
    busy_ticks: u64,
    cpu_count: usize,
}

/// 解析 `/proc/stat` 文本：提取聚合 `cpu` 行的总/忙时钟滴答，并统计 `cpu<N>` 逻辑核数。
///
/// Linux `/proc/stat` 中 `guest` / `guest_nice`（第 9、10 列）已计入 `user` / `nice`，
/// 因此总时间仅累加前 8 列（user, nice, system, idle, iowait, irq, softirq, steal），
/// 空闲时间为 `idle + iowait`。
fn parse_proc_stat(content: &str) -> Option<ProcStatCpuSample> {
    let mut total_ticks = None;
    let mut busy_ticks = None;
    let mut cpu_count = 0usize;

    for line in content.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("cpu") {
            if rest.starts_with(char::is_whitespace) {
                let mut fields = rest.split_whitespace().take(8).map(|tok| tok.parse::<u64>());
                let user = fields.next()?.ok()?;
                let nice = fields.next()?.ok()?;
                let system = fields.next()?.ok()?;
                let idle = fields.next()?.ok()?;
                let iowait = fields.next().transpose().ok()?.unwrap_or(0);
                let irq = fields.next().transpose().ok()?.unwrap_or(0);
                let softirq = fields.next().transpose().ok()?.unwrap_or(0);
                let steal = fields.next().transpose().ok()?.unwrap_or(0);

                let total = user
                    .checked_add(nice)?
                    .checked_add(system)?
                    .checked_add(idle)?
                    .checked_add(iowait)?
                    .checked_add(irq)?
                    .checked_add(softirq)?
                    .checked_add(steal)?;
                let idle_all = idle.checked_add(iowait)?;
                total_ticks = Some(total);
                busy_ticks = Some(total.saturating_sub(idle_all));
            } else if let Some(first) = rest.chars().next() {
                if first.is_ascii_digit() {
                    cpu_count += 1;
                }
            }
        }
    }

    if cpu_count == 0 {
        return None;
    }
    Some(ProcStatCpuSample { total_ticks: total_ticks?, busy_ticks: busy_ticks?, cpu_count })
}

/// 解析 `/proc/self/stat` 文本，提取本进程 `utime + stime` 累计时钟滴答（不含子进程 `cutime/cstime`）。
///
/// 通过最后一个 `)` 定位进程名结尾，避免进程名内含空格或括号导致字段错位。
fn parse_proc_self_stat_cpu_ticks(content: &str) -> Option<u64> {
    let after_comm = content.rsplit_once(')')?.1;
    let mut fields = after_comm.split_whitespace();
    // 索引 0 为第 3 字段 state，因此第 14 字段 utime 对应索引 11，第 15 字段 stime 对应索引 12。
    let utime = fields.nth(11)?.parse::<u64>().ok()?;
    let stime = fields.next()?.parse::<u64>().ok()?;
    utime.checked_add(stime)
}

/// 根据相邻两次 `/proc/stat` 采样差值计算宿主机总核数与全机忙核数。
fn compute_host_busy_cores(prev: ProcStatCpuSample, curr: ProcStatCpuSample) -> Option<(usize, f64)> {
    let delta_total = curr.total_ticks.saturating_sub(prev.total_ticks);
    if delta_total == 0 || curr.cpu_count == 0 {
        return None;
    }
    let delta_busy = curr.busy_ticks.saturating_sub(prev.busy_ticks).min(delta_total);
    let busy_cores = (curr.cpu_count as f64) * (delta_busy as f64) / (delta_total as f64);
    Some((curr.cpu_count, busy_cores))
}

/// 根据相邻两次 `/proc/self/stat` 滴答差值与间隔秒数计算本进程自身占用的核数。
fn compute_self_process_cores(prev_ticks: u64, curr_ticks: u64, elapsed_secs: f64, ticks_per_sec: f64) -> f64 {
    if !elapsed_secs.is_finite() || elapsed_secs <= 0.0 || !ticks_per_sec.is_finite() || ticks_per_sec <= 0.0 {
        return 0.0;
    }
    let delta_ticks = curr_ticks.saturating_sub(prev_ticks) as f64;
    delta_ticks / (elapsed_secs * ticks_per_sec)
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

/// 运行期 DUT 并行度守卫：仅在启动初期检查前 3 次有效长仿真（`wall >= 3.0s`）。
/// 任意 1 次达标即认定仿真器为多核并行版，后续整场不再报错停机；若前 3 次全部偏低则立即报错终止。
#[derive(Clone, Debug)]
pub(super) struct DutCpuParallelismGuard {
    min_cpu_percent: f64,
    checked_long_runs: usize,
    passed: bool,
}

impl DutCpuParallelismGuard {
    pub(super) fn new(min_cpu_percent: f64) -> Self {
        assert!(min_cpu_percent.is_finite() && min_cpu_percent > 0.0, "min_cpu_percent 必须是大于 0 的有限浮点数");
        Self { min_cpu_percent, checked_long_runs: 0, passed: false }
    }

    pub(super) fn observe(&mut self, wall_secs: f64, cpu_percent: Option<f64>) -> Result<(), String> {
        if self.passed || !wall_secs.is_finite() || wall_secs < MIN_CPU_GUARD_WALL_SECS {
            return Ok(());
        }
        let Some(actual) = cpu_percent.filter(|v| v.is_finite() && *v >= 0.0) else {
            return Ok(());
        };
        if actual >= self.min_cpu_percent {
            self.passed = true;
            return Ok(());
        }
        self.checked_long_runs += 1;
        if self.checked_long_runs >= MIN_CPU_GUARD_CONSECUTIVE_LIMIT {
            return Err(format!(
                "DUT 仿真 CPU 占用在前 {} 次长仿真中全部低于配置的 min_cpu_percent={:.0}%（最近一次 {:.1}%，wall={:.2}s），\
                 请确认使用多核并行编译的仿真器（如 4 核并行 emu）",
                self.checked_long_runs, self.min_cpu_percent, actual, wall_secs
            ));
        }
        Ok(())
    }
}

struct GateState {
    limit: usize,
    active: usize,
    closed: bool,
}

/// 动态可调上限的并发许可门控；支持无锁抖动缩容与关闭/取消立即广播唤醒。
pub(super) struct DynamicConcurrencyGate {
    state: Mutex<GateState>,
    changed: Condvar,
}

pub(super) struct GatePermit {
    gate: Arc<DynamicConcurrencyGate>,
    released: bool,
}

impl DynamicConcurrencyGate {
    pub(super) fn new(initial_limit: usize) -> Arc<Self> {
        assert!(initial_limit >= 1, "并发门控初始上限必须大于等于 1");
        Arc::new(Self {
            state: Mutex::new(GateState { limit: initial_limit, active: 0, closed: false }),
            changed: Condvar::new(),
        })
    }

    /// 阻塞获取一个活跃许可；门控关闭时立即返回 `None`。
    pub(super) fn acquire(self: &Arc<Self>) -> Option<GatePermit> {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        while !state.closed && state.active >= state.limit {
            state = self.changed.wait(state).unwrap_or_else(|poison| poison.into_inner());
        }
        if state.closed {
            return None;
        }
        state.active += 1;
        Some(GatePermit { gate: Arc::clone(self), released: false })
    }

    /// 动态调整并发上限；扩容时唤醒等待线程。
    pub(super) fn set_limit(&self, new_limit: usize) {
        assert!(new_limit >= 1, "并发门控上限必须大于等于 1");
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.limit != new_limit {
            let grew = new_limit > state.limit;
            state.limit = new_limit;
            if grew {
                self.changed.notify_all();
            }
        }
    }

    /// 关闭门控并唤醒全部等待线程，确保停机/取消绝不死锁。
    pub(super) fn close(&self) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if !state.closed {
            state.closed = true;
            self.changed.notify_all();
        }
    }

    pub(super) fn active(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).active
    }

    #[cfg(test)]
    pub(super) fn limit(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).limit
    }
}

impl GatePermit {
    /// 若当前活跃数已超过缩容后的上限（或门控已关闭），原子释放本许可并返回 `true`。
    /// 保证缩容时恰好只有超额的线程让出上下文并休眠，其余线程保留热上下文。
    pub(super) fn release_if_excess(&mut self) -> bool {
        if self.released {
            return true;
        }
        let mut state = self.gate.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.closed || state.active > state.limit {
            state.active = state.active.checked_sub(1).expect("并发门控活跃计数下溢");
            self.released = true;
            self.gate.changed.notify_all();
            true
        } else {
            false
        }
    }
}

impl Drop for GatePermit {
    fn drop(&mut self) {
        if !self.released {
            let mut state = self.gate.state.lock().unwrap_or_else(|poison| poison.into_inner());
            state.active = state.active.checked_sub(1).expect("并发门控活跃计数下溢");
            self.released = true;
            self.gate.changed.notify_all();
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ControlMode {
    AutoBalance,
    Manual,
}

impl ControlMode {
    fn as_str(self) -> &'static str {
        match self {
            Self::AutoBalance => "auto",
            Self::Manual => "manual",
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawControlFile {
    core_budget: Option<i64>,
    producers: Option<usize>,
    workers: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ControlDirective {
    AutoBalance { core_budget: usize },
    Manual { producers: Option<usize>, workers: Option<usize> },
}

fn parse_control_toml(content: &str) -> Result<ControlDirective, String> {
    let raw: RawControlFile = toml::from_str(content).map_err(|e| format!("TOML 解析失败：{e}"))?;
    match (raw.core_budget, raw.producers, raw.workers) {
        (Some(budget), producers, workers) if budget < 0 => {
            if producers == Some(0) {
                return Err("producers 必须大于 0".into());
            }
            if workers == Some(0) {
                return Err("workers 必须大于 0".into());
            }
            Ok(ControlDirective::Manual { producers, workers })
        }
        (Some(budget), _, _) if budget < 2 => {
            Err(format!("core_budget 必须大于等于 2，或为负数（如 -1）表示关闭自平衡，收到 {budget}"))
        }
        (Some(_), Some(_), _) | (Some(_), _, Some(_)) => {
            Err("core_budget >= 2 与 producers/workers 互斥，请只指定其一".into())
        }
        (Some(budget), None, None) => Ok(ControlDirective::AutoBalance { core_budget: budget as usize }),
        (None, None, None) => Err("控制文件为空，必须指定 core_budget 或 producers/workers".into()),
        (None, producers, workers) => {
            if producers == Some(0) {
                return Err("producers 必须大于 0".into());
            }
            if workers == Some(0) {
                return Err("workers 必须大于 0".into());
            }
            Ok(ControlDirective::Manual { producers, workers })
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct AutoBalanceSummary {
    pub(super) mode: ControlMode,
    pub(super) core_budget: usize,
    pub(super) user_budget: usize,
    pub(super) effective_budget: usize,
    pub(super) host_available_cores: Option<f64>,
    pub(super) other_busy_cores: Option<f64>,
    pub(super) final_producers: usize,
    pub(super) final_workers: usize,
    pub(super) rebalances: u64,
    pub(super) hot_reloads: u64,
    pub(super) ema_produce_ms: Option<f64>,
    pub(super) ema_execute_ms: Option<f64>,
    pub(super) ema_produce_cores: f64,
    pub(super) ema_execute_cores: f64,
    pub(super) min_cpu_percent: Option<f64>,
}

impl AutoBalanceSummary {
    pub(super) fn to_json(&self) -> Value {
        let mut obj = json!({
            "mode": self.mode.as_str(),
            "core_budget": self.core_budget,
            "user_budget": self.user_budget,
            "effective_budget": self.effective_budget,
            "host_available_cores": self.host_available_cores,
            "other_busy_cores": self.other_busy_cores,
            "final_producers": self.final_producers,
            "final_workers": self.final_workers,
            "rebalances": self.rebalances,
            "hot_reloads": self.hot_reloads,
            "ema_produce_ms": self.ema_produce_ms,
            "ema_execute_ms": self.ema_execute_ms,
            "ema_produce_cores": self.ema_produce_cores,
            "ema_execute_cores": self.ema_execute_cores,
        });
        if let Some(min_cpu_percent) = self.min_cpu_percent {
            obj["min_cpu_percent"] = json!(min_cpu_percent);
        }
        obj
    }
}

/// 纯控制逻辑：外圈宿主机可用核数平滑约束 + 内圈 EMA 耗时与核数供需匹配 + 队列背压微调 + 手动覆盖切换。
#[derive(Debug)]
pub(super) struct BalancerCore {
    mode: ControlMode,
    user_budget: usize,
    effective_budget: usize,
    ema_host_available_cores: Option<f64>,
    last_other_busy_cores: Option<f64>,
    target_producers: usize,
    target_workers: usize,
    ema_produce_secs: Option<f64>,
    ema_execute_secs: Option<f64>,
    pending_produce_secs: f64,
    ema_produce_cores: f64,
    ema_execute_cores: f64,
    min_cpu_percent: Option<f64>,
    obs_since_rebalance: u64,
    rebalances: u64,
    hot_reloads: u64,
}

fn update_ema(slot: &mut Option<f64>, obs_secs: f64) {
    let obs = obs_secs.max(MIN_OBS_SECS);
    *slot = Some(match *slot {
        None => obs,
        Some(prev) => EMA_ALPHA * obs + (1.0 - EMA_ALPHA) * prev,
    });
}

fn update_cores_ema(slot: &mut f64, obs_cores: f64, min_cores: f64) {
    if !obs_cores.is_finite() || obs_cores <= 0.0 {
        return;
    }
    let clamped = obs_cores.clamp(min_cores, MAX_CORES_PER_SLOT);
    *slot = (EMA_ALPHA * clamped + (1.0 - EMA_ALPHA) * *slot).clamp(min_cores, MAX_CORES_PER_SLOT);
}

fn initial_execute_cores(min_cpu_percent: Option<f64>) -> f64 {
    match min_cpu_percent {
        Some(pct) if pct.is_finite() && pct > 0.0 => {
            (pct / 100.0).ceil().max(1.0).clamp(MIN_EXECUTE_CORES, MAX_CORES_PER_SLOT)
        }
        _ => 1.0,
    }
}

fn max_producers_for_budget(budget: usize, c_p: f64, c_w: f64) -> usize {
    let b = budget as f64;
    if b < c_p + c_w {
        1
    } else {
        ((b - c_w) / c_p).floor().max(1.0) as usize
    }
}

fn workers_for_producers(budget: usize, producers: usize, c_p: f64, c_w: f64) -> usize {
    let b = budget as f64;
    let rem = b - (producers as f64) * c_p;
    if rem < c_w {
        1
    } else {
        (rem / c_w).floor().max(1.0) as usize
    }
}

fn split_for_rates(budget: usize, tp: f64, te: f64, c_p: f64, c_w: f64) -> (usize, usize) {
    let max_p = max_producers_for_budget(budget, c_p, c_w);
    let denom = c_p * tp + c_w * te;
    let p = (((budget as f64) * tp) / denom).round().clamp(1.0, max_p as f64) as usize;
    let w = workers_for_producers(budget, p, c_p, c_w);
    (p, w)
}

impl BalancerCore {
    #[cfg(test)]
    pub(super) fn new(core_budget: usize) -> Self {
        Self::new_auto(core_budget, None, None, None)
    }

    pub(super) fn new_auto(
        core_budget: usize,
        min_cpu_percent: Option<f64>,
        initial_producers: Option<usize>,
        initial_workers: Option<usize>,
    ) -> Self {
        assert!(core_budget >= 2, "自平衡总核数预算必须大于等于 2");
        let ema_produce_cores = 1.0;
        let ema_execute_cores = initial_execute_cores(min_cpu_percent);
        let (target_producers, target_workers) = match (initial_producers, initial_workers) {
            (Some(p), Some(w)) => (p.max(1), w.max(1)),
            (Some(p), None) => {
                let p = p.max(1);
                (p, workers_for_producers(core_budget, p, ema_produce_cores, ema_execute_cores))
            }
            (None, Some(w)) => {
                let w = w.max(1);
                let rem = (core_budget as f64) - (w as f64) * ema_execute_cores;
                let p = if rem < ema_produce_cores { 1 } else { (rem / ema_produce_cores).floor().max(1.0) as usize };
                (p, w)
            }
            (None, None) => split_for_rates(core_budget, 1.0, 1.0, ema_produce_cores, ema_execute_cores),
        };
        Self {
            mode: ControlMode::AutoBalance,
            user_budget: core_budget,
            effective_budget: core_budget,
            ema_host_available_cores: None,
            last_other_busy_cores: None,
            target_producers,
            target_workers,
            ema_produce_secs: None,
            ema_execute_secs: None,
            pending_produce_secs: 0.0,
            ema_produce_cores,
            ema_execute_cores,
            min_cpu_percent,
            obs_since_rebalance: 0,
            rebalances: 0,
            hot_reloads: 0,
        }
    }

    pub(super) fn new_manual(producers: usize, workers: usize, min_cpu_percent: Option<f64>) -> Self {
        assert!(producers >= 1 && workers >= 1, "手动模式 producers 和 workers 必须大于等于 1");
        let budget = producers + workers;
        Self {
            mode: ControlMode::Manual,
            user_budget: budget,
            effective_budget: budget,
            ema_host_available_cores: None,
            last_other_busy_cores: None,
            target_producers: producers,
            target_workers: workers,
            ema_produce_secs: None,
            ema_execute_secs: None,
            pending_produce_secs: 0.0,
            ema_produce_cores: 1.0,
            ema_execute_cores: initial_execute_cores(min_cpu_percent),
            min_cpu_percent,
            obs_since_rebalance: 0,
            rebalances: 0,
            hot_reloads: 0,
        }
    }

    pub(super) fn target_producers(&self) -> usize {
        self.target_producers
    }

    pub(super) fn target_workers(&self) -> usize {
        self.target_workers
    }

    #[cfg(test)]
    pub(super) fn effective_budget(&self) -> usize {
        self.effective_budget
    }

    fn budget_floor(&self) -> usize {
        let min_pair = (self.ema_produce_cores + self.ema_execute_cores).ceil().max(2.0) as usize;
        min_pair.min(self.user_budget).max(2)
    }

    fn compute_effective_budget(&self) -> usize {
        let floor = self.budget_floor();
        match self.ema_host_available_cores {
            Some(ema_avail) => {
                let host_cap = (ema_avail.round() as usize).max(floor);
                self.user_budget.min(host_cap)
            }
            None => self.user_budget,
        }
    }

    /// 外圈宿主机负载观测：根据全机核数、全机忙核数与本任务估算占核数更新 `effective_budget`，
    /// 并在有效预算变化时立即驱动内圈重算 `(target_producers, target_workers)`。
    pub(super) fn record_host_sample(
        &mut self,
        total_cpus: usize,
        total_busy_cores: f64,
        self_busy_cores: f64,
    ) -> Option<(usize, usize)> {
        if total_cpus == 0 || !total_busy_cores.is_finite() || !self_busy_cores.is_finite() {
            return None;
        }
        let total_cpus_f = total_cpus as f64;
        let total_busy = total_busy_cores.clamp(0.0, total_cpus_f);
        let self_busy = self_busy_cores.clamp(0.0, total_busy);
        let other_busy = (total_busy - self_busy).max(0.0);
        self.last_other_busy_cores = Some(other_busy);

        let floor = self.budget_floor() as f64;
        let raw_host_avail = (total_cpus_f - other_busy).max(floor);
        let ema_avail = match self.ema_host_available_cores {
            None => raw_host_avail,
            Some(prev) => HOST_AVAIL_EMA_ALPHA * raw_host_avail + (1.0 - HOST_AVAIL_EMA_ALPHA) * prev,
        };
        self.ema_host_available_cores = Some(ema_avail);

        if self.mode != ControlMode::AutoBalance {
            return None;
        }

        let new_effective = self.compute_effective_budget();
        if new_effective == self.effective_budget {
            return None;
        }
        self.effective_budget = new_effective;
        self.rebalance_for_budget_change()
    }

    fn rebalance_for_budget_change(&mut self) -> Option<(usize, usize)> {
        let (next_p, next_w) = match (self.ema_produce_secs, self.ema_execute_secs) {
            (Some(tp), Some(te)) => {
                let effective_tp = tp.max(self.pending_produce_secs);
                split_for_rates(self.effective_budget, effective_tp, te, self.ema_produce_cores, self.ema_execute_cores)
            }
            _ => split_for_rates(self.effective_budget, 1.0, 1.0, self.ema_produce_cores, self.ema_execute_cores),
        };
        if next_p == self.target_producers && next_w == self.target_workers {
            return None;
        }
        self.target_producers = next_p;
        self.target_workers = next_w;
        self.rebalances += 1;
        Some((next_p, next_w))
    }

    pub(super) fn record_produce_waste(&mut self, elapsed_secs: f64) {
        if elapsed_secs.is_finite() && elapsed_secs > 0.0 {
            self.pending_produce_secs += elapsed_secs;
        }
    }

    #[cfg(test)]
    pub(super) fn record_produce(
        &mut self,
        elapsed_secs: f64,
        ready_queue: usize,
        idle_workers: usize,
    ) -> Option<(usize, usize)> {
        self.record_produce_with_cores(elapsed_secs, None, ready_queue, idle_workers)
    }

    pub(super) fn record_produce_with_cores(
        &mut self,
        elapsed_secs: f64,
        obs_cores: Option<f64>,
        ready_queue: usize,
        idle_workers: usize,
    ) -> Option<(usize, usize)> {
        let effective_secs = elapsed_secs.max(0.0) + self.pending_produce_secs;
        self.pending_produce_secs = 0.0;
        update_ema(&mut self.ema_produce_secs, effective_secs);
        if let Some(cores) = obs_cores {
            update_cores_ema(&mut self.ema_produce_cores, cores, MIN_PRODUCE_CORES);
        }
        self.obs_since_rebalance += 1;
        self.maybe_rebalance(ready_queue, idle_workers)
    }

    #[cfg(test)]
    pub(super) fn record_execute(
        &mut self,
        elapsed_secs: f64,
        ready_queue: usize,
        idle_workers: usize,
    ) -> Option<(usize, usize)> {
        self.record_execute_with_cores(elapsed_secs, None, ready_queue, idle_workers)
    }

    pub(super) fn record_execute_with_cores(
        &mut self,
        elapsed_secs: f64,
        obs_cores: Option<f64>,
        ready_queue: usize,
        idle_workers: usize,
    ) -> Option<(usize, usize)> {
        update_ema(&mut self.ema_execute_secs, elapsed_secs);
        if let Some(cores) = obs_cores {
            update_cores_ema(&mut self.ema_execute_cores, cores, MIN_EXECUTE_CORES);
        }
        self.obs_since_rebalance += 1;
        self.maybe_rebalance(ready_queue, idle_workers)
    }

    fn apply_directive(&mut self, directive: ControlDirective) -> (usize, usize) {
        match directive {
            ControlDirective::AutoBalance { core_budget } => {
                self.mode = ControlMode::AutoBalance;
                self.user_budget = core_budget;
                self.effective_budget = self.compute_effective_budget();
                let (next_p, next_w) = match (self.ema_produce_secs, self.ema_execute_secs) {
                    (Some(tp), Some(te)) => {
                        split_for_rates(self.effective_budget, tp, te, self.ema_produce_cores, self.ema_execute_cores)
                    }
                    _ => {
                        split_for_rates(self.effective_budget, 1.0, 1.0, self.ema_produce_cores, self.ema_execute_cores)
                    }
                };
                self.target_producers = next_p;
                self.target_workers = next_w;
                self.obs_since_rebalance = 0;
            }
            ControlDirective::Manual { producers, workers } => {
                self.mode = ControlMode::Manual;
                if let Some(p) = producers {
                    self.target_producers = p;
                }
                if let Some(w) = workers {
                    self.target_workers = w;
                }
                let manual_budget = self.target_producers + self.target_workers;
                self.user_budget = manual_budget;
                self.effective_budget = manual_budget;
            }
        }
        self.hot_reloads += 1;
        (self.target_producers, self.target_workers)
    }

    fn maybe_rebalance(&mut self, ready_queue: usize, idle_workers: usize) -> Option<(usize, usize)> {
        if self.mode != ControlMode::AutoBalance {
            return None;
        }
        if self.obs_since_rebalance < REBALANCE_INTERVAL_OBS {
            return None;
        }
        let (Some(tp), Some(te)) = (self.ema_produce_secs, self.ema_execute_secs) else {
            return None;
        };
        self.obs_since_rebalance = 0;

        let budget = self.effective_budget;
        let c_p = self.ema_produce_cores;
        let c_w = self.ema_execute_cores;
        let max_p = max_producers_for_budget(budget, c_p, c_w);
        let effective_tp = tp.max(self.pending_produce_secs);
        let base_p = (((budget as f64) * effective_tp) / (c_p * effective_tp + c_w * te)).round() as isize;
        let high_water = self.target_workers.max(2);
        let tilt: isize = if ready_queue == 0 && idle_workers > 0 {
            let reclaim_workers = (idle_workers / 2).max(1) as f64;
            ((reclaim_workers * c_w) / c_p).round().max(1.0) as isize
        } else if ready_queue >= high_water {
            -1
        } else {
            0
        };
        let desired_p = (base_p + tilt).clamp(1, max_p as isize) as usize;

        let max_step = (budget / 8).clamp(1, 4);
        let stepped_p = if desired_p > self.target_producers {
            self.target_producers + (desired_p - self.target_producers).min(max_step)
        } else if desired_p < self.target_producers {
            self.target_producers - (self.target_producers - desired_p).min(max_step)
        } else {
            self.target_producers
        };
        let next_p = stepped_p.clamp(1, max_p);
        let next_w = workers_for_producers(budget, next_p, c_p, c_w);

        if next_p == self.target_producers && next_w == self.target_workers {
            return None;
        }
        self.target_producers = next_p;
        self.target_workers = next_w;
        self.rebalances += 1;
        Some((self.target_producers, self.target_workers))
    }

    pub(super) fn summary(&self) -> AutoBalanceSummary {
        AutoBalanceSummary {
            mode: self.mode,
            core_budget: self.user_budget,
            user_budget: self.user_budget,
            effective_budget: self.effective_budget,
            host_available_cores: self.ema_host_available_cores.map(round3),
            other_busy_cores: self.last_other_busy_cores.map(round3),
            final_producers: self.target_producers,
            final_workers: self.target_workers,
            rebalances: self.rebalances,
            hot_reloads: self.hot_reloads,
            ema_produce_ms: self.ema_produce_secs.map(|s| round3(s * 1000.0)),
            ema_execute_ms: self.ema_execute_secs.map(|s| round3(s * 1000.0)),
            ema_produce_cores: round3(self.ema_produce_cores),
            ema_execute_cores: round3(self.ema_execute_cores),
            min_cpu_percent: self.min_cpu_percent,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    modified: SystemTime,
    len: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    ctime: i64,
    #[cfg(unix)]
    ctime_nsec: i64,
}

impl FileStamp {
    fn from_metadata(meta: &std::fs::Metadata) -> Option<Self> {
        let modified = meta.modified().ok()?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Some(Self {
                modified,
                len: meta.len(),
                ino: meta.ino(),
                ctime: meta.ctime(),
                ctime_nsec: meta.ctime_nsec(),
            })
        }
        #[cfg(not(unix))]
        {
            Some(Self { modified, len: meta.len() })
        }
    }
}

struct ControlWatcher {
    path: PathBuf,
    last_checked: Option<Instant>,
    last_stamp: Option<FileStamp>,
}

struct HostLoadSampler {
    #[cfg(target_os = "linux")]
    last_checked: Option<Instant>,
    #[cfg(target_os = "linux")]
    prev_host: Option<ProcStatCpuSample>,
    #[cfg(target_os = "linux")]
    prev_self_ticks: Option<u64>,
    #[cfg(target_os = "linux")]
    ticks_per_sec: f64,
}

impl HostLoadSampler {
    fn new() -> Self {
        #[cfg(target_os = "linux")]
        {
            let raw = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
            let ticks_per_sec = if raw > 0 { raw as f64 } else { 100.0 };
            Self { last_checked: None, prev_host: None, prev_self_ticks: None, ticks_per_sec }
        }
        #[cfg(not(target_os = "linux"))]
        {
            Self {}
        }
    }

    #[cfg(target_os = "linux")]
    fn poll(&mut self) -> Option<(usize, f64, f64)> {
        let now = Instant::now();
        if self.last_checked.is_some_and(|t| now.duration_since(t) < HOST_POLL_INTERVAL) {
            return None;
        }
        let proc_stat = std::fs::read_to_string("/proc/stat").ok()?;
        let self_stat = std::fs::read_to_string("/proc/self/stat").ok()?;
        let curr_host = parse_proc_stat(&proc_stat)?;
        let curr_self_ticks = parse_proc_self_stat_cpu_ticks(&self_stat)?;

        let prev_checked = self.last_checked.replace(now);
        let prev_host = self.prev_host.replace(curr_host);
        let prev_self_ticks = self.prev_self_ticks.replace(curr_self_ticks);

        let elapsed_secs = now.duration_since(prev_checked?).as_secs_f64();
        let (total_cpus, total_busy_cores) = compute_host_busy_cores(prev_host?, curr_host)?;
        let self_proc_cores =
            compute_self_process_cores(prev_self_ticks?, curr_self_ticks, elapsed_secs, self.ticks_per_sec);
        Some((total_cpus, total_busy_cores, self_proc_cores))
    }

    #[cfg(not(target_os = "linux"))]
    fn poll(&mut self) -> Option<(usize, f64, f64)> {
        None
    }
}

struct AutoBalanceLogSnapshot {
    user_budget: usize,
    effective_budget: usize,
    host_other_busy_cores: Option<f64>,
    producers: usize,
    workers: usize,
    ema_produce_ms: Option<f64>,
    ema_execute_ms: Option<f64>,
    ema_produce_cores: f64,
    ema_execute_cores: f64,
    ready_queue: Option<usize>,
}

fn log_autobalance(snap: AutoBalanceLogSnapshot) {
    let produce_ms = snap.ema_produce_ms.map_or_else(|| "na".to_string(), |v| format!("{v:.3}"));
    let execute_ms = snap.ema_execute_ms.map_or_else(|| "na".to_string(), |v| format!("{v:.3}"));
    let other_busy = snap.host_other_busy_cores.map_or_else(|| "na".to_string(), |v| format!("{v:.2}"));
    let ready_queue = snap.ready_queue.map_or_else(|| "na".to_string(), |q| q.to_string());
    log!(
        log::SYM_EXEC,
        &format!(
            "[FUZZ_AUTOBALANCE] user_budget={} effective_budget={} host_other_busy_cores={other_busy} \
             producers={} workers={} ema_produce_ms={produce_ms} ema_execute_ms={execute_ms} \
             ema_produce_cores={:.2} ema_execute_cores={:.2} ready_queue={ready_queue}",
            snap.user_budget,
            snap.effective_budget,
            snap.producers,
            snap.workers,
            snap.ema_produce_cores,
            snap.ema_execute_cores,
        )
    );
}

/// 线程安全的双层动态核数协调器，持有两侧并发门控、消费线程扩容唤醒、宿主机负载采样与热重载监听。
pub(super) struct AutoBalancer {
    core: Mutex<BalancerCore>,
    pending_produce_nanos: AtomicU64,
    watcher: Mutex<Option<ControlWatcher>>,
    host_sampler: Mutex<HostLoadSampler>,
    producer_gate: Arc<DynamicConcurrencyGate>,
    worker_gate: Arc<DynamicConcurrencyGate>,
    worker_wakeup_tx: Sender<()>,
    worker_wakeup_rx: Receiver<()>,
    producer_spawn_tx: Sender<usize>,
    producer_spawn_rx: Receiver<usize>,
}

impl AutoBalancer {
    pub(super) fn new_auto(
        core_budget: usize,
        min_cpu_percent: Option<f64>,
        initial_producers: Option<usize>,
        initial_workers: Option<usize>,
        control_file: Option<PathBuf>,
    ) -> Arc<Self> {
        Self::from_core(
            BalancerCore::new_auto(core_budget, min_cpu_percent, initial_producers, initial_workers),
            control_file,
        )
    }

    #[cfg(test)]
    pub(super) fn new(core_budget: usize, control_file: Option<PathBuf>) -> Arc<Self> {
        Self::new_auto(core_budget, None, None, None, control_file)
    }

    pub(super) fn new_manual(
        producers: usize,
        workers: usize,
        min_cpu_percent: Option<f64>,
        control_file: PathBuf,
    ) -> Arc<Self> {
        Self::from_core(BalancerCore::new_manual(producers, workers, min_cpu_percent), Some(control_file))
    }

    fn from_core(core: BalancerCore, control_file: Option<PathBuf>) -> Arc<Self> {
        let producer_gate = DynamicConcurrencyGate::new(core.target_producers());
        let worker_gate = DynamicConcurrencyGate::new(core.target_workers());
        let (worker_wakeup_tx, worker_wakeup_rx) = crossbeam::channel::bounded(1);
        let (producer_spawn_tx, producer_spawn_rx) = crossbeam::channel::unbounded();
        let watcher = control_file.map(|path| ControlWatcher { path, last_checked: None, last_stamp: None });
        Arc::new(Self {
            core: Mutex::new(core),
            pending_produce_nanos: AtomicU64::new(0),
            watcher: Mutex::new(watcher),
            host_sampler: Mutex::new(HostLoadSampler::new()),
            producer_gate,
            worker_gate,
            worker_wakeup_tx,
            worker_wakeup_rx,
            producer_spawn_tx,
            producer_spawn_rx,
        })
    }

    /// 初始每侧常驻线程池上限；自动平衡模式至少覆盖 `user_budget - 1` 与初始目标值，手动模式取当前目标值。
    pub(super) fn initial_pool_sizes(&self) -> (usize, usize) {
        let core = self.core.lock().unwrap_or_else(|poison| poison.into_inner());
        match core.mode {
            ControlMode::AutoBalance => {
                ((core.user_budget - 1).max(core.target_producers), (core.user_budget - 1).max(core.target_workers))
            }
            ControlMode::Manual => (core.target_producers, core.target_workers),
        }
    }

    pub(super) fn producer_gate(&self) -> Arc<DynamicConcurrencyGate> {
        Arc::clone(&self.producer_gate)
    }

    pub(super) fn worker_gate(&self) -> Arc<DynamicConcurrencyGate> {
        Arc::clone(&self.worker_gate)
    }

    pub(super) fn worker_wakeup_rx(&self) -> &Receiver<()> {
        &self.worker_wakeup_rx
    }

    pub(super) fn producer_spawn_rx(&self) -> &Receiver<usize> {
        &self.producer_spawn_rx
    }

    pub(super) fn target_producers(&self) -> usize {
        self.core.lock().unwrap_or_else(|poison| poison.into_inner()).target_producers()
    }

    pub(super) fn target_workers(&self) -> usize {
        self.core.lock().unwrap_or_else(|poison| poison.into_inner()).target_workers()
    }

    pub(super) fn record_produce_waste(&self, elapsed: Duration) {
        let nanos = elapsed.as_nanos().min(u64::MAX as u128) as u64;
        if nanos > 0 {
            self.pending_produce_nanos.fetch_add(nanos, Ordering::Relaxed);
        }
    }

    pub(super) fn record_produce(&self, elapsed: Duration, obs_cores: Option<f64>, ready_queue: usize) {
        self.poll_control_file(false);
        self.record_observation(true, elapsed.as_secs_f64(), obs_cores, ready_queue);
    }

    pub(super) fn record_execute(&self, elapsed: Duration, obs_cores: Option<f64>, ready_queue: usize) {
        self.poll_control_file(false);
        self.record_observation(false, elapsed.as_secs_f64(), obs_cores, ready_queue);
    }

    fn poll_host_load(&self) {
        let sample = {
            let mut sampler = self.host_sampler.lock().unwrap_or_else(|poison| poison.into_inner());
            sampler.poll()
        };
        let Some((total_cpus, total_busy_cores, self_proc_cores)) = sample else {
            return;
        };
        // 先读取活跃执行数再持 core 锁，保持严格单向锁序（core -> gate）。
        let active_workers = self.worker_gate.active();
        let log_snapshot = {
            let mut core = self.core.lock().unwrap_or_else(|poison| poison.into_inner());
            let self_estimated_cores = self_proc_cores + (active_workers as f64) * core.ema_execute_cores;
            self.apply_host_sample_locked(&mut core, total_cpus, total_busy_cores, self_estimated_cores)
        };
        if let Some(snap) = log_snapshot {
            log_autobalance(snap);
        }
    }

    #[cfg(test)]
    pub(super) fn record_host_sample(
        &self,
        total_cpus: usize,
        total_busy_cores: f64,
        self_busy_cores: f64,
    ) -> Option<(usize, usize)> {
        let mut core = self.core.lock().unwrap_or_else(|poison| poison.into_inner());
        let snap = self.apply_host_sample_locked(&mut core, total_cpus, total_busy_cores, self_busy_cores);
        snap.map(|s| (s.producers, s.workers))
    }

    fn apply_host_sample_locked(
        &self,
        core: &mut BalancerCore,
        total_cpus: usize,
        total_busy_cores: f64,
        self_busy_cores: f64,
    ) -> Option<AutoBalanceLogSnapshot> {
        let prev_workers = core.target_workers();
        let (new_p, new_w) = core.record_host_sample(total_cpus, total_busy_cores, self_busy_cores)?;
        self.producer_gate.set_limit(new_p);
        self.worker_gate.set_limit(new_w);
        if new_w > prev_workers {
            let _ = self.worker_wakeup_tx.try_send(());
        }
        Some(AutoBalanceLogSnapshot {
            user_budget: core.user_budget,
            effective_budget: core.effective_budget,
            host_other_busy_cores: core.last_other_busy_cores,
            producers: new_p,
            workers: new_w,
            ema_produce_ms: core.ema_produce_secs.map(|s| s * 1000.0),
            ema_execute_ms: core.ema_execute_secs.map(|s| s * 1000.0),
            ema_produce_cores: core.ema_produce_cores,
            ema_execute_cores: core.ema_execute_cores,
            ready_queue: None,
        })
    }

    /// 检查控制文件 `mtime` 并在变化时热重载；`force = false` 时顺带按 `HOST_POLL_INTERVAL` 周期采样宿主机负载。
    pub(super) fn poll_control_file(&self, force: bool) -> bool {
        if !force {
            self.poll_host_load();
        }
        let read_result: Option<(PathBuf, Result<String, std::io::Error>)> = {
            let mut guard = self.watcher.lock().unwrap_or_else(|poison| poison.into_inner());
            let Some(watcher) = guard.as_mut() else {
                return false;
            };
            let now = Instant::now();
            if !force && watcher.last_checked.is_some_and(|t| now.duration_since(t) < CONTROL_POLL_INTERVAL) {
                return false;
            }
            watcher.last_checked = Some(now);
            let meta = match std::fs::metadata(&watcher.path) {
                Ok(meta) => meta,
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return false,
                Err(err) => {
                    let msg =
                        format!("[FUZZ_HOT_RELOAD] 读取控制文件元信息失败 path={}: {err}", watcher.path.display());
                    log!(log::SYM_EXEC, &msg);
                    eprintln!("{msg}");
                    return false;
                }
            };
            let Some(stamp) = FileStamp::from_metadata(&meta) else {
                return false;
            };
            if watcher.last_stamp == Some(stamp) {
                return false;
            }
            let path = watcher.path.clone();
            match std::fs::read_to_string(&path) {
                Ok(text) => {
                    watcher.last_stamp = Some(stamp);
                    Some((path, Ok(text)))
                }
                Err(err) => Some((path, Err(err))),
            }
        };

        let Some((path, content)) = read_result else {
            return false;
        };
        let content = match content {
            Ok(text) => text,
            Err(err) => {
                let msg = format!("[FUZZ_HOT_RELOAD] 读取控制文件失败 path={}: {err}（保持原配置）", path.display());
                log!(log::SYM_EXEC, &msg);
                eprintln!("{msg}");
                return false;
            }
        };
        let directive = match parse_control_toml(&content) {
            Ok(directive) => directive,
            Err(err) => {
                let msg = format!("[FUZZ_HOT_RELOAD] 忽略非法控制文件 path={}: {err}（保持原配置）", path.display());
                log!(log::SYM_EXEC, &msg);
                eprintln!("{msg}");
                return false;
            }
        };

        let applied = {
            let mut core = self.core.lock().unwrap_or_else(|poison| poison.into_inner());
            let prev_workers = core.target_workers();
            let (new_p, new_w) = core.apply_directive(directive);
            self.producer_gate.set_limit(new_p);
            self.worker_gate.set_limit(new_w);
            let needed_producer_pool = match core.mode {
                ControlMode::AutoBalance => core.user_budget - 1,
                ControlMode::Manual => new_p,
            };
            let _ = self.producer_spawn_tx.send(needed_producer_pool);
            if new_w > prev_workers {
                let _ = self.worker_wakeup_tx.try_send(());
            }
            (core.mode, core.user_budget, core.effective_budget, new_p, new_w, core.hot_reloads)
        };
        let (mode, user_budget, effective_budget, producers, workers, hot_reloads) = applied;
        let msg = format!(
            "[FUZZ_HOT_RELOAD] path={} mode={} core_budget={} effective_budget={} producers={} workers={} hot_reloads={}",
            path.display(),
            mode.as_str(),
            user_budget,
            effective_budget,
            producers,
            workers,
            hot_reloads
        );
        log!(log::SYM_EXEC, &msg);
        eprintln!("{msg}");
        true
    }

    fn record_observation(&self, is_produce: bool, elapsed_secs: f64, obs_cores: Option<f64>, ready_queue: usize) {
        // 先读取活跃执行数再持 core 锁，保持严格单向锁序（core -> gate）。
        let active_workers = self.worker_gate.active();
        let log_snapshot = {
            let mut core = self.core.lock().unwrap_or_else(|poison| poison.into_inner());
            let wasted_nanos = self.pending_produce_nanos.swap(0, Ordering::AcqRel);
            if wasted_nanos > 0 {
                core.record_produce_waste(Duration::from_nanos(wasted_nanos).as_secs_f64());
            }
            let prev_workers = core.target_workers();
            let idle_workers = prev_workers.saturating_sub(active_workers);
            let changed = if is_produce {
                core.record_produce_with_cores(elapsed_secs, obs_cores, ready_queue, idle_workers)
            } else {
                core.record_execute_with_cores(elapsed_secs, obs_cores, ready_queue, idle_workers)
            };
            changed.map(|(new_p, new_w)| {
                self.producer_gate.set_limit(new_p);
                self.worker_gate.set_limit(new_w);
                if new_w > prev_workers {
                    let _ = self.worker_wakeup_tx.try_send(());
                }
                AutoBalanceLogSnapshot {
                    user_budget: core.user_budget,
                    effective_budget: core.effective_budget,
                    host_other_busy_cores: core.last_other_busy_cores,
                    producers: new_p,
                    workers: new_w,
                    ema_produce_ms: core.ema_produce_secs.map(|s| s * 1000.0),
                    ema_execute_ms: core.ema_execute_secs.map(|s| s * 1000.0),
                    ema_produce_cores: core.ema_produce_cores,
                    ema_execute_cores: core.ema_execute_cores,
                    ready_queue: Some(ready_queue),
                }
            })
        };
        if let Some(snap) = log_snapshot {
            log_autobalance(snap);
        }
    }

    pub(super) fn summary_json(&self) -> Value {
        self.core.lock().unwrap_or_else(|poison| poison.into_inner()).summary().to_json()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn slow_produce_fast_execute_converges_to_producer_heavy_split() {
        let mut core = BalancerCore::new(60);
        assert_eq!((core.target_producers(), core.target_workers()), (30, 30));
        for _ in 0..40 {
            core.record_produce(10.0, 1, 0);
            core.record_execute(2.0, 1, 0);
            assert!(core.target_producers() >= 1 && core.target_producers() <= 59);
            assert_eq!(core.target_producers() + core.target_workers(), 60);
        }
        assert_eq!(core.target_producers(), 50);
        assert_eq!(core.target_workers(), 10);
        let summary = core.summary();
        assert_eq!(summary.core_budget, 60);
        assert_eq!(summary.final_producers, 50);
        assert_eq!(summary.final_workers, 10);
        assert_eq!(summary.rebalances, 5);
        assert_eq!(summary.hot_reloads, 0);
    }

    #[test]
    fn fast_produce_slow_execute_converges_to_worker_heavy_split() {
        let mut core = BalancerCore::new(50);
        assert_eq!((core.target_producers(), core.target_workers()), (25, 25));
        for _ in 0..40 {
            core.record_produce(1.0, 1, 0);
            core.record_execute(49.0, 1, 0);
            assert!(core.target_producers() >= 1 && core.target_producers() <= 49);
            assert_eq!(core.target_producers() + core.target_workers(), 50);
        }
        assert_eq!(core.target_producers(), 1);
        assert_eq!(core.target_workers(), 49);
        assert_eq!(core.summary().rebalances, 6);
    }

    #[test]
    fn mid_run_latency_flip_reconverges_smoothly_within_invariants() {
        let mut core = BalancerCore::new(60);
        for _ in 0..40 {
            core.record_produce(10.0, 1, 0);
            core.record_execute(2.0, 1, 0);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (50, 10));

        let mut max_single_step = 0usize;
        let mut prev_p = core.target_producers();
        for _ in 0..120 {
            core.record_produce(2.0, 1, 0);
            let p = core.target_producers();
            max_single_step = max_single_step.max(p.abs_diff(prev_p));
            assert!(p >= 1 && p <= 59);
            assert_eq!(p + core.target_workers(), 60);
            prev_p = p;

            core.record_execute(10.0, 1, 0);
            let p = core.target_producers();
            max_single_step = max_single_step.max(p.abs_diff(prev_p));
            assert!(p >= 1 && p <= 59);
            assert_eq!(p + core.target_workers(), 60);
            prev_p = p;
        }
        assert_eq!(max_single_step, 4);
        assert_eq!((core.target_producers(), core.target_workers()), (10, 50));
    }

    #[test]
    fn queue_backpressure_tilts_gently_and_respects_bounds() {
        let mut core = BalancerCore::new(10);
        for _ in 0..8 {
            core.record_produce(1.0, 0, 2);
            core.record_execute(1.0, 0, 2);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (6, 4));

        for _ in 0..16 {
            core.record_produce(1.0, 8, 0);
            core.record_execute(1.0, 8, 0);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (4, 6));
    }

    #[test]
    fn dynamic_concurrency_gate_scales_up_down_and_unblocks_on_close() {
        let gate = DynamicConcurrencyGate::new(2);
        let p1 = gate.acquire().expect("第 1 个许可应立即获取");
        let p2 = gate.acquire().expect("第 2 个许可应立即获取");
        assert_eq!(gate.active(), 2);
        assert_eq!(gate.limit(), 2);

        gate.set_limit(1);
        let mut p1 = p1;
        let mut p2 = p2;
        assert!(p1.release_if_excess());
        assert!(!p2.release_if_excess());
        assert_eq!(gate.active(), 1);

        let acquired = Arc::new(AtomicUsize::new(0));
        let (done_tx, done_rx) = crossbeam::channel::bounded(2);
        let mut handles = Vec::new();
        for _ in 0..2 {
            let gate = Arc::clone(&gate);
            let acquired = Arc::clone(&acquired);
            let done_tx = done_tx.clone();
            handles.push(std::thread::spawn(move || {
                let permit = gate.acquire();
                if let Some(_permit) = permit {
                    acquired.fetch_add(1, Ordering::SeqCst);
                    let _ = done_tx.send(true);
                    while gate.acquire().is_some() {}
                } else {
                    let _ = done_tx.send(false);
                }
            }));
        }
        gate.set_limit(2);
        assert_eq!(done_rx.recv_timeout(Duration::from_secs(2)).unwrap(), true);
        assert_eq!(acquired.load(Ordering::SeqCst), 1);

        gate.close();
        drop(p2);
        assert_eq!(done_rx.recv_timeout(Duration::from_secs(2)).unwrap(), false);
        for handle in handles {
            handle.join().expect("门控等待线程不应 panic");
        }
        assert_eq!(gate.active(), 0);
    }

    #[test]
    fn hot_reload_scales_budget_toggles_manual_and_ignores_invalid_toml() {
        let nonce = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let control_path = std::env::temp_dir().join(format!("isla-fuzz-hot-reload-{nonce}.toml"));
        let balancer = AutoBalancer::new(20, Some(control_path.clone()));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (10, 10));
        // 文件不存在时不报错、无重载。
        assert!(!balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["hot_reloads"], 0);

        // 1) 降核 core_budget: 20 -> 8
        std::fs::write(&control_path, "core_budget = 8\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (4, 4));
        assert_eq!(balancer.producer_gate().limit(), 4);
        assert_eq!(balancer.worker_gate().limit(), 4);
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 7);
        assert_eq!(balancer.summary_json()["hot_reloads"], 1);
        assert_eq!(balancer.summary_json()["mode"], "auto");

        // 2) 升核 core_budget: 8 -> 32（超过初始 20）
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = 32\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (16, 16));
        assert_eq!(balancer.producer_gate().limit(), 16);
        assert_eq!(balancer.worker_gate().limit(), 16);
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 31);
        assert_eq!(balancer.summary_json()["hot_reloads"], 2);

        // 3) 手动覆盖 producers / workers；手动模式下观测不自动改写配比
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "producers = 6\nworkers = 18\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (6, 18));
        assert_eq!(balancer.producer_gate().limit(), 6);
        assert_eq!(balancer.worker_gate().limit(), 18);
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 6);
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!(balancer.summary_json()["hot_reloads"], 3);
        for _ in 0..8 {
            balancer.record_produce(Duration::from_secs(10), None, 1);
            balancer.record_execute(Duration::from_secs(1), None, 1);
        }
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (6, 18));

        // 4) 非法 TOML / 非法值：保持上次有效配置且不增加 hot_reloads
        for bad in [
            "core_budget = 0\n",
            "core_budget = 1\n",
            "core_budget = 12\nproducers = 4\n",
            "producers = 0\n",
            "workers = 0\n",
            "core_budget = -1\nproducers = 0\n",
            "unknown_key = 5\n",
            "core_budget = [invalid\n",
            "\n",
        ] {
            std::thread::sleep(Duration::from_millis(10));
            std::fs::write(&control_path, bad).unwrap();
            assert!(!balancer.poll_control_file(true));
            assert_eq!((balancer.target_producers(), balancer.target_workers()), (6, 18));
            assert_eq!(balancer.summary_json()["hot_reloads"], 3);
            assert_eq!(balancer.summary_json()["mode"], "manual");
        }

        // 5) 写回 core_budget 恢复自平衡（使用已有 EMA 10s vs 1s -> 60 * 10/11 ≈ 55）
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = 60\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "auto");
        assert_eq!(balancer.summary_json()["hot_reloads"], 4);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (55, 5));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 59);

        // 6) core_budget = -1（不写 producers/workers）：关闭自平衡并保留当前核数 (55, 5)
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = -1\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!(balancer.summary_json()["hot_reloads"], 5);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (55, 5));

        // 7) core_budget = -1 同时写 producers/workers：保持手动模式并生效新核数
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = -1\nproducers = 3\nworkers = 9\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!(balancer.summary_json()["hot_reloads"], 6);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (3, 9));
        assert_eq!(balancer.producer_gate().limit(), 3);
        assert_eq!(balancer.worker_gate().limit(), 9);

        let _ = std::fs::remove_file(&control_path);
    }

    #[test]
    fn control_file_io_error_retries_and_atomic_rename_reloads() {
        let nonce = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("isla-fuzz-hot-reload-io-{nonce}"));
        std::fs::create_dir_all(&dir).unwrap();
        let control_path = dir.join("control.toml");
        let balancer = AutoBalancer::new(10, Some(control_path.clone()));

        // 1) 同名目录触发 read_to_string I/O 错误：不得更新 last_stamp，确保下次轮询重试。
        std::fs::create_dir(&control_path).unwrap();
        assert!(!balancer.poll_control_file(true));
        assert!(balancer.watcher.lock().unwrap().as_ref().unwrap().last_stamp.is_none());
        std::fs::remove_dir(&control_path).unwrap();

        // 2) 非法 TOML：读取成功，保留更新 last_stamp 以避免刷屏。
        std::fs::write(&control_path, "core_budget = [bad\n").unwrap();
        assert!(!balancer.poll_control_file(true));
        assert!(balancer.watcher.lock().unwrap().as_ref().unwrap().last_stamp.is_some());

        // 3) 写入合法配置后再用等长文件原子 mv（rename）替换，即使 mtime/len 相同也能通过 ino/ctime 检出。
        std::fs::write(&control_path, "core_budget = 12\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (6, 6));
        assert_eq!(balancer.summary_json()["hot_reloads"], 1);

        let staged = dir.join("control.tmp");
        std::fs::write(&staged, "core_budget = 16\n").unwrap();
        std::fs::rename(&staged, &control_path).unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (8, 8));
        assert_eq!(balancer.summary_json()["hot_reloads"], 2);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dut_cpu_parallelism_guard_checks_first_three_long_runs_only() {
        // 场景 1：短样本与缺失值忽略；前 3 次长仿真全部低于 350% 时在第 3 次精确报错。
        let mut failing = DutCpuParallelismGuard::new(350.0);
        for _ in 0..5 {
            assert_eq!(failing.observe(2.99, Some(80.0)), Ok(()));
            assert_eq!(failing.observe(10.0, None), Ok(()));
        }
        assert_eq!(failing.observe(3.0, Some(98.5)), Ok(()));
        assert_eq!(failing.observe(6.0, Some(101.2)), Ok(()));
        let err = failing.observe(4.25, Some(99.4)).unwrap_err();
        assert_eq!(
            err,
            "DUT 仿真 CPU 占用在前 3 次长仿真中全部低于配置的 min_cpu_percent=350%（最近一次 99.4%，wall=4.25s），\
             请确认使用多核并行编译的仿真器（如 4 核并行 emu）"
        );

        // 场景 2：前 3 次长仿真中有任意 1 次达标后，永久放行，后续即使连续偏低也不误杀。
        let mut passing = DutCpuParallelismGuard::new(350.0);
        assert_eq!(passing.observe(5.0, Some(100.0)), Ok(()));
        assert_eq!(passing.observe(4.2, Some(120.0)), Ok(()));
        assert_eq!(passing.observe(4.5, Some(350.0)), Ok(()));
        for _ in 0..10 {
            assert_eq!(passing.observe(8.0, Some(50.0)), Ok(()));
        }
    }

    #[test]
    fn multicore_emu_budget_never_oversubscribes_and_converges_for_both_bottlenecks() {
        // 4 核 emu（min_cpu_percent = 350 -> 初始 c_w = 4.0, c_p = 1.0, B = 64）
        let mut slow_produce = BalancerCore::new_auto(64, Some(350.0), None, None);
        assert_eq!((slow_produce.target_producers(), slow_produce.target_workers()), (13, 12));
        assert!(slow_produce.target_producers() as f64 * 1.0 + slow_produce.target_workers() as f64 * 4.0 <= 64.0);
        for _ in 0..60 {
            slow_produce.record_produce_with_cores(10.0, Some(1.0), 1, 0);
            slow_produce.record_execute_with_cores(2.0, Some(4.0), 1, 0);
            let p = slow_produce.target_producers();
            let w = slow_produce.target_workers();
            assert!(p >= 1 && w >= 1);
            assert!((p as f64) * 1.0 + (w as f64) * 4.0 <= 64.0, "超发预算：P={p}, W={w}");
        }
        // B * Tp / (1*Tp + 4*Te) = 640 / 18 = 35.56 -> P* = 36, W* = floor((64 - 36) / 4) = 7
        assert_eq!((slow_produce.target_producers(), slow_produce.target_workers()), (36, 7));
        let summary = slow_produce.summary();
        assert_eq!(summary.ema_produce_cores, 1.0);
        assert_eq!(summary.ema_execute_cores, 4.0);
        assert_eq!(summary.min_cpu_percent, Some(350.0));
        assert_eq!(summary.to_json()["ema_execute_cores"], 4.0);
        assert_eq!(summary.to_json()["min_cpu_percent"], 350.0);

        // 慢执行场景（Tp = 1.0, Te = 20.0, c_p = 1.0, c_w = 4.0, B = 64）
        let mut slow_execute = BalancerCore::new_auto(64, Some(350.0), None, None);
        for _ in 0..60 {
            slow_execute.record_produce_with_cores(1.0, Some(1.0), 1, 0);
            slow_execute.record_execute_with_cores(20.0, Some(4.0), 1, 0);
            let p = slow_execute.target_producers();
            let w = slow_execute.target_workers();
            assert!(p >= 1 && w >= 1);
            assert!((p as f64) * 1.0 + (w as f64) * 4.0 <= 64.0, "超发预算：P={p}, W={w}");
        }
        // B * Tp / (1*Tp + 4*Te) = 64 / 81 = 0.79 -> P* = 1, W* = floor((64 - 1) / 4) = 15
        assert_eq!((slow_execute.target_producers(), slow_execute.target_workers()), (1, 15));

        // 极小预算 B < c_p + c_w 时保底 1/1 不饿死
        let small = BalancerCore::new_auto(2, Some(350.0), None, None);
        assert_eq!((small.target_producers(), small.target_workers()), (1, 1));
    }

    #[test]
    fn auto_balancer_supports_initial_producers_workers_and_bidirectional_mode_switch() {
        // 1) 自平衡模式支持指定起跑初值，并在观测后接管收敛
        let mut core = BalancerCore::new_auto(64, Some(350.0), Some(8), Some(6));
        assert_eq!((core.target_producers(), core.target_workers()), (8, 6));
        for _ in 0..60 {
            core.record_produce_with_cores(10.0, Some(1.0), 1, 0);
            core.record_execute_with_cores(2.0, Some(4.0), 1, 0);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (36, 7));

        // 只指定 initial_producers 或只指定 initial_workers 时，另一侧按预算自动补全
        let only_p = BalancerCore::new_auto(64, Some(350.0), Some(20), None);
        assert_eq!((only_p.target_producers(), only_p.target_workers()), (20, 11));
        let only_w = BalancerCore::new_auto(64, Some(350.0), None, Some(10));
        assert_eq!((only_w.target_producers(), only_w.target_workers()), (24, 10));

        // 2) 手动模式起步 -> 控制文件切到自平衡 -> 再用 core_budget = -1 切回手动
        let nonce = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let control_path = std::env::temp_dir().join(format!("isla-fuzz-bidir-switch-{nonce}.toml"));
        let balancer = AutoBalancer::new_manual(4, 4, Some(350.0), control_path.clone());
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (4, 4));

        std::fs::write(&control_path, "core_budget = 64\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "auto");
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (13, 12));

        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = -1\nproducers = 2\nworkers = 2\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (2, 2));
        assert_eq!(balancer.summary_json()["hot_reloads"], 2);

        let _ = std::fs::remove_file(&control_path);
    }

    #[test]
    fn produce_waste_accounts_for_effective_latency_and_converges_producer_heavy() {
        // 模拟单次成功仅 10s，但每次交付前夹杂 8 次各 15s 的 deferred/拒签浪费（有效生产成本 130s），
        // 执行耗时 30s，64 核稳态目标应精确收敛到 round(64 * 130 / (130 + 30)) = 52 生产 / 12 执行。
        let mut core = BalancerCore::new(64);
        assert_eq!((core.target_producers(), core.target_workers()), (32, 32));
        for _ in 0..40 {
            for _ in 0..8 {
                core.record_produce_waste(15.0);
            }
            core.record_produce(10.0, 1, 0);
            core.record_execute(30.0, 1, 0);
            assert_eq!(core.target_producers() + core.target_workers(), 64);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (52, 12));
        assert_eq!(core.summary().ema_produce_ms, Some(130_000.0));
        assert_eq!(core.summary().ema_execute_ms, Some(30_000.0));

        // 并发安全入口 AutoBalancer::record_produce_waste 同样无损折算进 ema_produce_ms。
        let balancer = AutoBalancer::new(64, None);
        for _ in 0..40 {
            for _ in 0..8 {
                balancer.record_produce_waste(Duration::from_secs(15));
            }
            balancer.record_produce(Duration::from_secs(10), None, 1);
            balancer.record_execute(Duration::from_secs(30), None, 1);
        }
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (52, 12));
        assert_eq!(balancer.summary_json()["ema_produce_ms"], 130_000.0);
    }

    #[test]
    fn idle_workers_reclaim_scales_with_idle_cores_and_preserves_bounds() {
        // 1) 单核 emu（c_p=1, c_w=1, B=64）：tp=te=10s 时 base_p=32，20 个闲置 worker 产生 tilt=+10，
        //    按 max_step=4 平滑爬坡 3 次重平衡精确收敛到 (42, 22)，而非卡死在 (33, 31)。
        let mut single_core = BalancerCore::new(64);
        assert_eq!((single_core.target_producers(), single_core.target_workers()), (32, 32));
        for _ in 0..2 {
            single_core.record_produce(10.0, 0, 20);
            single_core.record_execute(10.0, 0, 20);
        }
        assert_eq!((single_core.target_producers(), single_core.target_workers()), (36, 28));
        for _ in 0..4 {
            single_core.record_produce(10.0, 0, 20);
            single_core.record_execute(10.0, 0, 20);
        }
        assert_eq!((single_core.target_producers(), single_core.target_workers()), (42, 22));

        // 2) 4 核 emu（c_p=1, c_w=4, B=64）：tp=te=10s 时 base_p=13，6 个闲置 worker 回收 3*4=12 核，
        //    desired_p=25，3 次重平衡精确收敛到 (25, 9) 且不超预算（25 + 9*4 = 61 <= 64）。
        let mut multi_core = BalancerCore::new_auto(64, Some(350.0), None, None);
        assert_eq!((multi_core.target_producers(), multi_core.target_workers()), (13, 12));
        for _ in 0..6 {
            multi_core.record_produce_with_cores(10.0, Some(1.0), 0, 6);
            multi_core.record_execute_with_cores(10.0, Some(4.0), 0, 6);
            let p = multi_core.target_producers();
            let w = multi_core.target_workers();
            assert!(p >= 1 && w >= 1);
            assert!((p as f64) * 1.0 + (w as f64) * 4.0 <= 64.0, "超发预算：P={p}, W={w}");
        }
        assert_eq!((multi_core.target_producers(), multi_core.target_workers()), (25, 9));
    }

    #[test]
    fn proc_stat_and_self_stat_parsing_and_delta_calculation() {
        let stat1 = "\
cpu  1000 100 500 2000 400 50 50 0 10 20
cpu0 250 25 125 500 100 12 13 0 2 5
cpu1 250 25 125 500 100 12 13 0 2 5
cpu2 250 25 125 500 100 13 12 0 3 5
cpu3 250 25 125 500 100 13 12 0 3 5
intr 12345
";
        let stat2 = "\
cpu  1200 100 600 2100 400 50 50 0 10 20
cpu0 300 25 150 525 100 12 13 0 2 5
cpu1 300 25 150 525 100 12 13 0 2 5
cpu2 300 25 150 525 100 13 12 0 3 5
cpu3 300 25 150 525 100 13 12 0 3 5
";
        let s1 = parse_proc_stat(stat1).expect("合法 /proc/stat 应解析成功");
        assert_eq!(s1, ProcStatCpuSample { total_ticks: 4100, busy_ticks: 1700, cpu_count: 4 });
        let s2 = parse_proc_stat(stat2).expect("合法 /proc/stat 应解析成功");
        assert_eq!(s2, ProcStatCpuSample { total_ticks: 4500, busy_ticks: 2000, cpu_count: 4 });
        assert_eq!(compute_host_busy_cores(s1, s2), Some((4, 3.0)));
        assert_eq!(compute_host_busy_cores(s2, s2), None);
        assert_eq!(parse_proc_stat("cpu  100 0 50 200\n"), None);

        // /proc/self/stat 进程名含空格与嵌套括号，且应只取 utime + stime（忽略 cutime/cstime）。
        let self1 = "12345 (isarch (fuzz) worker) S 1 12345 12345 0 -1 4194304 100 0 0 0 250 150 999 888 20 0 8";
        let self2 = "12345 (isarch (fuzz) worker) S 1 12345 12345 0 -1 4194304 100 0 0 0 550 250 999 888 20 0 8";
        let t1 = parse_proc_self_stat_cpu_ticks(self1).expect("合法 /proc/self/stat 应解析成功");
        let t2 = parse_proc_self_stat_cpu_ticks(self2).expect("合法 /proc/self/stat 应解析成功");
        assert_eq!(t1, 400);
        assert_eq!(t2, 800);
        assert_eq!(compute_self_process_cores(t1, t2, 2.0, 100.0), 2.0);
        assert_eq!(compute_self_process_cores(t1, t2, 0.0, 100.0), 0.0);
        assert_eq!(parse_proc_self_stat_cpu_ticks("12345 broken_without_paren S 1 2 3"), None);
    }

    #[test]
    fn host_idle_respects_user_budget_cap() {
        let mut core = BalancerCore::new_auto(64, Some(350.0), None, None);
        assert_eq!(core.effective_budget(), 64);
        assert_eq!((core.target_producers(), core.target_workers()), (13, 12));

        // 128 核机器、其他进程仅占 10 核（total=50, self=40），用户主动上限 64 核：
        // effective_budget 严格停在 64 核，绝不突破主动上限。
        for _ in 0..20 {
            assert_eq!(core.record_host_sample(128, 50.0, 40.0), None);
            assert_eq!(core.effective_budget(), 64);
        }
        let summary = core.summary();
        assert_eq!(summary.core_budget, 64);
        assert_eq!(summary.user_budget, 64);
        assert_eq!(summary.effective_budget, 64);
        assert_eq!(summary.host_available_cores, Some(118.0));
        assert_eq!(summary.other_busy_cores, Some(10.0));
        assert_eq!((summary.final_producers, summary.final_workers), (13, 12));
        let json = summary.to_json();
        assert_eq!(json["user_budget"], 64);
        assert_eq!(json["effective_budget"], 64);
        assert_eq!(json["host_available_cores"], 118.0);
        assert_eq!(json["other_busy_cores"], 10.0);
    }

    #[test]
    fn host_heavy_contention_shrinks_effective_budget_and_rebalances_inner_loop() {
        let mut core = BalancerCore::new_auto(64, Some(350.0), None, None);
        for _ in 0..60 {
            core.record_produce_with_cores(10.0, Some(1.0), 1, 0);
            core.record_execute_with_cores(2.0, Some(4.0), 1, 0);
        }
        assert_eq!((core.target_producers(), core.target_workers()), (36, 7));

        // 先建立空闲基线（128 核，其他进程占 10 核 -> host_avail = 118）。
        assert_eq!(core.record_host_sample(128, 70.0, 60.0), None);
        assert_eq!(core.effective_budget(), 64);

        // 其他进程重抢占到 96 核（total=116, self=20 -> raw_host_avail=32）：
        // effective_budget 平滑收缩至 32，且全程不超发核数，最终按 32 核收敛到 (18, 3)。
        let mut prev_effective = core.effective_budget();
        for _ in 0..30 {
            core.record_host_sample(128, 116.0, 20.0);
            let eff = core.effective_budget();
            assert!(eff <= prev_effective && eff >= 32);
            prev_effective = eff;
            let p = core.target_producers();
            let w = core.target_workers();
            assert!(p >= 1 && w >= 1);
            assert!((p as f64) * 1.0 + (w as f64) * 4.0 <= eff as f64, "收缩后超发预算：P={p}, W={w}, eff={eff}");
        }
        assert_eq!(core.effective_budget(), 32);
        assert_eq!((core.target_producers(), core.target_workers()), (18, 3));
        assert_eq!(core.summary().other_busy_cores, Some(96.0));
    }

    #[test]
    fn host_extreme_overload_enforces_floor_without_starvation() {
        // 4 核 emu（c_p=1, c_w=4），floor = ceil(1 + 4) = 5。
        let mut core = BalancerCore::new_auto(64, Some(350.0), None, None);
        for _ in 0..30 {
            core.record_host_sample(128, 128.0, 1.0);
        }
        assert_eq!(core.effective_budget(), 5);
        assert_eq!((core.target_producers(), core.target_workers()), (1, 1));
        let summary = core.summary();
        assert_eq!(summary.effective_budget, 5);
        assert_eq!(summary.host_available_cores, Some(5.0));
        assert_eq!(summary.other_busy_cores, Some(127.0));
    }

    #[test]
    fn host_recovery_smoothly_restores_effective_budget_up_to_user_cap() {
        let mut core = BalancerCore::new_auto(64, Some(350.0), None, None);
        for _ in 0..60 {
            core.record_produce_with_cores(10.0, Some(1.0), 1, 0);
            core.record_execute_with_cores(2.0, Some(4.0), 1, 0);
        }
        for _ in 0..30 {
            core.record_host_sample(128, 116.0, 20.0);
        }
        assert_eq!(core.effective_budget(), 32);
        assert_eq!((core.target_producers(), core.target_workers()), (18, 3));

        // 其他进程释放算力（other_busy=10 -> raw_host_avail=118）：
        // 第 1 次采样平滑回升到 58（0.3 * 118 + 0.7 * 32 = 57.8），随后封顶在 64 核并恢复 (36, 7)。
        core.record_host_sample(128, 40.0, 30.0);
        assert_eq!(core.effective_budget(), 58);

        for _ in 0..10 {
            core.record_host_sample(128, 70.0, 60.0);
            assert!(core.effective_budget() <= 64);
        }
        assert_eq!(core.effective_budget(), 64);
        assert_eq!((core.target_producers(), core.target_workers()), (36, 7));
    }

    #[test]
    fn hot_reload_core_budget_takes_min_with_host_avail_and_manual_pauses_outer_loop() {
        let nonce = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let control_path = std::env::temp_dir().join(format!("isla-fuzz-two-layer-reload-{nonce}.toml"));
        let balancer = AutoBalancer::new(64, Some(control_path.clone()));

        // 1) 未受抢占（host_avail = 118）：热重载 core_budget = 48 取 user_budget = 48。
        assert_eq!(balancer.record_host_sample(128, 50.0, 40.0), None);
        std::fs::write(&control_path, "core_budget = 48\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["user_budget"], 48);
        assert_eq!(balancer.summary_json()["effective_budget"], 48);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (24, 24));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 47);

        // 2) 受抢占（other_busy = 96 -> host_avail 收敛到 32）：effective_budget 收缩到 32。
        for _ in 0..30 {
            balancer.record_host_sample(128, 116.0, 20.0);
        }
        assert_eq!(balancer.summary_json()["effective_budget"], 32);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (16, 16));

        // 受抢占时热重载 core_budget = 80（高于 host_avail = 32）：effective_budget 仍受限于 32。
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = 80\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["user_budget"], 80);
        assert_eq!(balancer.summary_json()["effective_budget"], 32);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (16, 16));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 79);

        // 受抢占时热重载 core_budget = 20（低于 host_avail = 32）：effective_budget 立即降到 20。
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = 20\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["user_budget"], 20);
        assert_eq!(balancer.summary_json()["effective_budget"], 20);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (10, 10));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 19);

        // 3) 切到 Manual 模式（12, 28）：暂停外圈收缩，即使宿主机极度抢占仍严格保持 (12, 28)。
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "producers = 12\nworkers = 28\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "manual");
        assert_eq!(balancer.summary_json()["effective_budget"], 40);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (12, 28));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 12);

        for _ in 0..30 {
            assert_eq!(balancer.record_host_sample(128, 124.0, 4.0), None);
        }
        assert_eq!(balancer.summary_json()["effective_budget"], 40);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (12, 28));

        // 4) 切回 AutoBalance（core_budget = 64）：立即按当前宿主机可用核数（8 核）取 min(64, 8) = 8。
        std::thread::sleep(Duration::from_millis(10));
        std::fs::write(&control_path, "core_budget = 64\n").unwrap();
        assert!(balancer.poll_control_file(true));
        assert_eq!(balancer.summary_json()["mode"], "auto");
        assert_eq!(balancer.summary_json()["user_budget"], 64);
        assert_eq!(balancer.summary_json()["effective_budget"], 8);
        assert_eq!((balancer.target_producers(), balancer.target_workers()), (4, 4));
        assert_eq!(balancer.producer_spawn_rx().try_recv().unwrap(), 63);

        let _ = std::fs::remove_file(&control_path);
    }
}
