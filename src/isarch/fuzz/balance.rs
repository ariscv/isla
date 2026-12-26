//! 统一通用 Fuzz 资源调度器（三阶段 `SharedCorePool` + millicore RAII `CoreLease`）、宿主机负载观测与运行时参数热重载。
//!
//! - 三个模型无关阶段共享同一个总核预算 `budget_mcpu = budget_cores * 1000`：
//!   - `Phase::Solve`（1000 mCPU）：仅在实际 SMT 求解 / 变异 / 认证 / 阴影链期间持有，进入等待或队列阻塞前立即释放；
//!   - `Phase::Build`（1000 mCPU）：仅在 testcase 生成 + `as`/`ld` + ELF 校验期间持有；
//!   - `Phase::Simulate`（`sim_mcpu`，动态追踪实测 `dut_cpu_cores()` EMA，下限 `max(1000, ceil(min_cpu_percent / 100) * 1000)`）：
//!     仅在实际运行 DUT + Ref 仿真期间持有。
//! - 严格 Drain-First 优先级（`Simulate > Build > Solve`）+ 反饥饿保底 + 高水位背压 + 单槽保底 + 原子交接防超配。
//! - 手动覆盖（`producers` / `workers`）与自动预算（`core_budget`）及 `ctrl.toml` 热重载均在同一 `SharedCorePool` 上执行。

use crossbeam::channel::{Receiver, Sender};
use isla_lib::log;
use serde::Deserialize;
use serde_json::{json, Value};
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime};

pub(super) const MCPU_PER_CORE: usize = 1000;
const MAX_CORES_PER_SLOT: f64 = 64.0;
const MAX_SIM_MCPU: usize = 64 * MCPU_PER_CORE;
const EMA_ALPHA: f64 = 0.2;
const HOST_AVAIL_EMA_ALPHA: f64 = 0.3;
const MIN_OBS_SECS: f64 = 1e-4;
const CONTROL_POLL_INTERVAL: Duration = Duration::from_secs(1);
const HOST_POLL_INTERVAL: Duration = Duration::from_secs(2);
pub(super) const MIN_CPU_GUARD_WALL_SECS: f64 = 3.0;
pub(super) const MIN_CPU_GUARD_CONSECUTIVE_LIMIT: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Phase {
    Solve,
    Build,
    Simulate,
}

#[derive(Debug)]
pub(super) enum AcquireOutcome {
    Acquired(CoreLease),
    TimedOut,
    Closed,
}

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

fn update_ema(slot: &mut Option<f64>, obs_secs: f64) {
    let obs = obs_secs.max(MIN_OBS_SECS);
    *slot = Some(match *slot {
        None => obs,
        Some(prev) => EMA_ALPHA * obs + (1.0 - EMA_ALPHA) * prev,
    });
}

fn sim_mcpu_floor_for(min_cpu_percent: Option<f64>) -> usize {
    match min_cpu_percent {
        Some(pct) if pct.is_finite() && pct > 0.0 => {
            ((pct / 100.0).ceil().clamp(1.0, MAX_CORES_PER_SLOT) as usize) * MCPU_PER_CORE
        }
        _ => MCPU_PER_CORE,
    }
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

struct PoolState {
    mode: ControlMode,
    budget_mcpu: usize,
    user_budget_cores: usize,
    solve_cap: Option<usize>,
    sim_cap: Option<usize>,
    sim_mcpu_ema: f64,
    sim_mcpu_floor: usize,
    min_cpu_percent: Option<f64>,
    active_solve: usize,
    active_build: usize,
    active_sim: usize,
    allocated_mcpu: usize,
    waiting_solve: usize,
    waiting_build: usize,
    waiting_sim: usize,
    ready_prepared: usize,
    ready_built: usize,
    initial_producers: Option<usize>,
    initial_workers: Option<usize>,
    solve_closed: bool,
    all_closed: bool,
    ema_produce_secs: Option<f64>,
    ema_execute_secs: Option<f64>,
    last_actual_self_cores: Option<f64>,
    ema_host_available_cores: Option<f64>,
    last_other_busy_cores: Option<f64>,
    wait_backpressure_nanos: u64,
    wait_sched_nanos: u64,
    sim_starved_nanos: u64,
    hot_reloads: u64,
    budget_core_seconds: f64,
    producer_core_seconds: f64,
    budget_last_ts: Instant,
}

impl PoolState {
    fn sim_mcpu(&self) -> usize {
        (self.sim_mcpu_ema.round() as usize).clamp(self.sim_mcpu_floor, MAX_SIM_MCPU)
    }

    fn max_sim_slots(&self) -> usize {
        if let Some(cap) = self.sim_cap {
            cap.max(1)
        } else {
            (self.budget_mcpu / self.sim_mcpu()).max(1)
        }
    }

    fn low_water(&self) -> usize {
        self.max_sim_slots().max(1)
    }

    fn high_water(&self) -> usize {
        (2 * self.max_sim_slots()).clamp(8, 64)
    }

    fn solve_reserve_mcpu(&self) -> usize {
        (self.budget_mcpu / 4).min(self.max_sim_slots() * MCPU_PER_CORE).max(MCPU_PER_CORE).min(self.budget_mcpu)
    }

    fn final_producers(&self) -> usize {
        self.solve_cap.or(self.initial_producers).unwrap_or_else(|| (self.budget_mcpu / MCPU_PER_CORE).max(1)).max(1)
    }

    fn final_workers(&self) -> usize {
        self.sim_cap.or(self.initial_workers).unwrap_or_else(|| self.max_sim_slots()).max(1)
    }

    fn is_closed(&self, phase: Phase) -> bool {
        self.all_closed || (phase == Phase::Solve && self.solve_closed)
    }

    fn pool_sizes(&self) -> (usize, usize, usize) {
        let budget_cores = (self.budget_mcpu / MCPU_PER_CORE).max(1);
        let sim_slots = self.max_sim_slots();
        let solve_threads = self.solve_cap.or(self.initial_producers).unwrap_or(budget_cores).max(1);
        let sim_threads = self.sim_cap.or(self.initial_workers).unwrap_or(sim_slots).max(1);
        let build_threads = match self.mode {
            ControlMode::AutoBalance => sim_threads.clamp(2, 8).min(budget_cores.max(1)),
            ControlMode::Manual => sim_threads.clamp(1, 8),
        };
        (solve_threads, build_threads, sim_threads)
    }

    fn settle_budget_core_seconds(&mut self, now: Instant) {
        let dt = now.saturating_duration_since(self.budget_last_ts).as_secs_f64();
        self.budget_core_seconds += dt * (self.user_budget_cores.max(1) as f64);
        self.producer_core_seconds += dt * (self.final_producers().max(1) as f64);
        self.budget_last_ts = now;
    }

    fn can_grant(&self, phase: Phase) -> Option<usize> {
        match phase {
            Phase::Simulate => {
                if self.sim_cap.is_some_and(|cap| self.active_sim >= cap) {
                    return None;
                }
                let need = self.sim_mcpu();
                // 单槽保底：即使 sim_mcpu > budget_mcpu，只要当前无活跃仿真且池已清空，允许 1 个仿真槽运行防止死锁。
                if need > self.budget_mcpu {
                    if self.active_sim == 0 && self.allocated_mcpu == 0 {
                        return Some(need);
                    }
                    return None;
                }
                if self.allocated_mcpu + need > self.budget_mcpu {
                    return None;
                }
                // 反饥饿保底：已有至少 1 个仿真槽在跑、队列低于低水位且有 Solve 在等待时，为 Solve 留出保底核。
                if self.active_sim >= 1
                    && self.waiting_solve > 0
                    && self.ready_prepared + self.ready_built < self.low_water()
                {
                    let solve_mcpu = self.active_solve * MCPU_PER_CORE;
                    let reserve = self.solve_reserve_mcpu();
                    if solve_mcpu < reserve {
                        let gap = reserve - solve_mcpu;
                        if self.allocated_mcpu + need + gap > self.budget_mcpu {
                            return None;
                        }
                    }
                }
                Some(need)
            }
            Phase::Build => {
                let need = MCPU_PER_CORE;
                if self.allocated_mcpu + need > self.budget_mcpu {
                    return None;
                }
                // Simulate 严格高于 Build：若有待满足的 Simulate 在等核，Build 不得抢占其所需配额。
                if self.waiting_sim > 0 && self.sim_cap.is_none_or(|cap| self.active_sim < cap) {
                    if self.budget_mcpu.saturating_sub(self.allocated_mcpu + need) < self.sim_mcpu() {
                        return None;
                    }
                }
                Some(need)
            }
            Phase::Solve => {
                if self.solve_cap.is_some_and(|cap| self.active_solve >= cap) {
                    return None;
                }
                // 高水位背压：prepared 队列满时暂停 Solve，将全部核让给 Build 与 Simulate。
                if self.ready_prepared >= self.high_water() {
                    return None;
                }
                let need = MCPU_PER_CORE;
                if self.allocated_mcpu + need > self.budget_mcpu {
                    return None;
                }
                let in_reserve = self.ready_prepared + self.ready_built < self.low_water()
                    && (self.active_solve * MCPU_PER_CORE) < self.solve_reserve_mcpu();
                if self.waiting_sim > 0 && self.sim_cap.is_none_or(|cap| self.active_sim < cap) {
                    // 至少保证首个保底仿真槽绝对优先。
                    if self.active_sim == 0 {
                        return None;
                    }
                    if !in_reserve && self.budget_mcpu.saturating_sub(self.allocated_mcpu + need) < self.sim_mcpu() {
                        return None;
                    }
                }
                if !in_reserve && self.waiting_build > 0 {
                    if self.budget_mcpu.saturating_sub(self.allocated_mcpu + need) < MCPU_PER_CORE {
                        return None;
                    }
                }
                Some(need)
            }
        }
    }

    fn inc_active(&mut self, phase: Phase, mcpu: usize) {
        self.allocated_mcpu += mcpu;
        match phase {
            Phase::Solve => self.active_solve += 1,
            Phase::Build => self.active_build += 1,
            Phase::Simulate => self.active_sim += 1,
        }
    }

    fn dec_active(&mut self, phase: Phase, mcpu: usize) {
        self.allocated_mcpu = self.allocated_mcpu.checked_sub(mcpu).expect("SharedCorePool allocated_mcpu 下溢");
        match phase {
            Phase::Solve => self.active_solve = self.active_solve.checked_sub(1).expect("active_solve 下溢"),
            Phase::Build => self.active_build = self.active_build.checked_sub(1).expect("active_build 下溢"),
            Phase::Simulate => self.active_sim = self.active_sim.checked_sub(1).expect("active_sim 下溢"),
        }
    }

    fn inc_waiting(&mut self, phase: Phase) {
        match phase {
            Phase::Solve => self.waiting_solve += 1,
            Phase::Build => self.waiting_build += 1,
            Phase::Simulate => self.waiting_sim += 1,
        }
    }

    fn dec_waiting(&mut self, phase: Phase) {
        match phase {
            Phase::Solve => self.waiting_solve = self.waiting_solve.checked_sub(1).expect("waiting_solve 下溢"),
            Phase::Build => self.waiting_build = self.waiting_build.checked_sub(1).expect("waiting_build 下溢"),
            Phase::Simulate => self.waiting_sim = self.waiting_sim.checked_sub(1).expect("waiting_sim 下溢"),
        }
    }

    fn apply_directive(&mut self, directive: ControlDirective) {
        self.settle_budget_core_seconds(Instant::now());
        match directive {
            ControlDirective::AutoBalance { core_budget } => {
                self.mode = ControlMode::AutoBalance;
                self.user_budget_cores = core_budget;
                self.budget_mcpu = core_budget * MCPU_PER_CORE;
                self.solve_cap = None;
                self.sim_cap = None;
                self.initial_producers = None;
                self.initial_workers = None;
            }
            ControlDirective::Manual { producers, workers } => {
                let next_p = producers.unwrap_or_else(|| self.final_producers()).max(1);
                let next_w = workers.unwrap_or_else(|| self.final_workers()).max(1);
                self.mode = ControlMode::Manual;
                self.solve_cap = Some(next_p);
                self.sim_cap = Some(next_w);
                self.user_budget_cores = next_p + next_w;
                self.budget_mcpu = next_p * MCPU_PER_CORE + next_w * self.sim_mcpu();
            }
        }
        self.hot_reloads += 1;
    }

    fn record_host_sample(&mut self, total_cpus: usize, total_busy_cores: f64, self_busy_cores: f64) {
        if total_cpus == 0 || !total_busy_cores.is_finite() || !self_busy_cores.is_finite() {
            return;
        }
        let total_cpus_f = total_cpus as f64;
        let total_busy = total_busy_cores.clamp(0.0, total_cpus_f);
        let self_busy = self_busy_cores.clamp(0.0, total_busy);
        let other_busy = (total_busy - self_busy).max(0.0);
        self.last_actual_self_cores = Some(self_busy);
        self.last_other_busy_cores = Some(other_busy);
        let raw_host_avail = (total_cpus_f - other_busy).max(0.0);
        let ema_avail = match self.ema_host_available_cores {
            None => raw_host_avail,
            Some(prev) => HOST_AVAIL_EMA_ALPHA * raw_host_avail + (1.0 - HOST_AVAIL_EMA_ALPHA) * prev,
        };
        self.ema_host_available_cores = Some(ema_avail);
    }

    fn summary_json(&self) -> Value {
        let mut obj = json!({
            "mode": self.mode.as_str(),
            "core_budget": self.user_budget_cores,
            "user_budget": self.user_budget_cores,
            "effective_budget": self.user_budget_cores,
            "budget_mcpu": self.budget_mcpu,
            "allocated_mcpu": self.allocated_mcpu,
            "sim_mcpu_ema": round3(self.sim_mcpu_ema),
            "active_solve": self.active_solve,
            "active_build": self.active_build,
            "active_sim": self.active_sim,
            "actual_self_cores": self.last_actual_self_cores.map(round3),
            "host_available_cores": self.ema_host_available_cores.map(round3),
            "other_busy_cores": self.last_other_busy_cores.map(round3),
            "final_producers": self.final_producers(),
            "final_workers": self.final_workers(),
            "hot_reloads": self.hot_reloads,
            "ema_produce_ms": self.ema_produce_secs.map(|s| round3(s * 1000.0)),
            "ema_execute_ms": self.ema_execute_secs.map(|s| round3(s * 1000.0)),
            "wait_backpressure_ms": round3(self.wait_backpressure_nanos as f64 / 1_000_000.0),
            "wait_sched_ms": round3(self.wait_sched_nanos as f64 / 1_000_000.0),
            "sim_starved_ms": round3(self.sim_starved_nanos as f64 / 1_000_000.0),
        });
        if let Some(min_cpu_percent) = self.min_cpu_percent {
            obj["min_cpu_percent"] = json!(min_cpu_percent);
        }
        obj
    }
}

/// 统一核令牌池：在单一锁下按 `Simulate > Build > Solve` 优先级分配 millicore 配额，并集成热重载与宿主机观测。
pub(super) struct SharedCorePool {
    state: Mutex<PoolState>,
    changed: Condvar,
    watcher: Mutex<Option<ControlWatcher>>,
    host_sampler: Mutex<HostLoadSampler>,
    worker_wakeup_tx: Sender<()>,
    worker_wakeup_rx: Receiver<()>,
    producer_spawn_tx: Sender<usize>,
    producer_spawn_rx: Receiver<usize>,
}

/// RAII 核租约：`Drop` 时原子归还 `mcpu` 并唤醒等待者，保证永不泄漏或瞬时超配。
pub(super) struct CoreLease {
    pool: Arc<SharedCorePool>,
    phase: Phase,
    mcpu: usize,
}

impl std::fmt::Debug for CoreLease {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CoreLease").field("phase", &self.phase).field("mcpu", &self.mcpu).finish()
    }
}

impl CoreLease {
    #[cfg(test)]
    pub(super) fn mcpu(&self) -> usize {
        self.mcpu
    }
}

impl Drop for CoreLease {
    fn drop(&mut self) {
        let mut state = self.pool.state.lock().unwrap_or_else(|poison| poison.into_inner());
        state.dec_active(self.phase, self.mcpu);
        self.pool.changed.notify_all();
    }
}

impl SharedCorePool {
    pub(super) fn new_auto(
        core_budget: usize,
        min_cpu_percent: Option<f64>,
        initial_producers: Option<usize>,
        initial_workers: Option<usize>,
        control_file: Option<PathBuf>,
    ) -> Arc<Self> {
        assert!(core_budget >= 1, "核心预算必须大于等于 1");
        let sim_floor = sim_mcpu_floor_for(min_cpu_percent);
        Self::from_state(
            PoolState {
                mode: ControlMode::AutoBalance,
                budget_mcpu: core_budget * MCPU_PER_CORE,
                user_budget_cores: core_budget,
                solve_cap: None,
                sim_cap: None,
                sim_mcpu_ema: sim_floor as f64,
                sim_mcpu_floor: sim_floor,
                min_cpu_percent,
                active_solve: 0,
                active_build: 0,
                active_sim: 0,
                allocated_mcpu: 0,
                waiting_solve: 0,
                waiting_build: 0,
                waiting_sim: 0,
                ready_prepared: 0,
                ready_built: 0,
                initial_producers,
                initial_workers,
                solve_closed: false,
                all_closed: false,
                ema_produce_secs: None,
                ema_execute_secs: None,
                last_actual_self_cores: None,
                ema_host_available_cores: None,
                last_other_busy_cores: None,
                wait_backpressure_nanos: 0,
                wait_sched_nanos: 0,
                sim_starved_nanos: 0,
                hot_reloads: 0,
                budget_core_seconds: 0.0,
                producer_core_seconds: 0.0,
                budget_last_ts: Instant::now(),
            },
            control_file,
        )
    }

    pub(super) fn new_manual(
        producers: usize,
        workers: usize,
        min_cpu_percent: Option<f64>,
        control_file: Option<PathBuf>,
    ) -> Arc<Self> {
        assert!(producers >= 1 && workers >= 1, "手动模式 producers 和 workers 必须大于等于 1");
        let sim_floor = sim_mcpu_floor_for(min_cpu_percent);
        let budget_mcpu = producers * MCPU_PER_CORE + workers * sim_floor;
        Self::from_state(
            PoolState {
                mode: ControlMode::Manual,
                budget_mcpu,
                user_budget_cores: producers + workers,
                solve_cap: Some(producers),
                sim_cap: Some(workers),
                sim_mcpu_ema: sim_floor as f64,
                sim_mcpu_floor: sim_floor,
                min_cpu_percent,
                active_solve: 0,
                active_build: 0,
                active_sim: 0,
                allocated_mcpu: 0,
                waiting_solve: 0,
                waiting_build: 0,
                waiting_sim: 0,
                ready_prepared: 0,
                ready_built: 0,
                initial_producers: Some(producers),
                initial_workers: Some(workers),
                solve_closed: false,
                all_closed: false,
                ema_produce_secs: None,
                ema_execute_secs: None,
                last_actual_self_cores: None,
                ema_host_available_cores: None,
                last_other_busy_cores: None,
                wait_backpressure_nanos: 0,
                wait_sched_nanos: 0,
                sim_starved_nanos: 0,
                hot_reloads: 0,
                budget_core_seconds: 0.0,
                producer_core_seconds: 0.0,
                budget_last_ts: Instant::now(),
            },
            control_file,
        )
    }

    fn from_state(state: PoolState, control_file: Option<PathBuf>) -> Arc<Self> {
        let (worker_wakeup_tx, worker_wakeup_rx) = crossbeam::channel::bounded(1);
        let (producer_spawn_tx, producer_spawn_rx) = crossbeam::channel::unbounded();
        let watcher = control_file.map(|path| ControlWatcher { path, last_checked: None, last_stamp: None });
        Arc::new(Self {
            state: Mutex::new(state),
            changed: Condvar::new(),
            watcher: Mutex::new(watcher),
            host_sampler: Mutex::new(HostLoadSampler::new()),
            worker_wakeup_tx,
            worker_wakeup_rx,
            producer_spawn_tx,
            producer_spawn_rx,
        })
    }

    /// 阻塞获取指定阶段的核租约；对应阶段关闭时立即返回 `None`。
    pub(super) fn acquire(self: &Arc<Self>, phase: Phase) -> Option<CoreLease> {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.is_closed(phase) {
            return None;
        }
        if let Some(mcpu) = state.can_grant(phase) {
            state.inc_active(phase, mcpu);
            return Some(CoreLease { pool: Arc::clone(self), phase, mcpu });
        }
        let wait_started = Instant::now();
        let backpressured = phase == Phase::Solve && state.ready_prepared >= state.high_water();
        state.inc_waiting(phase);
        while !state.is_closed(phase) {
            if let Some(mcpu) = state.can_grant(phase) {
                state.dec_waiting(phase);
                state.inc_active(phase, mcpu);
                if phase == Phase::Solve {
                    let nanos = wait_started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
                    if backpressured {
                        state.wait_backpressure_nanos = state.wait_backpressure_nanos.saturating_add(nanos);
                    } else {
                        state.wait_sched_nanos = state.wait_sched_nanos.saturating_add(nanos);
                    }
                }
                return Some(CoreLease { pool: Arc::clone(self), phase, mcpu });
            }
            state = self.changed.wait(state).unwrap_or_else(|poison| poison.into_inner());
        }
        state.dec_waiting(phase);
        None
    }

    /// 带超时的核租约获取，供空闲线程在等待超时后释放冷上下文。
    pub(super) fn acquire_timeout(self: &Arc<Self>, phase: Phase, timeout: Duration) -> AcquireOutcome {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.is_closed(phase) {
            return AcquireOutcome::Closed;
        }
        if let Some(mcpu) = state.can_grant(phase) {
            state.inc_active(phase, mcpu);
            return AcquireOutcome::Acquired(CoreLease { pool: Arc::clone(self), phase, mcpu });
        }
        let wait_started = Instant::now();
        let deadline = wait_started + timeout;
        let backpressured = phase == Phase::Solve && state.ready_prepared >= state.high_water();
        state.inc_waiting(phase);
        while !state.is_closed(phase) {
            if let Some(mcpu) = state.can_grant(phase) {
                state.dec_waiting(phase);
                state.inc_active(phase, mcpu);
                if phase == Phase::Solve {
                    let nanos = wait_started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
                    if backpressured {
                        state.wait_backpressure_nanos = state.wait_backpressure_nanos.saturating_add(nanos);
                    } else {
                        state.wait_sched_nanos = state.wait_sched_nanos.saturating_add(nanos);
                    }
                }
                return AcquireOutcome::Acquired(CoreLease { pool: Arc::clone(self), phase, mcpu });
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                state.dec_waiting(phase);
                if phase == Phase::Solve {
                    let nanos = wait_started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
                    if backpressured {
                        state.wait_backpressure_nanos = state.wait_backpressure_nanos.saturating_add(nanos);
                    } else {
                        state.wait_sched_nanos = state.wait_sched_nanos.saturating_add(nanos);
                    }
                }
                return AcquireOutcome::TimedOut;
            }
            let (next, wait_res) =
                self.changed.wait_timeout(state, remaining).unwrap_or_else(|poison| poison.into_inner());
            state = next;
            if wait_res.timed_out() && !state.is_closed(phase) && state.can_grant(phase).is_none() {
                state.dec_waiting(phase);
                if phase == Phase::Solve {
                    let nanos = wait_started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
                    if backpressured {
                        state.wait_backpressure_nanos = state.wait_backpressure_nanos.saturating_add(nanos);
                    } else {
                        state.wait_sched_nanos = state.wait_sched_nanos.saturating_add(nanos);
                    }
                }
                return AcquireOutcome::TimedOut;
            }
        }
        state.dec_waiting(phase);
        AcquireOutcome::Closed
    }

    /// 正常停止生产时仅关闭 `Phase::Solve` 入口并唤醒等待的生产者；`Build`/`Simulate` 继续在核预算内排空。
    pub(super) fn close_solve(&self) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if !state.solve_closed {
            state.solve_closed = true;
            self.changed.notify_all();
        }
    }

    /// 硬取消/超时/panic 时关闭全池并唤醒全部等待线程，保证停机绝不死锁。
    pub(super) fn cancel_all(&self) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        if !state.all_closed || !state.solve_closed {
            state.solve_closed = true;
            state.all_closed = true;
            self.changed.notify_all();
        }
    }

    /// 在池锁内采样 `prepared` 队列长度，避免锁外旧快照覆盖新空队列导致永久背压死锁。
    pub(super) fn refresh_ready_prepared(&self, sample_len: impl FnOnce() -> usize) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        let len = sample_len();
        let decreased = len < state.ready_prepared;
        state.ready_prepared = len;
        if decreased || len < state.high_water() {
            self.changed.notify_all();
        }
    }

    /// 在池锁内采样 `built` 队列长度，保持反饥饿水位统计与真实队列单调一致。
    pub(super) fn refresh_ready_built(&self, sample_len: impl FnOnce() -> usize) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        let len = sample_len();
        let decreased = len < state.ready_built;
        state.ready_built = len;
        if decreased {
            self.changed.notify_all();
        }
    }

    pub(super) fn record_sim_starved(&self, elapsed: Duration) {
        let nanos = elapsed.as_nanos().min(u64::MAX as u128) as u64;
        if nanos > 0 {
            let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
            state.sim_starved_nanos = state.sim_starved_nanos.saturating_add(nanos);
        }
    }

    pub(super) fn record_produce(&self, elapsed: Duration) {
        self.poll_control_file(false);
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        update_ema(&mut state.ema_produce_secs, elapsed.as_secs_f64());
    }

    pub(super) fn record_execute(&self, elapsed: Duration, dut_cpu_cores: Option<f64>) {
        self.poll_control_file(false);
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        update_ema(&mut state.ema_execute_secs, elapsed.as_secs_f64());
        if let Some(cores) = dut_cpu_cores.filter(|v| v.is_finite() && *v > 0.0) {
            let obs_mcpu = (cores * MCPU_PER_CORE as f64).clamp(state.sim_mcpu_floor as f64, MAX_SIM_MCPU as f64);
            let next_ema = (EMA_ALPHA * obs_mcpu + (1.0 - EMA_ALPHA) * state.sim_mcpu_ema)
                .clamp(state.sim_mcpu_floor as f64, MAX_SIM_MCPU as f64);
            state.sim_mcpu_ema = next_ema;
            if state.mode == ControlMode::Manual {
                let p = state.solve_cap.unwrap_or(1);
                let w = state.sim_cap.unwrap_or(1);
                state.budget_mcpu = p * MCPU_PER_CORE + w * state.sim_mcpu();
            }
            self.changed.notify_all();
        }
    }

    pub(super) fn reset_core_hours_clock(&self, started: Instant) {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        state.budget_core_seconds = 0.0;
        state.producer_core_seconds = 0.0;
        state.budget_last_ts = started;
    }

    pub(super) fn elapsed_core_hours(&self) -> f64 {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        state.settle_budget_core_seconds(Instant::now());
        state.budget_core_seconds / 3600.0
    }

    pub(super) fn elapsed_producer_core_hours(&self) -> f64 {
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        state.settle_budget_core_seconds(Instant::now());
        state.producer_core_seconds / 3600.0
    }

    /// 返回 `(solve_threads, build_threads, sim_threads)`。
    pub(super) fn initial_pool_sizes(&self) -> (usize, usize, usize) {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).pool_sizes()
    }

    pub(super) fn budget_cores(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).user_budget_cores
    }

    pub(super) fn max_sim_slots(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).max_sim_slots()
    }

    pub(super) fn high_water(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).high_water()
    }

    pub(super) fn final_producers(&self) -> usize {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).final_producers()
    }

    pub(super) fn worker_wakeup_rx(&self) -> &Receiver<()> {
        &self.worker_wakeup_rx
    }

    pub(super) fn producer_spawn_rx(&self) -> &Receiver<usize> {
        &self.producer_spawn_rx
    }

    fn poll_host_load(&self) {
        let sample = {
            let mut sampler = self.host_sampler.lock().unwrap_or_else(|poison| poison.into_inner());
            sampler.poll()
        };
        let Some((total_cpus, total_busy_cores, self_proc_cores)) = sample else {
            return;
        };
        let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        let sim_cores = (state.active_sim as f64) * (state.sim_mcpu_ema / MCPU_PER_CORE as f64);
        let self_estimated_cores = self_proc_cores + sim_cores;
        state.record_host_sample(total_cpus, total_busy_cores, self_estimated_cores);
    }

    /// 检查控制文件 `mtime` 并在变化时热重载；`force = false` 时顺带按 `HOST_POLL_INTERVAL` 周期采样宿主机负载。
    /// 读取、解析与指令应用均在 `watcher` 锁内串行化（严格单向锁序 `watcher -> state`），避免旧版本覆盖新版本。
    pub(super) fn poll_control_file(&self, force: bool) -> bool {
        if !force {
            self.poll_host_load();
        }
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
                let msg = format!("[FUZZ_HOT_RELOAD] 读取控制文件元信息失败 path={}: {err}", watcher.path.display());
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
        let content = match std::fs::read_to_string(&path) {
            Ok(text) => {
                watcher.last_stamp = Some(stamp);
                text
            }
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
            let mut state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
            state.apply_directive(directive);
            let (solve_threads, _build_threads, sim_slots) = state.pool_sizes();
            self.changed.notify_all();
            let _ = self.producer_spawn_tx.send(solve_threads);
            let _ = self.worker_wakeup_tx.try_send(());
            (
                state.mode,
                state.user_budget_cores,
                state.budget_mcpu,
                state.final_producers(),
                sim_slots,
                state.hot_reloads,
            )
        };
        drop(guard);
        let (mode, user_budget, budget_mcpu, producers, workers, hot_reloads) = applied;
        let msg = format!(
            "[FUZZ_HOT_RELOAD] path={} mode={} core_budget={} budget_mcpu={} producers={} workers={} hot_reloads={}",
            path.display(),
            mode.as_str(),
            user_budget,
            budget_mcpu,
            producers,
            workers,
            hot_reloads
        );
        log!(log::SYM_EXEC, &msg);
        eprintln!("{msg}");
        true
    }

    pub(super) fn summary_json(&self) -> Value {
        self.state.lock().unwrap_or_else(|poison| poison.into_inner()).summary_json()
    }

    #[cfg(test)]
    fn snapshot_counts(&self) -> (usize, usize, usize, usize) {
        let state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
        (state.active_solve, state.active_build, state.active_sim, state.allocated_mcpu)
    }

    #[cfg(test)]
    fn wait_for_waiters(&self, phase: Phase, expected: usize, timeout: Duration) -> bool {
        let deadline = Instant::now() + timeout;
        loop {
            let current = {
                let state = self.state.lock().unwrap_or_else(|poison| poison.into_inner());
                match phase {
                    Phase::Solve => state.waiting_solve,
                    Phase::Build => state.waiting_build,
                    Phase::Simulate => state.waiting_sim,
                }
            };
            if current >= expected {
                return true;
            }
            if Instant::now() >= deadline {
                return false;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn dut_cpu_parallelism_guard_checks_first_three_long_runs_only() {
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

        let mut passing = DutCpuParallelismGuard::new(350.0);
        assert_eq!(passing.observe(5.0, Some(100.0)), Ok(()));
        assert_eq!(passing.observe(4.2, Some(120.0)), Ok(()));
        assert_eq!(passing.observe(4.5, Some(350.0)), Ok(()));
        for _ in 0..10 {
            assert_eq!(passing.observe(8.0, Some(50.0)), Ok(()));
        }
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
    fn four_core_sim_uses_exact_millicore_remainder_without_floor_waste() {
        // 预算 10 核（10000 mCPU），4 核仿真（min_cpu_percent = 350% -> floor = 4000 mCPU）。
        // 2 个仿真槽占 8000 mCPU 后，剩余 2000 mCPU 应精确分配给 1 Build + 1 Solve，零余数核浪费。
        let pool = SharedCorePool::new_auto(10, Some(350.0), None, None, None);
        let sim1 = pool.acquire(Phase::Simulate).unwrap();
        let sim2 = pool.acquire(Phase::Simulate).unwrap();
        assert_eq!(sim1.mcpu(), 4000);
        assert_eq!(sim2.mcpu(), 4000);
        assert_eq!(pool.snapshot_counts(), (0, 0, 2, 8000));

        let build1 = pool.acquire(Phase::Build).unwrap();
        let solve1 = pool.acquire(Phase::Solve).unwrap();
        assert_eq!(build1.mcpu(), 1000);
        assert_eq!(solve1.mcpu(), 1000);
        assert_eq!(pool.snapshot_counts(), (1, 1, 2, 10_000));

        // 预算已满（10000/10000），再申请必须超时不超配。
        assert!(matches!(pool.acquire_timeout(Phase::Solve, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        assert!(matches!(pool.acquire_timeout(Phase::Simulate, Duration::from_millis(15)), AcquireOutcome::TimedOut));

        drop(solve1);
        drop(build1);
        drop(sim2);
        drop(sim1);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }

    #[test]
    fn empty_queue_lends_100_percent_cores_to_solve() {
        // 预算 6 核，4 核仿真配置下，当无 Build/Simulate 活跃与等待时，全部 6 核都可立即借给 Solve。
        let pool = SharedCorePool::new_auto(6, Some(350.0), None, None, None);
        assert_eq!(pool.initial_pool_sizes(), (6, 2, 1));
        let leases: Vec<_> = (0..6).map(|_| pool.acquire(Phase::Solve).unwrap()).collect();
        assert_eq!(pool.snapshot_counts(), (6, 0, 0, 6000));
        assert!(matches!(pool.acquire_timeout(Phase::Solve, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        drop(leases);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }

    #[test]
    fn high_water_backpressure_pauses_solve_and_gives_all_cores_to_build_and_sim() {
        let pool = SharedCorePool::new_auto(8, Some(350.0), None, None, None);
        let hw = pool.high_water();
        assert_eq!(hw, 8);
        pool.refresh_ready_prepared(|| hw);

        // prepared 达到高水位时，Solve 被背压阻塞。
        assert!(matches!(pool.acquire_timeout(Phase::Solve, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        // Build 与 Simulate 不受背压阻塞，可占满 8 核（2 * 4000 mCPU）。
        let sim1 = pool.acquire(Phase::Simulate).unwrap();
        let sim2 = pool.acquire(Phase::Simulate).unwrap();
        assert_eq!(pool.snapshot_counts(), (0, 0, 2, 8000));
        drop(sim2);
        let build1 = pool.acquire(Phase::Build).unwrap();
        assert_eq!(pool.snapshot_counts(), (0, 1, 1, 5000));

        // 队列消费下降后，Solve 立即解除背压。
        pool.refresh_ready_prepared(|| hw - 1);
        let solve1 = pool.acquire(Phase::Solve).unwrap();
        assert_eq!(pool.snapshot_counts(), (1, 1, 1, 6000));
        drop(solve1);
        drop(build1);
        drop(sim1);
    }

    #[test]
    fn single_slot_floor_prevents_deadlock_when_sim_exceeds_budget() {
        // 预算 2 核（2000 mCPU），4 核仿真（4000 mCPU）：仍允许至多 1 个仿真槽运行且绝不并发第 2 个。
        let pool = SharedCorePool::new_auto(2, Some(350.0), None, None, None);
        let sim1 = pool.acquire(Phase::Simulate).unwrap();
        assert_eq!(sim1.mcpu(), 4000);
        assert_eq!(pool.snapshot_counts(), (0, 0, 1, 4000));
        assert!(matches!(pool.acquire_timeout(Phase::Simulate, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        assert!(matches!(pool.acquire_timeout(Phase::Solve, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        drop(sim1);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }

    #[test]
    fn atomic_handover_never_oversubscribes_under_concurrency() {
        let pool = SharedCorePool::new_auto(8, Some(350.0), None, None, None);
        let oversubscribed = Arc::new(AtomicUsize::new(0));
        let completed = Arc::new(AtomicUsize::new(0));
        let mut handles = Vec::new();
        for i in 0..8 {
            let pool = Arc::clone(&pool);
            let oversubscribed = Arc::clone(&oversubscribed);
            let completed = Arc::clone(&completed);
            handles.push(std::thread::spawn(move || {
                let phase = match i % 3 {
                    0 => Phase::Simulate,
                    1 => Phase::Build,
                    _ => Phase::Solve,
                };
                for _ in 0..20 {
                    let lease = pool.acquire(phase).unwrap();
                    let (_, _, _, alloc) = pool.snapshot_counts();
                    if alloc > 8000 {
                        oversubscribed.fetch_add(1, Ordering::SeqCst);
                    }
                    completed.fetch_add(1, Ordering::SeqCst);
                    std::thread::yield_now();
                    drop(lease);
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
        assert_eq!(completed.load(Ordering::SeqCst), 160);
        assert_eq!(oversubscribed.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn hot_reload_switches_budget_manual_and_ignores_invalid_toml() {
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let control_path = std::env::temp_dir().join(format!("isla-core-pool-ctrl-{nonce}.toml"));
        let pool = SharedCorePool::new_auto(8, None, None, None, Some(control_path.clone()));
        assert_eq!(pool.budget_cores(), 8);

        // 1. 热扩容 core_budget = 16
        std::fs::write(&control_path, "core_budget = 16\n").unwrap();
        assert_eq!(pool.poll_control_file(true), true);
        assert_eq!(pool.budget_cores(), 16);
        assert_eq!(pool.summary_json()["mode"], "auto");
        assert_eq!(pool.summary_json()["hot_reloads"], 1);
        assert_eq!(pool.producer_spawn_rx().try_recv(), Ok(16));

        // 2. 切手动 producers = 3, workers = 5
        std::fs::write(&control_path, "producers = 3\nworkers = 5\n").unwrap();
        assert_eq!(pool.poll_control_file(true), true);
        assert_eq!(pool.budget_cores(), 8);
        assert_eq!(pool.summary_json()["mode"], "manual");
        assert_eq!(pool.summary_json()["final_producers"], 3);
        assert_eq!(pool.summary_json()["final_workers"], 5);
        assert_eq!(pool.summary_json()["hot_reloads"], 2);

        // 3. 非法配置被忽略，保持原状态
        std::fs::write(&control_path, "core_budget = 1\n").unwrap();
        assert_eq!(pool.poll_control_file(true), false);
        assert_eq!(pool.summary_json()["mode"], "manual");
        assert_eq!(pool.summary_json()["hot_reloads"], 2);

        let _ = std::fs::remove_file(&control_path);
    }

    #[test]
    fn close_unblocks_all_waiting_phases_without_deadlock() {
        let pool = SharedCorePool::new_auto(4, Some(350.0), None, None, None);
        let holder = pool.acquire(Phase::Simulate).unwrap();
        let mut waiters = Vec::new();
        for phase in [Phase::Simulate, Phase::Build, Phase::Solve] {
            let p = Arc::clone(&pool);
            waiters.push(std::thread::spawn(move || p.acquire(phase).is_none()));
        }
        assert!(pool.wait_for_waiters(Phase::Simulate, 1, Duration::from_secs(2)));
        assert!(pool.wait_for_waiters(Phase::Build, 1, Duration::from_secs(2)));
        assert!(pool.wait_for_waiters(Phase::Solve, 1, Duration::from_secs(2)));

        pool.cancel_all();
        for handle in waiters {
            assert_eq!(handle.join().unwrap(), true);
        }
        drop(holder);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }

    #[test]
    fn refresh_ready_prepared_serializes_length_sampling_under_pool_lock() {
        let pool = SharedCorePool::new_auto(8, Some(350.0), None, None, None);
        let hw = pool.high_water();
        assert_eq!(hw, 8);
        let (tx, rx) = crossbeam::channel::bounded::<usize>(hw);
        for i in 0..hw {
            tx.send(i).unwrap();
        }
        pool.refresh_ready_prepared(|| tx.len());
        assert!(matches!(pool.acquire_timeout(Phase::Solve, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        // 排空队列并在池锁内重采样，绝不被过期快照覆盖导致永久背压。
        while rx.try_recv().is_ok() {}
        pool.refresh_ready_prepared(|| rx.len());
        let lease = pool.acquire(Phase::Solve).unwrap();
        assert_eq!(lease.mcpu(), 1000);
        drop(lease);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }

    #[test]
    fn close_solve_keeps_build_and_sim_within_budget_while_unblocking_solve() {
        // 预算 8 核（4 核仿真）：正常停止生产只关闭 Solve，排空期间 Build/Simulate 仍严格受 8 核预算约束。
        let pool = SharedCorePool::new_auto(8, Some(350.0), Some(10), Some(3), None);
        assert_eq!(pool.initial_pool_sizes(), (10, 3, 3));
        let sim1 = pool.acquire(Phase::Simulate).unwrap();
        let sim2 = pool.acquire(Phase::Simulate).unwrap();
        assert_eq!(pool.snapshot_counts(), (0, 0, 2, 8000));

        let p = Arc::clone(&pool);
        let solve_waiter = std::thread::spawn(move || p.acquire(Phase::Solve).is_none());
        assert!(pool.wait_for_waiters(Phase::Solve, 1, Duration::from_secs(2)));

        pool.close_solve();
        assert_eq!(solve_waiter.join().unwrap(), true);
        // 此时预算已满（8000/8000），排空中的 Simulate/Build 依然被阻塞，绝不绕过核预算！
        assert!(matches!(pool.acquire_timeout(Phase::Simulate, Duration::from_millis(15)), AcquireOutcome::TimedOut));
        assert!(matches!(pool.acquire_timeout(Phase::Build, Duration::from_millis(15)), AcquireOutcome::TimedOut));

        drop(sim2);
        // 归还 4000 mCPU 后，排空中的 Build/Simulate 正常获取租约，Solve 仍保持关闭。
        let build = pool.acquire(Phase::Build).unwrap();
        assert_eq!(pool.snapshot_counts(), (0, 1, 1, 5000));
        assert!(pool.acquire(Phase::Solve).is_none());
        drop(build);
        drop(sim1);
        assert_eq!(pool.snapshot_counts(), (0, 0, 0, 0));
    }
}
