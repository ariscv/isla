//! 依据主 Z3 的分配估算和进程驻留内存回收引擎持有的缓存。
use crate::config::PathMergeMemoryConfig;
#[cfg(all(target_os = "linux", target_env = "gnu"))]
use crate::log;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

const MIB: u64 = 1024 * 1024;
static BASELINE_RSS_BYTES: AtomicU64 = AtomicU64::new(0);

/// RAII 常驻基线 RSS 守卫：进入作用域时记录当前进程常驻 RSS，离开（含 panic 展开）时恢复旧值。
pub struct BaselineRssGuard {
    prev: u64,
}

impl Drop for BaselineRssGuard {
    fn drop(&mut self) {
        BASELINE_RSS_BYTES.store(self.prev, Ordering::Relaxed);
    }
}

/// 记录常驻只读数据（如多子句 DAG / `ShadowCatalog`）加载完毕后的进程基线 RSS，
/// 返回 RAII 守卫确保退出或异常展开时自动恢复旧基线，不污染同进程后续调用或并发单测。
pub fn enter_baseline_rss() -> BaselineRssGuard {
    let rss = process_rss_bytes();
    let prev = BASELINE_RSS_BYTES.swap(rss, Ordering::Relaxed);
    BaselineRssGuard { prev }
}

pub fn baseline_rss_bytes() -> u64 {
    BASELINE_RSS_BYTES.load(Ordering::Relaxed)
}

impl PathMergeMemoryConfig {
    pub(crate) fn under_pressure(self, bytes: u64) -> bool {
        self.budget_mb != 0 && u128::from(bytes) >= u128::from(self.budget_mb) * u128::from(MIB)
    }

    pub(crate) fn idle_cache_timeout(self, bytes: u64) -> Option<Duration> {
        (self.budget_mb == 0 || self.under_pressure(bytes)).then(|| Duration::from_millis(self.cache_idle_ms))
    }

    pub(crate) fn recycle_worker(self, bytes: u64, jobs: usize) -> bool {
        jobs >= self.cache_jobs && (self.budget_mb == 0 || self.under_pressure(bytes))
    }
}

#[cfg(test)]
thread_local! {
    pub(crate) static TEST_ESTIMATED_BYTES: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    pub(super) static TEST_SAMPLES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

// 网格会话可能在工作线程中释放。只在独立测试进程中开启跨线程记录。
#[cfg(all(test, has_bitwuzla))]
pub(super) static TEST_RECLAIM_EVENTS: std::sync::Mutex<Option<Vec<&'static str>>> = std::sync::Mutex::new(None);

#[cfg(all(test, has_bitwuzla))]
pub(super) fn record_reclaim_event(event: &'static str) {
    if let Some(events) = TEST_RECLAIM_EVENTS.lock().unwrap().as_mut() {
        events.push(event);
    }
}

#[cfg(target_os = "linux")]
pub(super) fn process_rss_bytes() -> u64 {
    static PAGE_SIZE: std::sync::LazyLock<u64> = std::sync::LazyLock::new(|| {
        let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(size > 0, "无法获取系统页大小");
        size as u64
    });
    let statm = std::fs::read_to_string("/proc/self/statm").expect("无法读取进程内存统计");
    parse_statm_rss_bytes(&statm, *PAGE_SIZE)
}

#[cfg(target_os = "linux")]
fn parse_statm_rss_bytes(statm: &str, page_size: u64) -> u64 {
    let pages: u64 = statm.split_ascii_whitespace().nth(1).expect("缺少驻留页数").parse().expect("驻留页数无效");
    pages * page_size
}

#[cfg(not(target_os = "linux"))]
fn process_rss_bytes() -> u64 {
    0
}

pub(super) struct MemorySample {
    pub(super) z3_bytes: u64,
    pub(super) rss_bytes: u64,
    #[cfg(test)]
    from_test_override: bool,
}

pub(super) fn effective_pressure_bytes(sample: &MemorySample, baseline_rss: u64) -> u64 {
    let rss_delta = sample.rss_bytes.saturating_sub(baseline_rss);
    sample.z3_bytes.max(rss_delta)
}

impl MemorySample {
    pub(super) fn current() -> Self {
        #[cfg(test)]
        {
            TEST_SAMPLES.set(TEST_SAMPLES.get() + 1);
            if let Some(bytes) = TEST_ESTIMATED_BYTES.get() {
                return Self { z3_bytes: 0, rss_bytes: bytes, from_test_override: true };
            }
        }
        Self {
            z3_bytes: unsafe { z3_sys::Z3_get_estimated_alloc_size() },
            rss_bytes: process_rss_bytes(),
            #[cfg(test)]
            from_test_override: false,
        }
    }

    pub(super) fn estimated_bytes(&self) -> u64 {
        #[cfg(test)]
        if self.from_test_override {
            return self.z3_bytes.max(self.rss_bytes);
        }
        let baseline = BASELINE_RSS_BYTES.load(Ordering::Relaxed);
        effective_pressure_bytes(self, baseline)
    }
}

pub(crate) fn estimated_bytes() -> u64 {
    MemorySample::current().estimated_bytes()
}

pub(super) fn trim_process_heap(memory: PathMergeMemoryConfig, native_bytes: u64, source: &'static str) {
    #[cfg(all(test, has_bitwuzla))]
    record_reclaim_event(source);
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use std::sync::Mutex;
        use std::time::Instant;
        static LAST: Mutex<Option<Instant>> = Mutex::new(None);
        trim_if_due(&LAST, Instant::now(), native_bytes, memory, source);
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    let _ = (memory, native_bytes, source);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub(super) fn trim_if_due(
    last: &std::sync::Mutex<Option<std::time::Instant>>,
    now: std::time::Instant,
    native_bytes: u64,
    memory: PathMergeMemoryConfig,
    source: &'static str,
) -> bool {
    const DEFAULT_THRESHOLD_MIB: u64 = 8192;
    let pressure = if memory.budget_mb == 0 {
        native_bytes >= DEFAULT_THRESHOLD_MIB * MIB
    } else {
        memory.under_pressure(native_bytes)
    };
    if !pressure {
        return false;
    }
    let mut previous = last.lock().expect("进程堆回收时钟锁已中毒");
    if previous.is_some_and(|time| now.saturating_duration_since(time) < Duration::from_secs(memory.trim_interval_secs))
    {
        return false;
    }
    *previous = Some(now);
    let mut before = None;
    crate::if_logging!(log::MEMORY, {
        before = Some((process_rss_bytes(), unsafe { z3_sys::Z3_get_estimated_alloc_size() }));
    });
    // 持锁直到调用结束，间隔为零时也只允许一次回收在执行。
    let result = unsafe { libc::malloc_trim(0) };
    drop(previous);
    if let Some((rss_before, z3_bytes)) = before {
        crate::log!(
            log::MEMORY,
            format_args!(
                "宿主堆回收 source={source} rss_before_bytes={rss_before} rss_after_bytes={} z3_bytes={z3_bytes} \
                 trigger_bytes={native_bytes} threshold_mib={} budget_mib={} interval_secs={} malloc_trim={result}",
                process_rss_bytes(),
                if memory.budget_mb == 0 { DEFAULT_THRESHOLD_MIB } else { memory.budget_mb },
                memory.budget_mb,
                memory.trim_interval_secs,
            )
        );
    }
    true
}

#[test]
fn estimated_bytes_override_is_thread_local() {
    assert_eq!(TEST_ESTIMATED_BYTES.replace(Some(0)), None);
    assert_eq!(estimated_bytes(), 0);
    std::thread::spawn(|| {
        assert_eq!(TEST_ESTIMATED_BYTES.replace(Some(17)), None);
        assert_eq!(estimated_bytes(), 17);
    })
    .join()
    .unwrap();
    assert_eq!(estimated_bytes(), 0);
    assert_eq!(TEST_ESTIMATED_BYTES.take(), Some(0));
}

#[cfg(target_os = "linux")]
#[test]
fn process_rss_counts_resident_pages() {
    let bytes = process_rss_bytes();
    assert_ne!(bytes, 0);
    assert_eq!(bytes % unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as u64, 0);
}

#[cfg(target_os = "linux")]
#[test]
fn statm_rss_uses_resident_pages_and_system_page_size() {
    assert_eq!(parse_statm_rss_bytes("2000000 1048577 42 0 0 0 0\n", 4_096), 4_294_971_392);
    assert_eq!(parse_statm_rss_bytes("90000\t65537 17 0 0 0 0\n", 65_536), 4_295_032_832);
}

#[test]
fn estimated_bytes_uses_larger_of_z3_and_rss() {
    let s1 = MemorySample { z3_bytes: 5_000_000_000, rss_bytes: 4_294_971_392, from_test_override: false };
    let s2 = MemorySample { z3_bytes: 3_000_000_000, rss_bytes: 4_295_032_832, from_test_override: false };
    assert_eq!(effective_pressure_bytes(&s1, 0), 5_000_000_000);
    assert_eq!(effective_pressure_bytes(&s2, 0), 4_295_032_832);
}

#[test]
fn baseline_rss_deduction_avoids_false_recycle_and_restores_on_drop() {
    let baseline = 10 * 1024 * MIB;
    let cfg = PathMergeMemoryConfig { budget_mb: 4096, cache_jobs: 16, cache_idle_ms: 1000, trim_interval_secs: 60 };
    // 纯函数验证，不修改全局静态状态，彻底避免并行测试互污染。
    let ok_sample = MemorySample { z3_bytes: 512 * MIB, rss_bytes: 11 * 1024 * MIB, from_test_override: false };
    assert_eq!(effective_pressure_bytes(&ok_sample, baseline), 1024 * MIB);
    assert_eq!(cfg.under_pressure(effective_pressure_bytes(&ok_sample, baseline)), false);
    let over_delta = MemorySample { z3_bytes: 512 * MIB, rss_bytes: 14 * 1024 * MIB, from_test_override: false };
    assert_eq!(effective_pressure_bytes(&over_delta, baseline), 4096 * MIB);
    assert_eq!(cfg.under_pressure(effective_pressure_bytes(&over_delta, baseline)), true);
    let over_z3 = MemorySample { z3_bytes: 4096 * MIB, rss_bytes: 11 * 1024 * MIB, from_test_override: false };
    assert_eq!(cfg.under_pressure(effective_pressure_bytes(&over_z3, baseline)), true);

    // 验证 RAII 守卫在作用域结束后精确恢复旧基线，且 TEST_ESTIMATED_BYTES 不受全局基线扣除影响。
    let before = baseline_rss_bytes();
    {
        let _guard = enter_baseline_rss();
        assert_eq!(TEST_ESTIMATED_BYTES.replace(Some(12345)), None);
        assert_eq!(estimated_bytes(), 12345);
        assert_eq!(TEST_ESTIMATED_BYTES.take(), Some(12345));
    }
    assert_eq!(baseline_rss_bytes(), before);
}
