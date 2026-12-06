//! 依据进程内 Z3 的分配估算回收引擎持有的缓存。
use crate::config::PathMergeMemoryConfig;
use std::time::Duration;

const MIB: u64 = 1024 * 1024;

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
}

pub(crate) fn estimated_bytes() -> u64 {
    #[cfg(test)]
    if let Some(bytes) = TEST_ESTIMATED_BYTES.get() {
        return bytes;
    }
    unsafe { z3_sys::Z3_get_estimated_alloc_size() }
}

pub(super) fn trim_process_heap(memory: PathMergeMemoryConfig, native_bytes: u64) {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use std::sync::Mutex;
        use std::time::Instant;
        static LAST: Mutex<Option<Instant>> = Mutex::new(None);
        trim_if_due(&LAST, Instant::now(), native_bytes, memory);
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    let _ = (memory, native_bytes);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub(super) fn trim_if_due(
    last: &std::sync::Mutex<Option<std::time::Instant>>,
    now: std::time::Instant,
    native_bytes: u64,
    memory: PathMergeMemoryConfig,
) -> bool {
    let pressure = if memory.budget_mb == 0 { native_bytes >= 8192 * MIB } else { memory.under_pressure(native_bytes) };
    if !pressure {
        return false;
    }
    let mut previous = last.lock().expect("进程堆回收时钟锁已中毒");
    if previous.is_some_and(|time| now.saturating_duration_since(time) < Duration::from_secs(memory.trim_interval_secs))
    {
        return false;
    }
    *previous = Some(now);
    // 持锁直到调用结束，间隔为零时也只允许一次回收在执行。
    unsafe { libc::malloc_trim(0) };
    true
}
