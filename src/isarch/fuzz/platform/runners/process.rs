//! 差分进程的超时、取消与进程组回收。
use crate::isarch::fuzz::difftest::cancelled_requested;
use serde_json::{json, Value};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::{Child, Command, ExitStatus};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    OnceLock,
};
use std::time::{Duration, Instant};

fn clock_ticks_per_second() -> u64 {
    static CLK_TCK: OnceLock<u64> = OnceLock::new();
    *CLK_TCK.get_or_init(|| {
        let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
        u64::try_from(ticks).ok().filter(|&v| v > 0).unwrap_or(100)
    })
}

fn single_process_cpu_ticks(pid: i32) -> Result<Option<(u64, u64)>, std::io::Error> {
    let stat = match std::fs::read_to_string(format!("/proc/{pid}/stat")) {
        Ok(stat) => stat,
        Err(error) if is_process_gone(&error) => return Ok(None),
        Err(error) => return Err(error),
    };
    let invalid = || std::io::Error::new(std::io::ErrorKind::InvalidData, format!("解析 /proc/{pid}/stat 失败"));
    // 进程名 comm 可能包含空格或括号，必须从最后一个 ')' 之后解析字段（第 3 项 state 对应索引 0）。
    let after_comm = stat.rsplit_once(')').ok_or_else(invalid)?.1;
    let mut fields = after_comm.split_whitespace();
    let utime = fields.nth(11).ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?;
    let stime = fields.next().ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?;
    let cutime = fields.next().ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?;
    let cstime = fields.next().ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?;
    // 第 20 项 num_threads 位于 cstime（第 17 项）之后第 3 个字段（索引跳过 priority/nice）。
    let num_threads = fields.nth(2).ok_or_else(invalid)?.parse::<u64>().map_err(|_| invalid())?.max(1);
    Ok(Some((utime.saturating_add(stime).saturating_add(cutime).saturating_add(cstime), num_threads)))
}

/// 统计子进程及其整个后代进程树按峰值活跃线程数折算的 CPU 时间（用户态 + 内核态），
/// 既避免多线程仿真器（如默认 EMU_THREADS=4）按总核时被提前截断，也避免退出析构回收工作线程时分母回落导致误判超时。
fn process_tree_cpu_time(
    root_pid: i32,
    peak_threads: &mut u64,
    observed_descendants: &mut Vec<i32>,
) -> Result<Option<Duration>, std::io::Error> {
    let mut pids = vec![root_pid];
    let desc_result = descendants(root_pid, &mut pids);
    for &pid in &pids {
        if pid != root_pid && !observed_descendants.contains(&pid) {
            observed_descendants.push(pid);
        }
    }
    desc_result?;
    let mut total_ticks = 0u64;
    let mut current_threads = 0u64;
    let mut any = false;
    for pid in pids {
        if let Some((ticks, threads)) = single_process_cpu_ticks(pid)? {
            total_ticks = total_ticks.saturating_add(ticks);
            current_threads = current_threads.saturating_add(threads);
            any = true;
        }
    }
    if !any {
        return Ok(None);
    }
    *peak_threads = (*peak_threads).max(current_threads).max(1);
    let clk_tck = u128::from(clock_ticks_per_second());
    let divisor = clk_tck.saturating_mul(u128::from(*peak_threads));
    let nanos = u128::from(total_ticks).saturating_mul(1_000_000_000) / divisor;
    Ok(Some(Duration::from_nanos(u64::try_from(nanos).unwrap_or(u64::MAX))))
}

fn is_process_gone(error: &std::io::Error) -> bool {
    error.kind() == std::io::ErrorKind::NotFound || error.raw_os_error() == Some(libc::ESRCH)
}

// 子进程可能自行 setsid；只杀 worker 所在进程组不能覆盖 emu。
// 发现后代 PID 后立即登记再递归枚举；仅忽略进程/线程消失导致的 NotFound/ESRCH，
// 其余 I/O 错误保留首次错误并继续枚举其余已知后代。
fn descendants(pid: i32, out: &mut Vec<i32>) -> Result<(), std::io::Error> {
    let tasks = match std::fs::read_dir(format!("/proc/{pid}/task")) {
        Ok(tasks) => tasks,
        Err(error) if is_process_gone(&error) => return Ok(()),
        Err(error) => return Err(error),
    };
    let mut first_error: Option<std::io::Error> = None;
    for task in tasks {
        let task = match task {
            Ok(task) => task,
            Err(error) if is_process_gone(&error) => continue,
            Err(error) => {
                first_error.get_or_insert(error);
                continue;
            }
        };
        let path = task.path().join("children");
        match std::fs::read_to_string(path) {
            Ok(children) => {
                for child in children.split_whitespace() {
                    if let Ok(child) = child.parse::<i32>() {
                        if !out.contains(&child) {
                            out.push(child);
                            if let Err(error) = descendants(child, out) {
                                first_error.get_or_insert(error);
                            }
                        }
                    }
                }
            }
            Err(error) if is_process_gone(&error) => {}
            Err(error) => {
                first_error.get_or_insert(error);
            }
        }
    }
    match first_error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// RAII 进程组回收守卫：任何错误返回或异常展开时，确保杀死已知后代、进程组并完成 `wait`。
struct ChildGuard {
    child: Option<Child>,
    known_descendants: Vec<i32>,
}

impl ChildGuard {
    fn new(child: Child) -> Self {
        Self { child: Some(child), known_descendants: Vec::new() }
    }

    fn record_descendants(&mut self, pids: &[i32]) {
        let root_pid = self.child.as_ref().map(|c| c.id() as i32);
        for &pid in pids {
            if Some(pid) != root_pid && !self.known_descendants.contains(&pid) {
                self.known_descendants.push(pid);
            }
        }
    }

    fn disarm(&mut self) {
        self.child = None;
        self.known_descendants.clear();
    }

    /// 停止并回收子进程、已知后代与进程组；仅在确认直接子进程已回收后解除守卫。
    fn stop_and_reap(&mut self) -> Result<(ExitStatus, Option<f64>), String> {
        let child = self.child.as_mut().expect("子进程句柄已被回收");
        let (result, reaped) = stop_process_inner(child, &self.known_descendants);
        if reaped {
            self.disarm();
        }
        result
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let pid = child.id() as i32;
            let mut owned = Vec::new();
            let _ = descendants(pid, &mut owned);
            for dpid in std::mem::take(&mut self.known_descendants) {
                if !owned.contains(&dpid) {
                    owned.push(dpid);
                }
            }
            for dpid in &owned {
                unsafe {
                    libc::kill(*dpid, libc::SIGKILL);
                }
            }
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
                libc::kill(pid, libc::SIGKILL);
            }
            let _ = child.wait();
            let started = Instant::now();
            for dpid in owned {
                loop {
                    let result = unsafe { libc::waitpid(dpid, std::ptr::null_mut(), libc::WNOHANG) };
                    if result == dpid || result == -1 || started.elapsed() >= Duration::from_secs(2) {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
            }
        }
    }
}

fn rusage_cpu_secs(usage: &libc::rusage) -> f64 {
    let user = usage.ru_utime.tv_sec as f64 + (usage.ru_utime.tv_usec as f64) * 1e-6;
    let sys = usage.ru_stime.tv_sec as f64 + (usage.ru_stime.tv_usec as f64) * 1e-6;
    (user + sys).max(0.0)
}

#[cfg(unix)]
fn try_wait4(pid: i32) -> Result<Option<(ExitStatus, Option<f64>)>, std::io::Error> {
    let mut raw_status: libc::c_int = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    loop {
        let rc = unsafe { libc::wait4(pid, &mut raw_status, libc::WNOHANG, usage.as_mut_ptr()) };
        if rc == 0 {
            return Ok(None);
        }
        if rc == pid {
            let usage = unsafe { usage.assume_init() };
            return Ok(Some((ExitStatus::from_raw(raw_status), Some(rusage_cpu_secs(&usage)))));
        }
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        return Err(err);
    }
}

#[cfg(unix)]
fn wait4_blocking(pid: i32) -> Result<(ExitStatus, Option<f64>), std::io::Error> {
    let mut raw_status: libc::c_int = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    loop {
        let rc = unsafe { libc::wait4(pid, &mut raw_status, 0, usage.as_mut_ptr()) };
        if rc == pid {
            let usage = unsafe { usage.assume_init() };
            return Ok((ExitStatus::from_raw(raw_status), Some(rusage_cpu_secs(&usage))));
        }
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() == Some(libc::EINTR) {
            continue;
        }
        return Err(err);
    }
}

fn stop_process_inner(
    child: &mut std::process::Child,
    known_descendants: &[i32],
) -> (Result<(ExitStatus, Option<f64>), String>, bool) {
    let pid = child.id() as i32;
    let mut owned = Vec::new();
    let enum_error = descendants(pid, &mut owned).err();
    for &dpid in known_descendants {
        if !owned.contains(&dpid) {
            owned.push(dpid);
        }
    }
    unsafe {
        libc::kill(pid, libc::SIGTERM);
    }
    let grace = Instant::now();
    let mut reaped_status: Option<(ExitStatus, Option<f64>)> = None;
    let mut try_wait_error: Option<std::io::Error> = None;
    while grace.elapsed() < Duration::from_millis(500) {
        match try_wait4(pid) {
            Ok(Some(reaped)) => {
                reaped_status = Some(reaped);
                break;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(10)),
            Err(error) => {
                try_wait_error = Some(error);
                break;
            }
        }
    }
    for dpid in &owned {
        unsafe {
            libc::kill(*dpid, libc::SIGKILL);
        }
    }
    unsafe {
        libc::kill(-pid, libc::SIGKILL);
    }
    let mut wait_error: Option<std::io::Error> = None;
    if reaped_status.is_none() {
        match wait4_blocking(pid) {
            Ok(reaped) => reaped_status = Some(reaped),
            Err(error) => wait_error = Some(error),
        }
    }
    let started = Instant::now();
    for dpid in owned {
        loop {
            let result = unsafe { libc::waitpid(dpid, std::ptr::null_mut(), libc::WNOHANG) };
            if result == dpid || result == -1 {
                break;
            }
            assert!(started.elapsed() < Duration::from_secs(5), "子进程未能退出：{dpid}");
            std::thread::sleep(Duration::from_millis(10));
        }
    }
    let reaped = reaped_status.is_some();
    if let Some(error) = try_wait_error {
        return (Err(format!("查询子进程退出状态失败（已完成已知后代与进程组清理）：{error}")), reaped);
    }
    if let Some(error) = wait_error {
        return (Err(format!("回收差分子进程失败（已完成已知后代与进程组清理）：{error}")), reaped);
    }
    if let Some(error) = enum_error {
        return (Err(format!("停止子进程时枚举后代进程树失败（已完成直接子进程与进程组清理）：{error}")), reaped);
    }
    (Ok(reaped_status.expect("已回收子进程必须具备退出状态")), true)
}

#[allow(dead_code)]
pub(in crate::isarch::fuzz) fn stop_process(child: &mut std::process::Child) -> Result<ExitStatus, String> {
    stop_process_inner(child, &[]).0.map(|(status, _)| status)
}

pub(in crate::isarch::fuzz) struct ProcessOutcome {
    pub status: Option<i64>,
    pub cancelled: bool,
    pub timed_out: bool,
    pub cpu_secs: Option<f64>,
}

impl ProcessOutcome {
    pub(super) fn signed_status(status: ExitStatus) -> i64 {
        status.code().map(i64::from).unwrap_or_else(|| -i64::from(status.signal().unwrap()))
    }

    pub fn code(&self) -> Option<i64> {
        self.status.filter(|_| !self.cancelled && !self.timed_out)
    }

    pub(in crate::isarch::fuzz) fn evidence(&self) -> Value {
        let signal = self.status.filter(|code| *code < 0).map(i64::abs);
        json!({"exit_code":self.status.filter(|code| *code >= 0),"signal":signal,
            "terminated":self.cancelled || self.timed_out || signal.is_some(),"cancelled":self.cancelled,"timed_out":self.timed_out})
    }
}

/// 本机子进程共用父进程死亡信号、进程组与取消回收；远端生命周期由 scheduler 监督。
pub(in crate::isarch::fuzz) fn run_command(
    command: &mut Command,
    stop: Option<&AtomicBool>,
    timeout: Duration,
) -> Result<ProcessOutcome, String> {
    command.process_group(0);
    let parent_pid = std::process::id() as libc::pid_t;
    unsafe {
        command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGTERM) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::getppid() != parent_pid {
                libc::_exit(1);
            }
            Ok(())
        });
    }
    if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
        return Ok(ProcessOutcome { status: None, cancelled: true, timed_out: false, cpu_secs: None });
    }
    let child = command.spawn().map_err(|e| format!("启动外部进程失败：{e}"))?;
    wait_for_child(child, stop, timeout)
}

fn wait_for_child(child: Child, stop: Option<&AtomicBool>, timeout: Duration) -> Result<ProcessOutcome, String> {
    let use_cpu_timeout = crate::isarch::fuzz::difftest::env_flag_enabled("ISLA_PROCESS_CPU_TIMEOUT");
    wait_for_child_with_mode(child, stop, timeout, use_cpu_timeout)
}

fn wait_for_child_with_mode(
    child: Child,
    stop: Option<&AtomicBool>,
    timeout: Duration,
    use_cpu_timeout: bool,
) -> Result<ProcessOutcome, String> {
    let started = Instant::now();
    let wall_limit = if use_cpu_timeout { timeout.saturating_mul(6) } else { timeout };
    let pid = child.id() as i32;
    let mut guard = ChildGuard::new(child);
    let mut polls = 0u32;
    let mut peak_threads = 1u64;
    loop {
        if let Some((status, cpu_secs)) = try_wait4(pid).map_err(|e| format!("查询子进程状态失败：{e}"))? {
            guard.disarm();
            return Ok(ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: false,
                timed_out: false,
                cpu_secs,
            });
        }
        if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
            let (status, cpu_secs) = guard.stop_and_reap()?;
            return Ok(ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: true,
                timed_out: false,
                cpu_secs,
            });
        }
        polls = polls.wrapping_add(1);
        let cpu_exceeded = if use_cpu_timeout && (polls % 5 == 0) {
            let mut sampled_descendants = Vec::new();
            let cpu_res = process_tree_cpu_time(pid, &mut peak_threads, &mut sampled_descendants);
            guard.record_descendants(&sampled_descendants);
            match cpu_res {
                Ok(cpu) => cpu.is_some_and(|cpu| cpu > timeout),
                Err(error) => {
                    let _ = guard.stop_and_reap();
                    return Err(format!("读取进程树 CPU 时间失败：{error}"));
                }
            }
        } else {
            false
        };
        if cpu_exceeded || started.elapsed() > wall_limit {
            let (status, cpu_secs) = guard.stop_and_reap()?;
            return Ok(ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: false,
                timed_out: true,
                cpu_secs,
            });
        }
        let sleep_us = match polls {
            1 => 500,
            2 => 1_000,
            3 => 2_000,
            4 => 5_000,
            _ => 10_000,
        };
        std::thread::sleep(Duration::from_micros(sleep_us));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completed_child_keeps_its_exit_status_after_cancellation() {
        let child = Command::new("sh").args(["-c", "exit 7"]).process_group(0).spawn().unwrap();
        let stop = AtomicBool::new(false);
        // 等到内核报告子进程退出，保留状态供监督循环回收。
        let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::uninit();
        loop {
            let result =
                unsafe { libc::waitid(libc::P_PID, child.id(), info.as_mut_ptr(), libc::WEXITED | libc::WNOWAIT) };
            if result == 0 {
                break;
            }
            assert_eq!(std::io::Error::last_os_error().raw_os_error(), Some(libc::EINTR));
        }
        stop.store(true, Ordering::SeqCst);

        let outcome = wait_for_child(child, Some(&stop), Duration::from_secs(30)).unwrap();
        assert_eq!(outcome.code(), Some(7));
        assert_eq!(
            outcome.evidence(),
            json!({"exit_code":7,"signal":null,"terminated":false,
            "cancelled":false,"timed_out":false})
        );
    }

    #[test]
    fn wall_clock_timeout_is_default_and_cpu_timeout_is_explicit_opt_in() {
        // 默认契约为墙钟超时：休眠 250ms 在 120ms 墙钟超时下必须触发超时。
        let sleeping_wall = Command::new("sh").args(["-c", "sleep 0.25"]).process_group(0).spawn().unwrap();
        let wall_outcome = wait_for_child_with_mode(sleeping_wall, None, Duration::from_millis(120), false).unwrap();
        assert!(wall_outcome.timed_out, "默认墙钟超时必须终止超过 120ms 的休眠子进程");

        // 显式开启 CPU 超时模式时：0% CPU 休眠 250ms 在 120ms CPU 超时下不被误杀（6x 墙钟兜底为 720ms）。
        let sleeping_cpu = Command::new("sh").args(["-c", "sleep 0.25"]).process_group(0).spawn().unwrap();
        let sleep_outcome = wait_for_child_with_mode(sleeping_cpu, None, Duration::from_millis(120), true).unwrap();
        assert!(!sleep_outcome.timed_out, "显式 CPU 超时下零 CPU 休眠子进程不应被误判超时");
        assert_eq!(sleep_outcome.code(), Some(0));

        // 持续占满 CPU 的忙循环在 CPU 超时下必须被及时终止。
        let busy = Command::new("sh").args(["-c", "while :; do :; done"]).process_group(0).spawn().unwrap();
        let busy_outcome = wait_for_child_with_mode(busy, None, Duration::from_millis(120), true).unwrap();
        assert!(busy_outcome.timed_out, "持续消耗 CPU 的忙循环必须触发 CPU 时间超时");
    }

    #[test]
    fn wait4_collects_child_cpu_seconds() {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "i=0; while [ $i -lt 50000 ]; do i=$((i+1)); done"]);
        let outcome = run_command(&mut cmd, None, Duration::from_secs(10)).unwrap();
        assert_eq!(outcome.code(), Some(0));
        let cpu_secs = outcome.cpu_secs.expect("Unix 平台 wait4 必须采集到子进程 CPU 时间");
        assert!(cpu_secs.is_finite() && cpu_secs > 0.0, "短计算子进程 CPU 时间必须大于 0，实际={cpu_secs}");
    }
}
