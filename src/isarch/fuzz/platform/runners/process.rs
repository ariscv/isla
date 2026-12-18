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

fn single_process_cpu_ticks(pid: i32) -> Option<(u64, u64)> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // 进程名 comm 可能包含空格或括号，必须从最后一个 ')' 之后解析字段（第 3 项 state 对应索引 0）。
    let after_comm = stat.rsplit_once(')')?.1;
    let mut fields = after_comm.split_whitespace();
    let utime = fields.nth(11)?.parse::<u64>().ok()?;
    let stime = fields.next()?.parse::<u64>().ok()?;
    let cutime = fields.next()?.parse::<u64>().ok()?;
    let cstime = fields.next()?.parse::<u64>().ok()?;
    // 第 20 项 num_threads 位于 cstime（第 17 项）之后第 3 个字段（索引跳过 priority/nice）。
    let num_threads = fields.nth(2)?.parse::<u64>().ok().unwrap_or(1).max(1);
    Some((utime.saturating_add(stime).saturating_add(cutime).saturating_add(cstime), num_threads))
}

/// 统计子进程及其整个后代进程树按峰值活跃线程数折算的 CPU 时间（用户态 + 内核态），
/// 既避免多线程仿真器（如默认 EMU_THREADS=4）按总核时被提前截断，也避免退出析构回收工作线程时分母回落导致误判超时。
fn process_tree_cpu_time(root_pid: i32, peak_threads: &mut u64) -> Option<Duration> {
    let mut pids = vec![root_pid];
    descendants(root_pid, &mut pids);
    let mut total_ticks = 0u64;
    let mut current_threads = 0u64;
    let mut any = false;
    for pid in pids {
        if let Some((ticks, threads)) = single_process_cpu_ticks(pid) {
            total_ticks = total_ticks.saturating_add(ticks);
            current_threads = current_threads.saturating_add(threads);
            any = true;
        }
    }
    if !any {
        return None;
    }
    *peak_threads = (*peak_threads).max(current_threads).max(1);
    let clk_tck = u128::from(clock_ticks_per_second());
    let divisor = clk_tck.saturating_mul(u128::from(*peak_threads));
    let nanos = u128::from(total_ticks).saturating_mul(1_000_000_000) / divisor;
    Some(Duration::from_nanos(u64::try_from(nanos).unwrap_or(u64::MAX)))
}

// 子进程可能自行 setsid；只杀 worker 所在进程组不能覆盖 emu。
fn descendants(pid: i32, out: &mut Vec<i32>) {
    let tasks = match std::fs::read_dir(format!("/proc/{pid}/task")) {
        Ok(tasks) => tasks,
        Err(error)
            if error.kind() == std::io::ErrorKind::NotFound
                || error.raw_os_error() == Some(libc::ESRCH) =>
        {
            return;
        }
        Err(error) => panic!("读取所属进程的线程失败：{error}"),
    };
    for task in tasks {
        let Ok(task) = task else { continue };
        let path = task.path().join("children");
        match std::fs::read_to_string(path) {
            Ok(children) => {
                for child in children.split_whitespace() {
                    let child = child.parse::<i32>().unwrap();
                    descendants(child, out);
                    out.push(child);
                }
            }
            Err(error)
                if error.kind() == std::io::ErrorKind::NotFound
                    || error.raw_os_error() == Some(libc::ESRCH) => {}
            Err(error) => panic!("读取所属进程树失败：{error}"),
        }
    }
}

pub(in crate::isarch::fuzz) fn stop_process(child: &mut std::process::Child) -> ExitStatus {
    let mut owned = Vec::new();
    descendants(child.id() as i32, &mut owned);
    unsafe {
        libc::kill(child.id() as i32, libc::SIGTERM);
    }
    let grace = Instant::now();
    while grace.elapsed() < Duration::from_millis(500) {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    for pid in &owned {
        unsafe {
            libc::kill(*pid, libc::SIGKILL);
        }
    }
    unsafe {
        libc::kill(-(child.id() as i32), libc::SIGKILL);
    }
    let status = child.wait().expect("回收差分子进程失败");
    let started = Instant::now();
    for pid in owned {
        loop {
            let result = unsafe { libc::waitpid(pid, std::ptr::null_mut(), libc::WNOHANG) };
            if result == pid || result == -1 {
                break;
            }
            assert!(started.elapsed() < Duration::from_secs(5), "子进程未能退出：{pid}");
            std::thread::sleep(Duration::from_millis(10));
        }
    }
    status
}

pub(in crate::isarch::fuzz) struct ProcessOutcome {
    pub status: Option<i64>,
    pub cancelled: bool,
    pub timed_out: bool,
}

impl ProcessOutcome {
    fn signed_status(status: ExitStatus) -> i64 {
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
        return Ok(ProcessOutcome { status: None, cancelled: true, timed_out: false });
    }
    let child = command.spawn().map_err(|e| format!("启动外部进程失败：{e}"))?;
    Ok(wait_for_child(child, stop, timeout))
}

fn wait_for_child(mut child: Child, stop: Option<&AtomicBool>, timeout: Duration) -> ProcessOutcome {
    let started = Instant::now();
    // 主判据按子进程树累计 CPU 时间（时间片）计，避免大规模并行抢核误杀正常仿真；
    // 仅保留 6 倍墙钟上限作为零 CPU 死锁/I/O 阻塞兜底。
    let wall_ceiling = timeout.saturating_mul(6);
    let pid = child.id() as i32;
    let mut polls = 0u32;
    let mut peak_threads = 1u64;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: false,
                timed_out: false,
            };
        }
        if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return ProcessOutcome { status: Some(status), cancelled: true, timed_out: false };
        }
        polls = polls.wrapping_add(1);
        let cpu_exceeded =
            (polls % 5 == 0) && process_tree_cpu_time(pid, &mut peak_threads).is_some_and(|cpu| cpu > timeout);
        if cpu_exceeded || started.elapsed() > wall_ceiling {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return ProcessOutcome { status: Some(status), cancelled: false, timed_out: true };
        }
        std::thread::sleep(Duration::from_millis(10));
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

        let outcome = wait_for_child(child, Some(&stop), Duration::from_secs(30));
        assert_eq!(outcome.code(), Some(7));
        assert_eq!(
            outcome.evidence(),
            json!({"exit_code":7,"signal":null,"terminated":false,
            "cancelled":false,"timed_out":false})
        );
    }

    #[test]
    fn cpu_time_timeout_tolerates_sleeping_child_and_kills_busy_loop() {
        // 0% CPU 休眠 250ms 在 120ms CPU 超时下不应被墙钟误杀（墙钟兜底为 6x = 720ms）。
        let sleeping = Command::new("sh").args(["-c", "sleep 0.25"]).process_group(0).spawn().unwrap();
        let sleep_outcome = wait_for_child(sleeping, None, Duration::from_millis(120));
        assert!(!sleep_outcome.timed_out, "零 CPU 休眠子进程不应按墙钟 120ms 误判超时");
        assert_eq!(sleep_outcome.code(), Some(0));

        // 持续占满 CPU 的忙循环应在超过 120ms CPU 时间后被及时终止。
        let busy = Command::new("sh").args(["-c", "while :; do :; done"]).process_group(0).spawn().unwrap();
        let busy_outcome = wait_for_child(busy, None, Duration::from_millis(120));
        assert!(busy_outcome.timed_out, "持续消耗 CPU 的忙循环必须触发 CPU 时间超时");
    }
}
