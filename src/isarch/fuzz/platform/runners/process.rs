//! 差分进程的超时、取消与进程组回收。
use crate::isarch::fuzz::difftest::cancelled_requested;
use serde_json::{json, Value};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::{Command, ExitStatus};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

// 子进程可能自行 setsid；只杀 worker 所在进程组不能覆盖 emu。
fn descendants(pid: i32, out: &mut Vec<i32>) {
    let tasks = match std::fs::read_dir(format!("/proc/{pid}/task")) {
        Ok(tasks) => tasks,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => panic!("读取所属进程的线程失败：{error}"),
    };
    for task in tasks {
        let path = task.unwrap().path().join("children");
        match std::fs::read_to_string(path) {
            Ok(children) => {
                for child in children.split_whitespace() {
                    let child = child.parse::<i32>().unwrap();
                    descendants(child, out);
                    out.push(child);
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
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
    let mut child = command.spawn().map_err(|e| format!("启动外部进程失败：{e}"))?;
    let started = Instant::now();
    loop {
        if stop.is_some_and(|stop| stop.load(Ordering::SeqCst) || cancelled_requested()) {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return Ok(ProcessOutcome { status: Some(status), cancelled: true, timed_out: false });
        }
        if started.elapsed() > timeout {
            let status = ProcessOutcome::signed_status(stop_process(&mut child));
            return Ok(ProcessOutcome { status: Some(status), cancelled: false, timed_out: true });
        }
        if let Some(status) = child.try_wait().unwrap() {
            return Ok(ProcessOutcome {
                status: Some(ProcessOutcome::signed_status(status)),
                cancelled: false,
                timed_out: false,
            });
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}
