//! 单次 SMT 超时产物的输出策略。

use std::path::PathBuf;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SmtTimeoutAction {
    #[default]
    Panic,
    Silent,
}

#[derive(Debug)]
pub struct SmtTimeoutDumpConfig {
    pub action: SmtTimeoutAction,
    pub directory: PathBuf,
    pub file: bool,
    pub stdout: bool,
    pub trace_path: Option<PathBuf>,
    pub limit: usize,
}

impl Default for SmtTimeoutDumpConfig {
    fn default() -> Self {
        Self {
            action: SmtTimeoutAction::default(),
            directory: PathBuf::from("output/smt-timeout"),
            file: true,
            stdout: false,
            trace_path: None,
            limit: 5,
        }
    }
}

pub const SMT_TIMEOUT_PANIC_PREFIX: &str = "SMT 单次操作超时";

#[cfg(feature = "smt-thread-interrupt")]
pub use output::configure_smt_timeout_dump;
#[cfg(all(feature = "smt-thread-interrupt", feature = "tracetool"))]
pub(crate) use output::set_smt_timeout_trace_path;

#[cfg(feature = "smt-thread-interrupt")]
pub(super) use output::report_timeout;
#[cfg(feature = "smt-thread-interrupt")]
pub(crate) use output::silent_smt_timeout_enabled;

#[cfg(feature = "smt-thread-interrupt")]
mod output {
    use super::*;
    use crate::source_loc::SourceLoc;
    use crate::timeout::SmtOperation;
    use std::fs::{self, OpenOptions};
    use std::io::{self, Write};
    use std::sync::{Mutex, OnceLock};
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    struct Reporter {
        config: SmtTimeoutDumpConfig,
        started: u128,
        state: Mutex<State>,
    }

    #[derive(Default)]
    struct State {
        exported: usize,
        #[cfg(feature = "tracetool")]
        trace: Option<TraceOutput>,
    }

    #[cfg(feature = "tracetool")]
    struct TraceOutput {
        path: PathBuf,
        initialized: bool,
    }

    static REPORTER: OnceLock<Reporter> = OnceLock::new();

    pub fn configure_smt_timeout_dump(config: SmtTimeoutDumpConfig) {
        assert!(config.file || config.stdout || config.trace_path.is_some(), "SMT 超时导出至少需要一个输出目标");
        assert!(config.trace_path.is_none() || cfg!(feature = "tracetool"), "SMT 超时导出至 itrace 需要启用 tracetool");
        let state = Mutex::new(State {
            #[cfg(feature = "tracetool")]
            trace: config.trace_path.clone().map(|path| TraceOutput { path, initialized: false }),
            ..State::default()
        });
        let started = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        assert!(REPORTER.set(Reporter { config, state, started }).is_ok(), "SMT 超时导出重复配置");
    }

    pub(crate) fn silent_smt_timeout_enabled() -> bool {
        REPORTER.get().is_some_and(|reporter| reporter.config.action == SmtTimeoutAction::Silent)
    }

    /// 切换当前 clause 的轨迹文件。返回当前文件是否已经收到过本次运行的超时诊断。
    #[cfg(feature = "tracetool")]
    pub(crate) fn set_smt_timeout_trace_path(path: &std::path::Path) -> bool {
        let Some(reporter) = REPORTER.get().filter(|reporter| reporter.config.trace_path.is_some()) else {
            return false;
        };
        let mut state = reporter.state.lock().expect("SMT 超时导出锁已中毒");
        let trace = state.trace.as_mut().expect("必须配置 SMT 超时的轨迹输出");
        let keep = trace.path == path && trace.initialized;
        *trace = TraceOutput { path: path.to_owned(), initialized: true };
        keep
    }

    pub(crate) fn report_timeout(
        operation: SmtOperation,
        source: SourceLoc,
        limit: Duration,
        wall: Duration,
        artifact: impl FnOnce() -> (String, serde_json::Value),
    ) {
        let Some(reporter) = REPORTER.get() else { return };
        let fatal = reporter.config.action == SmtTimeoutAction::Panic;
        let summary = format!(
            "operation={operation:?}, limit={limit:?}, operation_wall={wall:?}, query_purpose={}, source={source:?}",
            crate::executor::stats::region_progress::query_label()
        );
        let mut state = reporter.state.lock().expect("SMT 超时导出锁已中毒");
        if !fatal && state.exported >= reporter.config.limit {
            eprintln!("SMT 超时，已达到导出上限。{summary}");
            return;
        }
        state.exported += 1;
        let (smt2, statistics) = artifact();
        let text = format!("; {summary}\n; statistics={statistics}\n{smt2}");
        let mut targets = Vec::new();
        let require_write = |result: io::Result<()>, target: &str| {
            result.unwrap_or_else(|error| panic!("{SMT_TIMEOUT_PANIC_PREFIX}，写入 {target} 失败。{summary}，{error}"));
        };

        if reporter.config.file {
            let directory = &reporter.config.directory;
            let path = directory.join(format!(
                "pid{}-{}-{operation:?}-event{}.smt2",
                std::process::id(),
                reporter.started,
                state.exported
            ));
            let temporary = path.with_extension("pending");
            let result = fs::create_dir_all(directory).and_then(|()| {
                let mut file = OpenOptions::new().write(true).create_new(true).open(&temporary)?;
                let written = file.write_all(text.as_bytes()).and_then(|()| file.sync_all());
                drop(file);
                written.and_then(|()| fs::rename(&temporary, &path)).inspect_err(|_| {
                    if let Err(error) = fs::remove_file(&temporary) {
                        eprintln!("清理 SMT 超时临时文件 {} 失败。{error}", temporary.display());
                    }
                })
            });
            require_write(result, &path.display().to_string());
            targets.push(path.display().to_string());
        }
        if reporter.config.stdout {
            let mut stdout = io::stdout().lock();
            require_write(stdout.write_all(text.as_bytes()).and_then(|()| stdout.flush()), "stdout");
            targets.push("stdout".to_owned());
        }
        #[cfg(feature = "tracetool")]
        if let Some(trace) = state.trace.as_mut() {
            let path = &trace.path;
            require_write(
                crate::tracetool::append_timeout_dump(path, text.as_bytes(), trace.initialized),
                &path.display().to_string(),
            );
            targets.push(path.display().to_string());
            trace.initialized = true;
        }
        let targets = targets.join(", ");
        if fatal {
            // CLI 的 panic hook 会终止进程。持锁直到 panic，避免并发超时重复导出。
            panic!("{SMT_TIMEOUT_PANIC_PREFIX}。{summary}，已导出至 {targets}");
        }
        eprintln!("SMT 超时。{summary}，已导出至 {targets}");
    }
}
