//! 共享完整样本的可组合输出后端；增量保存实际模型状态，不离线猜测未测试位。
use super::*;
use crate::config::{SampleOutputConfig, SampleOutputFormat};
use crate::executor::program_control::StopListener;
use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar};
use std::thread;

#[path = "sample_binary.rs"]
mod binary;

#[path = "sample_budget.rs"]
mod budget;
pub use budget::minimum_streaming_bytes;

/// 每条路径使用独立命名空间；相同路径签名可能在不同 clause 或批次中再次出现。
pub struct SampleOutputs {
    backends: Vec<SampleBackend>,
    budget: Option<std::sync::Arc<Mutex<budget::BudgetWriter>>>,
    monitor: Mutex<Option<ProgressMonitor>>,
    summary_path: Option<PathBuf>,
    next_sample: AtomicU64,
    next_path: AtomicU64,
    single_representatives: std::sync::atomic::AtomicBool,
    first_sample: u64,
}

struct ProgressMonitor {
    stop: ProgressStop,
    thread: thread::JoinHandle<()>,
    listener: Option<StopListener>,
}

#[derive(Default)]
struct ProgressSignal {
    stopped: Mutex<bool>,
    changed: Condvar,
}

impl ProgressSignal {
    fn stop(&self) {
        *self.stopped.lock().unwrap() = true;
        self.changed.notify_one();
    }
}

struct ProgressStop(Arc<ProgressSignal>);

impl Drop for ProgressStop {
    fn drop(&mut self) {
        self.0.stop();
    }
}

/// 所有后端接收同一份已物化完整样本；不会各自查询 Z3 或另选代表模型。
enum SampleBackend {
    V1(SampleWriter),
    Grouped(GroupedWriter),
}

struct GroupedWriter {
    format: SampleOutputFormat,
    file: Mutex<File>,
    directory: PathBuf,
    classes: Mutex<BTreeMap<(u64, Option<usize>), std::sync::Arc<Mutex<ClassSpool>>>>,
}

struct ClassSpool {
    skeleton: Value,
    rows: std::io::BufWriter<File>,
    path: PathBuf,
    count: u64,
    last_solution: Option<usize>,
}

impl Drop for ClassSpool {
    fn drop(&mut self) {
        std::fs::remove_file(&self.path).expect("删除本类临时增量文件失败");
    }
}

impl SampleOutputs {
    pub fn open(configs: &[SampleOutputConfig]) -> Self {
        assert!(!configs.is_empty(), "输出后端不得为空");
        let mut backends = Vec::new();
        let mut next = 0;
        for config in configs {
            if let Some(parent) = config.path.parent() {
                if !parent.as_os_str().is_empty() {
                    std::fs::create_dir_all(parent).expect("创建输出目录失败");
                }
            }
            if config.format == SampleOutputFormat::V1Jsonl {
                let writer = SampleWriter::open(&config.path);
                next = next.max(writer.next.load(Ordering::Relaxed));
                backends.push(SampleBackend::V1(writer));
            } else {
                let mut file = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&config.path)
                    .expect("紧凑输出必须使用新文件，禁止覆盖已有结果");
                if config.format == SampleOutputFormat::Binary {
                    binary::header(&mut file);
                }
                let mut name = config.path.as_os_str().to_os_string();
                name.push(format!(
                    ".spool-{}-{}",
                    std::process::id(),
                    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
                ));
                let directory = PathBuf::from(name);
                std::fs::create_dir(&directory).expect("创建类增量暂存目录失败");
                backends.push(SampleBackend::Grouped(GroupedWriter {
                    format: config.format,
                    file: Mutex::new(file),
                    directory,
                    classes: Mutex::new(BTreeMap::new()),
                }));
            }
        }
        Self {
            backends,
            budget: None,
            monitor: Mutex::new(None),
            summary_path: None,
            next_sample: AtomicU64::new(next),
            next_path: AtomicU64::new(0),
            single_representatives: std::sync::atomic::AtomicBool::new(true),
            first_sample: next,
        }
    }

    pub fn open_streaming(path: &Path, limit: Option<u64>) -> Self {
        if let Some(parent) = path.parent().filter(|parent| !parent.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent).unwrap();
        }
        let writer = std::sync::Arc::new(Mutex::new(budget::BudgetWriter::open(path, limit)));
        let progress = writer.clone();
        let stop_file = path.with_extension("stop");
        let stop = ProgressStop(Arc::default());
        let listener = StopListener::if_active({
            let signal = Arc::clone(&stop.0);
            move || signal.stop()
        });
        let signal = Arc::clone(&stop.0);
        #[cfg(test)]
        let waiting = tests::PROGRESS_WAITING.take();
        let thread = thread::spawn(move || {
            let mut stopped = signal.stopped.lock().unwrap();
            #[cfg(test)]
            if let Some(waiting) = waiting {
                waiting.send(()).unwrap();
            }
            loop {
                let (state, _) = signal
                    .changed
                    .wait_timeout_while(stopped, std::time::Duration::from_secs(60), |stopped| !*stopped)
                    .unwrap();
                if *state {
                    return;
                }
                drop(state);
                progress.lock().unwrap().poll_progress(&stop_file);
                stopped = signal.stopped.lock().unwrap();
            }
        });
        Self {
            backends: Vec::new(),
            budget: Some(writer),
            monitor: Mutex::new(Some(ProgressMonitor { stop, thread, listener })),
            summary_path: Some(path.with_extension("summary.json")),
            next_sample: AtomicU64::new(0),
            next_path: AtomicU64::new(0),
            single_representatives: std::sync::atomic::AtomicBool::new(false),
            first_sample: 0,
        }
    }

    pub fn stop_reason(&self) -> Option<&'static str> {
        self.budget.as_ref().and_then(|writer| writer.lock().unwrap().stop_reason())
    }

    pub fn finish_path(&self, path: u64, truncated: bool) {
        if let Some(writer) = &self.budget {
            writer.lock().unwrap().finish_path(path, truncated);
        }
    }

    /// 程序停止时，分组输出只发布已经结束的类，流式输出保留已接收的样本。
    pub fn finish_interrupted_path(&self, path: u64) {
        for backend in &self.backends {
            if let SampleBackend::Grouped(writer) = backend {
                writer.classes.lock().unwrap().retain(|(owner, _), _| *owner != path);
            }
        }
        self.finish_path(path, true);
    }

    pub fn start_path(&self, signature: u64) -> u64 {
        let path = self
            .next_path
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| next.checked_add(1))
            .expect("输出路径编号溢出");
        if let Some(writer) = &self.budget {
            writer.lock().unwrap().start_path(path, signature);
        }
        path
    }

    pub fn grouped(&self) -> bool {
        self.budget.is_some() || self.backends.iter().any(|backend| matches!(backend, SampleBackend::Grouped(_)))
    }

    pub fn append(&self, path: u64, solution: usize, slices: &[String], mut sample: Sample) -> bool {
        if solution != 0 || sample.class_id.is_none() {
            self.single_representatives.store(false, Ordering::Relaxed);
        }
        sample.sample_id = self
            .next_sample
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| next.checked_add(1))
            .expect("样本编号溢出");
        if let Some(writer) = &self.budget {
            return writer.lock().unwrap().append(path, solution, slices, serde_json::to_value(sample).unwrap());
        }
        let value = self.grouped().then(|| serde_json::to_value(&sample).expect("样本序列化失败"));
        for backend in &self.backends {
            match backend {
                SampleBackend::V1(writer) => {
                    writer.append_assigned(&sample);
                }
                SampleBackend::Grouped(writer) => {
                    let class = {
                        let mut classes = writer.classes.lock().unwrap();
                        classes
                            .entry((path, sample.class_id))
                            .or_insert_with(|| {
                                let file = writer.directory.join(format!("{path}-{:?}.jsonl", sample.class_id));
                                let rows = OpenOptions::new().write(true).create_new(true).open(&file).unwrap();
                                std::sync::Arc::new(Mutex::new(ClassSpool {
                                    skeleton: value.as_ref().unwrap().clone(),
                                    rows: std::io::BufWriter::new(rows),
                                    path: file,
                                    count: 0,
                                    last_solution: None,
                                }))
                            })
                            .clone()
                    };
                    let mut class = class.lock().unwrap();
                    if let Some(previous) = class.last_solution {
                        assert!(solution > previous, "同类解编号必须递增");
                    }
                    let mut delta = json!({"set":{},"remove":[]});
                    difference(&class.skeleton, value.as_ref().unwrap(), "", &mut delta);
                    let row = json!({"solution_index":solution,"slice_values":slices,"delta":delta});
                    serde_json::to_writer(&mut class.rows, &row).unwrap();
                    class.rows.write_all(b"\n").unwrap();
                    class.count = class.count.checked_add(1).unwrap();
                    class.last_solution = Some(solution);
                }
            }
        }
        true
    }

    pub fn finish_class(&self, path: u64, class_id: Option<usize>, metadata: &Value) {
        if let Some(writer) = &self.budget {
            writer.lock().unwrap().finish_class(
                path,
                class_id,
                metadata["truncated"].as_bool().expect("流式类结束必须携带最终截断标记"),
            );
            return;
        }
        for backend in &self.backends {
            if let SampleBackend::Grouped(writer) = backend {
                let class = writer.classes.lock().unwrap().remove(&(path, class_id)).expect("结束的类必须已经写出样本");
                let mut class =
                    std::sync::Arc::try_unwrap(class).ok().expect("类结束后不得仍有消费者引用").into_inner().unwrap();
                class.rows.flush().unwrap();
                assert_eq!(class.count, metadata["solution_count"].as_u64().unwrap(), "类的模型与枚举计数必须一致");
                let header = json!({"compact_schema_version":1,"path_signature":class.skeleton["path_signature"],
                    "class_id":class_id,"guard_assignment":metadata["guard_assignment"],
                    "tested_slices":metadata["tested_slices"],"solution_count":class.count,"skeleton":class.skeleton});
                let mut file = writer.file.lock().unwrap();
                if writer.format == SampleOutputFormat::CompactJsonl {
                    let mut prefix = serde_json::to_vec(&header).unwrap();
                    assert_eq!(prefix.pop(), Some(b'}'));
                    prefix.extend_from_slice(b",\"increments\":[");
                    file.write_all(&prefix).unwrap();
                    let rows = std::io::BufReader::new(File::open(&class.path).unwrap());
                    for (index, line) in rows.lines().enumerate() {
                        if index > 0 {
                            file.write_all(b",").unwrap();
                        }
                        file.write_all(line.unwrap().as_bytes()).unwrap();
                    }
                    file.write_all(b"]}\n").unwrap();
                } else {
                    binary::class(&mut file, &header, &class.path, class.count);
                }
            }
        }
    }

    pub fn finish(&self) {
        if let Some(monitor) = self.monitor.lock().unwrap().take() {
            drop(monitor.listener);
            drop(monitor.stop);
            monitor.thread.join().unwrap();
        }
        if let Some(writer) = &self.budget {
            let report = writer.lock().unwrap().finish();
            std::fs::write(self.summary_path.as_ref().unwrap(), serde_json::to_vec_pretty(&report).unwrap()).unwrap();
            eprintln!("[SAMPLE_OUTPUT_REPORT] {}", report);
        }
        // 单代表 v1 语料在正常收尾时统一行序和编号；运行中仍即时可读。
        // 多后端沿用同源编号，不能只改 v1 而破坏紧凑格式展开的一致性。
        if self.single_representatives.load(Ordering::Relaxed)
            && self.backends.iter().all(|backend| matches!(backend, SampleBackend::V1(_)))
        {
            for backend in &self.backends {
                let SampleBackend::V1(writer) = backend else { unreachable!() };
                let mut file = writer.file.lock().unwrap();
                file.0.seek(SeekFrom::Start(0)).unwrap();
                let mut rows = Vec::new();
                let mut start = 0;
                let mut position = 0;
                for line in std::io::BufReader::new(file.0.try_clone().unwrap()).split(b'\n') {
                    let line = line.unwrap();
                    let sample: Sample = serde_json::from_slice(&line).expect("收尾前样本必须完整");
                    let length = line.len() as u64 + 1;
                    if sample.sample_id < self.first_sample {
                        assert!(rows.is_empty(), "历史样本必须位于新样本之前");
                        start += length;
                    } else {
                        rows.push(((sample.path_signature, sample.class_id), position, length));
                    }
                    position += length;
                }
                // 内存只保留索引；同签名/类可在不同 clause 中重复，以完整内容打破平局。
                let source = file.0.try_clone().unwrap();
                let read_sample = |position, length| {
                    let mut bytes = vec![0; length as usize];
                    source.read_exact_at(&mut bytes, position).unwrap();
                    let mut sample: Sample = serde_json::from_slice(&bytes).unwrap();
                    sample.sample_id = 0;
                    sample
                };
                rows.sort_by(|left, right| {
                    left.0.cmp(&right.0).then_with(|| {
                        serde_json::to_vec(&read_sample(left.1, left.2))
                            .unwrap()
                            .cmp(&serde_json::to_vec(&read_sample(right.1, right.2)).unwrap())
                    })
                });
                let temporary = writer.path.with_extension(format!(
                    "canonical-{}-{}",
                    std::process::id(),
                    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
                ));
                let mut sorted = std::io::BufWriter::new(
                    OpenOptions::new().read(true).write(true).create_new(true).open(&temporary).unwrap(),
                );
                file.0.seek(SeekFrom::Start(0)).unwrap();
                std::io::copy(&mut std::io::Read::take(file.0.try_clone().unwrap(), start), &mut sorted).unwrap();
                for (index, (_, position, length)) in rows.into_iter().enumerate() {
                    let mut sample = read_sample(position, length);
                    sample.sample_id = self.first_sample.checked_add(index as u64).unwrap();
                    serde_json::to_writer(&mut sorted, &sample).unwrap();
                    sorted.write_all(b"\n").unwrap();
                }
                let mut sorted = sorted.into_inner().unwrap();
                sorted.seek(SeekFrom::Start(0)).unwrap();
                file.0.seek(SeekFrom::Start(0)).unwrap();
                file.1 = std::io::copy(&mut sorted, &mut file.0).unwrap();
                file.0.set_len(file.1).unwrap();
                std::fs::remove_file(temporary).unwrap();
            }
        }
        for backend in &self.backends {
            if let SampleBackend::Grouped(writer) = backend {
                assert!(writer.classes.lock().unwrap().is_empty(), "所有输出类都必须正常收尾");
                let mut file = writer.file.lock().unwrap();
                if writer.format == SampleOutputFormat::Binary {
                    binary::finish(&mut file);
                }
                file.flush().unwrap();
                std::fs::remove_dir(&writer.directory).expect("删除空暂存目录失败");
            }
        }
    }
}

/// 对象递归差量、等长数组逐项差量；结构或长度改变时精确保存该子值。
fn difference(base: &Value, value: &Value, path: &str, delta: &mut Value) {
    if base == value {
        return;
    }
    match (base, value) {
        (Value::Object(left), Value::Object(right)) => {
            for key in left.keys().filter(|key| !right.contains_key(*key)) {
                let key = key.replace('~', "~0").replace('/', "~1");
                delta["remove"].as_array_mut().unwrap().push(json!(format!("{path}/{key}")));
            }
            for (key, right) in right {
                let pointer = format!("{path}/{}", key.replace('~', "~0").replace('/', "~1"));
                if let Some(left) = left.get(key) {
                    difference(left, right, &pointer, delta);
                } else {
                    delta["set"][pointer] = right.clone();
                }
            }
        }
        (Value::Array(left), Value::Array(right)) if left.len() == right.len() => {
            for (index, (left, right)) in left.iter().zip(right).enumerate() {
                difference(left, right, &format!("{path}/{index}"), delta);
            }
        }
        _ => {
            delta["set"][path] = value.clone();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;

    thread_local! {
        pub(super) static PROGRESS_WAITING: std::cell::Cell<Option<mpsc::Sender<()>>> = const { std::cell::Cell::new(None) };
    }

    #[test]
    fn streaming_progress_exits_on_program_stop() {
        use crate::executor::program_control::{ProgramControl, StopListener};
        use std::time::Duration;

        if !crate::run_in_test_process(concat!(module_path!(), "::streaming_progress_exits_on_program_stop")) {
            return;
        }
        let dir = std::env::temp_dir().join(format!("isla-stream-stop-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let _control = ProgramControl::install();
        let (waiting, entered_wait) = mpsc::channel();
        PROGRESS_WAITING.set(Some(waiting));
        let outputs = SampleOutputs::open_streaming(&dir.join("samples.bin"), None);
        let (notified, notification) = mpsc::channel();
        let _other = StopListener::new(move || notified.send(()).unwrap());
        let monitor = outputs.monitor.lock().unwrap().take().unwrap();
        let (finished, completion) = mpsc::channel();
        let watcher = std::thread::spawn(move || {
            monitor.thread.join().unwrap();
            finished.send(()).unwrap();
        });
        entered_wait.recv_timeout(Duration::from_secs(2)).unwrap();
        // 进度线程发出同步消息时持锁，只有进入条件变量等待才会释放锁。
        assert!(!*monitor.stop.0.stopped.lock().unwrap());
        assert_eq!(completion.try_recv(), Err(mpsc::TryRecvError::Empty));
        assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
        notification.recv_timeout(Duration::from_secs(2)).unwrap();
        let stopped = completion.recv_timeout(Duration::from_secs(2));
        if stopped.is_err() {
            monitor.stop.0.stop();
        }
        watcher.join().unwrap();
        assert_eq!(stopped, Ok(()));
        outputs.finish();
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn outputs_单代表规范文件不依赖路径和类的追加顺序() {
        let root = std::env::temp_dir().join(format!(
            "代表文件-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        std::fs::create_dir(&root).unwrap();
        let mut reference = None;
        for (run, order) in [[(7, 0), (7, 1), (9, 0)], [(9, 0), (7, 1), (7, 0)]].iter().enumerate() {
            let file = root.join(format!("{run}.jsonl"));
            let outputs =
                SampleOutputs::open(&[SampleOutputConfig { format: SampleOutputFormat::V1Jsonl, path: file.clone() }]);
            for (signature, class) in order {
                let path = outputs.start_path(*signature);
                let sample = Sample {
                    clause_id: String::new(),
                    terminal: Default::default(),
                    schema_version: 1,
                    sample_id: 999,
                    mode: "merge".into(),
                    path_signature: *signature,
                    class_id: Some(*class),
                    truncated: false,
                    pre_registers: BTreeMap::new(),
                    post_registers: BTreeMap::new(),
                    checks: Default::default(),
                    isa_state: BTreeMap::new(),
                    pre_tags: Default::default(),
                    post_tags: Default::default(),
                    pre_memory: vec![],
                    post_memory: vec![],
                    result: json!({"unit":true}),
                    ret_val: "()".into(),
                    shadow: None,
                };
                assert!(outputs.append(path, 0, &[], sample));
                outputs.finish_path(path, false);
            }
            outputs.finish();
            let bytes = std::fs::read(&file).unwrap();
            if let Some(reference) = &reference {
                assert_eq!(&bytes, reference, "收尾后的完整 v1 文件含编号与行序必须逐字节一致");
            } else {
                reference = Some(bytes);
            }
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn outputs_截断路径只清理自身未结束的分组类() {
        let root = std::env::temp_dir().join(format!(
            "中断分组输出-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let compact = root.join("compact.jsonl");
        let outputs = SampleOutputs::open(&[
            SampleOutputConfig { format: SampleOutputFormat::CompactJsonl, path: compact.clone() },
            SampleOutputConfig { format: SampleOutputFormat::Binary, path: root.join("samples.bin") },
        ]);
        let sample = |path_signature, class_id| Sample {
            clause_id: String::new(),
            terminal: Default::default(),
            schema_version: 1,
            sample_id: 0,
            mode: "merge".into(),
            path_signature,
            class_id: Some(class_id),
            truncated: false,
            pre_registers: BTreeMap::new(),
            post_registers: BTreeMap::new(),
            checks: Default::default(),
            isa_state: BTreeMap::new(),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"unit":true}),
            ret_val: "()".into(),
            shadow: None,
        };
        let metadata = json!({"guard_assignment":{},"tested_slices":[],"solution_count":1});
        let interrupted = outputs.start_path(7);
        let other = outputs.start_path(9);
        assert!(outputs.append(interrupted, 0, &[], sample(7, 0)));
        outputs.finish_class(interrupted, Some(0), &metadata);
        assert!(outputs.append(interrupted, 0, &[], sample(7, 1)));
        assert!(outputs.append(other, 0, &[], sample(9, 0)));
        outputs.finish_interrupted_path(interrupted);
        outputs.finish_class(other, Some(0), &metadata);
        outputs.finish_path(other, false);
        outputs.finish();
        let rows: Vec<Value> =
            std::fs::read_to_string(compact).unwrap().lines().map(|row| serde_json::from_str(row).unwrap()).collect();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0]["path_signature"], 7);
        assert_eq!(rows[0]["class_id"], 0);
        assert_eq!(rows[1]["path_signature"], 9);
        assert_eq!(rows[1]["class_id"], 0);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn outputs_同一完整样本写三后端且类内增量不丢字段() {
        let root = std::env::var_os("ISLA_SAMPLE_OUTPUT_FIXTURE")
            .map(PathBuf::from)
            .unwrap_or_else(|| std::env::temp_dir().join(format!("sample-output-aliases-{}", std::process::id())));
        std::fs::create_dir_all(&root).unwrap();
        let configs = [
            (SampleOutputFormat::V1Jsonl, "v1.jsonl"),
            (SampleOutputFormat::CompactJsonl, "compact.jsonl"),
            (SampleOutputFormat::Binary, "samples.bin"),
        ]
        .map(|(format, path)| SampleOutputConfig { format, path: root.join(path) });
        let outputs = SampleOutputs::open(&configs);
        let budget = SampleOutputs::open_streaming(&root.join("budget.bin"), Some(1_000_000));
        let unlimited = SampleOutputs::open_streaming(&root.join("unlimited.bin"), None);
        let path = outputs.start_path(7);
        assert_eq!(budget.start_path(7), path);
        assert_eq!(unlimited.start_path(7), path);
        for class in 0..2 {
            for solution in 0..3 {
                let sample = Sample {
                    clause_id: String::new(),
                    terminal: Default::default(),
                    schema_version: 1,
                    sample_id: 999,
                    mode: "merge".into(),
                    path_signature: 7,
                    class_id: Some(class),
                    truncated: class == 1,
                    pre_registers: BTreeMap::from([("a/b~c".into(), json!({"bits":"0".repeat(129)}))]),
                    post_registers: BTreeMap::from([(
                        "a/b~c".into(),
                        json!({"bits":format!("{}{}",solution%2,"0".repeat(128))}),
                    )]),
                    checks: Default::default(),
                    isa_state: BTreeMap::from([("display".into(), format!("解{solution}"))]),
                    pre_tags: Default::default(),
                    post_tags: Default::default(),
                    pre_memory: vec![MemoryCell { address: 10, value: None, bytes: 1 }],
                    post_memory: (0..=solution)
                        .map(|offset| MemoryCell { address: 10 + offset, value: Some(offset as u8), bytes: 1 })
                        .collect(),
                    result: json!({"ctor":"完成","value":{"bool":solution%2==0}}),
                    ret_val: "保留原显示文本".into(),
                    shadow: None,
                };
                assert!(budget.append(path, solution as usize, &[format!("#b{solution:02b}")], sample.clone()));
                assert!(unlimited.append(path, solution as usize, &[format!("#b{solution:02b}")], sample.clone()));
                outputs.append(path, solution as usize, &[format!("#b{solution:02b}")], sample);
            }
            let metadata = json!({"truncated":class == 1});
            budget.finish_class(path, Some(class), &metadata);
            unlimited.finish_class(path, Some(class), &metadata);
            outputs.finish_class(
                path,
                Some(class),
                &json!({"guard_assignment":{"1":class==1},"tested_slices":[],"solution_count":3}),
            );
        }
        budget.finish_path(path, false);
        budget.finish();
        unlimited.finish_path(path, false);
        unlimited.finish();
        outputs.finish();
        assert_eq!(std::fs::read(root.join("budget.bin")).unwrap(), std::fs::read(root.join("unlimited.bin")).unwrap());
        let report: Value =
            serde_json::from_slice(&std::fs::read(root.join("unlimited.summary.json")).unwrap()).unwrap();
        assert_eq!(report["max_output_bytes"], Value::Null);
        assert_eq!(report["combinations"], 6);
        assert_eq!(report["truncated"], true);
        assert_eq!(report["reason"], Value::Null);
        let rows = SampleChecker::load(&root.join("v1.jsonl"), None).unwrap().samples;
        assert_eq!(rows.len(), 6);
        assert_eq!(rows.iter().map(|row| row.sample_id).collect::<Vec<_>>(), (0..6).collect::<Vec<_>>());
        let classes: Vec<Value> = std::fs::read_to_string(root.join("compact.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(classes.len(), 2);
        assert!(classes.iter().all(|class| class["solution_count"] == 3));
        let binary = std::fs::read(root.join("samples.bin")).unwrap();
        assert_eq!(&binary[..8], b"ISLASB1\0");
        assert_eq!(u32::from_le_bytes(binary[16..20].try_into().unwrap()), 40);
        if std::env::var_os("ISLA_SAMPLE_OUTPUT_FIXTURE").is_none() {
            std::fs::remove_dir_all(root).unwrap();
        }
    }
}
