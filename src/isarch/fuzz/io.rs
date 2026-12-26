//! 稳定序列化；对外样本与判定保持 v1，不泄漏进程内守卫编号。
use serde::Serialize;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;

pub fn write_json(path: &Path, value: &impl Serialize) {
    let temporary = temporary_path(path);
    let mut file = BufWriter::new(std::fs::File::create(&temporary).expect("创建 JSON 失败"));
    serde_json::to_writer_pretty(&mut file, value).expect("序列化 JSON 失败");
    writeln!(file).unwrap();
    file.flush().unwrap();
    drop(file);
    std::fs::rename(temporary, path).expect("原子发布 JSON 失败");
}
pub fn write_lines<T: Serialize>(path: &Path, rows: &[T]) {
    let mut file = BufWriter::new(std::fs::File::create(path).expect("创建 JSONL 失败"));
    for row in rows {
        serde_json::to_writer(&mut file, row).expect("序列化 JSONL 失败");
        writeln!(file).unwrap();
    }
    file.flush().unwrap();
}
pub fn canonical_coordinates(row: &mut Value) {
    let vector = row["guard_vector"].as_str().unwrap().to_owned();
    row["guard_order"] = json!((0..vector.len()).collect::<Vec<_>>());
    row["guard_assignment"] = Value::Object(
        vector
            .bytes()
            .enumerate()
            .map(|(i, bit)| {
                assert!(bit == b'0' || bit == b'1');
                (i.to_string(), json!(bit == b'1'))
            })
            .collect(),
    );
}

/// 与历史 Python sort_keys=True 的规范 JSON 一致，不受依赖启用 preserve_order 影响。
pub fn canonical_json(value: &Value) -> String {
    let mut value = value.clone();
    value.sort_all_objects();
    serde_json::to_string(&value).expect("规范 JSON 序列化失败")
}

pub(super) fn temporary_path(path: &Path) -> std::path::PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".tmp");
    name.into()
}

pub(super) struct JsonLines {
    writer: BufWriter<std::fs::File>,
    len: u64,
}

impl JsonLines {
    pub fn open(path: &Path, append: bool) -> Self {
        let file = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .append(append)
            .truncate(!append)
            .open(path)
            .expect("打开 JSONL 失败");
        let len = file.metadata().unwrap().len();
        Self { writer: BufWriter::new(file), len }
    }

    pub fn record(&mut self, row: &impl Serialize) {
        self.record_text(&serde_json::to_string(row).expect("序列化 JSONL 失败"));
    }

    pub fn record_text(&mut self, row: &str) {
        writeln!(self.writer, "{row}").unwrap();
        self.len += row.len() as u64 + 1;
    }

    pub fn flush(&mut self) {
        self.writer.flush().unwrap();
    }

    pub fn record_batch(&mut self, rows: &[u8]) {
        assert_eq!(rows.last(), Some(&b'\n'));
        if !self.writer.buffer().is_empty() {
            self.writer.flush().unwrap();
        }
        // 批次已经在内存中拼好。直接写文件，避免部分写入失败后 BufWriter 析构时重试。
        self.writer.get_mut().write_all(rows).unwrap();
        self.len += rows.len() as u64;
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    pub fn sync(&mut self) {
        self.writer.flush().unwrap();
        self.writer.get_ref().sync_data().expect("同步 JSONL 失败");
    }

    /// 供已预先完成 `flush()` 的并发同步路径使用（如 `Journal::publish` 并行写屏障）。
    pub fn sync_flushed(&self) {
        assert!(self.writer.buffer().is_empty(), "调用 sync_flushed 前必须先 flush 缓冲区");
        self.writer.get_ref().sync_data().expect("同步 JSONL 失败");
    }
}

// 只有缺少换行符的最后一条能是中断留下的残行。
pub(super) fn repair_jsonl(path: &Path, commit_log: bool) {
    let file = match std::fs::File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => panic!("打开 {} 失败：{error}", path.display()),
    };
    let mut reader = BufReader::new(file);
    let mut row = Vec::new();
    let mut offset = 0;
    let mut line = 1;
    loop {
        row.clear();
        let read = reader.read_until(b'\n', &mut row).unwrap();
        if read == 0 {
            break;
        }
        let complete = row.ends_with(b"\n");
        let parsed = serde_json::from_slice::<Value>(&row);
        if let Err(error) = &parsed {
            let partial_utf8 = std::str::from_utf8(&row).is_err_and(|error| {
                error.error_len().is_none()
                    && serde_json::from_slice::<Value>(&row[..error.valid_up_to()]).is_err_and(|error| error.is_eof())
            });
            assert!(!complete && (error.is_eof() || partial_utf8), "{} 第 {} 行损坏：{error}", path.display(), line);
        }
        if !complete {
            let mut file = std::fs::OpenOptions::new().append(true).open(path).unwrap();
            if commit_log || parsed.is_err() {
                file.set_len(offset).unwrap();
            } else {
                file.write_all(b"\n").unwrap();
            }
            break;
        }
        offset += read as u64;
        line += 1;
    }
}

pub(super) fn read_lines<T: serde::de::DeserializeOwned>(path: &Path) -> impl Iterator<Item = T> {
    let file = match std::fs::File::open(path) {
        Ok(file) => Some(file),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => panic!("打开 {} 失败：{error}", path.display()),
    };
    let path = path.to_owned();
    file.into_iter().flat_map(|file| BufReader::new(file).lines()).enumerate().map(move |(line, text)| {
        serde_json::from_str(&text.unwrap())
            .unwrap_or_else(|error| panic!("{} 第 {} 行损坏：{error}", path.display(), line + 1))
    })
}

pub(super) fn publish_array(source: &Path, path: &Path) {
    let temporary = temporary_path(path);
    let mut output = BufWriter::new(std::fs::File::create(&temporary).unwrap());
    write!(output, "[").unwrap();
    let input = BufReader::new(std::fs::File::open(source).unwrap());
    for (index, row) in input.lines().enumerate() {
        if index != 0 {
            write!(output, ",").unwrap();
        }
        writeln!(output, "{}", row.unwrap()).unwrap();
    }
    writeln!(output, "]").unwrap();
    output.flush().unwrap();
    drop(output);
    std::fs::rename(temporary, path).unwrap();
}
