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

pub(super) struct JsonLines(BufWriter<std::fs::File>);

impl JsonLines {
    pub fn open(path: &Path, append: bool) -> Self {
        let file = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .append(append)
            .truncate(!append)
            .open(path)
            .expect("打开 JSONL 失败");
        Self(BufWriter::new(file))
    }

    pub fn record(&mut self, row: &impl Serialize) {
        serde_json::to_writer(&mut self.0, row).expect("写入 JSONL 失败");
        writeln!(self.0).unwrap();
        self.0.flush().unwrap();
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
