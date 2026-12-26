//! 覆盖点字典、样本提交和崩溃恢复。只有提交日志中的完整行能推进输出边界。
use super::{io, read_lines, report, FeedbackRecord, JsonLines, CORPUS, STREAMS};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::File,
    io::{BufRead, BufReader, Write},
    os::unix::fs::FileExt,
    path::Path,
    sync::Arc,
};

const JOURNAL_BATCH: usize = 256;
const JOURNAL_MAX_PENDING_BYTES: usize = 16 * 1024 * 1024;
pub(super) const JOURNAL: &str = "feedback-state.jsonl";
const DICTIONARY: &str = "coverage-points.dict.jsonl";

// 摘要覆盖实际序列化的元数据，保留差分证据中浮点数的原始文本，避免反序列化后舍入。
fn metadata_digest(mut digest: Sha256, fields: &[u8]) -> String {
    digest.input(fields);
    digest.input(b"}");
    digest.input((fields.len() as u64 + 1).to_le_bytes());
    format!("{:x}", digest.result())
}

impl FeedbackRecord {
    fn append_to(&self, pending: &mut Vec<u8>, digest: Sha256) {
        assert!(self.rows_sha256.is_none() && !self.stream_ends.is_empty());
        let start = pending.len();
        serde_json::to_writer(&mut *pending, self).unwrap();
        assert_eq!(pending.pop(), Some(b'}'));
        let hash = metadata_digest(digest, &pending[start..]);
        writeln!(pending, ",\"rows_sha256\":\"{hash}\"}}").unwrap();
    }

    fn verify(&self, row: &[u8], digest: Sha256) {
        let expected = self.rows_sha256.as_ref().expect("缺少提交摘要");
        let suffix = format!(",\"rows_sha256\":\"{expected}\"}}\n");
        let fields = row.strip_suffix(suffix.as_bytes()).expect("提交摘要格式损坏");
        assert_eq!(expected, &metadata_digest(digest, fields), "提交 {:?} 输出或元数据与日志不符", self.sample_id);
    }

    pub(super) fn is_checkpoint(&self) -> bool {
        self.sample_id.is_none() && !self.stream_ends.is_empty()
    }
}

#[derive(Default)]
pub(super) struct PointTable {
    ids: HashMap<Arc<str>, u32>,
    names: Vec<Arc<str>>,
    // 首次非空观测从 0 起连续分配编号，此后基线不随字典增长。
    baseline: Vec<u64>,
}

impl PointTable {
    fn insert(&mut self, name: &str) -> u32 {
        let id = u32::try_from(self.names.len()).expect("覆盖点编号耗尽");
        let name = Arc::<str>::from(name);
        assert!(self.ids.insert(name.clone(), id).is_none(), "覆盖点字典名称重复");
        self.names.push(name);
        id
    }

    pub(super) fn load(source: &Path) -> Self {
        let mut table = Self::default();
        for (id, name) in read_lines::<(u32, String)>(&source.join(DICTIONARY)) {
            assert_eq!(table.insert(&name), id, "覆盖点字典编号不连续");
        }
        table
    }

    pub(super) fn encode(&mut self, record: &mut FeedbackRecord, points: &BTreeMap<String, u64>) -> Vec<u8> {
        let mut entries = Vec::new();
        let mut seen = vec![false; self.baseline.len()];
        let mut changes = Vec::new();
        for (name, &count) in points {
            let id = match self.ids.get(name.as_str()) {
                Some(&id) => id,
                None => {
                    let id = self.insert(name);
                    serde_json::to_writer(&mut entries, &(id, name)).unwrap();
                    entries.push(b'\n');
                    id
                }
            };
            if let Some(hit) = seen.get_mut(id as usize) {
                *hit = true;
                if self.baseline[id as usize] == count {
                    continue;
                }
            }
            changes.push((id, count));
        }
        if self.baseline.is_empty() && !changes.is_empty() {
            self.baseline = changes.iter().map(|&(_, count)| count).collect();
            record.point_baseline = changes;
        } else {
            record.point_set = Some(changes);
            record.point_drop = seen.iter().enumerate().filter_map(|(id, &hit)| (!hit).then_some(id as u32)).collect();
        }
        entries
    }

    pub(super) fn decode(&mut self, record: &mut FeedbackRecord) -> Option<BTreeMap<String, u64>> {
        if record.point_baseline.is_empty() && record.point_set.is_none() {
            assert!(record.point_drop.is_empty(), "覆盖点删除缺少差分");
            return record.points.take();
        }
        assert!(record.points.is_none(), "同一提交包含两种覆盖点格式");
        if !record.point_baseline.is_empty() {
            assert!(
                self.baseline.is_empty() && record.point_set.is_none() && record.point_drop.is_empty(),
                "覆盖点基线重复或混入差分"
            );
            for (id, count) in record.point_baseline.drain(..) {
                assert_eq!(id as usize, self.baseline.len(), "基线编号不连续");
                self.baseline.push(count);
            }
        }
        let mut counts: Vec<_> = self.baseline.iter().copied().map(Some).collect();
        for id in record.point_drop.drain(..) {
            assert!(counts[id as usize].take().is_some(), "重复删除覆盖点");
        }
        let mut points = BTreeMap::new();
        for (id, count) in record.point_set.take().unwrap_or_default() {
            if let Some(value) = counts.get_mut(id as usize) {
                assert!(value.take().is_some(), "覆盖点差分冲突");
            }
            assert!(points.insert(self.names[id as usize].to_string(), count).is_none(), "重复设置覆盖点");
        }
        points.extend(
            counts
                .into_iter()
                .enumerate()
                .filter_map(|(id, count)| count.map(|count| (self.names[id].to_string(), count))),
        );
        Some(points)
    }
}

pub(super) struct Journal {
    pub(super) streams: BTreeMap<&'static str, JsonLines>,
    pub(super) table: PointTable,
    file: JsonLines,
    pending: Vec<u8>,
    count: usize,
    publishing: bool,
    dirty: BTreeSet<&'static str>,
}

impl Journal {
    pub(super) fn open(output: &Path, resume: bool) -> Self {
        Self {
            streams: STREAMS
                .iter()
                .chain(report::STREAMS)
                .copied()
                .chain([DICTIONARY])
                .filter(|&name| resume || name != CORPUS)
                .map(|name| (name, JsonLines::open(&output.join(name), resume)))
                .collect(),
            table: PointTable::default(),
            file: JsonLines::open(&output.join(JOURNAL), resume),
            pending: Vec::new(),
            count: 0,
            publishing: false,
            dirty: BTreeSet::new(),
        }
    }

    // 导入期间初始语料尚未发布，恢复边界由本目录首次检查点统一确定。
    pub(super) fn import(&mut self, mut record: FeedbackRecord, points: Option<&BTreeMap<String, u64>>) {
        if let Some(points) = points {
            let entries = self.table.encode(&mut record, points);
            if !entries.is_empty() {
                self.streams.get_mut(DICTIONARY).unwrap().record_batch(&entries);
            }
        }
        self.file.record(&record);
    }

    pub(super) fn checkpoint(&mut self, output: &Path) {
        self.file.flush();
        for stream in self.streams.values_mut() {
            stream.flush();
        }
        let mut record = FeedbackRecord::default();
        for (&name, stream) in &self.streams {
            record.stream_ends.insert(name.to_owned(), stream.len());
        }
        let mut corpus = output.join(CORPUS);
        if !self.streams.contains_key(CORPUS) {
            corpus = io::temporary_path(&corpus);
            record.stream_ends.insert(CORPUS.to_owned(), corpus.metadata().unwrap().len());
        }
        self.streams.get_mut(DICTIONARY).unwrap().sync();
        // 包括跨目录导入的历史或原地升级的旧日志，此时初始语料可能尚未改名。
        let mut digest = Sha256::new();
        let mut buffer = vec![0; 64 * 1024];
        hash_range(&mut digest, &File::open(output.join(JOURNAL)).unwrap(), JOURNAL, 0, self.file.len(), &mut buffer);
        initial_streams(output, &corpus, &record.stream_ends, &mut digest, &mut buffer);
        record.append_to(&mut self.pending, digest);
        self.file.record_batch(&self.pending);
        self.pending.clear();
        self.file.sync();
    }

    pub(super) fn commit(
        &mut self,
        mut record: FeedbackRecord,
        points: Option<&BTreeMap<String, u64>>,
        rows: &BTreeMap<&'static str, Value>,
    ) {
        assert!(!self.publishing, "上次发布未完成");
        let mut digest = Sha256::new();
        for (&name, row) in rows {
            let stream = self.streams.get_mut(name).unwrap();
            let text = serde_json::to_string(row).unwrap();
            stream.record_text(&text);
            digest.input(text.as_bytes());
            digest.input(b"\n");
            self.dirty.insert(name);
            record.stream_ends.insert(name.to_owned(), stream.len());
        }
        if let Some(points) = points {
            let entries = self.table.encode(&mut record, points);
            if !entries.is_empty() {
                let dict = self.streams.get_mut(DICTIONARY).unwrap();
                dict.record_batch(&entries);
                digest.input(&entries);
                self.dirty.insert(DICTIONARY);
                record.stream_ends.insert(DICTIONARY.to_owned(), dict.len());
            }
        }
        record.append_to(&mut self.pending, digest);
        self.count += 1;
        if self.count >= JOURNAL_BATCH || self.pending.len() >= JOURNAL_MAX_PENDING_BYTES {
            self.sync();
        }
    }

    pub(super) fn flush_streams(&mut self) {
        for name in &self.dirty {
            self.streams.get_mut(name).unwrap().flush();
        }
    }

    pub(super) fn sync(&mut self) {
        self.publish(|file, pending| {
            file.record_batch(pending);
            file.sync();
        });
    }

    fn publish(&mut self, write: impl FnOnce(&mut JsonLines, &[u8])) {
        assert!(!self.publishing, "上次发布未完成");
        if self.count == 0 {
            return;
        }
        // 部分写入或同步失败后无法确定已发布多少行，只允许重新打开并恢复。
        self.publishing = true;
        for name in &self.dirty {
            self.streams.get_mut(name).unwrap().flush();
        }
        // 先保证本批数据持久化，避免掉电时提交行先于被引用的输出落盘。
        // 同时提交各文件的同步请求，避免在同一块盘上逐个等待写屏障。
        std::thread::scope(|scope| {
            for name in &self.dirty {
                let stream = &self.streams[name];
                scope.spawn(move || stream.sync_flushed());
            }
        });
        write(&mut self.file, &self.pending);
        self.pending.clear();
        if self.pending.capacity() > JOURNAL_MAX_PENDING_BYTES {
            self.pending.shrink_to(0);
        }
        self.dirty.clear();
        self.count = 0;
        self.publishing = false;
    }
}

impl Drop for Journal {
    fn drop(&mut self) {
        if !self.publishing && !std::thread::panicking() {
            self.sync();
        }
    }
}

fn recover_legacy(source: &Path) {
    let journal = source.join(JOURNAL);
    io::repair_jsonl(&journal, true);
    for name in STREAMS.iter().chain(report::STREAMS) {
        io::repair_jsonl(&source.join(name), false);
    }
    let mut committed = BTreeSet::new();
    let mut streams = BTreeMap::new();
    for record in read_lines::<FeedbackRecord>(&journal) {
        assert!(record.stream_ends.is_empty(), "缺少初始提交位置");
        if let Some(id) = record.sample_id {
            assert!(committed.insert(id), "提交日志重复记录样本 {id}");
        } else {
            assert!(record.rows.is_empty(), "提交日志缺少样本编号");
        }
        for (name, (offset, row)) in record.rows {
            assert!(
                STREAMS.contains(&name.as_str()) || report::STREAMS.contains(&name.as_str()),
                "未知样本输出：{name}"
            );
            let path = source.join(&name);
            let (reader, original_len, expected, writer) = streams.entry(name).or_insert_with(|| {
                let reader = match File::open(&path) {
                    Ok(file) => Some(file),
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                    Err(error) => panic!("打开 {} 失败：{error}", path.display()),
                };
                let len = reader.as_ref().map_or(0, |file| file.metadata().unwrap().len());
                assert!(offset <= len, "{} 缺少提交前的历史数据", path.display());
                (reader, len, offset, None::<JsonLines>)
            });
            assert_eq!(*expected, offset, "{} 提交位置不连续", path.display());
            let end = offset + row.len() as u64 + 1;
            if offset < *original_len {
                let mut bytes = vec![0; row.len() + 1];
                reader
                    .as_ref()
                    .unwrap()
                    .read_exact_at(&mut bytes, offset)
                    .unwrap_or_else(|error| panic!("{} 提交位置 {offset} 读取失败：{error}", path.display()));
                assert!(
                    bytes.last() == Some(&b'\n') && &bytes[..row.len()] == row.as_bytes(),
                    "{} 提交位置 {offset} 与日志不符",
                    path.display()
                );
            } else {
                assert!(
                    !row.contains('\n') && serde_json::from_str::<Value>(&row).is_ok(),
                    "{} 提交位置 {offset} 的行损坏",
                    path.display()
                );
                let writer = writer.get_or_insert_with(|| JsonLines::open(&path, true));
                assert_eq!(writer.len(), offset, "{} 恢复位置不连续", path.display());
                writer.record_text(&row);
            }
            *expected = end;
        }
    }
    for (name, (_, original_len, expected, writer)) in streams {
        assert!(original_len <= expected, "{name} 存在未记录的完整行");
        if let Some(mut writer) = writer {
            writer.sync();
        }
    }
}

// 固定缓冲区同时处理大型初始语料和单次增量，不按日志中的偏移分配内存。
fn hash_range(digest: &mut Sha256, file: &File, name: &str, mut start: u64, end: u64, buffer: &mut [u8]) {
    while start < end {
        let len = (end - start).min(buffer.len() as u64) as usize;
        file.read_exact_at(&mut buffer[..len], start).unwrap_or_else(|err| panic!("{name} 读取 {start} 失败：{err}"));
        digest.input(&buffer[..len]);
        start += len as u64;
        if start == end {
            assert_eq!(buffer[len - 1], b'\n', "{name} 提交位置不在行尾");
        }
    }
}

fn initial_streams(
    source: &Path,
    corpus: &Path,
    ends: &BTreeMap<String, u64>,
    digest: &mut Sha256,
    buffer: &mut [u8],
) -> BTreeMap<&'static str, (File, u64)> {
    let mut files = BTreeMap::new();
    for name in STREAMS.iter().chain(report::STREAMS).copied().chain([DICTIONARY]) {
        let path = if name == CORPUS { corpus.to_owned() } else { source.join(name) };
        let file = File::open(&path).unwrap_or_else(|err| panic!("打开 {} 失败：{err}", path.display()));
        let len = file.metadata().unwrap().len();
        assert!(len >= ends[name], "{name} 缺少初始数据");
        hash_range(digest, &file, name, 0, ends[name], buffer);
        files.insert(name, (file, len));
    }
    assert_eq!(files.len(), ends.len(), "未知初始输出流");
    files
}

pub(in crate::isarch::fuzz) fn recover_history(source: &Path) {
    let journal = source.join(JOURNAL);
    let dictionary = source.join(DICTIONARY);
    if !journal.try_exists().unwrap() {
        assert!(!dictionary.try_exists().unwrap(), "缺少提交日志");
        return recover_legacy(source);
    }
    let mut reader = BufReader::new(File::open(&journal).unwrap());
    let mut row = Vec::new();
    let mut committed = BTreeSet::new();
    let mut history = Sha256::new();
    let mut buffer = vec![0; 64 * 1024];
    let mut offset = 0;
    let mut line = 0;
    let mut ends = BTreeMap::new();
    let mut files = BTreeMap::new();
    loop {
        row.clear();
        reader.read_until(b'\n', &mut row).unwrap();
        if !row.ends_with(b"\n") {
            break;
        }
        line += 1;
        offset += row.len() as u64;
        let record: FeedbackRecord =
            serde_json::from_slice(&row).unwrap_or_else(|err| panic!("{} 第 {line} 行损坏：{err}", journal.display()));
        if let Some(id) = record.sample_id {
            assert!(committed.insert(id), "提交日志重复记录样本 {id}");
        }
        if ends.is_empty() {
            if !record.is_checkpoint() {
                assert!(record.stream_ends.is_empty() && record.rows_sha256.is_none(), "缺少初始提交位置");
                assert!(record.sample_id.is_some() || record.rows.is_empty(), "提交日志缺少样本编号");
                history.input(&row);
                continue;
            }
            assert!(record.rows.is_empty(), "初始提交位置混入旧格式输出");
            files = initial_streams(source, &source.join(CORPUS), &record.stream_ends, &mut history, &mut buffer);
            record.verify(&row, history.clone());
            ends = record.stream_ends;
            continue;
        }
        record.sample_id.expect("提交日志缺少样本编号");
        assert!(record.rows.is_empty() && !record.stream_ends.is_empty(), "提交日志格式冲突");
        let mut digest = Sha256::new();
        // 与写入顺序一致，普通流按文件名排序，新增字典项排在最后。
        let dict = record.stream_ends.get_key_value(DICTIONARY);
        for (name, &end) in record.stream_ends.iter().filter(|(name, _)| name.as_str() != DICTIONARY).chain(dict) {
            let start = ends.get_mut(name).expect("未知样本输出");
            let (file, len) = &files[name.as_str()];
            assert!(end > *start && end <= *len, "{name} 提交位置 {end} 不连续或缺少已提交数据");
            hash_range(&mut digest, file, name, *start, end, &mut buffer);
            *start = end;
        }
        record.verify(&row, digest);
    }
    if ends.is_empty() {
        assert!(!dictionary.try_exists().unwrap(), "缺少初始提交位置");
        return recover_legacy(source);
    }
    // 所有完整提交都通过验证后，才允许改动文件，包括日志自身的残行。
    ends.insert(JOURNAL.to_owned(), offset);
    let journal_len = reader.get_ref().metadata().unwrap().len();
    for (name, len) in files.into_iter().map(|(name, (_, len))| (name, len)).chain([(JOURNAL, journal_len)]) {
        if len > ends[name] {
            File::options().write(true).open(source.join(name)).unwrap().set_len(ends[name]).unwrap();
        }
    }
}

#[cfg(test)]
mod tests;
