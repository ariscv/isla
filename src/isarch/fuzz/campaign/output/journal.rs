//! 覆盖点字典、样本提交和崩溃恢复。只有提交日志中的完整行能推进输出边界。
use super::{io, read_lines, report, FeedbackRecord, JsonLines, CORPUS, STREAMS};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::File,
    os::unix::fs::FileExt,
    path::Path,
    sync::Arc,
};

const JOURNAL_BATCH: usize = 256;
pub(super) const JOURNAL: &str = "feedback-state.jsonl";
const DICTIONARY: &str = "coverage-points.dict.jsonl";

impl FeedbackRecord {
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

    fn encode(&mut self, record: &mut FeedbackRecord, points: &BTreeMap<String, u64>) -> Vec<u8> {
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

    pub(super) fn checkpoint(&mut self, corpus_len: u64) {
        let mut record = FeedbackRecord::default();
        for (&name, stream) in &self.streams {
            record.stream_ends.insert(name.to_owned(), stream.len());
        }
        record.stream_ends.insert(CORPUS.to_owned(), corpus_len);
        self.streams[DICTIONARY].sync();
        self.file.record(&record);
        self.file.sync();
    }

    pub(super) fn commit(
        &mut self,
        mut record: FeedbackRecord,
        points: Option<&BTreeMap<String, u64>>,
        rows: &BTreeMap<&'static str, Value>,
    ) {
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
        record.rows_sha256 = Some(format!("{:x}", digest.result()));
        serde_json::to_writer(&mut self.pending, &record).unwrap();
        self.pending.push(b'\n');
        self.count += 1;
        if self.count == JOURNAL_BATCH {
            self.sync();
        }
    }

    pub(super) fn sync(&mut self) {
        if self.count == 0 {
            return;
        }
        // 先保证本批数据持久化，避免掉电时提交行先于被引用的输出落盘。
        // 同时提交各文件的同步请求，避免在同一块盘上逐个等待写屏障。
        std::thread::scope(|scope| {
            for name in &self.dirty {
                let stream = &self.streams[name];
                scope.spawn(move || stream.sync());
            }
        });
        self.file.record_batch(&self.pending);
        self.file.sync();
        self.pending.clear();
        self.dirty.clear();
        self.count = 0;
    }
}

impl Drop for Journal {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.sync();
        }
    }
}

pub(in crate::isarch::fuzz) fn recover_history(source: &Path) {
    let journal = source.join(JOURNAL);
    io::repair_jsonl(&journal, true);
    let dictionary = source.join(DICTIONARY);
    io::repair_jsonl(&dictionary, true);
    let mut committed = BTreeSet::new();
    let mut streams = BTreeMap::new();
    let mut records = read_lines::<FeedbackRecord>(&journal).peekable();
    // 新目录和升级后的目录都有字典。仅纯旧目录允许给完整 JSON 补换行。
    let legacy = !dictionary.try_exists().unwrap() && !records.peek().is_some_and(FeedbackRecord::is_checkpoint);
    for name in STREAMS.iter().chain(report::STREAMS) {
        io::repair_jsonl(&source.join(name), !legacy);
    }
    while let Some(record) = records.next_if(|record| !record.is_checkpoint()) {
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
    let checkpoint = records.next();
    for (name, (_, original_len, expected, writer)) in streams {
        if let Some(checkpoint) = &checkpoint {
            assert_eq!(checkpoint.stream_ends[&name], expected, "{name} 升级前后提交位置不一致");
        } else {
            assert!(original_len <= expected, "{name} 存在未记录的完整行");
        }
        if let Some(writer) = writer {
            writer.sync();
        }
    }
    let Some(checkpoint) = checkpoint else { return };
    assert!(checkpoint.rows.is_empty(), "初始提交位置混入旧格式输出");
    let mut ends = checkpoint.stream_ends;
    let mut files = BTreeMap::new();
    for name in STREAMS.iter().chain(report::STREAMS).copied().chain([DICTIONARY]) {
        let path = source.join(name);
        let file = match File::open(&path) {
            Ok(file) => Some(file),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => panic!("打开 {} 失败：{error}", path.display()),
        };
        let len = file.as_ref().map_or(0, |file| file.metadata().unwrap().len());
        assert!(len >= ends[name], "{name} 缺少初始数据");
        files.insert(name, (file, len));
    }
    assert_eq!(files.len(), ends.len(), "未知初始输出流");
    let mut bytes = Vec::new();
    for mut record in records {
        let id = record.sample_id.expect("提交日志缺少样本编号");
        assert!(committed.insert(id), "提交日志重复记录样本 {id}");
        assert!(record.rows.is_empty() && !record.stream_ends.is_empty(), "提交日志格式冲突");
        let mut digest = Sha256::new();
        // 与写入顺序一致，普通流按文件名排序，新增字典项排在最后。
        let dict = record.stream_ends.remove_entry(DICTIONARY);
        for (name, end) in record.stream_ends.into_iter().chain(dict) {
            let start = ends.get_mut(&name).expect("未知样本输出");
            let (file, len) = &files[name.as_str()];
            assert!(end > *start && end <= *len, "{name} 提交位置 {end} 不连续或缺少已提交数据");
            bytes.resize((end - *start).try_into().unwrap(), 0);
            file.as_ref().unwrap().read_exact_at(&mut bytes, *start).unwrap();
            assert_eq!(bytes.last(), Some(&b'\n'), "{name} 提交位置不在行尾");
            digest.input(&bytes);
            *start = end;
        }
        assert_eq!(record.rows_sha256.unwrap(), format!("{:x}", digest.result()), "样本 {id} 输出与日志不符");
    }
    for (name, (_, len)) in files {
        let end = ends[name];
        if len > end {
            let file = File::options().write(true).open(source.join(name)).unwrap();
            // 截断本身可重复，后续提交会在引用新数据前同步该流。
            file.set_len(end).unwrap();
        }
    }
}

#[cfg(test)]
#[test]
fn compact_journal_live_bytes_and_exact_points_across_batch() {
    use serde_json::json;
    let root = std::env::temp_dir().join(format!("compact-batch-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let mut journal = Journal::open(&root, true);
    journal.checkpoint(0);
    let name = |id| {
        format!("\x01f\x02../rtl/encarsia_boom_all30.sv\x01l\x02{id:05}\x01h\x02TOP.core.lsu.{}", "level.".repeat(24))
    };
    let base: BTreeMap<_, _> = (0..2048).map(|id| (name(id), 1)).collect();
    let observation = |id: u64| match id {
        0 => None,
        1 | 256 => Some(BTreeMap::new()),
        2 | 3 => Some(base.clone()),
        _ => {
            let mut map = base.clone();
            map.remove(&name(id));
            map.insert(name(0), id);
            map.insert(name(2048 + id % 3), if id == 4 { u64::MAX } else { 0 });
            Some(map)
        }
    };
    let mut old_bytes = 0;
    for id in 0..257 {
        let points = observation(id);
        let rows: BTreeMap<_, _> = STREAMS
            .iter()
            .chain(report::STREAMS)
            .copied()
            .filter(|&name| name != CORPUS && name != super::HW_ONLY_CORPUS)
            .map(|name| (name, json!({"sample_id":id,"text":"测量"})))
            .collect();
        let old_rows =
            rows.iter().map(|(&name, row)| (name.to_owned(), (journal.streams[name].len(), row.to_string()))).collect();
        let old = FeedbackRecord { sample_id: Some(id), points, rows: old_rows, ..FeedbackRecord::default() };
        old_bytes += serde_json::to_vec(&old).unwrap().len() + 1;
        journal.commit(FeedbackRecord { sample_id: Some(id), ..FeedbackRecord::default() }, old.points.as_ref(), &rows);
        if id == 255 {
            assert_eq!(read_lines::<FeedbackRecord>(&root.join(JOURNAL)).count(), 257);
        }
    }
    drop(journal);
    recover_history(&root);
    let mut table = PointTable::load(&root);
    let mut records = read_lines::<FeedbackRecord>(&root.join(JOURNAL));
    assert!(records.next().unwrap().is_checkpoint());
    for id in 0..257 {
        let mut record = records.next().unwrap();
        assert_eq!(record.sample_id, Some(id));
        assert!(record.rows.is_empty() && record.points.is_none());
        assert_eq!(table.decode(&mut record), observation(id));
    }
    assert!(records.next().is_none());
    assert_eq!(table.names.len(), 2051);
    let bytes = |name| std::fs::metadata(root.join(name)).unwrap().len();
    assert_eq!((old_bytes, bytes(JOURNAL), bytes(DICTIONARY)), (122_484_590, 152_788, 491_130));
    std::fs::remove_dir_all(root).unwrap();
}
