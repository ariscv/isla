use super::*;
use serde_json::json;
use std::{fs, io::Write, path::PathBuf};

#[test]
fn compact_journal_live_bytes_and_exact_points_across_batch() {
    let root = directory("batch");
    let mut journal = Journal::open(&root, true);
    journal.checkpoint(&root);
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
            .filter(|&name| name != CORPUS && name != super::super::HW_ONLY_CORPUS)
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
    assert_eq!((old_bytes, bytes(JOURNAL), bytes(DICTIONARY)), (122_484_590, 152_869, 491_130));
    std::fs::remove_dir_all(root).unwrap();
}

const LEDGER: &str = "ledger.jsonl";

fn directory(case: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("compact-{case}-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    root
}

fn snapshot(root: &Path) -> BTreeMap<&'static str, Vec<u8>> {
    STREAMS
        .iter()
        .chain(report::STREAMS)
        .copied()
        .chain([DICTIONARY, JOURNAL])
        .map(|name| (name, fs::read(root.join(name)).unwrap()))
        .collect()
}

fn reject_unchanged(root: &Path, expected_diag: &str) {
    let before = snapshot(root);
    let err = std::panic::catch_unwind(|| recover_history(root)).expect_err("损坏日志必须被明确完整性错误拒绝");
    let msg =
        err.downcast_ref::<String>().map(String::as_str).or_else(|| err.downcast_ref::<&str>().copied()).unwrap_or("");
    assert!(msg.contains(expected_diag), "完整性拒绝必须命中精确诊断 {expected_diag:?}，实际 panic: {msg:?}");
    assert_eq!(snapshot(root), before);
}

fn append(journal: &mut Journal, id: u64) {
    let points = BTreeMap::from([("a".into(), id), (format!("p{id}"), 1)]);
    journal.commit(
        FeedbackRecord { sample_id: Some(id), ..FeedbackRecord::default() },
        Some(&points),
        &BTreeMap::from([(LEDGER, json!({"sample_id":id})), ("mutants.jsonl", json!([id]))]),
    );
}

#[test]
fn compact_journal_checkpoint_and_metadata_damage_is_read_only() {
    let root = directory("digest");
    let mut journal = Journal::open(&root, true);
    journal.streams.get_mut("findings.jsonl").unwrap().record_batch(b"[1]\n[2]\n");
    journal.checkpoint(&root);
    append(&mut journal, 1);
    append(&mut journal, 2);
    journal.commit(
        FeedbackRecord {
            sample_id: Some(3),
            perf: BTreeMap::from([("cycles".into(), 5)]),
            model: Some(super::super::Feature::example("0", "cause:2")),
            difftest: Some(super::super::RecordedFinding {
                index: 3,
                identity: Value::Null,
                observation: json!({"elapsed":0.12345678901234568}),
                finding: None,
            }),
            ..FeedbackRecord::default()
        },
        None,
        &BTreeMap::from([(LEDGER, json!({"sample_id":3}))]),
    );
    drop(journal);
    recover_history(&root);
    let path = root.join(JOURNAL);
    let original = fs::read_to_string(&path).unwrap();
    for (from, to, expected_diag) in [
        (r#""findings.jsonl":8"#, r#""findings.jsonl":6"#, "findings.jsonl 提交位置不在行尾"),
        (r#""findings.jsonl":8"#, r#""findings.jsonl":4"#, "提交 None 输出或元数据与日志不符"),
        (r#""point_set":[[0,2],[2,1]]"#, r#""point_set":[[0,9],[2,1]]"#, "提交 Some(2) 输出或元数据与日志不符"),
        (r#""sample_id":2"#, r#""sample_id":9"#, "提交 Some(9) 输出或元数据与日志不符"),
        (r#""point_baseline":[[0,1]"#, r#""point_baseline":[[0,7]"#, "提交 Some(1) 输出或元数据与日志不符"),
        (r#""point_drop":[1]"#, r#""point_drop":[0]"#, "提交 Some(2) 输出或元数据与日志不符"),
        (r#""cycles":5"#, r#""cycles":9"#, "提交 Some(3) 输出或元数据与日志不符"),
        ("cause:2", "cause:7", "提交 Some(3) 输出或元数据与日志不符"),
        (r#""index":3"#, r#""index":7"#, "提交 Some(3) 输出或元数据与日志不符"),
    ] {
        assert_eq!(original.matches(from).count(), 1);
        let damaged = original.replace(from, to);
        assert_eq!(damaged.len(), original.len());
        fs::write(&path, format!("{damaged}{{")).unwrap();
        reject_unchanged(&root, expected_diag);
    }
    fs::write(&path, original).unwrap();
    fs::write(root.join("findings.jsonl"), b"[9]\n[2]\n").unwrap();
    reject_unchanged(&root, "提交 None 输出或元数据与日志不符");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_validates_before_repair_and_discards_arbitrary_tail() {
    let root = directory("tails");
    let mut journal = Journal::open(&root, true);
    journal.checkpoint(&root);
    append(&mut journal, 1);
    drop(journal);
    let expected = snapshot(&root);
    for name in [LEDGER, DICTIONARY] {
        let path = root.join(name);
        let data = &expected[name];
        fs::write(&path, [&data[..data.len() - 1], b" "].concat()).unwrap();
        fs::OpenOptions::new().append(true).open(root.join("corpus.jsonl")).unwrap().write_all(b"{").unwrap();
        reject_unchanged(&root, &format!("{name} 提交位置不在行尾"));
        fs::write(path, data).unwrap();
    }
    for name in [LEDGER, DICTIONARY, JOURNAL] {
        fs::OpenOptions::new().append(true).open(root.join(name)).unwrap().write_all(b"\0\0\xff").unwrap();
    }
    recover_history(&root);
    assert_eq!(snapshot(&root), expected);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_crashes_at_batch_boundaries() {
    let root = directory("boundaries");
    let mut journal = Journal::open(&root, true);
    journal.checkpoint(&root);
    let initial = snapshot(&root);
    for id in 1..=128 {
        append(&mut journal, id);
    }
    journal.flush_streams();
    let mut half = snapshot(&root);
    half.get_mut(JOURNAL).unwrap().extend_from_slice(&journal.pending);
    for id in 129..=255 {
        append(&mut journal, id);
    }
    let pending = snapshot(&root);
    assert_eq!(pending[JOURNAL], initial[JOURNAL]);
    append(&mut journal, 256);
    let full = snapshot(&root);
    drop(journal);
    assert_eq!(full[JOURNAL].split_inclusive(|&c| c == b'\n').count(), 257);
    assert_eq!(full[DICTIONARY].split_inclusive(|&c| c == b'\n').count(), 257);
    let mut interrupted = full.clone();
    interrupted.insert(JOURNAL, [&half[JOURNAL][..], b"{\"sample_id\":129,"].concat());
    let mut orphan = full.clone();
    orphan.get_mut(DICTIONARY).unwrap().extend_from_slice(b"[257,\"p257\"]\n");
    for (image, expected, count) in [(&pending, &initial, 0), (&interrupted, &half, 128), (&orphan, &full, 256)] {
        for (&name, bytes) in image {
            fs::write(root.join(name), bytes).unwrap();
        }
        for _ in 0..2 {
            recover_history(&root);
            assert_eq!(snapshot(&root), *expected);
            let records: Vec<_> = read_lines::<FeedbackRecord>(&root.join(JOURNAL)).map(|r| r.sample_id).collect();
            assert_eq!(records, std::iter::once(None).chain((1..=count).map(Some)).collect::<Vec<_>>());
            let names = PointTable::load(&root).names;
            let expected_names: Vec<Arc<str>> = if count == 0 {
                vec![]
            } else {
                std::iter::once(Arc::from("a")).chain((1..=count).map(|id| Arc::from(format!("p{id}")))).collect()
            };
            assert_eq!(names, expected_names);
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_upgrade_and_resume_preserve_exact_history() {
    use super::super::{CampaignOutput, Directory, Feature, FeedbackSelection, FeedbackState};
    use crate::isarch::fuzz::campaign::tests::test_options;
    use std::time::Instant;

    let root = directory("upgrade");
    let options = test_options(&root);
    let classes = [Feature::example("0", "cause:2").identity];
    let directory = Directory { classes: BTreeMap::from([(classes[0].clone(), (0, 0))]), entries: BTreeMap::new() };
    let selection = FeedbackSelection::All;
    let open = || {
        recover_history(&root);
        CampaignOutput::open(
            &options,
            None,
            &directory,
            &[],
            &classes,
            FeedbackState::new(&selection),
            &selection,
            (Some(&root), true),
            Instant::now(),
            false,
        )
    };
    let old = b"{\"sample_id\":7,\"points\":{\"old\":3},\"rows\":{\"mutants.jsonl\":[0,\"[7]\"]}}\n";
    fs::write(root.join(JOURNAL), old).unwrap();
    fs::write(root.join("mutants.jsonl"), b"[7").unwrap();
    let (mut writer, state, last) = open();
    assert_eq!(last, Some(7));
    assert_eq!(state.feedback.snapshot()["verilator_cov"]["hits"], json!({"old":3}));
    let upgraded = snapshot(&root);
    assert_eq!(&upgraded[JOURNAL][..old.len()], old);
    let checkpoint: Value = serde_json::from_slice(&upgraded[JOURNAL][old.len()..]).unwrap();
    let ends: BTreeMap<_, _> = STREAMS
        .iter()
        .chain(report::STREAMS)
        .copied()
        .chain([DICTIONARY])
        .map(|name| (name, if name == "mutants.jsonl" { 4 } else { 0 }))
        .collect();
    assert_eq!(checkpoint["stream_ends"], json!(ends));
    assert_eq!(upgraded["mutants.jsonl"], b"[7]\n");
    assert_eq!(upgraded[DICTIONARY], b"");
    for id in [8, 9] {
        let points = if id == 8 {
            BTreeMap::from([("a".into(), 4), ("b".into(), 5)])
        } else {
            BTreeMap::from([("b".into(), 5), ("c".into(), 6)])
        };
        writer.journal.commit(
            FeedbackRecord { sample_id: Some(id), ..FeedbackRecord::default() },
            Some(&points),
            &BTreeMap::from([("mutants.jsonl", json!([id]))]),
        );
        writer.journal.sync();
        drop(writer);
        let saved = snapshot(&root);
        assert_eq!(&saved[JOURNAL][..upgraded[JOURNAL].len()], &upgraded[JOURNAL]);
        let records: Vec<Value> = read_lines(&root.join(JOURNAL)).collect();
        assert_eq!(records[2]["point_baseline"], json!([[0, 4], [1, 5]]));
        assert_eq!(records[2]["stream_ends"], json!({"mutants.jsonl":8,DICTIONARY:16}));
        let hits = if id == 8 {
            assert_eq!(records.len(), 3);
            assert_eq!(saved["mutants.jsonl"], b"[7]\n[8]\n");
            assert_eq!(saved[DICTIONARY], b"[0,\"a\"]\n[1,\"b\"]\n");
            json!({"old":3,"a":4,"b":5})
        } else {
            assert_eq!(records.len(), 4);
            assert_eq!(records[3]["point_set"], json!([[2, 6]]));
            assert_eq!(records[3]["point_drop"], json!([0]));
            assert_eq!(records[3]["stream_ends"], json!({"mutants.jsonl":12,DICTIONARY:24}));
            assert_eq!(saved["mutants.jsonl"], b"[7]\n[8]\n[9]\n");
            assert_eq!(saved[DICTIONARY], b"[0,\"a\"]\n[1,\"b\"]\n[2,\"c\"]\n");
            json!({"old":3,"a":4,"b":10,"c":6})
        };
        assert_eq!(records[2]["sample_id"], 8);
        assert_eq!(records.last().unwrap()["sample_id"], id);
        for _ in 0..2 {
            let (resumed, state, last) = open();
            assert_eq!(last, Some(id));
            assert_eq!(resumed.journal.table.baseline, [4, 5]);
            assert_eq!(state.feedback.snapshot()["verilator_cov"]["hits"], hits);
            drop(resumed);
            assert_eq!(snapshot(&root), saved);
        }
        writer = open().0;
    }
    drop(writer);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn compact_journal_failed_publication_is_never_retried() {
    for partial in [true, false] {
        let root = directory("publication");
        let mut journal = Journal::open(&root, true);
        journal.checkpoint(&root);
        let initial = snapshot(&root);
        append(&mut journal, 1);
        append(&mut journal, 2);
        let mut expected = initial[JOURNAL].clone();
        let first = journal.pending.split_inclusive(|&c| c == b'\n').next().unwrap();
        expected.extend_from_slice(if partial { first } else { &journal.pending });
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            journal.publish(|file, bytes| {
                if partial {
                    file.record_batch(bytes.split_inclusive(|&c| c == b'\n').next().unwrap());
                    panic!("注入写入中断");
                }
                file.record_batch(bytes);
                panic!("注入同步失败");
            });
        }));
        assert!(failure.is_err());
        assert_eq!(fs::read(root.join(JOURNAL)).unwrap(), expected);
        // 模拟上层捕获异常后再次收尾，随后正常析构。
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| journal.sync())).is_err());
        drop(journal);
        assert_eq!(fs::read(root.join(JOURNAL)).unwrap(), expected);
        recover_history(&root);
        assert_eq!(
            fs::read(root.join(LEDGER)).unwrap(),
            if partial {
                b"{\"sample_id\":1}\n".as_slice()
            } else {
                b"{\"sample_id\":1}\n{\"sample_id\":2}\n".as_slice()
            }
        );
        fs::remove_dir_all(root).unwrap();
    }
}

#[test]
fn 提交日志超过十六兆字节上限提前刷盘并缩容() {
    let root = directory("pending-bytes");
    let mut journal = Journal::open(&root, true);
    journal.checkpoint(&root);
    let payload = "x".repeat(1024 * 1024);
    let make_record = |id| FeedbackRecord {
        sample_id: Some(id),
        perf: BTreeMap::from([(payload.clone(), id)]),
        ..FeedbackRecord::default()
    };
    let rows = |id| BTreeMap::from([(LEDGER, json!({"sample_id":id}))]);

    // 15 条共约 15 MiB，未达到 16 MiB 上限且条数远小于 256，不应刷盘
    for id in 1..=15 {
        journal.commit(make_record(id), None, &rows(id));
    }
    assert_eq!(journal.count, 15);
    assert!(journal.pending.len() < JOURNAL_MAX_PENDING_BYTES);
    assert_eq!(read_lines::<FeedbackRecord>(&root.join(JOURNAL)).count(), 1);

    // 第 16 条使缓冲超过 16 MiB，即使条数 < 256 也必须立即刷盘、清空 pending 并释放超额容量
    journal.commit(make_record(16), None, &rows(16));
    assert_eq!(journal.count, 0);
    assert!(journal.pending.is_empty());
    assert_eq!(journal.pending.capacity(), 0);
    assert_eq!(read_lines::<FeedbackRecord>(&root.join(JOURNAL)).count(), 17);

    drop(journal);
    recover_history(&root);
    assert_eq!(read_lines::<FeedbackRecord>(&root.join(JOURNAL)).count(), 17);
    fs::remove_dir_all(root).unwrap();
}
