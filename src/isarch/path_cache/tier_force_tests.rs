use super::tests::{region, TempDiscoveryDir};
use super::tiers::{CacheTier, TierManifest, TierSummary};
use super::*;
use crate::isarch::{input_plan_tests::TestTarget, resident::PathPositionSemantics, solve_summary::SolveSummary};
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::SamplePath,
    ir::{Symtab, Val},
    smt::{
        smtlib::{Def, Ty},
        Checkpoint, DefAttrs, Event,
    },
    source_loc::SourceLoc,
};
use std::panic::{catch_unwind, AssertUnwindSafe};

#[test]
fn tier_manifest_parses_filters_summarizes_and_rejects_duplicates() {
    assert_eq!(json!([CacheTier::Fast, CacheTier::Medium, CacheTier::Slow]), json!(["fast", "medium", "slow"]));
    let input = r#"
model = "toy"
[[entries]]
clause = "sum"
tier = "fast"
seconds = 0.25
note = "整数运算"
[[entries]]
clause = "copy"
tier = "medium"
[[entries]]
clause = "scan"
tier = "slow"
"#;
    let manifest = TierManifest::from_toml_str(input).unwrap();
    assert_eq!(manifest.model, "toy");
    assert_eq!(manifest.entries[0].seconds, Some(0.25));
    assert_eq!(manifest.entries[0].note.as_deref(), Some("整数运算"));
    assert_eq!(manifest.tier_of("sum"), Some(CacheTier::Fast));
    assert_eq!(manifest.tier_of("copy"), Some(CacheTier::Medium));
    assert_eq!(manifest.tier_of("scan"), Some(CacheTier::Slow));
    assert_eq!(manifest.tier_of("other"), None);
    let clauses = ["scan", "other", "sum", "copy"].map(String::from);
    assert_eq!(manifest.filter_clauses(&clauses, CacheTier::Fast), ["sum"]);
    assert!(manifest.filter_clauses(&clauses[..2], CacheTier::Fast).is_empty());
    let summary = manifest.summarize(&clauses);
    assert_eq!(
        summary,
        TierSummary {
            fast: vec!["sum".into()],
            medium: vec!["copy".into()],
            slow: vec!["scan".into()],
            unknown: vec!["other".into()],
        }
    );
    assert_eq!(summary.format_summary(), "fast: sum\nmedium: copy\nslow: scan\nunknown: other");
    let file = TempDiscoveryDir::new("tiers");
    let path = file.join("toy.toml");
    fs::write(&path, input).unwrap();
    assert_eq!(TierManifest::load(&path).unwrap(), manifest);
    let duplicate = format!("{input}\n[[entries]]\nclause = 'sum'\ntier = 'slow'\n");
    assert!(TierManifest::from_toml_str(&duplicate).is_err());
}

fn layout(size: u64) -> ManifestMemoryLayout {
    ManifestMemoryLayout::normalized(vec![region("ram", 0x1000, size, "pma", true, false)]).unwrap()
}

fn arithmetic_path() -> ResidentPath<B64> {
    ResidentPath {
        coverage: ClauseCoverage { position: PathPositionSemantics::Independent, ..ClauseCoverage::complete(1) },
        clause_id: "toy".into(),
        signature: 42,
        checkpoint: Checkpoint::new(),
        path: SamplePath {
            pre: Default::default(),
            post: Default::default(),
            result: Val::Bits(B64::new(7, 8)),
            memory: vec![],
            memory_guards: Default::default(),
            register_write_guards: Default::default(),
            terminal: Default::default(),
        },
        records: Default::default(),
        pure_definitions: vec![],
    }
}

fn read_path() -> ResidentPath<B64> {
    let mut path = arithmetic_path();
    path.path.memory.push(Event::ReadMem {
        value: Val::Bits(B64::new(7, 8)),
        read_kind: Val::Unit,
        address: Val::Bits(B64::new(0x1000, 64)),
        bytes: 1,
        tag_value: None,
        opts: Default::default(),
        region: "ram",
    });
    path
}

fn save_fixture(dir: &Path) -> Value {
    let path = read_path();
    save(
        &Options { write: Some(dir.into()), format: vec![Encoding::Json], ..Default::default() },
        "toy",
        path.coverage,
        &[path],
        &[Facts { proof_version: Some(2), guard_unique: true, post_unique: true, simple_pre: true }.into()],
        &SharedState::empty(Symtab::new()),
        &TestTarget::default(),
        Some(layout(0x1000)),
        &SolveSummary::default().json(),
        &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"original"}}),
        &mut Timing::default(),
        &Stages::new(None, Instant::now()),
    );
    serde_json::from_reader(File::open(dir.join("manifest.json")).unwrap()).unwrap()
}

fn options(root: &Path, forced: &[&Path]) -> Options {
    let mut cli = getopts::Options::new();
    Options::add_cli(&mut cli);
    let mut args = vec!["--path-cache-read", root.to_str().unwrap()];
    for dir in forced {
        args.extend(["--force-cache", dir.to_str().unwrap()]);
    }
    Options::parse(&cli.parse(args).unwrap())
}

fn read(dir: &Path, options: &Options, size: u64) -> Loaded<B64> {
    load_with_manifest_clause(
        dir,
        options,
        &SharedState::empty(Symtab::new()),
        Some(&layout(size)),
        &Stages::new(Some(dir), Instant::now()),
    )
}

#[test]
fn load_ignores_binary_sha256_and_commit_changes() {
    let temp = TempDiscoveryDir::new("source");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir);
    manifest["source"]["binary"]["sha256"] = json!("other-binary");
    manifest["source"]["commit"] = json!("other-commit");
    fs::write(dir.join("manifest.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();
    let loaded = read(&dir, &options(&dir, &[]), 0x1000);
    assert_eq!(loaded.manifest.source.binary.sha256, "other-binary");
    assert_eq!(loaded.path_signatures, [42]);
    assert!(!loaded.forced_legacy);
}

#[test]
fn memory_layout_check_respects_real_memory_events() {
    let cached = layout(0x1000);
    let current = layout(0x2000);
    let mut write = arithmetic_path();
    let value = Sym::from_u32(0);
    let declaration = Event::Smt(Def::DeclareConst(value, Ty::Bool), DefAttrs::default(), SourceLoc::unknown());
    let event = Event::WriteMem {
        value,
        write_kind: Val::Unit,
        address: Val::Bits(B64::new(0x1000, 64)),
        data: Val::Bits(B64::new(7, 8)),
        bytes: 1,
        tag_value: None,
        opts: Default::default(),
        region: "ram",
    };
    // 仅检查点有写事件，样例路径的访存列表为空。
    let segment = dto::Segment { id: 0, parent: None, checkpoints: 0, events: vec![declaration.into(), event.into()] };
    write.checkpoint =
        TraceReader::new(&[segment]).restore(&dto::CheckpointData { num: 1, next_var: 1, leaf: Some(0) });
    let pure = paths_have_memory_events(&[arithmetic_path()]);
    let read = paths_have_memory_events(&[arithmetic_path(), read_path()]);
    let trace = paths_have_memory_events(&[write]);
    assert_eq!((pure, read, trace), (false, true, true));
    let single = |has_memory| validate_manifest_memory_layout("toy", Some(&cached), Some(&current), has_memory);
    let multi = |a, b| validate_multi_cache_memory_layouts("toy", Some(&cached), a, "peer", Some(&current), b);
    assert_eq!(single(pure), Ok(()));
    assert_eq!(multi(pure, read), Ok(()));
    assert_eq!(multi(read, pure), Ok(()));
    for err in [single(read).unwrap_err(), single(trace).unwrap_err(), multi(read, trace).unwrap_err()] {
        assert!(
            err.contains("toy")
                && err.contains("pma:ram@0x1000")
                && err.contains("size=0x1000")
                && err.contains("size=0x2000"),
            "{err}"
        );
    }
}

#[test]
fn force_cache_only_relaxes_specified_legacy_cache() {
    let temp = TempDiscoveryDir::new("legacy");
    let root = temp.to_path_buf();
    let a = temp.join("A");
    let b = temp.join("B");
    for dir in [&a, &b] {
        let mut manifest = save_fixture(dir);
        manifest.as_object_mut().unwrap().remove("position_coverage").unwrap();
        fs::write(dir.join("manifest.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();
    }
    let strict = options(&root, &[]);
    let only_a = options(&root, &[&b.join("../A/.")]);
    let rejected = |dir: &Path, opts: &Options, size| catch_unwind(AssertUnwindSafe(|| read(dir, opts, size))).is_err();
    assert!(rejected(&a, &strict, 0x2000));
    assert!(rejected(&b, &strict, 0x2000));
    assert!(rejected(&b, &only_a, 0x2000));
    let loaded = read(&a, &only_a, 0x2000);
    assert!(loaded.forced_legacy);
    assert_eq!(loaded.path_signatures, [42]);
    assert!(fs::read_to_string(a.join("path-cache-stages.jsonl")).unwrap().contains("\"forced_legacy\":true"));
    // 布局一致时也必须单独检查旧的位置语义。
    assert!(rejected(&b, &only_a, 0x1000));
    let both = options(&root, &[&a, &b]);
    assert!(read(&a, &both, 0x2000).forced_legacy);
    assert!(read(&b, &both, 0x2000).forced_legacy);

    let file = b.join("manifest.json");
    let mut manifest: Value = serde_json::from_reader(File::open(&file).unwrap()).unwrap();
    manifest["position_coverage"] = json!(ClauseCoverage::complete(1));
    assert_eq!(manifest["position_coverage"]["position"], "EntryOnly");
    manifest["position_coverage"].as_object_mut().unwrap().remove("proof_version").unwrap();
    fs::write(file, serde_json::to_vec(&manifest).unwrap()).unwrap();
    assert!(rejected(&b, &strict, 0x1000));
    assert!(read(&b, &both, 0x1000).forced_legacy);
}

#[test]
fn force_cache_never_swallows_corrupt_or_invalid_cache() {
    let temp = TempDiscoveryDir::new("invalid");
    let dir = temp.join("cache");
    let original = save_fixture(&dir);
    let opts = options(&dir, &[&dir]);
    let file = dir.join("manifest.json");
    let reject = |expected: &str| {
        let panic = catch_unwind(AssertUnwindSafe(|| read(&dir, &opts, 0x1000))).err().expect("损坏缓存被接纳");
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap();
        assert!(message.contains(expected), "{message}");
    };
    fs::write(&file, "{").unwrap();
    reject("缓存 manifest 损坏");
    for (key, value, error) in [
        ("valid", json!(false), "路径缓存结果作废"),
        ("schema_version", json!(0), "缓存 schema 不兼容"),
        ("bit_width", json!(129), "缓存位宽不兼容"),
        ("path_signatures", json!([43]), "缓存 manifest 路径清单不同"),
    ] {
        let mut manifest = original.clone();
        manifest[key] = value;
        fs::write(&file, serde_json::to_vec(&manifest).unwrap()).unwrap();
        reject(error);
    }
    fs::write(&file, serde_json::to_vec(&original).unwrap()).unwrap();
    let data = dir.join("paths.json");
    fs::write(&data, "{").unwrap();
    reject("缓存 JSON 损坏");
    fs::remove_file(data).unwrap();
    reject("缓存 manifest 声明的数据文件缺失");
}
