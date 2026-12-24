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
fn tier_manifest_parses_filters_and_summarizes() {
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
    assert_eq!(manifest.entries()[0].seconds, Some(0.25));
    assert_eq!(manifest.entries()[0].note.as_deref(), Some("整数运算"));
    assert_eq!(manifest.tier_of("sum"), Some(CacheTier::Fast));
    assert_eq!(manifest.tier_of("copy"), Some(CacheTier::Medium));
    assert_eq!(manifest.tier_of("scan"), Some(CacheTier::Slow));
    assert_eq!(manifest.tier_of("other"), None);
    let clauses = ["scan", "other", "sum", "copy"].map(String::from);
    assert_eq!(manifest.filter_clauses(&clauses, CacheTier::Fast), ["sum"]);
    assert_eq!(manifest.filter_clauses(&clauses, CacheTier::Medium), ["copy"]);
    assert_eq!(manifest.filter_clauses(&clauses, CacheTier::Slow), ["scan"]);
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
}

#[test]
fn tier_manifest_rejects_duplicate_clauses_in_toml() {
    for tier in ["fast", "slow"] {
        let input =
            format!("model='toy'\n[[entries]]\nclause='sum'\ntier='fast'\n[[entries]]\nclause='sum'\ntier='{tier}'");
        assert_eq!(TierManifest::from_toml_str(&input).unwrap_err(), "重复的分级子句：sum");
    }
}

#[test]
fn tier_manifest_rejects_empty_or_untrimmed_clauses() {
    for clause in ["", " ", " sum", "sum "] {
        let input = format!("model='toy'\n[[entries]]\nclause='{clause}'\ntier='fast'");
        assert_eq!(TierManifest::from_toml_str(&input).unwrap_err(), "分级子句名不能为空或含首尾空白");
    }
}

#[test]
fn tier_manifest_requires_finite_nonnegative_seconds() {
    let input = "model='toy'\n[[entries]]\nclause='sum'\ntier='fast'\nseconds=";
    for seconds in ["-0.1", "nan", "inf", "-inf"] {
        assert_eq!(
            TierManifest::from_toml_str(&format!("{input}{seconds}")).unwrap_err(),
            "分级子句 sum 的 seconds 必须是有限非负数"
        );
    }
    assert_eq!(TierManifest::from_toml_str(&format!("{input}0.0")).unwrap().entries()[0].seconds, Some(0.0));
}

#[test]
fn public_deserialization_rejects_duplicate_clauses() {
    let mut raw = json!({"model":"toy", "entries":[{"clause":"sum","tier":"fast"}]});
    assert_eq!(serde_json::from_value::<TierManifest>(raw.clone()).unwrap().entries()[0].tier, CacheTier::Fast);
    for tier in ["fast", "medium"] {
        raw["entries"] = json!([{"clause":"sum","tier":"fast"}, {"clause":"sum","tier":tier}]);
        assert_eq!(serde_json::from_value::<TierManifest>(raw.clone()).unwrap_err().to_string(), "重复的分级子句：sum");
    }
}

fn outcome<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|error| {
        if let Some(message) = error.downcast_ref::<String>() {
            message.clone()
        } else {
            error.downcast_ref::<&str>().unwrap().to_string()
        }
    })
}

fn panic_message<T>(f: impl FnOnce() -> T) -> String {
    outcome(f).err().expect("应拒绝该输入")
}

fn parse(args: &[&str]) -> Options {
    let mut cli = getopts::Options::new();
    Options::add_cli(&mut cli);
    Options::parse(&cli.parse(args).unwrap())
}

#[test]
fn cli_repeated_force_cache_requires_read() {
    let parsed = parse(&["--path-cache-read", "root", "--force-cache", "A", "--force-cache", "B"]);
    assert_eq!(parsed.force_cache, [PathBuf::from("A"), PathBuf::from("B")]);
    assert_eq!(panic_message(|| parse(&["--force-cache", "A"])), "--force-cache 需要 --path-cache-read");
}

#[test]
fn cli_parses_tier_file_and_filter() {
    let defaults = parse(&[]);
    assert_eq!((defaults.cache_tiers, defaults.cache_tier_filter), (None, None));
    for (name, tier) in [("fast", CacheTier::Fast), ("medium", CacheTier::Medium), ("slow", CacheTier::Slow)] {
        let opts = parse(&["--cache-tiers", "toy.toml", "--cache-tier-filter", name]);
        assert_eq!(opts.cache_tiers.as_deref(), Some(Path::new("toy.toml")));
        assert_eq!(opts.cache_tier_filter, Some(tier));
    }
}

#[test]
fn cli_rejects_invalid_tier() {
    assert_eq!(
        panic_message(|| parse(&["--cache-tiers", "toy.toml", "--cache-tier-filter", "unknown"])),
        "缓存分级无效：unknown"
    );
    assert_eq!(
        panic_message(|| parse(&["--cache-tiers", "toy.toml", "--cache-tier-filter", "FAST"])),
        "缓存分级无效：FAST"
    );
    assert_eq!(panic_message(|| parse(&["--cache-tier-filter", "fast"])), "--cache-tier-filter 需要 --cache-tiers");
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

fn save_fixture(dir: &Path, clause: &str, mut path: ResidentPath<B64>, size: u64) -> Value {
    path.clause_id = clause.into();
    save(
        &Options { write: Some(dir.into()), format: vec![Encoding::Json], ..Default::default() },
        clause,
        path.coverage,
        &[path],
        &[Facts { proof_version: Some(2), guard_unique: true, post_unique: true, simple_pre: true }.into()],
        &SharedState::empty(Symtab::new()),
        &TestTarget::default(),
        Some(layout(size)),
        &SolveSummary::default().json(),
        &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"original"}}),
        &mut Timing::default(),
        &Stages::new(None, Instant::now()),
    );
    serde_json::from_reader(File::open(dir.join("manifest.json")).unwrap()).unwrap()
}

fn write_manifest(dir: &Path, manifest: &Value) {
    fs::write(dir.join("manifest.json"), serde_json::to_vec(manifest).unwrap()).unwrap();
}

fn save_legacy(dir: &Path, clause: &str, size: u64) -> Value {
    let mut path = read_path();
    path.coverage.position = PathPositionSemantics::EntryOnly;
    let mut manifest = save_fixture(dir, clause, path, size);
    manifest.as_object_mut().unwrap().remove("position_coverage").unwrap();
    write_manifest(dir, &manifest);
    manifest
}

fn options(root: &Path, forced: &[&Path]) -> Options {
    let mut args = vec!["--path-cache-read", root.to_str().unwrap()];
    for dir in forced {
        args.extend(["--force-cache", dir.to_str().unwrap()]);
    }
    parse(&args)
}

fn read(dir: &Path, options: &Options, size: u64) -> Loaded<B64> {
    load_with_manifest_clause(
        dir,
        options,
        &SharedState::empty(Symtab::new()),
        Some(&layout(size)),
        &Stages::new(None, Instant::now()),
    )
}

#[test]
fn solve_filters_clauses_and_discovered_directories_together() {
    use crate::isarch::{exec::solve_state_main, samples::SampleOptions};
    use isla_lib::{ir::Bindings, register::RegisterBindings};

    let temp = TempDiscoveryDir::new("solve-tiers");
    let selected = format!("zTierSelected{}", std::process::id());
    save_fixture(&temp.join("A"), &selected, arithmetic_path(), 0x1000);
    // 未选中的旧缓存一旦被加载就会触发缺少位置证明的错误。
    save_legacy(&temp.join("B"), "zOther", 0x1000);
    let file = temp.join("tiers.toml");
    fs::write(&file, format!("model='toy'\n[[entries]]\nclause='{selected}'\ntier='fast'")).unwrap();
    let root = temp.to_path_buf();
    let path_cache = parse(&[
        "--path-cache-read",
        root.to_str().unwrap(),
        "--cache-tiers",
        file.to_str().unwrap(),
        "--cache-tier-filter",
        "fast",
    ]);
    assert!(solve_state_main(
        &SharedState::empty(Symtab::new()),
        &RegisterBindings::new(),
        &Bindings::default(),
        None,
        &mut TestTarget::default(),
        &[selected.clone(), "zOther".into()],
        &[],
        &[],
        false,
        Default::default(),
        None,
        1,
        None,
        &Default::default(),
        &Default::default(),
        &[],
        None,
        &[],
        &SampleOptions { path_cache, ..Default::default() },
    ));
    let output = format!("output/test64_{selected}.json");
    let result: Value = serde_json::from_reader(File::open(&output).unwrap()).unwrap();
    fs::remove_file(output).unwrap();
    assert_eq!(result["summary"]["target-clause"], selected);
}

#[test]
fn load_ignores_binary_sha256_and_commit_changes() {
    let temp = TempDiscoveryDir::new("source");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir, "toy", read_path(), 0x1000);
    manifest["source"]["binary"]["sha256"] = json!("other-binary");
    manifest["source"]["commit"] = json!("other-commit");
    write_manifest(&dir, &manifest);
    let loaded = read(&dir, &options(&dir, &[]), 0x1000);
    assert_eq!(loaded.manifest.source.binary.sha256, "other-binary");
    assert_eq!(loaded.path_signatures, [42]);
    assert!(!loaded.forced_legacy);
}

#[test]
fn memory_layout_check_respects_real_memory_events() {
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
    assert!(paths_have_memory_events(&[arithmetic_path(), read_path()]));
    assert!(paths_have_memory_events(&[write]));
}

#[test]
fn arithmetic_paths_have_no_memory_dependency() {
    assert!(!paths_have_memory_events(&[arithmetic_path()]));
}

#[test]
fn arithmetic_layout_changes_are_ignored() {
    let a = layout(0x1000);
    let b = layout(0x2000);
    assert_eq!(validate_manifest_memory_layout("sum", Some(&a), Some(&b), false), Ok(()));
}

#[test]
fn multi_cache_ignores_arithmetic_layout_in_either_order() {
    let a = layout(0x1000);
    let b = layout(0x2000);
    assert_eq!(validate_multi_cache_memory_layouts("sum", Some(&a), false, "read", Some(&b), true), Ok(()));
    assert_eq!(validate_multi_cache_memory_layouts("read", Some(&b), true, "sum", Some(&a), false), Ok(()));
    assert_eq!(validate_multi_cache_memory_layouts("sum", Some(&a), false, "add", Some(&b), false), Ok(()));
}

fn size_diff(left: &str, right: &str, left_size: u64, right_size: u64) -> String {
    format!("区域 pma:ram@0x1000 不一致（{left}: size={left_size:#x} symbolic_size_bounds=None kind=pma r/w/x/c=true/true/true/true forbidden=false；{right}: size={right_size:#x} symbolic_size_bounds=None kind=pma r/w/x/c=true/true/true/true forbidden=false）")
}

fn single_mismatch(clause: &str, detail: &str) -> String {
    format!("缓存 {clause} 的 PMA/内存布局与当前配置不一致，请重新生成对应 DAG 缓存：{detail}")
}

fn multi_mismatch(detail: &str) -> String {
    format!("多子句缓存 read 与 write 的 PMA/内存布局不一致，请重新生成对应 DAG 缓存：{detail}")
}

#[test]
fn memory_events_require_matching_layouts() {
    let a = layout(0x1000);
    let b = layout(0x2000);
    assert_eq!(
        validate_manifest_memory_layout("read", Some(&a), Some(&b), true),
        Err(single_mismatch("read", &size_diff("read", "当前配置", 0x1000, 0x2000)))
    );
    assert_eq!(
        validate_multi_cache_memory_layouts("read", Some(&a), true, "write", Some(&b), true),
        Err(multi_mismatch(&size_diff("read", "write", 0x1000, 0x2000)))
    );
}

#[test]
fn memory_events_reject_missing_writable_ram_layout() {
    let ram = layout(0x1000);
    for (left, right, single, multi) in [
        (
            None,
            Some(&ram),
            "read 未声明 memory_layout，当前配置 声明了 1 个区域",
            "read 未声明 memory_layout，write 声明了 1 个区域",
        ),
        (
            Some(&ram),
            None,
            "read 声明了 1 个区域，当前配置 未声明 memory_layout",
            "read 声明了 1 个区域，write 未声明 memory_layout",
        ),
    ] {
        assert_eq!(
            validate_multi_cache_memory_layouts("read", left, true, "write", right, true),
            Err(multi_mismatch(multi))
        );
        assert_eq!(validate_manifest_memory_layout("read", left, right, true), Err(single_mismatch("read", single)));
    }
}

#[test]
fn multi_cache_compares_memory_users_after_arithmetic_first() {
    let temp = TempDiscoveryDir::new("layout");
    let mut caches = MultiCache::new();
    // 各自按原布局读入，单独验证合并阶段选用的比较基准。
    for (name, path, size) in
        [("sum", arithmetic_path(), 0x1000), ("read", read_path(), 0x1000), ("write", read_path(), 0x2000)]
    {
        let dir = temp.join(name);
        save_fixture(&dir, name, path, size);
        let loaded = read(&dir, &options(&dir, &[]), size);
        let expected =
            if name == "write" { Err(multi_mismatch(&size_diff("read", "write", 0x1000, 0x2000))) } else { Ok(()) };
        assert_eq!(caches.push(loaded), expected);
    }
}

fn assert_legacy(loaded: &Loaded<B64>, clause: &str) {
    assert!(loaded.forced_legacy);
    assert_eq!(loaded.path_signatures, [42]);
    for coverage in [loaded.clauses[clause].coverage, loaded.paths[0].coverage] {
        assert_eq!(coverage.position, PathPositionSemantics::EntryOnly);
        assert!(!coverage.complete);
    }
}

#[test]
fn missing_position_coverage_requires_force_with_matching_layout() {
    let temp = TempDiscoveryDir::new("position");
    let dir = temp.join("cache");
    save_legacy(&dir, "toy", 0x1000);
    assert_eq!(panic_message(|| read(&dir, &options(&dir, &[]), 0x1000)), "缓存 toy 缺少 position_coverage");
}

fn save_unversioned(dir: &Path) {
    let mut path = read_path();
    path.coverage.position = PathPositionSemantics::EntryOnly;
    let mut manifest = save_fixture(dir, "toy", path, 0x1000);
    manifest["position_coverage"].as_object_mut().unwrap().remove("proof_version").unwrap();
    write_manifest(dir, &manifest);
}

#[test]
fn missing_proof_version_requires_force_with_matching_layout() {
    let temp = TempDiscoveryDir::new("proof");
    let dir = temp.join("cache");
    save_unversioned(&dir);
    assert_eq!(
        panic_message(|| read(&dir, &options(&dir, &[]), 0x1000)),
        "缓存 toy 缺少 position_coverage.proof_version"
    );
}

#[test]
fn unknown_proof_version_is_rejected_even_when_forced() {
    let temp = TempDiscoveryDir::new("unknown-proof");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir, "toy", read_path(), 0x1000);
    for version in [2, 999] {
        manifest["position_coverage"]["proof_version"] = json!(version);
        write_manifest(&dir, &manifest);
        for opts in [options(&dir, &[]), options(&dir, &[&dir])] {
            assert_eq!(
                panic_message(|| read(&dir, &opts, 0x1000)),
                format!("缓存 toy 不支持 position_coverage.proof_version={version}")
            );
        }
    }
}

#[test]
fn unknown_path_proof_version_is_rejected_even_when_forced() {
    let temp = TempDiscoveryDir::new("unknown-path-proof");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir, "toy", read_path(), 0x1000);
    assert_eq!(manifest["position_coverage"]["proof_version"], 1);
    manifest["clause_coverage"][0]["proof_version"] = json!(999);
    write_manifest(&dir, &manifest);
    for opts in [options(&dir, &[]), options(&dir, &[&dir])] {
        assert_eq!(panic_message(|| read(&dir, &opts, 0x1000)), "缓存 toy 不支持 clause_coverage[0].proof_version=999");
    }
}

#[test]
fn missing_path_proof_version_requires_exact_force_and_restricts_coverage() {
    let temp = TempDiscoveryDir::new("missing-path-proof");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir, "toy", read_path(), 0x1000);
    manifest["clause_coverage"][0].as_object_mut().unwrap().remove("proof_version").unwrap();
    for remove_coverage in [false, true] {
        if remove_coverage {
            manifest.as_object_mut().unwrap().remove("clause_coverage").unwrap();
        }
        write_manifest(&dir, &manifest);
        for opts in [options(&dir, &[]), options(&dir, &[&temp.to_path_buf()])] {
            assert_eq!(panic_message(|| read(&dir, &opts, 0x1000)), "缓存 toy 缺少 clause_coverage[0].proof_version");
        }
        assert_legacy(&read(&dir, &options(&dir, &[&dir]), 0x1000), "toy");
    }
}

#[test]
fn forced_unversioned_coverage_preserves_entry_only() {
    let temp = TempDiscoveryDir::new("unversioned");
    let dir = temp.join("cache");
    save_unversioned(&dir);
    let loaded = read(&dir, &options(&dir, &[&dir]), 0x1000);
    assert_legacy(&loaded, "toy");
    assert_eq!(loaded.clauses["toy"].coverage.proof_version, 0);
}

#[test]
fn forced_missing_position_proof_cannot_borrow_independence_from_paths() {
    let temp = TempDiscoveryDir::new("proof-scope");
    let dir = temp.join("cache");
    let mut manifest = save_fixture(&dir, "toy", read_path(), 0x1000);
    manifest["position_coverage"].as_object_mut().unwrap().remove("proof_version").unwrap();
    for remove_coverage in [false, true] {
        if remove_coverage {
            manifest.as_object_mut().unwrap().remove("position_coverage").unwrap();
        }
        write_manifest(&dir, &manifest);
        let loaded = read(&dir, &options(&dir, &[&dir]), 0x1000);
        assert_legacy(&loaded, "toy");
        let coverage = loaded.clauses["toy"].coverage;
        assert_eq!(coverage.proof_version, 0);
        assert!(!coverage.complete);
    }
}

#[test]
fn layout_only_force_matches_leaf_and_logs_path() {
    let temp = TempDiscoveryDir::new("leaf");
    let dir = temp.join("A");
    let sibling = temp.join("AB");
    save_fixture(&dir, "first", read_path(), 0x1000);
    save_fixture(&sibling, "second", read_path(), 0x1000);
    let root = temp.to_path_buf();
    let opts = options(&root, &[&dir]);
    for wrong in [&opts, &options(&root, &[&root])] {
        assert_eq!(
            panic_message(|| read(&sibling, wrong, 0x2000)),
            single_mismatch("second", &size_diff("second", "当前配置", 0x1000, 0x2000))
        );
    }
    let log = temp.join("log");
    let loaded = load_with_manifest_clause::<B64>(
        &dir,
        &opts,
        &SharedState::empty(Symtab::new()),
        Some(&layout(0x2000)),
        &Stages::new(Some(&log), Instant::now()),
    );
    assert_legacy(&loaded, "first");
    assert_eq!(loaded.clauses["first"].coverage.proof_version, 1);
    let rows = fs::read_to_string(log.join("path-cache-stages.jsonl")).unwrap();
    assert!(rows
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .any(|row| { row["forced_legacy"] == true && row["clause"] == "first" && row["path"] == json!(dir) }));
}

#[test]
fn force_without_layout_exemption_preserves_coverage() {
    let temp = TempDiscoveryDir::new("no-exemption");
    for (name, path, size) in [("sum", arithmetic_path(), 0x2000), ("read", read_path(), 0x1000)] {
        let dir = temp.join(name);
        save_fixture(&dir, name, path, 0x1000);
        let loaded = read(&dir, &options(&dir, &[&dir]), size);
        for coverage in [loaded.clauses[name].coverage, loaded.paths[0].coverage] {
            assert_eq!(coverage.position, PathPositionSemantics::Independent);
            assert!(coverage.complete);
        }
    }
}

#[test]
fn force_cache_validates_directories_after_a_match() {
    let temp = TempDiscoveryDir::new("force-dirs");
    let dir = temp.join("cache");
    let missing = temp.join("missing");
    save_legacy(&dir, "toy", 0x1000);
    let opts = options(&dir, &[&dir, &missing]);
    let error = fs::canonicalize(&missing).unwrap_err();
    assert_eq!(
        panic_message(|| read(&dir, &opts, 0x1000)),
        format!("无法解析 --force-cache 目录 {}：{error}", missing.display())
    );
}

#[test]
fn explicit_clause_and_current_layout_are_checked_by_both_loaders() {
    let temp = TempDiscoveryDir::new("checks");
    let dir = temp.join("cache");
    save_fixture(&dir, "toy", read_path(), 0x1000);
    let shared = SharedState::<B64>::empty(Symtab::new());
    let stages = Stages::new(None, Instant::now());
    for loader in [load::<B64>, load_for_judge::<B64>] {
        let wrong =
            panic_message(|| loader(&dir, &options(&dir, &[&dir]), &shared, "other", Some(&layout(0x1000)), &stages));
        assert_eq!(wrong.lines().next(), Some("assertion `left == right` failed: 缓存 clause 不一致"));
        let changed =
            panic_message(|| loader(&dir, &options(&dir, &[]), &shared, "toy", Some(&layout(0x2000)), &stages));
        assert_eq!(changed, single_mismatch("toy", &size_diff("toy", "当前配置", 0x1000, 0x2000)));
    }
}

#[test]
fn single_load_honors_force_cache() {
    let temp = TempDiscoveryDir::new("single");
    let dir = temp.join("cache");
    save_legacy(&dir, "toy", 0x1000);
    let shared = SharedState::empty(Symtab::new());
    let stages = Stages::new(None, Instant::now());
    let load_one = |opts: &Options| load(&dir, opts, &shared, "toy", Some(&layout(0x1000)), &stages);
    assert_legacy(&load_one(&options(&dir, &[&dir])), "toy");
    assert_eq!(panic_message(|| load_one(&options(&dir, &[]))), "缓存 toy 缺少 position_coverage");
}

#[test]
fn judge_load_honors_force_cache_for_uncertified_candidates() {
    let temp = TempDiscoveryDir::new("judge");
    let dir = temp.join("cache");
    let mut manifest = save_legacy(&dir, "toy", 0x1000);
    manifest["certification"] = json!("uncertified");
    manifest["errors"]["uncertified"] = json!(true);
    manifest["errors"]["status"] = json!("partial");
    manifest["completeness"] = json!("partial");
    write_manifest(&dir, &manifest);
    let shared = SharedState::empty(Symtab::new());
    let stages = Stages::new(None, Instant::now());
    let forced = options(&dir, &[&dir]);
    let current = layout(0x1000);
    let judge = |opts: &Options| load_for_judge(&dir, opts, &shared, "toy", Some(&current), &stages);
    let expected = "assertion `left != right` failed: 未认证候选缓存必须先离线检查，不能直接用于样例或fuzz";
    assert_eq!(
        panic_message(|| load(&dir, &forced, &shared, "toy", Some(&current), &stages)).lines().next(),
        Some(expected)
    );
    assert_eq!(panic_message(|| read(&dir, &forced, 0x1000)).lines().next(), Some(expected));
    assert_legacy(&judge(&forced), "toy");
    assert_eq!(panic_message(|| judge(&options(&dir, &[]))), "缓存 toy 缺少 position_coverage");
}

#[test]
fn force_cache_only_relaxes_specified_legacy_cache() {
    let temp = TempDiscoveryDir::new("legacy");
    let a = temp.join("A");
    let b = temp.join("B");
    save_legacy(&a, "clause_a", 0x1000);
    save_legacy(&b, "clause_b", 0x1000);
    let only_a = options(&temp.to_path_buf(), &[&b.join("../A/.")]);
    let load_flag = |dir: &Path| outcome(|| read(dir, &only_a, 0x1000).forced_legacy);
    let rejected = Err("缓存 clause_b 缺少 position_coverage".to_owned());
    let ab = [load_flag(&a), load_flag(&b)];
    let ba = [load_flag(&b), load_flag(&a)];
    assert_eq!((ab, ba), ([Ok(true), rejected.clone()], [rejected, Ok(true)]));
}

#[test]
fn repeated_force_merges_distinct_legacy_clauses_in_either_order() {
    let temp = TempDiscoveryDir::new("both");
    let a = temp.join("A");
    let b = temp.join("B");
    save_legacy(&a, "clause_a", 0x1000);
    save_legacy(&b, "clause_b", 0x1000);
    let both = options(&temp.to_path_buf(), &[&a, &b]);
    for order in [[&a, &b], [&b, &a]] {
        let mut caches = MultiCache::new();
        for dir in order {
            let loaded = read(dir, &both, 0x2000);
            assert!(loaded.forced_legacy);
            caches.push(loaded).unwrap();
        }
        let merged = caches.merge(&TestTarget::default());
        assert!(merged.forced_legacy);
        assert_eq!(merged.paths.iter().map(|p| p.clause_id.as_str()).collect::<Vec<_>>(), ["clause_a", "clause_b"]);
    }
}

#[test]
fn merged_cache_reports_force_even_when_legacy_is_second() {
    let temp = TempDiscoveryDir::new("merge");
    let a = temp.join("A");
    let b = temp.join("B");
    save_fixture(&a, "clause_a", read_path(), 0x1000);
    save_legacy(&b, "clause_b", 0x1000);
    let opts = options(&temp.to_path_buf(), &[&b]);
    for (order, expected, label) in [([&a, &b], [false, true], "ab"), ([&b, &a], [true, false], "ba")] {
        let mut caches = MultiCache::new();
        let log = temp.join(label);
        let stages = Stages::new(Some(&log), Instant::now());
        let mut per_cache = Vec::new();
        for dir in order {
            let loaded = load_with_manifest_clause::<B64>(
                dir,
                &opts,
                &SharedState::empty(Symtab::new()),
                Some(&layout(0x1000)),
                &stages,
            );
            per_cache.push(loaded.forced_legacy);
            caches.push(loaded).unwrap();
        }
        let merged = caches.merge(&TestTarget::default());
        assert_eq!((per_cache, merged.forced_legacy), (expected.to_vec(), true));
        assert_eq!(merged.clauses["clause_a"].coverage.position, PathPositionSemantics::Independent);
        assert_eq!(merged.clauses["clause_b"].coverage.position, PathPositionSemantics::EntryOnly);
        let rows = fs::read_to_string(log.join("path-cache-stages.jsonl")).unwrap();
        let flags: Vec<_> = rows
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .filter(|row| row["clause"] == "clause_b")
            .filter_map(|row| row.get("forced_legacy").cloned())
            .collect();
        assert_eq!(flags, [json!(true)]);
    }
}

#[test]
fn pma_exemption_does_not_extend_to_unforced_memory_users() {
    let temp = TempDiscoveryDir::new("pma");
    let a = temp.join("A");
    let b = temp.join("B");
    save_legacy(&a, "clause_a", 0x2000);
    save_fixture(&b, "write", read_path(), 0x2000);
    let opts = options(&temp.to_path_buf(), &[&a]);
    let expected = single_mismatch("write", &size_diff("write", "当前配置", 0x2000, 0x1000));
    assert_eq!(panic_message(|| read(&b, &opts, 0x1000)), expected);
    let forced = read(&a, &opts, 0x1000);
    assert_legacy(&forced, "clause_a");
    assert_eq!(panic_message(|| read(&b, &opts, 0x1000)), expected);
    // 强载项不能阻止匹配当前布局的缓存加入，也不能豁免其他访存缓存。
    let c = temp.join("C");
    save_fixture(&c, "read", read_path(), 0x1000);
    let mut caches = MultiCache::new();
    caches.push(forced).unwrap();
    caches.push(read(&c, &opts, 0x1000)).unwrap();
    assert_eq!(caches.push(read(&b, &opts, 0x2000)), Err(multi_mismatch(&size_diff("read", "write", 0x1000, 0x2000))));
}

#[test]
fn intact_forced_legacy_cache_preserves_entry_only() {
    let temp = TempDiscoveryDir::new("intact");
    let dir = temp.join("cache");
    save_legacy(&dir, "toy", 0x1000);
    let loaded = read(&dir, &options(&dir, &[&dir]), 0x1000);
    assert_legacy(&loaded, "toy");
    assert_eq!(loaded.manifest.position_coverage, None);
}

#[test]
fn force_cache_never_swallows_corrupt_or_invalid_cache() {
    let temp = TempDiscoveryDir::new("invalid");
    let dir = temp.join("cache");
    let original = save_legacy(&dir, "toy", 0x1000);
    let opts = options(&dir, &[&dir]);
    // 先读入同一份完好旧缓存。最后核对标记，让七项损坏检查在红灯阶段也能执行。
    let baseline = read(&dir, &opts, 0x1000);
    assert_eq!(baseline.manifest.position_coverage, None);
    let reject = |expected: &str| {
        let message = panic_message(|| read(&dir, &opts, 0x1000));
        assert_eq!(message.lines().next().unwrap(), expected);
    };
    let file = dir.join("manifest.json");
    fs::write(&file, "{").unwrap();
    reject(r#"缓存 manifest 损坏: Error("EOF while parsing an object", line: 1, column: 1)"#);
    for (key, value, error) in [
        ("valid", json!(false), "路径缓存结果作废，拒绝用于 judge、--check-samples 或 fuzz：null"),
        ("schema_version", json!(0), "assertion `left == right` failed: 缓存 schema 不兼容，请重新生成缓存"),
        ("bit_width", json!(129), "assertion `left == right` failed: 缓存位宽不兼容"),
        ("path_signatures", json!([43]), "assertion `left == right` failed: 缓存 manifest 路径清单不同"),
        ("normal_paths", json!(2), "assertion `left == right` failed: 缓存正常终态计数不一致"),
    ] {
        let mut manifest = original.clone();
        manifest[key] = value;
        write_manifest(&dir, &manifest);
        reject(error);
    }
    write_manifest(&dir, &original);
    let data = dir.join("paths.json");
    fs::write(&data, "{").unwrap();
    reject(r#"缓存 JSON 损坏: Error("EOF while parsing an object", line: 1, column: 1)"#);
    fs::remove_file(data).unwrap();
    reject("缓存 manifest 声明的数据文件缺失");
    assert_legacy(&baseline, "toy");
}
