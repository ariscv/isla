//! isarch 缓存适配：来源、文件发布、Target 数据和常驻路径。
mod dag_export;
pub use dag_export::export_cache;
#[cfg(test)]
use isla_lib::smt::{Context, Solver};
#[cfg(test)]
#[path = "path_cache_memory_write_tests.rs"]
mod memory_write_tests;
#[cfg(test)]
#[path = "path_cache/publish_tests.rs"]
mod publish_tests;
#[cfg(test)]
mod tests {
    use super::*;
    use dto::TraceWriter;
    use isla_lib::{bitvector::b64::B64, ir::Symtab};
    use std::time::{SystemTime, UNIX_EPOCH};
    #[test]
    fn 阶段日志立即落盘并保留顺序() {
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("output/path-cache/stages-test-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let stages = Stages::new(Some(&directory), Instant::now());
        stages.record("exploration", 1.0, json!({"paths": 2}));
        stages.record("dag", 2.0, json!({}));
        let rows = fs::read_to_string(directory.join("path-cache-stages.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            rows.iter().map(|row| row["stage"].as_str().unwrap()).collect::<Vec<_>>(),
            vec!["exploration", "dag"]
        );
        assert_eq!(rows[0]["seconds"], 1.0);
        assert!(rows.iter().all(|row| row["since_start"].as_f64().unwrap() >= 0.0));
        fs::remove_dir_all(directory).unwrap();
    }
    #[test]
    fn solver_timeout_invalid_cache_is_rejected_before_loading_data() {
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("output/path-cache/solver-invalid-test-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let shared = SharedState::<B64>::empty(Symtab::new());
        for raw in [
            json!({"schema_version":CACHE_SCHEMA_VERSION, "valid":false, "invalid_reasons":["solver_timeout_dropped_paths"]}),
            json!({"schema_version":CACHE_SCHEMA_VERSION, "errors":{"valid":false}}),
        ] {
            fs::write(directory.join("manifest.json"), serde_json::to_vec(&raw).unwrap()).unwrap();
            let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                load::<B64>(&directory, Encoding::Json, false, &shared, "generic", &Stages::new(None, Instant::now()))
            }));
            let Err(error) = error else {
                panic!("已作废的缓存被接纳");
            };
            let message = error.downcast_ref::<String>().expect("期望明确的作废错误");
            assert!(message.contains("路径缓存结果作废") && message.contains("--check-samples"));
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    #[should_panic(expected = "manifest")]
    fn 残缺目录必须拒绝() {
        let shared = SharedState::<B64>::empty(Symtab::new());
        load::<B64>(
            std::path::Path::new("output/path-cache/不存在的缓存"),
            Encoding::Json,
            false,
            &shared,
            "generic",
            &Stages::new(None, Instant::now()),
        );
    }
    #[test]
    #[should_panic(expected = "批次")]
    fn 混合批次必须拒绝() {
        let envelope = Envelope { batch_id: "old".into(), entries: vec![1u32] };
        let entry =
            DataFile { file: "paths.json".into(), encoding: Encoding::Json, entries: 1, batch_id: "new".into() };
        check_envelope(&envelope, &entry, "new");
    }
    #[test]
    fn dag_only_requires_write_and_parses_without_enumeration() {
        let mut cli = getopts::Options::new();
        Options::add_cli(&mut cli);
        let matches = cli.parse(["--path-cache-only", "--path-cache-write", "unused"]).unwrap();
        let parsed = Options::parse(&matches);
        assert!(parsed.dag_only);
        let matches = cli.parse(["--path-cache-only"]).unwrap();
        assert!(std::panic::catch_unwind(|| Options::parse(&matches)).is_err());
    }

    #[test]
    fn arm_error_leaf_cache_preserves_type_and_excludes_normal_count() {
        arm_error_cache_roundtrip(true);
    }

    #[test]
    fn checked_arm_error_leaf_cache_publishes_and_loads_without_uncertified_flag() {
        arm_error_cache_roundtrip(false);
    }

    #[test]
    fn path_cache_save_validation_does_not_rebuild_all_events() {
        let source = include_str!("../../isla-lib/src/executor/path_cache/validate.rs");
        assert!(!source.contains("TraceReader"), "结构校验不能重建完整执行事件树");
        let source = include_str!("path_cache/publish.rs");
        assert!(!source.contains("TraceWriter"), "发布不能收集完整段 DTO");
        assert!(!source.contains("Vec<CachedPath"), "发布不能收集完整路径 DTO");
    }

    fn arm_error_cache_roundtrip(uncertified: bool) {
        use super::super::target::RV64;
        use isla_lib::{
            executor::samples::{SamplePath, Terminal},
            ir::Val,
            smt::{self, checkpoint},
        };
        smt::configure_tastic(smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let path = SamplePath {
            terminal: Terminal::ExecutionError { message: "失败臂".into(), location: "fixture.sail:42".into() },
            pre: Default::default(),
            post: Default::default(),
            result: Val::Unit,
            memory: vec![],
            memory_guards: Default::default(),
            register_write_guards: Default::default(),
        };
        let paths = vec![ResidentPath {
            coverage: Default::default(),
            clause_id: String::new(),
            signature: 42,
            checkpoint: checkpoint(&mut solver),
            path,
            records: Vec::new().into(),
            pure_definitions: vec![],
        }];
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "output/arm-error-cache-{}-{}",
            uncertified,
            std::process::id()
        ));
        assert!(!directory.exists());
        let options = Options {
            write: Some(directory.clone()),
            format: vec![Encoding::Json, Encoding::Bin],
            ..Default::default()
        };
        let summary = super::super::solve_summary::SolveSummary { uncertified, ..Default::default() }.json();
        save(
            &options,
            "generic",
            &paths,
            &[Facts { guard_unique: false, post_unique: false, simple_pre: false }.into()],
            &shared,
            &RV64::default(),
            None,
            &summary,
            &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}}),
            &mut Timing::default(),
            &Stages::new(None, Instant::now()),
        );
        let manifest: Value = serde_json::from_reader(File::open(directory.join("manifest.json")).unwrap()).unwrap();
        assert_eq!(manifest["normal_paths"], 0);
        assert_eq!(manifest["execution_error_paths"], 1);
        assert_eq!(manifest["certification"] == "uncertified", uncertified);
        let restored = load_for_judge::<B64>(
            &directory,
            Encoding::Bin,
            uncertified,
            &shared,
            "generic",
            &Stages::new(None, Instant::now()),
        );
        assert_eq!(restored.manifest.errors.uncertified, uncertified);
        assert_eq!(restored.manifest.execution_error_paths, 1);
        let json_paths: Envelope<dto::CachedPath<B64>> =
            serde_json::from_reader(File::open(directory.join("paths.json")).unwrap()).unwrap();
        let bin_paths: Envelope<dto::CachedPath<B64>> =
            bincode::deserialize_from(File::open(directory.join("paths.bin")).unwrap()).unwrap();
        assert_eq!(json_paths.entries, bin_paths.entries);
        assert!(matches!(json_paths.entries[0].path.terminal, Terminal::ExecutionError { .. }));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn sail_exception_terminal_dual_encoding_and_old_schema_rejection() {
        use super::super::target::RV64;
        use isla_lib::{
            executor::samples::SamplePath,
            smt::{self, checkpoint},
        };
        smt::configure_tastic(smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let raw = json!({"pre":{},"post":{},"result":{"String":"reserved"},
            "memory":[],"memory_guards":[],
            "terminal":{"SailException":{"throw_location":"fixture.sail:42"}}});
        let dto: dto::PathData<B64> = serde_json::from_value(raw).unwrap();
        let path: SamplePath<B64> = dto.into();
        assert_eq!(
            serde_json::to_value(dto::PathData::from(path.clone())).unwrap()["terminal"],
            json!({"SailException":{"throw_location":"fixture.sail:42"}}),
            "异常终态字段不得丢失"
        );
        let paths = vec![ResidentPath {
            coverage: Default::default(),
            clause_id: String::new(),
            signature: 42,
            checkpoint: checkpoint(&mut solver),
            path,
            records: Vec::new().into(),
            pure_definitions: vec![],
        }];
        let directory =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("output/exception-cache-{}", std::process::id()));
        assert!(!directory.exists());
        let options = Options {
            write: Some(directory.clone()),
            format: vec![Encoding::Json, Encoding::Bin],
            ..Default::default()
        };
        let mut summary = super::super::solve_summary::SolveSummary::default().json();
        summary["model-exception-paths"] = json!(1);
        save(
            &options,
            "generic",
            &paths,
            &[Facts { guard_unique: false, post_unique: false, simple_pre: false }.into()],
            &shared,
            &RV64::default(),
            None,
            &summary,
            &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}}),
            &mut Timing::default(),
            &Stages::new(None, Instant::now()),
        );
        for encoding in [Encoding::Json, Encoding::Bin] {
            let loaded =
                load::<B64>(&directory, encoding, true, &shared, "generic", &Stages::new(None, Instant::now()));
            assert_eq!(loaded.manifest.schema_version, CACHE_SCHEMA_VERSION);
            assert_eq!(loaded.manifest.normal_paths, 0);
            assert_eq!(loaded.manifest.model_exception_paths, 1);
            let restored = &loaded.paths[0].path;
            assert_eq!(
                serde_json::to_value(dto::PathData::from(restored.clone())).unwrap()["terminal"],
                json!({"SailException":{"throw_location":"fixture.sail:42"}})
            );
            assert_eq!(solver.check_sat(isla_lib::source_loc::SourceLoc::unknown()), smt::SmtResult::Sat);
            let sample = restored.materialize(&mut smt::Model::new(&solver), &shared, "fork", 42, None).unwrap();
            assert_eq!(restored.check(&mut solver, &shared, &sample).unwrap(), Some(true));
            let mut wrong = serde_json::to_value(&sample).unwrap();
            wrong["terminal"] = json!("Normal");
            let wrong = serde_json::from_value(wrong).unwrap();
            assert_eq!(restored.check(&mut solver, &shared, &wrong).unwrap(), Some(false), "异常不能认证成正常终态");
            let judged = restored.judge(&mut solver, &shared, &sample, &[], 42, |_, _| Ok(())).unwrap().unwrap();
            assert_eq!(
                serde_json::to_value(judged.sample).unwrap()["terminal"],
                json!({"SailException":{"throw_location":"fixture.sail:42"}})
            );
        }
        let candidate_dir = directory.with_extension("uncertified");
        let candidate_options = Options { write: Some(candidate_dir.clone()), ..options.clone() };
        let mut candidate_summary = summary.clone();
        candidate_summary["uncertified"] = json!(true);
        candidate_summary["status"] = json!("partial");
        save(
            &candidate_options,
            "generic",
            &paths,
            &[Facts { guard_unique: false, post_unique: false, simple_pre: false }.into()],
            &shared,
            &RV64::default(),
            None,
            &candidate_summary,
            &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}}),
            &mut Timing::default(),
            &Stages::new(None, Instant::now()),
        );
        let candidate: Value =
            serde_json::from_reader(File::open(candidate_dir.join("manifest.json")).unwrap()).unwrap();
        assert_eq!(candidate["certification"], "uncertified");
        assert_eq!(candidate["completeness"], "partial");
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| load::<B64>(
                &candidate_dir,
                Encoding::Bin,
                false,
                &shared,
                "generic",
                &Stages::new(None, Instant::now())
            )))
            .is_err(),
            "未认证缓存不能直接送入样例认证"
        );
        fs::remove_dir_all(candidate_dir).unwrap();
        let mut manifest: Value =
            serde_json::from_reader(File::open(directory.join("manifest.json")).unwrap()).unwrap();
        for version in 1..=9 {
            manifest["schema_version"] = json!(version);
            fs::write(directory.join("manifest.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();
            let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                load::<B64>(&directory, Encoding::Json, false, &shared, "generic", &Stages::new(None, Instant::now()))
            }))
            .err()
            .expect("旧 schema 必须被拒绝");
            let message = error.downcast_ref::<String>().unwrap();
            assert_eq!(
                message.lines().next().unwrap(),
                "assertion `left == right` failed: 缓存 schema 不兼容，请重新生成缓存"
            );
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn loaded_cache_filters_exception_values_and_keeps_facts_aligned() {
        use super::super::{solve_summary::SolveSummary, target::RV64};
        use isla_lib::{
            executor::samples::{SamplePath, Terminal},
            ir::Val,
            smt::checkpoint,
        };
        let mut symtab = Symtab::new();
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let internal = symtab.intern("zError_internal_error");
        let other = symtab.intern("zError_not_implemented");
        let shared = SharedState::<B64>::empty(symtab);
        let context = Context::new(Config::new());
        let mut solver = Solver::new(&context);
        let paths: Vec<_> = (0..4)
            .map(|index| ResidentPath {
                coverage: Default::default(),
                clause_id: String::new(),
                signature: index,
                checkpoint: checkpoint(&mut solver),
                path: SamplePath {
                    terminal: if index == 0 {
                        Terminal::Normal
                    } else {
                        Terminal::SailException { throw_location: "throw.sail:1".into() }
                    },
                    pre: Default::default(),
                    post: Default::default(),
                    memory: vec![],
                    memory_guards: Default::default(),
                    register_write_guards: Default::default(),
                    result: Val::Ctor(
                        if index == 3 { other } else { internal },
                        Box::new(Val::String("site.sail:42: message".into())),
                    ),
                },
                records: Vec::new().into(),
                pure_definitions: vec![],
            })
            .collect();
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("output/reapply-cache-filter-{}", std::process::id()));
        let directory = root.join("source");
        let facts: Vec<Facts> = (0..4)
            .map(|index| Facts { guard_unique: index == 0, post_unique: index == 3, simple_pre: false })
            .collect();
        let stages = Stages::new(None, Instant::now());
        let source = json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}});
        save(
            &Options {
                write: Some(directory.clone()),
                format: vec![Encoding::Json, Encoding::Bin],
                ..Default::default()
            },
            "generic",
            &paths,
            &facts.iter().cloned().map(Into::into).collect::<Vec<FastFacts>>(),
            &shared,
            &RV64::default(),
            None,
            &SolveSummary { model_exception_paths: 3, ..Default::default() }.json(),
            &source,
            &mut Timing::default(),
            &stages,
        );
        for encoding in [Encoding::Json, Encoding::Bin] {
            let mut loaded = load::<B64>(&directory, encoding, true, &shared, "generic", &stages);
            let summary = loaded.filter_model_exceptions(&[], &shared);
            assert_eq!(summary.model_exception_paths, 3);
            assert_eq!(loaded.paths.len(), 4);
            assert_eq!(loaded.facts, facts);
            let mut loaded = load::<B64>(&directory, encoding, true, &shared, "generic", &stages);
            let summary = loaded.filter_model_exceptions(&["Error_internal_error".into()], &shared);
            assert_eq!(summary.model_exception_paths, 1);
            assert_eq!(loaded.path_signatures, vec![0, 3]);
            assert_eq!(loaded.paths.iter().map(|path| path.signature).collect::<Vec<_>>(), vec![0, 3]);
            assert_eq!(loaded.facts, vec![facts[0].clone(), facts[3].clone()]);
            assert_eq!(loaded.manifest.path_signatures, vec![0, 1, 2, 3], "保留原始缓存来源记录");
            let new_directory = root.join(format!("filtered-{encoding:?}"));
            save(
                &Options {
                    write: Some(new_directory.clone()),
                    format: vec![Encoding::Json, Encoding::Bin],
                    ..Default::default()
                },
                "generic",
                &loaded.paths,
                &loaded.facts.iter().cloned().map(Into::into).collect::<Vec<FastFacts>>(),
                &shared,
                &RV64::default(),
                None,
                &summary.json(),
                &source,
                &mut Timing::default(),
                &stages,
            );
            let mut roundtrip = load::<B64>(&new_directory, encoding, true, &shared, "generic", &stages);
            assert_eq!(roundtrip.manifest.completeness, "complete");
            let restored = roundtrip.filter_model_exceptions(&["Error_internal_error".into()], &shared);
            assert_eq!(restored.json(), summary.json(), "重新读取应保留同一份求解摘要");
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn 双编码_完整快照_target_与文件损坏检查() {
        use super::super::input_plan_tests::TestTarget;
        use isla_lib::{
            bitvector::BV,
            executor::samples::SamplePath,
            ir::Val,
            smt::{self, checkpoint, smtlib::Ty},
            source_loc::SourceLoc,
        };
        smt::configure_tastic(smt::Tactic::Qfaufbv);
        let shared = SharedState::<B64>::empty(Symtab::new());
        let mut target = TestTarget::default();
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let symbol = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        target.pre_state_mut().insert(Name::from_u32(0), Val::Symbolic(symbol));
        target.bindings.push(("devices.timer.limit".into(), symbol));
        solver.add_event(smt::Event::Fork(
            u64::from(u32::MAX) + 1,
            symbol,
            0,
            isla_lib::source_loc::SourceLoc::unknown(),
        ));
        let paths = vec![ResidentPath {
            coverage: Default::default(),
            clause_id: String::new(),
            pure_definitions: vec![],
            signature: 42,
            checkpoint: checkpoint(&mut solver),
            path: SamplePath {
                terminal: Default::default(),
                pre: std::collections::BTreeMap::from([("value".into(), Val::Symbolic(symbol))]),
                post: std::collections::BTreeMap::from([("value".into(), Val::Symbolic(symbol))]),
                result: Val::Bits(B64::new(7, 8)),
                memory: vec![],
                memory_guards: Default::default(),
                register_write_guards: std::collections::BTreeMap::from([(
                    "value".into(),
                    smt::smtlib::Exp::Var(guard),
                )]),
            },
            records: Vec::new().into(),
        }];
        let facts = vec![Facts { guard_unique: true, post_unique: true, simple_pre: true }.into()];
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "output/path-cache/unit-{}-{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()
        ));
        let options = Options {
            write: Some(directory.clone()),
            format: vec![Encoding::Json, Encoding::Bin],
            ..Default::default()
        };
        save(
            &options,
            "generic",
            &paths,
            &facts,
            &shared,
            &target,
            build_manifest_memory_layout(&target, None),
            &super::super::solve_summary::SolveSummary::default().json(),
            &json!({"command":[],"inputs":{},"binary":{"path":"synthetic","sha256":"synthetic"}}),
            &mut Timing::default(),
            &Stages::new(None, Instant::now()),
        );
        let json =
            load::<B64>(&directory, Encoding::Json, true, &shared, "generic", &Stages::new(None, Instant::now()));
        let bin = load::<B64>(&directory, Encoding::Bin, true, &shared, "generic", &Stages::new(None, Instant::now()));
        let encoded_manifest = bincode::serialize(&json.manifest).unwrap();
        assert_eq!(json.manifest, bincode::deserialize(&encoded_manifest).unwrap());
        let mut a = TraceWriter::default();
        let mut b = TraceWriter::default();
        assert_eq!(a.capture(&json.paths[0].checkpoint), b.capture(&bin.paths[0].checkpoint));
        assert_eq!(a.segments, b.segments);
        assert_eq!(json.facts, bin.facts);
        let mut restored = TestTarget::default();
        assert_eq!(json.manifest.model_bindings, vec![("devices.timer.limit".to_string(), symbol.as_u32())]);
        restore_target(&json.manifest, &mut restored);
        assert_eq!(target.pre_state().get(&Name::from_u32(0)), restored.pre_state().get(&Name::from_u32(0)));
        assert_eq!(target.model_bindings(), restored.model_bindings());
        let reject = || {
            assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| load::<B64>(
                &directory,
                Encoding::Json,
                false,
                &shared,
                "generic",
                &Stages::new(None, Instant::now()),
            )))
            .is_err())
        };
        let manifest = fs::read(directory.join("manifest.json")).unwrap();
        let original: Value = serde_json::from_slice(&manifest).unwrap();
        for invalid in [
            json!([["devices.timer.limit", symbol.as_u32()], ["devices.timer.limit", symbol.as_u32()]]),
            json!([["devices.timer.limit", guard.as_u32() + 1]]),
        ] {
            let mut corrupted = original.clone();
            corrupted["model_bindings"] = invalid;
            fs::write(directory.join("manifest.json"), serde_json::to_vec(&corrupted).unwrap()).unwrap();
            reject();
        }
        let duplicate_key =
            format!("{{\"model_bindings\":[],{}", std::str::from_utf8(&manifest).unwrap().strip_prefix('{').unwrap());
        fs::write(directory.join("manifest.json"), duplicate_key).unwrap();
        reject();

        let current_json = fs::read(directory.join("segments.json")).unwrap();
        let current_bin = fs::read(directory.join("segments.bin")).unwrap();
        let mut previous = original.clone();
        previous["encoding_schema_version"] = json!(1);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&previous).unwrap()).unwrap();
        for encoding in [Encoding::Json, Encoding::Bin] {
            let loaded =
                load::<B64>(&directory, encoding, true, &shared, "generic", &Stages::new(None, Instant::now()));
            assert!(!loaded.facts[0].post_unique);
            assert_eq!(loaded.paths[0].path.register_write_guards.len(), 1);
        }
        // 写出两种真实旧版布局，验证按清单版本选择二进制解码。
        let legacy_segments: Envelope<LegacyLinkedSegment<B64>> = serde_json::from_slice(&current_json).unwrap();
        let paths_json = fs::read(directory.join("paths.json")).unwrap();
        let paths_bin = fs::read(directory.join("paths.bin")).unwrap();
        let legacy_paths: Envelope<CachedPath<B64, LegacyPathData<B64>>> = serde_json::from_slice(&paths_json).unwrap();
        fs::write(directory.join("paths.json"), serde_json::to_vec(&legacy_paths).unwrap()).unwrap();
        fs::write(directory.join("paths.bin"), bincode::serialize(&legacy_paths).unwrap()).unwrap();
        let mut legacy = original;
        legacy.as_object_mut().unwrap().remove("encoding_schema_version").unwrap();
        for encoding in [Encoding::Json, Encoding::Bin] {
            // v12 已使用新分段布局，路径仍是旧布局。
            fs::write(directory.join("segments.json"), &current_json).unwrap();
            fs::write(directory.join("segments.bin"), &current_bin).unwrap();
            fs::write(directory.join("manifest.json"), serde_json::to_vec(&legacy).unwrap()).unwrap();
            let loaded =
                load::<B64>(&directory, encoding, true, &shared, "generic", &Stages::new(None, Instant::now()));
            assert_eq!(loaded.manifest.encoding_schema_version, 0);
            assert!(loaded.paths[0].path.register_write_guards.is_empty());
            let resident = &loaded.paths[0];
            let mut solver = Solver::from_checkpoint(&context, resident.checkpoint.clone());
            assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
            let mut sample =
                resident.path.materialize(&mut smt::Model::new(&solver), &shared, "fork", 42, None).unwrap();
            let facts = loaded.facts[0].clone().into();
            for has_encoding in [false, true] {
                if has_encoding {
                    sample.pre_registers.insert("$encoding".into(), json!({"bits":"0000000010000101"}));
                }
                assert_eq!(
                    resident.path.judge(&mut solver, &shared, &sample, &[], 42, |_, _| Ok(())).unwrap().is_some(),
                    !has_encoding
                );
                assert_eq!(
                    resident
                        .path
                        .classify(&mut solver, &shared, &sample, &[], 42, &facts, |_, _| Ok(()))
                        .unwrap()
                        .is_some(),
                    !has_encoding
                );
            }
        }
        fs::write(directory.join("segments.json"), serde_json::to_vec(&legacy_segments).unwrap()).unwrap();
        fs::write(directory.join("segments.bin"), bincode::serialize(&legacy_segments).unwrap()).unwrap();
        legacy["schema_version"] = json!(11);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&legacy).unwrap()).unwrap();
        for encoding in [Encoding::Json, Encoding::Bin] {
            let loaded =
                load::<B64>(&directory, encoding, true, &shared, "generic", &Stages::new(None, Instant::now()));
            assert_eq!(loaded.manifest.schema_version, 11);
            assert_eq!(loaded.manifest.model_bindings, json.manifest.model_bindings);
            assert_eq!(loaded.path_signatures, vec![42]);
        }
        legacy["schema_version"] = json!(10);
        legacy.as_object_mut().unwrap().remove("model_bindings").unwrap();
        legacy["pma_sizes"] = json!([["ram.first", symbol.as_u32()]]);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&legacy).unwrap()).unwrap();
        for encoding in [Encoding::Json, Encoding::Bin] {
            use super::super::target::{riscv::RiscvPlatformConfig, RV64};
            let loaded =
                load::<B64>(&directory, encoding, true, &shared, "generic", &Stages::new(None, Instant::now()));
            assert_eq!(loaded.manifest.schema_version, 10);
            assert_eq!(loaded.manifest.completeness, "complete");
            assert_eq!(loaded.manifest.model_bindings, vec![("pma_regions.ram.first.size".into(), symbol.as_u32())]);
            assert_eq!(loaded.paths.len(), 1);
            assert_eq!(loaded.paths[0].signature, 42);
            assert_eq!(loaded.paths[0].path.result, Val::Bits(B64::new(7, 8)));
            assert_eq!(loaded.facts, json.facts);
            let mut rv = RV64::<B64>::default();
            rv.platform = RiscvPlatformConfig::from_merged_toml(
                &"[[pma_regions]]\nname='ram.first'\nbase=0\nsize='symbolic'\nattr='ram'".parse().unwrap(),
            )
            .unwrap();
            restore_target(&loaded.manifest, &mut rv);
            assert_eq!(rv.model_bindings(), &[("pma_regions.ram.first.size".into(), symbol)]);
        }
        fs::write(directory.join("segments.json"), current_json).unwrap();
        fs::write(directory.join("segments.bin"), current_bin).unwrap();
        fs::write(directory.join("paths.json"), paths_json).unwrap();
        fs::write(directory.join("paths.bin"), paths_bin).unwrap();
        let mut changed: Value = serde_json::from_slice(&manifest).unwrap();
        changed["encoding_schema_version"] = json!(99);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&changed).unwrap()).unwrap();
        reject();
        changed["encoding_schema_version"] = json!(ENCODING_SCHEMA_VERSION);
        changed["schema_version"] = json!(1);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&changed).unwrap()).unwrap();
        reject();
        changed["schema_version"] = json!(CACHE_SCHEMA_VERSION);
        changed["paths"][0]["entries"] = json!(2);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&changed).unwrap()).unwrap();
        reject();
        fs::write(directory.join("manifest.json"), &manifest).unwrap();
        let data = fs::read(directory.join("paths.json")).unwrap();
        let mut changed: Value = serde_json::from_slice(&data).unwrap();
        changed["batch_id"] = json!("mixed");
        fs::write(directory.join("paths.json"), serde_json::to_vec(&changed).unwrap()).unwrap();
        reject();
        fs::write(directory.join("paths.json"), &data).unwrap();
        fs::remove_file(directory.join("segments.bin")).unwrap();
        reject();
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn 零路径快照不写出没有声明的模型绑定() {
        use super::super::{
            solve_summary::SolveSummary,
            target::{riscv::RiscvPlatformConfig, RV64},
        };
        use isla_lib::smt::Sym;
        let shared = SharedState::<B64>::empty(Symtab::new());
        let mut target = RV64::<B64>::default();
        target.platform = RiscvPlatformConfig::from_merged_toml(
            &"[[pma_regions]]\nname='ram.first'\nbase=0\nsize='symbolic'\nattr='ram'".parse().unwrap(),
        )
        .unwrap();
        let key = "pma_regions.ram.first.size";
        target.restore_model_bindings(&[(key.into(), Sym::from_u32(19))]).unwrap();
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "output/path-cache/zero-path-{}-{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()
        ));
        let stages = Stages::new(None, Instant::now());
        save(
            &Options {
                write: Some(directory.clone()),
                format: vec![Encoding::Json, Encoding::Bin],
                ..Default::default()
            },
            "generic",
            &[],
            &[],
            &shared,
            &target,
            build_manifest_memory_layout(&target, None),
            &SolveSummary::default().json(),
            &json!({"command":[],"inputs":{},"binary":{"path":"fixture","sha256":"fixture"}}),
            &mut Timing::default(),
            &stages,
        );
        let loaded = load(&directory, Encoding::Bin, true, &shared, "generic", &stages);
        assert!(loaded.manifest.model_bindings.is_empty());
        assert!(loaded.paths.is_empty());
        let mut restored = RV64::<B64>::default();
        restored.platform = target.platform;
        restore_target(&loaded.manifest, &mut restored);
        assert!(restored.model_bindings().is_empty());
        let mut corrupted: Value = serde_json::from_slice(&fs::read(directory.join("manifest.json")).unwrap()).unwrap();
        corrupted["model_bindings"] = json!([[key, 19]]);
        fs::write(directory.join("manifest.json"), serde_json::to_vec(&corrupted).unwrap()).unwrap();
        let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            load(&directory, Encoding::Bin, true, &shared, "generic", &stages)
        }))
        .err()
        .expect("零路径缓存必须拒绝未声明的绑定");
        assert_eq!(error.downcast_ref::<String>().unwrap(), "缓存引用未声明的常量 v19");
        fs::remove_dir_all(directory).unwrap();
    }

    struct TempDiscoveryDir(PathBuf);
    impl TempDiscoveryDir {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
            let root =
                std::env::temp_dir().join(format!("isla-path-cache-discover-{label}-{}-{nanos}", std::process::id()));
            fs::create_dir_all(&root).unwrap();
            Self(root)
        }
        fn to_path_buf(&self) -> PathBuf {
            self.0.clone()
        }
        fn join(&self, path: impl AsRef<Path>) -> PathBuf {
            self.0.join(path)
        }
    }
    impl Drop for TempDiscoveryDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn write_stub_cache(dir: &Path, clause: &str, encoding: Encoding) {
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join("manifest.json"), serde_json::to_vec(&json!({"clause": clause})).unwrap()).unwrap();
        let ext = extension(encoding);
        fs::write(dir.join(format!("paths.{ext}")), b"stub").unwrap();
        fs::write(dir.join(format!("segments.{ext}")), b"stub").unwrap();
    }

    #[test]
    fn discover_cache_dirs_single_leaf_backward_compatible() {
        let root = TempDiscoveryDir::new("leaf");
        let leaf = root.join("ITYPE");
        write_stub_cache(&leaf, "zITYPE", Encoding::Bin);
        // 叶子缓存目录包含 manifest.json，绝不能向下递归其子目录。
        write_stub_cache(&leaf.join("nested_decoy"), "zDECOY", Encoding::Bin);

        let discovered = discover_cache_dirs(&[leaf.clone()], Encoding::Bin).unwrap();
        assert_eq!(discovered, vec![leaf]);
        assert_eq!(discover_manifest_clauses(&discovered).unwrap(), vec!["zITYPE".to_string()]);
    }

    #[test]
    fn discover_cache_dirs_nested_tree_lexicographical_and_encoding_filter() {
        let root = TempDiscoveryDir::new("nested");
        let dir_b = root.join("b/sub/BTYPE");
        let dir_a = root.join("a/ITYPE");
        let dir_json = root.join("c/ONLY_JSON");
        let dir_notes = root.join("notes");
        write_stub_cache(&dir_b, "zBTYPE", Encoding::Bin);
        write_stub_cache(&dir_a, "zITYPE", Encoding::Bin);
        write_stub_cache(&dir_json, "zONLY_JSON", Encoding::Json);
        fs::create_dir_all(&dir_notes).unwrap();
        fs::write(dir_notes.join("readme.txt"), b"not a cache").unwrap();

        let bin_dirs = discover_cache_dirs(&[root.to_path_buf()], Encoding::Bin).unwrap();
        assert_eq!(bin_dirs, vec![dir_a, dir_b]);
        assert_eq!(discover_manifest_clauses(&bin_dirs).unwrap(), vec!["zBTYPE".to_string(), "zITYPE".to_string()]);

        let json_dirs = discover_cache_dirs(&[root.to_path_buf()], Encoding::Json).unwrap();
        assert_eq!(json_dirs, vec![dir_json]);
        assert_eq!(discover_manifest_clauses(&json_dirs).unwrap(), vec!["zONLY_JSON".to_string()]);
    }

    #[cfg(unix)]
    #[test]
    fn discover_cache_dirs_deduplicates_parent_child_and_symlinks() {
        use std::os::unix::fs::symlink;

        let root = TempDiscoveryDir::new("dedup");
        let tree = root.join("tree");
        let dir_a = tree.join("a/ITYPE");
        let dir_b = tree.join("b/sub/BTYPE");
        write_stub_cache(&dir_a, "zITYPE", Encoding::Bin);
        write_stub_cache(&dir_b, "zBTYPE", Encoding::Bin);
        let link_tree = root.join("tree_link");
        symlink(&tree, &link_tree).unwrap();

        // 父目录 + 子目录 + 指向父目录的符号链接 -> 规范路径去重并保持确定性顺序。
        let discovered = discover_cache_dirs(&[tree.clone(), dir_a.clone(), link_tree], Encoding::Bin).unwrap();
        assert_eq!(discovered, vec![dir_a.clone(), dir_b.clone()]);

        // 子目录在前、父目录在后 -> 保持首次发现顺序并去重。
        let reversed = discover_cache_dirs(&[dir_b.clone(), tree], Encoding::Bin).unwrap();
        assert_eq!(reversed, vec![dir_b, dir_a]);
    }

    #[cfg(unix)]
    #[test]
    fn discover_cache_dirs_protects_against_symlink_cycles() {
        use std::os::unix::fs::symlink;

        let root = TempDiscoveryDir::new("cycle");
        let dir_a = root.join("a/ITYPE");
        write_stub_cache(&dir_a, "zITYPE", Encoding::Bin);
        symlink(root.to_path_buf(), root.join("a/loop_to_root")).unwrap();

        let c1 = root.join("c1");
        let c2 = root.join("c2");
        fs::create_dir_all(&c1).unwrap();
        fs::create_dir_all(&c2).unwrap();
        symlink(&c2, c1.join("to_c2")).unwrap();
        symlink(&c1, c2.join("to_c1")).unwrap();

        let discovered = discover_cache_dirs(&[root.to_path_buf()], Encoding::Bin).unwrap();
        assert_eq!(discovered, vec![dir_a]);
    }

    #[test]
    fn discover_cache_dirs_rejects_empty_missing_and_mismatched_encoding() {
        let root = TempDiscoveryDir::new("errors");
        let empty = root.join("empty");
        fs::create_dir_all(&empty).unwrap();
        let err_empty = discover_cache_dirs(&[empty.clone()], Encoding::Bin).unwrap_err();
        assert_eq!(
            err_empty,
            format!("路径缓存目录 {} 中未找到任何有效的路径缓存（缺少 manifest.json）", empty.display())
        );

        let missing = root.join("does_not_exist");
        let err_missing = discover_cache_dirs(&[missing.clone()], Encoding::Bin).unwrap_err();
        assert_eq!(err_missing, format!("路径缓存目录不存在或不是目录：{}", missing.display()));

        let bin_only = root.join("bin_only");
        write_stub_cache(&bin_only.join("ITYPE"), "zITYPE", Encoding::Bin);
        let err_mismatch = discover_cache_dirs(&[bin_only.clone()], Encoding::Json).unwrap_err();
        assert_eq!(
            err_mismatch,
            format!(
                "路径缓存目录 {} 中未找到有效的 json 编码缓存（发现 1 个含 manifest.json 但缺少 paths.json/segments.json 的目录，请检查 --path-cache-encoding）",
                bin_only.display()
            )
        );
    }

    #[test]
    fn discover_manifest_clauses_rejects_missing_and_empty_clause() {
        let root = TempDiscoveryDir::new("manifest-clauses-err");

        let no_manifest = root.join("no_manifest");
        fs::create_dir_all(&no_manifest).unwrap();
        let err_open = discover_manifest_clauses(&[no_manifest]).unwrap_err();
        assert!(err_open.contains("无法打开路径缓存清单"), "{err_open}");

        let missing_field = root.join("missing_field");
        fs::create_dir_all(&missing_field).unwrap();
        fs::write(missing_field.join("manifest.json"), b"{}").unwrap();
        let err_missing = discover_manifest_clauses(&[missing_field]).unwrap_err();
        assert!(err_missing.contains("缺少有效 clause 字段"), "{err_missing}");

        let empty_clause = root.join("empty_clause");
        fs::create_dir_all(&empty_clause).unwrap();
        fs::write(empty_clause.join("manifest.json"), b"{\"clause\":\"\"}").unwrap();
        let err_empty = discover_manifest_clauses(&[empty_clause]).unwrap_err();
        assert!(err_empty.contains("clause 字段为空"), "{err_empty}");
    }

    #[test]
    fn filter_cache_dirs_by_clauses_selects_subset_and_rejects_missing() {
        let root = TempDiscoveryDir::new("filter-clauses");
        let dir_addiw = root.join("a/ADDIW");
        let dir_btype = root.join("b/BTYPE");
        let dir_itype = root.join("c/ITYPE");
        write_stub_cache(&dir_addiw, "zADDIW", Encoding::Bin);
        write_stub_cache(&dir_btype, "zBTYPE", Encoding::Bin);
        write_stub_cache(&dir_itype, "zITYPE", Encoding::Bin);

        let all_dirs = discover_cache_dirs(&[root.to_path_buf()], Encoding::Bin).unwrap();
        assert_eq!(all_dirs, vec![dir_addiw.clone(), dir_btype.clone(), dir_itype.clone()]);

        let single_req: std::collections::HashSet<String> = ["zITYPE".to_string()].into_iter().collect();
        assert_eq!(filter_cache_dirs_by_clauses(&all_dirs, &single_req).unwrap(), vec![dir_itype.clone()]);

        let pair_req: std::collections::HashSet<String> =
            ["zITYPE".to_string(), "zADDIW".to_string()].into_iter().collect();
        assert_eq!(filter_cache_dirs_by_clauses(&all_dirs, &pair_req).unwrap(), vec![dir_addiw, dir_itype]);

        let missing_req: std::collections::HashSet<String> =
            ["zITYPE".to_string(), "zNO_SUCH".to_string()].into_iter().collect();
        let err = filter_cache_dirs_by_clauses(&all_dirs, &missing_req).unwrap_err();
        assert_eq!(
            err,
            "请求的 clause [\"zNO_SUCH\"] 未出现在已发现的路径缓存集合 {\"zADDIW\", \"zBTYPE\", \"zITYPE\"} 中"
        );
    }

    #[test]
    fn discover_cache_dirs_real_boom_ablation_caches_readonly() {
        let caches_boom = PathBuf::from(
            "/data2/baiyifan/workplace/isla-runner/output/ablation-20261217/boom-7d1b075-ablation/caches_boom",
        );
        if !caches_boom.is_dir() {
            return;
        }
        let dirs = discover_cache_dirs(&[caches_boom.clone()], Encoding::Bin).unwrap();
        let dirs_again = discover_cache_dirs(&[caches_boom.clone()], Encoding::Bin).unwrap();
        assert_eq!(dirs, dirs_again);
        assert_eq!(dirs.len(), 62);
        assert_eq!(dirs.first().unwrap().file_name().unwrap().to_str().unwrap(), "ADDIW");
        assert_eq!(dirs.last().unwrap().file_name().unwrap().to_str().unwrap(), "STORE_FP");

        let clauses = discover_manifest_clauses(&dirs).unwrap();
        assert_eq!(clauses.len(), 62);
        assert_eq!(clauses.first().unwrap(), "zADDIW");
        assert_eq!(clauses.last().unwrap(), "zSTORE_FP");

        let err_json = discover_cache_dirs(&[caches_boom.clone()], Encoding::Json).unwrap_err();
        assert_eq!(
            err_json,
            format!(
                "路径缓存目录 {} 中未找到有效的 json 编码缓存（发现 62 个含 manifest.json 但缺少 paths.json/segments.json 的目录，请检查 --path-cache-encoding）",
                caches_boom.display()
            )
        );
    }

    struct AdaptTestTarget {
        payload_addr: Option<u64>,
        csrs: Vec<isla_lib::config::SymbolicRegisterConfig>,
        pre: super::super::target::PreStateCtx<B64>,
    }

    impl Target<B64> for AdaptTestTarget {
        fn arch_name(&self) -> &'static str {
            "riscv64"
        }
        fn xlen_name(&self) -> &'static str {
            "xlen"
        }
        fn xlen(&self) -> &'static str {
            "64"
        }
        fn reg_list(&self) -> Vec<String> {
            Vec::new()
        }
        fn instruction_entry_registers(&self) -> Option<super::super::target::InstructionEntryRegisters> {
            Some(super::super::target::InstructionEntryRegisters {
                pc: "PC",
                next_pc: "nextPC",
                reset_address: "pc_reset_address",
                payload_addr: self.payload_addr,
            })
        }
        fn symbolic_csrs(&self) -> &[isla_lib::config::SymbolicRegisterConfig] {
            &self.csrs
        }
        fn pre_state(&self) -> &super::super::target::PreStateCtx<B64> {
            &self.pre
        }
        fn pre_state_mut(&mut self) -> &mut super::super::target::PreStateCtx<B64> {
            &mut self.pre
        }
    }

    #[test]
    fn adapt_paths_relocates_independent_concrete_pc_and_keeps_pc_dependent_paths() {
        use isla_lib::{
            executor::samples::{SamplePath, Terminal},
            ir::{SharedState, Val},
            smt::{checkpoint, smtlib::Exp, Config, Event},
        };
        use std::collections::BTreeMap;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let pc_enc = isla_lib::zencode::encode("PC");
        let next_pc_enc = isla_lib::zencode::encode("nextPC");
        let mut symtab = Symtab::new();
        let pc_name = symtab.intern(&pc_enc);
        symtab.intern(&next_pc_enc);
        let shared = SharedState::<B64>::empty(symtab);
        let ctx = Context::new(Config::new());

        // 路径 0：入口后未读未写 PC/nextPC，应重定位到 0x80001000 / 0x80001004。
        let mut solver0 = Solver::<B64>::new(&ctx);
        solver0.add_event(Event::WriteReg(pc_name, Vec::new(), Val::Bits(B64::new(0x1000_0000, 64))));
        let ckpt0 = checkpoint(&mut solver0);
        let path0 = ResidentPath {
            clause_id: "zLOAD".into(),
            signature: 1,
            checkpoint: ckpt0,
            path: SamplePath {
                pre: BTreeMap::from([
                    ("PC".into(), Val::Bits(B64::new(0x1000_0000, 64))),
                    ("nextPC".into(), Val::Bits(B64::new(0x1000_0004, 64))),
                ]),
                post: BTreeMap::from([
                    ("PC".into(), Val::Bits(B64::new(0x1000_0000, 64))),
                    ("nextPC".into(), Val::Bits(B64::new(0x1000_0004, 64))),
                ]),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::from([
                    ("PC".into(), Exp::Bool(false)),
                    ("nextPC".into(), Exp::Bool(false)),
                ]),
                result: Val::Unit,
                terminal: Terminal::Normal,
            },
            records: Default::default(),
            pure_definitions: Vec::new(),
            coverage: super::super::resident::ClauseCoverage {
                complete: true,
                filtered: false,
                source_matches: true,
                path_count: 2,
                entry_events: 1,
            },
        };

        // 路径 1：执行体读取了 PC（例如 AUIPC），绝不可静默重定位。
        let mut solver1 = Solver::<B64>::new(&ctx);
        solver1.add_event(Event::WriteReg(pc_name, Vec::new(), Val::Bits(B64::new(0x1000_0000, 64))));
        solver1.add_event(Event::ReadReg(pc_name, Vec::new(), Val::Bits(B64::new(0x1000_0000, 64))));
        let ckpt1 = checkpoint(&mut solver1);
        let mut path1 = path0.clone();
        path1.clause_id = "zUTYPE".into();
        path1.signature = 2;
        path1.checkpoint = ckpt1;

        let target = AdaptTestTarget { payload_addr: Some(0x8000_1000), csrs: Vec::new(), pre: Default::default() };
        let mut paths = vec![path0, path1];
        adapt_paths_to_target(&mut paths, &shared, &target, None);

        assert_eq!(paths[0].path.pre["PC"], Val::Bits(B64::new(0x8000_1000, 64)));
        assert_eq!(paths[0].path.pre["nextPC"], Val::Bits(B64::new(0x8000_1004, 64)));
        assert_eq!(paths[0].path.post["PC"], Val::Bits(B64::new(0x8000_1000, 64)));
        assert_eq!(paths[0].path.post["nextPC"], Val::Bits(B64::new(0x8000_1004, 64)));

        assert_eq!(paths[1].path.pre["PC"], Val::Bits(B64::new(0x1000_0000, 64)));
        assert_eq!(paths[1].path.pre["nextPC"], Val::Bits(B64::new(0x1000_0004, 64)));
    }

    #[test]
    fn adapt_paths_constrains_symbolic_pc_to_payload_addr() {
        use isla_lib::{
            executor::samples::{SamplePath, Terminal},
            ir::{SharedState, Val},
            smt::{
                checkpoint,
                smtlib::{Exp, Ty},
                Config, Model,
            },
            source_loc::SourceLoc,
        };
        use std::collections::BTreeMap;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let pc_enc = isla_lib::zencode::encode("PC");
        let next_pc_enc = isla_lib::zencode::encode("nextPC");
        let mut symtab = Symtab::new();
        symtab.intern(&pc_enc);
        symtab.intern(&next_pc_enc);
        let shared = SharedState::<B64>::empty(symtab);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let pc_sym = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let ckpt = checkpoint(&mut solver);

        let resident = ResidentPath {
            clause_id: "zLOAD".into(),
            signature: 7,
            checkpoint: ckpt,
            path: SamplePath {
                pre: BTreeMap::from([("PC".into(), Val::Symbolic(pc_sym))]),
                post: BTreeMap::new(),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
                result: Val::Unit,
                terminal: Terminal::Normal,
            },
            records: Default::default(),
            pure_definitions: Vec::new(),
            coverage: Default::default(),
        };

        let target = AdaptTestTarget { payload_addr: Some(0x8000_1000), csrs: Vec::new(), pre: Default::default() };
        let mut paths = vec![resident];
        adapt_paths_to_target(&mut paths, &shared, &target, None);

        let mut replayed = Solver::<B64>::from_checkpoint(&ctx, paths[0].checkpoint.clone());
        assert!(replayed.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let mut model = Model::new(&replayed);
        model.set_complete_model(true);
        assert_eq!(model.get_var(pc_sym).unwrap().unwrap_exp(), Exp::Bits64(B64::new(0x8000_1000, 64)));
    }

    #[test]
    fn adapt_paths_injects_symbolic_register_pin_constraints() {
        use isla_lib::{
            config::SymbolicRegisterConfig,
            executor::samples::{SamplePath, Terminal},
            ir::{SharedState, Val},
            smt::{
                checkpoint,
                smtlib::{bits64, Exp, Ty},
                Config, Model,
            },
            source_loc::SourceLoc,
        };
        use std::collections::BTreeMap;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

        let bits_enc = isla_lib::zencode::encode("bits");
        let mut symtab = Symtab::new();
        let bits_field = symtab.intern(&bits_enc);
        let shared = SharedState::<B64>::empty(symtab);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let full_sym = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let partial_sym = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let ckpt = checkpoint(&mut solver);

        let full_val: u64 = 0x8000_0000_0034_112f;
        let partial_mask: u64 = 0x00ff_00ff_0000_000fu64;
        let partial_val: u64 = 0x00a5_005a_0000_0009u64;

        let resident = ResidentPath {
            clause_id: "zLOAD".into(),
            signature: 11,
            checkpoint: ckpt,
            path: SamplePath {
                pre: BTreeMap::from([
                    // 单字段 struct 寄存器（与 Sail 包装 CSR 结构一致）
                    ("wrapped_reg".into(), Val::Struct([(bits_field, Val::Symbolic(full_sym))].into_iter().collect())),
                    // 顶层位向量符号寄存器
                    ("plain_reg".into(), Val::Symbolic(partial_sym)),
                ]),
                post: BTreeMap::new(),
                memory: Vec::new(),
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
                result: Val::Unit,
                terminal: Terminal::Normal,
            },
            records: Default::default(),
            pure_definitions: Vec::new(),
            coverage: Default::default(),
        };

        let target = AdaptTestTarget {
            payload_addr: None,
            csrs: vec![
                SymbolicRegisterConfig {
                    name: "wrapped_reg".into(),
                    pin_mask: u64::MAX.into(),
                    pin_value: full_val.into(),
                    nonzero_groups: Vec::new(),
                    derive_bit: None,
                    allowed: None,
                },
                SymbolicRegisterConfig {
                    name: "plain_reg".into(),
                    pin_mask: partial_mask.into(),
                    pin_value: partial_val.into(),
                    nonzero_groups: Vec::new(),
                    derive_bit: None,
                    allowed: None,
                },
            ],
            pre: Default::default(),
        };

        let mut paths = vec![resident];
        adapt_paths_to_target(&mut paths, &shared, &target, None);

        let mut replayed = Solver::<B64>::from_checkpoint(&ctx, paths[0].checkpoint.clone());
        assert!(replayed.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        {
            let mut model = Model::new(&replayed);
            model.set_complete_model(true);
            assert_eq!(model.get_var(full_sym).unwrap().unwrap_exp(), Exp::Bits64(B64::new(full_val, 64)));
            let Exp::Bits64(plain_bits) = model.get_var(partial_sym).unwrap().unwrap_exp() else {
                panic!("plain_reg 应为 64 位位向量");
            };
            assert_eq!(plain_bits.lower_u64() & partial_mask, partial_val);
        }

        // 进一步证明反例不可满足：任何模型都不可能违反固定位约束。
        let violate_full = Exp::Neq(Box::new(Exp::Var(full_sym)), Box::new(bits64(full_val, 64)));
        assert!(replayed.check_sat_with(&violate_full, SourceLoc::unknown()).is_unsat().unwrap());
        let violate_partial = Exp::Neq(
            Box::new(Exp::Bvand(Box::new(Exp::Var(partial_sym)), Box::new(bits64(partial_mask, 64)))),
            Box::new(bits64(partial_val, 64)),
        );
        assert!(replayed.check_sat_with(&violate_partial, SourceLoc::unknown()).is_unsat().unwrap());
    }

    #[test]
    fn adapt_paths_injects_commit_implies_valid_ram_bounds() {
        use isla_lib::{
            executor::samples::{SamplePath, Terminal},
            ir::{SharedState, Val},
            smt::{
                checkpoint,
                smtlib::{bits64, Exp, Ty},
                Config, Event, Model, ReadOpts,
            },
            source_loc::SourceLoc,
        };
        use std::collections::BTreeMap;
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);

        let shared = SharedState::<B64>::empty(Symtab::new());
        let ctx = Context::new(Config::new());

        // 路径 0：提交 8 字节读访存（commit == true），地址自由符号。
        let mut solver0 = Solver::<B64>::new(&ctx);
        let addr0 = solver0.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let val0 = solver0.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let ckpt0 = checkpoint(&mut solver0);
        let path0 = ResidentPath {
            clause_id: "zLOAD".into(),
            signature: 21,
            checkpoint: ckpt0,
            path: SamplePath {
                pre: BTreeMap::from([("addr".into(), Val::Symbolic(addr0))]),
                post: BTreeMap::new(),
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(val0),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(addr0),
                    bytes: 8,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: BTreeMap::new(),
                register_write_guards: BTreeMap::new(),
                result: Val::Unit,
                terminal: Terminal::Normal,
            },
            records: Default::default(),
            pure_definitions: Vec::new(),
            coverage: Default::default(),
        };

        // 路径 1：早陷入路径，访存挂在 commit_flag 上且路径内 commit_flag == false，地址固定 0x0。
        let mut solver1 = Solver::<B64>::new(&ctx);
        let addr1 = solver1.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let val1 = solver1.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let commit_flag = solver1.declare_const(Ty::Bool, SourceLoc::unknown());
        solver1.assert(Exp::Eq(Box::new(Exp::Var(addr1)), Box::new(bits64(0, 64))));
        solver1.assert(Exp::Not(Box::new(Exp::Var(commit_flag))));
        let ckpt1 = checkpoint(&mut solver1);
        let path1 = ResidentPath {
            clause_id: "zLOAD".into(),
            signature: 22,
            checkpoint: ckpt1,
            path: SamplePath {
                pre: BTreeMap::from([("addr".into(), Val::Symbolic(addr1))]),
                post: BTreeMap::new(),
                memory: vec![Event::ReadMem {
                    value: Val::Symbolic(val1),
                    read_kind: Val::Unit,
                    address: Val::Symbolic(addr1),
                    bytes: 8,
                    tag_value: None,
                    opts: ReadOpts::default(),
                    region: "ram",
                }],
                memory_guards: BTreeMap::from([(0usize, Exp::Var(commit_flag))]),
                register_write_guards: BTreeMap::new(),
                result: Val::Unit,
                terminal: Terminal::Normal,
            },
            records: Default::default(),
            pure_definitions: Vec::new(),
            coverage: Default::default(),
        };

        let target = AdaptTestTarget { payload_addr: None, csrs: Vec::new(), pre: Default::default() };
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let layout = crate::isarch::isa::MemoryLayoutConstraint {
            allowed_ram_ranges: vec![(0x8000_0000u64, 0x8010_0000u64)],
            read_only_ranges: Vec::new(),
            excluded_ranges: vec![(0x8000_0000u64, 0x8000_2000u64)],
        };
        let mut paths = vec![path0, path1];
        adapt_paths_to_target(&mut paths, &shared, &target, Some(&layout));

        // 路径 0：模型必须落在 [0x8000_2000, 0x8010_0000 - 8]，且 0x0 / 保留区 / 越界均 UNSAT。
        let mut replayed0 = Solver::<B64>::from_checkpoint(&ctx, paths[0].checkpoint.clone());
        assert!(replayed0.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        {
            let mut model = Model::new(&replayed0);
            model.set_complete_model(true);
            let Exp::Bits64(bits) = model.get_var(addr0).unwrap().unwrap_exp() else {
                panic!("addr0 应为 64 位位向量");
            };
            let concrete = bits.lower_u64();
            assert!(concrete >= 0x8000_2000 && concrete + 8 <= 0x8010_0000, "越界地址: {concrete:#x}");
        }
        assert!(replayed0
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(addr0)), Box::new(bits64(0, 64))), SourceLoc::unknown())
            .is_unsat()
            .unwrap());
        assert!(replayed0
            .check_sat_with(
                &Exp::Eq(Box::new(Exp::Var(addr0)), Box::new(bits64(0x8000_1000, 64))),
                SourceLoc::unknown()
            )
            .is_unsat()
            .unwrap());
        assert!(replayed0
            .check_sat_with(
                &Exp::Eq(Box::new(Exp::Var(addr0)), Box::new(bits64(0x800f_fffc, 64))),
                SourceLoc::unknown()
            )
            .is_unsat()
            .unwrap());
        assert!(replayed0
            .check_sat_with(
                &Exp::Eq(Box::new(Exp::Var(addr0)), Box::new(bits64(0x8000_2000, 64))),
                SourceLoc::unknown()
            )
            .is_sat()
            .unwrap());

        // 路径 1：commit == false 的早陷入路径完全不受 RAM 边界约束影响，addr1 == 0x0 仍 SAT。
        let mut replayed1 = Solver::<B64>::from_checkpoint(&ctx, paths[1].checkpoint.clone());
        assert!(replayed1.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let mut model1 = Model::new(&replayed1);
        model1.set_complete_model(true);
        assert_eq!(model1.get_var(addr1).unwrap().unwrap_exp(), Exp::Bits64(B64::new(0, 64)));
    }

    #[test]
    fn memory_layout_assertions_supports_multi_ram_and_read_only_protection() {
        use isla_lib::{
            bitvector::b64::B64,
            smt::{
                smtlib::{bits64, Exp, Ty},
                Config, Context, Solver,
            },
            source_loc::SourceLoc,
        };

        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let layout = crate::isarch::isa::MemoryLayoutConstraint {
            allowed_ram_ranges: vec![(0x8000_0000, 0x8001_0000), (0x9000_0000, 0x9001_0000)],
            read_only_ranges: vec![(0x8000_4000, 0x8000_5000), (0x4000_0000, 0x4001_0000)],
            excluded_ranges: vec![(0x8000_0000, 0x8000_2000)],
        };
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();

        // 读约束：允许两段 RAM 及独立只读 code 区，拒绝保留排除区与空洞。
        let mut read_solver = Solver::<B64>::new(&ctx);
        let r_addr = read_solver.declare_const(Ty::BitVec(64), loc);
        read_solver.assert(memory_layout_assertions(&Exp::Var(r_addr), &Exp::Bool(true), 8, false, &layout));
        assert!(read_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(r_addr)), Box::new(bits64(0x8000_4000, 64))), loc)
            .is_sat()
            .unwrap());
        assert!(read_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(r_addr)), Box::new(bits64(0x4000_0100, 64))), loc)
            .is_sat()
            .unwrap());
        assert!(read_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(r_addr)), Box::new(bits64(0x9000_8000, 64))), loc)
            .is_sat()
            .unwrap());
        assert!(read_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(r_addr)), Box::new(bits64(0x8000_1000, 64))), loc)
            .is_unsat()
            .unwrap());
        assert!(read_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(r_addr)), Box::new(bits64(0x8500_0000, 64))), loc)
            .is_unsat()
            .unwrap());

        // 写约束：允许两段 RAM 的非只读/非排除区，拒绝全部只读区（含独立 code 区）与排除区。
        let mut write_solver = Solver::<B64>::new(&ctx);
        let w_addr = write_solver.declare_const(Ty::BitVec(64), loc);
        write_solver.assert(memory_layout_assertions(&Exp::Var(w_addr), &Exp::Bool(true), 8, true, &layout));
        assert!(write_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(w_addr)), Box::new(bits64(0x8000_4000, 64))), loc)
            .is_unsat()
            .unwrap());
        assert!(write_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(w_addr)), Box::new(bits64(0x4000_0100, 64))), loc)
            .is_unsat()
            .unwrap());
        assert!(write_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(w_addr)), Box::new(bits64(0x8000_3ffc, 64))), loc)
            .is_unsat()
            .unwrap());
        assert!(write_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(w_addr)), Box::new(bits64(0x8000_5000, 64))), loc)
            .is_sat()
            .unwrap());
        assert!(write_solver
            .check_sat_with(&Exp::Eq(Box::new(Exp::Var(w_addr)), Box::new(bits64(0x9000_8000, 64))), loc)
            .is_sat()
            .unwrap());
    }

    #[test]
    fn manifest_memory_layout_validation_accepts_matching_and_rejects_mismatch() {
        let region =
            |name: &str, base: u64, size: u64, kind: &str, writable: bool, forbidden: bool| ManifestMemoryRegion {
                source: "pma".into(),
                name: name.into(),
                base,
                size,
                symbolic_size_bounds: None,
                kind: kind.into(),
                readable: !forbidden,
                writable,
                executable: !forbidden,
                cacheable: !forbidden,
                forbidden,
            };

        // 1. 双方均无布局（最小无 PMA 配置）通过。
        assert_eq!(validate_manifest_memory_layout("zADDI", None, None), Ok(()));
        assert_eq!(validate_multi_cache_memory_layouts("zADDI", None, "zLD", None), Ok(()));

        // 2. 相同区域集合（声明顺序不同经归一化后完全相等）合并加载通过。
        let layout_a = ManifestMemoryLayout::normalized(vec![
            region("ram", 0x8000_0000, 0x1000_0000, "pma", true, false),
            region("code", 0x4000_0000, 0x0010_0000, "read_only", false, false),
            region("mmio", 0x1000_0000, 0x0010_0000, "excluded", false, true),
        ])
        .unwrap();
        let layout_b = ManifestMemoryLayout::normalized(vec![
            region("mmio", 0x1000_0000, 0x0010_0000, "excluded", false, true),
            region("ram", 0x8000_0000, 0x1000_0000, "pma", true, false),
            region("code", 0x4000_0000, 0x0010_0000, "read_only", false, false),
        ])
        .unwrap();
        assert_eq!(validate_multi_cache_memory_layouts("zADDI", Some(&layout_a), "zLD", Some(&layout_b)), Ok(()));
        assert_eq!(validate_manifest_memory_layout("zADDI", Some(&layout_a), Some(&layout_b)), Ok(()));

        // 3. 区域范围不同：多缓存与单缓存校验均报错且指明具体子句与区域。
        let layout_diff_size = ManifestMemoryLayout::normalized(vec![
            region("ram", 0x8000_0000, 0x2000_0000, "pma", true, false),
            region("code", 0x4000_0000, 0x0010_0000, "read_only", false, false),
            region("mmio", 0x1000_0000, 0x0010_0000, "excluded", false, true),
        ])
        .unwrap();
        let err =
            validate_multi_cache_memory_layouts("zADDI", Some(&layout_a), "zLD", Some(&layout_diff_size)).unwrap_err();
        assert!(err.contains("zADDI") && err.contains("zLD") && err.contains("pma:ram@0x80000000"), "{err}");

        // 4. forbidden 属性不同（一份禁探、一份未禁探）：直接报错。
        let layout_diff_forbidden = ManifestMemoryLayout::normalized(vec![
            region("ram", 0x8000_0000, 0x1000_0000, "pma", true, false),
            region("code", 0x4000_0000, 0x0010_0000, "read_only", false, false),
            region("mmio", 0x1000_0000, 0x0010_0000, "pma", true, false),
        ])
        .unwrap();
        let err = validate_manifest_memory_layout("zSD", Some(&layout_diff_forbidden), Some(&layout_a)).unwrap_err();
        assert!(err.contains("zSD") && err.contains("pma:mmio@0x10000000") && err.contains("重新生成"), "{err}");

        // 5. 当前配置声明了 forbidden/code 区域，但旧缓存缺失 memory_layout：直接报错。
        let err = validate_manifest_memory_layout("zLD", None, Some(&layout_a)).unwrap_err();
        assert!(err.contains("zLD") && err.contains("缺少 memory_layout") && err.contains("重新生成"), "{err}");

        // 6. cacheable 与 symbolic_size_bounds 不同时，describe_diff 必须精确打印差异字段。
        let mut reg_sym = region("ram", 0x8000_0000, 0, "pma", true, false);
        reg_sym.cacheable = false;
        reg_sym.symbolic_size_bounds = Some((0x1000, 0x8000));
        let layout_sym = ManifestMemoryLayout::normalized(vec![
            reg_sym,
            region("code", 0x4000_0000, 0x0010_0000, "read_only", false, false),
            region("mmio", 0x1000_0000, 0x0010_0000, "excluded", false, true),
        ])
        .unwrap();
        let err = validate_multi_cache_memory_layouts("zLD", Some(&layout_a), "zSD", Some(&layout_sym)).unwrap_err();
        assert!(err.contains("symbolic_size_bounds") && err.contains("r/w/x/c="), "{err}");
    }
}

use super::{resident::ResidentPath, target::Target};
use isla_lib::{
    bitvector::BV,
    executor::{
        path_cache::{
            self as dto, CachedPath, Facts, LegacyLinkedSegment, LegacyPathData, LinkedSegment, NameEnvironment,
            PathValidator, TracePlan, TraceReader,
        },
        samples::fast::FastFacts,
    },
    ir::{Name, SharedState},
    smt::{Config, ManagedContext, Sym},
};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    time::Instant,
};

/// 每个完成阶段立即追加一行，不依赖 campaign 的最终收尾。
pub struct Stages {
    started: Instant,
    path: Option<PathBuf>,
}
impl Stages {
    pub fn new(output: Option<&Path>, started: Instant) -> Self {
        let path = output.map(|output| {
            fs::create_dir_all(output).expect("创建阶段日志目录失败");
            output.join("path-cache-stages.jsonl")
        });
        Self { started, path }
    }
    pub fn record(&self, stage: &str, seconds: f64, details: Value) {
        let mut row = json!({"stage":stage,"seconds":seconds,"since_start":self.started.elapsed().as_secs_f64()});
        for (key, value) in details.as_object().expect("阶段详情必须是对象") {
            assert!(row.get(key).is_none(), "阶段详情覆盖固定字段：{key}");
            row.as_object_mut().unwrap().insert(key.clone(), value.clone());
        }
        let text = serde_json::to_string(&row).expect("阶段日志编码失败");
        if let Some(path) = &self.path {
            let mut file = fs::OpenOptions::new().create(true).append(true).open(path).expect("打开阶段日志失败");
            writeln!(file, "{text}").expect("追加阶段日志失败");
            // 停止收尾时优先同步缓存本体；阶段日志仍逐行追加，可由监视进程立即读取。
            if isla_lib::executor::program_control::reason().is_none() {
                file.sync_data().expect("同步阶段日志失败");
            }
        }
        eprintln!("[PATH_CACHE_STAGE] {text}");
    }
}

// schema 10 移除模型异常过滤统计，分片格式沿用既有布局。
pub(super) const CACHE_SCHEMA_VERSION: u32 = 12;
const ENCODING_SCHEMA_VERSION: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Encoding {
    Json,
    Bin,
}
#[derive(Clone, Debug, Default)]
pub struct Options {
    pub read: Option<PathBuf>,
    pub extra_reads: Vec<PathBuf>,
    pub write: Option<PathBuf>,
    pub format: Vec<Encoding>,
    pub encoding: Option<Encoding>,
    pub crosscheck: bool,
    pub export_dag: bool,
    pub recompute_facts: bool,
    /// 只保存完整符号路径；类枚举与可选快档证明留待读回后执行。
    pub dag_only: bool,
}
impl Options {
    pub fn enabled(&self) -> bool {
        self.read.is_some() || self.write.is_some()
    }
    pub fn read_roots(&self) -> Vec<PathBuf> {
        self.read.iter().chain(&self.extra_reads).cloned().collect()
    }
    pub fn add_cli(opts: &mut getopts::Options) {
        opts.optopt("", "path-cache-write", "探索完成后写出缓存（必须是新目录）", "<dir>");
        opts.optflag("", "path-cache-only", "仅写符号路径，跳过类枚举和具体样例生成");
        opts.optmulti(
            "",
            "path-cache-read",
            "读回缓存并跳过探索（支持递归发现子目录缓存；fuzz 模式下可多次指定）",
            "<dir>",
        );
        opts.optopt("", "path-cache-format", "写出格式 json、bin、both，默认 both", "<format>");
        opts.optopt("", "path-cache-encoding", "读入格式 json、bin，默认 json", "<encoding>");
        opts.optflag("", "path-cache-crosscheck", "同时解码 JSON 和 bin，逐字段核对");
        opts.optflag("", "path-cache-export-dag", "读缓存后重新导出 DAG");
        opts.optflag("", "path-cache-recompute-facts", "读缓存后重新分析并核对静态事实");
    }
    pub fn parse(matches: &getopts::Matches) -> Self {
        let mut reads = matches.opt_strs("path-cache-read").into_iter().map(PathBuf::from);
        let read = reads.next();
        let extra_reads: Vec<PathBuf> = reads.collect();
        let write = matches.opt_str("path-cache-write").map(PathBuf::from);
        assert!(!(read.is_some() && write.is_some()), "缓存读写不能同时指定");
        let format = match matches.opt_str("path-cache-format").as_deref().unwrap_or("both") {
            "json" => vec![Encoding::Json],
            "bin" => vec![Encoding::Bin],
            "both" => vec![Encoding::Json, Encoding::Bin],
            value => panic!("缓存写出格式无效：{value}"),
        };
        let encoding = match matches.opt_str("path-cache-encoding").as_deref().unwrap_or("json") {
            "json" => Encoding::Json,
            "bin" => Encoding::Bin,
            value => panic!("缓存读取格式无效：{value}"),
        };
        for name in
            ["path-cache-encoding", "path-cache-crosscheck", "path-cache-export-dag", "path-cache-recompute-facts"]
        {
            assert!(!matches.opt_present(name) || read.is_some(), "--{name} 需要 --path-cache-read");
        }
        assert!(
            !matches.opt_present("path-cache-format") || write.is_some(),
            "--path-cache-format 需要 --path-cache-write"
        );
        assert!(
            !matches.opt_present("path-cache-only") || write.is_some(),
            "--path-cache-only 需要 --path-cache-write"
        );
        Self {
            dag_only: matches.opt_present("path-cache-only"),
            read,
            extra_reads,
            write,
            format,
            encoding: Some(encoding),
            crosscheck: matches.opt_present("path-cache-crosscheck"),
            export_dag: matches.opt_present("path-cache-export-dag"),
            recompute_facts: matches.opt_present("path-cache-recompute-facts"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct DataFile {
    pub file: String,
    pub encoding: Encoding,
    pub entries: u64,
    pub batch_id: String,
}
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct Envelope<T> {
    batch_id: String,
    entries: Vec<T>,
}
// manifest 虽然只发布 JSON，也使用完整静态类型，避免引入 deserialize_any。
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SourceFile {
    pub path: PathBuf,
    pub sha256: String,
}
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SourceRecord {
    pub command: Vec<String>,
    pub inputs: std::collections::BTreeMap<String, SourceFile>,
    pub binary: SourceFile,
}
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct ExplorationSummary {
    #[serde(default, rename = "stop_reason")]
    pub stop_reason: Option<String>,
    #[serde(default)]
    pub uncertified: bool,
    pub sampled_paths: u64,
    pub errors: u64,
    #[serde(default)]
    // 已写出的诊断保留原标签，读回时无需猜测历史查询的具体原因。
    pub failure_reasons: std::collections::BTreeMap<String, u64>,
    pub execution_timeouts: u64,
    pub smt_timeouts: u64,
    pub unfinished_paths: u64,
    pub model_exception_paths: u64,
    pub assertion_filtered_paths: u64,
    pub omitted_cases: u64,
    pub model_query_timeouts: u64,
    pub encoding_filtered_paths: u64,
    pub pending_batches: u64,
    pub status: String,
    pub model_coverage: String,
}

impl ExplorationSummary {
    fn completeness(&self) -> &'static str {
        if !matches!(self.status.as_str(), "finished" | "not-applicable")
            || self.errors != 0
            || self.unfinished_paths != 0
        {
            "partial"
        } else {
            "complete"
        }
    }
}

/// DAG 缓存 `manifest.json` 中记录的模型无关内存/PMA 区域摘要条目。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ManifestMemoryRegion {
    pub source: String,
    pub name: String,
    pub base: u64,
    pub size: u64,
    #[serde(default)]
    pub symbolic_size_bounds: Option<(u64, u64)>,
    pub kind: String,
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    pub cacheable: bool,
    pub forbidden: bool,
}

/// DAG 缓存 `manifest.json` 中规范化排序后的内存/PMA 区域摘要。
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestMemoryLayout {
    pub regions: Vec<ManifestMemoryRegion>,
}

impl ManifestMemoryLayout {
    pub fn normalized(mut regions: Vec<ManifestMemoryRegion>) -> Option<Self> {
        if regions.is_empty() {
            return None;
        }
        regions.sort();
        Some(Self { regions })
    }

    pub fn has_strict_constraints(&self) -> bool {
        self.regions.iter().any(|r| r.forbidden || (r.readable && !r.writable))
    }

    pub fn describe_diff(
        left_label: &str,
        left: Option<&Self>,
        right_label: &str,
        right: Option<&Self>,
    ) -> Option<String> {
        if left == right {
            return None;
        }
        match (left, right) {
            (None, Some(r)) => {
                Some(format!("{left_label} 未声明 memory_layout，{right_label} 声明了 {} 个区域", r.regions.len()))
            }
            (Some(l), None) => {
                Some(format!("{left_label} 声明了 {} 个区域，{right_label} 未声明 memory_layout", l.regions.len()))
            }
            (Some(l), Some(r)) => {
                let mut diffs = Vec::new();
                let mut i = 0;
                let mut j = 0;
                while i < l.regions.len() && j < r.regions.len() {
                    let a = &l.regions[i];
                    let b = &r.regions[j];
                    if a == b {
                        i += 1;
                        j += 1;
                    } else if (a.source.as_str(), a.name.as_str(), a.base)
                        == (b.source.as_str(), b.name.as_str(), b.base)
                    {
                        diffs.push(format!(
                            "区域 {}:{}@{:#x} 不一致（{left_label}: size={:#x} symbolic_size_bounds={:?} kind={} r/w/x/c={}/{}/{}/{} forbidden={}；{right_label}: size={:#x} symbolic_size_bounds={:?} kind={} r/w/x/c={}/{}/{}/{} forbidden={}）",
                            a.source, a.name, a.base,
                            a.size, a.symbolic_size_bounds, a.kind, a.readable, a.writable, a.executable, a.cacheable, a.forbidden,
                            b.size, b.symbolic_size_bounds, b.kind, b.readable, b.writable, b.executable, b.cacheable, b.forbidden,
                        ));
                        i += 1;
                        j += 1;
                    } else if a < b {
                        diffs.push(format!(
                            "{left_label} 独有区域 {}:{}@{:#x}..{:#x} (kind={}, forbidden={})",
                            a.source,
                            a.name,
                            a.base,
                            a.base.saturating_add(a.size),
                            a.kind,
                            a.forbidden
                        ));
                        i += 1;
                    } else {
                        diffs.push(format!(
                            "{right_label} 独有区域 {}:{}@{:#x}..{:#x} (kind={}, forbidden={})",
                            b.source,
                            b.name,
                            b.base,
                            b.base.saturating_add(b.size),
                            b.kind,
                            b.forbidden
                        ));
                        j += 1;
                    }
                }
                for a in &l.regions[i..] {
                    diffs.push(format!(
                        "{left_label} 独有区域 {}:{}@{:#x}..{:#x} (kind={}, forbidden={})",
                        a.source,
                        a.name,
                        a.base,
                        a.base.saturating_add(a.size),
                        a.kind,
                        a.forbidden
                    ));
                }
                for b in &r.regions[j..] {
                    diffs.push(format!(
                        "{right_label} 独有区域 {}:{}@{:#x}..{:#x} (kind={}, forbidden={})",
                        b.source,
                        b.name,
                        b.base,
                        b.base.saturating_add(b.size),
                        b.kind,
                        b.forbidden
                    ));
                }
                Some(diffs.join("；"))
            }
            (None, None) => None,
        }
    }
}

/// 从目标平台区域与引擎 `Memory` 区域统一导出规范化的 `ManifestMemoryLayout`。
pub fn build_manifest_memory_layout<B: BV>(
    target: &dyn Target<B>,
    memory: Option<&isla_lib::memory::Memory<B>>,
) -> Option<ManifestMemoryLayout> {
    use isla_lib::memory::Region;
    let mut regions = target.platform_memory_layout_regions();
    if let Some(mem) = memory {
        for (idx, region) in mem.regions().iter().enumerate() {
            let range = region.region_range();
            let size = range.end.saturating_sub(range.start);
            if size == 0 {
                continue;
            }
            let (kind, readable, writable, executable, cacheable, forbidden) = match region {
                Region::Concrete(..) => ("concrete", true, true, true, true, false),
                Region::Symbolic(..) => ("symbolic", true, true, true, true, false),
                Region::SymbolicCode(..) => ("read_only", true, false, true, true, false),
                Region::Excluded(..) => ("excluded", false, false, false, false, true),
                Region::Constrained(..) | Region::Custom(..) => continue,
            };
            regions.push(ManifestMemoryRegion {
                source: "memory".to_string(),
                name: format!("{kind}_{idx}"),
                base: range.start,
                size,
                symbolic_size_bounds: None,
                kind: kind.to_string(),
                readable,
                writable,
                executable,
                cacheable,
                forbidden,
            });
        }
    }
    ManifestMemoryLayout::normalized(regions)
}

/// 校验单个缓存的 `memory_layout` 与当前配置是否一致。
pub fn validate_manifest_memory_layout(
    clause: &str,
    cached: Option<&ManifestMemoryLayout>,
    current: Option<&ManifestMemoryLayout>,
) -> Result<(), String> {
    match (cached, current) {
        (None, None) => Ok(()),
        (Some(c), Some(cur)) if c == cur => Ok(()),
        (Some(c), Some(cur)) => {
            let detail = ManifestMemoryLayout::describe_diff(clause, Some(c), "当前配置", Some(cur))
                .expect("不等布局必须产生差异描述");
            Err(format!("缓存 {clause} 的 PMA/内存布局与当前配置不一致，请重新生成对应 DAG 缓存：{detail}"))
        }
        (None, Some(cur)) if cur.has_strict_constraints() => Err(format!(
            "缓存 {clause} 缺少 memory_layout 摘要，但当前配置声明了 forbidden/code 区域，PMA/内存布局与当前配置不一致，请重新生成对应 DAG 缓存"
        )),
        (Some(c), None) if c.has_strict_constraints() => Err(format!(
            "缓存 {clause} 声明了 forbidden/code 区域，但当前配置未声明 memory_layout，PMA/内存布局与当前配置不一致，请重新生成对应 DAG 缓存"
        )),
        _ => Ok(()),
    }
}

/// 校验多份并发加载缓存之间的 `memory_layout` 是否完全一致。
pub fn validate_multi_cache_memory_layouts(
    first_clause: &str,
    first: Option<&ManifestMemoryLayout>,
    other_clause: &str,
    other: Option<&ManifestMemoryLayout>,
) -> Result<(), String> {
    if let Some(detail) = ManifestMemoryLayout::describe_diff(first_clause, first, other_clause, other) {
        return Err(format!(
            "多子句缓存 {first_clause} 与 {other_clause} 的 PMA/内存布局不一致，请重新生成对应 DAG 缓存：{detail}"
        ));
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Manifest<B> {
    /// 旧缓存没有入口事件边界和异常过滤记录，仍可回放主指令。
    #[serde(default)]
    pub clause_coverage: Vec<super::resident::ClauseCoverage>,
    pub schema_version: u32,
    #[serde(default)]
    pub encoding_schema_version: u32,
    pub bit_width: u32,
    pub batch_id: String,
    pub source: SourceRecord,
    pub current_ir_review: String,
    pub completeness: String,
    pub errors: ExplorationSummary,
    pub clause: String,
    pub segments: Vec<DataFile>,
    pub paths: Vec<DataFile>,
    pub path_signatures: Vec<u64>,
    pub normal_paths: u64,
    pub model_exception_paths: u64,
    #[serde(default)]
    pub execution_error_paths: u64,
    pub pre_state: Vec<(Name, dto::value::Val<B>)>,
    pub model_bindings: Vec<(String, u32)>,
    pub names: NameEnvironment,
    #[serde(default)]
    pub memory_layout: Option<ManifestMemoryLayout>,
}

#[derive(Default, Serialize)]
pub struct Timing {
    pub manifest_seconds: f64,
    pub parse_seconds: f64,
    pub crosscheck_seconds: f64,
    pub rebuild_seconds: f64,
    pub validate_seconds: f64,
    pub capture_seconds: f64,
    pub write_seconds: f64,
    pub json_write_seconds: f64,
    pub bin_write_seconds: f64,
    pub json_bytes: u64,
    pub bin_bytes: u64,
    pub dag_seconds: f64,
    pub dag_replay_seconds: f64,
    pub facts_seconds: f64,
    pub facts_replay_seconds: f64,
    pub replay_seconds: f64,
    pub to_campaign_seconds: f64,
    pub paths: usize,
    pub segments: usize,
    pub unshared_segments: u64,
}
pub struct Loaded<B: BV> {
    /// 当前策略下保留的路径清单；manifest 继续保留缓存原始来源记录。
    pub path_signatures: Vec<u64>,
    pub paths: Vec<ResidentPath<B>>,
    pub facts: Vec<Facts>,
    pub manifest: Manifest<B>,
    pub timing: Timing,
}
impl<B: BV> Loaded<B> {
    pub(super) fn filter_model_exceptions(
        &mut self,
        names: &[String],
        shared: &SharedState<B>,
    ) -> super::solve_summary::SolveSummary {
        let mut summary = restored_summary(&self.manifest.errors);
        for path in &mut self.paths {
            path.coverage.filtered |= !names.is_empty();
        }
        assert_eq!(self.paths.len(), self.facts.len(), "缓存路径与分析结果数量不同");
        let mut facts = std::mem::take(&mut self.facts).into_iter();
        self.paths.retain(|path| {
            let fact = facts.next().expect("缓存路径缺少分析结果");
            if matches!(path.path.terminal, isla_lib::executor::samples::Terminal::SailException { .. })
                && isla_lib::executor::model_exception::filtered_exception(names, &path.path.result, &shared.symtab)
            {
                summary.model_exception_paths =
                    summary.model_exception_paths.checked_sub(1).expect("缓存异常终态计数不足");
                return false;
            }
            self.facts.push(fact);
            true
        });
        self.path_signatures = self.paths.iter().map(|path| path.signature).collect();
        summary
    }
}

fn check_envelope<T>(envelope: &Envelope<T>, file: &DataFile, batch: &str) {
    assert_eq!(file.batch_id, batch, "缓存 manifest 混用批次");
    assert_eq!(envelope.batch_id, batch, "缓存数据混用批次");
    assert_eq!(envelope.entries.len() as u64, file.entries, "缓存数据条目数不一致");
}
fn read_data<T: DeserializeOwned>(dir: &Path, files: &[DataFile], encoding: Encoding, batch: &str) -> Vec<T> {
    let candidates = files.iter().filter(|f| f.encoding == encoding).collect::<Vec<_>>();
    assert_eq!(candidates.len(), 1, "缓存必须有且仅有一个指定编码的数据文件");
    let entry = candidates[0];
    assert!(
        entry.file == format!("segments.{}", extension(encoding))
            || entry.file == format!("paths.{}", extension(encoding)),
        "缓存文件名无效"
    );
    let bytes = fs::read(dir.join(&entry.file)).expect("缓存数据文件缺失或不可读取");
    let envelope: Envelope<T> = match encoding {
        Encoding::Json => serde_json::from_slice(&bytes).expect("缓存 JSON 损坏"),
        Encoding::Bin => {
            use bincode::Options;
            bincode::DefaultOptions::new()
                .with_fixint_encoding()
                .reject_trailing_bytes()
                .deserialize(&bytes)
                .expect("缓存 bincode 损坏")
        }
    };
    check_envelope(&envelope, entry, batch);
    envelope.entries
}
fn extension(encoding: Encoding) -> &'static str {
    match encoding {
        Encoding::Json => "json",
        Encoding::Bin => "bin",
    }
}
#[test]
fn 活前导缓存要求完整来源和全部子句路径() {
    let source: SourceRecord = serde_json::from_value(json!({"command":[],"inputs":{
        "-A":{"path":"ir","sha256":"a"},"-C":{"path":"config","sha256":"b"}},
        "binary":{"path":"test","sha256":"c"}}))
    .unwrap();
    let mut inputs = json!({"--arch":{"sha256":"a"},"--config":{"sha256":"b"}});
    assert!(source_matches(&source, &inputs));
    inputs["--arch"]["sha256"] = json!("d");
    assert!(!source_matches(&source, &inputs));
    inputs["--arch"]["sha256"] = json!("a");
    inputs["--config"]["sha256"] = json!("e");
    assert!(!source_matches(&source, &inputs));
    assert!(!source_matches(&source, &json!({})));
    let coverage = super::resident::ClauseCoverage::complete(2);
    assert!(coverage.permits(2));
    assert!(!coverage.permits(1));
}

fn source_matches(source: &SourceRecord, current: &Value) -> bool {
    let normalize = |inputs: &Value| {
        let mut hashes = std::collections::BTreeMap::new();
        for (key, file) in inputs.as_object()? {
            let key = match key.as_str() {
                "-A" => "--arch",
                "-C" => "--config",
                other => other,
            };
            let hash = file["sha256"].as_str()?;
            if hash.is_empty() || hashes.insert(key.to_owned(), hash.to_owned()).is_some() {
                return None;
            }
        }
        (hashes.contains_key("--arch") && hashes.contains_key("--config")).then_some(hashes)
    };
    normalize(current).is_some_and(|hashes| normalize(&json!(source.inputs)) == Some(hashes))
}

pub fn current_source() -> Value {
    use sha2::{Digest, Sha256};
    let mut source = super::solve_summary::input_manifest();
    let executable = std::env::current_exe().expect("读取可执行文件路径失败");
    // Linux 上运行期间可能重新构建同名文件；始终读取本进程实际执行的 inode。
    #[cfg(target_os = "linux")]
    let image = Path::new("/proc/self/exe");
    #[cfg(not(target_os = "linux"))]
    let image = executable.as_path();
    let bytes = fs::read(image).expect("读取可执行文件失败");
    let mut digest = Sha256::new();
    digest.input(bytes);
    source["binary"] = json!({"path":executable,"sha256":format!("{:x}",digest.result())});
    source
}

/// 递归发现路径缓存目录，按确定性字典序收集叶子缓存并按规范路径去重。
///
/// 规则：
/// - 若某目录自身包含 `manifest.json`，视为叶子缓存目录，不再向下递归其子目录；
/// - 叶子目录必须同时具备当前编码对应的数据文件（`paths.<ext>` 与 `segments.<ext>`）；
/// - 否则按目录项名称字典序递归遍历子目录，借助规范路径集合防止符号链接环；
/// - 跨多个根参数按规范路径去重并保持首次发现顺序；
/// - 任一根参数下若未发现任何有效缓存，返回明确错误。
pub fn discover_cache_dirs(roots: &[PathBuf], encoding: Encoding) -> Result<Vec<PathBuf>, String> {
    use std::collections::HashSet;

    fn has_encoding_payload(dir: &Path, encoding: Encoding) -> bool {
        let ext = extension(encoding);
        dir.join(format!("paths.{ext}")).is_file() && dir.join(format!("segments.{ext}")).is_file()
    }

    #[allow(clippy::too_many_arguments)]
    fn visit_dir(
        dir: &Path,
        canonical_dir: PathBuf,
        encoding: Encoding,
        visited_dirs: &mut HashSet<PathBuf>,
        seen_caches: &mut HashSet<PathBuf>,
        results: &mut Vec<PathBuf>,
        found_in_root: &mut usize,
        mismatched_in_root: &mut usize,
    ) -> Result<(), String> {
        if dir.join("manifest.json").is_file() {
            if has_encoding_payload(dir, encoding) {
                *found_in_root += 1;
                if seen_caches.insert(canonical_dir) {
                    results.push(dir.to_path_buf());
                }
            } else {
                *mismatched_in_root += 1;
            }
            return Ok(());
        }

        let read_dir = fs::read_dir(dir).map_err(|e| format!("无法读取路径缓存目录 {}：{e}", dir.display()))?;
        let mut entries: Vec<fs::DirEntry> = Vec::new();
        for entry in read_dir {
            let entry = entry.map_err(|e| format!("读取路径缓存目录项失败 {}：{e}", dir.display()))?;
            entries.push(entry);
        }
        entries.sort_by_key(|entry| entry.file_name());

        for entry in entries {
            let path = entry.path();
            if !path.is_dir() {
                continue;
            }
            let Ok(canonical_child) = fs::canonicalize(&path) else {
                continue;
            };
            if !visited_dirs.insert(canonical_child.clone()) {
                continue;
            }
            visit_dir(
                &path,
                canonical_child,
                encoding,
                visited_dirs,
                seen_caches,
                results,
                found_in_root,
                mismatched_in_root,
            )?;
        }
        Ok(())
    }

    let mut seen_caches = HashSet::new();
    let mut results = Vec::new();
    let ext = extension(encoding);

    for root in roots {
        if !root.is_dir() {
            return Err(format!("路径缓存目录不存在或不是目录：{}", root.display()));
        }
        let canonical_root =
            fs::canonicalize(root).map_err(|e| format!("无法解析路径缓存目录 {}：{e}", root.display()))?;
        let mut visited_dirs = HashSet::new();
        visited_dirs.insert(canonical_root.clone());
        let mut found_in_root = 0usize;
        let mut mismatched_in_root = 0usize;
        visit_dir(
            root,
            canonical_root,
            encoding,
            &mut visited_dirs,
            &mut seen_caches,
            &mut results,
            &mut found_in_root,
            &mut mismatched_in_root,
        )?;
        if found_in_root == 0 {
            if mismatched_in_root > 0 {
                return Err(format!(
                    "路径缓存目录 {} 中未找到有效的 {} 编码缓存（发现 {} 个含 manifest.json 但缺少 paths.{ext}/segments.{ext} 的目录，请检查 --path-cache-encoding）",
                    root.display(),
                    ext,
                    mismatched_in_root,
                ));
            }
            return Err(format!("路径缓存目录 {} 中未找到任何有效的路径缓存（缺少 manifest.json）", root.display()));
        }
    }

    Ok(results)
}

fn read_manifest_clause(dir: &Path) -> Result<String, String> {
    #[derive(Deserialize)]
    struct ClauseOnly {
        clause: String,
    }

    let manifest_path = dir.join("manifest.json");
    let file =
        File::open(&manifest_path).map_err(|e| format!("无法打开路径缓存清单 {}：{e}", manifest_path.display()))?;
    let parsed: ClauseOnly = serde_json::from_reader(std::io::BufReader::new(file))
        .map_err(|e| format!("路径缓存清单 {} 缺少有效 clause 字段：{e}", manifest_path.display()))?;
    if parsed.clause.is_empty() {
        return Err(format!("路径缓存清单 {} 的 clause 字段为空", manifest_path.display()));
    }
    Ok(parsed.clause)
}

/// 从已发现的缓存目录列表中按确定性顺序提取去重后的 `clause` 列表。
pub fn discover_manifest_clauses(dirs: &[PathBuf]) -> Result<Vec<String>, String> {
    let mut clauses = std::collections::BTreeSet::new();
    for dir in dirs {
        clauses.insert(read_manifest_clause(dir)?);
    }
    Ok(clauses.into_iter().collect())
}

/// 按显式请求的 `clause` 集合筛选已发现的缓存目录，保留原确定性顺序。
/// 若有任一请求 `clause` 未出现在缓存集合中，返回明确错误。
pub fn filter_cache_dirs_by_clauses(
    dirs: &[PathBuf],
    requested_clauses: &std::collections::HashSet<String>,
) -> Result<Vec<PathBuf>, String> {
    let mut seen_clauses = std::collections::BTreeSet::new();
    let mut matched = Vec::new();
    for dir in dirs {
        let clause = read_manifest_clause(dir)?;
        seen_clauses.insert(clause.clone());
        if requested_clauses.contains(&clause) {
            matched.push(dir.clone());
        }
    }
    let mut missing: Vec<&str> = requested_clauses
        .iter()
        .filter(|requested| !seen_clauses.contains(requested.as_str()))
        .map(String::as_str)
        .collect();
    missing.sort_unstable();
    if !missing.is_empty() {
        return Err(format!("请求的 clause {:?} 未出现在已发现的路径缓存集合 {:?} 中", missing, seen_clauses));
    }
    Ok(matched)
}

pub fn load<B: BV>(
    dir: &Path,
    encoding: Encoding,
    crosscheck: bool,
    shared: &SharedState<B>,
    clause: &str,
    stages: &Stages,
) -> Loaded<B> {
    load_inner(dir, encoding, crosscheck, Some((shared, Some(clause))), stages, false, read_manifest(dir))
}

/// 读取路径缓存目录的 `manifest.json` 声明的位宽（64 或 129），供离线命令按位宽分派（对齐 `dag_export.rs:12-15`）。
pub fn peek_cache_bit_width(dir: &Path) -> Result<u64, String> {
    let manifest_path = dir.join("manifest.json");
    let text = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("读取缓存清单 {} 失败：{e}", manifest_path.display()))?;
    let val: Value =
        serde_json::from_str(&text).map_err(|e| format!("解析缓存清单 {} 失败：{e}", manifest_path.display()))?;
    val["bit_width"].as_u64().ok_or_else(|| format!("缓存清单 {} 缺少有效的 bit_width 字段", manifest_path.display()))
}

/// 离线零 Z3 加载全部缓存目录的路径与符号表，校验多缓存跨目录一致性，并把只读引用交给回调（专供 `replay-dag-cov` 使用，绝不初始化 Z3）。
pub fn with_offline_replay_cache<B: BV, R>(
    dirs: &[PathBuf],
    encoding: Encoding,
    crosscheck: bool,
    stages: &Stages,
    f: impl FnOnce(&[ResidentPath<B>], &SharedState<'_, B>, Option<u32>, bool) -> Result<R, String>,
) -> Result<R, String> {
    if dirs.is_empty() {
        return Err("路径缓存目录为空，无法执行 replay-dag-cov".into());
    }
    let mut resident_paths = Vec::new();
    let mut first_manifest: Option<Manifest<B>> = None;
    let mut first_names_json: Option<String> = None;
    let mut first_pre_state_json: Option<String> = None;
    let mut layouts: Vec<(String, Option<ManifestMemoryLayout>)> = Vec::with_capacity(dirs.len());
    let mut detected_xlen: Option<(u32, String)> = None;
    let mut first_model_bindings: Option<(String, String)> = None;

    fn infer_pc_sym_width(
        root: isla_lib::smt::Sym,
        decl_widths: &std::collections::HashMap<isla_lib::smt::Sym, u32>,
        array_val_widths: &std::collections::HashMap<isla_lib::smt::Sym, u32>,
        defs: &std::collections::HashMap<isla_lib::smt::Sym, isla_lib::smt::smtlib::Exp<isla_lib::smt::Sym>>,
    ) -> Option<u32> {
        use isla_lib::smt::smtlib::Exp;
        enum Frame<'a> {
            Enter(&'a Exp<isla_lib::smt::Sym>),
            AddExt(u32),
            ConcatSecond(&'a Exp<isla_lib::smt::Sym>),
            ConcatFinish,
            FallbackSecond(&'a Exp<isla_lib::smt::Sym>),
            LeaveSym(isla_lib::smt::Sym),
        }
        let root_exp = Exp::Var(root);
        let mut stack = vec![Frame::Enter(&root_exp)];
        let mut results: Vec<Option<u32>> = Vec::new();
        let mut visiting = std::collections::HashSet::new();
        let mut memo: std::collections::HashMap<isla_lib::smt::Sym, Option<u32>> = std::collections::HashMap::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(e) => match e {
                    Exp::Bits64(bv) => results.push(Some(bv.len())),
                    Exp::Bits(bits) => results.push(u32::try_from(bits.len()).ok()),
                    Exp::Extract(hi, lo, _) => results.push(hi.checked_sub(*lo).and_then(|d| d.checked_add(1))),
                    Exp::ZeroExtend(ext, inner) | Exp::SignExtend(ext, inner) => {
                        stack.push(Frame::AddExt(*ext));
                        stack.push(Frame::Enter(inner));
                    }
                    Exp::Concat(a, b) => {
                        stack.push(Frame::ConcatSecond(b));
                        stack.push(Frame::Enter(a));
                    }
                    Exp::Bvnot(a) | Exp::Bvneg(a) => stack.push(Frame::Enter(a)),
                    Exp::Bvand(a, b)
                    | Exp::Bvor(a, b)
                    | Exp::Bvxor(a, b)
                    | Exp::Bvnand(a, b)
                    | Exp::Bvnor(a, b)
                    | Exp::Bvxnor(a, b)
                    | Exp::Bvadd(a, b)
                    | Exp::Bvsub(a, b)
                    | Exp::Bvmul(a, b)
                    | Exp::Bvudiv(a, b)
                    | Exp::Bvsdiv(a, b)
                    | Exp::Bvurem(a, b)
                    | Exp::Bvsrem(a, b)
                    | Exp::Bvsmod(a, b)
                    | Exp::Bvshl(a, b)
                    | Exp::Bvlshr(a, b)
                    | Exp::Bvashr(a, b)
                    | Exp::Ite(_, a, b) => {
                        stack.push(Frame::FallbackSecond(b));
                        stack.push(Frame::Enter(a));
                    }
                    Exp::Select(arr, _) => {
                        let mut cur = arr.as_ref();
                        let mut seen_arr = std::collections::HashSet::new();
                        let mut found = None;
                        loop {
                            match cur {
                                Exp::Store(prev, _, _) => cur = prev,
                                Exp::Var(s) => {
                                    if !seen_arr.insert(*s) {
                                        break;
                                    }
                                    if let Some(def) = defs.get(s) {
                                        cur = def;
                                    } else {
                                        found = array_val_widths.get(s).copied();
                                        break;
                                    }
                                }
                                _ => break,
                            }
                        }
                        results.push(found);
                    }
                    Exp::Var(s) => {
                        if let Some(&w) = decl_widths.get(s) {
                            results.push(Some(w));
                        } else if let Some(&cached) = memo.get(s) {
                            results.push(cached);
                        } else if !visiting.insert(*s) {
                            results.push(None);
                        } else if let Some(def) = defs.get(s) {
                            stack.push(Frame::LeaveSym(*s));
                            stack.push(Frame::Enter(def));
                        } else {
                            visiting.remove(s);
                            results.push(None);
                        }
                    }
                    _ => results.push(None),
                },
                Frame::AddExt(ext) => {
                    let w = results.pop().flatten().and_then(|v| v.checked_add(ext));
                    results.push(w);
                }
                Frame::ConcatSecond(b) => {
                    if results.last().copied().flatten().is_none() {
                        // 首段未知则整体未知
                    } else {
                        stack.push(Frame::ConcatFinish);
                        stack.push(Frame::Enter(b));
                    }
                }
                Frame::ConcatFinish => {
                    let wb = results.pop().flatten();
                    let wa = results.pop().flatten();
                    results.push(wa.and_then(|a| wb.and_then(|b| a.checked_add(b))));
                }
                Frame::FallbackSecond(b) => {
                    if results.last().copied().flatten().is_none() {
                        results.pop();
                        stack.push(Frame::Enter(b));
                    }
                }
                Frame::LeaveSym(s) => {
                    visiting.remove(&s);
                    let w = results.last().copied().flatten();
                    memo.insert(s, w);
                }
            }
        }
        results.pop().flatten()
    }

    for dir in dirs {
        let raw = read_manifest(dir);
        let loaded = load_inner::<B>(dir, encoding, crosscheck, None, stages, false, raw);
        let dir_label = dir.display().to_string();
        let mut cache_xlen: Option<u32> = None;
        let cache_shared = loaded.manifest.names.restore::<B>();
        let mut manifest_pc_vals: Vec<isla_lib::ir::Val<B>> = Vec::new();
        for (name_id, val) in &loaded.manifest.pre_state {
            let decoded = isla_lib::zencode::decode(cache_shared.symtab.to_str(*name_id));
            if decoded == "PC" || decoded == "pc" {
                manifest_pc_vals.push(val.clone().into());
            }
        }
        fn collect_pc_val_widths<B: BV>(
            root_val: &isla_lib::ir::Val<B>,
            decl_widths: &std::collections::HashMap<isla_lib::smt::Sym, u32>,
            array_val_widths: &std::collections::HashMap<isla_lib::smt::Sym, u32>,
            defs: &std::collections::HashMap<isla_lib::smt::Sym, isla_lib::smt::smtlib::Exp<isla_lib::smt::Sym>>,
        ) -> Result<Vec<u32>, ()> {
            let mut out = Vec::new();
            let mut stack = vec![root_val];
            while let Some(v) = stack.pop() {
                match v {
                    isla_lib::ir::Val::Poison => {}
                    isla_lib::ir::Val::Struct(fields) if fields.len() == 1 => {
                        if let Some(inner) = fields.values().next() {
                            stack.push(inner);
                        }
                    }
                    isla_lib::ir::Val::Bits(bv) => out.push(bv.len()),
                    isla_lib::ir::Val::Symbolic(sym) => {
                        match infer_pc_sym_width(*sym, decl_widths, array_val_widths, defs) {
                            Some(w) => out.push(w),
                            None => return Err(()),
                        }
                    }
                    isla_lib::ir::Val::MixedBits(segments) => {
                        let mut total = 0u32;
                        for seg in segments {
                            let seg_w = match seg {
                                isla_lib::ir::BitsSegment::Concrete(bv) => bv.len(),
                                isla_lib::ir::BitsSegment::Symbolic(sym) => {
                                    infer_pc_sym_width(*sym, decl_widths, array_val_widths, defs).ok_or(())?
                                }
                            };
                            total = total.checked_add(seg_w).ok_or(())?;
                        }
                        if total == 0 {
                            return Err(());
                        }
                        out.push(total);
                    }
                    isla_lib::ir::Val::Guarded(_, branches) => {
                        stack.push(&branches.0);
                        stack.push(&branches.1);
                    }
                    _ => return Err(()),
                }
            }
            Ok(out)
        }

        for p in &loaded.paths {
            let mut record_pc_width = |w: u32| -> Result<(), String> {
                if let Some(prev_cache_w) = cache_xlen {
                    if prev_cache_w != w {
                        return Err(format!(
                            "多缓存 PC/XLEN 位宽不一致：{dir_label} 内部同时包含 {prev_cache_w} 位与 {w} 位 PC"
                        ));
                    }
                } else {
                    cache_xlen = Some(w);
                }
                if let Some((prev_w, prev_src)) = &detected_xlen {
                    if *prev_w != w {
                        return Err(format!(
                            "多缓存 PC/XLEN 位宽不一致：{dir_label} 含 {w} 位 PC，而 {prev_src} 含 {prev_w} 位 PC"
                        ));
                    }
                } else {
                    detected_xlen = Some((w, dir_label.clone()));
                }
                Ok(())
            };
            let mut sym_env: Option<(
                std::collections::HashMap<isla_lib::smt::Sym, u32>,
                std::collections::HashMap<isla_lib::smt::Sym, u32>,
                std::collections::HashMap<isla_lib::smt::Sym, isla_lib::smt::smtlib::Exp<isla_lib::smt::Sym>>,
            )> = None;
            for val in ["PC", "pc"].into_iter().filter_map(|k| p.path.pre.get(k)).chain(manifest_pc_vals.iter()) {
                let (widths, array_val_widths, defs) = sym_env.get_or_insert_with(|| {
                    let mut widths = std::collections::HashMap::new();
                    let mut array_val_widths = std::collections::HashMap::new();
                    let mut defs = std::collections::HashMap::new();
                    if let Some(trace) = p.checkpoint.trace() {
                        for event in trace.to_vec().into_iter().rev() {
                            if let isla_lib::smt::Event::Smt(def, ..) = event {
                                match def {
                                    isla_lib::smt::smtlib::Def::DeclareConst(
                                        s,
                                        isla_lib::smt::smtlib::Ty::BitVec(w),
                                    ) => {
                                        widths.insert(*s, *w);
                                    }
                                    isla_lib::smt::smtlib::Def::DeclareConst(
                                        s,
                                        isla_lib::smt::smtlib::Ty::Array(_, val_ty),
                                    ) => {
                                        if let isla_lib::smt::smtlib::Ty::BitVec(w) = val_ty.as_ref() {
                                            array_val_widths.insert(*s, *w);
                                        }
                                    }
                                    isla_lib::smt::smtlib::Def::DefineConst(s, exp) => {
                                        defs.insert(*s, exp.clone());
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    (widths, array_val_widths, defs)
                });
                match collect_pc_val_widths(val, widths, array_val_widths, defs) {
                    Ok(ws) => {
                        for w in ws {
                            if w == 32 || w == 64 {
                                record_pc_width(w)?;
                            } else if dirs.len() > 1 {
                                return Err(format!("多缓存 PC/XLEN 位宽非法：{dir_label} 含非 32/64 位 PC（{w} 位）"));
                            }
                        }
                    }
                    Err(()) if dirs.len() > 1 => {
                        return Err(format!("多缓存 PC/XLEN 校验失败：{dir_label} 含无法静态确定位宽的 PC 前态"));
                    }
                    Err(()) => {}
                }
            }
        }
        // 先独立核验 manifest.pre_state 中不依赖符号声明的复合具体 PC（含单字段结构体、MixedBits、Guarded），
        // 确保零路径缓存与非空路径缓存对清单 PC 位宽证据的处理完全一致。
        let empty_widths = std::collections::HashMap::new();
        let empty_array_widths = std::collections::HashMap::new();
        let empty_defs = std::collections::HashMap::new();
        for val in &manifest_pc_vals {
            if let Ok(ws) = collect_pc_val_widths(val, &empty_widths, &empty_array_widths, &empty_defs) {
                for w in ws {
                    if w == 32 || w == 64 {
                        if let Some(prev_cache_w) = cache_xlen {
                            if prev_cache_w != w {
                                return Err(format!(
                                    "多缓存 PC/XLEN 位宽不一致：{dir_label} 内部同时包含 {prev_cache_w} 位与 {w} 位 PC"
                                ));
                            }
                        } else {
                            cache_xlen = Some(w);
                        }
                        if let Some((prev_w, prev_src)) = &detected_xlen {
                            if *prev_w != w {
                                return Err(format!(
                                    "多缓存 PC/XLEN 位宽不一致：{dir_label} 清单 pre_state 含 {w} 位 PC，而 {prev_src} 含 {prev_w} 位 PC"
                                ));
                            }
                        } else {
                            detected_xlen = Some((w, dir_label.clone()));
                        }
                    } else if dirs.len() > 1 {
                        return Err(format!(
                            "多缓存 PC/XLEN 位宽非法：{dir_label} 清单 pre_state 含非 32/64 位 PC（{w} 位）"
                        ));
                    }
                }
            }
        }
        if dirs.len() > 1 && cache_xlen.is_none() {
            return Err(format!("多缓存 PC/XLEN 校验失败：{dir_label} 缺少可静态证明的 32/64 位 PC 前态证据"));
        }
        if !loaded.paths.is_empty() {
            let model_bindings_json = serde_json::to_string(&loaded.manifest.model_bindings)
                .map_err(|e| format!("序列化缓存 {} 的模型绑定失败：{e}", dir.display()))?;
            if let Some((prev_dir, prev_json)) = &first_model_bindings {
                if *prev_json != model_bindings_json {
                    return Err(format!("多缓存模型绑定（model_bindings）不一致：{dir_label} 与 {prev_dir} 不匹配"));
                }
            } else {
                first_model_bindings = Some((dir_label.clone(), model_bindings_json));
            }
        }
        let names_json = serde_json::to_string(&loaded.manifest.names)
            .map_err(|e| format!("序列化缓存 {} 的符号环境失败：{e}", dir.display()))?;
        let pre_state_json = serde_json::to_string(&loaded.manifest.pre_state)
            .map_err(|e| format!("序列化缓存 {} 的前态环境失败：{e}", dir.display()))?;
        layouts.push((dir_label, loaded.manifest.memory_layout.clone()));

        if let Some(first) = &first_manifest {
            if loaded.manifest.bit_width != first.bit_width {
                return Err(format!(
                    "多缓存位宽不一致：{} 为 {}，首个缓存为 {}",
                    dir.display(),
                    loaded.manifest.bit_width,
                    first.bit_width
                ));
            }
            if first_names_json.as_deref() != Some(names_json.as_str()) {
                return Err(format!("多缓存符号/枚举环境不一致：{} 与首个缓存不匹配", dir.display()));
            }
            if first_pre_state_json.as_deref() != Some(pre_state_json.as_str()) {
                return Err(format!("多缓存前态环境不一致：{} 与首个缓存不匹配", dir.display()));
            }
        } else {
            first_manifest = Some(loaded.manifest);
            first_names_json = Some(names_json);
            first_pre_state_json = Some(pre_state_json);
        }
        resident_paths.extend(loaded.paths);
    }

    if layouts.len() > 1 {
        let (first_label, first_layout) = &layouts[0];
        for (other_label, other_layout) in &layouts[1..] {
            validate_multi_cache_memory_layouts(
                first_label.as_str(),
                first_layout.as_ref(),
                other_label.as_str(),
                other_layout.as_ref(),
            )?;
        }
    }

    let manifest = first_manifest.expect("非空缓存目录列表必须加载到至少一个清单");
    let pc_tracking_verified = manifest.names.has_verified_untraced_registers();
    let shared = manifest.names.restore::<B>();
    for (name_id, val) in &manifest.pre_state {
        let decoded = isla_lib::zencode::decode(shared.symtab.to_str(*name_id));
        if decoded == "PC" || decoded == "pc" {
            let ir_val: isla_lib::ir::Val<B> = val.clone().into();
            if let isla_lib::ir::Val::Bits(bv) = ir_val {
                if bv.len() == 32 || bv.len() == 64 {
                    if let Some((prev_w, prev_src)) = &detected_xlen {
                        if *prev_w != bv.len() {
                            return Err(format!(
                                "多缓存 PC/XLEN 位宽不一致：清单 pre_state 含 {} 位 PC，而 {prev_src} 含 {prev_w} 位 PC",
                                bv.len()
                            ));
                        }
                    } else {
                        detected_xlen = Some((bv.len(), "manifest.pre_state".to_owned()));
                    }
                }
            }
        }
    }
    let detected_xlen = detected_xlen.map(|(w, _)| w);
    f(&resident_paths, &shared, detected_xlen, pc_tracking_verified)
}

/// 按缓存清单自身的 `clause` 字段加载已认证缓存（用于多子句合并 fuzz）。
pub fn load_with_manifest_clause<B: BV>(
    dir: &Path,
    encoding: Encoding,
    crosscheck: bool,
    shared: &SharedState<B>,
    stages: &Stages,
) -> Loaded<B> {
    load_inner(dir, encoding, crosscheck, Some((shared, None)), stages, false, read_manifest(dir))
}

/// 候选缓存只能送入真正重新求解的 judge；导样本和 fuzz 继续使用 load。
pub fn load_for_judge<B: BV>(
    dir: &Path,
    encoding: Encoding,
    crosscheck: bool,
    shared: &SharedState<B>,
    clause: &str,
    stages: &Stages,
) -> Loaded<B> {
    load_inner(dir, encoding, crosscheck, Some((shared, Some(clause))), stages, true, read_manifest(dir))
}

fn read_manifest(dir: &Path) -> (Instant, Value) {
    use serde::de::{Error, MapAccess, Visitor};

    struct ManifestVisitor;
    impl<'de> Visitor<'de> for ManifestVisitor {
        type Value = Value;

        fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
            formatter.write_str("路径缓存清单对象")
        }

        fn visit_map<M: MapAccess<'de>>(self, mut entries: M) -> Result<Value, M::Error> {
            let mut manifest = serde_json::Map::new();
            while let Some((key, value)) = entries.next_entry::<String, Value>()? {
                if key == "model_bindings" && manifest.contains_key(&key) {
                    return Err(M::Error::duplicate_field("model_bindings"));
                }
                manifest.insert(key, value);
            }
            Ok(Value::Object(manifest))
        }
    }

    let started = Instant::now();
    let file = File::open(dir.join("manifest.json")).expect("缓存 manifest 缺失，目录尚未发布");
    let mut deserializer = serde_json::Deserializer::from_reader(std::io::BufReader::new(file));
    let raw = serde::Deserializer::deserialize_map(&mut deserializer, ManifestVisitor).expect("缓存 manifest 损坏");
    deserializer.end().expect("缓存 manifest 损坏");
    (started, raw)
}

fn load_inner<B: BV>(
    dir: &Path,
    encoding: Encoding,
    crosscheck: bool,
    current: Option<(&SharedState<B>, Option<&str>)>,
    stages: &Stages,
    allow_uncertified: bool,
    (started, mut raw): (Instant, Value),
) -> Loaded<B> {
    match raw["schema_version"].as_u64() {
        Some(version) if version == u64::from(CACHE_SCHEMA_VERSION) || version == 11 => (),
        Some(10) => {
            let manifest = raw.as_object_mut().expect("缓存清单应为对象");
            let bindings = super::target::riscv::legacy_cache_bindings(manifest);
            assert!(manifest.insert("model_bindings".into(), json!(bindings)).is_none(), "旧缓存重复声明绑定");
        }
        _ => assert_eq!(raw["schema_version"], json!(CACHE_SCHEMA_VERSION), "缓存 schema 不兼容，请重新生成缓存"),
    }
    assert!(
        raw["valid"] != json!(false) && raw["errors"]["valid"] != json!(false),
        "路径缓存结果作废，拒绝用于 judge、--check-samples 或 fuzz：{}",
        raw["invalid_reasons"]
    );
    if !allow_uncertified {
        assert_ne!(raw["certification"], json!("uncertified"), "未认证候选缓存必须先离线检查，不能直接用于样例或fuzz");
    }
    let manifest: Manifest<B> = serde_json::from_value(raw).expect("缓存 manifest 字段损坏");
    if !allow_uncertified {
        assert!(!manifest.errors.uncertified, "未认证候选摘要不能作为已检查缓存读入");
    }
    assert_eq!(manifest.bit_width, B::MAX_WIDTH, "缓存位宽不兼容");
    assert_eq!(manifest.current_ir_review, "未做当前 IR 复核", "缓存 IR 复核标注无效");
    let summary = restored_summary(&manifest.errors);
    assert_eq!(manifest.errors.status, summary.status(), "缓存摘要状态不一致");
    if summary.status() == "not-applicable" {
        assert!(manifest.path_signatures.is_empty(), "空编码域的缓存不得包含路径");
    }
    assert_eq!(manifest.completeness, manifest.errors.completeness(), "缓存完整性与摘要不一致");
    if let Some((shared, clause)) = current {
        if let Some(expected) = clause {
            assert_eq!(manifest.clause, expected, "缓存 clause 不一致");
        } else {
            assert!(!manifest.clause.is_empty(), "缓存 clause 不能为空");
        }
        manifest.names.validate(&shared.symtab, &shared.type_info);
    }
    for entry in manifest.segments.iter().chain(&manifest.paths) {
        assert_eq!(entry.batch_id, manifest.batch_id, "缓存 manifest 混用批次");
        assert!(dir.join(&entry.file).is_file(), "缓存 manifest 声明的数据文件缺失");
    }
    let manifest_seconds = started.elapsed().as_secs_f64();
    stages.record("cache_manifest", manifest_seconds, json!({}));
    let parsing = Instant::now();
    let read_segments = |encoding| -> Vec<LinkedSegment<B>> {
        if manifest.schema_version == CACHE_SCHEMA_VERSION {
            read_data(dir, &manifest.segments, encoding, &manifest.batch_id)
        } else {
            read_data::<LegacyLinkedSegment<B>>(dir, &manifest.segments, encoding, &manifest.batch_id)
                .into_iter()
                .map(Into::into)
                .collect()
        }
    };
    let segments = read_segments(encoding);
    let read_paths = |encoding| -> Vec<CachedPath<B>> {
        match manifest.encoding_schema_version {
            0 => read_data::<CachedPath<B, LegacyPathData<B>>>(dir, &manifest.paths, encoding, &manifest.batch_id)
                .into_iter()
                .map(Into::into)
                .collect(),
            1 | ENCODING_SCHEMA_VERSION => read_data(dir, &manifest.paths, encoding, &manifest.batch_id),
            version => panic!("缓存编码格式版本 {version} 不兼容，请重新生成缓存"),
        }
    };
    let paths = read_paths(encoding);
    let exception_count = paths
        .iter()
        .filter(|path| matches!(path.path.terminal, isla_lib::executor::samples::Terminal::SailException { .. }))
        .count() as u64;
    assert_eq!(manifest.model_exception_paths, exception_count, "缓存异常终态计数不一致");
    let error_count = paths
        .iter()
        .filter(|path| matches!(path.path.terminal, isla_lib::executor::samples::Terminal::ExecutionError { .. }))
        .count() as u64;
    assert_eq!(manifest.execution_error_paths, error_count, "缓存执行错误叶子计数不一致");
    assert_eq!(manifest.normal_paths, paths.len() as u64 - exception_count - error_count, "缓存正常终态计数不一致");
    assert_eq!(manifest.errors.model_exception_paths, exception_count, "缓存摘要异常终态计数不一致");
    let parse_seconds = parsing.elapsed().as_secs_f64();
    stages.record(
        &format!("cache_read_{}", extension(encoding)),
        parse_seconds,
        json!({"primary":true,"paths":paths.len(),"segments":segments.len()}),
    );
    let checking = Instant::now();
    if crosscheck {
        let other = match encoding {
            Encoding::Json => Encoding::Bin,
            Encoding::Bin => Encoding::Json,
        };
        let other_segments = read_segments(other);
        let other_paths = read_paths(other);
        stages.record(
            &format!("cache_read_{}", extension(other)),
            checking.elapsed().as_secs_f64(),
            json!({"primary":false,"paths":paths.len(),"segments":segments.len()}),
        );
        assert_eq!(segments, other_segments, "缓存两种编码的分段不同");
        assert_eq!(paths, other_paths, "缓存两种编码的路径不同");
        stages.record("cache_crosscheck", checking.elapsed().as_secs_f64(), json!({"equal":true}));
    }
    for entry in &manifest.segments {
        assert_eq!(entry.entries, segments.len() as u64, "缓存分段条目数不一致");
        assert_eq!(entry.file, format!("segments.{}", extension(entry.encoding)), "缓存分段文件名无效");
    }
    for entry in &manifest.paths {
        assert_eq!(entry.entries, paths.len() as u64, "缓存路径条目数不一致");
        assert_eq!(entry.file, format!("paths.{}", extension(entry.encoding)), "缓存路径文件名无效");
    }
    let mut timing = Timing {
        manifest_seconds,
        parse_seconds,
        crosscheck_seconds: if crosscheck { checking.elapsed().as_secs_f64() } else { 0.0 },
        paths: paths.len(),
        segments: segments.len(),
        unshared_segments: paths.iter().map(|p| p.checkpoint.num).sum(),
        ..Default::default()
    };
    assert_eq!(
        manifest.path_signatures,
        paths.iter().map(|p| p.signature).collect::<Vec<_>>(),
        "缓存 manifest 路径清单不同"
    );
    let started = Instant::now();
    PathValidator::validate_read(&manifest.names, &manifest.pre_state, &manifest.model_bindings, &segments, &paths);
    timing.validate_seconds = started.elapsed().as_secs_f64();
    stages.record("cache_validate", timing.validate_seconds, json!({"paths":paths.len(),"segments":segments.len()}));
    let started = Instant::now();
    let reader = TraceReader::from_linked(&segments);
    let mut facts = Vec::new();
    let current_inputs = super::solve_summary::input_manifest();
    let source_matches = source_matches(&manifest.source, &current_inputs["inputs"]);
    let restored_paths: Vec<ResidentPath<B>> = paths
        .iter()
        .enumerate()
        .map(|(index, p)| {
            facts.push(p.facts.clone());
            let mut coverage = manifest.clause_coverage.get(index).copied().unwrap_or_default();
            coverage.source_matches &= source_matches;
            coverage.complete &= manifest.clause_coverage.len() == paths.len()
                && manifest.completeness == "complete"
                && manifest.errors.status == "finished"
                && manifest.errors.stop_reason.is_none()
                && !manifest.errors.uncertified
                && manifest.errors.assertion_filtered_paths == 0
                && manifest.errors.sampled_paths == 0
                && manifest.errors.pending_batches == 0
                && manifest.errors.omitted_cases == 0
                && manifest.errors.execution_timeouts == 0
                && manifest.errors.smt_timeouts == 0
                && manifest.errors.model_query_timeouts == 0
                && manifest.schema_version == CACHE_SCHEMA_VERSION
                && manifest.encoding_schema_version == ENCODING_SCHEMA_VERSION;
            ResidentPath {
                coverage,
                clause_id: manifest.clause.clone(),
                signature: p.signature,
                pure_definitions: p.pure_definitions.clone(),
                checkpoint: reader.restore(&p.checkpoint),
                path: p.path.clone().into(),
                records: p.records.iter().cloned().map(Into::into).collect::<Vec<_>>().into(),
            }
        })
        .collect();
    let mut roundtrip = TracePlan::default();
    for ((expected, restored), fact) in paths.iter().zip(&restored_paths).zip(&facts) {
        let actual = capture_path(restored, roundtrip.capture(&restored.checkpoint), fact.clone());
        assert_eq!(*expected, actual, "缓存重建后的路径 DTO 不同");
    }
    let rebuilt = roundtrip.segments();
    assert_eq!(segments.len(), rebuilt.len(), "缓存重建后的段数不同");
    for (expected, actual) in segments.iter().zip(rebuilt) {
        assert_eq!(*expected, actual, "缓存重建后的分段 DTO 不同");
    }
    if manifest.encoding_schema_version == 1 {
        // 旧快档证明没有考虑条件写回。由普通认证重查这些路径的后态。
        for (path, fact) in restored_paths.iter().zip(&mut facts) {
            if path
                .path
                .register_write_guards
                .values()
                .any(|guard| !matches!(guard, isla_lib::smt::smtlib::Exp::Bool(_)))
            {
                fact.post_unique = false;
            }
        }
    }
    timing.rebuild_seconds = started.elapsed().as_secs_f64();
    stages.record(
        "dto_rebuild",
        timing.rebuild_seconds,
        json!({"dto_equal":true,"paths":paths.len(),"segments":segments.len()}),
    );
    Loaded { path_signatures: manifest.path_signatures.clone(), paths: restored_paths, facts, manifest, timing }
}

pub fn restore_target<B: BV>(manifest: &Manifest<B>, target: &mut dyn Target<B>) {
    assert_eq!(target.pre_state().len(), 0, "缓存读入前 Target 前态必须为空");
    assert!(target.model_bindings().is_empty(), "缓存读入前模型绑定必须为空");
    for (name, value) in &manifest.pre_state {
        assert!(target.pre_state_mut().insert(*name, value.clone().into()).is_none(), "缓存前态重复");
    }
    if manifest.path_signatures.is_empty() {
        assert!(manifest.model_bindings.is_empty(), "零路径缓存没有模型绑定的声明作用域");
        return;
    }
    let bindings =
        manifest.model_bindings.iter().map(|(key, sym)| (key.clone(), Sym::from_u32(*sym))).collect::<Vec<_>>();
    target.restore_model_bindings(&bindings).expect("缓存模型绑定与当前 target 配置不匹配");
}

/// 为一条活跃访存事件构造 `commit => memory_layout_ok` SMT 约束：
/// - 若 `allowed_ram_ranges` 非空，要求 `[addr, addr + count)` 完整落入其中任一段且无回绕；
/// - 禁止与任意 `excluded_ranges` 重叠；
/// - 当 `is_write == true` 时，禁止与任意 `read_only_ranges` 重叠。
pub fn memory_layout_assertions(
    addr_exp: &isla_lib::smt::smtlib::Exp<Sym>,
    commit: &isla_lib::smt::smtlib::Exp<Sym>,
    count: u32,
    is_write: bool,
    layout: &crate::isarch::isa::MemoryLayoutConstraint,
) -> isla_lib::smt::smtlib::Exp<Sym> {
    use isla_lib::{bitvector::b64::B64, smt::smtlib::Exp};
    if count == 0 {
        return Exp::Bool(true);
    }
    let end_addr = Exp::Bvadd(Box::new(addr_exp.clone()), Box::new(Exp::Bits64(B64::new(u64::from(count), 64))));
    let no_wrap = Exp::Bvuge(Box::new(end_addr.clone()), Box::new(addr_exp.clone()));
    let not_overlaps = |range_start: u64, range_end: u64| {
        let hits = Exp::And(
            Box::new(Exp::Bvult(Box::new(addr_exp.clone()), Box::new(Exp::Bits64(B64::new(range_end, 64))))),
            Box::new(Exp::Bvugt(Box::new(end_addr.clone()), Box::new(Exp::Bits64(B64::new(range_start, 64))))),
        );
        Exp::Not(Box::new(hits))
    };

    let mut conjuncts: Vec<Exp<Sym>> = Vec::new();
    let ram_ranges: Vec<(u64, u64)> =
        layout.allowed_ram_ranges.iter().copied().filter(|&(base, end)| base < end).collect();
    let ro_ranges: Vec<(u64, u64)> =
        layout.read_only_ranges.iter().copied().filter(|&(base, end)| base < end).collect();
    if !ram_ranges.is_empty() {
        let allowed_ranges: Vec<(u64, u64)> =
            if is_write { ram_ranges } else { ram_ranges.into_iter().chain(ro_ranges.iter().copied()).collect() };
        let in_allowed_union = allowed_ranges
            .into_iter()
            .map(|(base, end)| {
                Exp::And(
                    Box::new(Exp::Bvuge(Box::new(addr_exp.clone()), Box::new(Exp::Bits64(B64::new(base, 64))))),
                    Box::new(Exp::Bvule(Box::new(end_addr.clone()), Box::new(Exp::Bits64(B64::new(end, 64))))),
                )
            })
            .reduce(|acc, item| Exp::Or(Box::new(acc), Box::new(item)))
            .unwrap();
        conjuncts.push(in_allowed_union);
        conjuncts.push(no_wrap.clone());
    }
    for &(start, end) in &layout.excluded_ranges {
        if start < end {
            conjuncts.push(not_overlaps(start, end));
        }
    }
    if is_write {
        for &(start, end) in &ro_ranges {
            conjuncts.push(not_overlaps(start, end));
        }
    }
    let Some(valid) = conjuncts.into_iter().reduce(|acc, item| Exp::And(Box::new(acc), Box::new(item))) else {
        return Exp::Bool(true);
    };
    Exp::Or(Box::new(Exp::Not(Box::new(commit.clone()))), Box::new(valid))
}

/// 将从通用缓存读回的路径按当前目标配置的 `payload_addr` 完成入口 PC 重定位或符号 PC 约束注入，
/// 为当前目标 `[symbolic_registers]` 中带有 `pin_mask != 0` 的符号寄存器注入位级固定约束，
/// 并在启用 `difftest`（提供 `memory_layout`）时为活跃访存事件注入 `commit => memory_layout_ok` 约束。
/// 完全基于通用 IR/事件流数据流无关性，不硬编码任何 ISA 指令名或寄存器名。
pub fn adapt_paths_to_target<B: BV>(
    paths: &mut [ResidentPath<B>],
    shared: &SharedState<B>,
    target: &dyn Target<B>,
    memory_layout: Option<&crate::isarch::isa::MemoryLayoutConstraint>,
) {
    use isla_lib::{ir::Val, smt::smtlib::Exp};
    let pc_entry = target.instruction_entry_registers().and_then(|entry| entry.payload_addr.map(|pc| (entry, pc)));
    let pinned_csrs: Vec<&isla_lib::config::SymbolicRegisterConfig> =
        target.symbolic_csrs().iter().filter(|csr| csr.pin_mask.bits() != 0).collect();
    if pc_entry.is_none() && pinned_csrs.is_empty() && memory_layout.is_none() {
        return;
    }

    let (pc_id, next_pc_id, can_trace_pc) = if let Some((ref entry, _)) = pc_entry {
        let pc_id = shared.symtab.get(&isla_lib::zencode::encode(entry.pc));
        let next_pc_id = shared.symtab.get(&isla_lib::zencode::encode(entry.next_pc));
        let can_trace_pc = matches!(
            (pc_id, next_pc_id),
            (Some(p), Some(n))
                if !shared.untraced_registers.contains(&p) && !shared.untraced_registers.contains(&n)
        );
        (pc_id, next_pc_id, can_trace_pc)
    } else {
        (None, None, false)
    };
    let mut relocated_concrete_pc = 0usize;
    let mut constrained_symbolic_pc = 0usize;
    let mut constrained_symbolic_registers = 0usize;
    let mut constrained_ram_events = 0usize;

    for resident in paths.iter_mut() {
        let mut concrete_pc_candidate: Option<(u64, u32)> = None;
        let mut symbolic_pc: Option<Sym> = None;

        if let Some((ref entry, target_pc)) = pc_entry {
            match resident.path.pre.get(entry.pc) {
                Some(Val::Symbolic(sym)) => {
                    symbolic_pc = Some(*sym);
                }
                Some(Val::Bits(old_pc)) if old_pc.lower_u64() != target_pc => {
                    if let Some(Val::Bits(old_next)) = resident.path.pre.get(entry.next_pc) {
                        let width = old_pc.len();
                        let post_pc_unchanged = resident
                            .path
                            .post
                            .get(entry.pc)
                            .is_none_or(|v| matches!(v, Val::Bits(b) if *b == *old_pc))
                            && resident.path.register_write_guards.get(entry.pc).is_none_or(|g| *g == Exp::Bool(false));
                        let post_next_unchanged = resident
                            .path
                            .post
                            .get(entry.next_pc)
                            .is_none_or(|v| matches!(v, Val::Bits(b) if *b == *old_next))
                            && resident
                                .path
                                .register_write_guards
                                .get(entry.next_pc)
                                .is_none_or(|g| *g == Exp::Bool(false));
                        if old_next.len() == width && post_pc_unchanged && post_next_unchanged {
                            let step = old_next.lower_u64().wrapping_sub(old_pc.lower_u64());
                            concrete_pc_candidate = Some((step, width));
                        }
                    }
                }
                _ => (),
            }
        }

        let mut pinned_targets: Vec<(&isla_lib::config::SymbolicRegisterConfig, Sym)> = Vec::new();
        for &csr in &pinned_csrs {
            let Some(mut current) = resident.path.pre.get(csr.register_name()) else {
                continue;
            };
            if csr.name.contains('.') {
                let mut resolved = true;
                for field_text in csr.name.split('.').skip(1) {
                    let Some(field) = shared.symtab.get(&isla_lib::zencode::encode(field_text)) else {
                        resolved = false;
                        break;
                    };
                    let Val::Struct(fields) = current else {
                        resolved = false;
                        break;
                    };
                    let Some(next) = fields.get(&field) else {
                        resolved = false;
                        break;
                    };
                    current = next;
                }
                if !resolved {
                    continue;
                }
            } else if let Val::Struct(fields) = current {
                if fields.len() == 1 {
                    current = fields.values().next().unwrap();
                }
            }
            if let Val::Symbolic(sym) = current {
                pinned_targets.push((csr, *sym));
            }
        }

        let ram_mem_events = if memory_layout.is_some() { resident.path.active_memory_events() } else { Vec::new() };
        if concrete_pc_candidate.is_none()
            && symbolic_pc.is_none()
            && pinned_targets.is_empty()
            && ram_mem_events.is_empty()
        {
            continue;
        }

        let mut pc_touched_in_body = concrete_pc_candidate.is_some() && !can_trace_pc;
        let mut symbolic_pc_width: Option<u32> = None;
        let mut pinned_widths: Vec<Option<u32>> = vec![None; pinned_targets.len()];
        if let Some(trace) = resident.checkpoint.trace() {
            let events = trace.to_vec();
            let entry_events = resident.coverage.entry_events;
            if concrete_pc_candidate.is_some() && entry_events > events.len() {
                pc_touched_in_body = true;
            }
            for (idx, event) in events.iter().rev().enumerate() {
                if concrete_pc_candidate.is_some() && !pc_touched_in_body && idx >= entry_events {
                    if let (Some(pc_id), Some(next_pc_id)) = (pc_id, next_pc_id) {
                        match event {
                            isla_lib::smt::Event::ReadReg(name, ..)
                            | isla_lib::smt::Event::WriteReg(name, ..)
                            | isla_lib::smt::Event::AssumeReg(name, ..)
                                if *name == pc_id || *name == next_pc_id =>
                            {
                                pc_touched_in_body = true;
                            }
                            _ => (),
                        }
                    }
                }
                if let isla_lib::smt::Event::Smt(
                    isla_lib::smt::smtlib::Def::DeclareConst(sym, isla_lib::smt::smtlib::Ty::BitVec(w)),
                    ..,
                ) = event
                {
                    if symbolic_pc == Some(*sym) {
                        symbolic_pc_width = Some(*w);
                    }
                    for ((_, target_sym), width_slot) in pinned_targets.iter().zip(pinned_widths.iter_mut()) {
                        if *sym == *target_sym {
                            *width_slot = Some(*w);
                        }
                    }
                }
            }
        } else if concrete_pc_candidate.is_some() {
            pc_touched_in_body = true;
        }

        if let (Some((ref entry, target_pc)), Some((step, width))) = (&pc_entry, concrete_pc_candidate) {
            if !pc_touched_in_body {
                let new_pc = Val::Bits(B::new(*target_pc, width));
                let new_next = Val::Bits(B::new(target_pc.wrapping_add(step), width));
                resident.path.pre.insert(entry.pc.into(), new_pc.clone());
                resident.path.pre.insert(entry.next_pc.into(), new_next.clone());
                if resident.path.post.contains_key(entry.pc) {
                    resident.path.post.insert(entry.pc.into(), new_pc);
                }
                if resident.path.post.contains_key(entry.next_pc) {
                    resident.path.post.insert(entry.next_pc.into(), new_next);
                }
                relocated_concrete_pc += 1;
            }
        }

        let mut extra_assertions: Vec<Exp<Sym>> = Vec::new();
        if let (Some((_, target_pc)), Some(pc_sym), Some(width)) = (&pc_entry, symbolic_pc, symbolic_pc_width) {
            extra_assertions
                .push(Exp::Eq(Box::new(Exp::Var(pc_sym)), Box::new(isla_lib::smt::smtlib::bits64(*target_pc, width))));
            constrained_symbolic_pc += 1;
        }
        for ((csr, sym), width_opt) in pinned_targets.into_iter().zip(pinned_widths.into_iter()) {
            let Some(width) = width_opt else {
                continue;
            };
            let (mask_exp, value_exp) = csr.pin_expressions(width);
            let full_mask = (0..u64::from(width)).all(|bit| csr.pin_mask.bit(bit));
            let assertion = if full_mask {
                Exp::Eq(Box::new(Exp::Var(sym)), Box::new(value_exp))
            } else {
                Exp::Eq(
                    Box::new(Exp::Bvand(Box::new(Exp::Var(sym)), Box::new(mask_exp.clone()))),
                    Box::new(Exp::Bvand(Box::new(value_exp), Box::new(mask_exp))),
                )
            };
            extra_assertions.push(assertion);
            constrained_symbolic_registers += 1;
        }
        if let Some(layout) = memory_layout {
            for (addr_exp, commit, count, is_write) in &ram_mem_events {
                extra_assertions.push(memory_layout_assertions(addr_exp, commit, *count, *is_write, layout));
                constrained_ram_events += 1;
            }
        }
        if !extra_assertions.is_empty() {
            resident.checkpoint = resident.checkpoint.with_extra_assertions(extra_assertions);
        }
    }

    if relocated_concrete_pc > 0
        || constrained_symbolic_pc > 0
        || constrained_symbolic_registers > 0
        || constrained_ram_events > 0
    {
        eprintln!(
            "[PATH_CACHE_ADAPT] {}",
            json!({
                "paths": paths.len(),
                "relocated_concrete_pc": relocated_concrete_pc,
                "constrained_symbolic_pc": constrained_symbolic_pc,
                "constrained_symbolic_registers": constrained_symbolic_registers,
                "constrained_ram_events": constrained_ram_events,
            })
        );
    }
}

mod publish;
pub use publish::save;

fn capture_path<B: BV>(path: &ResidentPath<B>, checkpoint: dto::CheckpointData, facts: Facts) -> CachedPath<B> {
    CachedPath {
        signature: path.signature,
        pure_definitions: path.pure_definitions.clone(),
        checkpoint,
        path: path.path.clone().into(),
        records: path.records.iter().cloned().map(Into::into).collect(),
        facts,
    }
}

pub fn analyze<B: BV>(paths: &[ResidentPath<B>], timing: &mut Timing) -> Vec<FastFacts> {
    let mut context = ManagedContext::new(Config::for_model());
    paths
        .iter()
        .map(|path| {
            let started = Instant::now();
            context.with_solver(&path.checkpoint, |solver| {
                timing.facts_replay_seconds += started.elapsed().as_secs_f64();
                let started = Instant::now();
                let facts = FastFacts::analyze(&path.path, solver, &path.records).expect("路径静态事实分析失败");
                timing.facts_seconds += started.elapsed().as_secs_f64();
                facts
            })
        })
        .collect()
}

pub(super) fn recompute_facts<B: BV>(
    paths: &[ResidentPath<B>],
    saved_facts: &[isla_lib::executor::path_cache::Facts],
    timing: &mut Timing,
) -> Vec<FastFacts> {
    let recomputed = analyze(paths, timing);
    let verified = recomputed.iter().cloned().map(Into::into).collect::<Vec<isla_lib::executor::path_cache::Facts>>();
    // false 表示未证明，允许读回后取得更强证明；缓存声称已证明的条件仍须逐项核对。
    assert_eq!(saved_facts.len(), verified.len(), "缓存静态事实条目数变化");
    for (saved, current) in saved_facts.iter().zip(&verified) {
        assert!(!saved.guard_unique || current.guard_unique, "缓存守卫唯一性证明重新分析不一致");
        assert!(!saved.post_unique || current.post_unique, "缓存后态唯一性证明重新分析不一致");
        assert!(!saved.simple_pre || current.simple_pre, "缓存前态形状证明重新分析不一致");
    }
    recomputed
}

pub fn write_provenance<B>(output: &Path, manifest: Option<&Manifest<B>>, source: &Value, options: &Options) {
    let path = output.join("provenance.json");
    let mut provenance: Value = serde_json::from_reader(File::open(&path).unwrap()).expect("provenance 损坏");
    provenance["validity"] = json!("缓存内部认证；未做当前 IR 复核");
    provenance["current_ir_review"] = json!("未做当前 IR 复核");
    provenance["path_cache"] =
        json!({"read":options.read,"write":options.write,"source":manifest.map(|m|&m.source),"current_source":source});
    if let Some(manifest) = manifest {
        let current: SourceRecord = serde_json::from_value(source.clone()).expect("当前来源记录字段无效");
        if manifest.source.inputs != current.inputs || manifest.source.binary.sha256 != current.binary.sha256 {
            eprintln!("warning: 缓存来源记录与当前 IR、配置或二进制不同；未做当前 IR 复核");
        }
    }
    fs::write(path, serde_json::to_vec_pretty(&provenance).unwrap()).unwrap();
}

/// 一次 clause 的缓存上下文；入口计时延续到 campaign 开始。
pub struct Run<B: BV> {
    pub options: Options,
    pub clause: String,
    pub(super) summary: super::solve_summary::SolveSummary,
    pub loaded: Option<Loaded<B>>,
    pub memory_layout: Option<ManifestMemoryLayout>,
    pub started: Instant,
    pub stages: Stages,
}
impl<B: BV> Run<B> {
    pub fn new(options: &Options, clause: &str, output: &Path) -> Self {
        let started = Instant::now();
        Self {
            options: options.clone(),
            clause: clause.into(),
            summary: Default::default(),
            loaded: None,
            memory_layout: None,
            started,
            stages: Stages::new(Some(output), started),
        }
    }
}
pub(super) fn restored_summary(summary: &ExplorationSummary) -> super::solve_summary::SolveSummary {
    let field = |value: u64| value.try_into().expect("缓存执行摘要越界");
    // 每份缓存只对应一个探索批次，空编码域也保留原有的适用性。
    let inapplicable = summary.status == "not-applicable";
    super::solve_summary::SolveSummary {
        path_count: Default::default(),
        solver_path_drops: Default::default(),
        applicable_batches: usize::from(!inapplicable),
        inapplicable_batches: usize::from(inapplicable),
        uncertified: summary.uncertified,
        stop_reason: summary.stop_reason.clone(),
        sampled_paths: field(summary.sampled_paths),
        errors: field(summary.errors),
        failure_reasons: summary
            .failure_reasons
            .iter()
            .map(|(reason, count)| (reason.clone(), field(*count)))
            .collect(),
        execution_timeouts: field(summary.execution_timeouts),
        smt_timeouts: field(summary.smt_timeouts),
        unfinished_paths: field(summary.unfinished_paths),
        model_exception_paths: field(summary.model_exception_paths),
        assertion_filtered_paths: field(summary.assertion_filtered_paths),
        omitted_cases: field(summary.omitted_cases),
        model_query_timeouts: field(summary.model_query_timeouts),
        encoding_filtered_paths: field(summary.encoding_filtered_paths),
        pending_batches: field(summary.pending_batches),
    }
}
