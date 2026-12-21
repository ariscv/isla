//! 领域 2：目标范围隔离与辅助池独立性（P0-1 + P1-2 + P1-3 + P2）。
//! - (a) 覆盖 JSON 变体（拒绝空变体）、交错目标/非目标、同签名跨子句、正常/错误混排、单目标无辅助、
//!       外部 corpus 含范围内空 `clause_id`（显式断言认证后保留）与范围外样本（显式断言剔除）、
//!       分别比对 `corpus` / `mutations` / `ledger` 的 `(clause_id, path_signature)` 二元组与动态类注册；
//! - (b) `#[cfg(feature = "fuzz-shadow")]` 下校验真实 `operator="S"` 样本携带完整 `ADD` 编码（`opcode=0x33, funct3=0, funct7=0`）；
//!       默认 feature 下明确验证 0 次阴影合成。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{
        build_replayable_path_from_seed, build_shadow_capable_rtype_add_path, build_symbolic_path,
        make_replayable_riscv_seed, make_shared_state, make_symbolic_seed,
    },
    observations::{write_jsonl, CampaignArtifacts},
    registry::{discover_domain_fixtures, load_fixture, ScenarioResult},
};
#[cfg(feature = "fuzz-shadow")]
use crate::support::observations::read_required_jsonl;
use isla::isarch::fuzz::{
    platform::runners::ExecutionResult, PathJumpMode, Selection, TargetScope,
};
use isla_lib::executor::samples::{Sample, Terminal};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScopeFixtureFile {
    name: String,
    variants: Vec<ScopeVariant>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopeVariant {
    id: String,
    scope: String,
    paths: Vec<PathDef>,
    allowed_clauses: Vec<String>,
    expected_discovered_signatures: Vec<u64>,
    budget: usize,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PathDef {
    clause_id: String,
    signature: u64,
    selector: u64,
    terminal: TerminalKind,
    num_guards: usize,
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
enum TerminalKind {
    Normal,
    ExecutionError,
}

impl TerminalKind {
    fn to_terminal(self) -> Terminal {
        match self {
            Self::Normal => Terminal::Normal,
            Self::ExecutionError => Terminal::ExecutionError {
                message: "injected-exec-error".into(),
                location: String::new(),
            },
        }
    }
}

/// (a) 目标范围隔离契约（P1-2 + P1-3 + P2）。
pub fn test_target_scope_isolation_and_negative_inputs() {
    let fixture_files = discover_domain_fixtures("target_scope").expect("target_scope 夹具目录不可为空");
    let (shared, _syms) = make_shared_state();

    for file in fixture_files {
        let spec: ScopeFixtureFile = load_fixture(&file).expect("解析 target_scope 夹具失败");
        assert!(
            !spec.variants.is_empty(),
            "target_scope fixture {} 禁止包含空 variants 列表",
            file.display()
        );
        let mut result = ScenarioResult::new(spec.name);

        for variant in &spec.variants {
            let tmp = TempDirGuard::new(&variant.id);
            let output = tmp.child("out");
            let corpus_path = tmp.child("initial.jsonl");

            let paths: Vec<_> = variant
                .paths
                .iter()
                .map(|p| {
                    build_symbolic_path(&p.clause_id, p.signature, p.selector, p.terminal.to_terminal(), p.num_guards)
                })
                .collect();

            let first_target = variant
                .paths
                .iter()
                .find(|p| {
                    variant.allowed_clauses.contains(&p.clause_id) && matches!(p.terminal, TerminalKind::Normal)
                })
                .expect("variant 至少应有一条正常目标路径");
            let mut initial_samples = vec![make_symbolic_seed(
                0,
                &first_target.clause_id,
                first_target.signature,
                first_target.selector,
                first_target.num_guards,
                0,
                1,
            )];
            // 样本 1：空 clause_id 但 selector 指向目标路径，认证后必须保留并解析出目标 clause_id。
            let mut empty_clause_in_scope = make_symbolic_seed(
                1,
                "",
                first_target.signature,
                first_target.selector,
                first_target.num_guards,
                0,
                2,
            );
            empty_clause_in_scope.clause_id.clear();
            initial_samples.push(empty_clause_in_scope);

            // 若存在范围外路径，使用高位唯一编号 100（显式范围外 clause_id）与 101（空 clause_id 但指向范围外路径），
            // 避免与 campaign 动态分配的新样本编号（2, 3, ...）混淆，精确验证两者均被剔除。
            let has_out_of_scope = variant
                .paths
                .iter()
                .find(|p| !variant.allowed_clauses.contains(&p.clause_id));
            if let Some(out_of_scope) = has_out_of_scope {
                initial_samples.push(make_symbolic_seed(
                    100,
                    &out_of_scope.clause_id,
                    out_of_scope.signature,
                    out_of_scope.selector,
                    out_of_scope.num_guards,
                    0,
                    3,
                ));
                let mut empty_clause_out_of_scope = make_symbolic_seed(
                    101,
                    "",
                    out_of_scope.signature,
                    out_of_scope.selector,
                    out_of_scope.num_guards,
                    0,
                    4,
                );
                empty_clause_out_of_scope.clause_id.clear();
                initial_samples.push(empty_clause_out_of_scope);
            }
            write_jsonl(&corpus_path, &initial_samples);

            let mut options = default_campaign_options(output.clone(), Some(corpus_path), None);
            options.target_scope = TargetScope::parse_raw(&[variant.scope.clone()]).expect("合法 target_scope");
            options.path_jump_mode = PathJumpMode::Near75Far25;
            options.budget = Some(variant.budget);

            run_real_campaign(&options, paths, &shared, 1)
                .unwrap_or_else(|e| panic!("variant {} 运行失败：{e}", variant.id));

            let artifacts = CampaignArtifacts::load(&output);

            // 1. P1-3：显式断言样本 1（范围内空 clause_id）保留原始输入特征（selector/flags/x1）且不属于 mutations.jsonl 新增样本，
            //    同时确认范围外样本 100/101 被彻底剔除！
            let corpus_by_id: BTreeMap<u64, &Sample> =
                artifacts.corpus.iter().map(|s| (s.sample_id, s)).collect();
            let mutation_sample_ids: BTreeSet<u64> =
                artifacts.mutations.iter().map(|row| row["sample_id"].as_u64().unwrap()).collect();
            let s1 = corpus_by_id.get(&1);
            let expected_selector = format!("{:08b}", first_target.selector);
            let expected_flags = format!("{:0width$b}", 0u64, width = first_target.num_guards.max(1));
            let expected_x1 = format!("{:06b}", 2u64);
            let s1_preserved_original = s1.is_some_and(|s| {
                s.clause_id == first_target.clause_id
                    && s.pre_registers.get("selector").and_then(|v| v["bits"].as_str()) == Some(expected_selector.as_str())
                    && s.pre_registers.get("flags").and_then(|v| v["bits"].as_str()) == Some(expected_flags.as_str())
                    && s.pre_registers.get("x1").and_then(|v| v["bits"].as_str()) == Some(expected_x1.as_str())
            });
            result.record(
                format!("{}::in_scope_empty_clause_sample_1_retained_with_original_inputs", variant.id),
                s1_preserved_original && !mutation_sample_ids.contains(&1),
                format!(
                    "sample 1 retained with clause={}, selector={}, flags={}, x1={} and not in mutations",
                    first_target.clause_id, expected_selector, expected_flags, expected_x1
                ),
                format!(
                    "preserved={s1_preserved_original}, in_mutations={}",
                    mutation_sample_ids.contains(&1)
                ),
            );
            if has_out_of_scope.is_some() {
                result.record(
                    format!("{}::out_of_scope_sample_100_excluded", variant.id),
                    !corpus_by_id.contains_key(&100),
                    "sample 100 (explicit out-of-scope) excluded from corpus",
                    format!("present={}", corpus_by_id.contains_key(&100)),
                );
                result.record(
                    format!("{}::out_of_scope_empty_clause_sample_101_excluded", variant.id),
                    !corpus_by_id.contains_key(&101),
                    "sample 101 (empty clause_id out-of-scope) excluded from corpus",
                    format!("present={}", corpus_by_id.contains_key(&101)),
                );
            }

            // 2. P1-3：分别以 `(clause_id, path_signature)` 二元组精确比对 corpus / mutations / ledger，绝不合并或拆开！
            let expected_pairs: BTreeSet<(String, u64)> = variant
                .paths
                .iter()
                .filter(|p| {
                    variant.allowed_clauses.contains(&p.clause_id)
                        && matches!(p.terminal, TerminalKind::Normal)
                        && variant.expected_discovered_signatures.contains(&p.signature)
                })
                .map(|p| (p.clause_id.clone(), p.signature))
                .collect();

            let corpus_pairs: BTreeSet<(String, u64)> =
                artifacts.corpus.iter().map(|s| (s.clause_id.clone(), s.path_signature)).collect();
            let mutation_pairs: BTreeSet<(String, u64)> = artifacts
                .mutations
                .iter()
                .map(|row| {
                    (
                        row["actual_identity"]["clause_id"].as_str().unwrap().to_owned(),
                        row["actual_identity"]["path_signature"].as_u64().unwrap(),
                    )
                })
                .collect();
            let ledger_pairs: BTreeSet<(String, u64)> = artifacts
                .ledger
                .iter()
                .map(|row| {
                    (
                        row["actual_identity"]["clause_id"].as_str().unwrap().to_owned(),
                        row["actual_identity"]["path_signature"].as_u64().unwrap(),
                    )
                })
                .collect();

            result.assert_eq(format!("{}::corpus_clause_sig_pairs", variant.id), &corpus_pairs, &expected_pairs);
            result.assert_eq(
                format!("{}::mutations_clause_sig_pairs", variant.id),
                &mutation_pairs,
                &expected_pairs,
            );
            result.assert_eq(format!("{}::ledger_clause_sig_pairs", variant.id), &ledger_pairs, &expected_pairs);

            // 3. P1-3：完整三元组 (clause_id, path_signature, guard_vector) 独立核对动态注册集合与动态准入集合：
            //    - 从 ledger.jsonl 提取全部实际语义类三元组，排除初始类后去重 -> 全部在目标范围内且基数 == dynamically_registered_classes；
            //    - 直接从 corpus-added.jsonl 自身的 identity 提取三元组，排除初始类后去重 -> 全部在目标范围内、是注册集合子集且基数 == dynamically_admitted_classes。
            let initial_triples: BTreeSet<(String, u64, String)> = BTreeSet::from([(
                first_target.clause_id.clone(),
                first_target.signature,
                "0".repeat(first_target.num_guards),
            )]);
            let initial_classes_summary =
                artifacts.feedback_summary["path_jump"]["initial_semantic_classes"].as_u64().unwrap();
            let dynamic_registered =
                artifacts.feedback_summary["path_jump"]["dynamically_registered_classes"].as_u64().unwrap();
            let dynamic_admitted =
                artifacts.feedback_summary["path_jump"]["dynamically_admitted_classes"].as_u64().unwrap();

            let dynamic_registered_triples: BTreeSet<(String, u64, String)> = artifacts
                .ledger
                .iter()
                .map(|row| {
                    let id = &row["actual_identity"];
                    (
                        id["clause_id"].as_str().unwrap().to_owned(),
                        id["path_signature"].as_u64().unwrap(),
                        id["guard_vector"].as_str().unwrap().to_owned(),
                    )
                })
                .filter(|triple| !initial_triples.contains(triple))
                .collect();
            let dynamic_admitted_triples: BTreeSet<(String, u64, String)> = artifacts
                .corpus_added
                .iter()
                .map(|row| {
                    let id = &row["identity"];
                    (
                        id["clause_id"].as_str().unwrap().to_owned(),
                        id["path_signature"].as_u64().unwrap(),
                        id["guard_vector"].as_str().unwrap().to_owned(),
                    )
                })
                .filter(|triple| !initial_triples.contains(triple))
                .collect();

            let registered_all_in_scope = dynamic_registered_triples
                .iter()
                .all(|(c, s, _)| expected_pairs.contains(&(c.clone(), *s)));
            let admitted_all_in_scope = dynamic_admitted_triples
                .iter()
                .all(|(c, s, _)| expected_pairs.contains(&(c.clone(), *s)));

            result.assert_eq(
                format!("{}::initial_semantic_classes_exact", variant.id),
                &initial_classes_summary,
                &(initial_triples.len() as u64),
            );
            result.record(
                format!("{}::dynamic_registered_triples_exact_and_in_scope", variant.id),
                dynamic_registered >= 1
                    && dynamic_registered == dynamic_registered_triples.len() as u64
                    && registered_all_in_scope,
                format!(
                    "dynamically_registered_classes == ledger distinct dynamic triples >= 1 and all in {expected_pairs:?}"
                ),
                format!(
                    "summary={dynamic_registered}, ledger_dynamic_count={}, in_scope={registered_all_in_scope}",
                    dynamic_registered_triples.len()
                ),
            );
            result.record(
                format!("{}::dynamic_admitted_triples_exact_subset_and_in_scope", variant.id),
                dynamic_admitted >= 1
                    && dynamic_admitted == dynamic_admitted_triples.len() as u64
                    && admitted_all_in_scope
                    && dynamic_admitted_triples.is_subset(&dynamic_registered_triples),
                format!(
                    "dynamically_admitted_classes == corpus-added distinct dynamic triples >= 1, subset of registered, and all in {expected_pairs:?}"
                ),
                format!(
                    "summary={dynamic_admitted}, admitted_distinct={}, subset_of_registered={}, in_scope={admitted_all_in_scope}",
                    dynamic_admitted_triples.len(),
                    dynamic_admitted_triples.is_subset(&dynamic_registered_triples)
                ),
            );
        }

        // 4. 真实负向测试：有效目标 + 不存在目标混排必须启动 fail-fast 报错并指出缺失项。
        {
            let tmp = TempDirGuard::new("scope-missing-target");
            let output = tmp.child("out");
            let corpus_path = tmp.child("initial.jsonl");
            let paths = vec![
                build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 1),
                build_symbolic_path("zMUL", 20, 2, Terminal::Normal, 1),
            ];
            write_jsonl(&corpus_path, &[make_symbolic_seed(0, "zLOAD", 10, 1, 1, 0, 1)]);
            let mut options = default_campaign_options(output, Some(corpus_path), None);
            options.target_scope = TargetScope::parse_raw(&["LOAD,NONEXISTENT_CLAUSE".into()]).unwrap();
            let err = run_real_campaign(&options, paths, &shared, 1)
                .expect_err("包含不存在目标项时必须 fail-fast 报错");
            result.record(
                "negative::valid_plus_nonexistent_target_fails_fast",
                err.contains("NONEXISTENT_CLAUSE"),
                "error mentioning NONEXISTENT_CLAUSE",
                err,
            );
        }

        // 5. 真实负向测试：外部 corpus 全部落在目标范围外时必须报错拒绝启动。
        {
            let tmp = TempDirGuard::new("scope-empty-after-filter");
            let output = tmp.child("out");
            let corpus_path = tmp.child("initial.jsonl");
            let paths = vec![
                build_symbolic_path("zLOAD", 10, 1, Terminal::Normal, 1),
                build_symbolic_path("zMUL", 20, 2, Terminal::Normal, 1),
            ];
            write_jsonl(&corpus_path, &[make_symbolic_seed(0, "zMUL", 20, 2, 1, 0, 1)]);
            let mut options = default_campaign_options(output, Some(corpus_path), None);
            options.target_scope = TargetScope::parse_raw(&["LOAD".into()]).unwrap();
            let err = run_real_campaign(&options, paths, &shared, 1)
                .expect_err("外部 corpus 过滤后为空必须报错");
            result.record(
                "negative::external_corpus_all_out_of_scope_rejected",
                err.contains("过滤后为空"),
                "error mentioning filtered corpus is empty",
                err,
            );
        }

        result.assert_all_passed();
    }
}

/// (b) 辅助池独立性与真实 Shadow 合成契约（P0-1 + P2 精确 ADD 编码校验）。
pub fn test_target_scope_vs_real_shadow_aux_pool() {
    let tmp = TempDirGuard::new("scope-shadow-aux");
    let output = tmp.child("out");
    let corpus_path = tmp.child("initial.jsonl");

    let (shared, syms) = make_shared_state();
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 100, 0x0000_b103);
    let (load_path, load_seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 100, 1, 1);
    let aux_rtype_path = build_shadow_capable_rtype_add_path(&syms, "zRTYPE", 200);
    write_jsonl(&corpus_path, &[load_seed]);

    let platform = build_mock_platform(
        |_| {},
        MockPlatformRunner::new(|sample, case, req| {
            ExecutionResult::new(req.submit_index, agreeing_observation(sample, case))
        }),
    );

    let mut options = default_campaign_options(
        output.clone(),
        Some(corpus_path),
        Some(Selection::new(platform, 1).unwrap()),
    );
    options.target_scope = TargetScope::parse_raw(&["LOAD".into()]).unwrap();
    options.shadow_prob = Some(100);
    options.budget = Some(8);
    options.path_jump_mode = PathJumpMode::Off;

    run_real_campaign(&options, vec![load_path, aux_rtype_path], &shared, 1)
        .expect("target_scope + shadow aux pool campaign 应成功完成");

    let artifacts = CampaignArtifacts::load(&output);
    let mut result = ScenarioResult::new("target_scope_vs_real_shadow_aux_pool");

    // 1. 无论是否启用 fuzz-shadow，全部被测 payload 必须严格属于 (zLOAD, 100)。
    let payload_pairs: BTreeSet<(String, u64)> = artifacts
        .mutations
        .iter()
        .map(|row| {
            (
                row["actual_identity"]["clause_id"].as_str().unwrap().to_owned(),
                row["actual_identity"]["path_signature"].as_u64().unwrap(),
            )
        })
        .collect();
    result.assert_eq(
        "payload_pairs_strictly_zLOAD_100",
        &payload_pairs,
        &BTreeSet::from([("zLOAD".to_owned(), 100u64)]),
    );
    result.assert_eq("mutation_count_matches_budget", &artifacts.mutations.len(), &8usize);

    let shadow_sample_ids: BTreeSet<u64> = artifacts
        .mutations
        .iter()
        .filter(|row| row["operator"].as_str() == Some("S"))
        .map(|row| row["sample_id"].as_u64().unwrap())
        .collect();

    #[cfg(feature = "fuzz-shadow")]
    {
        result.record(
            "fuzz_shadow::real_shadow_mutations_synthesized",
            !shadow_sample_ids.is_empty(),
            "at least 1 real shadow mutation (operator='S') synthesized from non-target zRTYPE aux pool",
            format!("{} shadow mutations: {:?}", shadow_sample_ids.len(), shadow_sample_ids),
        );
        // 按 sample_id 精确关联 operator="S" 的样本，并校验完整 32-bit RTYPE ADD 编码：
        // opcode[6:0] == 0x33 && funct3[14:12] == 0x0 && funct7[31:25] == 0x00。
        let mutants: Vec<Sample> = read_required_jsonl(&output.join("mutants.jsonl"));
        let mut verified_add_samples = 0usize;
        for sample in mutants.iter().filter(|s| shadow_sample_ids.contains(&s.sample_id)) {
            let shadow = sample.shadow.as_ref().expect("operator='S' 样本必须携带 shadow");
            let has_exact_add = shadow
                .fallthrough
                .iter()
                .chain(&shadow.untaken_target)
                .chain(&shadow.prelude)
                .any(|bytes| {
                    if bytes.len() != 4 {
                        return false;
                    }
                    let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                    let opcode = word & 0x7f;
                    let funct3 = (word >> 12) & 0x7;
                    let funct7 = (word >> 25) & 0x7f;
                    opcode == 0x33 && funct3 == 0 && funct7 == 0
                });
            if has_exact_add {
                verified_add_samples += 1;
            }
        }
        result.assert_eq(
            "fuzz_shadow::all_S_samples_carry_exact_rtype_add_encoding",
            &verified_add_samples,
            &shadow_sample_ids.len(),
        );
    }

    #[cfg(not(feature = "fuzz-shadow"))]
    {
        result.assert_eq("default_feature::no_fake_shadow_mutations", &shadow_sample_ids.len(), &0usize);
    }

    result.assert_all_passed();
}
