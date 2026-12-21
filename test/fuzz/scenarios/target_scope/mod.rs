//! 领域 2：目标范围隔离与辅助池独立性（P0-1 + P1-2）。
//! - 彻底删除测试侧手写 `shadow_usable` 筛选与取模轮选；
//! - (a) 通过真实 `fuzz::run` 验证目标范围交错下标、同签名跨子句、正常/错误混排、无效目标报错、外部 corpus 过滤与动态准入隔离；
//! - (b) 在 `#[cfg(feature = "fuzz-shadow")]` 下使用真实 RISC-V 编码和寄存器 `reads`/`writes` 语义的非目标 `zRTYPE` 路径，
//!       真实调用生产 `fuzz::run` -> `ShadowCatalog::from_paths` -> `synthesize_or_grow`，验证非目标路径确实留在辅助池并被真实合成使用；
//! - 默认 feature 下明确只验目标范围隔离，绝不谎报辅助池合成成功。
use crate::support::{
    campaign::{
        agreeing_observation, build_mock_platform, default_campaign_options, run_real_campaign, MockPlatformRunner,
        TempDirGuard,
    },
    fixtures::{
        build_replayable_path_from_seed, build_shadow_capable_rtype_add_path, build_symbolic_path,
        make_replayable_riscv_seed, make_symbolic_seed, make_shared_state,
    },
    observations::{write_jsonl, CampaignArtifacts},
    registry::{discover_domain_fixtures, load_fixture, ScenarioResult},
};
use isla::isarch::fuzz::{
    platform::runners::ExecutionResult, PathJumpMode, Selection, TargetScope,
};
use isla_lib::executor::samples::Terminal;
use serde::Deserialize;
use std::collections::BTreeSet;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopeFixtureFile {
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

/// (a) 目标范围隔离契约：覆盖 JSON 变体（交错目标/非目标、同签名跨子句、正常/错误混排、单目标无辅助）、
/// 外部 corpus 含范围外与空 `clause_id` 样本、动态发现防泄漏、以及非法目标 fail-fast 报错。
pub fn test_target_scope_isolation_and_negative_inputs() {
    let fixture_files = discover_domain_fixtures("target_scope").expect("target_scope 夹具目录不可为空");
    let (shared, _syms) = make_shared_state();

    for file in fixture_files {
        let spec: ScopeFixtureFile = load_fixture(&file).expect("解析 target_scope 夹具失败");
        let mut result = ScenarioResult::new(spec.name);

        for variant in &spec.variants {
            let tmp = TempDirGuard::new(&variant.id);
            let output = tmp.child("out");
            let corpus_path = tmp.child("initial.jsonl");

            let paths: Vec<_> = variant
                .paths
                .iter()
                .map(|p| build_symbolic_path(&p.clause_id, p.signature, p.selector, p.terminal.to_terminal(), p.num_guards))
                .collect();

            // 构造外部 corpus：包含目标内样本、范围外样本（若有），以及空 `clause_id` 样本（由认证按 selector 归属到目标内路径）。
            let first_target = variant
                .paths
                .iter()
                .find(|p| {
                    variant.allowed_clauses.contains(&p.clause_id) && matches!(p.terminal, TerminalKind::Normal)
                })
                .expect("variant 至少应有一条正常目标路径");
            let mut initial_samples = vec![
                make_symbolic_seed(0, &first_target.clause_id, first_target.signature, first_target.selector, first_target.num_guards, 0, 1),
            ];
            // 追加一个空 clause_id 样本，其 selector 指向目标路径，验证认证后保留。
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

            // 若存在范围外路径，向外部 corpus 同时混入带 clause_id 与空 clause_id 的范围外样本，验证认证前后均被剔除。
            if let Some(out_of_scope) = variant
                .paths
                .iter()
                .find(|p| !variant.allowed_clauses.contains(&p.clause_id))
            {
                initial_samples.push(make_symbolic_seed(
                    2,
                    &out_of_scope.clause_id,
                    out_of_scope.signature,
                    out_of_scope.selector,
                    out_of_scope.num_guards,
                    0,
                    3,
                ));
                let mut empty_clause_out_of_scope = make_symbolic_seed(
                    3,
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
            let allowed: BTreeSet<String> = variant.allowed_clauses.iter().cloned().collect();

            // 1. 正式 corpus / ledger / mutations 零范围外泄漏（含动态发现类）。
            let corpus_clauses: BTreeSet<String> = artifacts.corpus.iter().map(|s| s.clause_id.clone()).collect();
            result.record(
                format!("{}::corpus_within_scope", variant.id),
                !corpus_clauses.is_empty() && corpus_clauses.is_subset(&allowed),
                format!("non-empty subset of {allowed:?}"),
                format!("{corpus_clauses:?}"),
            );

            let mut_clauses: BTreeSet<String> = artifacts
                .mutations
                .iter()
                .map(|row| row["actual_identity"]["clause_id"].as_str().unwrap().to_owned())
                .collect();
            result.record(
                format!("{}::mutations_within_scope", variant.id),
                !mut_clauses.is_empty() && mut_clauses.is_subset(&allowed),
                format!("non-empty subset of {allowed:?}"),
                format!("{mut_clauses:?}"),
            );

            // 2. ExecutionError 路径绝不得进入 corpus 或 mutations。
            let err_sigs: BTreeSet<u64> = variant
                .paths
                .iter()
                .filter(|p| matches!(p.terminal, TerminalKind::ExecutionError))
                .map(|p| p.signature)
                .collect();
            let observed_sigs: BTreeSet<u64> = artifacts
                .corpus
                .iter()
                .map(|s| s.path_signature)
                .chain(artifacts.mutations.iter().map(|m| m["actual_identity"]["path_signature"].as_u64().unwrap()))
                .collect();
            result.record(
                format!("{}::no_execution_error_scheduled", variant.id),
                observed_sigs.is_disjoint(&err_sigs),
                format!("disjoint from {err_sigs:?}"),
                format!("{observed_sigs:?}"),
            );

            // 3. 精确核对目标范围内的全部正常路径均被探索命中（包含跨子句同签名 77 的 zLOAD）。
            let expected_sigs: BTreeSet<u64> = variant.expected_discovered_signatures.iter().copied().collect();
            result.assert_eq(
                format!("{}::discovered_target_signatures", variant.id),
                &observed_sigs,
                &expected_sigs,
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

/// (b) 辅助池独立性与真实 Shadow 合成契约（P0-1）：
/// - 目标范围严格限定为 `LOAD`，仅加载目标 `zLOAD` 路径与非目标辅助 `zRTYPE`（真实 32-bit ADD 编码与 GPR 读写语义）；
/// - `fuzz-shadow` 启用时，验证生产 `ShadowCatalog::from_paths` 保留了非目标 `zRTYPE` 并真实合成了 32-bit `ADD` 阴影指令，
///   且全部被测 payload 严格保持在 `zLOAD`；
/// - 默认 feature（未启用 `fuzz-shadow`）下，明确验证目标范围隔离且未发生阴影合成，绝不伪造成功。
pub fn test_target_scope_vs_real_shadow_aux_pool() {
    let tmp = TempDirGuard::new("scope-shadow-aux");
    let output = tmp.child("out");
    let corpus_path = tmp.child("initial.jsonl");

    let (shared, syms) = make_shared_state();
    // 0x0000b103 = LD x2, 0(x1)，来自真实 difftest 夹具（带合法 satp/PMA/内存，可完整回放）。
    let base_seed = make_replayable_riscv_seed(0, "zLOAD", 100, 0x0000_b103);
    let (load_path, load_seed) = build_replayable_path_from_seed(&base_seed, &syms, "zLOAD", 100, 1, 1);
    // 非目标辅助路径：真实 32-bit RTYPE ADD（opcode 0x33），含完整符号 $encoding、$instruction 与 GPR reads/writes。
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
        Some(Selection { platform, workers: 1 }),
    );
    options.target_scope = TargetScope::parse_raw(&["LOAD".into()]).unwrap();
    options.shadow_prob = Some(100);
    options.budget = Some(8);
    options.path_jump_mode = PathJumpMode::Off;

    run_real_campaign(&options, vec![load_path, aux_rtype_path], &shared, 1)
        .expect("target_scope + shadow aux pool campaign 应成功完成");

    let artifacts = CampaignArtifacts::load(&output);
    let mut result = ScenarioResult::new("target_scope_vs_real_shadow_aux_pool");

    // 1. 无论是否启用 fuzz-shadow，全部被测 payload 必须严格属于 zLOAD，绝不允许 zRTYPE 泄漏进主调度。
    let payload_clauses: BTreeSet<String> = artifacts
        .mutations
        .iter()
        .map(|row| row["actual_identity"]["clause_id"].as_str().unwrap().to_owned())
        .collect();
    result.assert_eq("payload_clauses_strictly_zLOAD", &payload_clauses, &BTreeSet::from(["zLOAD".to_owned()]));
    result.assert_eq("mutation_count_matches_budget", &artifacts.mutations.len(), &8usize);

    // 2. 区分 fuzz-shadow 特性：启用时必须观测到真实生产 Shadow 合成（operator="S" 且样本携带 opcode 0x33 的 ADD 指令）；
    //    默认 feature 下必须观测到 0 次阴影合成，绝不假报辅助池可用。
    let shadow_mutations: Vec<&serde_json::Value> = artifacts
        .mutations
        .iter()
        .filter(|row| row["operator"].as_str() == Some("S"))
        .collect();

    #[cfg(feature = "fuzz-shadow")]
    {
        result.record(
            "fuzz_shadow::real_shadow_mutations_synthesized",
            !shadow_mutations.is_empty(),
            "at least 1 real shadow mutation (operator='S') synthesized from non-target zRTYPE aux pool",
            format!("{} shadow mutations", shadow_mutations.len()),
        );
        let mutants: Vec<isla_lib::executor::samples::Sample> =
            crate::support::observations::read_jsonl(&output.join("mutants.jsonl"));
        let mut synthesized_rtype_add_count = 0usize;
        for sample in &mutants {
            if let Some(shadow) = &sample.shadow {
                for bytes in shadow
                    .fallthrough
                    .iter()
                    .chain(&shadow.untaken_target)
                    .chain(&shadow.prelude)
                {
                    if bytes.len() == 4 && (bytes[0] & 0x7f) == 0x33 {
                        synthesized_rtype_add_count += 1;
                    }
                }
            }
        }
        result.record(
            "fuzz_shadow::real_rtype_add_bytes_from_aux_pool",
            synthesized_rtype_add_count > 0,
            "at least 1 synthesized 4-byte RTYPE ADD (opcode 0x33) instruction from non-target aux pool",
            format!("synthesized_rtype_add_count={synthesized_rtype_add_count}"),
        );
    }

    #[cfg(not(feature = "fuzz-shadow"))]
    {
        result.assert_eq("default_feature::no_fake_shadow_mutations", &shadow_mutations.len(), &0usize);
    }

    result.assert_all_passed();
}
