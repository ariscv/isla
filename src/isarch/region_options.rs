//! 区域合并候选及诊断的 CLI 配置。
use isla_lib::config::path_merge::{PathMergeCli, PATH_MERGE_CLI};
use isla_lib::config::{ExecutionLimitsConfig, RegionOptions};

pub fn add_cli(opts: &mut getopts::Options) {
    crate::opts::add_path_merge_flags(opts);
    for option in PATH_MERGE_CLI {
        if let PathMergeCli::Value { flag, help, hint, implicit_value, .. } = option {
            if implicit_value.is_some() {
                opts.optflagopt("", flag, help, hint);
            } else {
                opts.optopt("", flag, help, hint);
            }
        }
    }
    opts.optopt("", "on-path-timeout", "逐路径 --timeout 到限的处置，缺省 panic", "panic|dead");
}

pub fn apply_cli(matches: &getopts::Matches, limits: &mut ExecutionLimitsConfig) -> Result<(), String> {
    let mut updated = limits.clone();
    if let Some(value) = matches.opt_str("on-path-timeout") {
        updated.on_path_timeout = value.parse().map_err(|error| format!("--on-path-timeout {error}"))?;
    }
    for option in PATH_MERGE_CLI {
        match option {
            PathMergeCli::Value { flag, implicit_value, apply, .. } => {
                if matches.opt_present(flag) {
                    let value = matches.opt_str(flag);
                    apply(&mut updated, value.as_deref().or(*implicit_value).expect("CLI 已校验参数值"))?;
                }
            }
            PathMergeCli::Toggle { set, .. } => {
                if let Some(enabled) = crate::opts::path_merge_cli(matches)? {
                    set(&mut updated, enabled);
                }
            }
        }
    }
    if updated.enabled == Some(false) && updated.path_merge.step_budget.is_some() {
        return Err("execution_limits.enabled=false 时不能指定 --region-step-budget".into());
    }
    RegionOptions::from_config(&updated).validate()?;
    *limits = updated;
    Ok(())
}

/// 全局无 SMT 只允许导出未认证候选，禁止生成样例、认证或普通缓存读回。
pub fn validate_no_smt_mode(matches: &getopts::Matches, options: &RegionOptions) -> Result<(), String> {
    if options.no_smt
        && (!matches.opt_present("path-cache-only")
            || !matches.opt_present("path-cache-write")
            || matches.opt_present("path-cache-read")
            || matches.opt_present("check-samples")
            || matches.free.first().map(String::as_str) != Some("solve-state"))
    {
        return Err("no_smt 只支持 solve-state --path-cache-only --path-cache-write，不支持样例认证或缓存读回".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::config::MergeStrategy;

    fn cli(config: &mut ExecutionLimitsConfig, args: &[&str]) -> Result<(), String> {
        let mut opts = getopts::Options::new();
        add_cli(&mut opts);
        apply_cli(&opts.parse(args).map_err(|e| e.to_string())?, config)
    }

    #[test]
    fn path_merge_cli_defaults_preserve_toml_and_override() {
        let mut limits = ExecutionLimitsConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert!(limits.path_merge.strategy.is_none() && limits.path_merge.ordered_events.is_none());
        cli(&mut limits, &["--merge-strategy=flat", "--ordered-events=true"]).unwrap();
        assert_eq!(limits.path_merge.strategy, Some(MergeStrategy::Flat));
        assert_eq!(limits.path_merge.ordered_events, Some(true));
        cli(&mut limits, &[]).unwrap();
        assert_eq!(limits.path_merge.ordered_events, Some(true));
        cli(&mut limits, &["--merge-strategy=recursive", "--ordered-events=false"]).unwrap();
        assert_eq!(limits.path_merge.strategy, Some(MergeStrategy::Recursive));
        assert_eq!(limits.path_merge.ordered_events, Some(false));
        assert!(limits.path_merge.regions.is_none());
        for args in [["--merge-strategy=bad"], ["--ordered-events=1"]] {
            assert!(cli(&mut limits, &args).is_err());
        }
    }
    #[test]
    fn path_merge_toml_and_cli_produce_the_same_execution_options() {
        let expected: ExecutionLimitsConfig = toml::from_str(
            r#"
[solver]
on_unknown = "dead"
no_smt = true
no_smt_keep_bool_proofs = true
bool_proof_rlimit = 11
bv_rewrite = false

[path_merge]
strategy = "flat"
ordered_events = true
max_merge_depth = 7
merge_concrete_values = false
finite_domain_enumeration = false
incremental_choice_dag = true
coi_query_slicing = true

[path_merge.diagnostics]
query_dump_sites = ["f@1", "g@2"]
query_dump_dir = "queries"
"#,
        )
        .unwrap();
        let mut actual = ExecutionLimitsConfig::default();
        let args = [
            "--solver-on-unknown=dead",
            "--no-smt",
            "--no-smt-keep-bool-proofs",
            "--region-bool-proof-rlimit=11",
            "--bv-rewrite=false",
            "--merge-strategy=flat",
            "--ordered-events=true",
            "--region-max-merge-depth=7",
            "--merge-concrete-values=false",
            "--finite-domain-enumeration=false",
            "--region-incremental-choice-dag=true",
            "--region-coi-query-slicing=true",
            "--query-dump-sites=f@1,g@2",
            "--query-dump-dir=queries",
        ];
        cli(&mut actual, &args).unwrap();

        assert_eq!(actual, expected);
        assert_eq!(RegionOptions::from_config(&actual), RegionOptions::from_config(&expected));
        let solver = isla_lib::smt::SolverOptions::from_config(&actual);
        assert_eq!(solver, isla_lib::smt::SolverOptions::from_config(&expected));
        assert_eq!(solver.on_unknown, isla_lib::config::PathFailureAction::Dead);
        assert!(solver.no_smt && solver.keep_bool_proofs && solver.incremental_choice_dag && solver.coi_query_slicing);
        assert!(!solver.bv_rewrite.enabled() && !solver.finite_domain_enumeration && solver.finite_domain_ground_eval);
    }

    #[test]
    fn region_step_budget_cli_overrides_toml_and_respects_execution_limit_disable() {
        let mut limits: ExecutionLimitsConfig = toml::from_str("[path_merge]\nstep_budget = 7").unwrap();
        cli(&mut limits, &[]).unwrap();
        assert_eq!(limits.path_merge.step_budget, Some(7));
        cli(&mut limits, &["--region-step-budget=-1"]).unwrap();
        assert_eq!(limits.path_merge.step_budget, Some(-1));
        for value in ["0", "-2", "true"] {
            assert!(cli(&mut limits, &[&format!("--region-step-budget={value}")]).is_err());
            assert_eq!(limits.path_merge.step_budget, Some(-1));
        }
        let mut disabled = ExecutionLimitsConfig { enabled: Some(false), ..Default::default() };
        assert!(cli(&mut disabled, &["--region-step-budget=-1"]).is_err());
        assert!(disabled.path_merge.step_budget.is_none());
    }

    #[test]
    fn bv_rewrite_cli_overrides_toml_and_rejects_unknown_rules() {
        let mut config = ExecutionLimitsConfig::default();
        let all = isla_lib::smt::rewrite::BvRewrite::parse("true").unwrap();
        cli(&mut config, &[]).unwrap();
        assert_eq!(config.solver.bv_rewrite, all);
        let mut config: ExecutionLimitsConfig = toml::from_str("[solver]\nbv_rewrite=false").unwrap();
        cli(&mut config, &[]).unwrap();
        assert!(!config.solver.bv_rewrite.enabled());
        cli(&mut config, &["--bv-rewrite"]).unwrap();
        assert_eq!(config.solver.bv_rewrite, all);
        cli(&mut config, &["--bv-rewrite=false"]).unwrap();
        assert!(!config.solver.bv_rewrite.enabled());
        cli(&mut config, &["--bv-rewrite=mask-and,sign-bound"]).unwrap();
        assert_eq!(isla_lib::config::RegionOptions::from_config(&config).bv_rewrite, config.solver.bv_rewrite);
        let prior = config.clone();
        assert!(cli(&mut config, &["--bv-rewrite=unknown"]).is_err());
        assert_eq!(config, prior);
    }

    #[test]
    fn region_options_cli_disables_default_scalar_and_loop_options() {
        let mut limits = ExecutionLimitsConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert!(limits.path_merge.symbolic_scalar_resolver);
        assert!(limits.path_merge.loop_fold_shapes);
        assert!(limits.path_merge.prefix_compact);
        assert!(limits.path_merge.partial_commit_prefix);
        assert!(!limits.path_merge.arms_as_tasks);

        cli(
            &mut limits,
            &["--symbolic-scalar-resolver=false", "--region-loop-fold-shapes=false", "--region-prefix-compact=false"],
        )
        .unwrap();
        let options = RegionOptions::from_config(&limits);
        assert!(!options.symbolic_scalar_resolver);
        assert!(!options.loop_fold_shapes);
        assert!(!options.prefix_compact);
    }

    #[test]
    fn removed_scalar_domain_persist_switch_rejects_toml_and_cli() {
        let error = toml::from_str::<ExecutionLimitsConfig>("[path_merge]\nscalar_domain_persist=false").unwrap_err();
        assert!(error.to_string().contains("unknown field `scalar_domain_persist`"));
        let mut limits = ExecutionLimitsConfig::default();
        let error = cli(&mut limits, &["--scalar-domain-persist=false"]).unwrap_err();
        assert!(error.contains("scalar-domain-persist"));
    }

    #[test]
    fn width_closed_continuation_defaults_on_and_accepts_overrides() {
        let mut limits = ExecutionLimitsConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert!(RegionOptions::from_config(&limits).width_closed_continuation);
        let table: toml::Value = "[execution_limits.path_merge]\nwidth_closed_continuation=false".parse().unwrap();
        limits = table["execution_limits"].clone().try_into().unwrap();
        assert!(!RegionOptions::from_config(&limits).width_closed_continuation);
        cli(&mut limits, &["--width-closed-continuation"]).unwrap();
        assert!(RegionOptions::from_config(&limits).width_closed_continuation);
        cli(&mut limits, &["--width-closed-continuation=false"]).unwrap();
        assert!(!RegionOptions::from_config(&limits).width_closed_continuation);
    }

    #[test]
    fn region_options_cli_defaults_and_boolean_overrides() {
        let mut limits = ExecutionLimitsConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert_eq!(limits, ExecutionLimitsConfig::default());
        assert!(limits.path_merge.merge_concrete_values);
        assert!(limits.path_merge.defer_call_effect_checks);
        assert!(limits.path_merge.defer_range_proofs && limits.path_merge.defer_ctor_checks);
        for option in PATH_MERGE_CLI {
            let PathMergeCli::Value { flag, hint: "true|false", implicit_value: None, toml_key, .. } = option else {
                continue;
            };
            let (section, key) = toml_key.rsplit_once('.').unwrap();
            let config =
                |value| -> ExecutionLimitsConfig { toml::from_str(&format!("[{section}]\n{key}={value}")).unwrap() };
            let mut limits = config(false);
            cli(&mut limits, &[&format!("--{flag}=true")]).unwrap();
            assert_eq!(limits, config(true), "{flag}");
            cli(&mut limits, &[&format!("--{flag}=false")]).unwrap();
            assert_eq!(limits, config(false), "{flag}");
        }
    }

    #[test]
    fn region_options_reject_removed_partial_commit_flags() {
        let mut opts = getopts::Options::new();
        add_cli(&mut opts);
        for flag in ["--partial-commit-solver=true", "--partial-commit-solver-unknown=true"] {
            assert!(opts.parse([flag]).is_err(), "{flag}");
        }
    }

    #[test]
    fn region_options_poison_slots_require_path_merge_section_and_boolean() {
        for section in ["execution_limits", "execution_limits.solver", "execution_limits.path_merge.diagnostics"] {
            let value: toml::Value = format!("[{section}]\nmerge_poison_slots=true").parse().unwrap();
            assert!(value["execution_limits"].clone().try_into::<ExecutionLimitsConfig>().is_err());
        }
        let mut limits = ExecutionLimitsConfig::default();
        assert!(cli(&mut limits, &["--merge-poison-slots=yes"]).is_err());
        assert!(limits.path_merge.merge_poison_slots);
    }

    #[test]
    fn region_options_cli_lazy_scope_preserves_and_overrides_toml() {
        let value: toml::Value =
            "[execution_limits.path_merge]\nlazy_z3_scope=true\ndefer_exit_check=true".parse().unwrap();
        let mut limits: ExecutionLimitsConfig = value["execution_limits"].clone().try_into().unwrap();
        cli(&mut limits, &[]).unwrap();
        assert!(limits.path_merge.lazy_z3_scope);
        cli(&mut limits, &["--region-lazy-z3-scope=false"]).unwrap();
        assert!(!limits.path_merge.lazy_z3_scope);
        assert!(limits.path_merge.defer_exit_check, "CLI仅覆盖指定字段");
        let mut enabled = ExecutionLimitsConfig::default();
        cli(&mut enabled, &["--region-lazy-z3-scope=true"]).unwrap();
        assert!(enabled.path_merge.lazy_z3_scope);
        assert!(!enabled.path_merge.defer_exit_check);
        for value in ["1", "0", "TRUE", "", "yes"] {
            assert!(cli(&mut limits, &[&format!("--region-lazy-z3-scope={value}")]).is_err());
        }
    }

    #[test]
    fn region_options_cli_values_override_toml_and_validate() {
        let mut limits = ExecutionLimitsConfig::default();
        cli(
            &mut limits,
            &[
                "--region-bool-proof-rlimit=17",
                "--query-dump-sites=f@1,g@2",
                "--query-dump-dir=queries",
                "--same-context-sites=f@1",
                "--obligation-dump-dir=obligations",
            ],
        )
        .unwrap();
        assert_eq!(limits.solver.bool_proof_rlimit, 17);
        let options = RegionOptions::from_config(&limits);
        assert_eq!(options.query_dump_sites, ["f@1", "g@2"]);
        assert_eq!(options.same_context_sites, ["f@1"]);
        assert_eq!(options.query_dump_dir.as_deref(), Some(std::path::Path::new("queries")));
        assert_eq!(options.obligation_dump_dir.as_deref(), Some(std::path::Path::new("obligations")));
        cli(&mut limits, &["--region-bool-proof-rlimit=0", "--query-dump-sites=", "--same-context-sites="]).unwrap();
        assert_eq!(limits.solver.bool_proof_rlimit, 0);
        assert!(limits.path_merge.diagnostics.query_dump_sites.is_empty());
        for value in [
            "--region-defer-exit-check=1",
            "--region-bool-proof-rlimit=-1",
            "--region-bool-proof-rlimit=4294967296",
            "--query-dump-dir=",
            "--obligation-dump-dir=",
            "--query-dump-sites=a",
            "--query-dump-sites=a,,b",
            "--same-context-sites=a,b,c",
        ] {
            assert!(cli(&mut ExecutionLimitsConfig::default(), &[value]).is_err(), "{value}");
        }
    }
}

#[cfg(test)]
mod region_depth_tests {
    use super::*;
    #[test]
    fn region_depth_cli_overrides_toml_and_rejects_invalid() {
        let mut opts = getopts::Options::new();
        add_cli(&mut opts);
        let mut limits = ExecutionLimitsConfig::default();
        for (text, expected) in [("32", Some(32)), ("64", Some(64)), ("-1", None)] {
            apply_cli(&opts.parse(&[format!("--region-max-merge-depth={text}")]).unwrap(), &mut limits).unwrap();
            assert_eq!(isla_lib::config::RegionOptions::from_config(&limits).merge_depth_limit(), expected);
        }
        for text in ["0", "-2", "true", ""] {
            assert!(
                apply_cli(&opts.parse(&[format!("--region-max-merge-depth={text}")]).unwrap(), &mut limits).is_err()
            );
        }
    }
}

#[cfg(test)]
mod no_smt_port_tests {
    use super::*;

    fn parse(args: &[&str]) -> getopts::Matches {
        let mut opts = getopts::Options::new();
        add_cli(&mut opts);
        super::super::path_cache::Options::add_cli(&mut opts);
        opts.optopt("", "check-samples", "", "path");
        opts.parse(args).unwrap()
    }

    #[test]
    fn z3_failure_policy_uses_only_solver_table_and_cli() {
        use isla_lib::config::PathFailureAction;
        let mut limits = ExecutionLimitsConfig::default();
        assert_eq!(limits.solver.on_unknown, PathFailureAction::Panic);
        let legacy = toml::from_str::<ExecutionLimitsConfig>("[solver]\non_unknown='error'").unwrap_err();
        assert!(legacy.to_string().contains("panic"), "{legacy}");
        let legacy_cli = apply_cli(&parse(&["--solver-on-unknown=error"]), &mut limits).unwrap_err();
        assert!(legacy_cli.contains("panic"), "{legacy_cli}");
        assert!(apply_cli(&parse(&["--solver-on-unknown=ignore"]), &mut limits).is_err());
        apply_cli(&parse(&["--solver-on-unknown=dead"]), &mut limits).unwrap();
        assert_eq!(limits.solver.on_unknown, PathFailureAction::Dead);
        assert!(toml::from_str::<ExecutionLimitsConfig>("[path_merge]\non_unknown='error'").is_err());
        assert!(toml::from_str::<ExecutionLimitsConfig>("[solver]\non_unknown='ignore'").is_err());
    }

    #[test]
    fn path_timeout_policy_uses_execution_limits_and_cli_override() {
        use isla_lib::config::PathFailureAction;
        assert_eq!(ExecutionLimitsConfig::default().on_path_timeout, PathFailureAction::Panic);
        let mut limits = toml::from_str::<ExecutionLimitsConfig>("on_path_timeout='dead'").unwrap();
        assert_eq!(limits.on_path_timeout, PathFailureAction::Dead);
        apply_cli(&parse(&["--on-path-timeout=panic"]), &mut limits).unwrap();
        assert_eq!(limits.on_path_timeout, PathFailureAction::Panic);
        assert_eq!(limits.solver.on_unknown, PathFailureAction::Panic);
        assert!(apply_cli(&parse(&["--on-path-timeout=ignore"]), &mut limits).is_err());
    }

    #[test]
    fn no_smt_cli_preserves_toml_and_supports_bare_and_false() {
        for (field, flag) in [
            ("skip_branch_checks", "skip-branch-checks"),
            ("skip_bool_proofs", "skip-bool-proofs"),
            ("no_smt", "no-smt"),
            ("no_smt_keep_bool_proofs", "no-smt-keep-bool-proofs"),
        ] {
            let text = if field == "no_smt_keep_bool_proofs" {
                format!("no_smt=true\n{field}=true")
            } else {
                format!("{field}=true")
            };
            let value: toml::Value = format!("[execution_limits.solver]\n{text}").parse().unwrap();
            let toml: ExecutionLimitsConfig = value["execution_limits"].clone().try_into().unwrap();
            let mut limits = toml.clone();
            apply_cli(&parse(&[]), &mut limits).unwrap();
            assert_eq!(limits, toml);
            apply_cli(&parse(&[&format!("--{flag}=false")]), &mut limits).unwrap();
            let expected = if field == "no_smt_keep_bool_proofs" {
                RegionOptions { no_smt: true, ..Default::default() }
            } else {
                RegionOptions::default()
            };
            assert_eq!(RegionOptions::from_config(&limits), expected);
            let args = if field == "no_smt_keep_bool_proofs" {
                vec!["--no-smt", "--no-smt-keep-bool-proofs"]
            } else {
                vec![flag]
            };
            let args: Vec<String> = args
                .into_iter()
                .map(|arg| if arg.starts_with("--") { arg.into() } else { format!("--{arg}") })
                .collect();
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            apply_cli(&parse(&args), &mut limits).unwrap();
            assert_eq!(limits, toml, "裸 flag 应恢复 TOML 的开关");
            assert!(apply_cli(&parse(&[&format!("--{flag}=1")]), &mut limits).is_err());
        }
    }

    #[test]
    fn no_smt_cli_rejects_conflicting_proofs_and_unsafe_modes() {
        for args in
            [vec!["--no-smt-keep-bool-proofs"], vec!["--no-smt", "--no-smt-keep-bool-proofs", "--skip-bool-proofs"]]
        {
            assert!(apply_cli(&parse(&args), &mut ExecutionLimitsConfig::default()).is_err());
        }
        let options = RegionOptions { no_smt: true, ..Default::default() };
        for args in [
            vec!["solve-state"],
            vec!["solve-state", "--path-cache-only"],
            vec!["fuzz", "--path-cache-only", "--path-cache-write=cache"],
            vec!["solve-state", "--path-cache-only", "--path-cache-write=cache", "--path-cache-read=old"],
            vec!["solve-state", "--path-cache-only", "--path-cache-write=cache", "--check-samples=x.jsonl"],
        ] {
            assert!(validate_no_smt_mode(&parse(&args), &options).is_err(), "{args:?}");
        }
        validate_no_smt_mode(&parse(&["solve-state", "--path-cache-only", "--path-cache-write=cache"]), &options)
            .unwrap();
    }
}
