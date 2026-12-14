//! 区域合并、诊断和 Z3 内存回收的 CLI 配置。
use isla_lib::config::path_merge::{PathMergeCli, PATH_MERGE_CLI};
use isla_lib::config::{ExecutionConfig, RegionOptions};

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

pub fn apply_cli(matches: &getopts::Matches, limits: &mut ExecutionConfig) -> Result<(), String> {
    let mut updated = limits.clone();
    crate::opts::apply_execution_files(matches, &mut updated)?;
    if let Some(value) = matches.opt_str("on-path-timeout") {
        updated.execution_limits.on_path_timeout =
            value.parse().map_err(|error| format!("--on-path-timeout {error}"))?;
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

    fn cli(config: &mut ExecutionConfig, args: &[&str]) -> Result<(), String> {
        let mut opts = getopts::Options::new();
        add_cli(&mut opts);
        apply_cli(&opts.parse(args).map_err(|e| e.to_string())?, config)
    }

    #[test]
    fn separate_files_replace_only_their_own_tables_before_flags() {
        let directory = std::env::temp_dir();
        let path = directory.join(format!("merge-{}.toml", std::process::id()));
        let budgets = directory.join(format!("budgets-{}.toml", std::process::id()));
        std::fs::write(&path, "[path_merge]\nenabled=false\nstrategy='flat'").unwrap();
        std::fs::write(&budgets, "[execution_limits]\nmax_path_depth=19").unwrap();
        let mut config = ExecutionConfig::default();
        cli(
            &mut config,
            &[
                "--execution-limits-config",
                budgets.to_str().unwrap(),
                "--path-merge-config",
                path.to_str().unwrap(),
                "--path-merging",
            ],
        )
        .unwrap();
        assert_eq!(config.path_merge.enabled, Some(true));
        assert_eq!(config.path_merge.strategy, Some(MergeStrategy::Flat));
        assert_eq!(config.execution_limits.max_path_depth, Some(19));
        assert!(cli(&mut config, &["--execution-limits-config", path.to_str().unwrap()]).is_err());
        assert!(cli(&mut config, &["--path-merge-config", budgets.to_str().unwrap()]).is_err());
        std::fs::remove_file(path).unwrap();
        std::fs::remove_file(budgets).unwrap();
    }

    #[test]
    fn path_merge_cli_defaults_preserve_toml_and_override() {
        let mut limits = ExecutionConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert!(limits.path_merge.strategy.is_none());
        cli(&mut limits, &["--merge-strategy=flat"]).unwrap();
        assert_eq!(limits.path_merge.strategy, Some(MergeStrategy::Flat));
        cli(&mut limits, &[]).unwrap();
        cli(&mut limits, &["--merge-strategy=recursive"]).unwrap();
        assert_eq!(limits.path_merge.strategy, Some(MergeStrategy::Recursive));
        assert!(limits.path_merge.regions.is_none());
        for args in [
            ["--merge-strategy=bad"],
            ["--ordered-events=true"],
            ["--region-coi-query-slicing=true"],
            ["--region-incremental-choice-dag=true"],
        ] {
            assert!(cli(&mut limits, &args).is_err());
        }
    }
    #[test]
    fn path_merge_toml_and_cli_produce_the_same_execution_options() {
        let expected: ExecutionConfig = toml::from_str(
            r#"
[execution_limits.solver]
on_unknown = "dead"
no_smt = true

[path_merge]
strategy = "flat"

[path_merge.diagnostics]
query_dump_sites = ["f@1", "g@2"]
query_dump_dir = "queries"
"#,
        )
        .unwrap();
        let mut actual = ExecutionConfig::default();
        let args = [
            "--solver-on-unknown=dead",
            "--no-smt",
            "--merge-strategy=flat",
            "--query-dump-sites=f@1,g@2",
            "--query-dump-dir=queries",
        ];
        cli(&mut actual, &args).unwrap();

        assert_eq!(actual, expected);
        assert_eq!(RegionOptions::from_config(&actual), RegionOptions::from_config(&expected));
        let solver = isla_lib::smt::SolverOptions::from_config(&actual);
        assert_eq!(solver, isla_lib::smt::SolverOptions::from_config(&expected));
        assert_eq!(solver.on_unknown, isla_lib::config::PathFailureAction::Dead);
        assert!(solver.no_smt);
    }

    #[test]
    fn region_options_cli_rejects_retired_toggles() {
        let mut accepted = Vec::new();
        for (flag, value) in [
            ("arm-error-leaf", "=true"),
            ("arm-error-leaf", "=false"),
            ("region-bool-proof-rlimit", "=1"),
            ("partial-commit-finite-domain", "=true"),
            ("partial-commit-unknown-z3", "=true"),
            ("partial-commit-z3-timeout", "=true"),
            ("partial-commit-z3-resource-exhausted", "=true"),
            ("partial-commit-deferred-mode", "=true"),
            ("partial-commit-retry-operand", "=true"),
            ("partial-commit-prefix", "=true"),
            ("partial-commit-structure", "=true"),
            ("partial-commit-control", "=true"),
            ("merge-poison-slots", "=true"),
            ("merge-concrete-values", "=true"),
            ("defer-call-effect-checks", "=true"),
            ("symbolic-scalar-resolver", "=true"),
            ("region-defer-range-proofs", "=true"),
            ("region-defer-ctor-checks", "=true"),
            ("prune-constant-branches", "=true"),
            ("region-prefix-compact", "=true"),
            ("region-loop-fold-shapes", "=true"),
            ("width-closed-continuation", "=true"),
            ("finite-domain-enumeration", "=true"),
            ("bv-rewrite", ""),
            ("skip-branch-checks", ""),
            ("skip-bool-proofs", ""),
            ("no-smt-keep-bool-proofs", ""),
        ] {
            let mut limits = ExecutionConfig::default();
            match cli(&mut limits, &["--no-smt", &format!("--{flag}{value}")]) {
                Ok(()) => accepted.push(flag),
                Err(error) => {
                    assert_eq!(error, format!("Unrecognized option: '{flag}'"));
                    assert_eq!(limits, ExecutionConfig::default());
                }
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    }

    #[test]
    fn region_options_cli_rejects_removed_region_limits() {
        let mut limits = ExecutionConfig::default();
        for flag in ["region-step-budget", "region-max-merge-depth"] {
            let error = cli(&mut limits, &[&format!("--{flag}=7")]).unwrap_err();
            assert_eq!(error, format!("Unrecognized option: '{flag}'"));
            assert_eq!(limits, ExecutionConfig::default());
        }
    }

    #[test]
    fn removed_scalar_domain_persist_switch_rejects_toml_and_cli() {
        let error = toml::from_str::<ExecutionConfig>("[path_merge]\nscalar_domain_persist=false").unwrap_err();
        assert!(error.to_string().contains("unknown field `scalar_domain_persist`"));
        let mut limits = ExecutionConfig::default();
        let error = cli(&mut limits, &["--scalar-domain-persist=false"]).unwrap_err();
        assert!(error.contains("scalar-domain-persist"));
    }

    #[test]
    fn region_options_cli_defaults_and_boolean_overrides() {
        let mut limits = ExecutionConfig::default();
        cli(&mut limits, &[]).unwrap();
        assert_eq!(limits, ExecutionConfig::default());
        for option in PATH_MERGE_CLI {
            let PathMergeCli::Value { flag, hint: "true|false", implicit_value: None, toml_key, .. } = option else {
                continue;
            };
            let (section, key) = toml_key.rsplit_once('.').unwrap();
            let config = |value| -> ExecutionConfig { toml::from_str(&format!("[{section}]\n{key}={value}")).unwrap() };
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
    fn region_options_cli_lazy_scope_preserves_and_overrides_toml() {
        let value: toml::Value = "[path_merge]\nlazy_z3_scope=true\ndefer_exit_check=true".parse().unwrap();
        let mut limits: ExecutionConfig = value.try_into().unwrap();
        cli(&mut limits, &[]).unwrap();
        assert!(limits.path_merge.lazy_z3_scope);
        cli(&mut limits, &["--region-lazy-z3-scope=false"]).unwrap();
        assert!(!limits.path_merge.lazy_z3_scope);
        assert!(limits.path_merge.defer_exit_check, "CLI仅覆盖指定字段");
        let mut enabled = ExecutionConfig::default();
        cli(&mut enabled, &["--region-lazy-z3-scope=true"]).unwrap();
        assert!(enabled.path_merge.lazy_z3_scope);
        assert!(enabled.path_merge.defer_exit_check && enabled.path_merge.witness_eval);
        for value in ["1", "0", "TRUE", "", "yes"] {
            assert!(cli(&mut limits, &[&format!("--region-lazy-z3-scope={value}")]).is_err());
        }
    }

    #[test]
    fn region_options_cli_values_override_toml_and_validate() {
        let mut limits = ExecutionConfig::default();
        cli(
            &mut limits,
            &[
                "--query-dump-sites=f@1,g@2",
                "--query-dump-dir=queries",
                "--same-context-sites=f@1",
                "--obligation-dump-dir=obligations",
            ],
        )
        .unwrap();
        let options = RegionOptions::from_config(&limits);
        assert_eq!(options.query_dump_sites, ["f@1", "g@2"]);
        assert_eq!(options.same_context_sites, ["f@1"]);
        assert_eq!(options.query_dump_dir.as_deref(), Some(std::path::Path::new("queries")));
        assert_eq!(options.obligation_dump_dir.as_deref(), Some(std::path::Path::new("obligations")));
        cli(&mut limits, &["--query-dump-sites=", "--same-context-sites="]).unwrap();
        assert!(limits.path_merge.diagnostics.query_dump_sites.is_empty());
        for value in [
            "--region-defer-exit-check=1",
            "--query-dump-dir=",
            "--obligation-dump-dir=",
            "--query-dump-sites=a",
            "--query-dump-sites=a,,b",
            "--same-context-sites=a,b,c",
        ] {
            assert!(cli(&mut ExecutionConfig::default(), &[value]).is_err(), "{value}");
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
        let mut limits = ExecutionConfig::default();
        assert_eq!(limits.execution_limits.solver.on_unknown, PathFailureAction::Panic);
        let legacy = toml::from_str::<ExecutionConfig>("[execution_limits.solver]\non_unknown='error'").unwrap_err();
        assert!(legacy.to_string().contains("panic"), "{legacy}");
        let legacy_cli = apply_cli(&parse(&["--solver-on-unknown=error"]), &mut limits).unwrap_err();
        assert!(legacy_cli.contains("panic"), "{legacy_cli}");
        assert!(apply_cli(&parse(&["--solver-on-unknown=ignore"]), &mut limits).is_err());
        apply_cli(&parse(&["--solver-on-unknown=dead"]), &mut limits).unwrap();
        assert_eq!(limits.execution_limits.solver.on_unknown, PathFailureAction::Dead);
        assert!(toml::from_str::<ExecutionConfig>("[path_merge]\non_unknown='error'").is_err());
        assert!(toml::from_str::<ExecutionConfig>("[execution_limits.solver]\non_unknown='ignore'").is_err());
    }

    #[test]
    fn path_timeout_policy_uses_execution_limits_and_cli_override() {
        use isla_lib::config::PathFailureAction;
        assert_eq!(ExecutionConfig::default().execution_limits.on_path_timeout, PathFailureAction::Panic);
        let mut limits = toml::from_str::<ExecutionConfig>("[execution_limits]\non_path_timeout='dead'").unwrap();
        assert_eq!(limits.execution_limits.on_path_timeout, PathFailureAction::Dead);
        apply_cli(&parse(&["--on-path-timeout=panic"]), &mut limits).unwrap();
        assert_eq!(limits.execution_limits.on_path_timeout, PathFailureAction::Panic);
        assert_eq!(limits.execution_limits.solver.on_unknown, PathFailureAction::Panic);
        assert!(apply_cli(&parse(&["--on-path-timeout=ignore"]), &mut limits).is_err());
    }

    #[test]
    fn no_smt_cli_preserves_toml_and_supports_bare_and_false() {
        let toml = toml::from_str::<ExecutionConfig>("[execution_limits.solver]\nno_smt=true").unwrap();
        let mut limits = toml.clone();
        apply_cli(&parse(&[]), &mut limits).unwrap();
        assert_eq!(limits, toml);
        apply_cli(&parse(&["--no-smt=false"]), &mut limits).unwrap();
        assert_eq!(RegionOptions::from_config(&limits), RegionOptions::default());
        apply_cli(&parse(&["--no-smt"]), &mut limits).unwrap();
        assert_eq!(limits, toml);
        assert!(apply_cli(&parse(&["--no-smt=1"]), &mut limits).is_err());
    }

    #[test]
    fn no_smt_cli_rejects_unsafe_modes() {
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
