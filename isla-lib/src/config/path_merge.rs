//! 路径合并的全局参数、局部规则与只读诊断。
use serde::{Deserialize, Deserializer};
use std::path::PathBuf;
use toml::Value;

use super::{
    allowed_table_keys, parse_merge_enumeration, parse_region_step_budget, required_u32, sample_bias,
    source_region_spec, validate_merge_policy_conflicts, zencode, BranchRegionLimitConfig, ExecutionLimitsConfig,
    MergeEnumerationConfig, MergeMode, MergePolicyConfig, MergePolicySelectorConfig, RegionForkLimitConfig,
};
use crate::source_loc::SourceRegionSpec;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum PathFailureAction {
    #[default]
    Panic,
    Dead,
}

impl std::str::FromStr for PathFailureAction {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "panic" => Ok(Self::Panic),
            "dead" => Ok(Self::Dead),
            "error" => Err("error 已删除，请改用 panic".into()),
            _ => Err("必须为 panic 或 dead".into()),
        }
    }
}

impl<'de> Deserialize<'de> for PathFailureAction {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        String::deserialize(deserializer)?.parse().map_err(serde::de::Error::custom)
    }
}

/// 命令行参数的取值方式。库提供字段和解析，入口负责注册参数。
pub enum PathMergeCli {
    Value {
        flag: &'static str,
        help: &'static str,
        hint: &'static str,
        implicit_value: Option<&'static str>,
        toml_key: &'static str,
        apply: fn(&mut ExecutionLimitsConfig, &str) -> Result<(), String>,
    },
    Toggle {
        enable: &'static str,
        disable: &'static str,
        help: &'static str,
        disable_help: &'static str,
        conflict: &'static str,
        set: fn(&mut ExecutionLimitsConfig, bool),
    },
}

macro_rules! path_merge_cli {
    (($($path:ident).+), $field:ident, $help:literal, value($flag:literal, $hint:literal, $implicit:expr, $parse:expr)) => {
        PathMergeCli::Value {
            flag: $flag,
            help: $help,
            hint: $hint,
            implicit_value: $implicit,
            toml_key: concat!($(stringify!($path), ".",)* stringify!($field)),
            apply: |limits, text| {
                let value: Result<_, String> = ($parse)($flag, text);
                limits.$($path).+.$field = value?;
                Ok(())
            },
        }
    };
    ($path:tt, $field:ident, $help:literal, boolean($flag:literal)) => {
        path_merge_cli!($path, $field, $help, value($flag, "true|false", None, cli_bool))
    };
    ($path:tt, $field:ident, $help:literal, boolean($flag:literal, $implicit:literal)) => {
        path_merge_cli!($path, $field, $help, value($flag, "true|false", Some($implicit), cli_bool))
    };
    (($($path:ident).+), $field:ident, $help:literal, toggle($enable:literal, $disable:literal, $disable_help:literal)) => {
        PathMergeCli::Toggle {
            enable: $enable,
            disable: $disable,
            help: $help,
            disable_help: $disable_help,
            conflict: concat!("--", $enable, " 与 --", $disable, " 不能同时使用"),
            set: |limits, enabled| limits.$($path).+.$field = Some(enabled),
        }
    };
}

macro_rules! config_field {
    ($limits:ident, ($($path:ident).+), $field:ident) => { $limits.$($path).+.$field };
}

// 每组对应一张 TOML 表。region 和 solver 分别投影到对应的运行时快照，
// shared 同时投影到两者。CLI 声明可省略，表示该字段只能从配置覆盖。
macro_rules! define_path_merge_fields {
    ($(
        $(#[$derive:meta])*
        $table:ident at $path:tt {
            config {
                $($(#[$attr:meta])* $field:ident: $ty:ty = $default:expr, $help:literal
                    $(=> $cli:ident($($args:tt)*))?;)*
            }
            region {
                $($region:ident: $region_ty:ty = $region_default:expr, $region_help:literal
                    $(=> $region_cli:ident($($region_args:tt)*))?;)*
            }
            solver {
                $($solver:ident: $solver_ty:ty = $solver_default:expr, $solver_help:literal
                    $(=> $solver_cli:ident($($solver_args:tt)*))?;)*
            }
            shared {
                $($shared:ident as $solver_name:ident: $shared_ty:ty = $shared_default:expr, $shared_help:literal
                    $(=> $shared_cli:ident($($shared_args:tt)*))?;)*
            }
        }
    )*) => {
        $(
            $(#[$derive])*
            #[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
            #[serde(default, deny_unknown_fields)]
            pub struct $table {
                $($(#[$attr])* #[doc = $help] pub $field: $ty,)*
                $(#[doc = $region_help] pub $region: $region_ty,)*
                $(#[doc = $solver_help] pub $solver: $solver_ty,)*
                $(#[doc = $shared_help] pub $shared: $shared_ty,)*
            }

            impl Default for $table {
                fn default() -> Self {
                    Self {
                        $($field: $default,)*
                        $($region: $region_default,)*
                        $($solver: $solver_default,)*
                        $($shared: $shared_default,)*
                    }
                }
            }
        )*

        #[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
        #[serde(default, deny_unknown_fields)]
        pub struct RegionOptions {
            $($(#[doc = $region_help] pub $region: $region_ty,)*
              $(#[doc = $shared_help] pub $shared: $shared_ty,)*)*
        }

        impl RegionOptions {
            /// 只保留执行前冻结的运行时快照。
            pub fn from_config(limits: &ExecutionLimitsConfig) -> Self {
                Self {
                    $($($region: config_field!(limits, $path, $region).clone(),)*
                      $($shared: config_field!(limits, $path, $shared),)*)*
                }
            }
        }

        /// 求解器的运行时快照。
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct SolverOptions {
            $($(#[doc = $solver_help] pub $solver: $solver_ty,)*
              $(#[doc = $shared_help] pub $solver_name: $shared_ty,)*)*
        }

        impl SolverOptions {
            pub fn from_config(limits: &ExecutionLimitsConfig) -> Self {
                Self {
                    $($($solver: config_field!(limits, $path, $solver),)*
                      $($solver_name: config_field!(limits, $path, $shared),)*)*
                }
            }
        }

        impl Default for SolverOptions {
            fn default() -> Self {
                Self::from_config(&ExecutionLimitsConfig::default())
            }
        }

        pub const PATH_MERGE_CLI: &[PathMergeCli] = &[
            $($($(path_merge_cli!($path, $field, $help, $cli($($args)*)),)?)*
              $($(path_merge_cli!($path, $region, $region_help, $region_cli($($region_args)*)),)?)*
              $($(path_merge_cli!($path, $solver, $solver_help, $solver_cli($($solver_args)*)),)?)*
              $($(path_merge_cli!($path, $shared, $shared_help, $shared_cli($($shared_args)*)),)?)*)*
        ];
    };
}

fn cli_bool(flag: &str, text: &str) -> Result<bool, String> {
    text.parse().map_err(|_| format!("--{flag} 必须是 true 或 false"))
}

fn cli_integer(flag: &str, text: &str) -> Result<i64, String> {
    text.parse().map_err(|_| format!("--{flag} 必须为整数"))
}

fn cli_step_budget(flag: &str, text: &str) -> Result<Option<i64>, String> {
    let value = cli_integer(flag, text)?;
    parse_region_step_budget(value)?;
    Ok(Some(value))
}

fn cli_sites(_: &str, text: &str) -> Result<Vec<String>, String> {
    Ok(if text.is_empty() { Vec::new() } else { text.split(',').map(str::to_owned).collect() })
}

define_path_merge_fields! {
    SolverConfig at (solver) {
        config {
            model_timeout_ms: Option<std::num::NonZeroU64> = None,
                "isarch 终值重解的单次时限（毫秒）。省略时沿用已有时限。";
        }
        region {
            bool_proof_rlimit: u32 = 0, "可选布尔证明资源上限，0 不限。缺省 0"
                => value("region-bool-proof-rlimit", "u32", None, |flag, text: &str| {
                    text.parse().map_err(|_| format!("--{flag} 必须是非负32位整数"))
                });
        }
        solver {
            on_unknown: PathFailureAction = PathFailureAction::Panic,
                "路径的 Z3 未判定、超时或资源耗尽的处置，缺省 panic"
                => value("solver-on-unknown", "panic|dead", None, |flag, text: &str| {
                    text.parse().map_err(|error| format!("--{flag} {error}"))
                });
        }
        shared {
            bv_rewrite as bv_rewrite: crate::smt::rewrite::BvRewrite = Default::default(),
                "通用等价改写，缺省启用全部规则，false 关闭"
                => value("bv-rewrite", "true|false|规则名列表", Some("true"),
                    |_, text| crate::smt::rewrite::BvRewrite::parse(text));
            skip_branch_checks as skip_branch_checks: bool = false,
                "跳过分支可行性查询，保留完整候选守卫。裸 flag 等于 true，缺省关闭"
                => boolean("skip-branch-checks", "true");
            skip_bool_proofs as skip_bool_proofs: bool = false,
                "跳过可选布尔恒值证明。裸 flag 等于 true，缺省关闭"
                => boolean("skip-bool-proofs", "true");
            no_smt as no_smt: bool = false,
                "不调用 SMT check，仅构造未认证候选。裸 flag 等于 true，缺省关闭"
                => boolean("no-smt", "true");
            no_smt_keep_bool_proofs as keep_bool_proofs: bool = false,
                "无 SMT 模式下只恢复可选布尔恒值证明。裸 flag 等于 true，缺省关闭"
                => boolean("no-smt-keep-bool-proofs", "true");
        }
    }

    PathMergeDiagnostics at (path_merge.diagnostics) {
        config {}
        region {
            witness_shadow: bool = false, "见证影子诊断。缺省关闭"
                => boolean("region-witness-shadow");
            witness_local_shadow: bool = false, "局部见证补全影子诊断。缺省关闭"
                => boolean("region-witness-local-shadow");
            bool_proof_profile: bool = false, "可选布尔证明资源统计。缺省关闭"
                => boolean("region-bool-proof-profile");
            progress: bool = false, "区域步数和查询进度诊断。缺省关闭"
                => boolean("region-progress");
            native_snapshot: bool = false, "原生查询快照。缺省关闭"
                => boolean("region-native-snapshot");
            call_census: bool = false, "有界函数调用统计。缺省关闭"
                => boolean("call-census");
            probe_round_cost: bool = false, "逐轮成本分账。缺省关闭"
                => boolean("probe-round-cost");
            probe_query_timings: bool = false, "有界逐查询计时。缺省关闭"
                => boolean("probe-query-timings");
            query_dump_sites: Vec<String> = Vec::new(), "查询导出位置。逗号分隔，空串清空"
                => value("query-dump-sites", "sites", None, cli_sites);
            same_context_sites: Vec<String> = Vec::new(), "同 Context 配对位置，最多两个。空串清空"
                => value("same-context-sites", "sites", None, cli_sites);
            query_dump_dir: Option<PathBuf> = None, "查询 SMT2 导出目录"
                => value("query-dump-dir", "path", None, |_, text| Ok(Some(PathBuf::from(text))));
            obligation_dump_dir: Option<PathBuf> = None, "断言义务诊断导出目录"
                => value("obligation-dump-dir", "path", None, |_, text| Ok(Some(PathBuf::from(text))));
        }
        solver {}
        shared {}
    }

    PathMergeSolverConfig at (path_merge.solver) {
        config {}
        region {
            arm_error_batch_size: std::num::NonZeroUsize = std::num::NonZeroUsize::new(64).unwrap(),
                "每个求解器最多认证的错误叶数，批满释放 Z3 内部状态。";
        }
        solver {}
        shared {}
    }

    #[derive(Copy)]
    PathMergeParallelConfig at (path_merge.parallel) {
        config {
            min_arm_instructions: usize = 32, "区域内的 IR 指令数加直接被调函数的大小，0 关闭门槛。";
            arm_cost_ratio_percent: u32 = 200, "B 正文至少达到入口与导入 CPU 的百分比。0 关闭自适应门槛。";
            min_error_leaves: std::num::NonZeroUsize = std::num::NonZeroUsize::new(isize::MAX as usize).unwrap(),
                "开始并行认证的错误叶数。缺省 isize::MAX，实际走串行认证。";
        }
        region {}
        solver {}
        shared {}
    }

    PathMergeConfig at (path_merge) {
        config {
            solver: PathMergeSolverConfig = Default::default(), "路径合并求解参数。";
            strategy: Option<super::MergeStrategy> = None, "区域组织者，缺省 recursive"
                => value("merge-strategy", "recursive|flat", None, |_, text: &str| text.parse().map(Some));
            ordered_events: Option<bool> = None, "两种组织者共用的访问偏序设置，缺省 false"
                => value("ordered-events", "true|false", None, |flag, text| cli_bool(flag, text).map(Some));
            enabled: Option<bool> = None, "启用自适应区域路径合并（省略时沿用入口缺省）"
                => toggle("path-merging", "no-path-merging", "关闭区域路径合并");
            arms_as_tasks: bool = false, "区域臂和根错误叶认证可使用空闲线程，缺省关闭。";
            parallel: PathMergeParallelConfig = Default::default(), "区域臂并行参数。";
            max_fragments: Option<i64> = None, "区域因局部汇合失败可保留的片段上限。缺省或 -1 不限。";
            merge_poison_slots: bool = true, "只消除已证明不可观察的局部未初始化槽位或载荷。缺省开启"
                => boolean("merge-poison-slots");
            step_budget: Option<i64> = None, "区域合并步数预算，缺省或 -1 不限"
                => value("region-step-budget", "<正整数|-1>", None, cli_step_budget);
            merge_concrete_values: bool = true, "用守卫保留不同的具体字符串和机器整数。缺省开启"
                => boolean("merge-concrete-values");
            defer_call_effect_checks: bool = true, "在实际到达指令时检查普通被调函数的传递效应。缺省开启"
                => boolean("defer-call-effect-checks");
            diagnostics: PathMergeDiagnostics = Default::default(), "路径合并只读诊断。";
            regions: Option<Vec<PathMergeRegionConfig>> = None, "按源代码区域或函数指定的局部规则。";
            #[serde(deserialize_with = "deserialize_enumeration")]
            enumeration: Option<MergeEnumerationConfig> = None, "合并终态的枚举配置。";
        }
        region {
            max_merge_depth: Option<i64> = None, "区域嵌套上限，缺省或 -1 不限"
                => value("region-max-merge-depth", "正整数|-1", None, |flag, text| cli_integer(flag, text).map(Some));
            symbolic_scalar_resolver: bool = true, "按当前臂的定义和断言解析符号标量。缺省开启"
                => boolean("symbolic-scalar-resolver");
            defer_range_proofs: bool = true, "延后推演时，范围证明转为出口待证义务。缺省开启"
                => boolean("region-defer-range-proofs");
            defer_ctor_checks: bool = true, "延后推演时，构造子解包标签转为出口待证义务。缺省开启"
                => boolean("region-defer-ctor-checks");
            defer_exit_check: bool = false, "延迟区域出口检查。缺省关闭"
                => boolean("region-defer-exit-check");
            partial_commit_finite_domain: bool = true, "嵌套区域遇到有限域推导不足时在外层保留两个片段。缺省开启"
                => boolean("partial-commit-finite-domain");
            partial_commit_unknown_z3: bool = true, "嵌套区域遇到 Z3 未判定时在外层保留两个片段。缺省开启"
                => boolean("partial-commit-unknown-z3");
            partial_commit_z3_timeout: bool = true, "嵌套区域遇到 Z3 超时时在外层保留两个片段。缺省开启"
                => boolean("partial-commit-z3-timeout");
            partial_commit_z3_resource_exhausted: bool = true, "嵌套区域遇到 Z3 资源耗尽时在外层保留两个片段。缺省开启"
                => boolean("partial-commit-z3-resource-exhausted");
            partial_commit_deferred_mode: bool = true, "嵌套区域遇到延后模式限制时在外层保留两个片段。缺省开启"
                => boolean("partial-commit-deferred-mode");
            partial_commit_retry_operand: bool = true, "操作数重试有互补守卫时在区域臂内分片。缺省开启"
                => boolean("partial-commit-retry-operand");
            partial_commit_prefix: bool = true, "在当前区域保留已经验证的执行前缀。缺省开启"
                => boolean("partial-commit-prefix");
            partial_commit_structure: bool = true, "在区域结构屏障处保存前缀。缺省开启"
                => boolean("partial-commit-structure");
            partial_commit_state_effect: bool = true, "在状态效应执行前保存前缀。缺省开启"
                => boolean("partial-commit-state-effect");
            partial_commit_control: bool = true, "在可恢复的控制指令前保存前缀。缺省开启"
                => boolean("partial-commit-control");
            prune_constant_branches: bool = true, "分支入口识别布尔恒值。缺省开启"
                => boolean("prune-constant-branches");
            arm_error_leaf: bool = false, "保留带到达条件的臂内执行错误。缺省关闭"
                => boolean("arm-error-leaf");
            lazy_z3_scope: bool = false, "延迟 Z3 条件作用域。缺省关闭，仅在延迟出口检查内生效，可能增加内存占用"
                => boolean("region-lazy-z3-scope");
            witness_eval: bool = false, "完整前提见证求值。缺省关闭"
                => boolean("region-witness-eval");
            prefix_compact: bool = true, "迭代边界前缀固化并压缩已完成轮次的记录和逻辑臂。缺省开启"
                => boolean("region-prefix-compact");
            loop_fold_shapes: bool = true, "扩展循环逐轮折叠形状。缺省开启"
                => boolean("region-loop-fold-shapes");
            width_closed_continuation: bool = true, "跨纯包装调用后恢复定长汇合。缺省开启"
                => boolean("width-closed-continuation", "true");
        }
        solver {
            incremental_choice_dag: bool = false, "在当前臂复用增量选择图。缺省关闭"
                => boolean("region-incremental-choice-dag");
            coi_query_slicing: bool = false, "使用约束依赖切片检查分支和出口可行性。缺省关闭"
                => boolean("region-coi-query-slicing");
            finite_domain_enumeration: bool = true, "需要具体值时按精确有限域枚举。缺省开启"
                => boolean("finite-domain-enumeration");
            finite_domain_ground_eval: bool = true, "使用 Isla 求值检查全为具体值的有限域候选。缺省开启。";
        }
        shared {}
    }
}

impl PathMergeConfig {
    pub fn policies(&self) -> Vec<MergePolicyConfig> {
        self.regions
            .iter()
            .flatten()
            .filter_map(|rule| match rule {
                PathMergeRegionConfig::MergePolicy(rule) => Some(rule.clone()),
                _ => None,
            })
            .collect()
    }

    pub fn fragment_limit(&self) -> Result<Option<usize>, String> {
        match self.max_fragments {
            None | Some(-1) => Ok(None),
            Some(value) if value > 0 => usize::try_from(value)
                .map(Some)
                .map_err(|_| "execution_limits.path_merge.max_fragments 超出 usize 范围".into()),
            _ => Err("execution_limits.path_merge.max_fragments 必须为正整数或 -1（不限）".into()),
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        self.fragment_limit()?;
        if let Some(value) = self.step_budget {
            parse_region_step_budget(value)?;
        }
        if self.regions.as_ref().is_some_and(Vec::is_empty) {
            return Err("execution_limits.path_merge.regions 不能为空".into());
        }
        validate_merge_policy_conflicts(&self.policies())
    }
}

/// 显式 kind 保留四种旧规则的独立语义；不由缺失字段猜测类别。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathMergeRegionConfig {
    LimitFilter(SourceRegionSpec),
    BranchLimit(BranchRegionLimitConfig),
    ForkLimit(RegionForkLimitConfig),
    MergePolicy(MergePolicyConfig),
}

impl<'de> Deserialize<'de> for PathMergeRegionConfig {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = Value::deserialize(deserializer)?;
        parse_region(&value).map_err(serde::de::Error::custom)
    }
}

fn parse_region(value: &Value) -> Result<PathMergeRegionConfig, String> {
    let root = "execution_limits.path_merge.regions";
    let table = value.as_table().ok_or_else(|| format!("{root} 项必须是 TOML table"))?;
    let coordinates = ["file", "start_line", "start_column", "end_line", "end_column"];
    let mut allowed = vec!["kind"];
    let kind = table.get("kind").and_then(Value::as_str).ok_or_else(|| format!("{root}.kind 是必填字符串"))?;
    allowed.extend(coordinates);
    match kind {
        "limit_filter" => {}
        "branch_limit" => allowed.push("max_forks_per_branch"),
        "fork_limit" => allowed.extend(["max_forks_per_region", "sample_bias", "sample_bias_direction"]),
        "merge_policy" => allowed.extend(["mode", "function"]),
        _ => return Err(format!("{root}.kind 必须是 limit_filter、branch_limit、fork_limit 或 merge_policy")),
    }
    allowed_table_keys(table, root, &allowed)?;
    Ok(match kind {
        "limit_filter" => PathMergeRegionConfig::LimitFilter(source_region_spec(table, root)?),
        "branch_limit" => PathMergeRegionConfig::BranchLimit(BranchRegionLimitConfig {
            max_forks_per_branch: required_u32(table, "max_forks_per_branch", root)?,
            region: source_region_spec(table, root)?,
        }),
        "fork_limit" => PathMergeRegionConfig::ForkLimit(RegionForkLimitConfig {
            max_forks_per_region: required_u32(table, "max_forks_per_region", root)?,
            sample_bias: sample_bias(table, root)?,
            region: source_region_spec(table, root)?,
        }),
        "merge_policy" => {
            let mode = match table.get("mode").and_then(Value::as_str) {
                Some("force") => MergeMode::Force,
                Some("adaptive") => MergeMode::Adaptive,
                Some("off") => MergeMode::Off,
                _ => return Err(format!("{root}.mode 必须是 force、adaptive 或 off")),
            };
            let selector = if let Some(function) = table.get("function") {
                if coordinates.iter().any(|key| table.contains_key(*key)) {
                    return Err(format!("{root} 的 function 与源码区域必须二选一"));
                }
                let function = function
                    .as_str()
                    .filter(|name| !name.is_empty())
                    .ok_or_else(|| format!("{root}.function 必须是非空字符串"))?;
                MergePolicySelectorConfig::Function(zencode::encode(function))
            } else {
                MergePolicySelectorConfig::Region(source_region_spec(table, root)?)
            };
            PathMergeRegionConfig::MergePolicy(MergePolicyConfig { mode, selector })
        }
        _ => unreachable!("kind 已校验"),
    })
}

fn deserialize_enumeration<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<MergeEnumerationConfig>, D::Error> {
    let value = Value::deserialize(deserializer)?;
    let mut table = toml::value::Table::new();
    table.insert("enumeration".into(), value);
    parse_merge_enumeration(&table).map_err(serde::de::Error::custom)
}
