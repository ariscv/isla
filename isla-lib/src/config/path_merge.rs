//! 路径合并的全局参数、局部规则与只读诊断。
use serde::{Deserialize, Deserializer};
use std::path::PathBuf;
use toml::Value;

use super::{
    allowed_table_keys, parse_merge_enumeration, required_u32, sample_bias, source_region_spec,
    validate_merge_policy_conflicts, zencode, BranchRegionLimitConfig, ExecutionLimitsConfig, MergeEnumerationConfig,
    MergeMode, MergePolicyConfig, MergePolicySelectorConfig, RegionForkLimitConfig,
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

fn cli_sites(_: &str, text: &str) -> Result<Vec<String>, String> {
    Ok(if text.is_empty() { Vec::new() } else { text.split(',').map(str::to_owned).collect() })
}

fn cli_nonnegative<T: std::str::FromStr>(flag: &str, text: &str) -> Result<T, String> {
    if !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()) {
        if let Ok(value) = text.parse() {
            return Ok(value);
        }
    }
    Err(format!("--{flag} 必须是范围内的非负整数"))
}

fn cli_memory_budget(flag: &str, text: &str) -> Result<u64, String> {
    let error = || format!("--{flag} 必须是范围内的非负整数，可带 K/M/G/T 后缀（如 32G）");
    let (digits, unit) = match text.as_bytes().last().map(u8::to_ascii_uppercase) {
        Some(unit @ (b'K' | b'M' | b'G' | b'T')) => (&text[..text.len() - 1], unit),
        _ => (text, b'M'),
    };
    let magnitude: u64 = cli_nonnegative(flag, digits).map_err(|_| error())?;
    match unit {
        b'K' => Ok(magnitude.div_ceil(1024)),
        b'M' => Ok(magnitude),
        b'G' => magnitude.checked_mul(1024).ok_or_else(error),
        b'T' => magnitude.checked_mul(1024 * 1024).ok_or_else(error),
        _ => unreachable!(),
    }
}

define_path_merge_fields! {
    SolverConfig at (solver) {
        config {
            model_timeout_ms: Option<std::num::NonZeroU64> = None,
                "isarch 终值重解的单次时限（毫秒）。省略时沿用已有时限。";
        }
        region {
        }
        solver {
            on_unknown: PathFailureAction = PathFailureAction::Panic,
                "路径的 Z3 未判定、超时或资源耗尽的处置，缺省 panic"
                => value("solver-on-unknown", "panic|dead", None, |flag, text: &str| {
                    text.parse().map_err(|error| format!("--{flag} {error}"))
                });
        }
        shared {
            no_smt as no_smt: bool = false,
                "不调用 SMT check，仅构造未认证候选。裸 flag 等于 true，缺省关闭"
                => boolean("no-smt", "true");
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

    #[derive(Copy)]
    PathMergeMemoryConfig at (path_merge.memory) {
        config {
            budget_mb: u64 = 0, "主动回收的 Z3 内存目标，单位 MiB，0 关闭主动压降"
                => value("z3-memory-budget", "size", None, cli_memory_budget);
            cache_idle_ms: u64 = 1000, "远端臂缓存的空闲回收阈值，单位毫秒"
                => value("z3-cache-idle-ms", "ms", None, cli_nonnegative);
            cache_jobs: usize = 128, "远端臂缓存的回收轮换阈值，单位为臂数，0 表示每臂轮换"
                => value("z3-cache-jobs", "n", None, cli_nonnegative);
            trim_interval_secs: u64 = 60, "进程堆回收最小间隔，单位秒"
                => value("z3-trim-interval-secs", "s", None, cli_nonnegative);
        }
        region {}
        solver {}
        shared {}
    }


    PathMergeConfig at (path_merge) {
        config {
            strategy: Option<super::MergeStrategy> = None, "区域组织者，缺省 recursive"
                => value("merge-strategy", "recursive|flat", None, |_, text: &str| text.parse().map(Some));
            enabled: Option<bool> = None, "启用自适应区域路径合并（省略时沿用入口缺省）"
                => toggle("path-merging", "no-path-merging", "关闭区域路径合并");
            diagnostics: PathMergeDiagnostics = Default::default(), "路径合并只读诊断。";
            regions: Option<Vec<PathMergeRegionConfig>> = None, "按源代码区域或函数指定的局部规则。";
            #[serde(deserialize_with = "deserialize_enumeration")]
            enumeration: Option<MergeEnumerationConfig> = None, "合并终态的枚举配置。";
        }
        region {
            defer_exit_check: bool = false, "延迟区域出口检查。缺省关闭"
                => boolean("region-defer-exit-check");
            arm_error_leaf: bool = false, "保留带到达条件的臂内执行错误。缺省关闭"
                => boolean("arm-error-leaf");
            lazy_z3_scope: bool = false, "延迟 Z3 条件作用域。缺省关闭，仅在延迟出口检查内生效，可能增加内存占用"
                => boolean("region-lazy-z3-scope");
            witness_eval: bool = false, "完整前提见证求值。缺省关闭"
                => boolean("region-witness-eval");
        }
        solver {
            memory: PathMergeMemoryConfig = Default::default(), "Z3 内存水位和回收参数。";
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

    pub fn validate(&self) -> Result<(), String> {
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
