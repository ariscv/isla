use super::ExecutionLimits;
use crate::config::{ExecutionConfig, MergeMode, MergePolicySelectorConfig, PathMergeConfig};
use crate::ir::{Name, Symtab};
use crate::source_loc::{SourceLoc, SourceRegion};
use std::sync::Arc;

#[derive(Clone, Debug)]
enum MergePolicySelector {
    // 未解析的函数规则仍保留；执行前由配置的 validate_merge_policy 返回明确错误。
    Function(Option<Name>),
    Region(SourceRegion),
}

#[derive(Clone, Debug)]
struct MergePolicy {
    /// 保留 TOML 原始序号，未解析区域不能压缩后续规则的诊断/统计编号。
    index: usize,
    mode: MergeMode,
    selector: MergePolicySelector,
}

#[derive(Clone, Debug, Default)]
pub struct PathMergeOptions {
    pub path_merging: bool,
    pub merge_strategy: crate::config::MergeStrategy,
    /// 启用断言死端过滤、重新声明槽位活跃性和含回边区域推演。
    pub region_loop_analysis: bool,
    pub merge_enumeration: crate::config::MergeEnumerationConfig,
    /// 缓存即使暂不枚举，也必须保存纯计算定义来源。
    pub collect_merge_definitions: bool,
    merge_policy: Vec<MergePolicy>,
}

impl PathMergeOptions {
    pub(super) fn uses_arm_workers(&self) -> bool {
        (self.path_merging || self.merge_policy.iter().any(|rule| rule.mode == MergeMode::Adaptive))
            && self.can_schedule_slices()
    }

    pub(super) fn can_schedule_slices(&self) -> bool {
        // Force 的失败必须基于 A 提升初值后的真实前态。
        !self.has_force_merge_policy()
    }

    pub fn from_config(config: &PathMergeConfig, symtab: &Symtab) -> Self {
        let mut options = Self::default();
        if let Some(value) = config.strategy {
            options.merge_strategy = value;
        }
        if let Some(value) = config.enabled {
            options.path_merging = value;
        }
        if let Some(enumeration) = &config.enumeration {
            options.merge_enumeration = enumeration.clone();
        }
        let rules = config.policies();
        // 未指定全局开关时仍可按局部规则合并。显式关闭则禁用所有规则。
        if config.enabled != Some(false) && !rules.is_empty() {
            options.merge_policy = rules
                .iter()
                .enumerate()
                .filter_map(|(index, rule)| {
                    let selector = match &rule.selector {
                        MergePolicySelectorConfig::Function(function) => {
                            MergePolicySelector::Function(symtab.get(function))
                        }
                        MergePolicySelectorConfig::Region(spec) => {
                            MergePolicySelector::Region(spec.resolve(symtab.files())?)
                        }
                    };
                    Some(MergePolicy { index, mode: rule.mode, selector })
                })
                .collect();
        }

        options
    }

    pub(super) fn has_force_merge_policy(&self) -> bool {
        self.merge_policy.iter().any(|rule| rule.mode == MergeMode::Force)
    }

    /// 返回分支点的配置策略：源码区域 > 当前函数 > 推演区域继承值 > 全局默认。
    /// 多个区域命中时按行列坐标跨度选最小者；同跨度的交叉区域按起止坐标稳定排序。
    /// 此查询只描述策略，不启用合并；执行前须调用配置的 validate_merge_policy。
    pub fn merge_mode(&self, function: Name, location: SourceLoc, inherited: Option<MergeMode>) -> MergeMode {
        self.merge_rule(function, location).map(|(_, mode)| mode).or(inherited).unwrap_or(if self.path_merging {
            MergeMode::Adaptive
        } else {
            MergeMode::Off
        })
    }

    /// 返回显式命中规则的序号及策略，供继承冲突和致命诊断读取。
    pub fn merge_rule(&self, function: Name, location: SourceLoc) -> Option<(usize, MergeMode)> {
        self.merge_policy
            .iter()
            .filter_map(|rule| {
                let MergePolicySelector::Region(region) = rule.selector else { return None };
                if !region.selects_ir_location(location) {
                    return None;
                }
                let start = (u64::from(region.start().0) << 16) | u64::from(region.start().1);
                let end = (u64::from(region.end().0) << 16) | u64::from(region.end().1);
                Some(((end - start, region.start(), region.end()), (rule.index, rule.mode)))
            })
            .min_by_key(|entry| entry.0)
            .map(|entry| entry.1)
            .or_else(|| {
                self.merge_policy.iter().find_map(|rule| match rule.selector {
                    MergePolicySelector::Function(Some(name)) if name == function => Some((rule.index, rule.mode)),
                    _ => None,
                })
            })
    }
}

#[derive(Clone, Debug, Default)]
pub struct ExecutionOptions {
    pub limits: ExecutionLimits,
    pub path_merge: PathMergeOptions,
    /// 已选定的 Sail 异常构造子，在设置 have_exception 时过滤。
    pub filter_model_exceptions: Arc<[String]>,
    pub filter_match_failures: bool,
}

impl ExecutionOptions {
    pub fn from_config(config: &ExecutionConfig, symtab: &Symtab) -> Self {
        Self {
            limits: ExecutionLimits::default().with_config(&config.execution_limits, symtab),
            path_merge: PathMergeOptions::from_config(&config.path_merge, symtab),
            filter_model_exceptions: config.execution_limits.filter_model_exceptions.clone().into(),
            filter_match_failures: config.execution_limits.filter_match_failures,
        }
    }

    pub fn for_symbolic_dag(config: &ExecutionConfig, symtab: &Symtab) -> Self {
        let enabled = config.path_merge.enabled.unwrap_or(true);
        Self::from_config(config, symtab).with_path_merging(enabled).with_region_loop_analysis(enabled)
    }

    pub fn with_limits(mut self, limits: ExecutionLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn with_path_merging(mut self, enabled: bool) -> Self {
        self.path_merge.path_merging = enabled;
        if !enabled {
            self.path_merge.merge_policy.clear();
        }
        self
    }

    pub fn with_region_loop_analysis(mut self, enabled: bool) -> Self {
        self.path_merge.region_loop_analysis = enabled;
        self
    }

    pub(super) fn is_active(&self) -> bool {
        self.limits.has_control_flow_budget()
            || !self.path_merge.merge_policy.is_empty()
            || self.path_merge.path_merging
            || !self.filter_model_exceptions.is_empty()
            || self.filter_match_failures
            || self.path_merge.merge_enumeration.enabled
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::MergePolicyConfig;
    use crate::source_loc::SourceRegionSpec;

    #[test]
    fn local_merge_policy_distinguishes_implicit_and_explicit_disable() {
        use crate::bitvector::b64::B64;
        use crate::executor::TaskState;

        let mut symtab = Symtab::new();
        let function = symtab.intern("zf");
        for mode in [MergeMode::Force, MergeMode::Adaptive, MergeMode::Off] {
            let mut config = ExecutionConfig {
                path_merge: PathMergeConfig {
                    regions: Some(vec![MergePolicyConfig {
                        mode,
                        selector: MergePolicySelectorConfig::Function("zf".to_string()),
                    }]),
                    ..Default::default()
                },
                ..ExecutionConfig::default()
            };
            let options = ExecutionOptions::from_config(&config, &symtab);
            assert!(!options.path_merge.path_merging);
            assert_eq!(options.path_merge.uses_arm_workers(), mode == MergeMode::Adaptive);
            let state = TaskState::<B64>::new().with_execution_options(options);
            let options = state.execution_options.expect("未指定全局开关时必须保留局部策略");
            assert_eq!(options.path_merge.merge_mode(function, SourceLoc::unknown(), None), mode);
            config.path_merge.enabled = Some(false);
            for disabled in [
                ExecutionOptions::from_config(&config, &symtab),
                ExecutionOptions::for_symbolic_dag(&config, &symtab),
                options.with_path_merging(false),
            ] {
                assert!(!disabled.path_merge.path_merging);
                assert_eq!(disabled.path_merge.merge_rule(function, SourceLoc::unknown()), None);
                assert!(!disabled.path_merge.uses_arm_workers());
            }
        }
    }

    #[test]
    fn path_merging_rule_indices_keep_toml_order_after_unmatched_region() {
        let mut symtab = Symtab::new();
        let function = symtab.intern("zf");
        let config = ExecutionConfig {
            path_merge: PathMergeConfig {
                regions: Some(vec![
                    MergePolicyConfig {
                        mode: MergeMode::Off,
                        selector: MergePolicySelectorConfig::Region(SourceRegionSpec::new(
                            "missing.sail",
                            (1, 0),
                            (2, 0),
                        )),
                    },
                    MergePolicyConfig {
                        mode: MergeMode::Force,
                        selector: MergePolicySelectorConfig::Function("zf".into()),
                    },
                ]),
                ..Default::default()
            },
            ..ExecutionConfig::default()
        };
        let options = ExecutionOptions::from_config(&config, &symtab);
        assert_eq!(options.path_merge.merge_rule(function, SourceLoc::unknown()), Some((1, MergeMode::Force)));
    }

    #[test]
    fn filter_and_control_flow_limits_do_not_enable_arm_workers() {
        let mut options =
            ExecutionOptions::default().with_limits(ExecutionLimits::default().with_max_forks_per_path(5));
        options.filter_match_failures = true;
        assert!(options.limits.has_control_flow_budget());
        assert!(!options.path_merge.uses_arm_workers());
        assert!(options.with_path_merging(true).path_merge.uses_arm_workers());
    }
}
