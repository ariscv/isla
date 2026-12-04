// BSD 2-Clause License
//
// Copyright (c) 2019-2024 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
// Copyright (c) 2020 Dhruv Makwana
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright notice,
//    this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright notice,
//    this list of conditions and the following disclaimer in the documentation
//    and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
// AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
// IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
// ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
// LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
// CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
// SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
// INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
// CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
// ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
// POSSIBILITY OF SUCH DAMAGE.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use crate::config::{
    ExecutionLimitsConfig, LimitBehaviorConfig, MergeMode, MergePolicySelectorConfig, PathMergeRegionConfig,
};
use crate::ir::{Name, Symtab};
use crate::source_loc::{SourceLoc, SourceRegion, SourceRegionSpec};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LimitBehavior {
    Truncate,
    Concretize,
}

/// 具体化抽样的方向偏置。
///
/// 默认抽样是 50/50 的（同一分支点在相邻两次采样上取相反方向）。对于"一侧注定通向
/// `Illegal_Instruction` 之类无趣结果"的分支点，50/50 意味着一半路径被白白送过去；
/// 配置偏置后，只有 `1 / denominator` 的路径会抽到 `direction` 指定的那一侧。
///
/// 这不是截断：`concretize_branch_condition` 仍然会在偏好方向不可满足时回退到另一侧，
/// 所以偏置在结构上不会丢失任何路径，最坏只是少覆盖几种被压制方向的组合。
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct SampleBias {
    /// 被压制方向的抽中比例分母，必须 >= 2。
    pub denominator: u32,
    /// 被压制的方向：`true` 表示"跳转到 target"，`false` 表示"顺序执行下一条"。
    pub direction: bool,
}

/// region 级 fork 预算，外加可选的具体化方向偏置。
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct RegionForkLimit {
    pub region: SourceRegion,
    pub max_forks_per_region: u32,
    pub sample_bias: Option<SampleBias>,
}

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

#[derive(Clone, Debug)]
pub struct ExecutionLimits {
    pub on_path_timeout: crate::config::PathFailureAction,
    /// 当前路径内，**单个分支点**允许的 fork 次数上限。
    ///
    /// 计数是"路径 × 分支点(`ControlFlowScope`)"局部的：一条路径第一次到达某分支点时
    /// fork 只把路径数 ×2，重复到达同一个分支点（循环体逐 lane 展开）才会到 2^n。
    /// 注意 Sail 的 `match` 在 IR 里是一串位于**不同 pc** 的 jump，每个 arm 判定都是独立
    /// 分支点，因此这个预算压不住 match 链的多路展开，那种情况要用 `region_fork_limits`。
    pub max_forks_per_branch: Option<u32>,
    /// 一条路径从根节点到当前位置累计经历的 executor fork 数上限。
    pub max_forks_per_path: Option<u32>,
    pub max_backjumps_per_loop: Option<u32>,
    pub max_path_depth: Option<u64>,
    /// 当前路径内，单个分支点的 fork 数占该路径全部 fork 数的比例上限。
    /// 判定使用本次 fork 发生前的路径状态。
    pub max_fork_pct_per_branch: Option<f64>,
    /// 当前路径累计 fork 数未超过此值时跳过百分比检查。
    pub max_fork_pct_check_delay: Option<u32>,
    /// branch-local 和 loop 限制只作用于匹配的源码 region。
    /// `None` 表示不设置 region 过滤，`Some(empty)` 表示显式匹配不到任何源码位置。
    /// path fork/depth 限制不受 region 过滤。
    pub regions: Option<Vec<SourceRegion>>,
    /// 比通用 `max_forks_per_branch` 更具体的 region 预算。多个 override 同时命中时
    /// 取最小值；TOML 显式配置时整体替换已有 override。预算含义同 `max_forks_per_branch`，
    /// 仍然是**每个分支点各自**一份预算。
    pub branch_region_limits: Vec<(SourceRegion, u32)>,
    /// 在指定源码区间内，单个静态分支点允许的 fork 次数。预算 key 是
    /// `region × ControlFlowScope`：同一个逐 lane 条件的重复到达会被限制，但同一区间内
    /// 不同的 match/rounding/opcode 分支各自保留首次 fork。预算耗尽后该分支改走具体化
    /// 抽样（`on_limit_reached`）。
    pub region_fork_limits: Vec<RegionForkLimit>,
    /// branch/loop 计数 key 保留的最近调用点数量；`None` 时不复制或哈希调用上下文。
    pub call_context_depth: Option<usize>,
    /// 受限分支具体化时使用的可复现抽样 seed。
    pub branch_sampling_seed: u64,
    pub path_merging: bool,
    /// 仅供最外层两臂区域任务化使用；默认关闭，不改变原有串行路径。
    pub arms_as_tasks: bool,
    pub parallel: crate::config::PathMergeParallelConfig,
    pub merge_strategy: crate::config::MergeStrategy,
    pub max_region_fragments: Option<usize>,
    /// 已选定的 Sail 异常构造子，在设置 have_exception 时过滤。
    pub filter_model_exceptions: Arc<[String]>,
    pub filter_match_failures: bool,
    /// 普通区域共享，按轮折叠循环逐轮续配；None 表示关闭步数预算。
    pub region_step_budget: Option<usize>,
    pub merge_poison_slots: bool,
    /// 区域内按前态足迹合并全局状态；需要精确寄存器事件顺序的调用方保持关闭。
    pub region_global_state: bool,
    /// 启用断言死端过滤、重新声明槽位活跃性和预算内含回边区域推演。
    pub region_loop_analysis: bool,
    /// 延后拆分区域中的不同具体字符串和机器整数，缺省开启。
    pub merge_concrete_values: bool,
    pub(super) defer_call_effect_checks: bool,
    pub merge_enumeration: crate::config::MergeEnumerationConfig,
    /// 缓存即使暂不枚举，也必须保存纯计算定义来源。
    pub collect_merge_definitions: bool,
    merge_policy: Vec<MergePolicy>,
    /// 只有显式额度触限时才读取。省略策略沿用该额度的截断行为。
    pub on_limit_reached: Option<LimitBehavior>,
}

impl Default for ExecutionLimits {
    fn default() -> Self {
        let merge = crate::config::PathMergeConfig::default();
        ExecutionLimits {
            on_path_timeout: Default::default(),
            max_forks_per_branch: None,
            max_forks_per_path: None,
            max_backjumps_per_loop: None,
            max_path_depth: None,
            max_fork_pct_per_branch: None,
            max_fork_pct_check_delay: None,
            regions: None,
            branch_region_limits: Vec::new(),
            region_fork_limits: Vec::new(),
            call_context_depth: None,
            branch_sampling_seed: 0x4953_4c41_5f4c_494d,
            path_merging: false,
            arms_as_tasks: merge.arms_as_tasks,
            parallel: merge.parallel,
            merge_strategy: Default::default(),
            max_region_fragments: None,
            filter_model_exceptions: Arc::from([]),
            filter_match_failures: false,
            region_step_budget: super::region_merge::DEFAULT_REGION_STEP_BUDGET,
            merge_poison_slots: merge.merge_poison_slots,
            region_global_state: false,
            region_loop_analysis: false,
            merge_concrete_values: merge.merge_concrete_values,
            defer_call_effect_checks: merge.defer_call_effect_checks,
            merge_enumeration: Default::default(),
            collect_merge_definitions: false,
            merge_policy: Vec::new(),
            on_limit_reached: None,
        }
    }
}

impl ExecutionLimits {
    pub(super) fn uses_arm_workers(&self) -> bool {
        (self.arms_as_tasks || (self.merge_concrete_values && self.region_loop_analysis)) && self.can_schedule_slices()
    }

    pub(super) fn can_schedule_region_arm(&self) -> bool {
        // 有限片段预算由两臂按串行顺序扣除。Force 的失败也必须基于 A 提升初值后的真实前态。
        self.arms_as_tasks && self.can_schedule_slices()
    }

    pub(super) fn can_schedule_slices(&self) -> bool {
        self.max_region_fragments.is_none() && !self.merge_policy.iter().any(|rule| rule.mode == MergeMode::Force)
    }

    /// 完整符号探索默认尝试区域合并；库的通用入口仍可独立选择。
    pub fn for_symbolic_dag(config: Option<&ExecutionLimitsConfig>, symtab: &Symtab) -> Self {
        let mut limits = Self::default().with_path_merging(true);
        if let Some(config) = config {
            limits = limits.with_config(config, symtab);
            if config.path_merge.enabled == Some(false) {
                limits.merge_policy.clear();
            }
        }
        let enabled = limits.path_merging;
        limits.with_region_global_state(enabled).with_region_loop_analysis(enabled)
    }

    pub fn with_max_forks_per_branch(self, max_forks_per_branch: u32) -> Self {
        ExecutionLimits { max_forks_per_branch: Some(max_forks_per_branch), ..self }
    }

    pub fn with_max_forks_per_path(self, max_forks_per_path: u32) -> Self {
        ExecutionLimits { max_forks_per_path: Some(max_forks_per_path), ..self }
    }

    pub fn with_max_backjumps_per_loop(self, max_backjumps_per_loop: u32) -> Self {
        ExecutionLimits { max_backjumps_per_loop: Some(max_backjumps_per_loop), ..self }
    }

    pub fn with_max_path_depth(self, max_path_depth: u64) -> Self {
        ExecutionLimits { max_path_depth: Some(max_path_depth), ..self }
    }

    pub fn with_path_merging(mut self, enabled: bool) -> Self {
        self.path_merging = enabled;
        self
    }

    pub fn with_region_loop_analysis(mut self, enabled: bool) -> Self {
        self.region_loop_analysis = enabled;
        self
    }

    pub fn with_region_global_state(mut self, enabled: bool) -> Self {
        self.region_global_state = enabled;
        self
    }

    pub fn with_limit_behavior(self, on_limit_reached: LimitBehavior) -> Self {
        ExecutionLimits { on_limit_reached: Some(on_limit_reached), ..self }
    }

    pub fn with_max_fork_pct_per_branch(self, max_fork_pct_per_branch: f64) -> Self {
        assert!(
            max_fork_pct_per_branch.is_finite() && (0.0..=1.0).contains(&max_fork_pct_per_branch),
            "max_fork_pct_per_branch must be a finite value in 0.0..=1.0"
        );
        ExecutionLimits { max_fork_pct_per_branch: Some(max_fork_pct_per_branch), ..self }
    }

    pub fn with_max_fork_pct_check_delay(self, max_fork_pct_check_delay: u32) -> Self {
        ExecutionLimits { max_fork_pct_check_delay: Some(max_fork_pct_check_delay), ..self }
    }

    pub fn with_limit_region(mut self, region: SourceRegion) -> Self {
        self.regions.get_or_insert_with(Vec::new).push(region);
        self
    }

    pub fn with_limit_regions(mut self, regions: Vec<SourceRegion>) -> Self {
        self.regions = Some(regions);
        self
    }

    pub fn with_branch_region_limit(mut self, region: SourceRegion, max_forks_per_branch: u32) -> Self {
        self.branch_region_limits.push((region, max_forks_per_branch));
        self
    }

    pub fn with_region_fork_limit(mut self, region: SourceRegion, max_forks_per_region: u32) -> Self {
        self.region_fork_limits.push(RegionForkLimit { region, max_forks_per_region, sample_bias: None });
        self
    }

    pub fn with_biased_region_fork_limit(
        mut self,
        region: SourceRegion,
        max_forks_per_region: u32,
        sample_bias: SampleBias,
    ) -> Self {
        self.region_fork_limits.push(RegionForkLimit { region, max_forks_per_region, sample_bias: Some(sample_bias) });
        self
    }

    /// 在符号执行开始前，将文件名形式的 region 配置解析成运行时文件编号。
    pub fn with_region_specs(self, region_specs: &[SourceRegionSpec], symtab: &Symtab) -> Self {
        self.with_limit_regions(region_specs.iter().filter_map(|region| region.resolve(symtab.files())).collect())
    }

    /// 将配置 DTO 覆盖到运行时策略，并在这里一次性解析配置中的源码 region。
    pub fn with_config(mut self, config: &ExecutionLimitsConfig, symtab: &Symtab) -> Self {
        self.on_path_timeout = config.on_path_timeout;
        if config.enabled == Some(false) {
            return ExecutionLimits {
                on_path_timeout: self.on_path_timeout,
                filter_match_failures: config.filter_match_failures,
                ..ExecutionLimits::default()
            };
        }

        self.filter_model_exceptions = config.filter_model_exceptions.clone().into();
        self.filter_match_failures = config.filter_match_failures;
        self.merge_concrete_values = config.path_merge.merge_concrete_values;
        self.arms_as_tasks = config.path_merge.arms_as_tasks;
        self.parallel = config.path_merge.parallel;
        self.defer_call_effect_checks = config.path_merge.defer_call_effect_checks;
        if let Some(value) = config.max_forks_per_branch {
            self = self.with_max_forks_per_branch(value);
        }
        if let Some(value) = config.max_forks_per_path {
            self = self.with_max_forks_per_path(value);
        }
        if let Some(value) = config.max_backjumps_per_loop {
            self = self.with_max_backjumps_per_loop(value);
        }
        if let Some(value) = config.max_path_depth {
            self = self.with_max_path_depth(value);
        }
        if let Some(value) = config.max_fork_pct_per_branch {
            self = self.with_max_fork_pct_per_branch(value);
        }
        if let Some(value) = config.max_fork_pct_check_delay {
            self = self.with_max_fork_pct_check_delay(value);
        }
        if let Some(value) = config.call_context_depth {
            self = self.with_call_context_depth(value);
        }
        if let Some(value) = config.branch_sampling_seed {
            self = self.with_branch_sampling_seed(value);
        }
        if let Some(value) = config.path_merge.step_budget {
            self.region_step_budget = crate::config::parse_region_step_budget(value).expect("区域预算配置必须已校验");
        }
        self.merge_poison_slots = config.path_merge.merge_poison_slots;
        self.max_region_fragments = config.path_merge.fragment_limit().expect("区域片段上限必须已校验");
        if let Some(value) = config.path_merge.strategy {
            self.merge_strategy = value;
        }
        if let Some(value) = config.path_merge.enabled {
            self = self.with_path_merging(value);
        }
        if let Some(value) = config.on_limit_reached {
            self = self.with_limit_behavior(match value {
                LimitBehaviorConfig::Truncate => LimitBehavior::Truncate,
                LimitBehaviorConfig::Concretize => LimitBehavior::Concretize,
            });
        }
        if let Some(rules) = &config.path_merge.regions {
            let filters = rules
                .iter()
                .filter_map(|rule| match rule {
                    PathMergeRegionConfig::LimitFilter(spec) => Some(spec.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if !filters.is_empty() {
                self = self.with_region_specs(&filters, symtab);
                self.branch_region_limits.clear();
                self.region_fork_limits.clear();
            }
            let branch_limits = rules
                .iter()
                .filter_map(|rule| match rule {
                    PathMergeRegionConfig::BranchLimit(limit) => Some(limit),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if !branch_limits.is_empty() {
                self.branch_region_limits.clear();
                self.branch_region_limits.extend(branch_limits.into_iter().filter_map(|limit| {
                    limit.region.resolve(symtab.files()).map(|region| (region, limit.max_forks_per_branch))
                }));
            }
            let fork_limits = rules
                .iter()
                .filter_map(|rule| match rule {
                    PathMergeRegionConfig::ForkLimit(limit) => Some(limit),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if !fork_limits.is_empty() {
                self.region_fork_limits.clear();
                self.region_fork_limits.extend(fork_limits.into_iter().filter_map(|limit| {
                    limit.region.resolve(symtab.files()).map(|region| RegionForkLimit {
                        region,
                        max_forks_per_region: limit.max_forks_per_region,
                        sample_bias: limit
                            .sample_bias
                            .map(|(denominator, direction)| SampleBias { denominator, direction }),
                    })
                }));
            }
        }
        if let Some(enumeration) = &config.path_merge.enumeration {
            self.merge_enumeration = enumeration.clone();
        }
        let rules = config.path_merge.policies();
        if !rules.is_empty() {
            self.merge_policy = rules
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

        self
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

    pub fn with_call_context_depth(self, call_context_depth: impl Into<Option<usize>>) -> Self {
        ExecutionLimits { call_context_depth: call_context_depth.into(), ..self }
    }

    pub fn with_branch_sampling_seed(self, branch_sampling_seed: u64) -> Self {
        ExecutionLimits { branch_sampling_seed, ..self }
    }

    fn applies_to(&self, scope: &ControlFlowScope) -> bool {
        self.regions
            .as_ref()
            .map_or(true, |regions| regions.iter().any(|region| region.selects_ir_location(scope.source_location)))
    }

    fn max_forks_per_branch_for_scope(&self, scope: &ControlFlowScope) -> Option<u32> {
        self.branch_region_limits
            .iter()
            .filter_map(|(region, max)| region.selects_ir_location(scope.source_location).then_some(*max))
            .min()
            .or_else(|| self.applies_to(scope).then_some(self.max_forks_per_branch).flatten())
    }

    /// 普通 fork 的计数或签名会影响后续限额时，区域分叉也必须走同一个处理器。
    pub(super) fn tracks_policy_forks(&self) -> bool {
        self.max_forks_per_path.is_some()
            || self.tracks_branch_forks()
            || !self.region_fork_limits.is_empty()
            || (matches!(self.on_limit_reached, Some(LimitBehavior::Concretize))
                && (self.max_path_depth.is_some() || self.max_backjumps_per_loop.is_some()))
    }

    /// 前向、无调用的续行只会访问这个 Jump 一次。作用域的旧计数可直接复用；
    /// 比例检查启用后，分母至少是 delay + 1，此后只会增大。
    pub(super) fn permits_forward_jump(
        &self,
        path: &ExecutionLimitPathState,
        function: Name,
        pc: usize,
        location: SourceLoc,
    ) -> bool {
        let handler = ExecutionLimitHandler::new(self);
        let scope = handler.branch_scope(function, pc, &[], location);
        let prior = path.branch_forks(&scope);
        self.max_forks_per_branch_for_scope(&scope).is_none_or(|max| prior < u64::from(max))
            && self
                .region_fork_budgets(location)
                .into_iter()
                .all(|(region, max)| path.region_forks(region, &scope) < u64::from(max))
            && self.max_fork_pct_per_branch.filter(|_| self.applies_to(&scope)).is_none_or(|pct| {
                let denominator = path.total_forks.max(u64::from(self.max_fork_pct_check_delay.unwrap_or(0)) + 1);
                prior as f64 <= denominator as f64 * pct
            })
    }

    fn tracks_branch_forks(&self) -> bool {
        self.max_forks_per_branch.is_some()
            || !self.branch_region_limits.is_empty()
            || self.max_fork_pct_per_branch.is_some()
    }

    /// 命中当前源码位置的 region 级预算，返回 `(region 序号, 预算)`。region 只限定
    /// 生效范围；路径内预算仍按静态分支点计数，不能让一个 lane 条件吞掉同一区间内
    /// 其他普通语义分支的首次覆盖。
    fn region_fork_budgets(&self, source_location: SourceLoc) -> Vec<(usize, u32)> {
        if self.region_fork_limits.is_empty() {
            return Vec::new();
        }
        self.region_fork_limits
            .iter()
            .enumerate()
            .filter_map(|(index, limit)| {
                limit.region.selects_ir_location(source_location).then_some((index, limit.max_forks_per_region))
            })
            .collect()
    }

    /// 命中当前源码位置的方向偏置；多个 region 同时命中时取第一个配了偏置的。
    fn sample_bias(&self, source_location: SourceLoc) -> Option<SampleBias> {
        self.region_fork_limits
            .iter()
            .find(|limit| limit.sample_bias.is_some() && limit.region.selects_ir_location(source_location))
            .and_then(|limit| limit.sample_bias)
    }

    /// 控制流预算按原路径扣除。调整编码入口前需要保留它的原作用域。
    pub fn has_control_flow_budget(&self) -> bool {
        self.max_forks_per_branch.is_some()
            || self.max_forks_per_path.is_some()
            || self.max_backjumps_per_loop.is_some()
            || self.max_path_depth.is_some()
            || self.max_fork_pct_per_branch.is_some()
            || !self.branch_region_limits.is_empty()
            || !self.region_fork_limits.is_empty()
    }

    pub(super) fn is_active(&self) -> bool {
        self.has_control_flow_budget()
            || !self.merge_policy.is_empty()
            || self.path_merging
            || !self.filter_model_exceptions.is_empty()
            || self.filter_match_failures
            || self.merge_enumeration.enabled
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ControlFlowScope {
    function_name: Name,
    pc: usize,
    call_context: Option<Vec<(Name, usize)>>,
    source_location: SourceLoc,
}

impl ControlFlowScope {
    fn new(
        function_name: Name,
        pc: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
        call_context_depth: Option<usize>,
    ) -> Self {
        let call_context = call_context_depth.map(|depth| {
            let first = backtrace.len().saturating_sub(depth);
            backtrace[first..].to_vec()
        });
        ControlFlowScope { function_name, pc, call_context, source_location }
    }
}

/// 同一个访存前缀下无符号读入口的身份与恢复位置。
#[derive(Clone, Copy, Debug)]
pub(super) struct SharedEntry {
    pub unsigned_signature: u64,
    pub signedness: crate::smt::Sym,
    pub resume_at: (Name, usize),
}

pub(super) type PathSignatures = (u64, Option<u64>, Option<Arc<[u64]>>);

/// 每条执行路径的私有限制状态，存储在 `Frame` 中。
///
/// 跟踪控制流步数、累计 fork 数、每个循环 scope 的回跳次数、每个分支 scope 的
/// fork 次数，以及采样序号（用于确定性偏好计算）。每次 fork 时路径状态被 clone，
/// 因此各路径独立演化。
#[derive(Clone, Debug, Default)]
pub(super) struct ExecutionLimitPathState {
    control_flow_steps: u64,
    total_forks: u64,
    next_trace_fork: u64,
    staged_jump_fork: bool,
    pub(super) loop_counts: HashMap<ControlFlowScope, u64>,
    branch_forks: HashMap<ControlFlowScope, u64>,
    region_forks: HashMap<(usize, ControlFlowScope), u64>,
    sample_ordinals: HashMap<ControlFlowScope, u64>,
    sampled_execution_domain: bool,
    path_signature: u64,
    pub(super) shared_entry: Option<SharedEntry>,
    pub(super) encoding_signatures: Option<Arc<[u64]>>,
}

impl ExecutionLimitPathState {
    pub(super) fn total_forks(&self) -> u64 {
        self.total_forks
    }

    pub(super) fn path_signature(&self) -> u64 {
        self.path_signature
    }

    pub(super) fn set_path_signature(&mut self, signature: u64) {
        self.path_signature = signature;
    }

    pub(super) fn path_signatures(&self) -> PathSignatures {
        (self.path_signature, self.shared_entry.map(|entry| entry.unsigned_signature), self.encoding_signatures.clone())
    }

    pub(super) fn set_path_signatures(&mut self, (signed, unsigned, encodings): PathSignatures) {
        self.path_signature = signed;
        match (&mut self.shared_entry, unsigned) {
            (Some(entry), Some(signature)) => entry.unsigned_signature = signature,
            (None, None) => (),
            _ => panic!("同一区域的入口与交付须保有同一套编码入口"),
        }
        self.encoding_signatures = encodings;
    }

    pub(super) fn has_sampled_branch(&self) -> bool {
        self.sampled_execution_domain
    }

    pub(super) fn record_kept_current_model(&mut self) {
        self.sampled_execution_domain = true;
    }

    /// fork 时推进路径签名：父路径记 `true` 方向、子路径记 `false` 方向，两条路径的签名
    /// 从此必然分叉。签名只由本路径自己的分叉序列决定，与线程数、调度顺序无关，因此
    /// 具体化抽样仍然可复现。
    pub(super) fn advance_path_signature(&mut self, direction: bool) {
        self.path_signature = splitmix64((self.path_signature << 1) | direction as u64);
        if let Some(entry) = &mut self.shared_entry {
            entry.unsigned_signature = splitmix64((entry.unsigned_signature << 1) | direction as u64);
        }
        if let Some(signatures) = &mut self.encoding_signatures {
            for signature in Arc::make_mut(signatures) {
                *signature = splitmix64((*signature << 1) | direction as u64);
            }
        }
    }

    /// 这条路径迄今执行过的控制流步数（jump/goto/call）。
    pub(super) fn control_flow_steps(&self) -> u64 {
        self.control_flow_steps
    }

    pub(super) fn advance_control_flow(&mut self) -> u64 {
        self.control_flow_steps = self.control_flow_steps.checked_add(1).expect("control-flow step count overflow");
        self.control_flow_steps
    }

    pub(super) fn record_fork(&mut self) -> u64 {
        let fork_id = self.record_trace_fork();
        self.total_forks = self.total_forks.checked_add(1).expect("path fork count overflow");
        fork_id
    }

    /// 区域交付只分配迹编号。真实分叉已在 Jump 处记账。
    pub(super) fn record_trace_fork(&mut self) -> u64 {
        let fork_id = self.next_trace_fork.max(self.total_forks);
        self.next_trace_fork = fork_id.checked_add(1).expect("trace fork id overflow");
        fork_id
    }

    pub(super) fn stage_jump_fork(&mut self) {
        assert!(!self.staged_jump_fork, "普通分叉已登记");
        self.staged_jump_fork = true;
    }

    pub(super) fn consume_jump_fork(&mut self, direction: bool) {
        if std::mem::take(&mut self.staged_jump_fork) {
            self.advance_path_signature(direction);
        }
    }

    pub(super) fn clear_staged_jump_fork(&mut self) {
        self.staged_jump_fork = false;
    }

    pub(super) fn has_staged_jump_fork(&self) -> bool {
        self.staged_jump_fork
    }

    fn branch_forks(&self, scope: &ControlFlowScope) -> u64 {
        self.branch_forks.get(scope).copied().unwrap_or(0)
    }

    fn region_forks(&self, region: usize, scope: &ControlFlowScope) -> u64 {
        self.region_forks.get(&(region, scope.clone())).copied().unwrap_or(0)
    }

    fn record_region_fork(&mut self, region: usize, scope: &ControlFlowScope) {
        let count = self.region_forks.entry((region, scope.clone())).or_insert(0);
        *count = count.checked_add(1).expect("region fork count overflow");
    }

    fn sample_ordinal(&self, scope: &ControlFlowScope) -> u64 {
        self.sample_ordinals.get(scope).copied().unwrap_or(0)
    }

    fn commit_sample(&mut self, sample: &BranchSample) {
        let ordinal = self.sample_ordinals.entry(sample.scope.clone()).or_insert(0);
        assert_eq!(*ordinal, sample.ordinal, "branch sample ordinal changed before commit");
        *ordinal = ordinal.checked_add(1).expect("branch sample ordinal overflow");
        self.sampled_execution_domain = true;
    }
}

/// 执行限制触发的具体原因，携带当前值与阈值，用于构造 `ExecError` 和 itrace 记录。
#[derive(Copy, Clone, Debug, PartialEq)]
pub(super) enum ExecutionLimitReason {
    MaxForksPerPath { actual: u64, max: u32 },
    MaxForksPerBranch { actual: u64, max: u32 },
    MaxForksPerRegion { region: usize, actual: u64, max: u32 },
    MaxForkPctPerBranch { branch_actual: u64, path_actual: u64, max_pct: f64, check_delay: u32 },
    MaxBackjumpsPerLoop { target: usize, actual: u64, max: u32 },
    MaxPathDepth { actual: u64, max: u64 },
}

/// 一次具体化采样的偏好信息。
///
/// `scope` 标识逻辑分支点（函数 + IR PC + 调用上下文 + 源码位置），`ordinal` 是该
/// scope 的单调采样序号，`preferred` 由采样种子和序号确定性计算得出，使相邻两次
/// 采样偏好相反方向，避免长期偏向同一侧。
#[derive(Clone, Debug, PartialEq)]
pub(super) struct BranchSample {
    scope: ControlFlowScope,
    ordinal: u64,
    preferred: bool,
}

impl BranchSample {
    pub(super) fn preferred(&self) -> bool {
        self.preferred
    }
}

/// 执行限制判定结果。调用者根据此决策决定控制流走向：
/// - `Continue`：未触发任何限制，正常执行。
/// - `Fork`：允许创建新的执行路径，返回分配的 fork ID。
/// - `Truncate`：限制触发且行为为截断，应立即终止当前路径。
/// - `ConcretizeBranch`：限制触发且行为为具体化，应将符号分支固定到采样方向。
/// - `KeepCurrentModel`：monomorphize 时限制触发且行为为具体化，保留当前模型值。
#[derive(Clone, Debug, PartialEq)]
pub(super) enum ExecutionLimitDecision {
    Continue,
    Fork { fork_id: u64 },
    Truncate(ExecutionLimitReason),
    ConcretizeBranch { reason: ExecutionLimitReason, sample: BranchSample },
    KeepCurrentModel { reason: ExecutionLimitReason },
}

/// 无状态的执行限制处理器。配置由 `TaskState` 持有，所有路径私有状态通过
/// `ExecutionLimitPathState` 参数传入。
#[derive(Copy, Clone, Debug)]
pub(super) struct ExecutionLimitHandler<'config> {
    pub(super) config: &'config ExecutionLimits,
}

impl<'config> ExecutionLimitHandler<'config> {
    pub(super) fn new(config: &'config ExecutionLimits) -> Self {
        ExecutionLimitHandler { config }
    }

    pub(super) fn on_conditional_jump(
        &self,
        path: &mut ExecutionLimitPathState,
        function_name: Name,
        pc: usize,
        target: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
    ) -> ExecutionLimitDecision {
        if let Some(reason) = self.advance_control_flow(path) {
            return self.conditional_limit(path, function_name, pc, backtrace, source_location, reason);
        }

        if let Some(max) = self.config.max_backjumps_per_loop {
            if target <= pc {
                let loop_scope = self.loop_scope(function_name, target, backtrace, source_location);
                if let Some(reason) = self.backjump_limit(path, loop_scope, target, max) {
                    return self.conditional_limit(path, function_name, pc, backtrace, source_location, reason);
                }
            }
        }

        ExecutionLimitDecision::Continue
    }

    pub(super) fn on_goto(
        &self,
        path: &mut ExecutionLimitPathState,
        function_name: Name,
        pc: usize,
        target: usize,
        backtrace: &[(Name, usize)],
    ) -> ExecutionLimitDecision {
        if let Some(reason) = self.advance_control_flow(path) {
            return ExecutionLimitDecision::Truncate(reason);
        }

        if let Some(max) = self.config.max_backjumps_per_loop {
            if target <= pc {
                // Goto 没有 SourceLoc；配置源码 region 时不会命中，region 为空时仍按全局限制处理。
                let loop_scope = self.loop_scope(function_name, target, backtrace, SourceLoc::unknown());
                if let Some(reason) = self.backjump_limit(path, loop_scope, target, max) {
                    return ExecutionLimitDecision::Truncate(reason);
                }
            }
        }

        ExecutionLimitDecision::Continue
    }

    pub(super) fn on_call(&self, path: &mut ExecutionLimitPathState) -> ExecutionLimitDecision {
        if let Some(reason) = self.advance_control_flow(path) {
            ExecutionLimitDecision::Truncate(reason)
        } else {
            ExecutionLimitDecision::Continue
        }
    }

    pub(super) fn on_branch_fork(
        &self,
        path: &mut ExecutionLimitPathState,
        function_name: Name,
        pc: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
    ) -> ExecutionLimitDecision {
        if let Some(reason) = self.path_fork_limit(path) {
            let scope = self.branch_scope(function_name, pc, backtrace, source_location);
            return self.branch_limit(path, scope, reason);
        }

        let branch_scope = if self.config.tracks_branch_forks() {
            let scope = self.branch_scope(function_name, pc, backtrace, source_location);
            let max_forks_per_branch = self.config.max_forks_per_branch_for_scope(&scope);
            let percentage_applies = self.config.max_fork_pct_per_branch.is_some() && self.config.applies_to(&scope);
            if max_forks_per_branch.is_some() || percentage_applies {
                let branch_actual = path.branch_forks(&scope);
                if let Some(max) = max_forks_per_branch {
                    if branch_actual >= u64::from(max) {
                        return self.branch_limit(
                            path,
                            scope,
                            ExecutionLimitReason::MaxForksPerBranch { actual: branch_actual, max },
                        );
                    }
                }
                if let Some(max_pct) = self.config.max_fork_pct_per_branch.filter(|_| percentage_applies) {
                    let path_actual = path.total_forks;
                    let check_delay = self.config.max_fork_pct_check_delay.unwrap_or(0);
                    if path_actual > u64::from(check_delay) && (branch_actual as f64) > (path_actual as f64) * max_pct {
                        return self.branch_limit(
                            path,
                            scope,
                            ExecutionLimitReason::MaxForkPctPerBranch {
                                branch_actual,
                                path_actual,
                                max_pct,
                                check_delay,
                            },
                        );
                    }
                }
                Some(scope)
            } else {
                None
            }
        } else {
            None
        };

        let region_budgets = self.config.region_fork_budgets(source_location);
        let region_scope =
            (!region_budgets.is_empty()).then(|| self.branch_scope(function_name, pc, backtrace, source_location));
        for &(region, max) in &region_budgets {
            let actual = path.region_forks(region, region_scope.as_ref().unwrap());
            if actual >= u64::from(max) {
                let scope = branch_scope.unwrap_or_else(|| region_scope.as_ref().unwrap().clone());
                return self.branch_limit(path, scope, ExecutionLimitReason::MaxForksPerRegion { region, actual, max });
            }
        }

        let fork_id = Self::record_path_fork(path);
        if let Some(scope) = branch_scope {
            let count = path.branch_forks.entry(scope).or_insert(0);
            *count = count.checked_add(1).expect("branch fork count overflow");
        }
        for &(region, _) in &region_budgets {
            path.record_region_fork(region, region_scope.as_ref().unwrap());
        }
        ExecutionLimitDecision::Fork { fork_id }
    }

    pub(super) fn on_monomorphize_fork_at(
        &self,
        path: &mut ExecutionLimitPathState,
        function_name: Name,
        pc: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
    ) -> ExecutionLimitDecision {
        if let Some(reason) = self.path_fork_limit(path) {
            return self.monomorphize_limit(reason);
        }

        let scope = self.branch_scope(function_name, pc, backtrace, source_location);
        let max_forks_per_branch = self.config.max_forks_per_branch_for_scope(&scope);
        if let Some(max) = max_forks_per_branch {
            let actual = path.branch_forks(&scope);
            if actual >= u64::from(max) {
                return self.monomorphize_limit(ExecutionLimitReason::MaxForksPerBranch { actual, max });
            }
        }

        let region_budgets = self.config.region_fork_budgets(source_location);
        for &(region, max) in &region_budgets {
            let actual = path.region_forks(region, &scope);
            if actual >= u64::from(max) {
                return self.monomorphize_limit(ExecutionLimitReason::MaxForksPerRegion { region, actual, max });
            }
        }

        let fork_id = Self::record_path_fork(path);
        if max_forks_per_branch.is_some() {
            let count = path.branch_forks.entry(scope.clone()).or_insert(0);
            *count = count.checked_add(1).expect("monomorphize fork count overflow");
        }
        for &(region, _) in &region_budgets {
            path.record_region_fork(region, &scope);
        }
        ExecutionLimitDecision::Fork { fork_id }
    }

    pub(super) fn commit_sample(&self, path: &mut ExecutionLimitPathState, sample: &BranchSample) {
        path.commit_sample(sample)
    }

    fn advance_control_flow(&self, path: &mut ExecutionLimitPathState) -> Option<ExecutionLimitReason> {
        let actual = path.advance_control_flow();
        self.config
            .max_path_depth
            .and_then(|max| (actual > max).then_some(ExecutionLimitReason::MaxPathDepth { actual, max }))
    }

    fn record_path_fork(path: &mut ExecutionLimitPathState) -> u64 {
        path.record_fork()
    }

    fn backjump_limit(
        &self,
        path: &mut ExecutionLimitPathState,
        scope: ControlFlowScope,
        target: usize,
        max: u32,
    ) -> Option<ExecutionLimitReason> {
        if !self.config.applies_to(&scope) {
            return None;
        }
        let count = path.loop_counts.entry(scope).or_insert(0);
        // 额度是 u32，触限尝试不写回计数；用宽计数显示首次超额的编号。
        let actual = *count + 1;
        if actual > u64::from(max) {
            Some(ExecutionLimitReason::MaxBackjumpsPerLoop { target, actual, max })
        } else {
            *count = actual;
            None
        }
    }

    fn path_fork_limit(&self, path: &ExecutionLimitPathState) -> Option<ExecutionLimitReason> {
        self.config.max_forks_per_path.and_then(|max| {
            (path.total_forks >= u64::from(max))
                .then_some(ExecutionLimitReason::MaxForksPerPath { actual: path.total_forks, max })
        })
    }

    fn conditional_limit(
        &self,
        path: &ExecutionLimitPathState,
        function_name: Name,
        pc: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
        reason: ExecutionLimitReason,
    ) -> ExecutionLimitDecision {
        match self.config.on_limit_reached {
            None | Some(LimitBehavior::Truncate) => ExecutionLimitDecision::Truncate(reason),
            Some(LimitBehavior::Concretize) => {
                let scope = self.branch_scope(function_name, pc, backtrace, source_location);
                ExecutionLimitDecision::ConcretizeBranch { reason, sample: self.branch_sample(path, scope) }
            }
        }
    }

    fn branch_limit(
        &self,
        path: &ExecutionLimitPathState,
        scope: ControlFlowScope,
        reason: ExecutionLimitReason,
    ) -> ExecutionLimitDecision {
        match self.config.on_limit_reached {
            None | Some(LimitBehavior::Truncate) => ExecutionLimitDecision::Truncate(reason),
            Some(LimitBehavior::Concretize) => {
                ExecutionLimitDecision::ConcretizeBranch { reason, sample: self.branch_sample(path, scope) }
            }
        }
    }

    fn monomorphize_limit(&self, reason: ExecutionLimitReason) -> ExecutionLimitDecision {
        match self.config.on_limit_reached {
            None | Some(LimitBehavior::Truncate) => ExecutionLimitDecision::Truncate(reason),
            Some(LimitBehavior::Concretize) => ExecutionLimitDecision::KeepCurrentModel { reason },
        }
    }

    fn branch_sample(&self, path: &ExecutionLimitPathState, scope: ControlFlowScope) -> BranchSample {
        let ordinal = path.sample_ordinal(&scope);
        let pair_ordinal = ordinal / 2;
        let mut hasher = DefaultHasher::new();
        self.config.branch_sampling_seed.hash(&mut hasher);
        // 路径签名参与偏好计算，否则同一个分支点在所有兄弟路径上都会抽到同一个方向，
        // "具体化抽样"就退化成"把这个分支钉死成一个取值"。
        path.path_signature.hash(&mut hasher);
        scope.hash(&mut hasher);
        // 保留旧编号范围的采样序列。
        if let Ok(pair_ordinal) = u32::try_from(pair_ordinal) {
            pair_ordinal.hash(&mut hasher);
        } else {
            pair_ordinal.hash(&mut hasher);
        }
        let mixed = splitmix64(hasher.finish());
        let preferred = match self.config.sample_bias(scope.source_location) {
            // 配了偏置就不做奇偶交替：交替会把比例硬拉回 50/50，抵消偏置。
            Some(bias) => {
                let biased_side = mixed % bias.denominator as u64 == 0;
                if biased_side {
                    bias.direction
                } else {
                    !bias.direction
                }
            }
            None => {
                let first = mixed & 1 == 1;
                if ordinal % 2 == 0 {
                    first
                } else {
                    !first
                }
            }
        };
        BranchSample { scope, ordinal, preferred }
    }

    fn branch_scope(
        &self,
        function_name: Name,
        pc: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
    ) -> ControlFlowScope {
        ControlFlowScope::new(function_name, pc, backtrace, source_location, self.config.call_context_depth)
    }

    fn loop_scope(
        &self,
        function_name: Name,
        target: usize,
        backtrace: &[(Name, usize)],
        source_location: SourceLoc,
    ) -> ControlFlowScope {
        ControlFlowScope::new(function_name, target, backtrace, source_location, self.config.call_context_depth)
    }
}

pub(super) fn splitmix64(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scope() -> ControlFlowScope {
        ControlFlowScope::new(Name::from_u32(3), 30, &[(Name::from_u32(1), 10)], SourceLoc::new(1, 10, 0, 10, 4), None)
    }

    fn branch(handler: &ExecutionLimitHandler, path: &mut ExecutionLimitPathState) -> ExecutionLimitDecision {
        handler.on_branch_fork(path, Name::from_u32(3), 30, &[(Name::from_u32(1), 10)], SourceLoc::new(1, 10, 0, 10, 4))
    }

    fn monomorphize(handler: &ExecutionLimitHandler, path: &mut ExecutionLimitPathState) -> ExecutionLimitDecision {
        handler.on_monomorphize_fork_at(
            path,
            Name::from_u32(3),
            31,
            &[(Name::from_u32(1), 10)],
            SourceLoc::new(1, 11, 0, 11, 4),
        )
    }

    #[test]
    fn path_state_reports_control_flow_steps() {
        let mut path = ExecutionLimitPathState::default();

        assert_eq!(path.control_flow_steps(), 0);
        path.advance_control_flow();
        path.advance_control_flow();
        assert_eq!(path.control_flow_steps(), 2);
    }

    #[test]
    fn execution_limits_keeps_local_merge_policy_with_global_merging_off() {
        use crate::bitvector::b64::B64;
        use crate::config::{MergePolicyConfig, PathMergeConfig};
        use crate::executor::TaskState;

        let mut symtab = Symtab::new();
        let function = symtab.intern("zf");
        for mode in [MergeMode::Force, MergeMode::Adaptive, MergeMode::Off] {
            let config = ExecutionLimitsConfig {
                path_merge: PathMergeConfig {
                    regions: Some(vec![PathMergeRegionConfig::MergePolicy(MergePolicyConfig {
                        mode,
                        selector: MergePolicySelectorConfig::Function("zf".to_string()),
                    })]),
                    ..Default::default()
                },
                ..ExecutionLimitsConfig::default()
            };
            let limits = ExecutionLimits::default().with_config(&config, &symtab);
            assert!(!limits.path_merging);
            let state = TaskState::<B64>::new().with_execution_limits(limits);
            let limits = state.execution_limits.expect("全局 off 时也必须保留局部 merge_policy");
            assert_eq!(limits.merge_mode(function, SourceLoc::unknown(), None), mode);
        }
    }

    #[test]
    fn path_merging_rule_indices_keep_toml_order_after_unmatched_region() {
        use crate::config::{MergePolicyConfig, PathMergeConfig};
        let mut symtab = Symtab::new();
        let function = symtab.intern("zf");
        let config = ExecutionLimitsConfig {
            path_merge: PathMergeConfig {
                regions: Some(
                    vec![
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
                    ]
                    .into_iter()
                    .map(PathMergeRegionConfig::MergePolicy)
                    .collect(),
                ),
                ..Default::default()
            },
            ..ExecutionLimitsConfig::default()
        };
        let limits = ExecutionLimits::default().with_config(&config, &symtab);
        assert_eq!(limits.merge_rule(function, SourceLoc::unknown()), Some((1, MergeMode::Force)));
    }

    #[test]
    fn execution_limits_default_and_builder_use_path_semantics() {
        assert_eq!(ExecutionLimits::default().call_context_depth, None);
        assert_eq!(ExecutionLimits::default().with_call_context_depth(None).call_context_depth, None);
        assert_eq!(ExecutionLimits::default().with_call_context_depth(0).call_context_depth, Some(0));

        let limits = ExecutionLimits::default()
            .with_max_forks_per_branch(3)
            .with_max_forks_per_path(7)
            .with_max_backjumps_per_loop(5)
            .with_max_path_depth(100)
            .with_call_context_depth(2)
            .with_limit_behavior(LimitBehavior::Concretize);

        assert_eq!(limits.max_forks_per_branch, Some(3));
        assert_eq!(limits.max_forks_per_path, Some(7));
        assert_eq!(limits.max_backjumps_per_loop, Some(5));
        assert_eq!(limits.max_path_depth, Some(100));
        assert_eq!(limits.call_context_depth, Some(2));
        assert_eq!(limits.on_limit_reached, Some(LimitBehavior::Concretize));
    }

    #[test]
    fn execution_limits_only_activate_when_a_limit_is_configured() {
        assert!(!ExecutionLimits::default().is_active());
        assert!(!ExecutionLimits::default().with_call_context_depth(2).is_active());
        assert!(!ExecutionLimits::default().with_limit_region(SourceRegion::new(1, (10, 0), (11, 0))).is_active());
        assert!(ExecutionLimits::default().with_max_forks_per_branch(1).is_active());
        assert!(ExecutionLimits::default().with_max_forks_per_path(1).is_active());
        assert!(ExecutionLimits::default().with_max_backjumps_per_loop(1).is_active());
        assert!(ExecutionLimits::default().with_max_path_depth(1).is_active());
        assert!(ExecutionLimits::default().with_max_fork_pct_per_branch(0.5).is_active());
    }

    #[test]
    #[should_panic(expected = "max_fork_pct_per_branch must be a finite value in 0.0..=1.0")]
    fn fork_percentage_rejects_nan() {
        let _ = ExecutionLimits::default().with_max_fork_pct_per_branch(f64::NAN);
    }

    #[test]
    fn limit_region_uses_source_range_selection() {
        let limits = ExecutionLimits::default().with_limit_region(SourceRegion::new(1, (10, 5), (20, 8)));
        let inside = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 12, 0, 19, 100), None);
        let same_location_in_other_function =
            ControlFlowScope::new(Name::from_u32(8), 40, &[], SourceLoc::new(1, 12, 0, 19, 100), None);
        let overlaps_start = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 9, 0, 10, 6), None);
        let touches_start = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 9, 0, 10, 5), None);
        let enclosing = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 9, 0, 21, 0), None);
        let before = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 9, 0, 10, 4), None);
        let after = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 20, 9, 21, 0), None);

        assert!(limits.applies_to(&inside));
        assert!(limits.applies_to(&same_location_in_other_function));
        assert!(limits.applies_to(&overlaps_start));
        assert!(!limits.applies_to(&touches_start));
        assert!(!limits.applies_to(&enclosing));
        assert!(!limits.applies_to(&before));
        assert!(!limits.applies_to(&after));
    }

    #[test]
    fn explicitly_empty_region_filter_matches_no_source_location() {
        let limits = ExecutionLimits::default().with_limit_regions(Vec::new());
        let location = ControlFlowScope::new(Name::from_u32(7), 30, &[], SourceLoc::new(1, 12, 0, 19, 100), None);

        assert!(!limits.applies_to(&location));
    }

    #[test]
    fn configured_regions_replace_preconfigured_branch_region_limits() {
        let mut symtab = Symtab::new();
        symtab.set_files(vec!["configured.sail"]);
        let config = ExecutionLimitsConfig {
            path_merge: crate::config::PathMergeConfig {
                regions: Some(vec![PathMergeRegionConfig::LimitFilter(SourceRegionSpec::new(
                    "configured.sail",
                    (10, 0),
                    (20, 0),
                ))]),
                ..Default::default()
            },
            ..ExecutionLimitsConfig::default()
        };
        let limits = ExecutionLimits::default()
            .with_branch_region_limit(SourceRegion::new(0, (1, 0), (2, 0)), 0)
            .with_config(&config, &symtab);

        assert_eq!(limits.regions.as_ref().unwrap().len(), 1);
        assert!(limits.branch_region_limits.is_empty());
    }

    #[test]
    fn control_flow_scope_separates_function_and_call_context() {
        let info = SourceLoc::new(1, 10, 0, 10, 4);
        let caller_a = Name::from_u32(1);
        let caller_b = Name::from_u32(2);
        let function = Name::from_u32(3);
        let other_function = Name::from_u32(4);
        let context_a = vec![(caller_a, 10), (caller_b, 20)];
        let context_b = vec![(caller_a, 11), (caller_b, 20)];

        let a = ControlFlowScope::new(function, 30, &context_a, info, Some(2));
        let b = ControlFlowScope::new(function, 30, &context_b, info, Some(2));
        let other = ControlFlowScope::new(other_function, 30, &context_a, info, Some(2));
        let last_frame_only = ControlFlowScope::new(function, 30, &context_a, info, Some(1));
        let same_last_frame = ControlFlowScope::new(function, 30, &context_b, info, Some(1));

        assert_ne!(a, b);
        assert_ne!(a, other);
        assert_eq!(last_frame_only, same_last_frame);
    }

    #[test]
    fn control_flow_scope_omits_call_context_when_disabled() {
        let info = SourceLoc::new(1, 10, 0, 10, 4);
        let function = Name::from_u32(3);
        let context_a = [(Name::from_u32(1), 10)];
        let context_b = [(Name::from_u32(2), 20)];

        let a = ControlFlowScope::new(function, 30, &context_a, info, None);
        let b = ControlFlowScope::new(function, 30, &context_b, info, None);
        let zero_depth = ControlFlowScope::new(function, 30, &context_a, info, Some(0));

        assert_eq!(a, b);
        assert!(a.call_context.is_none());
        assert_eq!(zero_depth.call_context, Some(Vec::new()));
        assert_ne!(a, zero_depth);
    }

    #[test]
    fn sampling_is_path_local_pair_balanced_and_two_phase() {
        let limits =
            ExecutionLimits::default().with_max_forks_per_branch(0).with_limit_behavior(LimitBehavior::Concretize);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut first_path = ExecutionLimitPathState::default();
        let second_path = first_path.clone();
        let first = match branch(&handler, &mut first_path) {
            ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample,
            decision => panic!("unexpected decision: {:?}", decision),
        };
        let uncommitted = match branch(&handler, &mut first_path) {
            ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample,
            decision => panic!("unexpected decision: {:?}", decision),
        };
        assert_eq!(first, uncommitted);
        assert!(!first_path.has_sampled_branch(), "admission alone is not a committed sample");
        assert!(!second_path.has_sampled_branch());

        assert!(!first_path.has_sampled_branch());
        handler.commit_sample(&mut first_path, &first);
        assert!(first_path.has_sampled_branch());
        assert!(!second_path.has_sampled_branch(), "sampling must remain path local");
        assert!(first_path.clone().has_sampled_branch(), "fork snapshot must inherit committed sampling");
        let next = match branch(&handler, &mut first_path) {
            ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample,
            decision => panic!("unexpected decision: {:?}", decision),
        };
        let sibling = match branch(&handler, &mut second_path.clone()) {
            ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample,
            decision => panic!("unexpected decision: {:?}", decision),
        };

        assert_ne!(first.preferred(), next.preferred());
        assert_eq!(first.preferred(), sibling.preferred());
    }

    /// branch-local 限制的判定准则：只截断 2^n 规模的分支点。
    ///
    /// 同一条路径上，不同分支点（不同 pc）各自的第一次 fork 都只带来线性 ×2 增长，必须
    /// 放行；`match` dispatch 这种由多个不同 pc 串起来的多路展开因此能完整展开。只有同一
    /// 条路径重复到达同一个分支点（循环体逐 lane）才会 2^n，从第二次 fork 起被限制。
    #[test]
    fn only_repeated_forks_at_the_same_branch_point_are_limited() {
        let limits = ExecutionLimits::default().with_max_forks_per_branch(1);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();
        let dispatch_arm = |pc, line| (pc, SourceLoc::new(1, line, 4, line, 20));

        // 一条路径依次经过 match 的 4 个 arm 判定：每个 arm 是不同 pc，都放行。
        for (pc, source_location) in [dispatch_arm(30, 10), dispatch_arm(40, 11), dispatch_arm(50, 12)] {
            assert!(matches!(
                handler.on_branch_fork(&mut path, Name::from_u32(3), pc, &[], source_location),
                ExecutionLimitDecision::Fork { .. }
            ));
        }
        assert_eq!(path.total_forks(), 3);

        // 逐 lane 循环体：同一个 pc 被同一条路径重复到达，第二次起截断。
        let (lane_pc, lane_location) = dispatch_arm(80, 100);
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), lane_pc, &[], lane_location),
            ExecutionLimitDecision::Fork { .. }
        ));
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), lane_pc, &[], lane_location),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerBranch { actual: 1, max: 1 })
        ));
    }

    /// region 级预算必须按静态分支点分别计数。否则 foreach 的首个 mask 分支会耗尽整段
    /// region 的预算，连同一区间内普通的 match/rounding 分支也会在首次到达时被具体化。
    /// 这会把本应完整覆盖的 opcode 分派错误地当成逐 lane 指数爆炸的一部分。
    #[test]
    fn region_fork_budget_keeps_the_first_fork_of_each_branch_point() {
        let limits = ExecutionLimits::default().with_region_fork_limit(SourceRegion::new(1, (10, 0), (20, 0)), 1);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();
        let arm = |pc, line| (pc, SourceLoc::new(1, line, 4, line, 20));

        let (pc, source_location) = arm(30, 11);
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), pc, &[], source_location),
            ExecutionLimitDecision::Fork { .. }
        ));
        // 第二个 arm 判定是另一个分支点，必须保留其首次 fork。
        let (pc, source_location) = arm(31, 12);
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), pc, &[], source_location),
            ExecutionLimitDecision::Fork { .. }
        ));
        // 同一分支点第二次到达才受限，仍可抑制逐 lane 指数展开。
        let (pc, source_location) = arm(30, 11);
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), pc, &[], source_location),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerRegion { actual: 1, max: 1, .. })
        ));
        // region 之外不受这份预算影响。
        let (pc, source_location) = arm(32, 30);
        assert!(matches!(
            handler.on_branch_fork(&mut path, Name::from_u32(3), pc, &[], source_location),
            ExecutionLimitDecision::Fork { .. }
        ));
    }

    /// 方向偏置：默认 50/50 的具体化抽样会把一半路径送进"注定非法"的那一侧；
    /// 配了偏置之后只有 1/denominator 的路径会抽到该方向。
    #[test]
    fn sample_bias_skews_concretization_away_from_the_suppressed_side() {
        let region = SourceRegion::new(1, (10, 0), (20, 0));
        let source_location = SourceLoc::new(1, 11, 4, 11, 20);
        let sampled = |limits: &ExecutionLimits| -> usize {
            let handler = ExecutionLimitHandler::new(limits);
            // 不同路径签名代表不同的兄弟路径，统计其中抽到 jump 方向的比例。
            (0..1024u64)
                .filter(|signature| {
                    let mut path = ExecutionLimitPathState::default();
                    path.path_signature = *signature;
                    match handler.on_branch_fork(&mut path, Name::from_u32(3), 30, &[], source_location) {
                        ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample.preferred(),
                        decision => panic!("unexpected decision: {:?}", decision),
                    }
                })
                .count()
        };

        let balanced =
            ExecutionLimits::default().with_region_fork_limit(region, 0).with_limit_behavior(LimitBehavior::Concretize);
        let biased = ExecutionLimits::default()
            .with_biased_region_fork_limit(region, 0, SampleBias { denominator: 16, direction: true })
            .with_limit_behavior(LimitBehavior::Concretize);

        // 无偏置时两个方向大致各半。
        let balanced_jumps = sampled(&balanced);
        assert!((400..=624).contains(&balanced_jumps), "无偏置时抽到 jump 的比例异常: {}/1024", balanced_jumps);
        // 有偏置时被压制方向只占 1/16 左右。
        let biased_jumps = sampled(&biased);
        assert!((20..=110).contains(&biased_jumps), "偏置 1/16 时抽到 jump 的比例异常: {}/1024", biased_jumps);
    }

    #[test]
    fn sample_bias_only_applies_inside_its_own_region() {
        let biased_region = SourceRegion::new(1, (10, 0), (20, 0));
        let limits = ExecutionLimits::default()
            .with_biased_region_fork_limit(biased_region, 0, SampleBias { denominator: 16, direction: true })
            .with_region_fork_limit(SourceRegion::new(1, (30, 0), (40, 0)), 0)
            .with_limit_behavior(LimitBehavior::Concretize);
        let handler = ExecutionLimitHandler::new(&limits);
        let outside = SourceLoc::new(1, 31, 4, 31, 20);

        // 另一个 region 没配偏置，仍然是 50/50 的均衡抽样。
        let jumps = (0..1024u64)
            .filter(|signature| {
                let mut path = ExecutionLimitPathState::default();
                path.path_signature = *signature;
                match handler.on_branch_fork(&mut path, Name::from_u32(3), 30, &[], outside) {
                    ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample.preferred(),
                    decision => panic!("unexpected decision: {:?}", decision),
                }
            })
            .count();
        assert!((400..=624).contains(&jumps), "未配偏置的 region 抽样比例异常: {}/1024", jumps);
    }

    #[test]
    fn region_fork_budgets_are_path_local() {
        let limits = ExecutionLimits::default().with_region_fork_limit(SourceRegion::new(1, (10, 0), (20, 0)), 1);
        let handler = ExecutionLimitHandler::new(&limits);
        let source_location = SourceLoc::new(1, 11, 4, 11, 20);
        let mut first = ExecutionLimitPathState::default();
        assert!(matches!(
            handler.on_branch_fork(&mut first, Name::from_u32(3), 30, &[], source_location),
            ExecutionLimitDecision::Fork { .. }
        ));
        let mut second = ExecutionLimitPathState::default();

        assert!(matches!(
            handler.on_branch_fork(&mut first, Name::from_u32(3), 30, &[], source_location),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerRegion { .. })
        ));
        assert!(matches!(
            handler.on_branch_fork(&mut second, Name::from_u32(3), 30, &[], source_location),
            ExecutionLimitDecision::Fork { .. }
        ));
    }

    /// 具体化抽样必须按路径分叉：否则同一个分支点在所有兄弟路径上都抽到同一个方向，
    /// 抽样退化成"把这个分支钉死成一个取值"（VVTYPE 里表现为所有路径 vtype 相同）。
    #[test]
    fn sibling_paths_sample_different_directions_after_they_fork() {
        let limits = ExecutionLimits::default()
            .with_region_fork_limit(SourceRegion::new(1, (10, 0), (20, 0)), 0)
            .with_limit_behavior(LimitBehavior::Concretize);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut left = ExecutionLimitPathState::default();
        let mut right = left.clone();
        // executor 在 fork 点做的事：父路径记 true 方向，子路径记 false 方向。
        left.advance_path_signature(true);
        right.advance_path_signature(false);

        let sampled = |path: &mut ExecutionLimitPathState| -> Vec<bool> {
            (0..8)
                .map(|index| {
                    match handler.on_branch_fork(
                        path,
                        Name::from_u32(3),
                        30 + index,
                        &[],
                        SourceLoc::new(1, 11 + index as u32, 4, 11 + index as u32, 20),
                    ) {
                        ExecutionLimitDecision::ConcretizeBranch { sample, .. } => sample.preferred(),
                        decision => panic!("unexpected decision: {:?}", decision),
                    }
                })
                .collect()
        };

        assert_ne!(sampled(&mut left), sampled(&mut right));
    }

    #[test]
    fn sibling_branch_budgets_are_path_local() {
        let limits = ExecutionLimits::default().with_max_forks_per_branch(1);
        let handler = ExecutionLimitHandler::new(&limits);
        let original = ExecutionLimitPathState::default();
        let mut first = original.clone();
        let mut second = original;

        assert!(matches!(branch(&handler, &mut first), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(branch(&handler, &mut second), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(
            branch(&handler, &mut first),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerBranch { actual: 1, max: 1 })
        ));
        assert!(matches!(
            branch(&handler, &mut second),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerBranch { actual: 1, max: 1 })
        ));
    }

    #[test]
    fn branch_percentage_uses_only_current_path_counts() {
        let limits = ExecutionLimits::default().with_max_fork_pct_per_branch(0.5).with_max_fork_pct_check_delay(0);
        let handler = ExecutionLimitHandler::new(&limits);
        let selected_scope = scope();
        let mut selected_path = ExecutionLimitPathState::default();
        selected_path.total_forks = 10;
        selected_path.branch_forks.insert(selected_scope.clone(), 6);
        let mut sibling_path = selected_path.clone();
        sibling_path.total_forks = 1000;
        sibling_path.branch_forks.insert(selected_scope, 1);

        assert!(matches!(
            branch(&handler, &mut selected_path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForkPctPerBranch { .. })
        ));
        assert!(matches!(branch(&handler, &mut sibling_path), ExecutionLimitDecision::Fork { .. }));
    }

    #[test]
    fn unlimited_execution_crosses_32_bit_counts() {
        let limits = ExecutionLimits::default().with_limit_behavior(LimitBehavior::Truncate);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState {
            control_flow_steps: u32::MAX.into(),
            total_forks: u32::MAX.into(),
            ..Default::default()
        };

        assert_eq!(handler.on_call(&mut path), ExecutionLimitDecision::Continue);
        assert_eq!(path.control_flow_steps(), u64::from(u32::MAX) + 1);
        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { .. }));
        assert!(matches!(monomorphize(&handler, &mut path), ExecutionLimitDecision::Fork { .. }));
        assert_eq!(path.total_forks(), u64::from(u32::MAX) + 2);
        assert!(!path.has_sampled_branch());
    }

    #[test]
    fn maximum_backjump_budget_reports_next_attempt() {
        let limits = ExecutionLimits::default().with_max_backjumps_per_loop(u32::MAX);
        let handler = ExecutionLimitHandler::new(&limits);
        let function = Name::from_u32(3);
        let target = 10;
        let mut path = ExecutionLimitPathState::default();
        let scope = handler.loop_scope(function, target, &[], SourceLoc::unknown());
        path.loop_counts.insert(scope, u32::MAX.into());
        let ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxBackjumpsPerLoop { actual, max, .. }) =
            handler.on_goto(&mut path, function, target, target, &[])
        else {
            panic!("最后一次允许的回跳之后必须触限");
        };
        assert_eq!(actual, u64::from(max) + 1);
    }

    #[test]
    fn default_handler_only_tracks_path_forks() {
        let limits = ExecutionLimits::default();
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();

        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert_eq!(path.total_forks, 1);
        assert!(path.branch_forks.is_empty());
    }

    #[test]
    fn monomorphize_forks_are_only_in_the_percentage_denominator() {
        let limits = ExecutionLimits::default().with_max_fork_pct_per_branch(0.5).with_max_fork_pct_check_delay(0);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();

        assert!(matches!(monomorphize(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 1 }));
        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 2 }));
        assert!(matches!(
            branch(&handler, &mut path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForkPctPerBranch {
                branch_actual: 2,
                path_actual: 3,
                ..
            })
        ));
    }

    #[test]
    fn branch_percentage_uses_pre_fork_ratio_and_strict_greater_than() {
        let limits = ExecutionLimits::default().with_max_fork_pct_per_branch(0.5).with_max_fork_pct_check_delay(0);
        let handler = ExecutionLimitHandler::new(&limits);
        let selected_scope = scope();
        let mut path = ExecutionLimitPathState::default();
        path.total_forks = 10;
        path.branch_forks.insert(selected_scope, 5);

        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 10 }));
        assert!(matches!(
            branch(&handler, &mut path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForkPctPerBranch {
                branch_actual: 6,
                path_actual: 11,
                ..
            })
        ));
    }

    #[test]
    fn branch_percentage_check_delay_uses_current_path_total() {
        let limits = ExecutionLimits::default().with_max_fork_pct_per_branch(0.5).with_max_fork_pct_check_delay(4);
        let handler = ExecutionLimitHandler::new(&limits);
        let selected_scope = scope();
        let mut path = ExecutionLimitPathState::default();
        path.total_forks = 4;
        path.branch_forks.insert(selected_scope, 4);

        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 4 }));
        assert!(matches!(
            branch(&handler, &mut path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForkPctPerBranch {
                branch_actual: 5,
                path_actual: 5,
                check_delay: 4,
                ..
            })
        ));
    }

    #[test]
    fn path_fork_limit_counts_branch_and_monomorphize_forks() {
        let limits = ExecutionLimits::default().with_max_forks_per_path(2);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();

        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(monomorphize(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 1 }));
        assert!(matches!(
            branch(&handler, &mut path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerPath { actual: 2, max: 2 })
        ));
    }

    #[test]
    fn region_does_not_gate_path_fork_accounting() {
        let limits = ExecutionLimits::default()
            .with_max_forks_per_path(1)
            .with_limit_region(SourceRegion::from_source_loc(SourceLoc::new(2, 20, 0, 30, 0)));
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();

        assert!(matches!(branch(&handler, &mut path), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(
            branch(&handler, &mut path),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerPath { actual: 1, max: 1 })
        ));
    }

    #[test]
    fn branch_local_limit_only_applies_inside_selected_region() {
        let limits = ExecutionLimits::default()
            .with_max_forks_per_branch(0)
            .with_limit_region(SourceRegion::from_source_loc(SourceLoc::new(1, 20, 0, 30, 0)));
        let handler = ExecutionLimitHandler::new(&limits);
        let mut outside = ExecutionLimitPathState::default();
        let mut inside = ExecutionLimitPathState::default();

        assert!(matches!(branch(&handler, &mut outside), ExecutionLimitDecision::Fork { fork_id: 0 }));
        assert!(matches!(
            handler.on_branch_fork(&mut inside, Name::from_u32(99), 30, &[], SourceLoc::new(1, 25, 0, 25, 4)),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxForksPerBranch { actual: 0, max: 0 })
        ));
    }

    #[test]
    fn narrower_region_branch_budget_overrides_general_region_budget() {
        let broad = SourceRegion::from_source_loc(SourceLoc::new(1, 20, 0, 40, 0));
        let narrow = SourceRegion::from_source_loc(SourceLoc::new(1, 25, 0, 30, 0));
        let limits = ExecutionLimits::default()
            .with_max_forks_per_branch(1)
            .with_limit_region(broad)
            .with_branch_region_limit(narrow, 0)
            .with_limit_behavior(LimitBehavior::Concretize);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut narrow_path = ExecutionLimitPathState::default();
        let mut broad_path = ExecutionLimitPathState::default();

        assert!(matches!(
            handler.on_branch_fork(&mut narrow_path, Name::from_u32(99), 30, &[], SourceLoc::new(1, 27, 0, 27, 4)),
            ExecutionLimitDecision::ConcretizeBranch {
                reason: ExecutionLimitReason::MaxForksPerBranch { actual: 0, max: 0 },
                ..
            }
        ));
        assert!(matches!(
            handler.on_branch_fork(&mut broad_path, Name::from_u32(99), 30, &[], SourceLoc::new(1, 35, 0, 35, 4)),
            ExecutionLimitDecision::Fork { fork_id: 0 }
        ));
    }

    #[test]
    fn sibling_loop_counts_are_path_local() {
        let limits = ExecutionLimits::default().with_max_backjumps_per_loop(0);
        let handler = ExecutionLimitHandler::new(&limits);
        let original = ExecutionLimitPathState::default();
        let mut first = original.clone();
        let mut second = original;

        assert!(matches!(
            handler.on_goto(&mut first, Name::from_u32(3), 10, 10, &[]),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxBackjumpsPerLoop {
                target: 10,
                actual: 1,
                max: 0,
            })
        ));
        assert!(matches!(
            handler.on_goto(&mut second, Name::from_u32(3), 10, 10, &[]),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxBackjumpsPerLoop {
                target: 10,
                actual: 1,
                max: 0,
            })
        ));
    }

    #[test]
    fn goto_without_source_location_does_not_match_source_region() {
        let selected = SourceLoc::new(1, 10, 0, 10, 4);
        let limits = ExecutionLimits::default()
            .with_max_backjumps_per_loop(0)
            .with_limit_region(SourceRegion::from_source_loc(selected));
        let source_only = ExecutionLimitHandler::new(&limits);
        let mut source_path = ExecutionLimitPathState::default();

        assert_eq!(
            source_only.on_goto(&mut source_path, Name::from_u32(3), 10, 10, &[]),
            ExecutionLimitDecision::Continue
        );
    }

    #[test]
    fn path_depth_precedes_loop_limit_for_conditional_jump() {
        let limits = ExecutionLimits::default().with_max_path_depth(0).with_max_backjumps_per_loop(0);
        let handler = ExecutionLimitHandler::new(&limits);
        let mut path = ExecutionLimitPathState::default();

        assert!(matches!(
            handler.on_conditional_jump(&mut path, Name::from_u32(3), 10, 10, &[], SourceLoc::unknown(),),
            ExecutionLimitDecision::Truncate(ExecutionLimitReason::MaxPathDepth { actual: 1, max: 0 })
        ));
        assert!(path.loop_counts.is_empty());
    }
}
