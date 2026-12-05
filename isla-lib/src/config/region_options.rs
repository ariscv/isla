//! 分段合并候选与只读诊断；执行前确定，进程内保持不变。
use crate::error::ReasonCategory;
use crate::executor::SpeculativeRejectReason;
use std::collections::BTreeMap;
use std::sync::OnceLock;

pub use super::path_merge::RegionOptions;

static OPTIONS: OnceLock<RegionOptions> = OnceLock::new();
static DEFAULT_OPTIONS: OnceLock<RegionOptions> = OnceLock::new();

impl Default for RegionOptions {
    fn default() -> Self {
        Self::from_config(&super::ExecutionLimitsConfig::default())
    }
}

impl RegionOptions {
    pub fn merge_depth_limit(&self) -> Option<usize> {
        match self.max_merge_depth {
            None => None,
            Some(-1) => None,
            Some(value) => Some(usize::try_from(value).expect("区域嵌套配置必须已校验")),
        }
    }
    pub fn validate(&self) -> Result<(), String> {
        if let Some(value) = self.max_merge_depth {
            if value != -1 && (value <= 0 || usize::try_from(value).is_err()) {
                return Err("max_merge_depth 必须为正整数或 -1（不设区域上限）".into());
            }
        }
        if self.no_smt_keep_bool_proofs && (!self.no_smt || self.skip_bool_proofs) {
            return Err("no_smt_keep_bool_proofs 需要 no_smt=true 且 skip_bool_proofs=false".into());
        }
        if self.same_context_sites.len() > 2 {
            return Err("same_context_sites 最多选择两个位置".into());
        }
        for site in self.query_dump_sites.iter().chain(&self.same_context_sites) {
            if site.is_empty() || site.trim() != site {
                return Err("诊断位置必须非空且不含首尾空格".into());
            }
        }
        if !self.query_dump_sites.is_empty() && self.query_dump_dir.is_none() {
            return Err("query_dump_sites 需要 query_dump_dir".into());
        }
        for path in [&self.query_dump_dir, &self.obligation_dump_dir].into_iter().flatten() {
            if path.as_os_str().is_empty() {
                return Err("诊断导出目录不能为空".into());
            }
        }
        Ok(())
    }

    /// 某一类别至少有一个原因允许局部恢复时，汇总显示为开启。
    pub(crate) fn partial_commit_categories(&self) -> BTreeMap<ReasonCategory, bool> {
        let mut categories = BTreeMap::from(ReasonCategory::ALL.map(|category| (category, false)));
        for &reason in SpeculativeRejectReason::ALL {
            // 操作数切分与求解拒绝有独立的局部恢复入口。
            if reason.verified_prefix(self)
                || reason.partial_commit(self)
                || (reason == SpeculativeRejectReason::RetryOperand && self.partial_commit_retry_operand)
            {
                categories.insert(reason.category(), true);
            }
        }
        categories
    }

    /// 沿用 SMT 配置的进程内冻结约定；重复传入相同值可用，更改配置直接终止。
    pub fn configure(&self) {
        self.validate().expect("区域配置必须在执行前通过校验");
        assert_eq!(OPTIONS.get_or_init(|| self.clone()), self, "不能更改已经初始化的区域配置");
    }

    pub fn current() -> &'static Self {
        OPTIONS.get().unwrap_or_else(|| DEFAULT_OPTIONS.get_or_init(Self::default))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn partial_commit_categories_report_effective_switches() {
        use serde_json::json;
        let report = |options: &RegionOptions| serde_json::to_value(options.partial_commit_categories()).unwrap();
        let mut options = RegionOptions::default();
        assert_eq!(
            report(&options),
            json!({
                "Indeterminate": true, "Limit": true, "NeedsConcretization": true,
                "StateIncompatible": false, "Unsupported": true, "SemanticPolicy": true, "ProgramStop": false
            })
        );
        options.partial_commit_prefix = false;
        assert_eq!(
            report(&options),
            json!({
                "Indeterminate": true, "Limit": true, "NeedsConcretization": true,
                "StateIncompatible": false, "Unsupported": false, "SemanticPolicy": false, "ProgramStop": false
            })
        );
        options.partial_commit_prefix = true;
        assert_eq!(report(&options), report(&RegionOptions::default()));
    }

    #[test]
    fn region_options_defaults_match_configuration() {
        assert_eq!(toml::from_str::<RegionOptions>("").unwrap(), RegionOptions::default());
        assert_eq!(RegionOptions::current(), &RegionOptions::default());
        assert_eq!(RegionOptions::default().bool_proof_rlimit, 0);
    }
}
