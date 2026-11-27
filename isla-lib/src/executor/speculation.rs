//! 推演的拒绝标签、统计与强制失败诊断；区域边界负责捕获拒绝并回滚。

use std::collections::BTreeMap;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use serde::{Deserialize, Serialize};

use crate::error::{qualified_reason_enum, ReasonCategory};
use serde_json::{json, Value};

/// 推演状态属于执行帧；调用、冻结和恢复时原样传递。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SpeculationMode {
    #[default]
    Off,
    On,
}

macro_rules! speculative_reject_reasons {
    ($($(#[$attr:meta])* $variant:ident => $category:ident,)*) => {
        qualified_reason_enum! {
            /// 上层位置优先报告来源；直接使用底层分叉接口时报告对应底层标签。
            #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub enum SpeculativeRejectReason {
                $($(#[$attr])* $variant => $category,)*
            }
        }

        impl Serialize for SpeculativeRejectReason {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_str(self.reason_name())
            }
        }

        impl<'de> Deserialize<'de> for SpeculativeRejectReason {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let name = String::deserialize(deserializer)?;
                match name.as_str() {
                    $(qualified_reason_enum!(@name SpeculativeRejectReason, $variant) => Ok(Self::$variant),)*
                    _ => Err(serde::de::Error::unknown_variant(
                        &name, &[$(qualified_reason_enum!(@name SpeculativeRejectReason, $variant)),*])),
                }
            }
        }

        impl SpeculativeRejectReason {
            pub(crate) const ALL: &'static [Self] = &[$(Self::$variant),*];
        }
    };
}

speculative_reject_reasons! {
    UnknownFiniteDomain => Indeterminate,
    UnknownZ3 => Indeterminate,
    Z3Timeout => Limit,
    Z3ResourceExhausted => Limit,
    UnknownDeferredMode => Indeterminate,
    ExitUnsat => SemanticPolicy,
    SymbolicAssertion => SemanticPolicy,
    PathTimeout => Limit,
    ProgramStopped => ProgramStop,
    NoJoin => Unsupported,
    HasBackEdge => Unsupported,
    ExceptionCheck => Unsupported,
    RegionEscaped => Unsupported,
    StackEscaped => Unsupported,
    StepBudget => Limit,
    NestingLimit => Limit,
    FragmentLimit => Limit,
    /// 平铺循环的继续/退出前沿不能在同一边界收敛。
    StateEffect => StateIncompatible,
    ImpureMemoryRead => StateIncompatible,
    UnknownExtern => Unsupported,
    RecursiveEffect => Unsupported,
    CalleeStateWrite => StateIncompatible,
    RegisterReadAfterWrite => StateIncompatible,
    RepeatedRegisterWrite => StateIncompatible,
    RegisterReadWrite => StateIncompatible,
    RegisterSequence => StateIncompatible,
    RelaxedRegister => StateIncompatible,
    IncompatibleState => StateIncompatible,
    UnionPayload => StateIncompatible,
    DepthMismatch => StateIncompatible,
    LoopHistoryMismatch => StateIncompatible,
    SamplingState => StateIncompatible,
    PolicyOff => SemanticPolicy,
    SymbolicJump => Unsupported,
    Monomorphize => NeedsConcretization,
    ExpressionRetry => NeedsConcretization,
    UnaryRetry => NeedsConcretization,
    BinaryRetry => NeedsConcretization,
    VariadicRetry => NeedsConcretization,
    SpecialCallRetry => NeedsConcretization,
    IntegerConversion => NeedsConcretization,
    RetryCondition => NeedsConcretization,
    SymbolicValueEnumeration => NeedsConcretization,
    RetryOperand => NeedsConcretization,
    AnnouncePc => NeedsConcretization,
    Interrupt => SemanticPolicy,
    ZeroInstruction => SemanticPolicy,
    LimitSampling => Limit,
    LimitTruncation => Limit,
    Assume => SemanticPolicy,
    Assert => SemanticPolicy,
    Arbitrary => SemanticPolicy,
    Exit => SemanticPolicy,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum StateEffectReason {
    ZeroByteWrite,
    OpaqueRangeOverlap,
    MissingRamVersion,
    CustomRegion,
    RemoteArmNotTransferable,
    LoopMemoryWrite,
    LoopExitShape,
    LoopRegisterOrder,
    LoopExitPrefix,
    IndirectWriteDepth,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum RetryOperandKind {
    WriteWidth,
    ReadWidth,
    Address,
    IntegerConversion,
    Condition,
    GuardedValue,
    Index,
    Scalar,
}

#[derive(Clone, Debug, Default)]
pub(crate) enum RejectionDetail {
    #[default]
    General,
    StateEffect(StateEffectReason),
    StaticPrimitive(Arc<str>),
    StaticReset(Option<Arc<str>>),
    RetryOperand(RetryOperandKind),
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum RejectionStage {
    StaticAdmission,
    CandidateRetry,
    ArmExecution,
    ChildPropagation,
    FinalDelivery,
}

#[derive(Debug)]
pub(crate) struct RejectionEvent {
    pub id: usize,
    pub attempt: Option<usize>,
    pub root_attempt: Option<usize>,
    pub fragment: Option<usize>,
    pub counted: AtomicBool,
}

/// 错误及其副本共用事件。关闭诊断时无需分配事件。
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct RejectionProvenance {
    pub(crate) detail: RejectionDetail,
    pub(crate) stage: RejectionStage,
    pub(crate) event: Option<Arc<RejectionEvent>>,
}

impl RejectionProvenance {
    pub(crate) fn new(detail: RejectionDetail, stage: RejectionStage, arm: Option<crate::smt::LogicalArm>) -> Self {
        use super::stats::merge_diagnostics as diagnostics;
        static NEXT_REJECTION: AtomicUsize = AtomicUsize::new(1);
        let event = diagnostics::enabled().then(|| {
            Arc::new(RejectionEvent {
                id: NEXT_REJECTION.fetch_add(1, Ordering::Relaxed),
                attempt: diagnostics::current_attempt(),
                root_attempt: diagnostics::root_attempt(),
                fragment: arm.map(crate::smt::LogicalArm::id),
                counted: AtomicBool::new(false),
            })
        });
        Self { detail, stage, event }
    }
}

#[cfg(test)]
impl Default for RejectionProvenance {
    fn default() -> Self {
        Self::new(RejectionDetail::General, RejectionStage::ArmExecution, None)
    }
}

#[derive(PartialEq, Eq)]
enum PrefixRecovery {
    Disabled,
    Ordinary,
    Nested,
}

impl SpeculativeRejectReason {
    pub(crate) fn is_indeterminate(self) -> bool {
        matches!(
            self,
            Self::UnknownFiniteDomain
                | Self::UnknownZ3
                | Self::Z3Timeout
                | Self::Z3ResourceExhausted
                | Self::UnknownDeferredMode
                | Self::PathTimeout
        )
    }

    pub(crate) fn partial_commit(self, options: &crate::config::RegionOptions) -> bool {
        match self {
            Self::UnknownFiniteDomain => options.partial_commit_finite_domain,
            Self::UnknownZ3 => options.partial_commit_unknown_z3,
            Self::Z3Timeout => options.partial_commit_z3_timeout,
            Self::Z3ResourceExhausted => options.partial_commit_z3_resource_exhausted,
            Self::UnknownDeferredMode => options.partial_commit_deferred_mode,
            _ => false,
        }
    }

    pub(crate) fn verified_prefix(self, options: &crate::config::RegionOptions) -> bool {
        self.prefix_recovery(options) != PrefixRecovery::Disabled
    }

    pub(super) fn nested_verified_prefix(self, options: &crate::config::RegionOptions) -> bool {
        self.prefix_recovery(options) == PrefixRecovery::Nested
    }

    fn prefix_recovery(self, options: &crate::config::RegionOptions) -> PrefixRecovery {
        use PrefixRecovery::{Disabled, Nested, Ordinary};
        if !options.partial_commit_prefix {
            return Disabled;
        }
        let (enabled, recovery) = match self {
            Self::UnknownFiniteDomain
            | Self::UnknownZ3
            | Self::Z3Timeout
            | Self::Z3ResourceExhausted
            | Self::UnknownDeferredMode => (self.partial_commit(options), Nested),
            Self::Monomorphize
            | Self::ExpressionRetry
            | Self::UnaryRetry
            | Self::BinaryRetry
            | Self::VariadicRetry
            | Self::SpecialCallRetry
            | Self::IntegerConversion
            | Self::RetryCondition
            | Self::SymbolicValueEnumeration
            | Self::RetryOperand => (options.partial_commit_retry_operand, Nested),
            // RegionEscaped 可在执行前检查被调函数时产生；已越界的帧没有指令保存点。
            Self::NoJoin | Self::HasBackEdge | Self::ExceptionCheck | Self::NestingLimit | Self::RegionEscaped => {
                (options.partial_commit_structure, Ordinary)
            }
            Self::StateEffect
            | Self::ImpureMemoryRead
            | Self::UnknownExtern
            | Self::CalleeStateWrite
            | Self::RegisterReadAfterWrite
            | Self::RepeatedRegisterWrite
            | Self::RegisterReadWrite => (options.partial_commit_state_effect, Ordinary),
            Self::PolicyOff => (options.partial_commit_control, Nested),
            // 这些指令在普通根前沿重试，保留原有控制、事件和终态处理。
            Self::Interrupt | Self::ZeroInstruction | Self::Assume | Self::Assert | Self::Arbitrary | Self::Exit => {
                (options.partial_commit_control, Ordinary)
            }
            // 安全义务、预算、动态越界及汇合错误不等于某一条可重试指令。
            Self::ExitUnsat
            | Self::SymbolicAssertion
            | Self::PathTimeout
            | Self::ProgramStopped
            | Self::StepBudget
            | Self::FragmentLimit
            | Self::StackEscaped
            | Self::RegisterSequence
            | Self::RelaxedRegister
            | Self::IncompatibleState
            | Self::UnionPayload
            | Self::DepthMismatch
            | Self::LoopHistoryMismatch
            | Self::SamplingState
            // 这些条件没有可用的普通前缀恢复入口。
            | Self::RecursiveEffect
            | Self::SymbolicJump
            | Self::AnnouncePc
            | Self::LimitSampling
            | Self::LimitTruncation => return Disabled,
        };
        if enabled {
            recovery
        } else {
            Disabled
        }
    }

    /// 准入拒绝时尚在分叉指令，父区域仍有完整的臂与预算。
    pub(super) fn split_admission(self, options: &crate::config::RegionOptions) -> bool {
        match self {
            // 同一标签也用于执行中越过区域边界。只有准入检查可直接拆分。
            Self::NoJoin
            | Self::HasBackEdge
            | Self::ExceptionCheck
            | Self::NestingLimit
            | Self::RegionEscaped
            | Self::StateEffect
            | Self::CalleeStateWrite => self.verified_prefix(options),
            _ => false,
        }
    }
}

impl fmt::Display for SpeculativeRejectReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.reason_name())
    }
}

pub(super) fn reason_category_counts(
    reasons: &BTreeMap<SpeculativeRejectReason, usize>,
) -> BTreeMap<ReasonCategory, usize> {
    let mut categories = BTreeMap::new();
    for (reason, count) in reasons {
        *categories.entry(reason.category()).or_default() += count;
    }
    categories
}

/// 每组 TaskState 独立持有统计，fork 的任务共享它；无需借用 IR 即可生成快照。
/// 收尾打印和周期快照可调用 TaskState::speculation_stats().reject_json()。
pub struct SpeculationStats {
    enabled: bool,
    reason_counts: Mutex<BTreeMap<SpeculativeRejectReason, usize>>,
}

impl Default for SpeculationStats {
    fn default() -> Self {
        Self::new(std::env::var_os("ISLA_STATS").as_deref() == Some(std::ffi::OsStr::new("1")))
    }
}

impl SpeculationStats {
    pub fn new(enabled: bool) -> Self {
        Self { enabled, reason_counts: Mutex::new(BTreeMap::new()) }
    }

    pub(super) fn record_reject(&self, reason: SpeculativeRejectReason) {
        if self.enabled {
            let mut counts = self.reason_counts.lock().unwrap();
            let count = counts.entry(reason).or_default();
            *count = count.checked_add(1).expect("推演拒绝计数溢出");
        }
    }

    pub fn reject_json(&self) -> Value {
        let counts = self.reason_counts.lock().unwrap();
        json!({
            "total": counts.values().sum::<usize>(),
            "reason_counts": *counts,
            "category_counts": reason_category_counts(&counts)
        })
    }

    /// 只在尚无执行线程运行时清零，沿用 ExecutionStats 的约定。
    pub fn reset(&self) {
        self.reason_counts.lock().unwrap().clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::RegionOptions;
    use serde_json::json;

    #[test]
    fn verified_prefix_requires_master_and_the_specific_reason_category() {
        use SpeculativeRejectReason::*;
        type Enable = fn(&mut RegionOptions);
        let categories: [(Enable, &[SpeculativeRejectReason]); 9] = [
            (|options| options.partial_commit_finite_domain = true, &[UnknownFiniteDomain]),
            (|options| options.partial_commit_unknown_z3 = true, &[UnknownZ3]),
            (|options| options.partial_commit_z3_timeout = true, &[Z3Timeout]),
            (|options| options.partial_commit_z3_resource_exhausted = true, &[Z3ResourceExhausted]),
            (|options| options.partial_commit_deferred_mode = true, &[UnknownDeferredMode]),
            (
                |options| options.partial_commit_retry_operand = true,
                &[
                    Monomorphize,
                    ExpressionRetry,
                    UnaryRetry,
                    BinaryRetry,
                    VariadicRetry,
                    SpecialCallRetry,
                    IntegerConversion,
                    RetryCondition,
                    SymbolicValueEnumeration,
                    RetryOperand,
                ],
            ),
            (
                |options| options.partial_commit_structure = true,
                &[NoJoin, HasBackEdge, ExceptionCheck, NestingLimit, RegionEscaped],
            ),
            (
                |options| options.partial_commit_state_effect = true,
                &[
                    StateEffect,
                    ImpureMemoryRead,
                    UnknownExtern,
                    CalleeStateWrite,
                    RegisterReadAfterWrite,
                    RepeatedRegisterWrite,
                    RegisterReadWrite,
                ],
            ),
            (
                |options| options.partial_commit_control = true,
                &[PolicyOff, Interrupt, ZeroInstruction, Assume, Assert, Arbitrary, Exit],
            ),
        ];
        let excluded = [
            ExitUnsat,
            SymbolicAssertion,
            PathTimeout,
            ProgramStopped,
            StackEscaped,
            StepBudget,
            FragmentLimit,
            RecursiveEffect,
            RegisterSequence,
            RelaxedRegister,
            IncompatibleState,
            UnionPayload,
            DepthMismatch,
            LoopHistoryMismatch,
            SamplingState,
            SymbolicJump,
            AnnouncePc,
            LimitSampling,
            LimitTruncation,
        ];
        let reasons: Vec<_> =
            categories.iter().flat_map(|(_, reasons)| reasons.iter()).chain(&excluded).copied().collect();
        let disabled = RegionOptions {
            partial_commit_prefix: false,
            partial_commit_finite_domain: false,
            partial_commit_unknown_z3: false,
            partial_commit_z3_timeout: false,
            partial_commit_z3_resource_exhausted: false,
            partial_commit_deferred_mode: false,
            partial_commit_retry_operand: false,
            partial_commit_structure: false,
            partial_commit_state_effect: false,
            partial_commit_control: false,
            ..Default::default()
        };
        let master = RegionOptions { partial_commit_prefix: true, ..disabled.clone() };
        for reason in &reasons {
            assert!(!reason.verified_prefix(&disabled), "{reason:?}");
            assert!(!reason.verified_prefix(&master), "{reason:?}");
            assert!(!reason.split_admission(&disabled), "{reason:?}");
            assert!(!reason.split_admission(&master), "{reason:?}");
        }
        for (enable, accepted) in categories {
            let mut options = disabled.clone();
            enable(&mut options);
            for reason in &reasons {
                assert!(!reason.verified_prefix(&options), "{reason:?}");
                assert!(!reason.nested_verified_prefix(&options), "{reason:?}");
                assert!(!reason.split_admission(&options), "{reason:?}");
            }
            options.partial_commit_prefix = true;
            for reason in &reasons {
                assert_eq!(reason.verified_prefix(&options), accepted.contains(reason), "{reason:?}");
                let nested = accepted.contains(reason)
                    && (reason.is_indeterminate()
                        || matches!(
                            reason,
                            Monomorphize
                                | ExpressionRetry
                                | UnaryRetry
                                | BinaryRetry
                                | VariadicRetry
                                | SpecialCallRetry
                                | IntegerConversion
                                | RetryCondition
                                | SymbolicValueEnumeration
                                | RetryOperand
                                | PolicyOff
                        ));
                assert_eq!(reason.nested_verified_prefix(&options), nested, "{reason:?}");
                let admission = match reason {
                    NoJoin | HasBackEdge | ExceptionCheck | RegionEscaped | NestingLimit => {
                        options.partial_commit_structure
                    }
                    StateEffect | CalleeStateWrite => options.partial_commit_state_effect,
                    _ => false,
                };
                assert_eq!(reason.split_admission(&options), admission, "{reason:?}");
            }
        }
    }

    #[test]
    fn every_rejection_reason_has_the_expected_category() {
        use ReasonCategory::*;
        use SpeculativeRejectReason::*;
        let expected: &[(ReasonCategory, &[SpeculativeRejectReason])] = &[
            (ProgramStop, &[ProgramStopped]),
            (Indeterminate, &[UnknownFiniteDomain, UnknownZ3, UnknownDeferredMode]),
            (
                Limit,
                &[
                    Z3Timeout,
                    Z3ResourceExhausted,
                    PathTimeout,
                    StepBudget,
                    NestingLimit,
                    FragmentLimit,
                    LimitSampling,
                    LimitTruncation,
                ],
            ),
            (
                NeedsConcretization,
                &[
                    Monomorphize,
                    ExpressionRetry,
                    UnaryRetry,
                    BinaryRetry,
                    VariadicRetry,
                    SpecialCallRetry,
                    IntegerConversion,
                    RetryCondition,
                    SymbolicValueEnumeration,
                    RetryOperand,
                    AnnouncePc,
                ],
            ),
            (
                StateIncompatible,
                &[
                    StateEffect,
                    ImpureMemoryRead,
                    CalleeStateWrite,
                    RegisterReadAfterWrite,
                    RepeatedRegisterWrite,
                    RegisterReadWrite,
                    RegisterSequence,
                    RelaxedRegister,
                    IncompatibleState,
                    UnionPayload,
                    DepthMismatch,
                    LoopHistoryMismatch,
                    SamplingState,
                ],
            ),
            (
                Unsupported,
                &[
                    NoJoin,
                    HasBackEdge,
                    ExceptionCheck,
                    RegionEscaped,
                    StackEscaped,
                    UnknownExtern,
                    RecursiveEffect,
                    SymbolicJump,
                ],
            ),
            (
                SemanticPolicy,
                &[ExitUnsat, SymbolicAssertion, PolicyOff, Interrupt, ZeroInstruction, Assume, Assert, Arbitrary, Exit],
            ),
        ];
        let mut tested = std::collections::BTreeSet::new();
        for &(category, reasons) in expected {
            for &reason in reasons {
                assert!(tested.insert(reason.reason_name()), "{reason:?}");
                assert_eq!(reason.category(), category, "{reason:?}");
            }
        }
        assert_eq!(tested, SpeculativeRejectReason::REASON_NAMES.iter().copied().collect());
    }

    #[test]
    fn every_rejection_reason_uses_its_variant_name() {
        let type_name = std::any::type_name::<SpeculativeRejectReason>().rsplit("::").next().unwrap();
        for &reason in SpeculativeRejectReason::ALL {
            let name = format!("{type_name}::{reason:?}");
            let serialized = serde_json::to_value(reason).unwrap();
            assert_eq!(serialized, json!(name));
            assert_eq!(reason.to_string(), name);
            assert_eq!(serde_json::from_value::<SpeculativeRejectReason>(serialized).unwrap(), reason);
        }
    }

    #[test]
    fn speculation_stats_disabled_does_not_count() {
        let stats = SpeculationStats::new(false);
        stats.record_reject(SpeculativeRejectReason::SymbolicJump);
        assert_eq!(stats.reject_json(), json!({"total": 0, "reason_counts": {}, "category_counts": {}}));
    }

    #[test]
    fn speculation_stats_counts_reasons_across_threads_and_resets() {
        let stats = SpeculationStats::new(true);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                let stats = &stats;
                scope.spawn(move || {
                    stats.record_reject(SpeculativeRejectReason::SymbolicJump);
                    stats.record_reject(SpeculativeRejectReason::RetryOperand);
                    stats.record_reject(SpeculativeRejectReason::AnnouncePc);
                });
            }
        });
        assert_eq!(
            stats.reject_json(),
            json!({"total": 12,
            "reason_counts": {"SpeculativeRejectReason::SymbolicJump": 4, "SpeculativeRejectReason::RetryOperand": 4,
                "SpeculativeRejectReason::AnnouncePc": 4},
            "category_counts": {"Unsupported": 4, "NeedsConcretization": 8}})
        );
        stats.reset();
        assert_eq!(stats.reject_json(), json!({"total": 0, "reason_counts": {}, "category_counts": {}}));
    }
}

/// 强制合并失败必须终止整个运行，不能只终止某个 worker。
pub const FORCE_MERGE_EXIT_CODE: i32 = 86;

pub(super) fn force_diagnostic(
    rule: Option<usize>,
    function: &str,
    pc: usize,
    location: crate::source_loc::SourceLoc,
    error: &crate::error::ExecError,
    origin: Option<(String, usize, crate::source_loc::SourceLoc)>,
    symtab: &crate::ir::Symtab,
) -> String {
    use crate::error::ExecError;
    let (reason, rejected_function, rejected_pc, rejected_location) = match error {
        ExecError::SpeculativeReject { reason, function, pc, location, .. } => {
            (*reason, Some(*function), *pc, *location)
        }
        ExecError::Smt(error) | ExecError::Unproven(error) => (error.reject_reason(), None, pc, error.source_loc()),
        ExecError::Timeout => (SpeculativeRejectReason::PathTimeout, None, pc, location),
        _ => (SpeculativeRejectReason::IncompatibleState, None, pc, location),
    };
    let mut record = json!({"kind":"force_region_merge_failure", "rule":rule, "function":function,
        "branch_pc":pc, "source_loc":location, "reason":reason,
        "rejected_function_id":rejected_function, "rejected_pc":rejected_pc,
        "rejected_source_loc":rejected_location, "force_origin":origin, "cause":error.query_failure().map(|cause|cause.diagnostic()), "error":error.to_string()});
    use super::stats::merge_diagnostics as diagnostics;
    if diagnostics::enabled() && matches!(error, ExecError::SpeculativeReject { .. }) {
        diagnostics::attach_rejection(&mut record, error, symtab, RejectionStage::FinalDelivery);
    }
    record.to_string()
}

pub(super) fn force_failure<B: crate::bitvector::BV>(
    frame: &super::LocalFrame<B>,
    state: &super::TaskState<B>,
    shared: &crate::ir::SharedState<B>,
    location: crate::source_loc::SourceLoc,
    error: &crate::error::ExecError,
) -> ! {
    let rule = state
        .execution_limits
        .as_ref()
        .and_then(|limits| {
            limits.merge_rule(frame.function_name, location).or_else(|| {
                frame
                    .region_execution
                    .as_ref()
                    .and_then(|execution| limits.merge_rule(execution.origin.0, execution.origin.2))
            })
        })
        .map(|(index, _)| index);
    let origin = frame.region_execution.as_ref().map(|execution| {
        let (function, pc, location) = execution.origin;
        (crate::zencode::decode(shared.symtab.to_str(function)), pc, location)
    });
    // 显式 Off 在分支入口直接触发强退，尚未经过 try_region 的失败记账。
    if matches!(error, crate::error::ExecError::SpeculativeReject { reason: SpeculativeRejectReason::PolicyOff, .. }) {
        let execution = frame.region_execution.as_ref().expect("Off 冲突必须发生在 Force 推演中");
        let (function, pc, location) = execution.origin;
        let rule = state
            .execution_limits
            .as_ref()
            .and_then(|limits| limits.merge_rule(function, location))
            .map(|(index, _)| index);
        shared.execution_stats.merge_rejected(function, pc, error);
        shared.execution_stats.merge_finished(false);
        shared.execution_stats.rule_finished(rule, Some(SpeculativeRejectReason::PolicyOff));
        state.speculation_stats.record_reject(SpeculativeRejectReason::PolicyOff);
    }
    let diagnostic = force_diagnostic(
        rule,
        &crate::zencode::decode(shared.symtab.to_str(frame.function_name)),
        frame.pc,
        location,
        error,
        origin,
        &shared.symtab,
    );
    eprintln!("{}", diagnostic);
    shared.execution_stats.print(shared);
    std::process::exit(FORCE_MERGE_EXIT_CODE)
}
