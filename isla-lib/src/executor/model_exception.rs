//! 通用 Sail 异常终态策略：只匹配配置给出的构造子，不推断模型或消息含义。
use crate::{
    bitvector::BV,
    ir::{Name, SharedState, Symtab, Val},
    smt::Solver,
    source_loc::SourceLoc,
    zencode,
};

pub(super) fn filtered_constructor(names: &[String], ctor: Name, symtab: &Symtab) -> Option<String> {
    if names.is_empty() {
        return None;
    }
    let constructor = zencode::decode(symtab.to_str_demangled(ctor));
    names.iter().any(|name| name == &constructor).then_some(constructor)
}

pub(super) fn filtered_exception<'a, B: BV>(
    names: &[String],
    exception: &'a Val<B>,
    symtab: &Symtab,
) -> Option<(String, &'a Val<B>)> {
    let Val::Ctor(ctor, payload) = exception else { return None };
    filtered_constructor(names, *ctor, symtab).map(|constructor| (constructor, payload.as_ref()))
}

/// 返回用于审计的“构造子＋载荷”键；原始消息中的源码位置完整保留。
pub fn filtered_site<B: BV>(names: &[String], exception: &Val<B>, shared: &SharedState<B>) -> Option<String> {
    let (constructor, payload) = filtered_exception(names, exception, &shared.symtab)?;
    Some(exception_site(&constructor, payload, shared))
}

fn exception_site<B: BV>(constructor: &str, payload: &Val<B>, shared: &SharedState<B>) -> String {
    format!("{constructor}: {}", payload.to_str(shared))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn matches_exact_constructor_and_preserves_message_without_model_special_cases() {
        let mut symtab = Symtab::new();
        let encoded = zencode::encode("Generic_error");
        let ctor = symtab.intern(&encoded);
        let shared = SharedState::<B64>::empty(symtab);
        let value = Val::Ctor(ctor, Box::new(Val::String("generic.sail:19: failure".into())));
        assert!(filtered_site(&[], &value, &shared).is_none());
        assert!(filtered_site(&["Generic".into()], &value, &shared).is_none());
        assert!(filtered_site(&["Generic_error".into()], &Val::Poison, &shared).is_none());
        assert_eq!(
            filtered_site(&["Generic_error".into()], &value, &shared),
            Some("Generic_error: \"generic.sail:19: failure\"".into())
        );
    }
}

pub(super) enum FilteredPath<'a, B> {
    ModelException { constructor: &'a str, payload: &'a Val<B> },
    MatchFailure,
}

#[derive(Clone)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) struct FilteredModelException {
    pub(crate) site: String,
    pub(crate) location: SourceLoc,
    pub(crate) diagnostic: Option<serde_json::Value>,
}

impl FilteredModelException {
    pub(super) fn publish(self, stats: &super::stats::ExecutionStats, in_region: bool, unproven: bool) {
        stats.record_filtered_model_exception(in_region, self.site, unproven);
        if let Some(mut diagnostic) = self.diagnostic {
            if in_region {
                diagnostic["unproven"] = serde_json::json!(unproven);
            }
            eprintln!("{diagnostic}");
        }
    }
}

pub(super) fn discard_throw<B: BV>(
    frame: &super::LocalFrame<B>,
    names: &[String],
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
    location: SourceLoc,
) -> Result<bool, crate::error::ExecError> {
    let Some((constructor, payload)) =
        frame.get_exception().and_then(|(exception, _)| filtered_exception(names, exception, &shared.symtab))
    else {
        return Ok(false);
    };
    let diagnostic = super::stats::merge_diagnostics::filtered_path(
        frame,
        shared,
        location,
        FilteredPath::ModelException { constructor: &constructor, payload },
    );
    let pending = FilteredModelException { site: exception_site(&constructor, payload, shared), location, diagnostic };
    if frame.region_execution.is_some() {
        solver.record_filtered_model_exception(pending)?;
    } else {
        pending.publish(&shared.execution_stats, false, false);
    }
    Ok(true)
}

pub(super) fn discard_match_failure<B: BV>(
    frame: &super::LocalFrame<B>,
    shared: &SharedState<B>,
    location: SourceLoc,
) -> super::Run<B> {
    shared.execution_stats.record_filtered_match_failure(frame.region_execution.is_some());
    if let Some(diagnostic) =
        super::stats::merge_diagnostics::filtered_path(frame, shared, location, FilteredPath::MatchFailure)
    {
        eprintln!("{diagnostic}");
    }
    super::Run::Dead
}
