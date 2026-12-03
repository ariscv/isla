//! 通用 Sail 异常终态策略，按配置中的构造子精确匹配。
use crate::{
    bitvector::BV,
    ir::{Name, SharedState, Symtab, Val},
    zencode,
};

pub(super) fn filtered_constructor(names: &[String], ctor: Name, symtab: &Symtab) -> bool {
    if names.is_empty() {
        return false;
    }
    let constructor = zencode::decode(symtab.to_str_demangled(ctor));
    names.iter().any(|name| name == &constructor)
}

pub fn filtered_exception<B: BV>(names: &[String], exception: &Val<B>, symtab: &Symtab) -> bool {
    matches!(exception, Val::Ctor(ctor, _) if filtered_constructor(names, *ctor, symtab))
}

pub(super) fn discard_throw<B: BV>(
    frame: &super::LocalFrame<B>,
    names: &[String],
    shared: &SharedState<B>,
) -> Result<bool, crate::error::ExecError> {
    Ok(frame.get_exception().is_some_and(|(exception, _)| filtered_exception(names, exception, &shared.symtab)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn matches_exact_constructor() {
        let mut symtab = Symtab::new();
        let encoded = zencode::encode("Generic_error");
        let ctor = symtab.intern(&encoded);
        let value = Val::<B64>::Ctor(ctor, Box::new(Val::String("generic.sail:19: failure".into())));
        assert!(!filtered_exception(&[], &value, &symtab));
        assert!(!filtered_exception(&["Generic".into()], &value, &symtab));
        assert!(!filtered_exception(&["Generic_error".into()], &Val::<B64>::Poison, &symtab));
        assert!(filtered_exception(&["Generic_error".into()], &value, &symtab));
    }
}
