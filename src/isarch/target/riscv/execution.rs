//! Sail RISC-V 的指令执行入口、续接协议及见证偏好。
use super::*;
use smtlib::{bits64, Exp};

pub(in crate::isarch) fn entry(symtab: &Symtab) -> Option<Name> {
    symtab.get("zexecute")
}

pub(in crate::isarch) fn continuation<'a, B: BV>(result: &'a Val<B>, symtab: &Symtab) -> Option<(Name, &'a Val<B>)> {
    let Val::Ctor(ctor, payload) = result else { return None };
    if zencode::decode(symtab.to_str_demangled(*ctor)) != "ExecuteAs" {
        return None;
    }
    assert!(matches!(payload.as_ref(), Val::Ctor(..)), "ExecuteAs 载荷必须是指令构造子");
    Some((entry(symtab).expect("ExecuteAs 续接缺少执行入口"), payload))
}

pub(super) fn is_illegal_instruction<B: BV>(result: &Val<B>, symtab: &Symtab) -> bool {
    matches!(result, Val::Ctor(ctor, _) if zencode::decode(symtab.to_str_demangled(*ctor)) == "Illegal_Instruction")
}

pub(in crate::isarch) fn witness_preference<B: BV>(
    pre_state: &PreStateCtx<B>,
    instruction: &str,
    symtab: &Symtab,
) -> Result<Option<Exp<Sym>>, ExecError> {
    if !instruction
        .strip_prefix('z')
        .is_some_and(|name| include_str!("official_float77.txt").lines().any(|entry| entry == name))
    {
        return Ok(None);
    }
    let mut bits = pre_state.get_from_str("mstatus", symtab).expect("浮点求解必须记录 mstatus 初态");
    while let Val::Struct(fields) = bits {
        assert_eq!(fields.len(), 1, "mstatus 必须是单字段 bitfield");
        bits = fields.values().next().unwrap();
    }
    let status = smt_value(bits, SourceLoc::unknown())?;
    let fs = Exp::Eq(Box::new(Exp::Extract(14, 13, Box::new(status.clone()))), Box::new(bits64(3, 2)));
    let vs = Exp::Eq(Box::new(Exp::Extract(10, 9, Box::new(status))), Box::new(bits64(3, 2)));
    Ok(Some(Exp::And(Box::new(fs), Box::new(vs))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::target::ARM;
    use isla_lib::bitvector::b64::B64;

    #[test]
    fn official_float_list_has_77_unique_clauses() {
        let entries: Vec<_> = include_str!("official_float77.txt").lines().collect();
        assert_eq!(entries.len(), 77);
        assert_eq!(entries.iter().collect::<HashSet<_>>().len(), 77);
    }

    #[test]
    fn riscv_only_resumes_execute_as() {
        let mut symtab = Symtab::new();
        let resume = symtab.intern("zExecuteAs");
        let execute = symtab.intern("zexecute");
        let instruction = symtab.intern("zLOAD");
        let retire = symtab.intern("zRetire_Success");
        let argument = Val::Ctor(instruction, Box::new(Val::Bits(B64::new(19, 8))));
        let result = Val::Ctor(resume, Box::new(argument.clone()));
        let terminal = Val::Ctor(retire, Box::new(Val::Unit));
        let arm = ARM { pre_state: PreStateCtx::new() };
        let rv32 = RV32::default();
        let rv64 = RV64::default();
        assert_eq!(rv32.execution_continuation(&result, &symtab), Some((execute, &argument)));
        assert_eq!(rv64.execution_continuation(&result, &symtab), Some((execute, &argument)));
        assert_eq!(rv64.execution_continuation(&terminal, &symtab), None);
        assert_eq!(arm.execution_continuation(&result, &symtab), None);
        assert_eq!(arm.witness_preference("zF_BIN_RM_TYPE_S", &symtab).unwrap(), None);
    }

    #[test]
    #[should_panic(expected = "ExecuteAs 载荷")]
    fn execute_as_requires_instruction_payload() {
        let mut symtab = Symtab::new();
        let resume = symtab.intern("zExecuteAs");
        RV64::<B64>::default().execution_continuation(&Val::Ctor(resume, Box::new(Val::Unit)), &symtab);
    }

    #[test]
    fn only_riscv_classifies_its_illegal_instruction_result() {
        let mut symtab = Symtab::new();
        let illegal = Val::Ctor(symtab.intern("zIllegal_Instruction"), Box::new(Val::Unit));
        let retired = Val::Ctor(symtab.intern("zRetire_Success"), Box::new(Val::Unit));
        assert!(RV32::<B64>::default().is_illegal_instruction(&illegal, &symtab));
        assert!(RV64::<B64>::default().is_illegal_instruction(&illegal, &symtab));
        assert!(!RV64::<B64>::default().is_illegal_instruction(&retired, &symtab));
        assert!(!ARM::<B64> { pre_state: PreStateCtx::new() }.is_illegal_instruction(&illegal, &symtab));
    }
}
