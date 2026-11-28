//! 识别入口形参直接控制、继续侧回到原守卫的循环。诊断只读选中函数的 IR。
use std::collections::{HashMap, HashSet};

use isla_lib::ir::{Exp, Instr, Loc, Name, Op, Symtab, Ty};
use isla_lib::source_loc::SourceLoc;
use isla_lib::zencode;
use serde_json::json;

// 直线前缀仅允许参数和局部别名。取反不影响是否存在永远继续的参数取值。
fn bool_origin(exp: &Exp<Name>, origins: &HashMap<Name, Name>) -> Option<Name> {
    match exp {
        Exp::Id(id) => origins.get(id).copied(),
        Exp::Call(Op::Not, args) if args.len() == 1 => bool_origin(&args[0], origins),
        _ => None,
    }
}

fn invariant_guard<B>(args: &[(Name, &Ty<Name>)], body: &[Instr<Name, B>]) -> Option<(Name, SourceLoc)> {
    let mut origins: HashMap<_, _> =
        args.iter().filter(|(_, ty)| matches!(ty, Ty::Bool)).map(|(arg, _)| (*arg, *arg)).collect();
    let mut locals = HashSet::new();
    let mut assigned = HashSet::new();
    for (pc, instr) in body.iter().enumerate() {
        match instr {
            Instr::Decl(id, _, _) if !args.iter().any(|(arg, _)| id == arg) && locals.insert(*id) => (),
            Instr::Copy(Loc::Id(id), exp, _) if locals.contains(id) && assigned.insert(*id) => {
                if let Some(arg) = bool_origin(exp, &origins) {
                    origins.insert(*id, arg);
                } else if !matches!(exp, Exp::Unit | Exp::Bool(_)) {
                    return None;
                }
            }
            Instr::Jump(condition, exit, loc) => {
                let arg = bool_origin(condition, &origins)?;
                // 跳出侧进入 exit，继续侧只能写局部 unit，然后无条件回到同一判定或其前缀。
                let (back, rest) = body.get(pc + 1..*exit)?.split_last()?;
                if *exit >= body.len() || !matches!(back, Instr::Goto(head) if *head <= pc) {
                    return None;
                }
                for instr in rest {
                    match instr {
                        Instr::Decl(id, _, _) if !args.iter().any(|(arg, _)| id == arg) && locals.insert(*id) => (),
                        Instr::Copy(Loc::Id(id), Exp::Unit, _) if locals.contains(id) && !origins.contains_key(id) => {
                            ()
                        }
                        _ => return None,
                    }
                }
                return Some((arg, *loc));
            }
            _ => return None,
        }
    }
    None
}

pub(crate) fn report<B>(function: Name, args: &[(Name, &Ty<Name>)], body: &[Instr<Name, B>], symtab: &Symtab) {
    let function = zencode::decode(symtab.to_str(function));
    if let Some((arg, loc)) = invariant_guard(args, body) {
        eprintln!(
            "{}",
            json!({"kind":"symbolic_loop_report", "function":function,
            "classification":"invariant_symbolic_guard", "symbol":zencode::decode(symtab.to_str(arg)),
            "source":loc.file_line(symtab.files())})
        );
    }
    eprintln!("{}", json!({"kind":"loop_report_complete", "function":function}));
}

#[cfg(test)]
mod tests {
    use super::*;
    use isla_lib::bitvector::b64::B64;

    #[test]
    fn reports_invariant_input_but_rejects_modified_guards_and_early_exits() {
        let flag = Name::from_u32(10);
        let tmp = Name::from_u32(11);
        let loc = SourceLoc::new(0, 6, 2, 6, 24);
        let mut instrs: Vec<Instr<Name, B64>> = vec![
            Instr::Decl(tmp, Ty::Bool, loc),
            Instr::Copy(Loc::Id(tmp), Exp::Id(flag), loc),
            Instr::Jump(Exp::Call(Op::Not, vec![Exp::Id(tmp)]), 5, loc),
            Instr::Decl(Name::from_u32(12), Ty::Unit, loc),
            Instr::Goto(1),
            Instr::End,
        ];
        let args = [(flag, &Ty::Bool)];
        assert_eq!(invariant_guard(&args, &instrs), Some((flag, loc)));
        instrs[3] = Instr::Copy(Loc::Id(flag), Exp::Bool(false), loc);
        assert_eq!(invariant_guard(&args, &instrs), None);
        instrs[3] = Instr::Jump(Exp::Id(flag), 5, loc);
        assert_eq!(invariant_guard(&args, &instrs), None);
        instrs[3] = Instr::Copy(Loc::Id(tmp), Exp::Bool(false), loc);
        assert_eq!(invariant_guard(&args, &instrs), None);
    }
}
