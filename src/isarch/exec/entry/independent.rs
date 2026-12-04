//! 只在公共前缀未读取的编码字段上合并入口。
use super::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

#[cfg(test)]
mod tests;

pub(in crate::isarch::exec) fn shared_amo<B: BV>(instruction: &Val<B>, shared: &SharedState<B>) -> Option<Sharing> {
    let amo = shared.symtab.get("zAMO")?;
    let aq = shared.symtab.get("ztuplez3z5enumz0zzamoop_z5bool_z5bool_z5bv5_z5bv5_z5i64_z5bv51")?;
    let rl = shared.symtab.get("ztuplez3z5enumz0zzamoop_z5bool_z5bool_z5bv5_z5bv5_z5i64_z5bv52")?;
    let Val::Ctor(ctor, payload) = instruction else { return None };
    let Val::Struct(payload) = payload.as_ref() else { return None };
    if *ctor != amo {
        return None;
    }
    let (Some(Val::Symbolic(aq_symbol)), Some(Val::Symbolic(rl_symbol))) = (payload.get(&aq), payload.get(&rl)) else {
        return None;
    };
    let execute = shared.symtab.get("zexecute")?;
    let (args, _, instructions) = shared.functions.get(&execute)?;
    let [(input, _)] = args.as_slice() else { return None };
    let resume = first_field_use(instructions, *input, amo, &[aq, rl])?;
    Some(Sharing::Independent { fields: vec![*aq_symbol, *rl_symbol], resume_at: (execute, resume) })
}

fn first_field_use<B: BV>(body: &[Instr<Name, B>], input: Name, ctor: Name, fields: &[Name]) -> Option<usize> {
    let field_copy = |instruction: &Instr<Name, B>| match instruction {
        Instr::Copy(Loc::Id(slot), IrExp::Field(record, field), _)
            if *slot != input
                && matches!(record.as_ref(), IrExp::Unwrap(tag, value)
                if *tag == ctor && matches!(value.as_ref(), IrExp::Id(name) if *name == input)) =>
        {
            Some((*slot, *field))
        }
        _ => None,
    };
    let mut sensitive = vec![input];
    let mut unpack_slots = HashSet::new();
    for (slot, field) in body.iter().filter_map(field_copy) {
        unpack_slots.insert(slot);
        if fields.contains(&field) {
            sensitive.push(slot);
        }
    }

    let constructor_target = |pc, instruction: &Instr<Name, B>| match instruction {
        Instr::Jump(IrExp::Kind(tag, value), target, _) if matches!(value.as_ref(), IrExp::Id(name) if *name == input) => {
            Some(if *tag == ctor { pc + 1 } else { *target })
        }
        _ => None,
    };
    let successors = |pc, instruction: &Instr<Name, B>| {
        if let Some(target) = constructor_target(pc, instruction) {
            return [Some(target), None];
        }
        match instruction {
            Instr::Goto(target) => [Some(*target), None],
            Instr::Jump(_, target, _) => [Some(pc + 1), Some(*target)],
            Instr::Exit(..) | Instr::End | Instr::Arbitrary => [None, None],
            _ => [Some(pc + 1), None],
        }
    };
    let consumes_input = |pc, instruction: &Instr<Name, B>| {
        if constructor_target(pc, instruction).is_some() {
            return false;
        }
        let (arguments, destination, implicit) = instruction_operands(instruction);
        destination.is_some_and(|location| {
            location.id() == input || !matches!(location, Loc::Id(_)) && sensitive.contains(&location.id())
        }) || matches!(instruction, Instr::Init(slot, ..) | Instr::Decl(slot, ..) if *slot == input)
            || implicit.is_some_and(|name| sensitive.contains(&name))
            || (field_copy(instruction).is_none() && arguments.iter().any(|arg| expression_uses_names(arg, &sensitive)))
    };

    // 只跟踪解包目的槽。汇合处取各前驱的交集，循环回边同样参与计算。
    let mut declared = HashMap::<usize, Arc<HashSet<Name>>>::new();
    let mut pending = vec![(0, Arc::new(HashSet::new()))];
    while let Some((pc, incoming)) = pending.pop() {
        let Some(instruction) = body.get(pc) else { continue };
        let slots = match declared.entry(pc) {
            std::collections::hash_map::Entry::Vacant(entry) => entry.insert(incoming),
            std::collections::hash_map::Entry::Occupied(entry) => {
                let slots = entry.into_mut();
                if Arc::ptr_eq(slots, &incoming) || slots.is_subset(&incoming) {
                    continue;
                }
                Arc::make_mut(slots).retain(|slot| incoming.contains(slot));
                slots
            }
        };
        if consumes_input(pc, instruction) {
            continue;
        }
        let mut outgoing = slots.clone();
        if let Instr::Init(slot, ..) | Instr::Decl(slot, ..) = instruction {
            if unpack_slots.contains(slot) && !outgoing.contains(slot) {
                Arc::make_mut(&mut outgoing).insert(*slot);
            }
        }
        pending.extend(successors(pc, instruction).into_iter().flatten().map(|next| (next, outgoing.clone())));
    }

    // 先收敛再定位恢复点，避免某条先到达的前驱掩盖可能的全局寄存器写入。
    let mut visited = HashSet::new();
    let mut pending = vec![0];
    let mut resume = None;
    while let Some(pc) = pending.pop() {
        if !visited.insert(pc) {
            continue;
        }
        let Some(instruction) = body.get(pc) else { continue };
        if consumes_input(pc, instruction)
            || field_copy(instruction).is_some_and(|(slot, _)| !declared[&pc].contains(&slot))
        {
            if resume.replace(pc).is_some_and(|previous| previous != pc) {
                return None;
            }
        } else {
            pending.extend(successors(pc, instruction).into_iter().flatten());
        }
    }
    resume
}

fn common_guard(guard: &Exp<Sym>, fields: &[Sym]) -> Option<Exp<Sym>> {
    // 每条原编码只有一组被推迟字段取值。逐组代入后，剩下的式子即公共前缀的定义域。
    let mut common = None;
    for values in 0..1usize.checked_shl(fields.len().try_into().unwrap()).unwrap() {
        let mut residual = guard
            .map_var(&mut |symbol| {
                Ok::<_, ()>(match fields.iter().position(|field| field == symbol) {
                    Some(bit) => Exp::Bool(values & (1 << bit) != 0),
                    None => Exp::Var(*symbol),
                })
            })
            .unwrap()
            .eval();
        residual.modify(&mut |expression| {
            let (lhs, rhs, equal) = match expression {
                Exp::Eq(lhs, rhs) => (lhs, rhs, true),
                Exp::Neq(lhs, rhs) => (lhs, rhs, false),
                _ => return,
            };
            if let (Exp::Bool(lhs), Exp::Bool(rhs)) = (lhs.as_ref(), rhs.as_ref()) {
                *expression = Exp::Bool((*lhs == *rhs) == equal);
            }
        });
        let residual = residual.eval();
        if residual != Exp::Bool(false) && common.replace(residual).is_some() {
            return None;
        }
    }
    common
}

pub(super) fn group<B: BV>(
    entries: &mut [Option<Entry<B>>],
    base: &Checkpoint<B>,
    fields: &[Sym],
    resume_at: ResumePoint,
) {
    let mut groups: Vec<(Exp<Sym>, Vec<usize>)> = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        let point = &entry.as_ref().unwrap().checkpoint;
        let Some(guard) = point.project_encoding_guard(base) else { continue };
        let Some(common) = common_guard(&guard, fields) else { continue };
        if let Some((_, members)) = groups.iter_mut().find(|(guard, _)| *guard == common) {
            members.push(index);
        } else {
            groups.push((common, vec![index]));
        }
    }
    for (guard, members) in groups.into_iter().filter(|(_, members)| members.len() > 1) {
        let first = members[0];
        let mut prefix = base.with_assertion(guard, SourceLoc::unknown());
        let mut originals = Vec::with_capacity(members.len());
        originals.push(entries[first].as_ref().unwrap().checkpoint.clone());
        for &member in &members[1..] {
            originals.push(entries[member].take().unwrap().checkpoint);
        }
        prefix.reserve_shared_suffix(&mut originals);
        let entry = entries[first].as_mut().unwrap();
        entry.checkpoint = prefix;
        entry.independent = Some(IndependentGroup { members, originals, resume_at });
    }
}
