//! 验证顶层续行中每条可能的普通分支均不触及执行限制。
use super::*;
use crate::primop_util::merge_terms::MergeTerms;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Bool,
    Bits(u32),
    MachineInt,
    String,
    Unit,
}

impl Scalar {
    fn of_value<B: BV>(value: &Val<B>, solver: &dyn MergeTerms<B>) -> Option<Self> {
        match value {
            Val::Bool(_) => Some(Self::Bool),
            Val::Symbolic(sym) if solver.sort(*sym) == Some(smtlib::Ty::Bool) => Some(Self::Bool),
            Val::Bits(_) | Val::MixedBits(_) | Val::Symbolic(_) => {
                crate::primop_util::merge_bit_width(value, solver, SourceLoc::unknown()).ok().flatten().map(Self::Bits)
            }
            Val::String(_) => Some(Self::String),
            Val::I64(_) => Some(Self::MachineInt),
            Val::Unit => Some(Self::Unit),
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
struct Facts {
    locals: HashMap<Name, Option<Scalar>>,
    registers: HashMap<Name, (Scalar, bool)>,
    jumps: u64,
    steps: u64,
}

impl Facts {
    fn retain_common(&mut self, other: &Self) {
        self.jumps = self.jumps.max(other.jumps);
        self.steps = self.steps.max(other.steps);
        self.locals.retain(|name, kind| {
            let Some(other_kind) = other.locals.get(name) else { return false };
            if kind != other_kind {
                *kind = None;
            }
            true
        });
        self.registers.retain(|name, (kind, initialized)| {
            let Some((other_kind, other_initialized)) = other.registers.get(name) else { return false };
            *initialized &= *other_initialized;
            kind == other_kind
        });
    }

    fn expression(&self, exp: &Exp<Name>) -> Option<Scalar> {
        use Scalar::*;
        match exp {
            Exp::Id(name) => {
                if let Some(kind) = self.locals.get(name) {
                    *kind
                } else {
                    let (kind, initialized) = self.registers.get(name).copied()?;
                    initialized.then_some(kind)
                }
            }
            Exp::Bool(_) => Some(Bool),
            Exp::Bits(bits) => Some(Bits(bits.len())),
            Exp::String(_) => Some(String),
            Exp::Unit => Some(Unit),
            Exp::Call(Op::Not, args) if args.len() == 1 => (self.expression(&args[0])? == Bool).then_some(Bool),
            Exp::Call(Op::And | Op::Or | Op::Eq | Op::Neq, args) if args.len() == 2 => {
                let a = self.expression(&args[0])?;
                let b = self.expression(&args[1])?;
                (a == Bool && b == Bool).then_some(Bool)
            }
            _ => None,
        }
    }
}

/// 每条允许的原语都对已验证的具体值和符号表示实现同一运算。
fn binary<B: BV>(f: primop::Binary<B>, left: Scalar, right: Scalar) -> Option<Scalar> {
    use Scalar::*;
    let is = |p: primop::Binary<B>| std::ptr::fn_addr_eq(f, p);
    match (left, right) {
        (String, String) if is(primop::eq_string::<B>) => Some(Bool),
        (Bits(a), Bits(b)) if a != 0 && b != 0 && is(primop::append::<B>) => a.checked_add(b).map(Bits),
        (Bits(a), Bits(b)) if a == b && a != 0 && is(primop::xor_bits::<B>) => Some(Bits(a)),
        (Bits(a), Bits(b)) if a == b && a != 0 && (is(primop::eq_bits::<B>) || is(primop::neq_bits::<B>)) => Some(Bool),
        _ => None,
    }
}

/// 对每个到达成员及构造出的帧分别检查。未知宽度、按守卫选值、隐式重试、
/// 被调函数以及回跳均需原成员历史；直接前向标量运算只有 Jump 可能 fork。
pub(in crate::executor) fn limits_unreachable<B: BV>(
    frame: &LocalFrame<B>,
    solver: &dyn MergeTerms<B>,
    shared: &SharedState<B>,
    limits: &ExecutionLimits,
) -> bool {
    frame.stack_call.is_none()
        && frame.backtrace.is_empty()
        && !frame.has_sampled_branch()
        && check(frame, solver, shared, limits).is_some()
}

fn check<B: BV>(
    first: &LocalFrame<B>,
    solver: &dyn MergeTerms<B>,
    shared: &SharedState<B>,
    limits: &ExecutionLimits,
) -> Option<()> {
    let instrs = first.instrs;
    let function = first.function_name;
    let facts = Facts {
        locals: first
            .vars()
            .iter()
            .map(|(&name, slot)| {
                let kind = match slot {
                    UVal::Init(value) => Scalar::of_value(value, solver),
                    UVal::Uninit(_) => None,
                };
                (name, kind)
            })
            .collect(),
        registers: shared
            .registers
            .iter()
            .filter(|(name, _)| {
                first.regs().contains_key(**name)
                    && !first.lets().contains_key(name)
                    && !first.regs().is_relaxed(**name)
            })
            .filter_map(|(&name, ty)| {
                let kind = match ty {
                    Ty::Bool => Scalar::Bool,
                    Ty::Bits(width) => Scalar::Bits(*width),
                    _ => return None,
                };
                let initialized =
                    first.regs().get_last_if_initialized(name).and_then(|value| Scalar::of_value(value, solver))
                        == Some(kind);
                Some((name, (kind, initialized)))
            })
            .collect(),
        ..Facts::default()
    };
    let mut pending = BTreeMap::from([(first.pc, facts)]);
    let mut reached_end = false;
    while let Some((pc, mut facts)) = pending.pop_first() {
        let mut successors = [Some(pc + 1), None];
        let assignment = match instrs.get(pc)? {
            Instr::Decl(name, ..) => {
                facts.registers.remove(name);
                facts.locals.insert(*name, None);
                None
            }
            Instr::Init(name, _, exp, _) => {
                let kind = facts.expression(exp)?;
                facts.registers.remove(name);
                facts.locals.insert(*name, Some(kind));
                None
            }
            Instr::Copy(Loc::Id(name), Exp::Call(Op::Signed(64) | Op::Unsigned(64), args), info) if args.len() == 1 => {
                let Scalar::Bits(width) = facts.expression(&args[0])? else { return None };
                if width == 0 {
                    return None;
                }
                if width > 64 {
                    // 宽位转换最多按可表示性分叉一次。重试继承已确定的范围，继续执行同一条赋值。
                    facts.jumps += 1;
                    if !limits.permits_forward_jump(&first.execution_limit_state, function, pc, *info) {
                        return None;
                    }
                }
                Some((*name, Scalar::MachineInt))
            }
            Instr::Copy(Loc::Id(name), exp, _) => Some((*name, facts.expression(exp)?)),
            Instr::PrimopUnary(Loc::Id(name), f, a, _)
                if std::ptr::fn_addr_eq(*f, primop::not_bits::<B> as primop::Unary<B>) =>
            {
                let kind = facts.expression(a)?;
                if !matches!(kind, Scalar::Bits(_)) {
                    return None;
                }
                Some((*name, kind))
            }
            Instr::PrimopBinary(Loc::Id(name), f, a, b, _) => {
                let a = facts.expression(a)?;
                let b = facts.expression(b)?;
                Some((*name, binary(*f, a, b)?))
            }
            Instr::Goto(target) => {
                facts.steps += 1;
                successors = [Some(*target), None];
                None
            }
            Instr::Jump(exp, target, info) => {
                if facts.expression(exp)? != Scalar::Bool {
                    return None;
                }
                facts.steps += 1;
                if !matches!(exp, Exp::Bool(_)) {
                    facts.jumps += 1;
                    if !limits.permits_forward_jump(&first.execution_limit_state, function, pc, *info) {
                        return None;
                    }
                }
                successors = match exp {
                    Exp::Bool(true) => [Some(*target), None],
                    Exp::Bool(false) => [Some(pc + 1), None],
                    _ => [Some(pc + 1), Some(*target)],
                };
                None
            }
            Instr::End => {
                let path = &first.execution_limit_state;
                if limits
                    .max_forks_per_path
                    .is_some_and(|n| path.total_forks().checked_add(facts.jumps).is_none_or(|v| v > u64::from(n)))
                    || limits
                        .max_path_depth
                        .is_some_and(|n| path.control_flow_steps().checked_add(facts.steps).is_none_or(|v| v > n))
                {
                    return None;
                }
                facts.locals.get(&RETURN).copied().flatten()?;
                reached_end = true;
                continue;
            }
            _ => return None,
        };
        if let Some((name, kind)) = assignment {
            if let Some(slot) = facts.locals.get_mut(&name) {
                *slot = Some(kind);
            } else {
                let (expected, initialized) = facts.registers.get_mut(&name)?;
                if *expected != kind {
                    return None;
                }
                *initialized = true;
            }
        }
        let mut propagate = |target, facts: Facts| {
            if target <= pc {
                return None;
            }
            use std::collections::btree_map::Entry::{Occupied, Vacant};
            match pending.entry(target) {
                Vacant(slot) => {
                    slot.insert(facts);
                }
                Occupied(mut slot) => {
                    let prior = slot.get_mut();
                    // 后续直接使用某槽时，所有来路须同时建立该槽。
                    prior.retain_common(&facts);
                }
            }
            Some(())
        };
        if let Some(other) = successors[1] {
            propagate(other, facts.clone())?;
        }
        propagate(successors[0].unwrap(), facts)?;
    }
    reached_end.then_some(())
}
