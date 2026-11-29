//! 验证顶层续行交付后仍会执行的直接 CFG，含每一条可能的普通分支。
use super::*;
use crate::primop_util::merge_terms::MergeTerms;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Bool,
    Bits(u32),
    MachineInt,
    String,
    Unit,
}

impl Scalar {
    fn of_value<B: BV>(value: &Val<B>, solver: &dyn MergeTerms<B>, allow_guarded: bool) -> Option<Self> {
        match value {
            Val::Bool(_) => Some(Self::Bool),
            Val::Symbolic(sym) if solver.sort(*sym) == Some(smtlib::Ty::Bool) => Some(Self::Bool),
            Val::Bits(_) | Val::MixedBits(_) | Val::Symbolic(_) => {
                crate::primop_util::merge_bit_width(value, solver, SourceLoc::unknown()).ok().flatten().map(Self::Bits)
            }
            Val::String(_) => Some(Self::String),
            Val::Guarded(_, values) if allow_guarded => {
                let left = Self::of_value(&values.0, solver, allow_guarded)?;
                (Some(left) == Self::of_value(&values.1, solver, allow_guarded)).then_some(left)
            }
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
    accesses: Vec<usize>,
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

    fn expression(&self, exp: &Exp<Name>, register_access: &mut bool) -> Option<Scalar> {
        use Scalar::*;
        match exp {
            Exp::Id(name) => {
                if let Some(kind) = self.locals.get(name) {
                    *kind
                } else {
                    let (kind, initialized) = self.registers.get(name).copied()?;
                    *register_access = initialized;
                    initialized.then_some(kind)
                }
            }
            Exp::Bool(_) => Some(Bool),
            Exp::Bits(bits) => Some(Bits(bits.len())),
            Exp::String(_) => Some(String),
            Exp::Unit => Some(Unit),
            Exp::Call(Op::Not, args) if args.len() == 1 => {
                (self.expression(&args[0], register_access)? == Bool).then_some(Bool)
            }
            Exp::Call(Op::And | Op::Or | Op::Eq | Op::Neq, args) if args.len() == 2 => {
                let a = self.expression(&args[0], register_access)?;
                let b = self.expression(&args[1], register_access)?;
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

/// 从真实到达值构建类型事实。限于本动态调用的单一栈底帧，
/// 直接遍历 IR 的所有前向分支，避免采用区域删除的异常边或路径假设。
pub(super) fn certified<B: BV>(
    arrivals: &[LocalFrame<B>],
    solver: &Solver<B>,
    shared: &SharedState<B>,
    limits: &ExecutionLimits,
    timeout: PathTimeout,
) -> Option<()> {
    check(arrivals, solver, shared, limits, Some(timeout))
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
        && check(std::slice::from_ref(frame), solver, shared, limits, None).is_some()
}

fn check<B: BV>(
    arrivals: &[LocalFrame<B>],
    solver: &dyn MergeTerms<B>,
    shared: &SharedState<B>,
    limits: &ExecutionLimits,
    projection_timeout: Option<PathTimeout>,
) -> Option<()> {
    let projection = projection_timeout.is_some();
    let Some(first) = arrivals.first() else { return Some(()) };
    let instrs = first.instrs;
    let function = first.function_name;
    let facts_for = |part: &LocalFrame<B>| Facts {
        locals: part
            .vars()
            .iter()
            .map(|(&name, slot)| {
                let kind = match slot {
                    UVal::Init(value) => Scalar::of_value(value, solver, projection),
                    UVal::Uninit(_) => None,
                };
                (name, kind)
            })
            .collect(),
        registers: shared
            .registers
            .iter()
            .filter(|(name, _)| {
                part.regs().contains_key(**name) && !part.lets().contains_key(name) && !part.regs().is_relaxed(**name)
            })
            .filter_map(|(&name, ty)| {
                let kind = match ty {
                    Ty::Bool => Scalar::Bool,
                    Ty::Bits(width) => Scalar::Bits(*width),
                    _ => return None,
                };
                let initialized = part
                    .regs()
                    .get_last_if_initialized(name)
                    .and_then(|value| Scalar::of_value(value, solver, projection))
                    == Some(kind);
                Some((name, (kind, initialized)))
            })
            .collect(),
        ..Facts::default()
    };
    let mut facts = facts_for(first);
    // 某个名字可能有局部槽遮蔽同名寄存器，且该槽仅在某些路径建立。
    let locals = arrivals.iter().flat_map(|part| part.vars().keys().copied()).collect::<HashSet<_>>();
    facts.registers.retain(|name, _| !locals.contains(name));
    for part in &arrivals[1..] {
        facts.retain_common(&facts_for(part));
    }
    let mut pending = BTreeMap::from([(first.pc, facts)]);
    let mut terminal_accesses = None;
    while let Some((pc, mut facts)) = pending.pop_first() {
        if projection_timeout.is_some_and(|t| t.timed_out_with(|| first.path_timing.snapshot())) {
            return None;
        }
        let mut access = false;
        let mut successors = [Some(pc + 1), None];
        let assignment = match instrs.get(pc)? {
            Instr::Decl(name, ..) => {
                facts.registers.remove(name);
                facts.locals.insert(*name, None);
                None
            }
            Instr::Init(name, _, exp, _) => {
                let kind = facts.expression(exp, &mut access)?;
                facts.registers.remove(name);
                facts.locals.insert(*name, Some(kind));
                None
            }
            Instr::Copy(Loc::Id(name), Exp::Call(Op::Signed(64) | Op::Unsigned(64), args), info)
                if !projection && args.len() == 1 =>
            {
                let Scalar::Bits(width) = facts.expression(&args[0], &mut access)? else { return None };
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
            Instr::Copy(Loc::Id(name), exp, _) => Some((*name, facts.expression(exp, &mut access)?)),
            Instr::PrimopUnary(Loc::Id(name), f, a, _)
                if !projection && std::ptr::fn_addr_eq(*f, primop::not_bits::<B> as primop::Unary<B>) =>
            {
                let kind = facts.expression(a, &mut access)?;
                if !matches!(kind, Scalar::Bits(_)) {
                    return None;
                }
                Some((*name, kind))
            }
            Instr::PrimopBinary(Loc::Id(name), f, a, b, _) => {
                let a = facts.expression(a, &mut access)?;
                let b = facts.expression(b, &mut access)?;
                Some((*name, binary(*f, a, b)?))
            }
            Instr::Goto(target) => {
                facts.steps += 1;
                successors = [Some(*target), None];
                None
            }
            Instr::Jump(exp, target, info)
                if !projection || limits.merge_mode(function, *info, None) == MergeMode::Adaptive =>
            {
                if facts.expression(exp, &mut access)? != Scalar::Bool {
                    return None;
                }
                facts.steps += 1;
                if !projection && !matches!(exp, Exp::Bool(_)) {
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
                if !projection {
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
                }
                facts.locals.get(&RETURN).copied().flatten()?;
                if terminal_accesses.as_ref().is_some_and(|other| other != &facts.accesses) {
                    return None;
                }
                terminal_accesses = Some(facts.accesses);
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
                access = true;
            }
        }
        if projection && access {
            facts.accesses.push(pc);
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
                    if prior.accesses != facts.accesses {
                        return None;
                    }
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
    terminal_accesses?;
    Some(())
}
