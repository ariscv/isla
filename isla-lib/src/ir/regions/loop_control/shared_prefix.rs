//! 沿首轮可共享路径传播控制量依赖，并为边界处的活跃投影安排恢复。
use super::*;

#[derive(Debug)]
pub(crate) struct RecoverySlot {
    pub name: Name,
    pub fields: Vec<Name>,
    pub ty: Ty<Name>,
    pub segment_width: Option<Name>,
}

#[derive(Debug)]
pub(crate) struct SharedPrefix {
    pub region: Arc<Region>,
    pub order: Option<OrderCheck>,
    pub recovery: Vec<RecoverySlot>,
}

#[derive(Debug)]
pub(crate) struct OrderCheck {
    pub pc: usize,
    pub slot: Name,
    pub first: Vec<Name>,
    pub step: Vec<Name>,
}

#[derive(Clone)]
enum Value {
    Common,
    Integer(i128),
    Varying,
    SegmentWidth(Name),
    Fields(BTreeMap<Name, Value>),
}

impl Value {
    fn common(&self) -> bool {
        match self {
            Self::Varying | Self::SegmentWidth(_) => false,
            Self::Fields(fields) => fields.values().all(Self::common),
            _ => true,
        }
    }

    fn field(&self, field: Name) -> Self {
        match self {
            Self::Fields(fields) => fields.get(&field).cloned().unwrap_or(Self::Common),
            value => value.clone(),
        }
    }

    fn read(exp: &Exp<Name>, values: &BTreeMap<Name, Self>) -> Option<Self> {
        Some(match exp {
            Exp::Id(name) => values.get(name).cloned().unwrap_or(Self::Common),
            Exp::I64(value) => Self::Integer(i128::from(*value)),
            Exp::I128(value) => Self::Integer(*value),
            Exp::Field(exp, field) => Self::read(exp, values)?.field(*field),
            Exp::Struct(_, fields) => Self::Fields(
                fields.iter().map(|(field, exp)| Some((*field, Self::read(exp, values)?))).collect::<Option<_>>()?,
            ),
            Exp::Call(_, args) => {
                let args = args.iter().map(|arg| Self::read(arg, values)).collect::<Option<Vec<_>>>()?;
                if args.iter().all(Self::common) {
                    Self::Common
                } else {
                    Self::Varying
                }
            }
            Exp::Ref(_) | Exp::Undefined(_) => return None,
            Exp::Kind(_, exp) | Exp::Unwrap(_, exp) if Self::read(exp, values)?.common() => Self::Common,
            Exp::Kind(..) | Exp::Unwrap(..) => return None,
            _ => Self::Common,
        })
    }

    fn write(&mut self, fields: &[Name], value: Self) -> Option<()> {
        if let Some((field, rest)) = fields.split_first() {
            if matches!(self, Self::Common) {
                *self = Self::Fields(BTreeMap::new());
            }
            let Self::Fields(members) = self else { return None };
            members.entry(*field).or_insert(Self::Common).write(rest, value)
        } else {
            *self = value;
            Some(())
        }
    }

    fn recovery(
        &self,
        ty: &Ty<Name>,
        name: Name,
        path: &mut Vec<Name>,
        structs: &HashMap<Name, BTreeMap<Name, Ty<Name>>>,
        slots: &mut Vec<RecoverySlot>,
    ) -> Option<()> {
        match (self, ty) {
            (
                Self::Varying | Self::SegmentWidth(_),
                Ty::I64 | Ty::I128 | Ty::Bool | Ty::Bits(_) | Ty::AnyBits | Ty::Enum(_),
            ) => {
                let segment_width = if let Self::SegmentWidth(slot) = self { Some(*slot) } else { None };
                slots.push(RecoverySlot { name, fields: path.clone(), ty: ty.clone(), segment_width });
            }
            (Self::Varying | Self::SegmentWidth(_), _) => return None,
            (Self::Fields(fields), Ty::Struct(id)) => {
                for (&field, value) in fields {
                    path.push(field);
                    value.recovery(structs.get(id)?.get(&field)?, name, path, structs, slots)?;
                    path.pop();
                }
            }
            (Self::Fields(_), _) => return None,
            _ => (),
        }
        Some(())
    }
}

impl<B: BV> FunctionRegions<B> {
    pub(crate) fn find_shared_prefix(
        &self,
        site: &Site,
        structs: &HashMap<Name, BTreeMap<Name, Ty<Name>>>,
        effect: impl Fn(Name) -> Option<primop::Effect>,
    ) -> Option<Arc<SharedPrefix>> {
        let (entry, seeds, direction) = match &site.source {
            Source::Order { pc, slot, function } => {
                (*pc, vec![(*slot, &[][..])], Some((*function, site.order_fields.as_ref().unwrap())))
            }
            Source::Local { pc, slot } => (*pc, vec![(*slot, &[][..])], None),
            Source::CallResult { pc, slot, fields, .. } => (*pc, vec![(*slot, fields.as_ref())], None),
            Source::Entry { pc, slots, .. } => (*pc, slots.iter().map(|(slot, _)| (*slot, &[][..])).collect(), None),
            _ => return None,
        };
        let analysis = self.analysis();
        let cfg = &analysis.full_cfg;
        let primitives = Primitives::new();
        let mut slice = Slice::new(&self.instrs, cfg, &primitives, &analysis.address_taken);
        let mut types: HashMap<_, _> = self
            .instrs
            .iter()
            .filter_map(|instr| match instr {
                Instr::Decl(name, ty, _) | Instr::Init(name, ty, ..) => Some((*name, ty)),
                _ => None,
            })
            .collect();
        if let Source::Entry { slots, .. } = &site.source {
            types.extend(slots.iter().map(|(name, ty)| (*name, ty)));
        }
        let mut values = BTreeMap::new();
        for &(name, fields) in &seeds {
            values.entry(name).or_insert(Value::Common).write(fields, Value::Varying)?;
        }
        // 段宽可来自同一次调用的另一个字段，不能只跟踪段数的直接使用。
        if let (Some(_), [(slot, fields)]) = (direction, seeds.as_slice()) {
            if let Some(Term::Call(origin, field)) = slice
                .variable(entry, *slot, fields)
                .filter(|term| matches!(term, Term::Call(_, path) if !path.is_empty()))
            {
                let mut used = HashSet::new();
                for instr in self.instrs[entry..].iter() {
                    for arg in instruction_operands(instr).0 {
                        arg.collect_ids(&mut used);
                    }
                }
                for name in used {
                    if name != *slot
                        && matches!(types.get(&name), Some(Ty::I64 | Ty::I128))
                        && matches!(slice.variable(entry, name, &[]), Some(Term::Call(pc, other)) if pc == origin && other != field)
                    {
                        values.insert(name, Value::Varying);
                    }
                }
            }
        }
        if let Some(widths) = site.segment_widths.get() {
            for width in widths {
                values.insert(width.slot, Value::SegmentWidth(width.slot));
            }
        }
        let mut nodes = BTreeSet::new();
        let mut alternatives = BTreeSet::new();
        let mut entered_head = false;
        let mut order = None;
        let mut pc = entry;
        loop {
            let region = site.region.as_ref()?;
            if !region.nodes.contains(&pc) || !nodes.insert(pc) {
                return None;
            }
            entered_head |= pc == site.head;
            let instr = self.instrs.get(pc)?;
            let unary = |f, id| primitives.unary.get(id).is_some_and(|p| std::ptr::fn_addr_eq(*p, f));
            let (args, loc, _) = instruction_operands(instr);
            let operands: Vec<_> = args.iter().map(|arg| Value::read(arg, &values)).collect::<Option<_>>()?;
            let common = operands.iter().all(Value::common);
            let effect = match instr {
                Instr::Call(_, _, function, ..) => effect(*function),
                _ => primop::intrinsic_effect(instr),
            };
            let result = match instr {
                Instr::Decl(..) => Value::Common,
                Instr::Init(..) | Instr::Copy(..) => operands.into_iter().next()?,
                Instr::Goto(target) if *target > pc => {
                    pc = *target;
                    continue;
                }
                Instr::Jump(..) if common => {
                    let Instr::Jump(cond, target, _) = instr else { unreachable!() };
                    if matches!(cond, Exp::Bool(true)) && *target > pc {
                        pc = *target;
                        continue;
                    }
                    if !matches!(cond, Exp::Bool(false)) {
                        alternatives.insert(*target);
                    }
                    pc += 1;
                    continue;
                }
                Instr::PrimopUnary(_, f, ..) if unary(*f, "%i64->%i") || unary(*f, "%i->%i64") => {
                    match operands.into_iter().next()? {
                        Value::Integer(value) if unary(*f, "%i->%i64") && i64::try_from(value).is_err() => return None,
                        value => value,
                    }
                }
                Instr::PrimopBinary(_, f, ..)
                    if primitives.is_product(*f) && operands.iter().any(|v| matches!(v, Value::Integer(0))) =>
                {
                    Value::Integer(0)
                }
                Instr::PrimopUnary(..) | Instr::PrimopBinary(..) | Instr::PrimopVariadic(..)
                    if effect == Some(primop::Effect::Pure) =>
                {
                    if common {
                        Value::Common
                    } else {
                        Value::Varying
                    }
                }
                Instr::Call(Loc::Id(dest), _, function, ..)
                    if direction.is_some_and(|(order_function, _)| order_function == *function)
                        && order.is_none()
                        && matches!(operands.as_slice(), [Value::Varying]) =>
                {
                    let (_, [first, last, step]) = direction.unwrap();
                    order = Some(OrderCheck { pc: pc + 1, slot: *dest, first: first.clone(), step: step.clone() });
                    let mut result = Value::Common;
                    result.write(first, Value::Integer(0))?;
                    result.write(last, Value::Varying)?;
                    result.write(step, Value::Integer(1))?;
                    result
                }
                Instr::Call(..) if common && effect == Some(primop::Effect::Pure) => Value::Common,
                Instr::Call(..)
                    if common && entered_head && effect.is_some_and(|effect| effect >= primop::Effect::ReadsState) =>
                {
                    let (dest, _) = local_projection(loc?)?;
                    if !types.contains_key(&dest)
                        || analysis.address_taken.contains(&dest)
                        || values.get(&dest).is_some_and(|value| !value.common())
                    {
                        return None;
                    }
                    let boundary = pc + 1;
                    // 未验证的边不能绕过本路径的定义后再进入前缀。
                    if alternatives.iter().any(|target| *target == boundary || nodes.contains(target)) {
                        return None;
                    }
                    let live = &analysis.future_reads[cfg.pcs[boundary].index()];
                    let mut recovery = Vec::new();
                    for (name, value) in &values {
                        if live.contains(name) && !value.common() {
                            if analysis.address_taken.contains(name) {
                                return None;
                            }
                            value.recovery(types.get(name)?, *name, &mut Vec::new(), structs, &mut recovery)?;
                        }
                    }
                    return Some(Arc::new(SharedPrefix {
                        region: Arc::new(Region {
                            branch_pc: entry,
                            join: RegionPoint::Instruction(boundary),
                            nodes,
                            has_back_edge: false,
                            kind: RegionKind::Reconvergent,
                            local_variables: Default::default(),
                        }),
                        order,
                        recovery,
                    }));
                }
                _ => return None,
            };
            let (name, path) = match instr {
                Instr::Decl(name, ..) | Instr::Init(name, ..) => (*name, Vec::new()),
                _ => local_projection(loc?)?,
            };
            if !types.contains_key(&name) || analysis.address_taken.contains(&name) {
                return None;
            }
            values.entry(name).or_insert(Value::Common).write(&path, result)?;
            pc += 1;
        }
    }
}
