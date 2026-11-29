//! 首轮沿一条无回边的路径追踪控制量和返回元组字段。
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
    pub order: (usize, Name, [Name; 3]),
    pub recovery: Vec<RecoverySlot>,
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
                if !args.iter().all(|arg| Self::read(arg, values).is_some_and(|v| v.common())) {
                    return None;
                }
                Self::Common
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
            (Self::Varying | Self::SegmentWidth(_), Ty::I64 | Ty::I128) => {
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

fn local_slot(loc: &Loc<Name>) -> Option<(Name, Vec<Name>)> {
    let mut root = loc;
    while let Loc::Field(parent, _) = root {
        root = parent;
    }
    matches!(root, Loc::Id(_)).then(|| projection(loc)).flatten()
}

impl<B: BV> FunctionRegions<B> {
    pub(crate) fn find_shared_prefix(
        &self,
        site: &Site,
        structs: &HashMap<Name, BTreeMap<Name, Ty<Name>>>,
        effect: impl Fn(Name) -> Option<primop::Effect>,
    ) -> Option<Arc<SharedPrefix>> {
        let Source::Order { pc: entry, function: order_function, slot } = site.source else { return None };
        let fields @ [first, last, step] = site.order_fields?;
        let analysis = self.analysis();
        let cfg = &analysis.full_cfg;
        let primitives = Primitives::new();
        let mut slice = Slice {
            ir: &self.instrs,
            cfg,
            primitives: &primitives,
            recursion: false,
            segment_arithmetic: None,
            identities: &HashSet::new(),
            capture_entry: false,
            head: entry,
            members: &BTreeSet::new(),
            writes: HashSet::new(),
            address_taken: &analysis.address_taken,
            values: HashMap::new(),
            visiting: HashSet::new(),
        };
        let types: HashMap<_, _> = self
            .instrs
            .iter()
            .filter_map(|instr| match instr {
                Instr::Decl(name, ty, _) | Instr::Init(name, ty, ..) => Some((*name, ty)),
                _ => None,
            })
            .collect();
        let mut values = BTreeMap::from([(slot, Value::Varying)]);
        // 段宽可来自同一次调用的另一个字段，不能只跟踪段数的直接使用。
        if let Some(Term::Call(origin, field)) = slice.variable(entry, slot, &[]) {
            if !field.is_empty() {
                let mut used = HashSet::new();
                for instr in self.instrs[entry..].iter() {
                    for arg in instruction_operands(instr).0 {
                        arg.collect_ids(&mut used);
                    }
                }
                for name in used {
                    if name != slot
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
            let binary = |f, id| primitives.binary.get(id).is_some_and(|p| std::ptr::fn_addr_eq(*p, f));
            let (args, loc, _) = instruction_operands(instr);
            let operands: Vec<_> = args.iter().map(|arg| Value::read(arg, &values)).collect::<Option<_>>()?;
            let common = operands.iter().all(Value::common);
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
                Instr::PrimopUnary(_, f, ..) if common && primop::unary_effect(*f) == Some(primop::Effect::Pure) => {
                    Value::Common
                }
                Instr::PrimopBinary(_, f, ..)
                    if binary(*f, "mult_int") && operands.iter().any(|v| matches!(v, Value::Integer(0))) =>
                {
                    Value::Integer(0)
                }
                Instr::PrimopBinary(_, f, ..)
                    if binary(*f, "add_int") || binary(*f, "sub_int") || binary(*f, "mult_int") =>
                {
                    if common {
                        Value::Common
                    } else {
                        Value::Varying
                    }
                }
                Instr::PrimopBinary(_, f, ..) if common && primop::binary_effect(*f) == Some(primop::Effect::Pure) => {
                    Value::Common
                }
                Instr::Call(Loc::Id(dest), _, function, ..)
                    if *function == order_function
                        && order.is_none()
                        && matches!(operands.as_slice(), [Value::Varying]) =>
                {
                    order = Some((pc + 1, *dest, fields));
                    Value::Fields(BTreeMap::from([
                        (first, Value::Integer(0)),
                        (last, Value::Varying),
                        (step, Value::Integer(1)),
                    ]))
                }
                Instr::Call(_, _, function, ..) if common && effect(*function) == Some(primop::Effect::Pure) => {
                    Value::Common
                }
                Instr::Call(_, _, function, ..)
                    if common
                        && entered_head
                        && effect(*function).is_some_and(|effect| effect >= primop::Effect::ReadsState) =>
                {
                    let (dest, _) = local_slot(loc?)?;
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
                        order: order?,
                        recovery,
                    }));
                }
                _ => return None,
            };
            let (name, path) = match instr {
                Instr::Decl(name, ..) | Instr::Init(name, ..) => (*name, Vec::new()),
                _ => local_slot(loc?)?,
            };
            if !types.contains_key(&name) || analysis.address_taken.contains(&name) {
                return None;
            }
            values.entry(name).or_insert(Value::Common).write(&path, result)?;
            pc += 1;
        }
    }
}
