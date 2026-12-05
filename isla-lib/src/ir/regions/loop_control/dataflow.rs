//! 循环头和函数入口的到达定义，以及沿定义和调用摘要回溯的投影依赖。
use super::*;
use crate::bitvector::b64::B64;

pub(super) fn address_taken<B>(body: &[Instr<Name, B>]) -> HashSet<Name> {
    let mut refs = HashSet::new();
    for expr in body.iter().flat_map(|instr| instruction_operands(instr).0) {
        expr.visit_references(&mut |name| {
            refs.insert(*name);
        });
    }
    refs
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Term {
    Int(i128),
    I64(i64),
    Bits(u64, u32),
    Bool(bool),
    Input(Name),
    Current(Name),
    Call(usize, Vec<Name>),
    Forwarded(Box<Term>, Name),
    EntryLocal(Name),
    Reaching(Name, Vec<Name>, BTreeSet<Def>),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Comparison(Relation, Box<Term>, Box<Term>),
    Multiply(Box<Term>, Box<Term>),
    Divide(Box<Term>, Box<Term>),
    Not(Box<Term>),
    Empty(Box<Term>),
    Tail(Box<Term>),
    Convert(Conversion, Box<Term>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Conversion {
    Widen,
    Narrow,
    BitsToI64 { signed: bool },
    BitsToInt { signed: bool },
}

#[derive(Clone, Copy)]
enum Arithmetic {
    I64,
    Int,
    Bits,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Relation {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Relation {
    pub(super) fn reversed(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            eq => eq,
        }
    }

    pub(super) fn negated(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
}

impl Term {
    pub(super) fn predicate(self, when: bool) -> Option<(Relation, Self, Self)> {
        match self {
            Self::Not(inner) => inner.predicate(!when),
            Self::Comparison(relation, a, b) => Some((if when { relation } else { relation.negated() }, *a, *b)),
            _ => None,
        }
    }

    pub(super) fn integer(&self) -> Option<i128> {
        match self {
            Self::Int(value) => Some(*value),
            Self::I64(value) => Some(i128::from(*value)),
            Self::Bits(bits, _) => Some(i128::from(*bits)),
            _ => None,
        }
    }

    fn add(a: Term, b: Term, subtract: bool, arithmetic: Arithmetic) -> Option<Self> {
        match (arithmetic, &a, &b) {
            (Arithmetic::I64, Self::I64(a), Self::I64(b)) => {
                Some(Self::I64(if subtract { a.wrapping_sub(*b) } else { a.wrapping_add(*b) }))
            }
            (Arithmetic::Int, Self::Int(a), Self::Int(b)) => {
                Some(Self::Int(if subtract { a.wrapping_sub(*b) } else { a.wrapping_add(*b) }))
            }
            (Arithmetic::Bits, Self::Bits(a, width), Self::Bits(b, other)) if width == other => {
                let a = B64::new(*a, *width);
                let b = B64::new(*b, *width);
                let bits = if subtract { a - b } else { a + b };
                Some(Self::Bits(bits.lower_u64(), *width))
            }
            _ if a.integer().is_some() && b.integer().is_some() => None,
            _ if subtract => Some(Self::Sub(Box::new(a), Box::new(b))),
            _ => Some(Self::Add(Box::new(a), Box::new(b))),
        }
    }

    fn convert(self, op: Conversion) -> Option<Self> {
        match (op, self) {
            (Conversion::Widen, Self::I64(value)) => Some(Self::Int(i128::from(value))),
            (Conversion::Widen, Self::Bits(bits, 64)) => Some(Self::Int(i128::from(bits as i64))),
            (Conversion::Narrow, Self::Int(value)) => i64::try_from(value).ok().map(Self::I64),
            (Conversion::BitsToI64 { signed }, Self::Bits(bits, width)) => {
                let bits = B64::new(bits, width);
                Some(Self::I64(if signed { bits.signed() as i64 } else { bits.lower_u64() as i64 }))
            }
            (Conversion::BitsToInt { signed }, Self::Bits(bits, width)) => {
                Some(Self::Int(if signed { B64::new(bits, width).signed() } else { i128::from(bits) }))
            }
            (_, value) if value.integer().is_some() => None,
            (op, value) => Some(Self::Convert(op, Box::new(value))),
        }
    }

    /// 溯源可跨越转换，证明值相等及更新量时仍使用保留转换的项。
    pub(super) fn origin(&self) -> &Self {
        match self {
            Self::Convert(_, value) => value.origin(),
            _ => self,
        }
    }

    pub(super) fn source(&self) -> Option<Source> {
        match self.origin() {
            Self::Input(name) => Some(Source::Parameter(*name)),
            Self::Add(a, b) | Self::Sub(a, b) if b.integer().is_some() => a.source(),
            Self::Add(a, b) if a.integer().is_some() => b.source(),
            _ => None,
        }
    }

    pub(super) fn call_result(&self, forwarded_by: &mut Vec<Name>) -> Option<(usize, &[Name])> {
        match self.origin() {
            Self::Call(pc, fields) => Some((*pc, fields)),
            Self::Forwarded(term, function) => {
                forwarded_by.push(*function);
                term.call_result(forwarded_by)
            }
            Self::Add(a, b) | Self::Sub(a, b) if b.integer().is_some() => a.call_result(forwarded_by),
            Self::Add(a, b) | Self::Sub(a, b) if a.integer().is_some() => b.call_result(forwarded_by),
            _ => None,
        }
    }

    pub(super) fn counter(&self) -> Option<Name> {
        match self.origin() {
            Self::Current(name) => Some(*name),
            Self::Add(a, b) | Self::Sub(a, b) if b.integer().is_some() => a.counter(),
            _ => None,
        }
    }

    pub(super) fn entry_slots(&self, slots: &mut BTreeSet<Name>) -> Option<()> {
        match self {
            Self::Int(_) | Self::I64(_) | Self::Bits(..) => (),
            Self::Convert(_, value) => value.entry_slots(slots)?,
            Self::EntryLocal(name) => {
                slots.insert(*name);
            }
            Self::Add(a, b) | Self::Sub(a, b) | Self::Multiply(a, b) | Self::Divide(a, b) => {
                a.entry_slots(slots)?;
                b.entry_slots(slots)?;
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn step_from(&self, previous: &Term) -> Option<Term> {
        let (operand, subtract) = match self {
            Self::Add(a, b) if a.as_ref() == previous => (b.as_ref(), false),
            Self::Add(a, b) if b.as_ref() == previous => (a.as_ref(), false),
            Self::Sub(a, b) if a.as_ref() == previous => (b.as_ref(), true),
            _ => return None,
        };
        match (operand.integer(), subtract) {
            (Some(value), true) => value.checked_neg().map(Self::Int),
            (Some(value), false) => Some(Self::Int(value)),
            (None, true) => Some(Self::Sub(Box::new(Self::Int(0)), Box::new(operand.clone()))),
            (None, false) => Some(operand.clone()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Def {
    Unknown,
    Entry,
    Header,
    Write(usize),
}

fn projection(loc: &Loc<Name>) -> Option<(Name, Vec<Name>)> {
    match loc {
        Loc::Id(name) => Some((*name, Vec::new())),
        Loc::Field(loc, field) => {
            let (name, mut fields) = projection(loc)?;
            fields.push(*field);
            Some((name, fields))
        }
        Loc::Index(..) => Some((loc.id(), Vec::new())),
        Loc::Addr(_) => None,
    }
}

pub(super) fn local_projection(loc: &Loc<Name>) -> Option<(Name, Vec<Name>)> {
    let mut root = loc;
    while let Loc::Field(parent, _) = root {
        root = parent;
    }
    matches!(root, Loc::Id(_)).then(|| projection(loc)).flatten()
}

pub(super) fn destination<B>(instr: &Instr<Name, B>) -> Option<(Name, Vec<Name>)> {
    match instr {
        Instr::Init(name, ..) | Instr::Decl(name, ..) => Some((*name, Vec::new())),
        _ => instruction_operands(instr).1.and_then(projection),
    }
}

pub(super) struct Primitives<B> {
    pub(super) unary: HashMap<String, primop::Unary<B>>,
    pub(super) binary: HashMap<String, primop::Binary<B>>,
}

impl<B: BV> Primitives<B> {
    pub(super) fn new() -> Self {
        Self { unary: primop::unary_primops(), binary: primop::binary_primops() }
    }

    pub(super) fn is_product(&self, function: primop::Binary<B>) -> bool {
        std::ptr::fn_addr_eq(self.binary["mult_int"], function)
    }
}

type Key = (usize, Name, Vec<Name>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SegmentArithmetic {
    Caller,
    Producer,
}

pub(super) struct Slice<'a, B> {
    pub(super) ir: &'a [Instr<Name, B>],
    pub(super) cfg: &'a RegionCfg,
    pub(super) primitives: &'a Primitives<B>,
    pub(super) preserve_casts: bool,
    pub(super) segment_arithmetic: Option<SegmentArithmetic>,
    pub(super) identities: &'a HashSet<Name>,
    pub(super) capture_entry: bool,
    pub(super) head: usize,
    pub(super) members: &'a BTreeSet<usize>,
    pub(super) writes: HashSet<Name>,
    pub(super) address_taken: &'a HashSet<Name>,
    pub(super) path: Option<&'a [usize]>,
    pub(super) values: HashMap<Key, Option<Term>>,
    pub(super) visiting: HashSet<Key>,
}

impl<'a, B: BV> Slice<'a, B> {
    pub(super) fn new(
        ir: &'a [Instr<Name, B>],
        cfg: &'a RegionCfg,
        primitives: &'a Primitives<B>,
        address_taken: &'a HashSet<Name>,
    ) -> Self {
        // 空边界表示追踪到函数入口。
        static NO_INSTRUCTIONS: BTreeSet<usize> = BTreeSet::new();
        static NO_IDENTITIES: std::sync::LazyLock<HashSet<Name>> = std::sync::LazyLock::new(HashSet::new);
        Self {
            ir,
            cfg,
            primitives,
            preserve_casts: false,
            segment_arithmetic: None,
            identities: &NO_IDENTITIES,
            capture_entry: false,
            head: 0,
            members: &NO_INSTRUCTIONS,
            writes: HashSet::new(),
            address_taken,
            path: None,
            values: HashMap::new(),
            visiting: HashSet::new(),
        }
    }

    pub(super) fn definitions(&self, pc: usize, name: Name, fields: &[Name]) -> BTreeSet<Def> {
        let cut = self.writes.contains(&name);
        if cut && pc == self.head {
            return BTreeSet::from([Def::Header]);
        }
        let mut defs = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![pc];
        while let Some(read) = pending.pop() {
            if !seen.insert(read) {
                continue;
            }
            if read == 0 {
                defs.insert(Def::Entry);
            }
            let predecessors = self.cfg.predecessors(read);
            let chosen = self.path.and_then(|path| {
                let index = path.iter().position(|pc| *pc == read).expect("读取点必须在已选路径上");
                index.checked_sub(1).map(|previous| path[previous])
            });
            for pred in predecessors.filter(|pc| self.path.is_none() || chosen == Some(*pc)) {
                if self.segment_arithmetic == Some(SegmentArithmetic::Caller) && pred >= read {
                    defs.insert(Def::Unknown);
                    continue;
                }
                if let Some((dest, path)) = destination(&self.ir[pred]) {
                    if dest == name && (fields.starts_with(&path) || path.starts_with(fields)) {
                        defs.insert(Def::Write(pred));
                        continue;
                    }
                }
                if cut && pred == self.head {
                    defs.insert(Def::Header);
                } else {
                    pending.push(pred);
                }
            }
        }
        defs
    }

    /// 同一路径上的字段共享来边，乘积和方向证明均须保留这种关联。
    pub(super) fn all_returns(&self, mut proves: impl FnMut(&mut Slice<'_, B>, &[usize], usize) -> bool) -> bool {
        if petgraph::algo::is_cyclic_directed(&self.cfg.graph) {
            return false;
        }
        let mut pending = vec![(0, Vec::new())];
        let mut returned = false;
        while let Some((pc, mut path)) = pending.pop() {
            let Some(instr) = self.ir.get(pc) else { return false };
            path.push(pc);
            match instr {
                Instr::End => {
                    let mut along_path = Slice {
                        path: Some(&path),
                        segment_arithmetic: self.segment_arithmetic,
                        ..Slice::new(self.ir, self.cfg, self.primitives, self.address_taken)
                    };
                    if !proves(&mut along_path, &path, pc) {
                        return false;
                    }
                    returned = true;
                }
                Instr::Arbitrary => return false,
                _ => {
                    let mut successors = self
                        .cfg
                        .successors(pc)
                        .filter_map(|(point, _)| match point {
                            RegionPoint::Instruction(next) => Some(next),
                            _ => None,
                        })
                        .peekable();
                    while let Some(next) = successors.next() {
                        if successors.peek().is_none() {
                            pending.push((next, path));
                            break;
                        }
                        pending.push((next, path.clone()));
                    }
                }
            }
        }
        returned
    }

    pub(super) fn inputs<'s>(
        &self,
        pc: usize,
        root: &Exp<Name>,
        call_inputs: impl Fn(Name) -> &'s [usize],
        external: impl Fn(Name) -> bool,
    ) -> BTreeSet<Name> {
        let mut inputs = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![(pc, root, Vec::new())];
        while let Some((pc, exp, fields)) = pending.pop() {
            match exp {
                Exp::Id(name) if !external(*name) && !self.address_taken.contains(name) => {
                    if !seen.insert((pc, *name, fields.clone())) {
                        continue;
                    }
                    for definition in self.definitions(pc, *name, &fields) {
                        let at = match definition {
                            Def::Entry | Def::Header => {
                                inputs.insert(*name);
                                continue;
                            }
                            Def::Write(at) => at,
                            Def::Unknown => continue,
                        };
                        // 循环头已有求值的槽即为拆片边界，与它在外部如何生成无关。
                        if !self.members.is_empty() && !self.members.contains(&at) {
                            inputs.insert(*name);
                            continue;
                        }
                        let instr = &self.ir[at];
                        let (_, written) = destination(instr).unwrap();
                        let Some(path) = fields.strip_prefix(written.as_slice()) else { continue };
                        match instr {
                            Instr::Init(_, _, source, _) | Instr::Copy(_, source, _) => {
                                pending.push((at, source, path.to_vec()));
                            }
                            Instr::PrimopUnary(..) | Instr::PrimopBinary(..) | Instr::PrimopVariadic(..)
                                if path.is_empty() && primop::intrinsic_effect(instr) == Some(primop::Effect::Pure) =>
                            {
                                pending
                                    .extend(instruction_operands(instr).0.into_iter().map(|arg| (at, arg, Vec::new())));
                            }
                            Instr::Call(_, false, callee, args, _) if path.is_empty() => {
                                pending
                                    .extend(call_inputs(*callee).iter().map(|&index| (at, &args[index], Vec::new())));
                            }
                            _ => (),
                        }
                    }
                }
                Exp::Field(base, field) => {
                    let mut path = vec![*field];
                    path.extend(fields);
                    pending.push((pc, base, path));
                }
                Exp::Struct(_, values) => {
                    if let Some((field, rest)) = fields.split_first() {
                        if let Some((_, value)) = values.iter().find(|(name, _)| name == field) {
                            pending.push((pc, value, rest.to_vec()));
                        }
                    }
                }
                Exp::Call(_, args) if fields.is_empty() => {
                    pending.extend(args.iter().map(|arg| (pc, arg, Vec::new())));
                }
                _ => (),
            }
        }
        inputs
    }

    pub(super) fn variable(&mut self, pc: usize, name: Name, fields: &[Name]) -> Option<Term> {
        if self.address_taken.contains(&name) {
            return None;
        }
        let key = (pc, name, fields.to_vec());
        if let Some(value) = self.values.get(&key) {
            return value.clone();
        }
        if !self.visiting.insert(key.clone()) {
            return None;
        }
        let value = self.variable_uncached(pc, name, fields);
        self.visiting.remove(&key);
        self.values.insert(key, value.clone());
        value
    }

    fn variable_uncached(&mut self, pc: usize, name: Name, fields: &[Name]) -> Option<Term> {
        let definitions = self.definitions(pc, name, fields);
        if self.capture_entry
            && fields.is_empty()
            && !self.writes.contains(&name)
            && !definitions.is_empty()
            && definitions.iter().all(|def| match def {
                Def::Entry => true,
                Def::Write(pc) => !self.members.contains(pc),
                _ => false,
            })
        {
            return Some(Term::EntryLocal(name));
        }
        let mut defs = definitions.iter().copied();
        let first = self.value(defs.next()?, name, fields);
        if first.is_some() && defs.all(|def| self.value(def, name, fields) == first) {
            return first;
        }
        // 同一个合流产生的绑定仍可作除数，即使各来边的值不同。
        if self.segment_arithmetic == Some(SegmentArithmetic::Caller)
            && definitions.iter().all(|def| matches!(def, Def::Write(_)))
        {
            return Some(Term::Reaching(name, fields.to_vec(), definitions));
        }
        None
    }

    pub(super) fn value(&mut self, def: Def, name: Name, fields: &[Name]) -> Option<Term> {
        let pc = match def {
            Def::Entry if fields.is_empty() => return Some(Term::Input(name)),
            Def::Header if fields.is_empty() => return Some(Term::Current(name)),
            Def::Write(pc) => pc,
            _ => return None,
        };
        let instr = &self.ir[pc];
        let (_, path) = destination(instr)?;
        let fields = fields.strip_prefix(path.as_slice())?;
        match instr {
            Instr::Init(_, _, val, _) => self.exp(pc, val, fields),
            Instr::Copy(loc, val, _) if local_projection(loc).is_some() => self.exp(pc, val, fields),
            Instr::PrimopUnary(_, f, arg, _) if fields.is_empty() => {
                let has = |id| self.primitives.unary.get(id).is_some_and(|p| std::ptr::fn_addr_eq(*p, *f));
                let conversion = [
                    ("%i64->%i", Conversion::Widen),
                    ("%i->%i64", Conversion::Narrow),
                    ("sail_unsigned", Conversion::BitsToInt { signed: false }),
                    ("sail_signed", Conversion::BitsToInt { signed: true }),
                ]
                .into_iter()
                .find_map(|(name, conversion)| has(name).then_some(conversion));
                if let Some(conversion) = conversion {
                    self.exp(pc, arg, &[])?.convert(conversion)
                } else if has("neg_int") {
                    Term::add(Term::Int(0), self.exp(pc, arg, &[])?, true, Arithmetic::Int)
                } else if has("not") {
                    Some(Term::Not(Box::new(self.exp(pc, arg, &[])?)))
                } else if self.segment_arithmetic.is_some() {
                    Some(Term::Call(pc, Vec::new()))
                } else {
                    None
                }
            }
            Instr::PrimopBinary(_, f, a, b, _) if fields.is_empty() => {
                let has = |id| self.primitives.binary.get(id).is_some_and(|p| std::ptr::fn_addr_eq(*p, *f));
                if self.primitives.is_product(*f) || has("tdiv_int") {
                    let left = Box::new(self.exp(pc, a, &[])?);
                    let right = Box::new(self.exp(pc, b, &[])?);
                    return Some(if self.primitives.is_product(*f) {
                        Term::Multiply(left, right)
                    } else {
                        Term::Divide(left, right)
                    });
                }
                if has("add_int") || has("sub_int") {
                    return Term::add(self.exp(pc, a, &[])?, self.exp(pc, b, &[])?, has("sub_int"), Arithmetic::Int);
                }
                let op = [
                    ("add_bits", Op::Bvadd),
                    ("sub_bits", Op::Bvsub),
                    ("eq_int", Op::Eq),
                    ("eq_bits", Op::Eq),
                    ("neq", Op::Neq),
                    ("neq_bits", Op::Neq),
                    ("lt", Op::Lt),
                    ("lteq", Op::Lteq),
                    ("gt", Op::Gt),
                    ("gteq", Op::Gteq),
                ]
                .into_iter()
                .find_map(|(id, op)| has(id).then_some(op));
                match op {
                    Some(op) => self.binary(pc, op, a, b),
                    None if self.segment_arithmetic.is_some() => Some(Term::Call(pc, Vec::new())),
                    _ => None,
                }
            }
            Instr::Call(..) if !self.members.contains(&pc) => Some(Term::Call(pc, fields.to_vec())),
            Instr::Call(_, false, function, args, _) if self.identities.contains(function) => {
                let [arg] = args.as_slice() else { unreachable!() };
                if self.capture_entry {
                    // 调用假设和停止点可能改变此处的返回行为；由原调用来源路径处理。
                    None
                } else {
                    Some(Term::Forwarded(Box::new(self.exp(pc, arg, fields)?), *function))
                }
            }
            _ => None,
        }
    }

    fn binary(&mut self, pc: usize, op: Op, a: &Exp<Name>, b: &Exp<Name>) -> Option<Term> {
        let a = self.exp(pc, a, &[])?;
        let b = self.exp(pc, b, &[])?;
        let relation = match op {
            Op::Add | Op::Sub => return Term::add(a, b, matches!(op, Op::Sub), Arithmetic::I64),
            Op::Bvadd | Op::Bvsub => return Term::add(a, b, matches!(op, Op::Bvsub), Arithmetic::Bits),
            Op::Eq => Relation::Eq,
            Op::Neq => Relation::Ne,
            Op::Lt => Relation::Lt,
            Op::Lteq => Relation::Le,
            Op::Gt => Relation::Gt,
            Op::Gteq => Relation::Ge,
            _ => return None,
        };
        Some(Term::Comparison(relation, Box::new(a), Box::new(b)))
    }

    pub(super) fn exp(&mut self, pc: usize, exp: &Exp<Name>, fields: &[Name]) -> Option<Term> {
        match exp {
            Exp::Id(name) => self.variable(pc, *name, fields),
            Exp::Field(exp, field) => {
                let mut path = vec![*field];
                path.extend_from_slice(fields);
                self.exp(pc, exp, &path)
            }
            Exp::Struct(_, values) if !fields.is_empty() => {
                let value = values.iter().find(|(name, _)| *name == fields[0])?;
                self.exp(pc, &value.1, &fields[1..])
            }
            _ if !fields.is_empty() => None,
            Exp::I64(i) => Some(Term::I64(*i)),
            Exp::I128(i) => Some(Term::Int(*i)),
            Exp::Bits(bits) => Some(Term::Bits(bits.lower_u64(), bits.len())),
            Exp::Bool(b) => Some(Term::Bool(*b)),
            Exp::Call(op, args) => match args.as_slice() {
                [a, b] => self.binary(pc, *op, a, b),
                [a] if matches!(op, Op::Not) => Some(Term::Not(Box::new(self.exp(pc, a, &[])?))),
                [a] if matches!(op, Op::IsEmpty) => Some(Term::Empty(Box::new(self.exp(pc, a, &[])?))),
                [a] if matches!(op, Op::Tail) => Some(Term::Tail(Box::new(self.exp(pc, a, &[])?))),
                [a] if matches!(op, Op::Unsigned(64) | Op::Signed(64)) => {
                    self.exp(pc, a, &[])?.convert(Conversion::BitsToI64 { signed: matches!(op, Op::Signed(_)) })
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn initial(&mut self, name: Name) -> Option<Term> {
        // 去掉这一轮的回边，只追查第一次进入循环前的定义。
        let mut entries = self.cfg.predecessors(self.head).filter(|pc| !self.members.contains(pc));
        let entry = entries.next()?;
        if entries.next().is_some() {
            return None;
        }
        if destination(&self.ir[entry]).is_some_and(|(dest, _)| dest == name) {
            return self.value(Def::Write(entry), name, &[]);
        }
        self.variable(entry, name, &[])
    }

    pub(super) fn progress(&mut self, name: Name, latches: &[usize]) -> Option<(BTreeSet<Term>, BTreeSet<usize>)> {
        let mut steps = BTreeSet::new();
        let mut updates = BTreeSet::new();
        for &latch in latches {
            for def in self.definitions(latch, name, &[]) {
                match def {
                    Def::Header => continue,
                    Def::Write(pc) if self.members.contains(&pc) => {
                        let previous = Term::Current(name);
                        let value = self.value(def, name, &[])?;
                        let step = match &value {
                            Term::Convert(Conversion::Narrow, wide) if !self.preserve_casts => {
                                wide.step_from(&Term::Convert(Conversion::Widen, Box::new(previous)))?
                            }
                            _ => value.step_from(&previous)?,
                        };
                        if step == Term::Int(0) {
                            return None;
                        }
                        steps.insert(step);
                        updates.insert(pc);
                    }
                    _ => return None,
                }
            }
        }
        (!updates.is_empty()).then_some((steps, updates))
    }
}
