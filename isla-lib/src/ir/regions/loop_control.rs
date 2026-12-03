use super::*;
use crate::ir::Ty;
use crate::source_loc::SourceLoc;

mod register_index;
mod segment_width;
mod shared_prefix;
pub(crate) use register_index::{bank_size, IndexParameters};
pub(crate) use segment_width::{SegmentWidth, WidthInput};
pub(crate) use shared_prefix::{RecoverySlot, SharedPrefix};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    Parameter(Name),
    Local { pc: usize, slot: Name },
    RegisterIndex { pc: usize, slot: Name, registers: usize },
    Order { pc: usize, function: Name, slot: Name },
    CallResult { pc: usize, slot: Name, fields: Arc<[Name]>, forwarded_by: Vec<Name> },
    Entry { pc: usize, slots: Arc<[(Name, Ty<Name>)]>, iterations: Option<EntryIterations> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct EntryIterations {
    pub index: Name,
    pub end: Name,
    pub step: Option<Name>,
    pub indexed: bool,
}

impl EntryIterations {
    pub(crate) fn count(start: i64, end: i64) -> Option<i128> {
        if start > end {
            return Some(0);
        }
        // 含端点循环还要比较最后一次自增后的下标，禁止把回绕算成正常退出。
        let exit = end.checked_add(1)?;
        Some(i128::from(exit) - i128::from(start))
    }
}

#[derive(Debug)]
pub(crate) struct Site {
    pub head: usize,
    pub comparison: usize,
    pub latches: Vec<usize>,
    pub source: Source,
    pub info: SourceLoc,
    pub join: RegionPoint,
    pub normal_exit: Option<usize>,
    pub entry_pure: bool,
    pub order_fields: Option<[Name; 3]>,
    pub region: Option<Arc<Region>>,
    pub ty: Option<Ty<Name>>,
    pub reported: std::sync::Mutex<HashSet<Option<u32>>>,
    pub order_supported: OnceLock<bool>,
    pub shared_prefix: OnceLock<Option<Arc<SharedPrefix>>>,
    pub segment_widths: OnceLock<Vec<SegmentWidth>>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Int(i128),
    Bool(bool),
    Input(Name),
    Current(Name),
    Call(usize, Vec<Name>),
    Forwarded(Box<Term>, Name),
    EntryLocal(Name),
    Reaching(Name, Vec<Name>, BTreeSet<Def>),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Comparison(Box<Term>, Box<Term>),
    Equal(Box<Term>, Box<Term>),
    Multiply(Box<Term>, Box<Term>),
    Divide(Box<Term>, Box<Term>),
    Not(Box<Term>),
    Empty(Box<Term>),
    Tail(Box<Term>),
    Positive(Box<Term>),
    Widen(Box<Term>),
    Narrow(Box<Term>),
}

impl Term {
    fn add(a: Term, b: Term, subtract: bool) -> Option<Self> {
        match (&a, &b) {
            (Self::Int(a), Self::Int(b)) if subtract => a.checked_sub(*b).map(Self::Int),
            (Self::Int(a), Self::Int(b)) => a.checked_add(*b).map(Self::Int),
            _ if subtract => Some(Self::Sub(Box::new(a), Box::new(b))),
            _ => Some(Self::Add(Box::new(a), Box::new(b))),
        }
    }

    fn source(&self) -> Option<Source> {
        match self {
            Self::Input(name) => Some(Source::Parameter(*name)),
            Self::Add(a, b) | Self::Sub(a, b) if matches!(**b, Self::Int(_)) => a.source(),
            Self::Add(a, b) if matches!(**a, Self::Int(_)) => b.source(),
            _ => None,
        }
    }

    fn call_result(&self, forwarded_by: &mut Vec<Name>) -> Option<(usize, &[Name])> {
        match self {
            Self::Call(pc, fields) => Some((*pc, fields)),
            Self::Forwarded(term, function) => {
                forwarded_by.push(*function);
                term.call_result(forwarded_by)
            }
            Self::Add(a, b) | Self::Sub(a, b) if matches!(**b, Self::Int(_)) => a.call_result(forwarded_by),
            Self::Add(a, b) | Self::Sub(a, b) if matches!(**a, Self::Int(_)) => b.call_result(forwarded_by),
            _ => None,
        }
    }

    fn counter(&self) -> Option<Name> {
        match self {
            Self::Current(name) => Some(*name),
            Self::Add(a, b) | Self::Sub(a, b) if matches!(**b, Self::Int(_)) => a.counter(),
            _ => None,
        }
    }

    fn entry_slots(&self, slots: &mut BTreeSet<Name>) -> Option<()> {
        match self {
            Self::Int(_) => (),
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

    fn step(&self, slot: Name, capture_entry: bool) -> Option<Term> {
        match self {
            Self::Add(a, b) if **a == Self::Current(slot) => Some((**b).clone()),
            Self::Add(a, b) if **b == Self::Current(slot) => Some((**a).clone()),
            Self::Sub(a, b) if **a == Self::Current(slot) && (capture_entry || matches!(**b, Self::Int(_))) => {
                Self::add(Self::Int(0), (**b).clone(), true)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Def {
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

fn destination<B>(instr: &Instr<Name, B>) -> Option<(Name, Vec<Name>)> {
    match instr {
        Instr::Init(name, ..) | Instr::Decl(name, ..) => Some((*name, Vec::new())),
        _ => instruction_operands(instr).1.and_then(projection),
    }
}

struct Primitives<B> {
    unary: HashMap<String, primop::Unary<B>>,
    binary: HashMap<String, primop::Binary<B>>,
}

impl<B: BV> Primitives<B> {
    fn new() -> Self {
        Self { unary: primop::unary_primops(), binary: primop::binary_primops() }
    }
}

type Key = (usize, Name, Vec<Name>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum SegmentArithmetic {
    Caller,
    Producer,
}

struct Slice<'a, B> {
    ir: &'a [Instr<Name, B>],
    cfg: &'a RegionCfg,
    primitives: &'a Primitives<B>,
    recursion: bool,
    segment_arithmetic: Option<SegmentArithmetic>,
    identities: &'a HashSet<Name>,
    capture_entry: bool,
    head: usize,
    members: &'a BTreeSet<usize>,
    writes: HashSet<Name>,
    address_taken: &'a HashSet<Name>,
    values: HashMap<Key, Option<Term>>,
    visiting: HashSet<Key>,
}

impl<B: BV> Slice<'_, B> {
    fn definitions(&self, pc: usize, name: Name, fields: &[Name]) -> BTreeSet<Def> {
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
            for pred in self.cfg.predecessors(read) {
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

    fn variable(&mut self, pc: usize, name: Name, fields: &[Name]) -> Option<Term> {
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

    fn value(&mut self, def: Def, name: Name, fields: &[Name]) -> Option<Term> {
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
            Instr::Copy(loc, val, _) if !matches!(loc, Loc::Index(..)) => self.exp(pc, val, fields),
            Instr::PrimopUnary(_, f, arg, _) if fields.is_empty() => {
                let identity = ["%i64->%i", "%i->%i64", "sail_unsigned"]
                    .iter()
                    .filter(|id| self.segment_arithmetic.is_none() || **id != "sail_unsigned")
                    .any(|id| self.primitives.unary.get(*id).is_some_and(|p| std::ptr::fn_addr_eq(*p, *f)));
                if self.recursion && std::ptr::fn_addr_eq(self.primitives.unary["%i64->%i"], *f) {
                    let value = self.exp(pc, arg, &[])?;
                    if matches!(value, Term::Int(_)) {
                        Some(value)
                    } else {
                        Some(Term::Widen(Box::new(value)))
                    }
                } else if self.recursion && std::ptr::fn_addr_eq(self.primitives.unary["%i->%i64"], *f) {
                    Some(Term::Narrow(Box::new(self.exp(pc, arg, &[])?)))
                } else if identity && !self.recursion {
                    self.exp(pc, arg, &[])
                } else if !self.recursion && std::ptr::fn_addr_eq(self.primitives.unary["neg_int"], *f) {
                    Term::add(Term::Int(0), self.exp(pc, arg, &[])?, true)
                } else if std::ptr::fn_addr_eq(self.primitives.unary["not"], *f) {
                    Some(Term::Not(Box::new(self.exp(pc, arg, &[])?)))
                } else if self.segment_arithmetic.is_some() {
                    Some(Term::Call(pc, Vec::new()))
                } else {
                    None
                }
            }
            Instr::PrimopBinary(_, f, a, b, _) if fields.is_empty() => {
                let has = |id| self.primitives.binary.get(id).is_some_and(|p| std::ptr::fn_addr_eq(*p, *f));
                if self.capture_entry && (has("mult_int") || has("tdiv_int")) {
                    let entry_a = Box::new(self.exp(pc, a, &[])?);
                    let entry_b = Box::new(self.exp(pc, b, &[])?);
                    return Some(if has("mult_int") {
                        Term::Multiply(entry_a, entry_b)
                    } else {
                        Term::Divide(entry_a, entry_b)
                    });
                }
                if self.segment_arithmetic.is_some() {
                    let arithmetic = if has("eq_int") {
                        Term::Equal
                    } else if has("mult_int") {
                        Term::Multiply
                    } else if has("tdiv_int") {
                        Term::Divide
                    } else {
                        return Some(Term::Call(pc, Vec::new()));
                    };
                    return Some(arithmetic(Box::new(self.exp(pc, a, &[])?), Box::new(self.exp(pc, b, &[])?)));
                }
                let op = if self.recursion {
                    if has("sub_bits") {
                        Op::Bvsub
                    } else if has("eq_bits") {
                        Op::Eq
                    } else if has("neq_bits") {
                        Op::Neq
                    } else if has("sub_int") {
                        Op::Sub
                    } else if has("gt") {
                        Op::Gt
                    } else if has("lteq") {
                        Op::Lteq
                    } else if has("lt") {
                        Op::Lt
                    } else if has("gteq") {
                        Op::Gteq
                    } else {
                        return None;
                    }
                } else if has("add_int") || has("add_bits") {
                    Op::Add
                } else if has("sub_int") || has("sub_bits") {
                    Op::Sub
                } else if ["eq_int", "neq", "eq_bits", "neq_bits", "lt", "lteq", "gt", "gteq"].into_iter().any(has) {
                    Op::Eq
                } else {
                    return None;
                };
                self.binary(pc, op, a, b)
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
        if self.recursion {
            return match (op, a, b) {
                (Op::Sub | Op::Bvsub, a, b) => Term::add(a, b, true),
                (Op::Eq, a, b) => Some(Term::Comparison(Box::new(a), Box::new(b))),
                (Op::Neq, a, b) => Some(Term::Not(Box::new(Term::Comparison(Box::new(a), Box::new(b))))),
                (Op::Gt, value, Term::Int(0)) | (Op::Lt, Term::Int(0), value) => Some(Term::Positive(Box::new(value))),
                (Op::Lteq, value, Term::Int(0)) | (Op::Gteq, Term::Int(0), value) => {
                    Some(Term::Not(Box::new(Term::Positive(Box::new(value)))))
                }
                _ => None,
            };
        }
        match op {
            Op::Eq if self.segment_arithmetic.is_some() => Some(Term::Equal(Box::new(a), Box::new(b))),
            Op::Add | Op::Bvadd => Term::add(a, b, false),
            Op::Sub | Op::Bvsub => Term::add(a, b, true),
            Op::Eq | Op::Neq | Op::Lt | Op::Lteq | Op::Gt | Op::Gteq => {
                Some(Term::Comparison(Box::new(a), Box::new(b)))
            }
            _ => None,
        }
    }

    fn exp(&mut self, pc: usize, exp: &Exp<Name>, fields: &[Name]) -> Option<Term> {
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
            Exp::I64(i) => Some(Term::Int((*i).into())),
            Exp::I128(i) => Some(Term::Int(*i)),
            Exp::Bits(bits) if bits.len() <= 64 => Some(Term::Int(bits.lower_u64().into())),
            Exp::Bool(b) => Some(Term::Bool(*b)),
            Exp::Call(op, args) => match args.as_slice() {
                [a, b] => self.binary(pc, *op, a, b),
                [a] if matches!(op, Op::Not) => Some(Term::Not(Box::new(self.exp(pc, a, &[])?))),
                [a] if matches!(op, Op::IsEmpty) => Some(Term::Empty(Box::new(self.exp(pc, a, &[])?))),
                [a] if matches!(op, Op::Tail) => Some(Term::Tail(Box::new(self.exp(pc, a, &[])?))),
                [a] if !self.recursion
                    && self.segment_arithmetic.is_none()
                    && matches!(op, Op::Unsigned(_) | Op::Signed(_)) =>
                {
                    self.exp(pc, a, &[])
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn initial(&mut self, name: Name) -> Option<Term> {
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

    fn progress(&mut self, name: Name, latches: &[usize]) -> Option<(BTreeSet<Term>, BTreeSet<usize>)> {
        let mut steps = BTreeSet::new();
        let mut updates = BTreeSet::new();
        for &latch in latches {
            for def in self.definitions(latch, name, &[]) {
                match def {
                    Def::Header => continue,
                    Def::Write(pc) if self.members.contains(&pc) => {
                        let step = self.value(def, name, &[])?.step(name, self.capture_entry)?;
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

/// 沿一个比较分支核对能否到达回边。只传播本轮实际写入的布尔常量。
/// 对 finished 菱形，取退出侧后可一直跟到消费该布尔槽的最后一个 Jump。
fn reaches_latch<B: BV>(
    slice: &Slice<'_, B>,
    start: RegionPoint,
    latches: &[usize],
    blocked: &BTreeSet<usize>,
) -> bool {
    let mut relevant = HashSet::new();
    for &latch in latches {
        for pc in std::iter::once(latch).chain(slice.cfg.predecessors(latch)) {
            if let Instr::Jump(exp, ..) = &slice.ir[pc] {
                exp.collect_ids(&mut relevant);
            }
        }
    }
    loop {
        let before = relevant.len();
        for &pc in slice.members {
            match &slice.ir[pc] {
                Instr::Copy(Loc::Id(dest), Exp::Id(source), _) | Instr::Init(dest, _, Exp::Id(source), _)
                    if relevant.contains(dest) =>
                {
                    relevant.insert(*source);
                }
                _ => (),
            }
        }
        if relevant.len() == before {
            break;
        }
    }
    let mut visited = HashSet::new();
    let mut pending = vec![(start, BTreeMap::<Name, bool>::new())];
    while let Some((RegionPoint::Instruction(pc), mut flags)) = pending.pop() {
        if !slice.members.contains(&pc) || blocked.contains(&pc) || !visited.insert((pc, flags.clone())) {
            continue;
        }
        if latches.contains(&pc) {
            return true;
        }
        let read = |exp: &Exp<Name>| match exp {
            Exp::Bool(value) => Some(*value),
            Exp::Id(name) => flags.get(name).copied(),
            Exp::Call(Op::Not, args) if matches!(args.as_slice(), [Exp::Id(_)]) => {
                let Exp::Id(name) = args[0] else { unreachable!() };
                flags.get(&name).map(|value| !value)
            }
            _ => None,
        };
        let condition = match &slice.ir[pc] {
            Instr::Jump(exp, ..) => read(exp),
            _ => None,
        };
        if let Some((name, fields)) = destination(&slice.ir[pc]) {
            if relevant.contains(&name) && !slice.address_taken.contains(&name) {
                let value = match &slice.ir[pc] {
                    Instr::Init(_, _, exp, _) | Instr::Copy(_, exp, _) if fields.is_empty() => read(exp),
                    _ => None,
                };
                if let Some(value) = value {
                    flags.insert(name, value);
                } else {
                    flags.remove(&name);
                }
            }
        }
        pending.extend(slice.cfg.successors(pc).filter_map(|(point, edge)| match edge {
            EdgeKind::Jump(polarity) if condition.is_some_and(|value| value != polarity) => None,
            _ => Some((point, flags.clone())),
        }));
    }
    false
}

fn source_for<B: BV>(
    slice: &mut Slice<'_, B>,
    counter: &Term,
    bound: &Term,
    latches: &[usize],
) -> Option<(Source, Option<[Name; 3]>)> {
    let name = counter.counter()?;
    let (steps, updates) = slice.progress(name, latches)?;
    if reaches_latch(slice, RegionPoint::Instruction(slice.head), latches, &updates) {
        return None;
    }
    let initial = slice.initial(name)?;
    match (&initial, bound, steps.first()?) {
        (Term::Int(_), Term::Int(0), _)
            if *counter == Term::Current(name) && steps.iter().all(|step| matches!(step, Term::Int(n) if *n < 0)) =>
        {
            Some((Source::Local { pc: slice.head, slot: name }, None))
        }
        (Term::Call(first, a), Term::Call(last, b), Term::Call(step, c))
            if steps.len() == 1
                && first == last
                && last == step
                && a.len() == 1
                && b.len() == 1
                && c.len() == 1
                && a != b
                && a != c
                && b != c =>
        {
            let Instr::Call(_, _, function, args, _) = &slice.ir[*first] else { unreachable!() };
            let [Exp::Id(argument)] = args.as_slice() else { return None };
            let mut source = Source::Order { pc: *first, function: *function, slot: *argument };
            let defs = slice.definitions(*first, *argument, &[]);
            if let Some(Def::Write(conversion)) = defs.first().copied() {
                if defs.len() == 1 && conversion < *first && !slice.members.contains(&conversion) {
                    if let Instr::PrimopUnary(Loc::Id(dest), f, Exp::Id(slot), _) = &slice.ir[conversion] {
                        if dest == argument
                            && std::ptr::fn_addr_eq(slice.primitives.unary["%i64->%i"], *f)
                            && slice.ir[conversion + 1..*first].iter().all(|instr| matches!(instr, Instr::Decl(..)))
                        {
                            source = Source::Order { pc: conversion, function: *function, slot: *slot };
                        }
                    }
                }
            }
            Some((source, Some([a[0], b[0], c[0]])))
        }
        (Term::Int(_), _, Term::Int(1 | -1)) if steps.len() == 1 => {
            bound.source().or_else(|| call_result_source(slice, bound)).map(|source| (source, None))
        }
        (_, Term::Int(_), Term::Int(1 | -1)) if steps.len() == 1 => {
            call_result_source(slice, &initial).map(|source| (source, None))
        }
        _ => None,
    }
}

fn call_result_source<B: BV>(slice: &Slice<'_, B>, term: &Term) -> Option<Source> {
    let mut forwarded_by = Vec::new();
    let (producer, fields) = term.call_result(&mut forwarded_by)?;
    let Instr::Call(Loc::Id(slot), ..) = &slice.ir[producer] else { return None };
    // 先具体化原字段，后续解构、复制与常量加减都在同一片内执行。
    // 仅当前缀直通循环时在此切分。含其他控制流的前缀只执行一次，在循环头用已求值的槽。
    let pc = producer + 1;
    if pc > slice.head
        || (pc..slice.head).any(|at| {
            slice.members.contains(&at)
                || slice.cfg.successors(at).map(|(point, _)| point).ne([RegionPoint::Instruction(at + 1)])
        })
    {
        return None;
    }
    Some(Source::CallResult { pc, slot: *slot, fields: Arc::from(fields), forwarded_by })
}

/// 只有直接的有符号比较和唯一的单位更新可以按轮数推导循环跳转。
fn entry_iterations<B: BV>(
    slice: &Slice<'_, B>,
    comparison: usize,
    latches: &[usize],
    slots: &[(Name, Ty<Name>)],
) -> Option<EntryIterations> {
    let Instr::Jump(Exp::Call(Op::Gt, operands), exit, _) = &slice.ir[comparison] else { return None };
    let [Exp::Id(index), Exp::Id(end)] = operands.as_slice() else { return None };
    let [latch] = latches else { return None };
    let update = latch.checked_sub(1)?;
    if !(slice.head <= comparison && comparison < update)
        || slice.cfg.predecessors(slice.head).filter(|pc| slice.members.contains(pc)).ne([*latch])
        || slice.members.contains(exit)
        || !slice.members.contains(&(comparison + 1))
        || !slice.members.contains(&update)
        || !matches!(slice.ir[*latch], Instr::Goto(head) if head == slice.head)
        || slice.cfg.predecessors(*latch).ne([update])
        || !(slice.head..comparison)
            .all(|pc| matches!(slice.ir[pc], Instr::Decl(..)) && slice.cfg.predecessors(pc + 1).eq([pc]))
    {
        return None;
    }
    let Instr::Copy(Loc::Id(written), Exp::Call(Op::Add, args), _) = &slice.ir[update] else { return None };
    if written != index
        || slice
            .members
            .iter()
            .any(|&pc| pc != update && destination(&slice.ir[pc]).is_some_and(|(written, _)| written == *index))
    {
        return None;
    }
    let step = match args.as_slice() {
        [Exp::Id(name), step] | [step, Exp::Id(name)] if name == index => match step {
            Exp::I64(1) => None,
            Exp::Id(step) => Some(*step),
            _ => return None,
        },
        _ => return None,
    };
    let constituents = [Some(*index), Some(*end), step];
    if constituents
        .into_iter()
        .flatten()
        .any(|name| slice.address_taken.contains(&name) || !slots.contains(&(name, Ty::I64)))
        || slice.writes.contains(end)
        || step.is_some_and(|step| slice.writes.contains(&step))
    {
        return None;
    }
    Some(EntryIterations { index: *index, end: *end, step, indexed: false })
}

fn entry_sources<B: BV>(slice: &mut Slice<'_, B>, a: &Term, b: &Term, latches: &[usize]) -> Option<BTreeSet<Name>> {
    let (counter, bound) = if let Some(counter) = a.counter() { (counter, b) } else { (b.counter()?, a) };
    let (steps, updates) = slice.progress(counter, latches)?;
    if steps.len() != 1 || reaches_latch(slice, RegionPoint::Instruction(slice.head), latches, &updates) {
        return None;
    }
    let mut slots = BTreeSet::from([counter]);
    bound.entry_slots(&mut slots)?;
    steps.first()?.entry_slots(&mut slots)?;
    Some(slots)
}

#[derive(Clone, Copy)]
pub(crate) enum RecursiveControl {
    Decreasing(usize),
    EnumDispatch(usize),
}

impl RecursiveControl {
    pub(crate) fn parameter(self) -> usize {
        match self {
            Self::Decreasing(index) | Self::EnumDispatch(index) => index,
        }
    }
}

/// 递减参数的基例必须挡住所有直接自调用。枚举分派由执行器检查当前栈中的取值。
pub(crate) fn recursive_control<B: BV>(
    function: Name,
    params: &[(Name, &Ty<Name>)],
    body: &[Instr<Name, B>],
    enum_members: &HashMap<Name, (usize, usize, Name)>,
) -> Option<RecursiveControl> {
    let calls: Vec<_> = body
        .iter()
        .enumerate()
        .filter_map(|(pc, instr)| match instr {
            Instr::Call(_, _, callee, args, _) if *callee == function => Some((pc, args)),
            _ => None,
        })
        .collect();
    let address_taken =
        body.iter().flat_map(|instr| instruction_operands(instr).0).fold(HashSet::new(), |mut result, exp| {
            let mut pending = vec![exp];
            while let Some(exp) = pending.pop() {
                match exp {
                    Exp::Ref(name) => {
                        result.insert(*name);
                    }
                    Exp::Kind(_, exp) | Exp::Unwrap(_, exp) | Exp::Field(exp, _) => pending.push(exp),
                    Exp::Call(_, args) => pending.extend(args),
                    Exp::Struct(_, fields) => pending.extend(fields.iter().map(|(_, exp)| exp)),
                    _ => (),
                }
            }
            result
        });
    let immutable = |name| {
        !address_taken.contains(&name)
            && !body.iter().any(|instr| destination(instr).is_some_and(|(dest, _)| dest == name))
    };
    let enum_dispatch = || {
        params
            .iter()
            .position(|(name, ty)| {
                let Ty::Enum(enum_name) = ty else { return false };
                immutable(*name)
                    && body.iter().any(|instr| {
                        let Instr::Jump(Exp::Call(Op::Eq | Op::Neq, args), ..) = instr else { return false };
                        let [Exp::Id(a), Exp::Id(b)] = args.as_slice() else { return false };
                        [(*a, *b), (*b, *a)].into_iter().any(|(param, member)| {
                            param == *name && enum_members.get(&member).is_some_and(|(_, _, owner)| owner == enum_name)
                        })
                    })
            })
            .map(RecursiveControl::EnumDispatch)
    };
    if calls.is_empty() || !params.iter().any(|(_, ty)| matches!(ty, Ty::Bits(_) | Ty::List(_) | Ty::I64 | Ty::I128)) {
        return enum_dispatch();
    }
    let cfg = RegionCfg::new(body, RegionOptions::default());
    let forward = simple_fast(&cfg.graph, cfg.pcs[0]);
    let primitives = Primitives::new();
    let mut slice = Slice {
        ir: body,
        cfg: &cfg,
        primitives: &primitives,
        recursion: true,
        segment_arithmetic: None,
        identities: &HashSet::new(),
        capture_entry: false,
        head: 0,
        members: &BTreeSet::new(),
        writes: HashSet::new(),
        address_taken: &address_taken,
        values: HashMap::new(),
        visiting: HashSet::new(),
    };
    for (pc, instr) in body.iter().enumerate() {
        let Instr::Jump(condition, ..) = instr else { continue };
        let Some(mut term) = slice.exp(pc, condition, &[]) else { continue };
        let mut base_when = true;
        while let Term::Not(inner) = term {
            term = *inner;
            base_when = !base_when;
        }
        enum Rank {
            List,
            Bits,
            Int,
            WidenedInt,
        }
        let (name, rank) = match term {
            Term::Empty(input) => match *input {
                Term::Input(name) => (name, Rank::List),
                _ => continue,
            },
            Term::Comparison(a, b) => match (*a, *b) {
                (Term::Input(name), Term::Int(0)) | (Term::Int(0), Term::Input(name)) => (name, Rank::Bits),
                _ => continue,
            },
            Term::Positive(input) => {
                base_when = !base_when;
                match *input {
                    Term::Input(name) => (name, Rank::Int),
                    Term::Widen(input) => match *input {
                        Term::Input(name) => (name, Rank::WidenedInt),
                        _ => continue,
                    },
                    _ => continue,
                }
            }
            _ => continue,
        };
        let Some(index) = params.iter().position(|(param, ty)| {
            *param == name
                && match rank {
                    Rank::List => matches!(ty, Ty::List(_)),
                    Rank::Bits => matches!(ty, Ty::Bits(width) if *width > 0),
                    Rank::Int => matches!(ty, Ty::I64 | Ty::I128),
                    Rank::WidenedInt => matches!(ty, Ty::I64),
                }
        }) else {
            continue;
        };
        // 查询开关读取当前帧与祖先帧的形参，要求它在整个函数中保持不变。
        if !immutable(name) {
            continue;
        }
        let input = || Box::new(Term::Input(name));
        let decrement = |input| Term::Sub(input, Box::new(Term::Int(1)));
        let progress = match rank {
            Rank::List => Term::Tail(input()),
            _ => decrement(input()),
        };
        let narrowed = matches!(params[index].1, Ty::I64)
            .then(|| Term::Narrow(Box::new(decrement(Box::new(Term::Widen(input()))))));
        if !calls.iter().all(|(call, args)| {
            forward.dominators(cfg.pcs[*call]).is_some_and(|mut chain| chain.any(|node| node == cfg.pcs[pc]))
                && args
                    .get(index)
                    .and_then(|arg| slice.exp(*call, arg, &[]))
                    .is_some_and(|arg| arg == progress || narrowed.as_ref() == Some(&arg))
        }) {
            continue;
        }
        let mut pending: Vec<_> = cfg
            .successors(pc)
            .filter_map(|(point, edge)| (edge == EdgeKind::Jump(base_when)).then_some(point))
            .collect();
        let mut seen = HashSet::new();
        let mut reaches_call = false;
        while let Some(point) = pending.pop() {
            let RegionPoint::Instruction(next) = point else { continue };
            if calls.iter().any(|(call, _)| *call == next) {
                reaches_call = true;
                break;
            }
            if seen.insert(next) {
                pending.extend(cfg.successors(next).map(|(point, _)| point));
            }
        }
        if !reaches_call {
            return Some(RecursiveControl::Decreasing(index));
        }
    }
    enum_dispatch()
}

impl<B: BV> FunctionRegions<B> {
    pub(crate) fn loop_controls(&self, context: Option<(Name, &crate::ir::SharedState<B>)>) -> Arc<[Site]> {
        let analysis = self.analysis();
        analysis.loop_controls.get_or_init(|| self.find_loop_controls(analysis, context)).clone()
    }

    fn control_region(&self, start: usize, join: RegionPoint) -> Option<Arc<Region>> {
        let cfg = &self.analysis().cfg;
        let mut nodes = BTreeSet::new();
        let mut pending = vec![RegionPoint::Instruction(start)];
        while let Some(point) = pending.pop() {
            if point == join {
                continue;
            }
            let RegionPoint::Instruction(pc) = point else { return None };
            if matches!(self.instrs[pc], Instr::End) && join == RegionPoint::FunctionExit {
                continue;
            }
            if nodes.insert(pc) {
                pending.extend(cfg.successors(pc).map(|(point, _)| point));
            }
        }
        Some(Arc::new(self.build_region(start, join, nodes, true)))
    }

    fn slot_type(&self, slot: Name) -> Option<Ty<Name>> {
        self.instrs.iter().find_map(|instr| match instr {
            Instr::Decl(name, ty, _) | Instr::Init(name, ty, _, _) if *name == slot => Some(ty.clone()),
            _ => None,
        })
    }

    fn find_loop_controls(
        &self,
        analysis: &FunctionAnalysis,
        context: Option<(Name, &crate::ir::SharedState<B>)>,
    ) -> Arc<[Site]> {
        let cfg = &analysis.full_cfg;
        let mut loops: Vec<_> = cfg.natural_loops().collect();
        if loops.is_empty() {
            return Arc::from([]);
        }
        loops.sort_by_key(|(head, members, _)| (members.len(), *head));
        let forward = simple_fast(&cfg.graph, cfg.pcs[0]);
        let primitives = Primitives::new();
        // Sail 的解构和依值类型检查可在循环内留下原样返回实参的函数。
        let identities = self
            .instrs
            .iter()
            .filter_map(|instr| {
                let Instr::Call(_, false, function, args, _) = instr else { return None };
                let (params, _, body) = context?.1.functions.get(function)?;
                match (params.as_slice(), *body, args.as_slice()) {
                    ([(parameter, _)], [Instr::Copy(Loc::Id(RETURN), Exp::Id(result), _), Instr::End], [_])
                        if parameter == result =>
                    {
                        Some(*function)
                    }
                    _ => None,
                }
            })
            .collect();
        let mut sites = Vec::new();
        let mut positioned_banks = HashMap::new();
        for (head, members, mut latches) in loops {
            latches.sort_unstable();
            latches.dedup();
            let writes = members.iter().filter_map(|pc| destination(&self.instrs[*pc]).map(|(name, _)| name)).collect();
            let mut slice = Slice {
                ir: &self.instrs,
                cfg,
                primitives: &primitives,
                recursion: false,
                segment_arithmetic: None,
                identities: &identities,
                capture_entry: false,
                head,
                members: &members,
                writes,
                address_taken: &analysis.address_taken,
                values: HashMap::new(),
                visiting: HashSet::new(),
            };
            let join = {
                let mut next = analysis.cfg.immediate_postdominator(head);
                while let Ok(RegionPoint::Instruction(pc)) = next {
                    if !members.contains(&pc) {
                        break;
                    }
                    next = analysis.cfg.immediate_postdominator(pc);
                }
                next
            };
            let Ok(join) = join else { continue };
            let mut register_counters = HashMap::new();
            if let Some((function, shared)) = context {
                let selectors = self.register_index_slots(function, shared, &slice);
                if !selectors.is_empty() {
                    if let (Some(region), Some((comparison, info))) = (
                        self.control_region(head, join),
                        members.iter().find_map(|&pc| match self.instrs[pc] {
                            Instr::Jump(_, _, info) => Some((pc, info)),
                            _ => None,
                        }),
                    ) {
                        for (slot, ty, registers) in selectors {
                            if slice.writes.contains(&slot) {
                                register_counters.insert(slot, registers);
                                continue;
                            }
                            sites.push(Site {
                                normal_exit: None,
                                head,
                                comparison,
                                latches: latches.clone(),
                                source: Source::RegisterIndex { pc: head, slot, registers },
                                info,
                                join,
                                entry_pure: false,
                                order_fields: None,
                                region: Some(region.clone()),
                                ty: Some(ty),
                                reported: Default::default(),
                                order_supported: OnceLock::new(),
                                shared_prefix: OnceLock::new(),
                                segment_widths: OnceLock::new(),
                            });
                        }
                    }
                }
            }
            let entry_pure = (0..head).all(|pc| match &self.instrs[pc] {
                Instr::Decl(..) | Instr::Init(..) | Instr::Copy(Loc::Id(_), ..) => true,
                Instr::PrimopUnary(Loc::Id(_), f, ..) => primop::unary_effect(*f) == Some(primop::Effect::Pure),
                Instr::PrimopBinary(Loc::Id(_), f, ..) => primop::binary_effect(*f) == Some(primop::Effect::Pure),
                _ => false,
            });
            for &comparison in &members {
                let Instr::Jump(cond, _, info) = &self.instrs[comparison] else { continue };
                if !latches.iter().all(|latch| {
                    forward.dominators(cfg.pcs[*latch]).is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[comparison]))
                }) {
                    continue;
                }
                let mut continuing = cfg
                    .successors(comparison)
                    .filter(|(point, _)| reaches_latch(&slice, *point, &latches, &BTreeSet::new()));
                let Some(_) = continuing.next() else { continue };
                if continuing.next().is_some() {
                    continue;
                }
                let comparison_terms = |slice: &mut Slice<'_, B>| match slice.exp(comparison, cond, &[])? {
                    Term::Comparison(a, b) => Some((a, b)),
                    Term::Not(inner) => match *inner {
                        Term::Comparison(a, b) => Some((a, b)),
                        _ => None,
                    },
                    _ => None,
                };
                let legacy = comparison_terms(&mut slice).and_then(|(a, b)| {
                    source_for(&mut slice, &a, &b, &latches).or_else(|| source_for(&mut slice, &b, &a, &latches))
                });
                let source = if legacy
                    .as_ref()
                    .is_none_or(|(source, _)| matches!(source, Source::Parameter(_)) && !entry_pure)
                {
                    let mut entry = Slice {
                        capture_entry: true,
                        values: HashMap::new(),
                        visiting: HashSet::new(),
                        writes: slice.writes.clone(),
                        ..slice
                    };
                    comparison_terms(&mut entry)
                        .and_then(|(a, b)| entry_sources(&mut entry, &a, &b, &latches))
                        .and_then(|names| {
                            let slots = names
                                .into_iter()
                                .map(|name| {
                                    let ty = self.slot_type(name).or_else(|| {
                                        let (function, shared) = context?;
                                        let (parameters, _, _) = shared.functions.get(&function)?;
                                        parameters.iter().find(|(p, _)| *p == name).map(|(_, ty)| (*ty).clone())
                                    })?;
                                    Some((name, ty))
                                })
                                .collect::<Option<Vec<_>>>()?;
                            // 若循环下标选择寄存器，保留各个起点，使内层写回可沿用具体槽号。
                            let iterations = entry_iterations(&entry, comparison, &latches, &slots).map(|mut shape| {
                                if let Some(&count) = register_counters.get(&shape.index) {
                                    positioned_banks.insert(head, count);
                                    shape.indexed = true;
                                }
                                shape
                            });
                            Some((Source::Entry { pc: head, slots: slots.into(), iterations }, None))
                        })
                        .or(legacy)
                } else {
                    legacy
                };
                if let Some((source, order_fields)) = source {
                    let (region, ty) = match &source {
                        Source::Parameter(_) => (None, None),
                        Source::Order { pc, slot, .. } | Source::CallResult { pc, slot, .. } => {
                            if (members.contains(pc) && (*pc != head || matches!(source, Source::Order { .. })))
                                || !forward
                                    .dominators(cfg.pcs[head])
                                    .is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[*pc]))
                            {
                                continue;
                            }
                            if analysis.address_taken.contains(slot) {
                                continue;
                            }
                            if matches!(source, Source::CallResult { .. })
                                && !forward
                                    .dominators(cfg.pcs[*pc])
                                    .is_some_and(|mut chain| chain.any(|n| n == cfg.pcs[*pc - 1]))
                            {
                                // 若入口就是循环头，回边由拆片覆盖，首个来边仍必须来自生产者。
                                if *pc != head || cfg.predecessors(head).filter(|p| !members.contains(p)).ne([*pc - 1])
                                {
                                    continue;
                                }
                            }
                            (self.control_region(*pc, join), self.slot_type(*slot))
                        }
                        Source::Local { pc, slot } => (self.control_region(*pc, join), self.slot_type(*slot)),
                        Source::RegisterIndex { .. } => unreachable!("寄存器下标已在循环入口处理"),
                        Source::Entry { pc, .. } => (self.control_region(*pc, join), None),
                    };
                    // repeat 可先设置完成标志，再在回边前检查它。各回边必须指向同一个正常出口。
                    let mut exits = latches.iter().map(|&latch| {
                        let test = match self.instrs[latch] {
                            Instr::Jump(..) => latch,
                            Instr::Goto(_) => {
                                let mut preds = cfg.predecessors(latch);
                                let test = preds.next()?;
                                (preds.next().is_none() && matches!(self.instrs[test], Instr::Jump(..)))
                                    .then_some(test)?
                            }
                            _ => return None,
                        };
                        cfg.successors(test).find_map(|(point, _)| match point {
                            RegionPoint::Instruction(pc) if !members.contains(&pc) => Some(pc),
                            _ => None,
                        })
                    });
                    let normal_exit = exits.next().flatten().filter(|first| exits.all(|exit| exit == Some(*first)));
                    sites.push(Site {
                        normal_exit,
                        head,
                        comparison,
                        latches: latches.clone(),
                        source,
                        info: *info,
                        join,
                        entry_pure,
                        order_fields,
                        region,
                        ty,
                        reported: Default::default(),
                        order_supported: OnceLock::new(),
                        shared_prefix: OnceLock::new(),
                        segment_widths: OnceLock::new(),
                    });
                    break;
                }
            }
        }
        // 位置已按入口分片时，位宽恰好覆盖整组的基址交给既有的符号寄存器读写。
        // 原始 R/W 仍检查索引、记录事件并处理不相容的寄存器值。
        sites.retain(|site| {
            !matches!((&site.source, &site.ty),
            (Source::RegisterIndex { registers, .. }, Some(Ty::Bits(width)))
            if positioned_banks.get(&site.head) == Some(registers) && 1usize.checked_shl(*width) == Some(*registers))
        });
        sites.into()
    }
}

/// 纯辅助函数在一个固定或二选一的顺序下，返回同一实参的首项、末项和单位步长。
pub(crate) fn proves_order<B: BV>(
    body: &[Instr<Name, B>],
    parameter: Name,
    fields: [Name; 3],
    registers: &HashMap<Name, Ty<Name>>,
) -> bool {
    let locals: HashSet<_> = body
        .iter()
        .filter_map(|instr| match instr {
            Instr::Decl(name, ..) | Instr::Init(name, ..) => Some(*name),
            _ => None,
        })
        .chain([parameter, RETURN])
        .collect();
    let mut choice = None;
    for (pc, instr) in body.iter().enumerate() {
        let (args, loc, _) = instruction_operands(instr);
        if loc.is_some_and(|loc| projection(loc).is_none_or(|(name, _)| !locals.contains(&name))) {
            return false;
        }
        let mut reads = HashSet::new();
        for arg in args {
            arg.collect_ids(&mut reads);
        }
        if reads.iter().any(|name| registers.contains_key(name)) {
            return false;
        }
        match instr {
            Instr::Decl(..) | Instr::Init(..) | Instr::Copy(..) | Instr::End => (),
            Instr::Goto(target) if *target > pc => (),
            Instr::Jump(Exp::Id(_), target, _) if *target > pc && choice.is_none() => choice = Some((pc, *target)),
            Instr::PrimopUnary(_, f, ..) if primop::unary_effect(*f) == Some(primop::Effect::Pure) => (),
            Instr::PrimopBinary(_, f, ..) if primop::binary_effect(*f) == Some(primop::Effect::Pure) => (),
            _ => return false,
        }
    }
    let primitives = Primitives::new();
    let endpoint = Term::Sub(Box::new(Term::Input(parameter)), Box::new(Term::Int(1)));
    let prove = |ir: &[Instr<Name, B>]| {
        let mut cfg = RegionCfg::new(ir, RegionOptions::default());
        let reachable = cfg.reachable_instructions();
        cfg.graph.retain_edges(|graph, edge| {
            let (source, _) = graph.edge_endpoints(edge).unwrap();
            matches!(graph[source], RegionPoint::Instruction(pc) if reachable.contains(&pc))
        });
        let mut ends = reachable.into_iter().filter(|pc| matches!(ir[*pc], Instr::End)).peekable();
        if ends.peek().is_none() {
            return false;
        }
        // 保持每条返回边的三项关联，避免把两个方向的字段分别取并。
        let mut slice = Slice {
            ir,
            cfg: &cfg,
            primitives: &primitives,
            recursion: false,
            segment_arithmetic: None,
            identities: &HashSet::new(),
            capture_entry: false,
            head: 0,
            members: &BTreeSet::new(),
            writes: HashSet::new(),
            address_taken: &HashSet::new(),
            values: HashMap::new(),
            visiting: HashSet::new(),
        };
        ends.all(|end| match fields.map(|field| slice.variable(end, RETURN, &[field])) {
            [Some(Term::Int(0)), Some(last), Some(Term::Int(1))] => last == endpoint,
            [Some(first), Some(Term::Int(0)), Some(Term::Int(-1))] => first == endpoint,
            _ => false,
        })
    };
    if let Some((pc, target)) = choice {
        let mut branch = body.to_vec();
        branch[pc] = Instr::Goto(target);
        if !prove(&branch) {
            return false;
        }
        branch[pc] = Instr::Goto(pc + 1);
        prove(&branch)
    } else {
        prove(body)
    }
}

#[cfg(test)]
#[path = "loop_control_tests.rs"]
mod tests;
