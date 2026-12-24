//! 结构检查只核对快照的可重建性，不复核当前 IR 语义。
use super::{event::*, expr::*, value::*, *};
use crate::{
    bitvector::BV,
    ir::Name,
    smt::{smtlib, Sym},
};
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
};

#[derive(Clone, Copy)]
enum EventLimit {
    Prefix(usize),
    Tail(usize),
    Complete,
}

struct LegacySorts<'a, B> {
    segments: &'a [LinkedSegment<B>],
    position: Option<(u64, EventLimit)>,
}

impl<B> LegacySorts<'_, B> {
    /// 只有原型缓存含内部值时才推导排序，按当前事件可见的父链和共享前缀重放声明。
    fn check(&self, data: u32, len: u32, cap: u32) {
        let (current, limit) = self.position.expect("缓存 SymBits 缺少声明");
        let chain = std::iter::successors(Some(current), |&id| self.segments[id as usize].parent).collect::<Vec<_>>();
        let mut constants = HashMap::new();
        let mut functions = HashMap::new();
        for id in chain.into_iter().rev() {
            let segment = &self.segments[id as usize];
            let prefix = match &segment.head_prefix {
                None => &[],
                Some(HeadPrefix::Define(events)) => events.as_slice(),
                Some(HeadPrefix::Reference(owner)) => match &self.segments[*owner as usize].head_prefix {
                    Some(HeadPrefix::Define(events)) => events.as_slice(),
                    _ => panic!("缓存共享前缀不存在"),
                },
            };
            let (prefix, tail) = match if id == current { limit } else { EventLimit::Complete } {
                EventLimit::Prefix(count) => (&prefix[..count], &[][..]),
                EventLimit::Tail(count) => (prefix, &segment.events[..count]),
                EventLimit::Complete => (prefix, segment.events.as_slice()),
            };
            for event in prefix.iter().chain(tail) {
                match event {
                    Event::Smt(Def::DeclareConst(symbol, ty), _, _) => {
                        constants.insert(Sym::from_u32(*symbol), ty.clone().into());
                    }
                    Event::Smt(Def::DeclareFun(symbol, args, result), _, _) => {
                        let args = args.iter().cloned().map(Into::into).collect();
                        functions.insert(Sym::from_u32(*symbol), (args, result.clone().into()));
                    }
                    Event::Smt(Def::DefineConst(symbol, exp), _, _) => {
                        let exp: smtlib::Exp<Sym> = exp.into();
                        let ty = exp.infer(&constants, &functions).expect("缓存无法推导 SMT 常量排序");
                        constants.insert(Sym::from_u32(*symbol), ty);
                    }
                    _ => (),
                }
            }
        }
        assert_eq!(constants.get(&Sym::from_u32(data)), Some(&smtlib::Ty::BitVec(cap)), "SymBits 数据位宽必须等于容量");
        assert_eq!(constants.get(&Sym::from_u32(len)), Some(&smtlib::Ty::BitVec(128)), "SymBits 长度必须为 128 位");
    }
}

struct Validator<'a, B> {
    names: &'a NameEnvironment,
    constants: HashSet<u32>,
    functions: HashSet<u32>,
    max_used: Option<u32>,
    declarations: Vec<Declaration>,
    legacy_sorts: Option<LegacySorts<'a, B>>,
}

#[derive(Clone, Copy)]
enum Declaration {
    Constant(u32),
    Function(u32),
}
impl<B: BV> Validator<'_, B> {
    fn used(&mut self, symbol: u32) {
        self.max_used = Some(self.max_used.map_or(symbol, |m| m.max(symbol)));
    }
    fn constant(&mut self, symbol: u32) {
        assert!(self.constants.contains(&symbol), "缓存引用未声明的常量 v{symbol}");
        self.used(symbol);
    }
    fn function(&mut self, symbol: u32) {
        assert!(self.functions.contains(&symbol), "缓存引用未声明的函数 v{symbol}");
        self.used(symbol);
    }
    fn name(&self, name: Name) {
        assert!((name.as_u32() as usize) < self.names.symbols.len(), "缓存名字编号越界：{name}");
    }
    fn member(&self, member: &Member) {
        let (_, members) = self.names.enums.iter().find(|(n, _)| *n == member.enum_id).expect("缓存枚举类型缺失");
        assert!(member.member < members.len() as u64, "缓存枚举成员越界");
    }
    fn ty(&self, ty: &Ty) {
        match ty {
            Ty::Enum(n) => {
                assert!(self.names.enums.iter().any(|(name, _)| name == n), "缓存枚举类型缺失");
            }
            Ty::Array(a, b) => {
                self.ty(a);
                self.ty(b);
            }
            _ => (),
        }
    }
    fn exp(&mut self, exp: &Exp) {
        for node in exp.subexpressions() {
            match node {
                Exp::Var(symbol) => self.constant(*symbol),
                Exp::Enum(member) => self.member(member),
                Exp::App(function, _) => self.function(*function),
                _ => (),
            }
        }
    }

    fn assumeexp(&mut self, exp: &AssumeExp) {
        for node in exp.subexpressions() {
            match node {
                AssumeExp::Enum(member) => self.member(member),
                AssumeExp::App(function, _) => self.function(*function),
                _ => (),
            }
        }
    }

    fn reject_sym_bits(&mut self, data: u32, len: u32, cap: u32) -> ! {
        assert!(cap > 0, "符号长度位向量的容量必须为正");
        self.constant(data);
        self.constant(len);
        if let Some(sorts) = &self.legacy_sorts {
            sorts.check(data, len, cap);
        }
        panic!("版本 7 路径缓存不能包含 SymBits");
    }

    fn value(&mut self, value: &Val<B>) {
        match value {
            Val::Guarded(guard, values) => {
                self.constant(*guard);
                self.value(&values.0);
                self.value(&values.1);
            }
            Val::SymBits { data, len, cap } => self.reject_sym_bits(*data, *len, *cap),
            Val::StringConcat(parts) => {
                self.value(&parts.0);
                self.value(&parts.1);
            }
            Val::FormattedString(_, s, _, len) => {
                self.constant(*s);
                if let Some(len) = len {
                    self.constant(*len);
                }
            }
            Val::Symbolic(s) => self.constant(*s),
            Val::MixedBits(parts) => {
                for p in parts {
                    match p {
                        BitsSegment::Symbolic(s) => self.constant(*s),
                        BitsSegment::Concrete(b) => assert!(b.len() <= B::MAX_WIDTH, "缓存位串长度越界"),
                    }
                }
            }
            Val::Bits(b) => assert!(b.len() <= B::MAX_WIDTH, "缓存位串长度越界"),
            Val::Enum(m) => self.member(m),
            Val::Vector(v) | Val::List(v) => {
                for item in v {
                    self.value(item);
                }
            }
            Val::Struct(fields) => {
                let mut seen = HashSet::new();
                for (n, v) in fields {
                    assert!(seen.insert(*n), "缓存结构体字段重复");
                    self.name(*n);
                    self.value(v);
                }
            }
            Val::Ctor(n, v) => {
                self.name(*n);
                self.value(v);
            }
            Val::SymbolicCtor(s, fields) => {
                self.constant(*s);
                let mut seen = HashSet::new();
                for (n, v) in fields {
                    assert!(seen.insert(*n), "缓存构造子重复");
                    self.name(*n);
                    self.value(v);
                }
            }
            Val::Ref(n) => self.name(*n),
            Val::I64(_) | Val::I128(_) | Val::Bool(_) | Val::String(_) | Val::Unit | Val::Poison => (),
        }
    }
    fn event(&mut self, event: &Event<B>) {
        match event {
            Event::Smt(def, attrs, _) => {
                assert_eq!(attrs.bits & !3, 0, "缓存定义属性包含未知位");
                match def {
                    Def::DeclareConst(s, t) => {
                        self.ty(t);
                        assert!(!self.functions.contains(s) && self.constants.insert(*s), "缓存符号重复定义");
                        self.declarations.push(Declaration::Constant(*s));
                        self.used(*s);
                    }
                    Def::DeclareFun(s, args, result) => {
                        for ty in args {
                            self.ty(ty);
                        }
                        self.ty(result);
                        assert!(!self.constants.contains(s) && self.functions.insert(*s), "缓存函数重复声明");
                        self.declarations.push(Declaration::Function(*s));
                        self.used(*s);
                    }
                    Def::DefineConst(s, e) => {
                        self.exp(e);
                        assert!(!self.functions.contains(s) && self.constants.insert(*s), "缓存符号重复定义");
                        self.declarations.push(Declaration::Constant(*s));
                        self.used(*s);
                    }
                    Def::DefineEnum(n, size) => {
                        let (_, members) =
                            self.names.enums.iter().find(|(name, _)| name == n).expect("缓存枚举类型缺失");
                        assert_eq!(*size, members.len() as u64, "缓存 DefineEnum 大小不一致");
                    }
                    Def::Assert(e) => self.exp(e),
                }
            }
            Event::Fork(_, s, _, _) => self.constant(*s),
            Event::Function { name, .. } => self.name(*name),
            Event::Abstract { name, args, return_value, .. }
            | Event::AssumeFun { name, args, return_value }
            | Event::UseFunAssumption { name, args, return_value } => {
                self.name(*name);
                for v in args {
                    self.value(v);
                }
                self.value(return_value);
            }
            Event::ReadReg(n, accessors, v) | Event::WriteReg(n, accessors, v) | Event::AssumeReg(n, accessors, v) => {
                self.name(*n);
                for a in accessors {
                    let crate::smt::Accessor::Field(n) = a;
                    self.name(*n);
                }
                self.value(v);
            }
            Event::ReadMem { value, read_kind, address, tag_value, .. } => {
                self.value(value);
                self.value(read_kind);
                self.value(address);
                if let Some(v) = tag_value {
                    self.value(v);
                }
            }
            Event::WriteMem { value, write_kind, address, data, tag_value, .. } => {
                self.constant(*value);
                self.value(write_kind);
                self.value(address);
                self.value(data);
                if let Some(v) = tag_value {
                    self.value(v);
                }
            }
            Event::MarkReg { regs, .. } => {
                for n in regs {
                    self.name(*n);
                }
            }
            Event::AddressAnnounce { address } | Event::Branch { address } | Event::Instr(address) => {
                self.value(address)
            }
            Event::Assume(e) => self.assumeexp(e),
            Event::Merge(_, index, _) => {
                usize::try_from(*index).expect("缓存索引越界");
            }
            Event::Cycle => (),
        }
    }
}

struct Scope {
    parent: Option<usize>,
    depth: usize,
    declarations: Range<usize>,
    max_used: Option<u32>,
}

struct SegmentState {
    scope: usize,
    depth: u64,
    parent: Option<u64>,
    prefix: Option<(usize, u64)>,
}

/// 段事件只检查一次。切换父链时只更新声明集合，复用共有祖先及共享前缀的校验状态。
pub struct PathValidator<'a, B> {
    state: Validator<'a, B>,
    segments: Vec<SegmentState>,
    scopes: Vec<Scope>,
    active: Vec<usize>,
    pending: Vec<usize>,
    signatures: HashSet<u64>,
    pre_state: &'a [(Name, Val<B>)],
    model_bindings: &'a [(String, u32)],
}

impl<'a, B: BV> PathValidator<'a, B> {
    pub fn new(
        names: &'a NameEnvironment,
        pre_state: &'a [(Name, Val<B>)],
        model_bindings: &'a [(String, u32)],
    ) -> Self {
        let mut keys = HashSet::new();
        for (key, _) in model_bindings {
            assert!(keys.insert(key), "缓存模型绑定键重复");
        }
        Self {
            state: Validator {
                names,
                constants: HashSet::new(),
                functions: HashSet::new(),
                max_used: None,
                declarations: Vec::new(),
                legacy_sorts: None,
            },
            segments: Vec::new(),
            scopes: Vec::new(),
            active: Vec::new(),
            pending: Vec::new(),
            signatures: HashSet::new(),
            pre_state,
            model_bindings,
        }
    }

    pub fn validate_read(
        names: &'a NameEnvironment,
        pre_state: &'a [(Name, Val<B>)],
        model_bindings: &'a [(String, u32)],
        segments: &'a [LinkedSegment<B>],
        paths: &[CachedPath<B>],
    ) {
        let mut validator = Self::new(names, pre_state, model_bindings);
        validator.state.legacy_sorts = Some(LegacySorts { segments, position: None });
        for segment in segments {
            validator.segment(segment);
        }
        for path in paths {
            validator.path(path);
        }
        // 空缓存可以保留符号前态，此时没有任何路径为原型值提供声明作用域。
        if paths.is_empty() {
            validator.select_scope(None);
            for (_, symbol) in model_bindings {
                validator.state.constant(*symbol);
            }
            for (_, value) in pre_state {
                if let Some((data, len, cap)) = value.legacy_sym_bits() {
                    validator.state.reject_sym_bits(data, len, cap);
                }
            }
        }
    }

    fn select_scope(&mut self, mut target: Option<usize>) {
        while let Some(id) = target {
            let scope = &self.scopes[id];
            if self.active.get(scope.depth) == Some(&id) {
                break;
            }
            self.pending.push(id);
            target = scope.parent;
        }
        while self.active.last().copied() != target {
            let id = self.active.pop().unwrap();
            for decl in &self.state.declarations[self.scopes[id].declarations.clone()] {
                match *decl {
                    Declaration::Constant(symbol) => assert!(self.state.constants.remove(&symbol)),
                    Declaration::Function(symbol) => assert!(self.state.functions.remove(&symbol)),
                }
            }
        }
        while let Some(id) = self.pending.pop() {
            for decl in &self.state.declarations[self.scopes[id].declarations.clone()] {
                match *decl {
                    Declaration::Constant(symbol) => assert!(self.state.constants.insert(symbol)),
                    Declaration::Function(symbol) => assert!(self.state.functions.insert(symbol)),
                }
            }
            self.active.push(id);
        }
        self.state.max_used = self.active.last().and_then(|id| self.scopes[*id].max_used);
    }

    fn add_scope(
        &mut self,
        parent: Option<usize>,
        segment: u64,
        prefix: bool,
        events: &[Event<B>],
        guards: &[(u64, Exp)],
    ) -> usize {
        self.select_scope(parent);
        let start = self.state.declarations.len();
        let mut guards = guards.iter().peekable();
        for (index, event) in events.iter().enumerate() {
            if let Some(sorts) = &mut self.state.legacy_sorts {
                let limit = if prefix { EventLimit::Prefix(index) } else { EventLimit::Tail(index) };
                sorts.position = Some((segment, limit));
            }
            self.state.event(event);
            if guards.peek().is_some_and(|(position, _)| *position == index as u64) {
                assert!(
                    !matches!(event, Event::Smt(..) | Event::Fork(..) | Event::Merge(..)),
                    "缓存控制事件不得带事件守卫"
                );
                self.state.exp(&guards.next().unwrap().1);
            }
        }
        assert!(guards.next().is_none(), "缓存事件守卫索引越界、重复或未排序");
        let id = self.scopes.len();
        self.scopes.push(Scope {
            parent,
            depth: self.active.len(),
            declarations: start..self.state.declarations.len(),
            max_used: self.state.max_used,
        });
        self.active.push(id);
        id
    }

    pub fn segment(&mut self, segment: &LinkedSegment<B>) {
        assert_eq!(segment.id, self.segments.len() as u64, "缓存段编号不连续");
        let parent = segment.parent.map(|id| {
            assert!(id < segment.id, "缓存父段不存在或父链成环：{}", segment.id);
            &self.segments[id as usize]
        });
        let depth = parent.map_or(0, |parent| parent.depth);
        assert_eq!(segment.checkpoints, depth, "缓存空段或检查点计数不一致");
        let parent_scope = parent.map(|parent| parent.scope);
        if !matches!(segment.head_prefix, Some(HeadPrefix::Define(_))) {
            assert!(segment.guards.prefix.is_empty(), "缓存共享前缀的守卫必须随前缀定义保存");
        }
        let (scope, prefix_len, definition) = match &segment.head_prefix {
            Some(HeadPrefix::Define(events)) => {
                let scope = self.add_scope(parent_scope, segment.id, true, events, &segment.guards.prefix);
                (Some(scope), events.len() as u64, Some((scope, events.len() as u64)))
            }
            Some(HeadPrefix::Reference(id)) => {
                assert!(*id < segment.id, "缓存共享前缀必须引用更早的段");
                let owner = &self.segments[*id as usize];
                assert_eq!(owner.parent, segment.parent, "缓存共享前缀的父段不同");
                let (scope, len) = owner.prefix.expect("缓存共享前缀不存在");
                (Some(scope), len, None)
            }
            None => (parent_scope, 0, None),
        };
        assert_eq!(segment.event_count, prefix_len + segment.events.len() as u64, "缓存段事件数不一致");
        let scope = self.add_scope(scope, segment.id, false, &segment.events, &segment.guards.local);
        self.segments.push(SegmentState { scope, depth: depth + 1, parent: segment.parent, prefix: definition });
    }

    pub fn path(&mut self, path: &CachedPath<B>) {
        assert!(self.signatures.insert(path.signature), "缓存路径签名重复");
        for (start, end) in &path.pure_definitions {
            assert!(start < end && *end < path.checkpoint.next_var, "缓存纯计算定义区间无效");
        }
        let leaf = path.checkpoint.leaf.map(|id| {
            let index = usize::try_from(id).expect("缓存叶段编号越界");
            self.segments.get(index).expect("缓存叶段不存在")
        });
        assert_eq!(path.checkpoint.num, leaf.map_or(0, |leaf| leaf.depth), "缓存检查点段数不一致");
        self.select_scope(leaf.map(|leaf| leaf.scope));
        let validator = &mut self.state;
        if let Some(sorts) = &mut validator.legacy_sorts {
            sorts.position = path.checkpoint.leaf.map(|id| (id, EventLimit::Complete));
        }
        for value in path.path.pre.values().chain(path.path.post.values()).chain(std::iter::once(&path.path.result)) {
            validator.value(value);
        }
        for event in &path.path.memory {
            assert!(matches!(event, Event::ReadMem { .. } | Event::WriteMem { .. }), "缓存路径包含非访存事件");
            validator.event(event);
        }
        let mut indices = HashSet::new();
        for (i, g) in &path.path.memory_guards {
            assert!(indices.insert(*i), "缓存访存条件索引重复");
            assert!(*i < path.path.memory.len() as u64, "缓存访存条件索引越界");
            validator.exp(g);
        }
        for (name, guard) in &path.path.register_write_guards {
            assert!(path.path.post.contains_key(name), "缓存寄存器写回条件缺少对应后态");
            validator.exp(guard);
        }
        let record_index: HashMap<u64, usize> =
            path.records.iter().enumerate().map(|(idx, record)| (record.record_id, idx)).collect();
        assert_eq!(record_index.len(), path.records.len(), "缓存记录编号重复");
        // 0 表示未访问，1 表示在当前链中，2 表示父链完整且无环。
        let mut state = vec![0u8; path.records.len()];
        let mut chain = Vec::new();
        for (start_idx, record) in path.records.iter().enumerate() {
            validator.name(record.function);
            validator.constant(record.condition);
            if state[start_idx] == 0 {
                let mut idx = start_idx;
                loop {
                    state[idx] = 1;
                    chain.push(idx);
                    let Some(parent_id) = path.records[idx].parent_record else { break };
                    let &parent_idx = record_index.get(&parent_id).expect("缓存父记录不存在");
                    match state[parent_idx] {
                        0 => idx = parent_idx,
                        1 => panic!("缓存父记录成环"),
                        2 => break,
                        _ => unreachable!(),
                    }
                }
                for idx in chain.drain(..) {
                    state[idx] = 2;
                }
            }
            assert_eq!(
                record.parent_record.is_none(),
                matches!(record.arm, Arm::Root | Arm::ProjectedRoot),
                "缓存记录臂与父记录不一致"
            );
            for s in record.value_symbols.iter().chain(&record.input_symbols) {
                validator.constant(*s);
            }
            for read in &record.single_arm_reads {
                validator.name(read.register);
                for accessor in &read.accessor {
                    let crate::smt::Accessor::Field(name) = accessor;
                    validator.name(*name);
                }
                validator.value(&read.value);
                validator.exp(&read.guard);
            }
            for (i, g, e) in &record.memory_reads {
                assert!(*i < path.path.memory.len() as u64, "缓存记录访存索引越界");
                assert!(matches!(e, Event::ReadMem { .. } | Event::WriteMem { .. }), "缓存记录不是访存事件");
                validator.exp(g);
                validator.event(e);
            }
        }
        let mut pre_names = HashSet::new();
        for (n, v) in self.pre_state {
            assert!(pre_names.insert(*n), "缓存前态名字重复");
            validator.name(*n);
            validator.value(v);
        }
        for (_, symbol) in self.model_bindings {
            validator.constant(*symbol);
        }
        if let Some(max) = validator.max_used {
            assert!(path.checkpoint.next_var > max, "缓存 next_var 未超过已用 Sym：{max}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bitvector::b64::B64, source_loc::SourceLoc};

    fn 校验父记录(parents: impl IntoIterator<Item = (u64, Option<u64>)>) {
        let names = NameEnvironment {
            symbols: vec!["f".into()],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        let segment = LinkedSegment {
            id: 0,
            parent: None,
            checkpoints: 0,
            event_count: 1,
            head_prefix: None,
            guards: Default::default(),
            events: vec![Event::Smt(Def::DeclareConst(0, Ty::Bool), DefAttrs { bits: 0 }, SourceLoc::unknown())],
        };
        let path = CachedPath::<B64> {
            signature: 0,
            checkpoint: CheckpointData { num: 1, next_var: 1, leaf: Some(0) },
            path: PathData {
                terminal: Default::default(),
                pre: Default::default(),
                post: Default::default(),
                result: Val::Unit,
                memory: vec![],
                memory_guards: vec![],
                register_write_guards: Default::default(),
            },
            records: parents
                .into_iter()
                .map(|(record_id, parent_record)| Record {
                    record_id,
                    parent_record,
                    arm: if parent_record.is_some() { Arm::Then } else { Arm::Root },
                    function: Name::from_u32(0),
                    branch_pc: 0,
                    join: RegionPoint::FunctionExit,
                    condition: 0,
                    source_loc: SourceLoc::unknown(),
                    depth: 0,
                    dead: false,
                    value_symbols: vec![],
                    input_symbols: vec![],
                    single_arm_reads: vec![],
                    memory_reads: vec![],
                })
                .collect(),
            facts: Facts { proof_version: Some(2), guard_unique: true, post_unique: true, simple_pre: true },
            pure_definitions: vec![],
        };
        PathValidator::validate_read(&names, &[], &[], &[segment], &[path]);
    }

    #[test]
    fn 父记录深链通过校验() {
        校验父记录((0_u64..20_000).rev().map(|id| (id, id.checked_sub(1))));
    }

    #[test]
    fn 父记录分叉共享已校验祖先() {
        let branches = [(1_010, Some(1_000)), (1_020, Some(1_000))];
        let ancestors = (0_u64..=100).map(|id| (id * 10, id.checked_sub(1).map(|parent| parent * 10)));
        校验父记录(branches.into_iter().chain(ancestors));
    }

    #[test]
    #[should_panic(expected = "缓存父记录成环")]
    fn 父记录自环() {
        校验父记录([(10, Some(10))]);
    }

    #[test]
    #[should_panic(expected = "缓存父记录成环")]
    fn 父记录带尾巴的三节点环() {
        校验父记录([(10, Some(20)), (20, Some(30)), (30, Some(40)), (40, Some(20))]);
    }

    #[test]
    #[should_panic(expected = "缓存父记录不存在")]
    fn 父记录缺失() {
        校验父记录([(10, Some(20)), (20, Some(30))]);
    }

    #[test]
    #[should_panic(expected = "缓存引用未声明的常量 v19")]
    fn 零路径仍拒绝未声明的模型绑定() {
        let names = NameEnvironment {
            symbols: vec![],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        PathValidator::<B64>::validate_read(&names, &[], &[("devices.timer.limit".into(), 19)], &[], &[]);
    }

    #[test]
    fn rec94_validate_exp() {
        let names = NameEnvironment {
            symbols: vec![],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        let mut validator = PathValidator::<B64>::new(&names, &[], &[]);
        validator.state.constants.insert(7);
        let exp = (0..10_001).fold(Exp::Var(7), |node, _| Exp::Not(Box::new(node)));
        validator.state.exp(&exp);
        assert_eq!(validator.state.max_used, Some(7));
    }

    #[test]
    fn rec94_validate_assume_exp() {
        let names = NameEnvironment {
            symbols: vec![],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        let mut validator = PathValidator::<B64>::new(&names, &[], &[]);
        validator.state.functions.insert(7);
        let exp = (0..10_001).fold(AssumeExp::App(7, vec![]), |node, _| AssumeExp::Not(Box::new(node)));
        validator.state.assumeexp(&exp);
        assert_eq!(validator.state.max_used, Some(7));
    }

    #[test]
    fn legacy_symbolic_length_checks_sorts_defined_in_trace() {
        let names = NameEnvironment {
            symbols: vec!["f".into()],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        let smt = |def| Event::<B64>::Smt(def, DefAttrs { bits: 0 }, SourceLoc::unknown());
        let abstract_event = |cap| Event::Abstract {
            name: Name::from_u32(0),
            primitive: true,
            args: vec![Val::List(vec![Val::SymBits { data: 3, len: 4, cap }])],
            return_value: Val::Unit,
        };
        for (cap, len_width, message) in [
            (9, 128, "数据位宽必须等于容量"),
            (8, 127, "长度必须为 128 位"),
            (8, 128, "版本 7 路径缓存不能包含 SymBits"),
        ] {
            let tail = vec![
                smt(Def::DefineConst(3, Exp::App(1, vec![Exp::Bool(true)]))),
                smt(Def::DefineConst(4, Exp::ZeroExtend(len_width - 64, Box::new(Exp::Var(2))))),
                abstract_event(cap),
            ];
            let segments = [
                LinkedSegment {
                    id: 0,
                    parent: None,
                    checkpoints: 0,
                    event_count: 1,
                    head_prefix: None,
                    guards: Default::default(),
                    events: vec![smt(Def::DeclareFun(1, vec![Ty::Bool], Ty::BitVec(8)))],
                },
                LinkedSegment {
                    id: 1,
                    parent: Some(0),
                    checkpoints: 1,
                    event_count: 2,
                    head_prefix: Some(HeadPrefix::Define(vec![smt(Def::DeclareConst(2, Ty::BitVec(64)))])),
                    guards: Default::default(),
                    events: vec![smt(Def::DeclareConst(3, Ty::BitVec(16)))],
                },
                LinkedSegment {
                    id: 2,
                    parent: Some(0),
                    checkpoints: 1,
                    event_count: 4,
                    head_prefix: Some(HeadPrefix::Reference(1)),
                    guards: Default::default(),
                    events: tail,
                },
            ];
            let error = std::panic::catch_unwind(|| {
                PathValidator::validate_read(&names, &[], &[], &segments, &[]);
            })
            .unwrap_err();
            let text =
                error.downcast_ref::<String>().map(String::as_str).or_else(|| error.downcast_ref::<&str>().copied());
            assert!(text.is_some_and(|text| text.contains(message)), "{text:?}");
        }
    }

    #[test]
    fn shared_prefix_scope_keeps_declarations_out_of_siblings() {
        let names = NameEnvironment {
            symbols: vec![],
            mangled_names: vec![],
            enums: vec![],
            files: vec![],
            untraced_registers: None,
        };
        let mut validator = PathValidator::new(&names, &[], &[]);
        let smt = |def| Event::<B64>::Smt(def, DefAttrs { bits: 0 }, SourceLoc::unknown());
        let declare = |symbol| smt(Def::DeclareConst(symbol, Ty::Bool));
        let require = |symbol| smt(Def::Assert(Exp::Var(symbol)));
        validator.segment(&LinkedSegment {
            id: 0,
            parent: None,
            checkpoints: 0,
            event_count: 1,
            head_prefix: None,
            guards: Default::default(),
            events: vec![declare(0)],
        });
        validator.segment(&LinkedSegment {
            id: 1,
            parent: Some(0),
            checkpoints: 1,
            event_count: 3,
            head_prefix: Some(HeadPrefix::Define(vec![require(0), declare(1)])),
            guards: Default::default(),
            events: vec![declare(2)],
        });
        let sibling = LinkedSegment {
            id: 2,
            parent: Some(0),
            checkpoints: 1,
            event_count: 4,
            head_prefix: Some(HeadPrefix::Reference(1)),
            guards: Default::default(),
            events: vec![require(1), declare(2)],
        };
        validator.segment(&sibling);
        let invalid = LinkedSegment { id: 3, event_count: 3, events: vec![require(2)], ..sibling };
        let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| validator.segment(&invalid))).unwrap_err();
        assert!(error.downcast_ref::<String>().unwrap().contains("引用未声明的常量 v2"));
    }
}
