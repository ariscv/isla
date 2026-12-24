//! 在规范守卫约束下生成输入；复用样本绑定、具体化及枚举器的按位依赖。
use super::*;
use crate::executor::merge_record::{context, guard_order, model_guards, Atoms, Support};
use crate::smt::check_interruptible_query;
use crate::smt::smtlib::{bits64, Def, Ty};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex};
use std::time::Instant;

#[derive(Clone, Default, serde::Serialize)]
pub struct MutationProfile {
    pub total_seconds: f64,
    pub parent_seconds: f64,
    pub query_seconds: f64,
    pub materialize_seconds: f64,
    pub queries: usize,
    pub bucket_rejections: usize,
    pub fixed_buckets: usize,
}
thread_local! {
    static QUERY_PROFILE: RefCell<MutationProfile> = RefCell::new(MutationProfile::default());
}

struct Field {
    name: String,
    expression: Exp<Sym>,
    active: Exp<Sym>,
    deduplicate: bool,
    ty: Ty,
    atoms: Vec<Atoms>,
    mutable: bool,
    projection_index: Option<usize>,
}

/// 同一路径按守卫向量保存具体值投影。字段顺序、类型和活动条件由原检查点与路径重建。
#[derive(Clone, Default)]
pub struct MutationHistory(Arc<Mutex<ProjectionLog>>);

#[derive(Default)]
struct ProjectionLog {
    exhausted_targets: BTreeSet<String>,
    by_target: BTreeMap<String, Vec<Projection>>,
}

type Projection = Box<[(Exp<Sym>, bool)]>;

#[cfg(test)]
impl MutationHistory {
    pub(super) fn projections(&self, target: &str) -> Vec<Projection> {
        self.0.lock().unwrap().by_target[target].clone()
    }

    pub(super) fn is_locked(&self) -> bool {
        self.0.try_lock().is_err()
    }
}

fn projections_conflict(
    fields: &[Field],
    groups: &[Vec<usize>],
    candidate: &Projection,
    existing: &Projection,
) -> bool {
    let cand_val = |i: usize| &candidate[fields[i].projection_index.unwrap()];
    let prev_val = |i: usize| &existing[fields[i].projection_index.unwrap()];
    groups.iter().all(|group| {
        let matches = |current: usize, selected: usize| {
            let (c_exp, c_active) = cand_val(current);
            if !*c_active {
                return true;
            }
            if fields[current].ty != fields[selected].ty {
                return false;
            }
            c_exp == &prev_val(selected).0
        };
        if let [only] = group.as_slice() {
            return !fields[*only].mutable || matches(*only, *only);
        }
        group
            .iter()
            .copied()
            .filter(|index| prev_val(*index).1)
            .all(|selected| group.iter().all(|current| matches(*current, selected)))
    })
}

struct History {
    applied: usize,
    remaining: Sym,
    unseen: Vec<Option<Sym>>,
}

impl History {
    fn different_projection(fields: &[Field], groups: &[Vec<usize>], projection: &Projection) -> Exp<Sym> {
        let value = |i: usize| &projection[fields[i].projection_index.unwrap()];
        let same = conjunction(groups.iter().filter_map(|group| {
            let matches = |current: usize, selected: usize| {
                let field = &fields[current];
                let inactive = Exp::Not(Box::new(field.active.clone()));
                // 历史具体值保留当时活动分支的类型。异型分支只有未激活时才不影响匹配。
                if field.ty != fields[selected].ty {
                    return inactive;
                }
                Exp::Or(
                    Box::new(inactive),
                    Box::new(Exp::Eq(Box::new(field.expression.clone()), Box::new(value(selected).0.clone()))),
                )
            };
            if let [only] = group.as_slice() {
                return fields[*only].mutable.then(|| matches(*only, *only));
            }
            Some(conjunction(
                group
                    .iter()
                    .copied()
                    .filter(|index| value(*index).1)
                    .flat_map(|selected| group.iter().map(move |current| matches(*current, selected))),
            ))
        }));
        Exp::Not(Box::new(same))
    }

    // 新生成与重放必须使用同一套完整输入阻断和字段级偏好。
    fn block<B: BV>(
        &mut self,
        solver: &mut Solver<B>,
        fields: &[Field],
        groups: &[Vec<usize>],
        projection: &Projection,
    ) {
        let value = |i: usize| &projection[fields[i].projection_index.unwrap()];
        let changed = Self::different_projection(fields, groups, projection);
        self.applied += 1;
        self.remaining = solver.define_const(conjunction([Exp::Var(self.remaining), changed]), SourceLoc::unknown());
        for (index, field) in fields.iter().enumerate().filter(|(_, field)| field.mutable) {
            let different = different(field.expression.clone(), value(index).0.clone());
            let unseen = match self.unseen[index] {
                Some(previous) => conjunction([Exp::Var(previous), different]),
                None => different,
            };
            self.unseen[index] = Some(solver.define_const(unseen, SourceLoc::unknown()));
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExhaustionReason {
    /// 目标类相对父本在结构上无可变输入，或完整替代输入条件已由求解器证明 UNSAT。
    ZeroDegreesOfFreedom,
    /// 单字段/单字节局部候选耗尽，但目标类仍存在耦合多字段等可行替代输入（不得误判为零自由度）。
    LocalCandidatesExhausted,
    /// 目标类曾存在合法变异，但已生成集合耗尽了剩余候选。
    HistoryExhausted,
}

pub enum MutationOutcome {
    Mutated(Mutation),
    Exhausted(ExhaustionReason),
}

pub struct Mutation {
    pub sample: Sample,
    pub changes: Vec<Value>,
}

/// 模型无关的跨路径/守卫翻转目标约束。
#[derive(Clone, Debug)]
pub enum GuardTarget<'a> {
    /// 精确命中指定守卫位串（长度等于路径守卫数）。
    Exact(&'a str),
    /// 在距离参考守卫位串 Hamming 距离 `min_dist..=max_dist` 的可满足子路径上合成。
    /// 若 `only_unvisited` 为真，仅搜索不在 `avoid` 中的新守卫向量。
    HammingRange { reference: &'a str, min_dist: usize, max_dist: usize, avoid: &'a [String], only_unvisited: bool },
    /// 命中该路径上任意可满足守卫向量，优先未访问守卫向量。
    Any { avoid: &'a [String] },
}

pub struct CrossPathMutation {
    pub sample: Sample,
    pub changes: Vec<Value>,
    pub guard_vector: String,
}

/// 仅依赖静态路径与合并记录的变异骨架，可在跨线程/跨求解器实例间通过 `Arc` 复用。
pub struct PathMutationSchema<B: BV> {
    fields: Vec<Field>,
    guards: Vec<Exp<Sym>>,
    guard_atoms: Vec<Atoms>,
    constraints: Vec<Atoms>,
    constrained_atoms: Atoms,
    fields_by_name: Vec<Vec<usize>>,
    records: Vec<super::super::RegionMergeRecord<B>>,
    order: Vec<usize>,
    /// 直接控制 `path.result` 分支或构造子的守卫坐标（按 `order` 排序去重）。
    outcome_guards: Vec<usize>,
}

/// 从 `path.result` 显式栈遍历提取直接控制结果分支/构造子的守卫坐标。
fn collect_outcome_guards<B: BV>(
    result: &Val<B>,
    records: &[super::super::RegionMergeRecord<B>],
    order: &[usize],
    definitions: &HashMap<Sym, Exp<Sym>>,
) -> Result<Vec<usize>, ExecError> {
    if order.is_empty() {
        return Ok(Vec::new());
    }
    let mut condition_to_positions: HashMap<Sym, Vec<usize>> = HashMap::with_capacity(order.len());
    for (pos, &rec_idx) in order.iter().enumerate() {
        check_interruptible_query()?;
        condition_to_positions.entry(records[rec_idx].condition).or_default().push(pos);
    }

    let mut worklist = Vec::new();
    let mut visited = HashSet::new();
    let mut stack = vec![result];
    while let Some(value) = stack.pop() {
        check_interruptible_query()?;
        match value {
            Val::Guarded(guard, values) => {
                if visited.insert(*guard) {
                    worklist.push(*guard);
                }
                stack.push(&values.0);
                stack.push(&values.1);
            }
            Val::SymbolicCtor(tag, possibilities) => {
                if visited.insert(*tag) {
                    worklist.push(*tag);
                }
                for payload in possibilities.values() {
                    stack.push(payload);
                }
            }
            Val::Struct(fields) => {
                for field_val in fields.values() {
                    stack.push(field_val);
                }
            }
            Val::Ctor(_, inner) => {
                stack.push(inner.as_ref());
            }
            Val::Vector(items) | Val::List(items) => {
                for item in items {
                    stack.push(item);
                }
            }
            _ => (),
        }
    }

    let mut outcome_guards = Vec::new();
    let mut vars = HashSet::with_hasher(ahash::RandomState::new());
    while let Some(sym) = worklist.pop() {
        check_interruptible_query()?;
        if let Some(positions) = condition_to_positions.get(&sym) {
            outcome_guards.extend_from_slice(positions);
        } else if let Some(exp) = definitions.get(&sym) {
            exp.collect_variables(&mut vars);
            for var in vars.drain() {
                if visited.insert(var) {
                    worklist.push(var);
                }
            }
        }
    }
    outcome_guards.sort_unstable();
    outcome_guards.dedup();
    Ok(outcome_guards)
}

impl<B: BV> PathMutationSchema<B> {
    pub fn outcome_guards(&self) -> &[usize] {
        &self.outcome_guards
    }
    pub fn new(
        path: &SamplePath<B>,
        solver: &Solver<B>,
        records: &[super::super::RegionMergeRecord<B>],
    ) -> Result<Self, ExecError> {
        check_interruptible_query()?;
        let mut definitions = HashMap::new();
        let mut declared_types = HashMap::new();
        let mut type_context = HashMap::new();
        let mut functions = HashMap::new();
        let mut assertions = Vec::new();
        let mut events = Vec::new();
        for event in solver.trace().events_rev() {
            check_interruptible_query()?;
            events.push(event);
        }
        for event in events.into_iter().rev() {
            check_interruptible_query()?;
            if let Event::Smt(def, ..) = event {
                match def {
                    Def::DeclareConst(s, ty) => {
                        declared_types.insert(*s, ty.clone());
                        type_context.insert(*s, ty.clone());
                    }
                    Def::DeclareFun(s, args, ret) => {
                        functions.insert(*s, (args.clone(), ret.clone()));
                    }
                    Def::DefineConst(s, exp) => {
                        definitions.insert(*s, exp.clone());
                        type_context.insert(*s, exp.infer(&type_context, &functions).expect("路径表达式类型必须完整"));
                    }
                    Def::Assert(exp) => assertions.push(exp.clone()),
                    _ => (),
                }
            }
        }
        let order = guard_order(records);
        let outcome_guards = collect_outcome_guards(&path.result, records, &order, &definitions)?;
        let mut support = Support::new(definitions, declared_types);
        let mut by_id = HashMap::new();
        for record in records {
            check_interruptible_query()?;
            by_id.insert(record.record_id, record);
        }
        let mut contexts = HashMap::new();
        let mut visiting = HashSet::new();
        let mut guards = Vec::with_capacity(order.len());
        let mut guard_atoms = Vec::with_capacity(order.len());
        let mut relevant = Atoms::new();
        for &i in &order {
            check_interruptible_query()?;
            let record = &records[i];
            let guard =
                conjunction([context(record, &by_id, &mut visiting, &mut contexts), Exp::Var(record.condition)]);
            let atoms = support.collect(&guard, None);
            relevant.extend(atoms.iter().copied());
            guards.push(guard);
            guard_atoms.push(atoms);
        }
        // 同值传递的寄存器不构成被测行为；不靠改写未使用的寄存器制造多样性。
        let outputs = std::iter::once(&path.result)
            .chain(path.post.iter().filter_map(|(name, value)| (path.pre.get(name) != Some(value)).then_some(value)));
        for value in outputs {
            check_interruptible_query()?;
            for symbol in value.symbolic_variables() {
                check_interruptible_query()?;
                relevant.extend(support.collect(&Exp::Var(symbol), None));
            }
        }
        for event in &path.memory {
            check_interruptible_query()?;
            let values = match event {
                Event::ReadMem { address, .. } => vec![address],
                Event::WriteMem { address, data, .. } => vec![address, data],
                _ => panic!("变异路径只允许访存事件"),
            };
            for value in values {
                for symbol in value.symbolic_variables() {
                    check_interruptible_query()?;
                    relevant.extend(support.collect(&Exp::Var(symbol), None));
                }
            }
        }
        let mut constraints = Vec::new();
        let mut constrained_atoms = Atoms::new();
        for assertion in &assertions {
            check_interruptible_query()?;
            let atoms = support.collect(assertion, None);
            if !atoms.is_empty() {
                constraints.push(atoms);
            }
        }
        for atoms in constraints.iter().chain(&guard_atoms) {
            check_interruptible_query()?;
            constrained_atoms.extend(atoms.iter().copied());
        }
        let mut values = Vec::new();
        fn leaves<B: BV>(
            name: String,
            value: &Val<B>,
            active: Exp<Sym>,
            deduplicate: bool,
            out: &mut Vec<(String, Exp<Sym>, Exp<Sym>, bool)>,
            shared_name: impl Fn(crate::ir::Name) -> String + Copy,
        ) -> Result<(), ExecError> {
            check_interruptible_query()?;
            match value {
                Val::Struct(fields) => {
                    let mut fields = fields.iter().collect::<Vec<_>>();
                    fields.sort_by_key(|(n, _)| **n);
                    for (field, value) in fields {
                        leaves(
                            format!("{name}.{}", shared_name(*field)),
                            value,
                            active.clone(),
                            deduplicate,
                            out,
                            shared_name,
                        )?;
                    }
                }
                Val::Ctor(n, value) => {
                    leaves(format!("{name}.{}", shared_name(*n)), value, active, deduplicate, out, shared_name)?;
                }
                Val::SymbolicCtor(tag, possibilities) => {
                    out.push((format!("{name}.tag"), Exp::Var(*tag), active.clone(), deduplicate));
                    let mut possibilities = possibilities.iter().collect::<Vec<_>>();
                    possibilities.sort_by_key(|(n, _)| **n);
                    for (ctor, payload) in possibilities {
                        leaves(
                            format!("{name}.{}", shared_name(*ctor)),
                            payload,
                            conjunction([active.clone(), Exp::Eq(Box::new(Exp::Var(*tag)), Box::new(ctor.to_smt()))]),
                            deduplicate,
                            out,
                            shared_name,
                        )?;
                    }
                }
                Val::Vector(values) | Val::List(values) => {
                    for (i, value) in values.iter().enumerate() {
                        leaves(format!("{name}[{i}]"), value, active.clone(), deduplicate, out, shared_name)?;
                    }
                }
                Val::Guarded(guard, values) => {
                    out.push((format!("{name}.guard"), Exp::Var(*guard), active.clone(), false));
                    leaves(
                        name.clone(),
                        &values.0,
                        conjunction([active.clone(), Exp::Var(*guard)]),
                        true,
                        out,
                        shared_name,
                    )?;
                    leaves(
                        name,
                        &values.1,
                        conjunction([active, Exp::Not(Box::new(Exp::Var(*guard)))]),
                        true,
                        out,
                        shared_name,
                    )?;
                }
                _ if !value.symbolic_variables().is_empty() => out.push((
                    name,
                    smt_value(value, SourceLoc::unknown()).expect("变异前态必须支持 SMT 等式"),
                    active,
                    deduplicate,
                )),
                _ => (),
            }
            Ok(())
        }
        // 结构字段使用 IR 名字编号；路径内稳定，JSON 同时保留完整寄存器字段。
        for (name, value) in &path.pre {
            if name == "$encoding" {
                continue;
            }
            leaves(format!("pre.{name}"), value, Exp::Bool(true), true, &mut values, |n| n.to_string())?;
        }
        for (i, event) in path.memory.iter().enumerate() {
            check_interruptible_query()?;
            if let Event::ReadMem { value, .. } = event {
                if !value.symbolic_variables().is_empty() {
                    values.push((
                        format!("read.{i}"),
                        smt_value(value, SourceLoc::unknown()).unwrap(),
                        path.memory_guards.get(&i).cloned().unwrap_or(Exp::Bool(true)),
                        true,
                    ));
                }
            }
        }
        let mut fields = Vec::with_capacity(values.len());
        for (name, expression, active, deduplicate) in values {
            check_interruptible_query()?;
            let ty = expression.infer(&type_context, &HashMap::new()).expect("变异字段必须有确定的 SMT 类型");
            let atoms = match ty {
                Ty::BitVec(w) => {
                    let mut bits = Vec::new();
                    for bit in 0..w {
                        check_interruptible_query()?;
                        bits.push(support.collect(&expression, Some((bit, bit))));
                    }
                    bits
                }
                _ => vec![support.collect(&expression, None)],
            };
            let mutable = name.starts_with("read.") || atoms.iter().any(|a| !a.is_disjoint(&relevant));
            fields.push(Field { name, expression, active, deduplicate, ty, atoms, mutable, projection_index: None });
        }
        let mut fields_by_name = BTreeMap::<&str, Vec<usize>>::new();
        for (index, field) in fields.iter().enumerate().filter(|(_, field)| field.deduplicate) {
            check_interruptible_query()?;
            fields_by_name.entry(&field.name).or_default().push(index);
        }
        let fields_by_name: Vec<_> = fields_by_name.into_values().collect();
        // 单一不可变字段不参与阻断。异宽同名分支即使不可变，也要记录当时活动的类型。
        let mut projected: Vec<_> = fields.iter().map(|field| field.mutable).collect();
        for group in fields_by_name.iter().filter(|group| group.len() > 1) {
            for &index in group {
                check_interruptible_query()?;
                projected[index] = true;
            }
        }
        for (slot, (field, _)) in fields.iter_mut().zip(projected).filter(|(_, keep)| *keep).enumerate() {
            check_interruptible_query()?;
            field.projection_index = Some(slot);
        }
        let schema = Self {
            fields,
            guards,
            guard_atoms,
            constraints,
            constrained_atoms,
            fields_by_name,
            records: records.to_vec(),
            order,
            outcome_guards,
        };
        check_interruptible_query()?;
        Ok(schema)
    }
}

/// 增量阻断历史中的符号只在创建变异器的求解器实例中有效。
pub struct PathMutator<B: BV> {
    pub profile: MutationProfile,
    /// 仅在候选已经可满足后参与选值，不用于判定目标耗尽。
    pub witness_preference: Option<Exp<Sym>>,
    #[cfg(feature = "fuzz-ablation")]
    pub structured_bitvec: bool,
    solver_identity: Arc<()>,
    schema: Arc<PathMutationSchema<B>>,
    guard_syms: Option<Vec<Sym>>,
    guard_class_syms: HashMap<String, Sym>,
    history: BTreeMap<String, History>,
    persistent: MutationHistory,
}

fn different(a: Exp<Sym>, b: Exp<Sym>) -> Exp<Sym> {
    Exp::Neq(Box::new(a), Box::new(b))
}

fn query<B: BV>(solver: &mut Solver<B>, condition: &Exp<Sym>) -> Result<bool, ExecError> {
    let started = Instant::now();
    let result = solver.check_sat_with(condition, SourceLoc::unknown());
    QUERY_PROFILE.with(|p| {
        let mut p = p.borrow_mut();
        p.queries += 1;
        p.query_seconds += started.elapsed().as_secs_f64();
    });
    match result {
        SmtResult::Sat => Ok(true),
        SmtResult::Unsat => Ok(false),
        SmtResult::Unproven(error) => Err(ExecError::Unproven(error)),
        SmtResult::Error(error) => Err(ExecError::Smt(error)),
    }
}

fn bits(exp: &Exp<Sym>) -> Vec<bool> {
    match exp {
        Exp::Bits64(value) => value.to_vec(),
        Exp::Bits(value) => value.clone(),
        _ => panic!("变异字段必须为位向量"),
    }
}

#[cfg(feature = "fuzz-structured-mut")]
fn bits_add_signed(bits: &[bool], delta: i8) -> Vec<bool> {
    let mut out = bits.to_vec();
    match delta {
        0 => out,
        1 => {
            let mut carry = true;
            for bit in &mut out {
                let sum = *bit ^ carry;
                carry = *bit && carry;
                *bit = sum;
            }
            out
        }
        -1 => {
            let mut borrow = true;
            for bit in &mut out {
                let diff = *bit ^ borrow;
                borrow = !*bit && borrow;
                *bit = diff;
            }
            out
        }
        _ => unreachable!(),
    }
}

/// 面向任意位宽的模型无关结构化边界/跨字段别名偏好生成。
#[cfg(feature = "fuzz-structured-mut")]
fn structured_bitvec_preference(
    width: u32,
    field_index: usize,
    fields: &[Field],
    baseline: &[Exp<Sym>],
    active: &[bool],
    random: &mut impl FnMut() -> u64,
) -> Option<Exp<Sym>> {
    let w = width as usize;
    if w == 0 {
        return None;
    }
    let roll = random() % 10;
    // 30%: 跨字段同宽别名 / 邻接值（例如寄存器索引相等、计数器边界相等或差 1）
    if roll < 3 {
        let peers: Vec<usize> = fields
            .iter()
            .enumerate()
            .filter(|&(j, f)| j != field_index && active[j] && f.ty == Ty::BitVec(width))
            .map(|(j, _)| j)
            .collect();
        if !peers.is_empty() {
            let peer = peers[(random() as usize) % peers.len()];
            let peer_bits = bits(&baseline[peer]);
            let delta = match random() % 4 {
                0 | 1 => 0,
                2 => 1,
                _ => -1,
            };
            return Some(Exp::Bits(bits_add_signed(&peer_bits, delta)));
        }
    }
    // 40%: 结构化边界位向量（全零、1、全一、符号位、单比特、奇数小值、高位集合、舍入中点模式）
    if roll < 7 {
        let mut out = vec![false; w];
        match random() % 10 {
            0 => {}                 // 0
            1 => out[0] = true,     // 1
            2 => out.fill(true),    // all-1s
            3 => out[w - 1] = true, // sign bit
            4 => {
                // max signed
                for bit in &mut out[..w - 1] {
                    *bit = true;
                }
            }
            5 => {
                // single bit set (covers high PPN / single flag / misaligned low bits)
                out[(random() as usize) % w] = true;
            }
            6 => {
                // small odd value (covers odd register indices, nonzero small counters, misaligned offsets)
                let small_w = w.min(5);
                let val = (random() | 1) & ((1u64 << small_w) - 1);
                for b in 0..small_w {
                    out[b] = (val >> b) & 1 != 0;
                }
            }
            7 => {
                // top k bits set (covers high PPN overflow, NaN-boxing, MSB status bits)
                let k = ((random() as usize) % w.min(16)) + 1;
                for bit in &mut out[w - k..] {
                    *bit = true;
                }
            }
            8 => {
                // alternating bit pattern (mask / parity patterns)
                let phase = (random() & 1) as usize;
                for (b, bit) in out.iter_mut().enumerate() {
                    *bit = (b & 1) == phase;
                }
            }
            _ => {
                // midpoint / near-tie bit pattern (effective for FP rounding & fixed-point edges)
                if w >= 4 {
                    out[w - 2] = true;
                    out[w / 2] = true;
                    out[0] = (random() & 1) != 0;
                    if w >= 16 {
                        for b in (w / 2 + 1)..(w - 2) {
                            out[b] = true;
                        }
                    }
                } else {
                    out[0] = true;
                    out[w - 1] = true;
                }
            }
        }
        return Some(Exp::Bits(out));
    }
    None
}

impl<B: BV> PathMutator<B> {
    pub fn new(
        path: &SamplePath<B>,
        solver: &Solver<B>,
        records: &[super::super::RegionMergeRecord<B>],
    ) -> Result<Self, ExecError> {
        Self::from_history(path, solver, records, MutationHistory::default())
    }

    pub fn into_history(self) -> MutationHistory {
        self.persistent
    }

    /// 必须从同一路径的原检查点恢复。仅在首次访问某个目标类时重放该类的历史。
    pub fn from_history(
        path: &SamplePath<B>,
        solver: &Solver<B>,
        records: &[super::super::RegionMergeRecord<B>],
        persistent: MutationHistory,
    ) -> Result<Self, ExecError> {
        Ok(Self::from_schema(Arc::new(PathMutationSchema::new(path, solver, records)?), solver, persistent))
    }

    /// 复用已构建的静态路径变异骨架，跳过重复 trace 遍历与按位依赖分析。
    pub fn from_schema(schema: Arc<PathMutationSchema<B>>, solver: &Solver<B>, persistent: MutationHistory) -> Self {
        Self {
            persistent,
            profile: MutationProfile::default(),
            witness_preference: None,
            #[cfg(feature = "fuzz-ablation")]
            structured_bitvec: true,
            solver_identity: Arc::clone(solver.identity()),
            schema,
            guard_syms: None,
            guard_class_syms: HashMap::new(),
            history: BTreeMap::new(),
        }
    }

    pub fn num_guards(&self) -> usize {
        self.schema.guards.len()
    }

    /// 热求解器跨候选复用。只把命中的偏好带入当前候选，立即撤销临时断言。
    fn prefer_witness(&self, solver: &mut Solver<B>, condition: &mut Exp<Sym>) -> Result<bool, ExecError> {
        let Some(preference) = &self.witness_preference else { return Ok(false) };
        let trial = conjunction([condition.clone(), preference.clone()]);
        let Some(tx) =
            solver.start_witness_preference(trial.clone(), |s| s.check_sat(SourceLoc::unknown()).is_sat())?
        else {
            return Ok(false);
        };
        solver.rollback_transaction(tx);
        *condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
        Ok(true)
    }

    fn structured_mut_enabled(&self) -> bool {
        #[cfg(all(feature = "fuzz-structured-mut", feature = "fuzz-ablation"))]
        {
            self.structured_bitvec
        }
        #[cfg(all(feature = "fuzz-structured-mut", not(feature = "fuzz-ablation")))]
        {
            true
        }
        #[cfg(not(feature = "fuzz-structured-mut"))]
        {
            false
        }
    }

    pub fn generate(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: &str,
        neighbor: bool,
        random: &mut impl FnMut() -> u64,
    ) -> Result<Option<Mutation>, ExecError> {
        match self.generate_with_reason(path, solver, shared, parent, target, neighbor, random)? {
            MutationOutcome::Mutated(m) => Ok(Some(m)),
            MutationOutcome::Exhausted(_) => Ok(None),
        }
    }

    pub fn generate_with_reason(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: &str,
        neighbor: bool,
        random: &mut impl FnMut() -> u64,
    ) -> Result<MutationOutcome, ExecError> {
        self.generate_with_model(path, solver, shared, parent, target, neighbor, random, |_, _| Ok(()))
    }

    pub fn generate_with_model(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: &str,
        neighbor: bool,
        random: &mut impl FnMut() -> u64,
        finish: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<MutationOutcome, ExecError> {
        QUERY_PROFILE.with(|p| *p.borrow_mut() = MutationProfile::default());
        let started = Instant::now();
        let result = self.generate_inner(path, solver, shared, parent, target, neighbor, random, finish);
        self.profile = QUERY_PROFILE.with(|p| p.borrow().clone());
        self.profile.total_seconds = started.elapsed().as_secs_f64();
        result
    }

    fn generate_inner(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: &str,
        neighbor: bool,
        random: &mut impl FnMut() -> u64,
        mut finish: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<MutationOutcome, ExecError> {
        assert!(Arc::ptr_eq(&self.solver_identity, solver.identity()), "变异器必须复用创建时的求解器");
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(target.len(), self.schema.guards.len(), "目标守卫长度与路径不同");
        let parent_started = Instant::now();
        let tx = solver.start_transaction();
        let baseline = (|| {
            assert!(path.bind(solver, shared, parent)?, "父 corpus entry 必须被原路径接纳");
            let mut model = Model::new(solver);
            model.set_complete_model(true);
            let values = self
                .schema
                .fields
                .iter()
                .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                .collect::<Result<Vec<_>, _>>()?;
            let active = self
                .schema
                .fields
                .iter()
                .map(|f| model.get_exp(&f.active).map(|v| matches!(v.unwrap_exp(), Exp::Bool(true))))
                .collect::<Result<Vec<_>, _>>()?;
            let parent_vector = model_guards(&mut model, &self.schema.records, &self.schema.order)?.values;
            Ok::<_, ExecError>((values, active, parent_vector))
        })();
        solver.rollback_transaction(tx);
        let (baseline, active, parent_vector) = baseline?;
        QUERY_PROFILE.with(|p| p.borrow_mut().parent_seconds = parent_started.elapsed().as_secs_f64());
        let structured_enabled = self.structured_mut_enabled();
        // 仅在同步和提交时短暂持锁，Z3 求解与模型物化全程无锁并行执行。
        let class = self.guard_class_sym(solver, target);
        let mut base_candidates = Vec::new();
        if neighbor {
            assert!(parent_vector.iter().zip(target.bytes()).any(|(a, b)| *a != (b == b'1')), "形态 B 必须改变目标类");
            let mut affected = Atoms::new();
            for (i, bit) in target.bytes().enumerate() {
                if parent_vector[i] != (bit == b'1') {
                    affected.extend(self.schema.guard_atoms[i].iter().copied());
                }
            }
            loop {
                let before = affected.len();
                for constraint in &self.schema.constraints {
                    if !constraint.is_disjoint(&affected) {
                        affected.extend(constraint.iter().copied());
                    }
                }
                if affected.len() == before {
                    break;
                }
            }
            let masks = self
                .schema
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    f.atoms.iter().map(|atoms| !active[i] || !atoms.is_disjoint(&affected)).collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            base_candidates.push((None, masks));
            // 优先保住父值；若其他守卫把输入关联起来，再放开这些关联位。
            // 例如目标只翻转 x 的守卫，但保持 x == y 也要求允许 y 改变。
            let mut expanded = affected.clone();
            loop {
                let before = expanded.len();
                for constraint in self.schema.constraints.iter().chain(&self.schema.guard_atoms) {
                    if !constraint.is_disjoint(&expanded) {
                        expanded.extend(constraint.iter().copied());
                    }
                }
                if expanded.len() == before {
                    break;
                }
            }
            let masks = self
                .schema
                .fields
                .iter()
                .enumerate()
                .map(|(i, field)| {
                    field.atoms.iter().map(|atoms| !active[i] || !atoms.is_disjoint(&expanded)).collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            if masks != base_candidates[0].1 {
                base_candidates.push((None, masks));
            }
        } else {
            assert!(parent_vector.iter().zip(target.bytes()).all(|(a, b)| *a == (b == b'1')), "形态 A 必须固定父类");
            for (i, field) in self.schema.fields.iter().enumerate() {
                if !active[i] || !field.mutable {
                    continue;
                }
                if let Ty::BitVec(width) = field.ty {
                    for lo in (0..width).step_by(8) {
                        let hi = (lo + 8).min(width);
                        if field.atoms[lo as usize..hi as usize].iter().all(BTreeSet::is_empty) {
                            continue;
                        }
                        let mut masks =
                            self.schema.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                        masks[i][lo as usize..hi as usize].fill(true);
                        base_candidates.push((Some(i), masks));
                    }
                    // 对宽位向量增加整字段候选，使类内变异能以稳定概率一步跳至跨字段别名或结构化边界值。
                    // 严格受编译期 fuzz-structured-mut 与运行时 structured_bitvec 双重门控保护。
                    if structured_enabled && width > 8 && field.atoms.iter().any(|a| !a.is_empty()) {
                        let mut masks =
                            self.schema.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                        for (b, atoms) in field.atoms.iter().enumerate() {
                            if !atoms.is_empty() {
                                masks[i][b] = true;
                            }
                        }
                        let copies = ((width / 32) as usize).clamp(2, 4);
                        for _ in 0..copies {
                            base_candidates.push((Some(i), masks.clone()));
                        }
                    }
                } else if matches!(baseline[i], Exp::Bool(_) | Exp::Enum(_)) {
                    let mut masks = self.schema.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                    masks[i][0] = true;
                    base_candidates.push((Some(i), masks));
                }
            }
            for i in (1..base_candidates.len()).rev() {
                let j = (random() % (i as u64 + 1)) as usize;
                base_candidates.swap(i, j);
            }
        }
        // 类内单字段仅是偏好，最后按完整投影排除父本。邻类任务本身要求固定无关位。
        let preferred = base_candidates.len();
        if !neighbor {
            base_candidates.push((None, self.schema.fields.iter().map(|f| vec![true; f.atoms.len()]).collect()));
        }
        loop {
            let remaining = self.sync_history_remaining(solver, target);
            let mut retry_on_conflict = false;
            for (index, (selected, masks)) in base_candidates.iter().enumerate() {
                let selected = *selected;
                let complete = index == preferred;
                let mut conditions = vec![Exp::Var(remaining)];
                if complete {
                    let parent = self
                        .schema
                        .fields
                        .iter()
                        .enumerate()
                        .filter_map(|(i, f)| f.projection_index.map(|_| (baseline[i].clone(), active[i])))
                        .collect::<Projection>();
                    let changed =
                        History::different_projection(&self.schema.fields, &self.schema.fields_by_name, &parent);
                    if !query(solver, &conjunction([Exp::Var(class), changed.clone()]))? {
                        return Ok(MutationOutcome::Exhausted(ExhaustionReason::ZeroDegreesOfFreedom));
                    }
                    conditions.push(changed);
                }
                if let Some(i) = selected {
                    conditions.push(different(self.schema.fields[i].expression.clone(), baseline[i].clone()));
                }
                for (i, field) in self.schema.fields.iter().enumerate() {
                    if complete {
                        break;
                    }
                    if let Ty::BitVec(width) = field.ty {
                        let mask = &masks[i];
                        if mask.iter().all(|v| !*v) {
                            conditions.push(Exp::Or(
                                Box::new(Exp::Not(Box::new(field.active.clone()))),
                                Box::new(Exp::Eq(Box::new(field.expression.clone()), Box::new(baseline[i].clone()))),
                            ));
                        } else {
                            let parent_bits = bits(&baseline[i]);
                            let fixed_mask = Exp::Bits((0..width as usize).map(|b| !mask[b]).collect());
                            let fixed_value =
                                Exp::Bits((0..width as usize).map(|b| !mask[b] && parent_bits[b]).collect());
                            conditions.push(Exp::Or(
                                Box::new(Exp::Not(Box::new(field.active.clone()))),
                                Box::new(Exp::Eq(
                                    Box::new(Exp::Bvand(Box::new(field.expression.clone()), Box::new(fixed_mask))),
                                    Box::new(fixed_value),
                                )),
                            ));
                        }
                    } else if !masks[i][0] {
                        conditions.push(Exp::Or(
                            Box::new(Exp::Not(Box::new(field.active.clone()))),
                            Box::new(Exp::Eq(Box::new(field.expression.clone()), Box::new(baseline[i].clone()))),
                        ));
                    }
                }
                let mut condition = Exp::Var(solver.define_const(conjunction(conditions), SourceLoc::unknown()));
                let unseen_sym = selected.and_then(|idx| self.history[target].unseen[idx]);
                if let Some(unseen) = unseen_sym {
                    let preferred = conjunction([condition.clone(), Exp::Var(unseen)]);
                    if query(solver, &preferred)? {
                        condition = Exp::Var(solver.define_const(preferred, SourceLoc::unknown()));
                    } else if !query(solver, &condition)? {
                        continue;
                    }
                } else if !query(solver, &condition)? {
                    continue;
                }
                self.prefer_witness(solver, &mut condition)?;
                // 固定全部活动输入的自由位，消除求解器模型偏好的不确定性。
                for (i, field) in self.schema.fields.iter().enumerate() {
                    if complete {
                        break;
                    }
                    if active[i] && masks[i].iter().all(|bit| !*bit) {
                        continue;
                    }
                    if !query(solver, &conjunction([condition.clone(), field.active.clone()]))? {
                        continue;
                    }
                    if let Ty::BitVec(width) = field.ty {
                        let mut open = (0..width as usize).filter(|b| masks[i][*b] || !active[i]).collect::<Vec<_>>();
                        #[cfg(feature = "fuzz-structured-mut")]
                        {
                            if structured_enabled && open.len() == width as usize {
                                if let Some(preferred_exp) = structured_bitvec_preference(
                                    width,
                                    i,
                                    &self.schema.fields,
                                    &baseline,
                                    &active,
                                    random,
                                ) {
                                    let trial = conjunction([
                                        condition.clone(),
                                        Exp::Eq(Box::new(field.expression.clone()), Box::new(preferred_exp)),
                                    ]);
                                    if query(solver, &trial)? {
                                        condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                                        continue;
                                    }
                                }
                            }
                        }
                        // 相邻位组成桶，避免把固定的高位与可变低位打散。
                        // 桶顺序和桶内极性仍由该 mutant 的独立随机流选择。
                        let mut buckets = open.chunks_mut(8).collect::<Vec<_>>();
                        for j in (1..buckets.len()).rev() {
                            let k = (random() % (j as u64 + 1)) as usize;
                            buckets.swap(j, k);
                        }
                        for bucket in buckets {
                            let preferred = random();
                            let choices = bucket
                                .iter()
                                .enumerate()
                                .map(|(offset, bit)| {
                                    Exp::Eq(
                                        Box::new(Exp::Extract(
                                            *bit as u32,
                                            *bit as u32,
                                            Box::new(field.expression.clone()),
                                        )),
                                        Box::new(bits64((preferred >> offset) & 1, 1)),
                                    )
                                })
                                .collect::<Vec<_>>();
                            let trial = conjunction(std::iter::once(condition.clone()).chain(choices.iter().cloned()));
                            if query(solver, &trial)? {
                                condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                            } else {
                                QUERY_PROFILE.with(|p| p.borrow_mut().bucket_rejections += 1);
                                // 先证明整个桶只有一个取值；只有证明成功才复用模型值。
                                // 即使缓存模型来自更早的 Sat 查询，此处的反例查询也保证健全。
                                let concrete = {
                                    let mut model = Model::new(solver);
                                    model.set_complete_model(true);
                                    bits(&model.get_exp(&field.expression)?.unwrap_exp())
                                };
                                let fixed = conjunction(bucket.iter().map(|bit| {
                                    Exp::Eq(
                                        Box::new(Exp::Extract(
                                            *bit as u32,
                                            *bit as u32,
                                            Box::new(field.expression.clone()),
                                        )),
                                        Box::new(bits64(concrete[*bit] as u64, 1)),
                                    )
                                }));
                                if !query(solver, &conjunction([condition.clone(), Exp::Not(Box::new(fixed.clone()))]))?
                                {
                                    QUERY_PROFILE.with(|p| p.borrow_mut().fixed_buckets += 1);
                                    condition = Exp::Var(
                                        solver.define_const(conjunction([condition, fixed]), SourceLoc::unknown()),
                                    );
                                    continue;
                                }
                                for choice in choices {
                                    let trial = conjunction([condition.clone(), choice.clone()]);
                                    let accepted =
                                        if query(solver, &trial)? { choice } else { Exp::Not(Box::new(choice)) };
                                    condition = Exp::Var(
                                        solver.define_const(conjunction([condition, accepted]), SourceLoc::unknown()),
                                    );
                                }
                            }
                        }
                    } else if masks[i][0] {
                        match &baseline[i] {
                            Exp::Bool(_) => {
                                let preference =
                                    Exp::Eq(Box::new(field.expression.clone()), Box::new(Exp::Bool(random() & 1 != 0)));
                                let trial = conjunction([condition.clone(), preference.clone()]);
                                let accepted =
                                    if query(solver, &trial)? { preference } else { Exp::Not(Box::new(preference)) };
                                condition = Exp::Var(
                                    solver.define_const(conjunction([condition, accepted]), SourceLoc::unknown()),
                                );
                            }
                            Exp::Enum(member) => {
                                // 沿用规范见证的声明成员顺序，再由本 mutant 的随机流打散。
                                // 每个候选仍须满足原允许集合、目标守卫及已固定字段。
                                let mut members =
                                    (0..shared.type_info.enums[&member.enum_id.to_name()].len()).collect::<Vec<_>>();
                                for j in (1..members.len()).rev() {
                                    let k = (random() % (j as u64 + 1)) as usize;
                                    members.swap(j, k);
                                }
                                let mut selected = None;
                                for index in members {
                                    let value =
                                        Exp::Enum(crate::smt::EnumMember { enum_id: member.enum_id, member: index });
                                    let trial = conjunction([
                                        condition.clone(),
                                        Exp::Eq(Box::new(field.expression.clone()), Box::new(value)),
                                    ]);
                                    if query(solver, &trial)? {
                                        selected = Some(trial);
                                        break;
                                    }
                                }
                                condition = Exp::Var(solver.define_const(
                                    selected.expect("可满足枚举必须存在允许的成员"),
                                    SourceLoc::unknown(),
                                ));
                            }
                            _ => panic!("当前变异器只支持位向量、布尔及枚举自由字段"),
                        }
                    }
                }
                assert!(query(solver, &condition)?, "取值偏好不得破坏可满足性");
                let materialize_started = Instant::now();
                let mut model = Model::new(solver);
                model.set_complete_model(true);
                let values = self
                    .schema
                    .fields
                    .iter()
                    .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                    .collect::<Result<Vec<_>, _>>()?;
                let active = self
                    .schema
                    .fields
                    .iter()
                    .map(|field| {
                        model.get_exp(&field.active).map(|value| matches!(value.unwrap_exp(), Exp::Bool(true)))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let mut changes = Vec::new();
                for (i, field) in self.schema.fields.iter().enumerate() {
                    if active[i] && values[i] != baseline[i] {
                        changes.push(json!({"field":field.name,"before":format!("{:?}",baseline[i]),"after":format!("{:?}",values[i]),"opened_bits":masks[i].iter().enumerate().filter_map(|(b,v)|v.then_some(b)).collect::<Vec<_>>()}));
                    }
                }
                let mut sample = path.materialize(&mut model, shared, "merge", parent.path_signature, None)?;
                finish(&mut sample, &mut model)?;
                drop(model);
                QUERY_PROFILE
                    .with(|p| p.borrow_mut().materialize_seconds = materialize_started.elapsed().as_secs_f64());
                if self.try_commit_projection(solver, target, values, active) {
                    return Ok(MutationOutcome::Mutated(Mutation { sample, changes }));
                }
                retry_on_conflict = true;
                break;
            }
            if !retry_on_conflict {
                // 类内完整投影已尝试过所有剩余解，局部搜索失败本身不能证明零自由度。
                return Ok(MutationOutcome::Exhausted(ExhaustionReason::HistoryExhausted));
            }
        }
    }

    pub fn generate_cross_path(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: GuardTarget<'_>,
        random: &mut impl FnMut() -> u64,
    ) -> Result<Option<CrossPathMutation>, ExecError> {
        self.generate_cross_path_with_model(path, solver, shared, parent, target, random, |_, _| Ok(()))
    }

    pub fn generate_cross_path_with_model(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: GuardTarget<'_>,
        random: &mut impl FnMut() -> u64,
        finish: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<Option<CrossPathMutation>, ExecError> {
        QUERY_PROFILE.with(|p| *p.borrow_mut() = MutationProfile::default());
        let started = Instant::now();
        let result = self.generate_cross_path_inner(path, solver, shared, parent, target, random, finish);
        self.profile = QUERY_PROFILE.with(|p| p.borrow().clone());
        self.profile.total_seconds = started.elapsed().as_secs_f64();
        result
    }

    fn ensure_guard_syms(&mut self, solver: &mut Solver<B>) -> &[Sym] {
        if self.guard_syms.is_none() {
            let syms =
                self.schema.guards.iter().map(|g| solver.define_const(g.clone(), SourceLoc::unknown())).collect();
            self.guard_syms = Some(syms);
        }
        self.guard_syms.as_deref().unwrap()
    }

    fn guard_class_sym(&mut self, solver: &mut Solver<B>, gv: &str) -> Sym {
        if let Some(&sym) = self.guard_class_syms.get(gv) {
            return sym;
        }
        let guard_syms = self.ensure_guard_syms(solver);
        assert_eq!(gv.len(), guard_syms.len(), "目标守卫长度与路径不同");
        let class = conjunction(guard_syms.iter().zip(gv.bytes()).map(|(&gsym, bit)| match bit {
            b'1' => Exp::Var(gsym),
            b'0' => Exp::Not(Box::new(Exp::Var(gsym))),
            _ => panic!("目标守卫只能取 0 或 1"),
        }));
        let sym = solver.define_const(class, SourceLoc::unknown());
        self.guard_class_syms.insert(gv.to_owned(), sym);
        sym
    }

    fn exclude_guard_vectors(&mut self, solver: &mut Solver<B>, vectors: &[String]) -> Exp<Sym> {
        let num_guards = self.schema.guards.len();
        let mut negs = Vec::with_capacity(vectors.len());
        for gv in vectors {
            if gv.len() == num_guards {
                let sym = self.guard_class_sym(solver, gv);
                negs.push(Exp::Not(Box::new(Exp::Var(sym))));
            }
        }
        conjunction(negs)
    }

    fn hamming_distance_exp(&mut self, solver: &mut Solver<B>, reference: &str, width: u32) -> Exp<Sym> {
        let guard_syms = self.ensure_guard_syms(solver);
        assert_eq!(reference.len(), guard_syms.len(), "参考守卫长度与路径不同");
        let mut terms: Vec<Exp<Sym>> = guard_syms
            .iter()
            .zip(reference.bytes())
            .map(|(&gsym, bit)| {
                let diff = match bit {
                    b'1' => Exp::Not(Box::new(Exp::Var(gsym))),
                    b'0' => Exp::Var(gsym),
                    _ => panic!("参考守卫只能取 0 或 1"),
                };
                Exp::Ite(Box::new(diff), Box::new(bits64(1, width)), Box::new(bits64(0, width)))
            })
            .collect();
        if terms.is_empty() {
            return bits64(0, width);
        }
        while terms.len() > 1 {
            let mut next = Vec::with_capacity(terms.len().div_ceil(2));
            let mut iter = terms.into_iter();
            while let Some(left) = iter.next() {
                if let Some(right) = iter.next() {
                    next.push(Exp::Bvadd(Box::new(left), Box::new(right)));
                } else {
                    next.push(left);
                }
            }
            terms = next;
        }
        terms.pop().unwrap()
    }

    /// 针对超大合并路径（`num_guards > 24`，例如 1500+ 守卫的 CSR 合并路径），提取父轨迹上
    /// 真实到达的活跃守卫及根层/近邻前沿守卫坐标，仅影响搜索顺序。
    fn frontier_guard_indices(&self, reference: &str) -> Vec<usize> {
        let mut pos_by_record_id = HashMap::with_capacity(self.schema.order.len());
        for (pos, &rec_idx) in self.schema.order.iter().enumerate() {
            pos_by_record_id.insert(self.schema.records[rec_idx].record_id, pos);
        }
        let ref_bytes = reference.as_bytes();
        let mut frontier = Vec::new();
        for (pos, &rec_idx) in self.schema.order.iter().enumerate() {
            let rec = &self.schema.records[rec_idx];
            let is_one = ref_bytes[pos] == b'1';
            let is_root = rec.parent_record.is_none();
            let parent_active = rec
                .parent_record
                .and_then(|pid| pos_by_record_id.get(&pid).copied())
                .is_some_and(|ppos| ref_bytes[ppos] == b'1');
            if is_one || is_root || parent_active {
                frontier.push(pos);
            }
        }
        if frontier.is_empty() {
            (0..self.schema.guards.len()).collect()
        } else {
            frontier
        }
    }

    fn sync_history_remaining(&mut self, solver: &mut Solver<B>, gv: &str) -> Sym {
        let class_sym = self.guard_class_sym(solver, gv);
        let applied = self
            .history
            .entry(gv.to_owned())
            .or_insert_with(|| History {
                applied: 0,
                remaining: class_sym,
                unseen: vec![None; self.schema.fields.len()],
            })
            .applied;
        let pending: Vec<Projection> = {
            let log = self.persistent.0.lock().unwrap();
            log.by_target.get(gv).map(|v| v[applied..].to_vec()).unwrap_or_default()
        };
        let history = self.history.get_mut(gv).unwrap();
        for projection in &pending {
            history.block(solver, &self.schema.fields, &self.schema.fields_by_name, projection);
        }
        history.remaining
    }

    fn try_commit_projection(
        &mut self,
        solver: &mut Solver<B>,
        target: &str,
        values: Vec<Exp<Sym>>,
        active: Vec<bool>,
    ) -> bool {
        let projection = self
            .schema
            .fields
            .iter()
            .zip(values)
            .zip(active)
            .filter_map(|((field, value), active)| field.projection_index.map(|_| (value, active)))
            .collect::<Projection>();
        let applied = self.history.get(target).expect("目标守卫历史必须已初始化").applied;
        let (committed, to_apply) = {
            let mut log = self.persistent.0.lock().unwrap();
            let entry = log.by_target.entry(target.to_owned()).or_default();
            let concurrent = &entry[applied..];
            let conflict = concurrent.iter().any(|existing| {
                projections_conflict(&self.schema.fields, &self.schema.fields_by_name, &projection, existing)
            });
            if conflict {
                (false, concurrent.to_vec())
            } else {
                let mut to_apply = concurrent.to_vec();
                entry.push(projection.clone());
                to_apply.push(projection);
                (true, to_apply)
            }
        };
        let history = self.history.get_mut(target).expect("目标守卫历史必须已初始化");
        for item in &to_apply {
            history.block(solver, &self.schema.fields, &self.schema.fields_by_name, item);
        }
        committed
    }

    fn resolve_guard_target(
        &mut self,
        solver: &mut Solver<B>,
        target: GuardTarget<'_>,
        random: &mut impl FnMut() -> u64,
    ) -> Result<Option<(String, Sym)>, ExecError> {
        let num_guards = self.schema.guards.len();
        let (avoid, only_unvisited, range, preference) = match target {
            GuardTarget::Exact(gv) => {
                assert_eq!(gv.len(), num_guards);
                let rem = self.sync_history_remaining(solver, gv);
                return Ok(query(solver, &Exp::Var(rem))?.then(|| (gv.to_owned(), rem)));
            }
            GuardTarget::HammingRange { reference, min_dist, max_dist, avoid, only_unvisited } => {
                assert_eq!(reference.len(), num_guards);
                assert!(min_dist != 0 && min_dist <= max_dist);
                if min_dist > num_guards {
                    assert!(!query(solver, &Exp::Bool(false))?);
                    return Ok(None);
                }
                let frontier =
                    if num_guards > 24 { self.frontier_guard_indices(reference) } else { (0..num_guards).collect() };
                if min_dist == 1 && max_dist >= num_guards {
                    // 1 <= hamming(gv, reference) <= num_guards 严格等价于 gv != reference，
                    // 省去高守卫路径的加法器树编码，并允许下游耦合守卫随单守卫翻转偏好自由重求。
                    let ref_sym = self.guard_class_sym(solver, reference);
                    let range = Exp::Not(Box::new(Exp::Var(ref_sym)));
                    (avoid, only_unvisited, range, Some((reference, frontier, Exp::Bool(true))))
                } else {
                    // 按守卫总数确定位宽，最大距离也不能回绕。所有偏好和最终证明共用同一硬约束。
                    let width = usize::BITS - num_guards.leading_zeros();
                    let count = self.hamming_distance_exp(solver, reference, width);
                    let distance = Exp::Var(solver.define_const(count, SourceLoc::unknown()));
                    let min = bits64(min_dist as u64, width);
                    let range = conjunction([
                        Exp::Bvuge(Box::new(distance.clone()), Box::new(min.clone())),
                        Exp::Bvule(
                            Box::new(distance.clone()),
                            Box::new(bits64(max_dist.min(num_guards) as u64, width)),
                        ),
                    ]);
                    (
                        avoid,
                        only_unvisited,
                        range,
                        Some((reference, frontier, Exp::Eq(Box::new(distance), Box::new(min)))),
                    )
                }
            }
            GuardTarget::Any { avoid } => {
                if num_guards == 0 {
                    let rem = self.sync_history_remaining(solver, "");
                    return Ok(query(solver, &Exp::Var(rem))?.then(|| (String::new(), rem)));
                }
                (avoid, false, Exp::Bool(true), None)
            }
        };
        let not_avoid = self.exclude_guard_vectors(solver, avoid);
        for _ in 0..4 {
            let exhausted: Vec<String> = self.persistent.0.lock().unwrap().exhausted_targets.iter().cloned().collect();
            let remaining = conjunction([range.clone(), self.exclude_guard_vectors(solver, &exhausted)]);
            let preferred = if let Some((reference, frontier, exact_min)) = &preference {
                let k = if !self.schema.outcome_guards.is_empty() && (random() & 1) == 0 {
                    let overlap: Vec<usize> = self
                        .schema
                        .outcome_guards
                        .iter()
                        .copied()
                        .filter(|g| frontier.binary_search(g).is_ok())
                        .collect();
                    let pool = if overlap.is_empty() { &self.schema.outcome_guards } else { &overlap };
                    pool[random() as usize % pool.len()]
                } else {
                    frontier[random() as usize % frontier.len()]
                };
                let guards = self.ensure_guard_syms(solver);
                let bit = Exp::Var(guards[k]);
                let flip = if reference.as_bytes()[k] == b'1' { Exp::Not(Box::new(bit)) } else { bit };
                conjunction([exact_min.clone(), flip])
            } else {
                let k = if !self.schema.outcome_guards.is_empty() && (random() & 1) == 0 {
                    self.schema.outcome_guards[random() as usize % self.schema.outcome_guards.len()]
                } else {
                    random() as usize % num_guards
                };
                let guards = self.ensure_guard_syms(solver);
                let bit = Exp::Var(guards[k]);
                if random() & 1 != 0 {
                    bit
                } else {
                    Exp::Not(Box::new(bit))
                }
            };
            let unvisited = conjunction([remaining.clone(), not_avoid.clone()]);
            let mut trials = vec![conjunction([unvisited.clone(), preferred.clone()]), unvisited];
            if !only_unvisited {
                trials.push(conjunction([remaining.clone(), preferred]));
                trials.push(remaining);
            }
            // 最后一项恰好是完整目标。只有它也为 UNSAT 才能报告耗尽。
            let mut found = false;
            for trial in trials {
                if query(solver, &trial)? {
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(None);
            }
            let gv: String = {
                let mut model = Model::new(solver);
                model.set_complete_model(true);
                model_guards(&mut model, &self.schema.records, &self.schema.order)?
                    .values
                    .into_iter()
                    .map(|b| if b { '1' } else { '0' })
                    .collect()
            };
            let rem = self.sync_history_remaining(solver, &gv);
            if query(solver, &Exp::Var(rem))? {
                return Ok(Some((gv, rem)));
            }
            self.persistent.0.lock().unwrap().exhausted_targets.insert(gv);
        }
        Err(ExecError::Unproven(crate::error::SmtError::DeferredQuery {
            source_loc: SourceLoc::unknown(),
            purpose: "guard_retry_budget",
        }))
    }

    fn extract_parent_preferences(
        &self,
        path: &SamplePath<B>,
        shared: &SharedState<B>,
        parent: &Sample,
    ) -> Vec<Option<Exp<Sym>>> {
        fn collect_leaves<B: BV>(
            value: &Val<B>,
            parent_json: Option<&Value>,
            shared: &SharedState<B>,
            fields: &[Field],
            out: &mut Vec<Option<Exp<Sym>>>,
        ) {
            match value {
                Val::Struct(struct_fields) => {
                    let mut sorted = struct_fields.iter().collect::<Vec<_>>();
                    sorted.sort_by_key(|(n, _)| **n);
                    let obj = parent_json.and_then(|v| v.get("struct")).and_then(Value::as_object);
                    for (field_name, field_val) in sorted {
                        let decoded = zencode::decode(shared.symtab.to_str(*field_name));
                        collect_leaves(field_val, obj.and_then(|o| o.get(&decoded)), shared, fields, out);
                    }
                }
                Val::Ctor(n, inner) => {
                    let decoded = zencode::decode(shared.symtab.to_str(*n));
                    let sub = parent_json
                        .filter(|v| v.get("ctor").and_then(Value::as_str) == Some(decoded.as_str()))
                        .and_then(|v| v.get("value"));
                    collect_leaves(inner, sub, shared, fields, out);
                }
                Val::SymbolicCtor(_, possibilities) => {
                    let matched_ctor = parent_json
                        .and_then(|v| v.get("ctor"))
                        .and_then(Value::as_str)
                        .and_then(|s| shared.symtab.get(&zencode::encode(s)))
                        .filter(|n| possibilities.contains_key(n));
                    out.push(matched_ctor.map(|n| n.to_smt()));
                    let mut sorted = possibilities.iter().collect::<Vec<_>>();
                    sorted.sort_by_key(|(n, _)| **n);
                    for (ctor, payload) in sorted {
                        let sub =
                            (matched_ctor == Some(*ctor)).then(|| parent_json.and_then(|v| v.get("value"))).flatten();
                        collect_leaves(payload, sub, shared, fields, out);
                    }
                }
                Val::Vector(items) | Val::List(items) => {
                    let key = if matches!(value, Val::Vector(_)) { "vector" } else { "list" };
                    let arr = parent_json.and_then(|v| v.get(key)).and_then(Value::as_array);
                    for (i, item) in items.iter().enumerate() {
                        collect_leaves(item, arr.and_then(|a| a.get(i)), shared, fields, out);
                    }
                }
                Val::Guarded(_, values) => {
                    out.push(None);
                    collect_leaves(&values.0, parent_json, shared, fields, out);
                    collect_leaves(&values.1, parent_json, shared, fields, out);
                }
                _ if !value.symbolic_variables().is_empty() => {
                    let idx = out.len();
                    let pref = parent_json.and_then(|j| leaf_json_to_exp(&fields[idx].ty, j, shared));
                    out.push(pref);
                }
                _ => (),
            }
        }

        let mut out = Vec::with_capacity(self.schema.fields.len());
        for (name, value) in &path.pre {
            if name == "$encoding" {
                continue;
            }
            collect_leaves(value, parent.pre_registers.get(name), shared, &self.schema.fields, &mut out);
        }
        let concrete_bytes: Vec<u8> =
            parent.pre_memory.iter().filter_map(|cell| (cell.bytes == 1).then_some(cell.value)?).collect();
        let mut byte_cursor = 0usize;
        for event in &path.memory {
            if let Event::ReadMem { value, bytes, .. } = event {
                if !value.symbolic_variables().is_empty() {
                    let idx = out.len();
                    let count = *bytes as usize;
                    let pref = if count > 0
                        && byte_cursor + count <= concrete_bytes.len()
                        && self.schema.fields[idx].ty == Ty::BitVec(*bytes * 8)
                    {
                        let mut bv = Vec::with_capacity(count * 8);
                        for &byte in &concrete_bytes[byte_cursor..byte_cursor + count] {
                            for bit in 0..8 {
                                bv.push((byte >> bit) & 1 != 0);
                            }
                        }
                        byte_cursor += count;
                        Some(if bv.len() <= 64 {
                            bits64(bv.iter().rev().fold(0, |n, &bit| (n << 1) | u64::from(bit)), bv.len() as u32)
                        } else {
                            Exp::Bits(bv)
                        })
                    } else {
                        None
                    };
                    out.push(pref);
                }
            }
        }
        assert_eq!(out.len(), self.schema.fields.len(), "父样本字段提取数量必须与目标路径字段表一致");
        out
    }

    fn generate_cross_path_inner(
        &mut self,
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        parent: &Sample,
        target: GuardTarget<'_>,
        random: &mut impl FnMut() -> u64,
        mut finish: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<Option<CrossPathMutation>, ExecError> {
        assert!(Arc::ptr_eq(&self.solver_identity, solver.identity()), "变异器必须复用创建时的求解器");
        assert_eq!(solver.transaction_depth(), 0);
        assert!(!matches!(path.terminal, Terminal::ExecutionError { .. }), "不可执行路径不能参与变异");
        let parent_started = Instant::now();
        let parent_prefs = self.extract_parent_preferences(path, shared, parent);
        QUERY_PROFILE.with(|p| p.borrow_mut().parent_seconds = parent_started.elapsed().as_secs_f64());

        let field_eq_exp = |field: &Field, val: &Exp<Sym>| -> Exp<Sym> {
            let eq = Exp::Eq(Box::new(field.expression.clone()), Box::new(val.clone()));
            if matches!(field.active, Exp::Bool(true)) {
                eq
            } else {
                Exp::Or(Box::new(Exp::Not(Box::new(field.active.clone()))), Box::new(eq))
            }
        };

        let mut base_unconstrained = Vec::new();
        let mut base_non_mutable_constrained = Vec::new();
        let mut base_mutable_constrained = Vec::new();
        for (i, pref) in parent_prefs.iter().enumerate() {
            if pref.is_none() {
                continue;
            }
            let field = &self.schema.fields[i];
            if !field.mutable && field.atoms.iter().all(|a| a.is_disjoint(&self.schema.constrained_atoms)) {
                base_unconstrained.push(i);
            } else if !field.mutable {
                base_non_mutable_constrained.push(i);
            } else {
                base_mutable_constrained.push(i);
            }
        }
        for i in (1..base_mutable_constrained.len()).rev() {
            let j = (random() % (i as u64 + 1)) as usize;
            base_mutable_constrained.swap(i, j);
        }

        loop {
            let Some((target_gv, remaining_sym)) = self.resolve_guard_target(solver, target.clone(), random)? else {
                return Ok(None);
            };
            let mut condition = Exp::Var(remaining_sym);
            // `resolve_guard_target` 返回前最后一次查询已对 `remaining_sym` 返回 SAT。
            let mut model_valid = !self.prefer_witness(solver, &mut condition)?;

            let mut accepted_parent = vec![false; self.schema.fields.len()];
            let mut non_mutable_constrained = base_non_mutable_constrained.clone();

            if !base_unconstrained.is_empty() {
                let trial = conjunction(
                    std::iter::once(condition.clone()).chain(
                        base_unconstrained
                            .iter()
                            .map(|&i| field_eq_exp(&self.schema.fields[i], parent_prefs[i].as_ref().unwrap())),
                    ),
                );
                if query(solver, &trial)? {
                    condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                    model_valid = true;
                    for &i in &base_unconstrained {
                        accepted_parent[i] = true;
                    }
                } else {
                    model_valid = false;
                    non_mutable_constrained.extend_from_slice(&base_unconstrained);
                }
            }

            let mut soft_order = non_mutable_constrained;
            soft_order.extend_from_slice(&base_mutable_constrained);
            if !soft_order.is_empty() {
                let all_trial = conjunction(std::iter::once(condition.clone()).chain(
                    soft_order.iter().map(|&i| field_eq_exp(&self.schema.fields[i], parent_prefs[i].as_ref().unwrap())),
                ));
                if query(solver, &all_trial)? {
                    condition = Exp::Var(solver.define_const(all_trial, SourceLoc::unknown()));
                    model_valid = true;
                    for &i in &soft_order {
                        accepted_parent[i] = true;
                    }
                } else {
                    model_valid = false;
                    fn accept_chunk<B: BV>(
                        slice: &[usize],
                        min_granularity: usize,
                        fields: &[Field],
                        prefs: &[Option<Exp<Sym>>],
                        solver: &mut Solver<B>,
                        condition: &mut Exp<Sym>,
                        accepted: &mut [bool],
                        model_valid: &mut bool,
                        field_eq_exp: &impl Fn(&Field, &Exp<Sym>) -> Exp<Sym>,
                    ) -> Result<(), ExecError> {
                        if slice.is_empty() {
                            return Ok(());
                        }
                        let trial = conjunction(
                            std::iter::once(condition.clone())
                                .chain(slice.iter().map(|&i| field_eq_exp(&fields[i], prefs[i].as_ref().unwrap()))),
                        );
                        if query(solver, &trial)? {
                            *condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                            *model_valid = true;
                            for &i in slice {
                                accepted[i] = true;
                            }
                            return Ok(());
                        }
                        *model_valid = false;
                        if slice.len() <= min_granularity {
                            return Ok(());
                        }
                        let (left, right) = slice.split_at(slice.len() / 2);
                        accept_chunk(
                            left,
                            min_granularity,
                            fields,
                            prefs,
                            solver,
                            condition,
                            accepted,
                            model_valid,
                            field_eq_exp,
                        )?;
                        accept_chunk(
                            right,
                            min_granularity,
                            fields,
                            prefs,
                            solver,
                            condition,
                            accepted,
                            model_valid,
                            field_eq_exp,
                        )
                    }
                    let min_granularity = if soft_order.len() <= 24 { 1 } else { 2 };
                    let chunk_size = if soft_order.len() <= 24 { 8 } else { 16 };
                    for chunk in soft_order.chunks(chunk_size) {
                        accept_chunk(
                            chunk,
                            min_granularity,
                            &self.schema.fields,
                            &parent_prefs,
                            solver,
                            &mut condition,
                            &mut accepted_parent,
                            &mut model_valid,
                            &field_eq_exp,
                        )?;
                    }
                }
            }

            if !model_valid {
                assert!(query(solver, &condition)?, "软父态松弛必须保持可满足性");
                model_valid = true;
            }
            #[cfg(feature = "fuzz-structured-mut")]
            let (baseline_values, baseline_active) = {
                let mut model = Model::new(solver);
                model.set_complete_model(true);
                let values = self
                    .schema
                    .fields
                    .iter()
                    .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                    .collect::<Result<Vec<_>, _>>()?;
                let active = self
                    .schema
                    .fields
                    .iter()
                    .map(|f| model.get_exp(&f.active).map(|v| matches!(v.unwrap_exp(), Exp::Bool(true))))
                    .collect::<Result<Vec<_>, _>>()?;
                (values, active)
            };
            #[cfg(not(feature = "fuzz-structured-mut"))]
            let baseline_active = {
                let mut model = Model::new(solver);
                model.set_complete_model(true);
                self.schema
                    .fields
                    .iter()
                    .map(|f| model.get_exp(&f.active).map(|v| matches!(v.unwrap_exp(), Exp::Bool(true))))
                    .collect::<Result<Vec<_>, _>>()?
            };

            // 对至多 2 个随机选中的开放可变字段施加轻量结构化/单字节多样化偏好（上限 4 次 SAT 试探），
            // 避免对耦合的 64 位页表项/浮点操作数逐 8-bit 分桶反解造成数十次退化求解查询。
            let mut open_mutable: Vec<usize> = self
                .schema
                .fields
                .iter()
                .enumerate()
                .filter(|&(i, f)| !accepted_parent[i] && f.mutable && baseline_active[i])
                .map(|(i, _)| i)
                .collect();
            for idx in (1..open_mutable.len()).rev() {
                let j = (random() % (idx as u64 + 1)) as usize;
                open_mutable.swap(idx, j);
            }
            for &i in open_mutable.iter().take(2) {
                let field = &self.schema.fields[i];
                match field.ty {
                    Ty::BitVec(width) if width > 0 => {
                        #[allow(unused_mut)]
                        let mut diversified = false;
                        #[cfg(feature = "fuzz-structured-mut")]
                        {
                            if self.structured_mut_enabled() {
                                if let Some(preferred_exp) = structured_bitvec_preference(
                                    width,
                                    i,
                                    &self.schema.fields,
                                    &baseline_values,
                                    &baseline_active,
                                    random,
                                ) {
                                    let trial = conjunction([
                                        condition.clone(),
                                        Exp::Eq(Box::new(field.expression.clone()), Box::new(preferred_exp)),
                                    ]);
                                    if query(solver, &trial)? {
                                        condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                                        model_valid = true;
                                        diversified = true;
                                    } else {
                                        model_valid = false;
                                    }
                                }
                            }
                        }
                        if !diversified {
                            let num_buckets = width.div_ceil(8);
                            let bucket_idx = (random() as u32) % num_buckets;
                            let lo = bucket_idx * 8;
                            let hi = (lo + 8).min(width);
                            let slice_w = hi - lo;
                            let pref_val = random() & ((1u64 << slice_w) - 1);
                            let slice_eq = Exp::Eq(
                                Box::new(Exp::Extract(hi - 1, lo, Box::new(field.expression.clone()))),
                                Box::new(bits64(pref_val, slice_w)),
                            );
                            let trial = conjunction([condition.clone(), slice_eq]);
                            if query(solver, &trial)? {
                                condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                                model_valid = true;
                            } else {
                                model_valid = false;
                            }
                        }
                    }
                    Ty::Bool => {
                        let preference =
                            Exp::Eq(Box::new(field.expression.clone()), Box::new(Exp::Bool(random() & 1 != 0)));
                        let trial = conjunction([condition.clone(), preference]);
                        if query(solver, &trial)? {
                            condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                            model_valid = true;
                        } else {
                            model_valid = false;
                        }
                    }
                    Ty::Enum(enum_id) => {
                        let count = shared.type_info.enums[&enum_id.to_name()].len();
                        if count > 0 {
                            let pick = (random() as usize) % count;
                            let value = Exp::Enum(crate::smt::EnumMember { enum_id, member: pick });
                            let trial = conjunction([
                                condition.clone(),
                                Exp::Eq(Box::new(field.expression.clone()), Box::new(value)),
                            ]);
                            if query(solver, &trial)? {
                                condition = Exp::Var(solver.define_const(trial, SourceLoc::unknown()));
                                model_valid = true;
                            } else {
                                model_valid = false;
                            }
                        }
                    }
                    _ => (),
                }
            }

            if !model_valid {
                assert!(query(solver, &condition)?, "取值偏好不得破坏可满足性");
            }
            let materialize_started = Instant::now();
            let mut model = Model::new(solver);
            model.set_complete_model(true);
            let values = self
                .schema
                .fields
                .iter()
                .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                .collect::<Result<Vec<_>, _>>()?;
            let active = self
                .schema
                .fields
                .iter()
                .map(|field| model.get_exp(&field.active).map(|value| matches!(value.unwrap_exp(), Exp::Bool(true))))
                .collect::<Result<Vec<_>, _>>()?;
            let mut changes = Vec::new();
            for (i, field) in self.schema.fields.iter().enumerate() {
                if !active[i] {
                    continue;
                }
                match &parent_prefs[i] {
                    Some(prev) if values[i] != *prev => {
                        changes.push(json!({"field":field.name,"before":format!("{prev:?}"),"after":format!("{:?}",values[i]),"cross_path":true}));
                    }
                    None if field.mutable => {
                        changes.push(json!({"field":field.name,"before":Value::Null,"after":format!("{:?}",values[i]),"cross_path":true}));
                    }
                    _ => (),
                }
            }
            let mode = if self.schema.records.is_empty() { "fork" } else { "merge" };
            let mut sample = path.materialize(&mut model, shared, mode, parent.path_signature, None)?;
            finish(&mut sample, &mut model)?;
            drop(model);
            QUERY_PROFILE.with(|p| p.borrow_mut().materialize_seconds = materialize_started.elapsed().as_secs_f64());

            if self.try_commit_projection(solver, &target_gv, values, active) {
                return Ok(Some(CrossPathMutation { sample, changes, guard_vector: target_gv }));
            }
        }
    }
}
