//! 在规范守卫约束下生成输入；复用样本绑定、具体化及枚举器的按位依赖。
use super::*;
use crate::executor::merge_record::{context, guard_order, model_guards, Atoms, Support};
use crate::smt::smtlib::{bits64, Def, Ty};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;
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
#[derive(Default)]
pub struct MutationHistory {
    by_target: BTreeMap<String, Vec<Projection>>,
}

type Projection = Box<[(Exp<Sym>, bool)]>;

#[cfg(test)]
impl MutationHistory {
    pub(super) fn projections(&self, target: &str) -> &[Projection] {
        &self.by_target[target]
    }
}

struct History {
    remaining: Sym,
    unseen: Vec<Option<Sym>>,
    generated: usize,
}

impl History {
    // 新生成与重放必须使用同一套完整输入阻断和字段级偏好。
    fn block<B: BV>(
        &mut self,
        solver: &mut Solver<B>,
        fields: &[Field],
        groups: &[Vec<usize>],
        projection: &Projection,
    ) {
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
        self.remaining = solver
            .define_const(conjunction([Exp::Var(self.remaining), Exp::Not(Box::new(same))]), SourceLoc::unknown());
        for (index, field) in fields.iter().enumerate().filter(|(_, field)| field.mutable) {
            let different = different(field.expression.clone(), value(index).0.clone());
            let unseen = match self.unseen[index] {
                Some(previous) => conjunction([Exp::Var(previous), different]),
                None => different,
            };
            self.unseen[index] = Some(solver.define_const(unseen, SourceLoc::unknown()));
        }
        self.generated += 1;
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

/// 增量阻断历史中的符号只在创建变异器的求解器实例中有效。
pub struct PathMutator<B: BV> {
    pub profile: MutationProfile,
    #[cfg(feature = "fuzz-ablation")]
    pub structured_bitvec: bool,
    solver_identity: Arc<()>,
    fields: Vec<Field>,
    guards: Vec<Exp<Sym>>,
    guard_atoms: Vec<Atoms>,
    constraints: Vec<Atoms>,
    fields_by_name: Vec<Vec<usize>>,
    history: BTreeMap<String, History>,
    persistent: MutationHistory,
    records: Vec<super::super::RegionMergeRecord<B>>,
    order: Vec<usize>,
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
    pub fn new(path: &SamplePath<B>, solver: &Solver<B>, records: &[super::super::RegionMergeRecord<B>]) -> Self {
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
    ) -> Self {
        let mut definitions = HashMap::new();
        let mut types = HashMap::new();
        let mut assertions = Vec::new();
        for event in solver.trace().to_vec().into_iter().rev() {
            if let Event::Smt(def, ..) = event {
                match def {
                    Def::DeclareConst(s, ty) => {
                        types.insert(*s, ty.clone());
                    }
                    Def::DefineConst(s, exp) => {
                        definitions.insert(*s, exp.clone());
                    }
                    Def::Assert(exp) => assertions.push(exp.clone()),
                    _ => (),
                }
            }
        }
        let mut support = Support::new(definitions, types);
        let by_id = records.iter().map(|r| (r.record_id, r)).collect();
        let mut contexts = HashMap::new();
        let mut visiting = HashSet::new();
        let order = guard_order(records);
        let guards = order
            .iter()
            .copied()
            .map(|i| {
                let record = &records[i];
                conjunction([context(record, &by_id, &mut visiting, &mut contexts), Exp::Var(record.condition)])
            })
            .collect::<Vec<_>>();
        let guard_atoms = guards.iter().map(|g| support.collect(g, None)).collect::<Vec<_>>();
        let mut relevant = guard_atoms.iter().flatten().copied().collect::<Atoms>();
        // 同值传递的寄存器不构成被测行为；不靠改写未使用的寄存器制造多样性。
        let outputs = std::iter::once(&path.result)
            .chain(path.post.iter().filter_map(|(name, value)| (path.pre.get(name) != Some(value)).then_some(value)));
        for value in outputs {
            for symbol in value.symbolic_variables() {
                relevant.extend(support.collect(&Exp::Var(symbol), None));
            }
        }
        for event in &path.memory {
            let values = match event {
                Event::ReadMem { address, .. } => vec![address],
                Event::WriteMem { address, data, .. } => vec![address, data],
                _ => panic!("变异路径只允许访存事件"),
            };
            for value in values {
                for symbol in value.symbolic_variables() {
                    relevant.extend(support.collect(&Exp::Var(symbol), None));
                }
            }
        }
        let constraints = assertions.iter().map(|e| support.collect(e, None)).filter(|s| !s.is_empty()).collect();
        let mut values = Vec::new();
        fn leaves<B: BV>(
            name: String,
            value: &Val<B>,
            active: Exp<Sym>,
            deduplicate: bool,
            out: &mut Vec<(String, Exp<Sym>, Exp<Sym>, bool)>,
            shared_name: impl Fn(crate::ir::Name) -> String + Copy,
        ) {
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
                        );
                    }
                }
                Val::Ctor(n, value) => {
                    leaves(format!("{name}.{}", shared_name(*n)), value, active, deduplicate, out, shared_name)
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
                        );
                    }
                }
                Val::Vector(values) | Val::List(values) => {
                    for (i, value) in values.iter().enumerate() {
                        leaves(format!("{name}[{i}]"), value, active.clone(), deduplicate, out, shared_name);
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
                    );
                    leaves(
                        name,
                        &values.1,
                        conjunction([active, Exp::Not(Box::new(Exp::Var(*guard)))]),
                        true,
                        out,
                        shared_name,
                    );
                }
                _ if !value.symbolic_variables().is_empty() => out.push((
                    name,
                    smt_value(value, SourceLoc::unknown()).expect("变异前态必须支持 SMT 等式"),
                    active,
                    deduplicate,
                )),
                _ => (),
            }
        }
        // 结构字段使用 IR 名字编号；路径内稳定，JSON 同时保留完整寄存器字段。
        for (name, value) in &path.pre {
            if name == "$encoding" {
                continue;
            }
            leaves(format!("pre.{name}"), value, Exp::Bool(true), true, &mut values, |n| n.to_string());
        }
        for (i, event) in path.memory.iter().enumerate() {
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
        let type_context = solver_type_context(solver);
        let mut fields: Vec<_> = values
            .into_iter()
            .map(|(name, expression, active, deduplicate)| {
                let ty = expression.infer(&type_context, &HashMap::new()).expect("变异字段必须有确定的 SMT 类型");
                let atoms: Vec<_> = match ty {
                    Ty::BitVec(w) => (0..w).map(|bit| support.collect(&expression, Some((bit, bit)))).collect(),
                    _ => vec![support.collect(&expression, None)],
                };
                let mutable = name.starts_with("read.") || atoms.iter().any(|a| !a.is_disjoint(&relevant));
                Field { name, expression, active, deduplicate, ty, atoms, mutable, projection_index: None }
            })
            .collect();
        let mut fields_by_name = BTreeMap::<&str, Vec<usize>>::new();
        for (index, field) in fields.iter().enumerate().filter(|(_, field)| field.deduplicate) {
            fields_by_name.entry(&field.name).or_default().push(index);
        }
        let fields_by_name: Vec<_> = fields_by_name.into_values().collect();
        // 单一不可变字段不参与阻断。异宽同名分支即使不可变，也要记录当时活动的类型。
        let mut projected: Vec<_> = fields.iter().map(|field| field.mutable).collect();
        for group in fields_by_name.iter().filter(|group| group.len() > 1) {
            for &index in group {
                projected[index] = true;
            }
        }
        for (slot, (field, _)) in fields.iter_mut().zip(projected).filter(|(_, keep)| *keep).enumerate() {
            field.projection_index = Some(slot);
        }
        Self {
            persistent,
            profile: MutationProfile::default(),
            #[cfg(feature = "fuzz-ablation")]
            structured_bitvec: true,
            solver_identity: Arc::clone(solver.identity()),
            fields_by_name,
            fields,
            guards,
            guard_atoms,
            constraints,
            history: BTreeMap::new(),
            records: records.to_vec(),
            order,
        }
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
        QUERY_PROFILE.with(|p| *p.borrow_mut() = MutationProfile::default());
        let started = Instant::now();
        let result = self.generate_inner(path, solver, shared, parent, target, neighbor, random);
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
    ) -> Result<MutationOutcome, ExecError> {
        assert!(Arc::ptr_eq(&self.solver_identity, solver.identity()), "变异器必须复用创建时的求解器");
        assert_eq!(solver.transaction_depth(), 0);
        assert_eq!(target.len(), self.guards.len(), "目标守卫长度与路径不同");
        let parent_started = Instant::now();
        let tx = solver.start_transaction();
        let baseline = (|| {
            assert!(path.bind(solver, shared, parent)?, "父 corpus entry 必须被原路径接纳");
            let mut model = Model::new(solver);
            model.set_complete_model(true);
            let values = self
                .fields
                .iter()
                .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                .collect::<Result<Vec<_>, _>>()?;
            let active = self
                .fields
                .iter()
                .map(|f| model.get_exp(&f.active).map(|v| matches!(v.unwrap_exp(), Exp::Bool(true))))
                .collect::<Result<Vec<_>, _>>()?;
            let parent_vector = model_guards(&mut model, &self.records, &self.order)?.values;
            Ok::<_, ExecError>((values, active, parent_vector))
        })();
        solver.rollback_transaction(tx);
        let (baseline, active, parent_vector) = baseline?;
        QUERY_PROFILE.with(|p| p.borrow_mut().parent_seconds = parent_started.elapsed().as_secs_f64());
        let structured_enabled = self.structured_mut_enabled();
        let generated = self.persistent.by_target.entry(target.into()).or_default();
        let history = self.history.entry(target.into()).or_insert_with(|| {
            let class = conjunction(self.guards.iter().zip(target.bytes()).map(|(guard, bit)| match bit {
                b'1' => guard.clone(),
                b'0' => Exp::Not(Box::new(guard.clone())),
                _ => panic!("目标守卫只能取 0 或 1"),
            }));
            let mut history = History {
                remaining: solver.define_const(class, SourceLoc::unknown()),
                unseen: vec![None; self.fields.len()],
                generated: 0,
            };
            for projection in generated.iter() {
                history.block(solver, &self.fields, &self.fields_by_name, projection);
            }
            history
        });
        let mut candidates = Vec::new();
        if neighbor {
            assert!(parent_vector.iter().zip(target.bytes()).any(|(a, b)| *a != (b == b'1')), "形态 B 必须改变目标类");
            let mut affected = Atoms::new();
            for (i, bit) in target.bytes().enumerate() {
                if parent_vector[i] != (bit == b'1') {
                    affected.extend(self.guard_atoms[i].iter().copied());
                }
            }
            loop {
                let before = affected.len();
                for constraint in &self.constraints {
                    if !constraint.is_disjoint(&affected) {
                        affected.extend(constraint.iter().copied());
                    }
                }
                if affected.len() == before {
                    break;
                }
            }
            let masks = self
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    f.atoms.iter().map(|atoms| !active[i] || !atoms.is_disjoint(&affected)).collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            candidates.push((None, masks));
            // 优先保住父值；若其他守卫把输入关联起来，再放开这些关联位。
            // 例如目标只翻转 x 的守卫，但保持 x == y 也要求允许 y 改变。
            let mut expanded = affected.clone();
            loop {
                let before = expanded.len();
                for constraint in self.constraints.iter().chain(&self.guard_atoms) {
                    if !constraint.is_disjoint(&expanded) {
                        expanded.extend(constraint.iter().copied());
                    }
                }
                if expanded.len() == before {
                    break;
                }
            }
            let masks = self
                .fields
                .iter()
                .enumerate()
                .map(|(i, field)| {
                    field.atoms.iter().map(|atoms| !active[i] || !atoms.is_disjoint(&expanded)).collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            if masks != candidates[0].1 {
                candidates.push((None, masks));
            }
        } else {
            assert!(parent_vector.iter().zip(target.bytes()).all(|(a, b)| *a == (b == b'1')), "形态 A 必须固定父类");
            for (i, field) in self.fields.iter().enumerate() {
                if !active[i] || !field.mutable {
                    continue;
                }
                if let Ty::BitVec(width) = field.ty {
                    for lo in (0..width).step_by(8) {
                        let hi = (lo + 8).min(width);
                        if field.atoms[lo as usize..hi as usize].iter().all(BTreeSet::is_empty) {
                            continue;
                        }
                        let mut masks = self.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                        masks[i][lo as usize..hi as usize].fill(true);
                        candidates.push((Some(i), masks));
                    }
                    // 对宽位向量增加整字段候选，使类内变异能以稳定概率一步跳至跨字段别名或结构化边界值。
                    // 严格受编译期 fuzz-structured-mut 与运行时 structured_bitvec 双重门控保护。
                    if structured_enabled && width > 8 && field.atoms.iter().any(|a| !a.is_empty()) {
                        let mut masks = self.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                        for (b, atoms) in field.atoms.iter().enumerate() {
                            if !atoms.is_empty() {
                                masks[i][b] = true;
                            }
                        }
                        let copies = ((width / 32) as usize).clamp(2, 4);
                        for _ in 0..copies {
                            candidates.push((Some(i), masks.clone()));
                        }
                    }
                } else if matches!(baseline[i], Exp::Bool(_) | Exp::Enum(_)) {
                    let mut masks = self.fields.iter().map(|f| vec![false; f.atoms.len()]).collect::<Vec<_>>();
                    masks[i][0] = true;
                    candidates.push((Some(i), masks));
                }
            }
            for i in (1..candidates.len()).rev() {
                let j = (random() % (i as u64 + 1)) as usize;
                candidates.swap(i, j);
            }
        }
        for (selected, masks) in candidates {
            let mut conditions = vec![Exp::Var(history.remaining)];
            if let Some(i) = selected {
                conditions.push(different(self.fields[i].expression.clone(), baseline[i].clone()));
            }
            for (i, field) in self.fields.iter().enumerate() {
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
                        let fixed_value = Exp::Bits((0..width as usize).map(|b| !mask[b] && parent_bits[b]).collect());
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
            if let Some(unseen) = selected.and_then(|index| history.unseen[index]) {
                let preferred = conjunction([condition.clone(), Exp::Var(unseen)]);
                if query(solver, &preferred)? {
                    condition = Exp::Var(solver.define_const(preferred, SourceLoc::unknown()));
                } else if !query(solver, &condition)? {
                    continue;
                }
            } else if !query(solver, &condition)? {
                continue;
            }
            // 固定全部活动输入的自由位，消除求解器模型偏好的不确定性。
            for (i, field) in self.fields.iter().enumerate() {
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
                            if let Some(preferred_exp) =
                                structured_bitvec_preference(width, i, &self.fields, &baseline, &active, random)
                            {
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
                            if !query(solver, &conjunction([condition.clone(), Exp::Not(Box::new(fixed.clone()))]))? {
                                QUERY_PROFILE.with(|p| p.borrow_mut().fixed_buckets += 1);
                                condition = Exp::Var(
                                    solver.define_const(conjunction([condition, fixed]), SourceLoc::unknown()),
                                );
                                continue;
                            }
                            for choice in choices {
                                let trial = conjunction([condition.clone(), choice.clone()]);
                                let accepted = if query(solver, &trial)? { choice } else { Exp::Not(Box::new(choice)) };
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
                            condition =
                                Exp::Var(solver.define_const(conjunction([condition, accepted]), SourceLoc::unknown()));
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
                            condition =
                                Exp::Var(solver.define_const(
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
                .fields
                .iter()
                .map(|f| model.get_exp(&f.expression).map(|v| v.unwrap_exp()))
                .collect::<Result<Vec<_>, _>>()?;
            let active = self
                .fields
                .iter()
                .map(|field| model.get_exp(&field.active).map(|value| matches!(value.unwrap_exp(), Exp::Bool(true))))
                .collect::<Result<Vec<_>, _>>()?;
            let mut changes = Vec::new();
            for (i, field) in self.fields.iter().enumerate() {
                if active[i] && values[i] != baseline[i] {
                    changes.push(json!({"field":field.name,"before":format!("{:?}",baseline[i]),"after":format!("{:?}",values[i]),"opened_bits":masks[i].iter().enumerate().filter_map(|(b,v)|v.then_some(b)).collect::<Vec<_>>()}));
                }
            }
            let sample = path.materialize(&mut model, shared, "merge", parent.path_signature, None)?;
            drop(model);
            QUERY_PROFILE.with(|p| p.borrow_mut().materialize_seconds = materialize_started.elapsed().as_secs_f64());
            let projection = self
                .fields
                .iter()
                .zip(values)
                .zip(active)
                .filter_map(|((field, value), active)| field.projection_index.map(|_| (value, active)))
                .collect::<Projection>();
            history.block(solver, &self.fields, &self.fields_by_name, &projection);
            generated.push(projection);
            return Ok(MutationOutcome::Mutated(Mutation { sample, changes }));
        }
        let reason = if !neighbor && history.generated == 0 {
            let mutable_diffs: Vec<Exp<Sym>> = self
                .fields
                .iter()
                .enumerate()
                .filter(|(i, f)| active[*i] && f.mutable)
                .map(|(i, f)| {
                    Exp::And(
                        Box::new(f.active.clone()),
                        Box::new(different(f.expression.clone(), baseline[i].clone())),
                    )
                })
                .collect();
            if mutable_diffs.is_empty() {
                ExhaustionReason::ZeroDegreesOfFreedom
            } else {
                let any_alt = mutable_diffs
                    .into_iter()
                    .reduce(|acc, e| Exp::Or(Box::new(acc), Box::new(e)))
                    .unwrap();
                let full_alt = conjunction([Exp::Var(history.remaining), any_alt]);
                if query(solver, &full_alt)? {
                    ExhaustionReason::LocalCandidatesExhausted
                } else {
                    ExhaustionReason::ZeroDegreesOfFreedom
                }
            }
        } else {
            ExhaustionReason::HistoryExhausted
        };
        Ok(MutationOutcome::Exhausted(reason))
    }
}

fn solver_type_context<B: BV>(solver: &Solver<B>) -> HashMap<Sym, Ty> {
    let mut types = HashMap::new();
    let mut functions = HashMap::new();
    for event in solver.trace().to_vec().into_iter().rev() {
        if let Event::Smt(def, ..) = event {
            match def {
                Def::DeclareConst(s, ty) => {
                    types.insert(*s, ty.clone());
                }
                Def::DeclareFun(s, args, ret) => {
                    functions.insert(*s, (args.clone(), ret.clone()));
                }
                Def::DefineConst(s, e) => {
                    types.insert(*s, e.infer(&types, &functions).expect("路径表达式类型必须完整"));
                }
                _ => (),
            }
        }
    }
    types
}
