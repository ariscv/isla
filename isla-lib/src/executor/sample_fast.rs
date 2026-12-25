//! 快档只使用当前路径的静态充分条件，不读取历史证明或输入期望。
use super::super::program_control;
use super::*;
use crate::smt::smtlib::Def;
use ahash::{HashMap, HashMapExt, HashSet, HashSetExt};

#[derive(Clone, Serialize)]
pub struct FastFacts {
    proof_version: Option<u32>,
    pub(super) guard_unique: bool,
    pub(super) post_unique: bool,
    simple_pre: bool,
}

/// 返回的布尔式表示：在该条件下，表达式由完整前态唯一决定。
/// 活动读取还要求地址和活动条件本身已确定；不把未活动的自由读值算作输入。
struct Dependencies<'solver, 'ctx, B: BV> {
    solver: &'solver mut Solver<'ctx, B>,
    definitions: HashMap<Sym, Exp<Sym>>,
    inputs: HashSet<Sym>,
    reads: HashMap<Sym, Vec<(Exp<Sym>, Exp<Sym>)>>,
    cache: HashMap<Sym, Exp<Sym>>,
    visiting: HashSet<Sym>,
}

fn and(a: Exp<Sym>, b: Exp<Sym>) -> Exp<Sym> {
    Exp::And(Box::new(a), Box::new(b)).eval()
}
fn implies(a: Exp<Sym>, b: Exp<Sym>) -> Exp<Sym> {
    Exp::Or(Box::new(Exp::Not(Box::new(a))), Box::new(b)).eval()
}

impl<B: BV> Dependencies<'_, '_, B> {
    fn symbol(&mut self, root: Sym) -> Result<Exp<Sym>, ExecError> {
        // 定义按后序处理。回边在当前证明中按未确定处理，不沿定义链递归。
        let mut pending = vec![(root, false)];
        while let Some((symbol, finish)) = pending.pop() {
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if self.inputs.contains(&symbol) || self.cache.contains_key(&symbol) {
                continue;
            }
            if !finish {
                if !self.visiting.insert(symbol) {
                    continue;
                }
                pending.push((symbol, true));
                for expr in self
                    .definitions
                    .get(&symbol)
                    .into_iter()
                    .chain(self.reads.get(&symbol).into_iter().flatten().flat_map(|(a, c)| [a, c]))
                {
                    pending.extend(expr.variables().into_iter().map(|v| (v, false)));
                }
                continue;
            }
            let mut proof =
                self.definitions.get(&symbol).map(|e| self.resolved(e)).transpose()?.unwrap_or(Exp::Bool(false));
            for (addr, commit) in self.reads.get(&symbol).into_iter().flatten() {
                let condition = and(self.resolved(commit)?, and(commit.clone(), self.resolved(addr)?));
                proof = Exp::Or(Box::new(proof), Box::new(condition)).eval();
            }
            self.visiting.remove(&symbol);
            let proof = match proof {
                Exp::Bool(_) | Exp::Var(_) => proof,
                other => Exp::Var(self.solver.define_const(other, SourceLoc::unknown())),
            };
            self.cache.insert(symbol, proof);
        }
        Ok(self.known(root))
    }

    fn known(&self, symbol: Sym) -> Exp<Sym> {
        if self.inputs.contains(&symbol) {
            Exp::Bool(true)
        } else {
            self.cache.get(&symbol).cloned().unwrap_or(Exp::Bool(false))
        }
    }

    fn resolved(&self, exp: &Exp<Sym>) -> Result<Exp<Sym>, ExecError> {
        exp.try_fold(|node, mut args| {
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            Ok(match node {
                Exp::Var(symbol) => self.known(*symbol),
                Exp::Ite(condition, ..) => {
                    let known = args.next().unwrap();
                    let arms =
                        Exp::Ite(condition.clone(), Box::new(args.next().unwrap()), Box::new(args.next().unwrap()))
                            .eval();
                    and(known, arms)
                }
                Exp::And(a, _) => and(args.next().unwrap(), implies((**a).clone(), args.next().unwrap())),
                Exp::Or(a, _) => and(args.next().unwrap(), implies(Exp::Not(a.clone()), args.next().unwrap())),
                Exp::App(..)
                | Exp::FPUnary(..)
                | Exp::FPBinary(..)
                | Exp::FPRoundingUnary(..)
                | Exp::FPRoundingBinary(..)
                | Exp::FPfma(..) => Exp::Bool(false),
                _ => conjunction(args),
            })
        })
    }

    fn exp(&mut self, exp: &Exp<Sym>) -> Result<Exp<Sym>, ExecError> {
        for symbol in exp.variables() {
            self.symbol(symbol)?;
        }
        self.resolved(exp)
    }

    fn value(&mut self, value: &Val<B>) -> Result<Exp<Sym>, ExecError> {
        crate::smt::smtlib::tree::try_fold(
            value,
            |v| v,
            |v, pending| match v {
                Val::Struct(fields) => fields.values().for_each(|v| pending.push(v)),
                Val::Ctor(_, v) => pending.push(v),
                Val::Vector(values) | Val::List(values) => values.iter().for_each(|v| pending.push(v)),
                Val::Guarded(_, arms) | Val::StringConcat(arms) => {
                    pending.push(&arms.1);
                    pending.push(&arms.0);
                }
                _ => (),
            },
            |v, mut children| {
                if program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                Ok(match v {
                    Val::Struct(_) | Val::Ctor(..) | Val::Vector(_) | Val::List(_) | Val::StringConcat(_) => {
                        conjunction(children)
                    }
                    Val::Guarded(g, _) => {
                        let active = Exp::Ite(
                            Box::new(Exp::Var(*g)),
                            Box::new(children.next().unwrap()),
                            Box::new(children.next().unwrap()),
                        )
                        .eval();
                        let proof = and(self.symbol(*g)?, active);
                        match proof {
                            Exp::Bool(_) | Exp::Var(_) => proof,
                            _ => Exp::Var(self.solver.define_const(proof, SourceLoc::unknown())),
                        }
                    }
                    Val::SymbolicCtor(..) | Val::Poison => Exp::Bool(false),
                    _ => v
                        .symbolic_variables()
                        .into_iter()
                        .try_fold(Exp::Bool(true), |a, symbol| Ok::<_, ExecError>(and(a, self.symbol(symbol)?)))?,
                })
            },
        )
    }
}

impl FastFacts {
    /// 版本 2 同时证明已提交的数据、标签和访问足迹唯一。
    pub const PROOF_VERSION: u32 = 2;
    pub fn is_complete(&self) -> bool {
        self.proof_version == Some(Self::PROOF_VERSION) && self.guard_unique && self.post_unique && self.simple_pre
    }

    pub fn analyze<B: BV>(
        path: &SamplePath<B>,
        solver: &mut Solver<B>,
        records: &[super::super::RegionMergeRecord<B>],
    ) -> Result<Self, ExecError> {
        assert_eq!(solver.transaction_depth(), 0);
        if program_control::stopping() {
            return Err(ExecError::ProgramStopped);
        }
        if matches!(path.terminal, super::Terminal::ExecutionError { .. }) {
            return Ok(Self { proof_version: None, guard_unique: false, post_unique: false, simple_pre: false });
        }

        let mut dependencies = Dependencies {
            solver,
            definitions: HashMap::new(),
            inputs: HashSet::new(),
            reads: HashMap::new(),
            cache: HashMap::new(),
            visiting: HashSet::new(),
        };
        for event in dependencies.solver.trace().to_vec().into_iter().rev() {
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if let Event::Smt(Def::DefineConst(symbol, exp), ..) = event {
                dependencies.definitions.insert(*symbol, exp.clone());
            }
        }
        let mut simple_pre = true;
        let mut pending = path.pre.values().collect::<Vec<_>>();
        while let Some(value) = pending.pop() {
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            match value {
                Val::Guarded(..)
                | Val::SymBits { .. }
                | Val::VectorPrefix { .. }
                | Val::SymbolicCtor(..)
                | Val::Poison => {
                    simple_pre = false;
                    dependencies.inputs.clear();
                    break;
                }
                Val::Struct(fields) => pending.extend(fields.values()),
                Val::Ctor(_, value) => pending.push(value),
                Val::Vector(values) | Val::List(values) => pending.extend(values),
                Val::StringConcat(parts) => pending.extend([&parts.0, &parts.1]),
                _ => value.collect_symbolic_variables(&mut dependencies.inputs),
            }
        }
        for (index, event) in path.memory.iter().enumerate() {
            if program_control::stopping() {
                return Err(ExecError::ProgramStopped);
            }
            if let Event::ReadMem { address, tag_value: Some(Val::Symbolic(symbol)), .. } = event {
                if dependencies.solver.length(*symbol) == Some(1) {
                    dependencies.reads.entry(*symbol).or_default().push((
                        smt_value(address, SourceLoc::unknown())?,
                        path.memory_guards.get(&index).cloned().unwrap_or(Exp::Bool(true)),
                    ));
                }
            }
            if let Event::ReadMem { address, value: Val::Symbolic(symbol), bytes, .. } = event {
                // 只有整个读取值都被绑定时，才能把整个符号作为已知量。
                if dependencies.solver.length(*symbol) == Some(8 * bytes) && *bytes > 0 {
                    dependencies.reads.entry(*symbol).or_default().push((
                        smt_value(address, SourceLoc::unknown())?,
                        path.memory_guards.get(&index).cloned().unwrap_or(Exp::Bool(true)),
                    ));
                }
            }
        }
        let transaction = dependencies.solver.start_transaction();
        let result = (|| {
            let by_id = records.iter().map(|record| (record.record_id, record)).collect();
            let mut contexts = std::collections::HashMap::new();
            let mut visiting = std::collections::HashSet::new();
            let mut guard_condition = Exp::Bool(true);
            for record in records {
                let context = super::super::merge_record::context(record, &by_id, &mut visiting, &mut contexts);
                guard_condition = and(guard_condition, dependencies.exp(&and(context, Exp::Var(record.condition)))?);
            }
            let mut post_condition = dependencies.value(&path.result)?;
            for value in path.post.values() {
                post_condition = and(post_condition, dependencies.value(value)?);
            }
            for guard in path.register_write_guards.values() {
                post_condition = and(post_condition, dependencies.exp(guard)?);
            }
            // 地址、活动条件、数据全部确定，便确定完整触碰范围与按事件顺序覆盖后的内存。
            for (address, data, commit, _) in path.accesses()?.into_iter().chain(path.tag_accesses()?) {
                let active = and(dependencies.exp(&address)?, dependencies.exp(&data)?);
                post_condition = and(post_condition, and(dependencies.exp(&commit)?, implies(commit, active)));
            }
            let solver = &mut *dependencies.solver;
            let mut prove = |condition: Exp<Sym>| -> Result<bool, ExecError> {
                if program_control::stopping() {
                    return Err(ExecError::ProgramStopped);
                }
                match condition.eval() {
                    Exp::Bool(value) => Ok(value),
                    condition => match solver.check_sat_with(&Exp::Not(Box::new(condition)), SourceLoc::unknown()) {
                        SmtResult::Unsat => Ok(true),
                        SmtResult::Sat | SmtResult::Unproven(_) => Ok(false),
                        SmtResult::Error(error) => Err(ExecError::Smt(error)),
                    },
                }
            };
            prove(guard_condition).and_then(|guard_unique| {
                prove(post_condition).map(|post_unique| Self {
                    proof_version: (guard_unique && post_unique && simple_pre).then_some(Self::PROOF_VERSION),
                    guard_unique,
                    post_unique,
                    simple_pre,
                })
            })
        })();
        dependencies.solver.rollback_transaction(transaction);
        result
    }
}

/// 同原 bind 的等式，但只构造表达式，不创建辅助符号或改动求解器。
fn input_equal<B: BV>(
    value: &Val<B>,
    input: &Value,
    shared: &SharedState<B>,
    solver: &mut Solver<B>,
) -> Result<Exp<Sym>, ExecError> {
    if value.is_concrete() {
        return equal(value, input, shared, solver);
    }
    let all = |conditions: Vec<Exp<Sym>>| conditions.into_iter().fold(Exp::Bool(true), and);
    Ok(match value {
        Val::Struct(fields) => {
            let values = input["struct"].as_object().expect("样本结构体必须完整");
            assert_eq!(fields.len(), values.len());
            all(fields
                .iter()
                .map(|(name, value)| {
                    input_equal(value, &values[&zencode::decode(shared.symtab.to_str(*name))], shared, solver)
                })
                .collect::<Result<Vec<_>, _>>()?)
        }
        Val::Vector(values) | Val::List(values) => {
            let name = if matches!(value, Val::Vector(_)) { "vector" } else { "list" };
            let inputs = input[name].as_array().unwrap();
            if inputs.len() != values.len() {
                return Ok(Exp::Bool(false));
            }
            all(values
                .iter()
                .zip(inputs)
                .map(|(v, i)| input_equal(v, i, shared, solver))
                .collect::<Result<Vec<_>, _>>()?)
        }
        Val::Ctor(name, value) => {
            if input["ctor"] != zencode::decode(shared.symtab.to_str(*name)) {
                return Ok(Exp::Bool(false));
            }
            input_equal(value, &input["value"], shared, solver)?
        }
        Val::Symbolic(_) | Val::MixedBits(_) => {
            if input.get("bits").is_some() {
                // 复用完整绑定的位宽检查，避免把异宽位串交给 SMT 等式。
                return equal(value, input, shared, solver);
            }
            let right = smt_value(&decode::<B>(input, shared), SourceLoc::unknown())?;
            Exp::Eq(Box::new(smt_value(value, SourceLoc::unknown())?), Box::new(right))
        }
        _ => unreachable!("快档前态必须已通过形状检查"),
    })
}

impl<B: BV> SamplePath<B> {
    pub fn classify(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        records: &[super::super::RegionMergeRecord<B>],
        signature: u64,
        facts: &FastFacts,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<Option<JudgedSample>, ExecError> {
        Self::legacy_row(self.classify_core(solver, shared, input, records, signature, facts, false, consume)?)
    }

    pub(super) fn classify_core(
        &self,
        solver: &mut Solver<B>,
        shared: &SharedState<B>,
        input: &Sample,
        records: &[super::super::RegionMergeRecord<B>],
        signature: u64,
        facts: &FastFacts,
        strict: bool,
        consume: impl FnMut(&mut Sample, &mut Model<B>) -> Result<(), ExecError>,
    ) -> Result<CertifyOutcome<JudgedSample>, ExecError> {
        if matches!(self.terminal, super::Terminal::ExecutionError { .. }) {
            return self.judge_core(solver, shared, input, records, signature, strict, consume);
        }
        let mut memory = BTreeMap::new();
        let mut functional = true;
        for cell in &input.pre_memory {
            if let Some(byte) = cell.value {
                assert_eq!(cell.bytes, 1, "内部内存单元必须按字节规范化");
                if let Some(previous) = memory.insert(cell.address, byte) {
                    functional &= previous == byte;
                }
            }
        }
        // 整段快档依赖每个读取字节均由入口前态决定。写后的读取由逐字节绑定认证，
        // 包括旧缓存中仍声明快档可用的路径。
        let mut writes = false;
        let reads_after_writes = self.memory.iter().any(|event| {
            writes |= event.is_memory_write();
            writes && event.is_memory_read()
        });
        if !facts.is_complete() || !self.inputs_bound(input) || !functional || reads_after_writes {
            return self.judge_core(solver, shared, input, records, signature, strict, consume);
        }
        if !self.accepts_encoding_input(input) {
            return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
        }
        assert_eq!(solver.transaction_depth(), 0, "快档必须在路径结束后运行");
        let timing = profile::Span::new("fast_bind");
        let mut condition = Exp::Bool(true);
        for (name, value) in &input.pre_registers {
            if let Some(reg) = self.pre.get(name) {
                let eq = input_equal(reg, value, shared, solver)?;
                if eq == Exp::Bool(false) {
                    return Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch));
                }
                condition = and(condition, eq);
            }
        }
        let (valid, covered) = self.read_conditions(solver, input, false)?;
        condition = and(condition, valid);
        if strict
            && covered != Exp::Bool(true)
            && solver
                .check_sat_with(&and(condition.clone(), Exp::Not(Box::new(covered.clone()))), SourceLoc::unknown())
                .is_sat()?
        {
            return Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput));
        }
        condition = and(condition, covered);
        let result = solver.check_sat_with(&condition, SourceLoc::unknown());
        drop(timing);
        match result {
            SmtResult::Sat => {
                let mut row = self.concretize_judged(solver, shared, input.sample_id, records, signature, consume)?.0;
                row.sample.pre_tags.extend(input.pre_tags.iter().filter(|(a, _)| row.sample.post_tags.contains_key(a)));
                Ok(CertifyOutcome::Accepted(row))
            }
            SmtResult::Unsat => Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch)),
            SmtResult::Unproven(error) => Err(ExecError::Unproven(error)),
            SmtResult::Error(error) => Err(ExecError::Smt(error)),
        }
    }
}

impl From<FastFacts> for crate::executor::path_cache::Facts {
    fn from(value: FastFacts) -> Self {
        Self {
            proof_version: value.proof_version,
            guard_unique: value.guard_unique,
            post_unique: value.post_unique,
            simple_pre: value.simple_pre,
        }
    }
}
impl From<crate::executor::path_cache::Facts> for FastFacts {
    fn from(value: crate::executor::path_cache::Facts) -> Self {
        Self {
            proof_version: value.proof_version,
            guard_unique: value.guard_unique,
            post_unique: value.post_unique,
            simple_pre: value.simple_pre,
        }
    }
}

#[cfg(test)]
mod sample_fast_dependency_tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::smt::smtlib::Ty;
    use crate::smt::{Config, Context};

    #[test]
    fn conditional_shared_dependency_proof_preserves_sharing() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let input = solver.declare_const(Ty::Bool, info);
        let free = solver.declare_const(Ty::Bool, info);
        let mut dependencies = Dependencies {
            solver: &mut solver,
            definitions: HashMap::new(),
            inputs: [input].into_iter().collect(),
            reads: HashMap::new(),
            cache: HashMap::new(),
            visiting: HashSet::new(),
        };
        // input 为 true 时结果由前态决定。每级共享同一个条件前驱。
        let mut expr = Exp::Or(Box::new(Exp::Var(input)), Box::new(Exp::Var(free)));
        let mut previous = dependencies.solver.define_const(expr.clone(), info);
        dependencies.definitions.insert(previous, expr);
        for _ in 0..10 {
            expr = Exp::And(Box::new(Exp::Var(previous)), Box::new(Exp::Var(previous)));
            previous = dependencies.solver.define_const(expr.clone(), info);
            dependencies.definitions.insert(previous, expr);
        }
        let mut proof = dependencies.symbol(previous).unwrap();
        let mut nodes = 0;
        proof.modify(&mut |_| nodes += 1);
        assert!(nodes < 100, "条件依赖展开为 {nodes} 个节点");
        let different = Exp::Neq(Box::new(proof), Box::new(Exp::Var(input)));
        assert_eq!(solver.check_sat_with(&different, info), SmtResult::Unsat);
    }

    #[test]
    fn 深嵌套守卫表达式按后序求证() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut guard = Exp::Bool(true);
        for _ in 0..4096 {
            guard = Exp::Not(Box::new(guard));
        }
        let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let mut result = Val::Unit;
        for _ in 0..4096 {
            result = Val::Guarded(flag, Box::new((result, Val::Bool(false))));
        }
        let mut path = SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::from([("flag".into(), Val::Symbolic(flag))]),
            post: Default::default(),
            result,
            memory: vec![],
            memory_guards: Default::default(),
            register_write_guards: BTreeMap::from([("r".into(), guard)]),
        };
        assert!(FastFacts::analyze(&path, &mut solver, &[]).unwrap().is_complete());
        let stopped =
            crate::executor::program_control::stop_after_checks(32, || FastFacts::analyze(&path, &mut solver, &[]));
        assert!(matches!(stopped, Err(ExecError::ProgramStopped)));
        while let Val::Guarded(_, pair) = path.result {
            path.result = pair.0;
        }
        assert_eq!(solver.transaction_depth(), 0);
    }

    #[test]
    fn pure_shared_dag_dependency_proof_stays_constant() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let value = Sym::from_u32(0);
        let guard = Sym::from_u32(1);
        let mut dependencies = Dependencies {
            solver: &mut solver,
            definitions: HashMap::new(),
            inputs: [value, guard].into_iter().collect(),
            reads: HashMap::new(),
            cache: HashMap::new(),
            visiting: HashSet::new(),
        };
        let mut previous = value;
        // 每层引用同一前驱两次，原始数据仍是线性 DAG；确定性证明也必须保持常量。
        for index in 2..4098 {
            let next = Sym::from_u32(index);
            dependencies.definitions.insert(
                next,
                Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(previous)), Box::new(Exp::Var(previous))),
            );
            previous = next;
        }
        assert_eq!(
            dependencies.symbol(previous).unwrap(),
            Exp::Bool(true),
            "完整输入已确定的纯计算不应展开成指数证明树"
        );
    }
}
