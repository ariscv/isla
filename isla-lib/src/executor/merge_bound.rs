//! 沿守卫树累加可行取值组合的上界。每个类的字面量都由该类代表的路径蕴含。
use super::*;
use num_bigint::BigUint;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// 一条终态路径的上界与代价。批次合并时对路径数和查询数求和，对类数取峰值。
#[derive(Clone, Debug, Default)]
pub struct BoundCount {
    pub upper_paths: BigUint,
    pub peak_classes: usize,
    pub queries: u64,
    pub guards: usize,
    pub capped: bool,
}

impl BoundCount {
    pub fn json(&self) -> Value {
        json!({"mode":"bound", "upper_paths":self.upper_paths.to_string(), "peak_classes":self.peak_classes,
            "queries":self.queries, "guards":self.guards, "capped":self.capped})
    }

    pub fn merge(&mut self, other: &Self) {
        self.upper_paths += &other.upper_paths;
        self.peak_classes = self.peak_classes.max(other.peak_classes);
        self.queries += other.queries;
        self.guards += other.guards;
        self.capped |= other.capped;
    }
}

type Literal = (usize, bool);
type Classes = BTreeMap<Vec<Literal>, BigUint>;

#[derive(Clone, Copy)]
enum Step {
    Split(usize),
    Else,
    Join(usize),
}

/// 每个守卫只安排一次。用显式栈遍历记录，避免深层嵌套耗尽调用栈。
fn steps<B>(records: &[RegionMergeRecord<B>], ids: &HashMap<Sym, usize>) -> Vec<Step> {
    let positions: HashMap<_, _> = records.iter().enumerate().map(|(i, r)| (r.record_id, i)).collect();
    assert_eq!(positions.len(), records.len(), "帧内记录编号必须唯一");
    let mut children: HashMap<_, Vec<_>> = HashMap::new();
    for i in guard_order(records) {
        let record = &records[i];
        if record.outcome != RegionRecordOutcome::Dead {
            let parent = parent_arm(record);
            if let Some((parent, _)) = parent {
                assert_ne!(records[positions[&parent]].outcome, RegionRecordOutcome::Dead);
            }
            children.entry(parent).or_default().push(Step::Split(i));
        }
    }

    let mut ordered = Vec::new();
    let mut pending = Vec::new();
    pending.extend(children.remove(&None).into_iter().flatten().rev());
    while let Some(step) = pending.pop() {
        if let Step::Split(i) = step {
            let record = &records[i];
            let guard = ids[&record.condition];
            ordered.push(Step::Split(guard));
            pending.push(Step::Join(guard));
            pending.extend(children.remove(&Some((record.record_id, false))).into_iter().flatten().rev());
            pending.push(Step::Else);
            pending.extend(children.remove(&Some((record.record_id, true))).into_iter().flatten().rev());
        } else {
            ordered.push(step);
        }
    }
    assert!(children.is_empty(), "每条守卫记录都必须能从根到达");
    ordered
}

fn literal_formula(symbols: &[Sym], (guard, side): Literal) -> Formula<Sym> {
    let exp = Formula::Var(symbols[guard]);
    if side {
        exp
    } else {
        Formula::Not(Box::new(exp))
    }
}

struct Counter<'a, 'ctx, B> {
    solver: &'a mut Solver<'ctx, B>,
    symbols: Vec<Sym>,
    /// 每个字面量最早有输入死亡的位置。空支持的公式在原求解器中已有确定值。
    live_until: Vec<usize>,
    groups: Vec<usize>,
    bound: BoundCount,
    next_log: Instant,
    signature: u64,
    position: usize,
    classes: usize,
}

impl<B: BV> Counter<'_, '_, B> {
    fn sat(&mut self, condition: &Formula<Sym>) -> Result<bool, ExecError> {
        self.bound.queries += 1;
        let now = Instant::now();
        if now >= self.next_log {
            self.next_log = now + Duration::from_secs(30);
            eprintln!(
                "[MERGE_BOUND_PROGRESS] {}",
                json!({"path_signature":self.signature,
                "step":self.position, "guards":self.bound.guards, "classes":self.classes,
                "peak_classes":self.bound.peak_classes, "queries":self.bound.queries, "capped":self.bound.capped})
            );
        }
        satisfiable(self.solver, condition)
    }

    /// 先从一个模型取候选极性，再批量寻找反例。一份反例可排除多条候选。
    fn implied(&mut self, phi: &Formula<Sym>, candidates: Vec<usize>) -> Result<Vec<Literal>, ExecError> {
        use Formula::*;
        if candidates.is_empty() {
            return Ok(Vec::new());
        }
        assert!(self.sat(phi)?, "待投影的类必须可满足");
        let mut pending = self.values(candidates)?;
        while !pending.is_empty() {
            let opposite = pending
                .iter()
                .map(|&(guard, side)| literal_formula(&self.symbols, (guard, !side)))
                .reduce(|a, b| Or(Box::new(a), Box::new(b)))
                .unwrap();
            if !self.sat(&And(Box::new(phi.clone()), Box::new(opposite)))? {
                break;
            }
            let values = self.values(pending.iter().map(|&(guard, _)| guard))?;
            let previous = pending.len();
            pending = pending.into_iter().zip(values).filter_map(|(a, b)| (a == b).then_some(a)).collect();
            assert!(pending.len() < previous, "反例必须排除至少一个字面量");
        }
        Ok(pending)
    }

    fn values(&self, guards: impl IntoIterator<Item = usize>) -> Result<Vec<Literal>, ExecError> {
        let mut model = Model::new(self.solver);
        model.set_complete_model(true);
        guards
            .into_iter()
            .map(|guard| {
                let Formula::Bool(value) = model.get_exp(&Formula::Var(self.symbols[guard]))?.unwrap_exp() else {
                    panic!("守卫必须是布尔值");
                };
                Ok((guard, value))
            })
            .collect()
    }

    fn project(&mut self, classes: Classes) -> Result<Classes, ExecError> {
        let all_live = |guard: usize| self.live_until[guard] > self.position;
        if classes.keys().all(|literals| literals.iter().all(|&(guard, _)| all_live(guard))) {
            return Ok(classes);
        }
        let mut projected = Classes::new();
        for (literals, count) in classes {
            let mut retained = Vec::new();
            let mut forgotten_groups = HashSet::new();
            for &(guard, side) in &literals {
                if self.live_until[guard] > self.position {
                    retained.push((guard, side));
                } else {
                    forgotten_groups.insert(self.groups[guard]);
                }
            }
            // 原断言和守卫共同连接依赖分量。不同分量中的遗忘不会带走候选的信息。
            let candidates: Vec<_> = (0..self.symbols.len())
                .filter(|&guard| {
                    self.live_until[guard] > self.position
                        && forgotten_groups.contains(&self.groups[guard])
                        && retained.binary_search_by_key(&guard, |&(g, _)| g).is_err()
                })
                .collect();
            if !candidates.is_empty() {
                let phi = conjunction(&self.symbols, &literals);
                retained.extend(self.implied(&phi, candidates)?);
                retained.sort_unstable();
            }
            *projected.entry(retained).or_default() += count;
        }
        Ok(projected)
    }
}

fn conjunction(symbols: &[Sym], literals: &[Literal]) -> Formula<Sym> {
    literals
        .iter()
        .map(|&literal| literal_formula(symbols, literal))
        .reduce(|a, b| Formula::And(Box::new(a), Box::new(b)))
        .unwrap_or(Formula::Bool(true))
}

pub(super) fn enumerate<B: BV>(
    frame: &MergeEnumeration<'_, B>,
    solver: &mut Solver<B>,
    cap: Option<usize>,
) -> Result<BoundCount, ExecError> {
    use Formula::*;
    assert_ne!(cap, Some(0), "类数上限必须大于零");
    assert_eq!(solver.transaction_depth(), 0, "仅在路径结束后计数");
    let guards = frame.records.iter().filter(|r| r.outcome != RegionRecordOutcome::Dead).count();
    if guards != 0 {
        eprintln!("[MERGE_BOUND_START] {}", json!({"path_signature":frame.signature,"guards":guards,"class_cap":cap}));
    }
    let mut symbols: Vec<_> =
        frame.records.iter().filter(|r| r.outcome != RegionRecordOutcome::Dead).map(|r| r.condition).collect();
    symbols.sort_unstable_by_key(|symbol| symbol.id);
    symbols.dedup();
    let ids = symbols.iter().enumerate().map(|(i, &symbol)| (symbol, i)).collect();
    let steps = steps(frame.records, &ids);
    let mut live_until = Vec::new();
    let mut groups = vec![0; symbols.len()];
    if !steps.is_empty() {
        // 只用实际 SMT 定义展开符号。受臂守卫保护的等式仍作为原断言连接其输入。
        let (mut support, constraints) = components::event_support(solver.trace().to_vec());
        let predicates: Vec<_> = symbols.iter().copied().map(Var).collect();
        let atoms: Vec<_> = predicates.iter().map(|exp| support.collect(exp, None)).collect();
        let mut last_use = HashMap::new();
        for (position, step) in steps.iter().enumerate() {
            if let Step::Join(guard) = *step {
                for &atom in &atoms[guard] {
                    // 父守卫一直留到它的两臂汇合。前序尚未走到的另一臂也可保守地延长输入寿命。
                    last_use.insert(atom, position);
                }
            }
        }
        live_until = atoms.iter().map(|atoms| atoms.iter().map(|atom| last_use[atom]).min().unwrap_or(0)).collect();
        for (group, indices) in components::partition(&predicates, &constraints, &mut support).into_iter().enumerate() {
            for index in indices {
                groups[index] = group;
            }
        }
    }

    let transaction = solver.start_transaction();
    let result = solver.with_incremental_checks(|solver| {
        let mut counter = Counter {
            solver,
            symbols,
            live_until,
            groups,
            bound: BoundCount { guards, ..Default::default() },
            next_log: Instant::now() + Duration::from_secs(30),
            signature: frame.signature,
            position: 0,
            classes: 1,
        };
        let mut classes = Classes::new();
        if guards != 0 || counter.sat(&Bool(true))? {
            classes.insert(Vec::new(), BigUint::from(1u8));
            counter.bound.peak_classes = 1;
        }
        let mut arms = Vec::new();
        for (position, step) in steps.into_iter().enumerate() {
            if super::super::super::program_control::reason().is_some() {
                return Err(ExecError::ProgramStopped);
            }
            counter.position = position;
            counter.classes = classes.len();
            match step {
                Step::Split(guard) => {
                    let mut split = [Classes::new(), Classes::new()];
                    for (literals, count) in classes {
                        match literals.binary_search_by_key(&guard, |&(g, _)| g) {
                            Ok(index) => {
                                *split[usize::from(!literals[index].1)].entry(literals).or_default() += count;
                            }
                            Err(index) => {
                                for (arm, side) in split.iter_mut().zip([true, false]) {
                                    let mut branch = literals.clone();
                                    branch.insert(index, (guard, side));
                                    if counter.sat(&conjunction(&counter.symbols, &branch))? {
                                        *arm.entry(branch).or_default() += &count;
                                    }
                                }
                            }
                        }
                    }
                    let [then, otherwise] = split;
                    arms.push(otherwise);
                    classes = then;
                }
                Step::Else => std::mem::swap(&mut classes, arms.last_mut().unwrap()),
                Step::Join(_) => {
                    for (literals, count) in arms.pop().unwrap() {
                        *classes.entry(literals).or_default() += count;
                    }
                    classes = counter.project(classes)?;
                    counter.bound.peak_classes = counter.bound.peak_classes.max(classes.len());
                    if cap.is_some_and(|cap| classes.len() > cap) {
                        let mut common = classes.keys().next().unwrap().clone();
                        for literals in classes.keys().skip(1) {
                            common.retain(|literal| literals.binary_search(literal).is_ok());
                        }
                        classes = Classes::from([(common, classes.into_values().sum())]);
                        counter.bound.capped = true;
                    }
                }
            }
        }
        assert!(arms.is_empty(), "两臂必须成对汇合");
        counter.bound.upper_paths = classes.into_values().sum();
        Ok(counter.bound)
    });
    solver.rollback_transaction(transaction);
    result
}

#[cfg(test)]
#[path = "tests/merge_bound_tests.rs"]
mod tests;
