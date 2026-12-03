//! 沿守卫树累加可行取值组合的上界。每个类的字面量都由该类代表的路径蕴含。
use super::*;
use num_bigint::BigUint;
use std::collections::BTreeMap;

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
    let mut children: HashMap<_, Vec<_>> = HashMap::new();
    for (i, record) in records.iter().enumerate() {
        if record.outcome != RegionRecordOutcome::Dead {
            // 同一父臂内已按发生顺序记录。按父臂分组后再展开到前序，避免为每条记录构造祖先链。
            children.entry(parent_arm(record)).or_default().push(Step::Split(i));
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
    position: usize,
}

impl<B: BV> Counter<'_, '_, B> {
    /// 先从一个模型取候选极性，再批量寻找反例。一份反例可排除多条候选。
    fn implied(&mut self, phi: &Formula<Sym>, candidates: Vec<usize>) -> Result<Vec<Literal>, ExecError> {
        use Formula::*;
        if candidates.is_empty() {
            return Ok(Vec::new());
        }
        assert!(satisfiable(self.solver, phi)?, "待投影的类必须可满足");
        let mut pending = self.values(candidates)?;
        while !pending.is_empty() {
            let opposite = pending
                .iter()
                .map(|&(guard, side)| literal_formula(&self.symbols, (guard, !side)))
                .reduce(|a, b| Or(Box::new(a), Box::new(b)))
                .unwrap();
            if !satisfiable(self.solver, &And(Box::new(phi.clone()), Box::new(opposite)))? {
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

pub(super) fn enumerate<B: BV>(records: &[RegionMergeRecord<B>], solver: &mut Solver<B>) -> Result<BigUint, ExecError> {
    use Formula::*;
    assert_eq!(solver.transaction_depth(), 0, "仅在路径结束后计数");
    let mut symbols: Vec<_> =
        records.iter().filter(|r| r.outcome != RegionRecordOutcome::Dead).map(|r| r.condition).collect();
    symbols.sort_unstable_by_key(|symbol| symbol.id);
    symbols.dedup();
    let ids = symbols.iter().enumerate().map(|(i, &symbol)| (symbol, i)).collect();
    let steps = steps(records, &ids);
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
        let mut counter = Counter { solver, symbols, live_until, groups, position: 0 };
        let mut classes = Classes::new();
        if !steps.is_empty() || satisfiable(counter.solver, &Bool(true))? {
            classes.insert(Vec::new(), BigUint::from(1u8));
        }
        let mut arms = Vec::new();
        for (position, step) in steps.into_iter().enumerate() {
            if super::super::super::program_control::reason().is_some() {
                return Err(ExecError::ProgramStopped);
            }
            counter.position = position;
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
                                    if satisfiable(counter.solver, &conjunction(&counter.symbols, &branch))? {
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
                }
            }
        }
        assert!(arms.is_empty(), "两臂必须成对汇合");
        Ok(classes.into_values().sum())
    });
    solver.rollback_transaction(transaction);
    result
}

#[cfg(test)]
#[path = "tests/merge_bound_tests.rs"]
mod tests;
