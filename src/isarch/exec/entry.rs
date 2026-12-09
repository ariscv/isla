//! 依据编码守卫和执行入口的 IR 规划公共执行前缀。
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use isla_lib::bitvector::BV;
use isla_lib::executor::{entry_prefix, EntryResume, LocalFrame, TaskState};
use isla_lib::ir::{Name, SharedState, Val};
use isla_lib::smt::smtlib::Exp;
use isla_lib::smt::{Checkpoint, Sym};
use isla_lib::source_loc::SourceLoc;

#[cfg(test)]
mod tests;

struct SharedGroup<B> {
    members: Vec<usize>,
    originals: Vec<Checkpoint<B>>,
    resume_at: Arc<[EntryResume]>,
}

pub(super) struct Entry<B> {
    index: usize,
    pub(super) width: u32,
    pub(super) checkpoint: Checkpoint<B>,
    group: Option<SharedGroup<B>>,
}

impl<B: BV> Entry<B> {
    #[cfg(test)]
    fn members(&self) -> &[usize] {
        self.group.as_ref().map_or(std::slice::from_ref(&self.index), |group| &group.members)
    }

    pub(super) fn with_frame<'ir>(&self, initial: LocalFrame<'ir, B>, roots: usize) -> LocalFrame<'ir, B> {
        match &self.group {
            Some(group) => initial.with_shared_path_roots(
                &group.members,
                roots,
                group.resume_at.clone(),
                self.checkpoint.clone(),
                group.originals.clone(),
            ),
            None => initial.with_path_root(self.index, roots),
        }
    }
}

fn conjuncts(exp: &Exp<Sym>) -> Vec<&Exp<Sym>> {
    let mut terms = Vec::new();
    let mut pending = vec![exp];
    while let Some(term) = pending.pop() {
        match term {
            Exp::And(lhs, rhs) => pending.extend([rhs.as_ref(), lhs.as_ref()]),
            Exp::Bool(true) => (),
            _ => terms.push(term),
        }
    }
    terms
}

fn literal(exp: &Exp<Sym>) -> bool {
    matches!(exp, Exp::Bool(_) | Exp::Enum(_) | Exp::Bits64(_) | Exp::Bits(_))
}

fn pinned(mut term: &Exp<Sym>) -> Option<(Sym, Exp<Sym>)> {
    use Exp::*;
    let mut negated = false;
    while let Not(inner) = term {
        negated = !negated;
        term = inner;
    }
    match term {
        Var(sym) => Some((*sym, Bool(!negated))),
        Eq(lhs, rhs) | Neq(lhs, rhs) => {
            let (sym, value) = match (lhs.as_ref(), rhs.as_ref()) {
                (Var(sym), value) | (value, Var(sym)) => (*sym, value),
                _ => return None,
            };
            let equality = matches!(term, Eq(..)) != negated;
            match value {
                value if equality && literal(value) => Some((sym, value.clone())),
                Bool(b) => Some((sym, Bool(!b))),
                _ => None,
            }
        }
        _ => None,
    }
}

struct EncodingGuard {
    guard: Exp<Sym>,
    fixed: HashMap<Sym, Exp<Sym>>,
}

impl EncodingGuard {
    fn project<B: BV>(point: &Checkpoint<B>, base: &Checkpoint<B>, fields: &HashSet<Sym>) -> Option<Self> {
        let guard = point.project_encoding_guard(base)?;
        let fixed =
            conjuncts(&guard).into_iter().filter_map(pinned).filter(|(field, _)| fields.contains(field)).collect();
        Some(Self { guard, fixed })
    }

    fn residual(&self, deferred: &[u32]) -> Option<Exp<Sym>> {
        let mut bindings = HashMap::with_capacity(deferred.len());
        for &field in deferred {
            let symbol = Sym::from_u32(field);
            bindings.insert(symbol, self.fixed.get(&symbol)?);
        }
        // 原守卫蕴含这些取值。在取值下专门化剩余守卫，保留涉及其他操作数的关系。
        let mut guard = self
            .guard
            .map_var(&mut |sym| Ok::<_, ()>(bindings.get(sym).map_or(Exp::Var(*sym), |value| (*value).clone())))
            .unwrap()
            .eval();
        guard.modify(&mut |term| match term {
            Exp::Eq(a, b) | Exp::Neq(a, b) if literal(a) && literal(b) => {
                let equal = match (a.as_ref(), b.as_ref()) {
                    (Exp::Bits64(word), Exp::Bits(bits)) | (Exp::Bits(bits), Exp::Bits64(word)) => {
                        word.to_vec() == *bits
                    }
                    _ => a == b,
                };
                *term = Exp::Bool(equal == matches!(term, Exp::Eq(..)));
            }
            _ => (),
        });
        let guard = guard.eval();
        (guard != Exp::Bool(false)).then_some(guard)
    }
}

fn same_domain(a: &Exp<Sym>, b: &Exp<Sym>) -> bool {
    if a == b {
        return true;
    }
    let a = conjuncts(a);
    let b = conjuncts(b);
    a.iter().all(|term| b.contains(term)) && b.iter().all(|term| a.contains(term))
}

struct Candidate {
    guard: Exp<Sym>,
    members: Vec<usize>,
    resume_at: Arc<[EntryResume]>,
    work: usize,
}

impl Candidate {
    fn work_saved_per_entry(&self) -> f64 {
        self.work as f64 * (1.0 - 1.0 / self.members.len() as f64)
    }
}

pub(super) fn entries<B: BV>(encodings: Vec<(u32, Checkpoint<B>)>) -> Vec<Entry<B>> {
    encodings
        .into_iter()
        .enumerate()
        .map(|(index, (width, checkpoint))| Entry { index, width, checkpoint, group: None })
        .collect()
}

pub(super) fn plan<B: BV>(
    encodings: Vec<(u32, Checkpoint<B>)>,
    base: &Checkpoint<B>,
    function: Name,
    arguments: &[Val<B>],
    shared: &SharedState<B>,
    task: &TaskState<B>,
) -> Vec<Entry<B>> {
    let entries = entries(encodings);
    if entries.len() < 2 {
        return entries;
    }
    let inputs = arguments.iter().flat_map(Val::symbolic_variables).collect();
    let fields = base.unconstrained_encoding_symbols(inputs);
    let guards: Vec<_> = entries.iter().map(|entry| EncodingGuard::project(&entry.checkpoint, base, &fields)).collect();

    // 每组候选字段来自实际编码分支之间的差异，无需枚举字段的全部取值。
    let mut differences = BTreeSet::new();
    for (index, lhs) in guards.iter().enumerate() {
        let Some(lhs) = lhs else { continue };
        for rhs in guards[..index]
            .iter()
            .zip(&entries[..index])
            .filter(|(_, entry)| entry.width == entries[index].width)
            .filter_map(|(guard, _)| guard.as_ref())
        {
            let mut differing: Vec<_> = lhs
                .fixed
                .iter()
                .filter_map(|(field, value)| {
                    rhs.fixed.get(field).filter(|&other| value != other).map(|_| field.as_u32())
                })
                .collect();
            differing.sort_unstable();
            differences.insert(differing);
        }
    }

    let mut candidates = Vec::new();
    for deferred in differences {
        let mut groups: Vec<(u32, Exp<Sym>, Vec<usize>)> = Vec::new();
        for (index, guard) in guards.iter().enumerate() {
            let Some(residual) = guard.as_ref().and_then(|guard| guard.residual(&deferred)) else { continue };
            let width = entries[index].width;
            if let Some((_, _, members)) =
                groups.iter_mut().find(|(group_width, guard, _)| *group_width == width && same_domain(guard, &residual))
            {
                members.push(index);
            } else {
                groups.push((width, residual, vec![index]));
            }
        }
        if groups.iter().all(|(_, _, members)| members.len() < 2) {
            continue;
        }
        let deferred = deferred.into_iter().map(Sym::from_u32).collect();
        let (resume_at, work) = entry_prefix(function, arguments, &deferred, shared, task);
        if work == 0 {
            continue;
        }
        let resume_at = Arc::from(resume_at);
        candidates.extend(groups.into_iter().filter_map(|(_, guard, members)| {
            (members.len() > 1).then(|| Candidate { guard, members, resume_at: Arc::clone(&resume_at), work })
        }));
    }

    // 先选择每个原入口平均能省下最多前缀工作的候选。其余候选可继续使用未分配入口。
    candidates.sort_by(|a, b| b.work_saved_per_entry().total_cmp(&a.work_saved_per_entry()));
    let mut entries = entries.into_iter().map(Some).collect::<Vec<_>>();
    let mut used = vec![false; entries.len()];
    for Candidate { guard, mut members, resume_at, .. } in candidates {
        members.retain(|&member| !used[member]);
        if members.len() < 2 {
            continue;
        }
        let width = entries[members[0]].as_ref().unwrap().width;
        let mut prefix = base.with_assertion(guard, SourceLoc::unknown());
        let mut originals = members
            .iter()
            .map(|&index| {
                used[index] = true;
                entries[index].take().unwrap().checkpoint
            })
            .collect::<Vec<_>>();
        prefix.reserve_shared_suffix(&mut originals);
        let index = members[0];
        let group = Some(SharedGroup { members, originals, resume_at });
        entries[index] = Some(Entry { index, width, checkpoint: prefix, group });
    }
    entries.into_iter().flatten().collect()
}
