use super::fixture::*;
use isla::isarch::{
    fuzz::{backward::SlotOutcome, Classification, DagClassKey},
    path_cache::ResidentCache,
    resident::{ClauseCoverage, ClausePositionCoverage, PathPositionSemantics as Position},
};
use isla_lib::{
    executor::samples::{CertifyOutcome, UnknownReason},
    ir::Val,
    smt::{
        smtlib::{bits64, Exp},
        Event, SmtResult, Solver,
    },
};
use std::collections::BTreeMap;

fn fixed_entry() -> BTreeMap<String, Val<isla_lib::bitvector::b64::B64>> {
    BTreeMap::from([("PC".into(), bv(PC)), ("nextPC".into(), bv(PC + 4))])
}

fn add_legacy(dag: &mut Dag, concrete: bool) {
    let path = dag.path("old", 301, Q, |solver, path| {
        if concrete {
            // 入口先将 PC 具体化再计算寄存器，执行阶段已看不到这个依赖。
            let name = dag.shared.symtab.lookup(&isla_lib::zencode::encode("PC"));
            solver.add_event(Event::ReadReg(name, vec![], bv(PC)));
            let entry_pc = sym(path, "PC");
            solver.assert_eq(Exp::Var(entry_pc), bits64(PC, 64));
            let derived =
                solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(entry_pc)), Box::new(bits64(0x10, 64))), loc());
            path.pre.extend(fixed_entry());
            path.post.extend(fixed_entry());
            path.pre.insert("x1".into(), Val::Symbolic(derived));
            path.post.insert("x1".into(), Val::Symbolic(derived));
            path.register_write_guards.insert("x1".into(), Exp::Bool(false));
        } else {
            solver.assert_eq(Exp::Var(sym(path, "PC")), bits64(PC, 64));
            solver.assert_eq(Exp::Var(sym(path, "nextPC")), bits64(PC + 4, 64));
        }
    });
    dag.add(vec![path]);
    let old = dag.caches.last_mut().unwrap();
    // 第 21、27 项只违反路径平移义务，子句编码探索覆盖完整。
    old.paths[0].coverage.position = Position::Fixed { pc: PC };
    if concrete {
        let path = &mut old.paths[0];
        path.coverage.entry_events = path.checkpoint.trace().as_ref().unwrap().events_with_guards_rev().count();
        old.clauses.get_mut("old").unwrap().coverage.entry_events = path.coverage.entry_events;
    }
}

fn dynamic(constrain_next: bool) -> Dag {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        if constrain_next {
            solver.assert_eq(Exp::Var(sym(path, "nextPC")), bits64(0x8000_1004, 64));
        }
    })]);
    dag
}

#[test]
fn r21_旧检查点固定入口不能平移到后缀() {
    let mut dag = Dag::new();
    add_legacy(&mut dag, false);
    assert!(matches!(
        dag.query().bind_slot(&sample("old", 301, Q), PC + 4),
        Ok(SlotOutcome::Unknown(UnknownReason::Relocation))
    ));
}

#[test]
fn r21_原入口仍可复用旧检查点() {
    let mut dag = Dag::new();
    add_legacy(&mut dag, false);
    let SlotOutcome::Sat(row) = dag.query().bind_slot(&sample("old", 301, Q), PC).unwrap() else {
        panic!("原入口应可满足")
    };
    assert_eq!(row.path_signature, 301);
    assert_eq!(row.sample.pre_registers["PC"], bits(0x8000_1000));
}

#[test]
fn r22_同一检查点连续绑定两个槽位() {
    let dag = dynamic(false);
    let mut query = dag.query();
    let q = sample("Q", 201, Q);
    for (pc, next) in [(0x8000_1000, 0x8000_1004), (0x8000_1004, 0x8000_1008)] {
        let SlotOutcome::Sat(row) = query.bind_slot(&q, pc).unwrap() else { panic!("两个槽位均须可满足") };
        assert_eq!(row.sample.pre_registers["PC"], bits(pc));
        assert_eq!(row.sample.pre_registers["nextPC"], bits(next));
    }
}

#[test]
fn r27_具体入口阶段的位置依赖不能忽略() {
    let mut dag = Dag::new();
    add_legacy(&mut dag, true);
    let mut old = sample("old", 301, Q);
    old.pre_registers.insert("x1".into(), bits(PC + 0x10));
    old.post_registers.insert("x1".into(), bits(PC + 0x10));
    old.checks.preserved_registers.insert("x1".into());
    assert!(matches!(dag.query().bind_slot(&old, PC + 4), Ok(SlotOutcome::Unknown(UnknownReason::Relocation))));
}

#[test]
fn r28_动态绑定不得删去模型自带的下一地址约束() {
    let dag = dynamic(true);
    let mut query = dag.query();
    let q = sample("Q", 201, Q);
    let SlotOutcome::Sat(row) = query.bind_slot(&q, PC).unwrap() else { panic!("原入口应可满足") };
    assert_eq!(row.sample.pre_registers["nextPC"], bits(0x8000_1004));
    assert!(matches!(query.bind_slot(&q, PC + 4), Ok(SlotOutcome::Unsat)));
}

fn competing(old_first: bool, path_fixed: bool) {
    let mut dag = dynamic(false);
    let mut q = sample("Q", 201, Q);
    let (path_position, clause_position, reason) = if path_fixed {
        add_legacy(&mut dag, true);
        q.pre_registers.insert("x1".into(), bits(PC + 0x10));
        q.post_registers.insert("x1".into(), bits(PC + 0x10));
        q.checks.preserved_registers.insert("x1".into());
        (Position::Fixed { pc: PC }, Position::Independent, UnknownReason::Relocation)
    } else {
        dag.add(vec![dag.path("old", 301, Q, |_, _| {})]);
        dag.caches[1].clauses.get_mut("old").unwrap().coverage.position = Position::Fixed { pc: PC };
        (Position::Independent, Position::Fixed { pc: PC }, UnknownReason::IncompleteCoverage)
    };
    if old_first {
        dag.caches.reverse();
    }
    let mut query = dag.query();
    assert_eq!(query.clauses["Q"].coverage.position, Position::Independent);
    assert_eq!(query.clauses["old"].coverage.position, clause_position);
    assert_eq!(query.clauses["old"].coverage.path_count, 1);
    assert_eq!(query.paths[1].coverage.position, path_position);
    let SlotOutcome::Unknown(actual) = query.bind_slot(&q, PC + 4).unwrap() else { panic!("竞争路径应未决") };
    assert_eq!(actual, reason);
}

#[test]
fn r29_先新后旧_仅竞争路径不可重定位() {
    competing(false, true);
}
#[test]
fn r29_先旧后新_仅竞争路径不可重定位() {
    competing(true, true);
}
#[test]
fn r29_先新后旧_仅竞争子句缺少覆盖() {
    competing(false, false);
}
#[test]
fn r29_先旧后新_仅竞争子句缺少覆盖() {
    competing(true, false);
}

fn mixed(old_first: bool, constrain_next: bool) {
    let mut dag = dynamic(constrain_next);
    // 编码域只在后缀开放。分别求解反事实与原入口，不向认证器提供被丢弃的路径。
    let mut solver = Solver::<isla_lib::bitvector::b64::B64>::new(&dag.context);
    let pc = solver.declare_bitvector(64, loc());
    let encoding = solver.declare_bitvector(32, loc());
    solver.assert_eq(Exp::Var(pc), bits64(0x8000_1004, 64));
    solver.assert_eq(Exp::Var(encoding), bits64(Q.into(), 32));
    let at = |n| Exp::Eq(Box::new(Exp::Var(pc)), Box::new(bits64(n, 64)));
    assert!(matches!(solver.check_sat_with(&at(0x8000_1000), loc()), SmtResult::Unsat));
    assert!(matches!(solver.check_sat_with(&at(0x8000_1004), loc()), SmtResult::Sat));
    drop(solver);
    add_empty(&mut dag, Position::Fixed { pc: PC });
    if old_first {
        dag.caches.reverse();
    }
    let mut query = dag.query();
    assert_eq!(query.clauses["old"].coverage.position, Position::Fixed { pc: PC });
    assert_eq!(query.clauses["Q"].coverage.position, Position::Independent);
    assert_eq!(query.clauses["old"].coverage.path_count, 0);
    assert!(matches!(
        query.bind_slot(&sample("Q", 201, Q), PC + 4),
        Ok(SlotOutcome::Unknown(UnknownReason::IncompleteCoverage))
    ));
}

#[test]
fn r30_先新后旧_空子句仍缺目标槽位覆盖证明() {
    mixed(false, false);
}
#[test]
fn r30_先旧后新_空子句仍缺目标槽位覆盖证明() {
    mixed(true, false);
}

#[test]
fn r30_新路径不可满足也不能用旧空子句证明不可满足() {
    mixed(false, true);
}

fn add_empty(dag: &mut Dag, position: Position) {
    let mut coverage = ClauseCoverage::complete(0);
    if position != Position::EntryOnly {
        coverage.position = position;
    }
    assert_eq!(coverage.position, position);
    let entry =
        if position == Position::Independent { dag.caches[0].clauses["Q"].entry.clone() } else { fixed_entry() };
    dag.caches.push(ResidentCache::from_clause(
        "old".into(),
        ClausePositionCoverage { coverage, entry },
        vec![],
        vec![],
    ));
}

#[test]
fn r30_完整位置无关空子句不妨碍后缀绑定() {
    let mut dag = dynamic(false);
    add_empty(&mut dag, Position::Independent);
    let SlotOutcome::Sat(row) = dag.query().bind_slot(&sample("Q", 201, Q), PC + 4).unwrap() else {
        panic!("完整空子句不应阻止绑定")
    };
    assert_eq!(row.path_signature, 201);
    assert_eq!(row.sample.pre_registers["PC"], bits(PC + 4));
}

#[test]
fn r30_旧空子句在原入口仍可复用() {
    let mut dag = dynamic(false);
    add_empty(&mut dag, Position::EntryOnly);
    dag.caches.reverse();
    let SlotOutcome::Sat(row) = dag.query().bind_slot(&sample("Q", 201, Q), PC).unwrap() else {
        panic!("原入口覆盖充分")
    };
    assert_eq!(row.path_signature, 201);
    assert_eq!(row.sample.pre_registers["PC"], bits(PC));
}

fn with_empty(old_first: bool, position: Position) -> Dag {
    let mut dag = dynamic(false);
    dag.add(vec![dag.path("P", 101, P, |_, _| {})]);
    add_empty(&mut dag, position);
    if old_first {
        dag.caches.reverse();
    }
    dag
}

#[test]
fn r30_符号位置和具体位置可按两种顺序合并() {
    for old_first in [false, true] {
        let mut dag = with_empty(old_first, Position::EntryOnly);
        for clause in dag.caches.iter_mut().flat_map(|cache| cache.clauses.values_mut()) {
            clause.entry.insert("x1".into(), bv(7));
        }
        let query = dag.query();
        assert_eq!(query.clauses.len(), 3);
        assert_eq!(query.clauses["old"].coverage, ClauseCoverage::complete(0));
        for name in ["PC", "nextPC"] {
            assert_eq!(query.clauses["old"].entry[name], fixed_entry()[name]);
            assert!(matches!(query.clauses["Q"].entry[name], Val::Symbolic(_)));
        }
    }
}

#[test]
#[should_panic(expected = "前态环境不一致")]
fn r30_非位置寄存器冲突拒绝合并() {
    let mut dag = with_empty(false, Position::EntryOnly);
    for cache in &mut dag.caches {
        for (name, clause) in &mut cache.clauses {
            clause.entry.insert("x1".into(), bv(if name == "old" { 8 } else { 7 }));
        }
    }
    dag.query();
}

fn external_chain(old_first: bool) {
    let dag = with_empty(old_first, Position::EntryOnly);
    let mut query = dag.query();
    assert_eq!(query.clauses["old"].coverage.position, Position::EntryOnly);
    assert_eq!(query.clauses["old"].coverage.path_count, 0);
    let external = serde_json::from_slice(&serde_json::to_vec(&chain(30)).unwrap()).unwrap();
    assert!(matches!(
        query.certify_with_steps(&external, Classification::ExternalCorpus).unwrap(),
        CertifyOutcome::Unknown(UnknownReason::IncompleteCoverage)
    ));
}

#[test]
fn r30_先新后旧_双步外部链缺少旧空子句覆盖() {
    external_chain(false);
}

#[test]
fn r30_先旧后新_双步外部链缺少旧空子句覆盖() {
    external_chain(true);
}

#[test]
fn r30_位置无关空子句允许双步外部链重验() {
    for old_first in [false, true] {
        let dag = with_empty(old_first, Position::Independent);
        let CertifyOutcome::Accepted((row, steps)) =
            dag.query().certify_with_steps(&chain(30), Classification::ExternalCorpus).unwrap()
        else {
            panic!("完整空子句应允许后缀重验")
        };
        assert_eq!(row.path_signature, 101);
        assert_eq!(steps, [DagClassKey::new("Q", 201, "")]);
    }
}
