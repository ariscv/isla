use super::fixture::*;
use isla::isarch::{
    fuzz::backward::SlotOutcome,
    path_cache::ResidentCache,
    resident::{ClauseCoverage, ClausePositionCoverage, PathPositionSemantics as Position},
};
use isla_lib::{
    executor::samples::UnknownReason,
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

fn mixed(old_first: bool, empty: bool, constrain_next: bool) {
    let mut dag = dynamic(constrain_next);
    if empty {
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
    } else {
        add_legacy(&mut dag, true);
        dag.caches[1].clauses.get_mut("old").unwrap().coverage.position = Position::Fixed { pc: PC };
    }
    if old_first {
        dag.caches.reverse();
    }
    let mut q = sample("Q", 201, Q);
    if !empty {
        q.pre_registers.insert("x1".into(), bits(PC + 0x10));
        q.post_registers.insert("x1".into(), bits(PC + 0x10));
        q.checks.preserved_registers.insert("x1".into());
    }
    let mut query = dag.query();
    assert_eq!(query.clauses["old"].coverage.position, Position::Fixed { pc: PC });
    assert_eq!(query.clauses["Q"].coverage.position, Position::Independent);
    assert_eq!(query.clauses["old"].coverage.path_count, usize::from(!empty));
    if !empty {
        assert_eq!(query.paths[1].coverage.position, Position::Fixed { pc: PC });
    }
    assert!(matches!(query.bind_slot(&q, PC + 4), Ok(SlotOutcome::Unknown(UnknownReason::IncompleteCoverage))));
}

#[test]
fn r29_先新后旧_编码相容的竞争路径不可重定位() {
    mixed(false, false, false);
}
#[test]
fn r29_先旧后新_编码相容的竞争路径不可重定位() {
    mixed(true, false, false);
}
#[test]
fn r30_先新后旧_空子句仍缺目标槽位覆盖证明() {
    mixed(false, true, false);
}
#[test]
fn r30_先旧后新_空子句仍缺目标槽位覆盖证明() {
    mixed(true, true, false);
}

#[test]
fn r30_新路径不可满足也不能用旧空子句证明不可满足() {
    mixed(false, true, true);
}

fn add_empty(dag: &mut Dag, position: Position) {
    let mut coverage = ClauseCoverage::complete(0);
    coverage.position = position;
    let entry = if position == Position::Independent { BTreeMap::new() } else { fixed_entry() };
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
    add_empty(&mut dag, Position::Fixed { pc: PC });
    dag.caches.reverse();
    let SlotOutcome::Sat(row) = dag.query().bind_slot(&sample("Q", 201, Q), PC).unwrap() else {
        panic!("原入口覆盖充分")
    };
    assert_eq!(row.path_signature, 201);
    assert_eq!(row.sample.pre_registers["PC"], bits(PC));
}
