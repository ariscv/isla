//! 模式 B 只使用合成驻留路径。旧见证只提供锚点身份、编码和安装位置。
#![cfg(feature = "fuzz-shadow")]
#[path = "backward_p1/fixture.rs"]
#[allow(dead_code)]
mod fixture;
use fixture::*;
use isla::isarch::fuzz::{backward::BackwardChainOutcome::*, prepare_chain_submission, DagClassKey};
use isla_lib::{
    bitvector::b64::B64,
    error::ExecError,
    executor::{
        samples::{CertifyFatal, UnknownReason},
        RegionMergeRecord, RegionRecordOutcome,
    },
    ir::{regions::RegionPoint, Name, Val, TOP_LEVEL_LET},
    smt::{
        checkpoint,
        smtlib::{bits64, Def, Exp, Ty},
        with_interruptible_timeout, EnumMember, Event, Model, SmtResult, Solver,
    },
};
use std::time::Duration;

#[test]
fn 同号常量和函数在独立检查点间互不干扰() {
    let dag = Dag::new();
    let point = |byte| {
        let mut s = Solver::<B64>::new(&dag.context);
        let f = s.fresh();
        s.add(Def::DeclareFun(f, vec![Ty::BitVec(8)], Ty::BitVec(8)));
        let x = s.declare_bitvector(8, loc());
        s.assert_eq(Exp::Var(x), bits64(7, 8));
        let y = s.define_const(Exp::App(f, vec![Exp::Var(x)]), loc());
        s.assert_eq(Exp::Var(y), bits64(byte, 8));
        (checkpoint(&mut s), [f, x, y])
    };
    let (p, ids) = point(0x11);
    let (q, other) = point(0x22);
    assert_eq!(ids, other);
    let mut s = Solver::from_checkpoint(&dag.context, q);
    let tx = s.start_transaction();
    let map = s.import_checkpoint(&p).unwrap();
    for id in ids {
        assert_ne!(map.get(id), id);
    }
    assert_eq!(s.check_sat(loc()), SmtResult::Sat);
    let mut m = Model::new(&s);
    assert_eq!(m.get_var(map.get(ids[2])).unwrap().unwrap_exp(), bits64(0x11, 8));
    assert_eq!(m.get_var(ids[2]).unwrap().unwrap_exp(), bits64(0x22, 8));
    drop(m);
    s.rollback_transaction(tx);
}

#[test]
fn 枚举按名称全局保留且只注册一次() {
    let dag = Dag::new();
    let name = Name::from_u32(73);
    let mut p = Solver::<B64>::new(&dag.context);
    let e = p.get_enum(name, 2);
    let x = p.declare_const(Ty::Enum(e), loc());
    let member = Exp::Enum(EnumMember { enum_id: e, member: 1 });
    p.assert_eq(Exp::Var(x), member.clone());
    let good = checkpoint(&mut p);
    let bad = good.with_extra_assertions(vec![Exp::Eq(
        Box::new(Exp::Var(x)),
        Box::new(Exp::Enum(EnumMember { enum_id: e, member: 0 })),
    )]);
    let mut s = Solver::<B64>::new(&dag.context);
    let tx = s.start_transaction();
    let first = s.import_checkpoint(&bad).unwrap().get(x);
    assert_eq!(s.check_sat(loc()), SmtResult::Unsat);
    s.rollback_transaction(tx);
    assert_eq!(s.trace().events_with_guards_rev().count(), 1);
    let tx = s.start_transaction();
    let second = s.import_checkpoint(&good).unwrap().get(x);
    assert_eq!(second.as_u32(), first.as_u32() + 1);
    assert_eq!(s.check_sat(loc()), SmtResult::Sat);
    assert_eq!(Model::new(&s).get_var(second).unwrap().unwrap_exp(), member);
    s.rollback_transaction(tx);
    let trace = s.trace().events_with_guards_rev().collect::<Vec<_>>();
    assert!(matches!(trace.as_slice(),[(Event::Smt(Def::DefineEnum(n,2),..),None)] if *n==name));
}

#[test]
fn 矛盾分支回滚撤销声明定义和断言() {
    let dag = Dag::new();
    let mut p = Solver::<B64>::new(&dag.context);
    let x = p.declare_bitvector(8, loc());
    let y = p.define_const(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(bits64(1, 8))), loc());
    p.assert_eq(Exp::Var(x), bits64(1, 8));
    let good = checkpoint(&mut p);
    let bad = good.with_extra_assertions(vec![Exp::Eq(Box::new(Exp::Var(y)), Box::new(bits64(3, 8)))]);
    let mut s = Solver::from_checkpoint(&dag.context, good.clone());
    let tx = s.start_transaction();
    let map = s.import_checkpoint(&bad).unwrap();
    assert_eq!(s.check_sat(loc()), SmtResult::Unsat);
    s.rollback_transaction(tx);
    assert_eq!(s.length(map.get(x)), None);
    assert_eq!(s.length(map.get(y)), None);
    let tx = s.start_transaction();
    let next = s.import_checkpoint(&good).unwrap();
    assert_eq!(s.check_sat(loc()), SmtResult::Sat);
    assert_eq!(Model::new(&s).get_var(next.get(y)).unwrap().unwrap_exp(), bits64(2, 8));
    s.rollback_transaction(tx);
}

#[test]
#[should_panic(expected = "独立检查点引用未映射符号")]
fn 未声明引用不得借用锚点同号符号() {
    let dag = Dag::new();
    let mut s = Solver::<B64>::new(&dag.context);
    let x = s.declare_const(Ty::Bool, loc());
    let p = isla_lib::smt::Checkpoint::new().with_extra_assertions(vec![Exp::Var(x)]);
    s.start_transaction();
    s.import_checkpoint(&p).unwrap();
}

#[test]
fn 两步合并记录各自从零编号并按主指令提交() {
    let mut dag = Dag::new();
    for (name, id, word, flag, class) in [("P", 101, P, true, 7), ("Q", 201, Q, false, 9)] {
        let mut path = dag.path(name, id, word, |_, _| {});
        let mut solver = Solver::from_checkpoint(&dag.context, path.checkpoint);
        let condition = solver.define_const(Exp::Bool(flag), loc());
        path.records = vec![RegionMergeRecord {
            record_id: 0,
            parent_record: None,
            arm: "root",
            function: TOP_LEVEL_LET,
            branch_pc: 0,
            join: RegionPoint::FunctionExit,
            condition,
            source_loc: loc(),
            depth: 1,
            outcome: RegionRecordOutcome::Merged,
            value_symbols: Default::default(),
            input_symbols: Default::default(),
            single_arm_reads: Vec::new().into(),
            memory_reads: Vec::new().into(),
        }]
        .into();
        path.checkpoint = checkpoint(&mut solver);
        drop(solver);
        dag.add(vec![path]);
        dag.register(name, id, if flag { "1" } else { "0" }, class);
    }
    let proof = sat(dag.query().prepend_symbolic("P", &sample("Q", 201, Q), None));
    assert_eq!(proof.judged.guard_order, [0]);
    assert_eq!(proof.judged.guard_vector, "1");
    assert_eq!(proof.chain_step_classes, [DagClassKey::new("Q", 201, "0")]);
    let submitted =
        prepare_chain_submission(&dag.directory, "test", &proof.judged, &proof.chain_step_classes, |_, id| id == 101)
            .unwrap();
    assert_eq!(submitted.sample.class_id, Some(7));
    assert_eq!(submitted.sample.post_registers["$encoding"], sample("P", 101, P).pre_registers["$encoding"]);
    assert_eq!(submitted.sample.shadow.unwrap().chained_suffix, [Q.to_le_bytes()]);
}

#[test]
fn 具体倒接未命中后仅显式联合求解可改变旧见证() {
    const ADDI: u32 = 0x0083_0293;
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, ADDI, |s, p| {
        let src = s.declare_bitvector(64, loc());
        let dst = s.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(src)), Box::new(bits64(8, 64))), loc());
        p.pre.insert("x6".into(), Val::Symbolic(src));
        put(p, "x5", Val::Symbolic(dst));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        let x = s.declare_bitvector(64, loc());
        s.assert_eq(Exp::Var(x), bits64(0x4000, 64));
        p.pre.insert("x5".into(), Val::Symbolic(x));
        p.pre.insert("x6".into(), Val::Symbolic(s.declare_bitvector(64, loc())));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_registers.extend([("x5".into(), bits(0x4000)), ("x6".into(), bits(0x100))]);
    let mut query = dag.query();
    assert!(matches!(query.prepend("P", &q, None), ProvenUnsat));
    let proof = sat(query.prepend_symbolic("P", &q, None));
    assert_eq!(proof.judged.sample.pre_registers["x6"], bits(0x3ff8));
    assert_eq!(proof.steps[1].pre_registers["x6"], bits(0x3ff8));
    assert_eq!(proof.steps[1].pre_registers["x5"], bits(0x4000));
    assert_eq!(proof.steps[1].pre_registers["nextPC"], bits(PC + 8));
    assert!(matches!(query.prepend("P", &q, None), ProvenUnsat));
}

#[test]
fn 符号地址的_sd_前递到_ld_不固定旧内存() {
    const SD: u32 = 0x0050_b023;
    const LD: u32 = 0x0000_b303;
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, SD, |s, p| {
        let addr = s.declare_bitvector(64, loc());
        s.assert_eq(Exp::Var(addr), bits64(A, 64));
        let data = s.declare_bitvector(64, loc());
        p.pre.insert("x5".into(), Val::Symbolic(data));
        write(s, p, A, 8, 0, None);
        let Event::WriteMem { address, data: value, .. } = &mut p.memory[0] else { unreachable!() };
        *address = Val::Symbolic(addr);
        *value = Val::Symbolic(data);
        let guard = s.define_const(Exp::Bool(true), loc());
        p.memory_guards.insert(0, Exp::Var(guard));
    })]);
    dag.add(vec![dag.path("Q", 201, LD, |s, p| {
        let data = read(s, p, bv(A), 8, None);
        s.assert_eq(Exp::Var(data), bits64(0x42, 64));
        put(p, "x6", Val::Symbolic(data));
    })]);
    let mut q = sample("Q", 201, LD);
    q.pre_memory = cells(A, &[Some(0x11)]);
    let proof = sat(dag.query().prepend_symbolic("P", &q, None));
    assert_eq!(proof.judged.sample.pre_registers["x5"], bits(0x42));
    assert_eq!(proof.judged.sample.post_registers["x6"], bits(0x42));
    assert_eq!(memory(&proof.judged.sample.pre_memory), memory(&cells(A, &[None; 8])));
}

#[test]
fn 两步未写同址不能读取不同初值() {
    let mut dag = Dag::new();
    for (name, id, word, byte) in [("P", 101, P, 0x11), ("Q", 201, Q, 0x22)] {
        dag.add(vec![dag.path(name, id, word, |s, p| {
            let data = read(s, p, bv(A), 1, None);
            s.assert_eq(Exp::Var(data), bits64(byte, 8));
        })]);
    }
    assert!(matches!(dag.query().prepend_symbolic("P", &sample("Q", 201, Q), None), ProvenUnsat));
}

#[test]
fn 步内最后一次写优先于跨步写() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |s, p| write(s, p, A, 8, 0x11, None))]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        write(s, p, A, 8, 0x22, None);
        let data = read(s, p, bv(A), 8, None);
        put(p, "x6", Val::Symbolic(data));
    })]);
    let proof = sat(dag.query().prepend_symbolic("P", &sample("Q", 201, Q), None));
    assert_eq!(proof.steps[1].post_registers["x6"], bits(0x22));
    assert_eq!(memory(&proof.judged.sample.post_memory)[0], (A, 1, Some(0x22)));
}

#[test]
fn 零字节纯标签写跨步前递() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        let tag = s.declare_bitvector(1, loc());
        s.assert_eq(Exp::Var(tag), bits64(1, 1));
        write(s, p, A, 0, 0, Some(Val::Symbolic(tag)));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        let tag = s.declare_bitvector(1, loc());
        read(s, p, bv(A), 1, Some(tag));
        s.assert_eq(Exp::Var(tag), bits64(1, 1));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_tags.insert(A, false);
    let proof = sat(dag.query().prepend_symbolic("P", &q, None));
    assert_eq!(proof.steps[1].pre_tags.get(&A), Some(&true));
    assert_eq!(proof.judged.sample.post_tags.get(&A), Some(&true));
}

#[test]
fn 八条候选中仅第七条相容且预算只计已尝试路径() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add((101..=108).map(|i| dag.producer(i, if i == 107 { 0x4000 } else { 0 })).collect());
    let mut query = dag.query();
    assert!(matches!(query.prepend_symbolic("P", &q, Some(6)), BudgetExhausted { had_unknown: false }));
    assert_eq!(sat(query.prepend_symbolic("P", &q, None)).judged.path_signature, 107);
}

#[test]
fn 软超时返回未决() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    let mut query = dag.query();
    let outcome = with_interruptible_timeout(Duration::ZERO, || query.prepend_symbolic("P", &q, None));
    assert!(matches!(outcome, Unknown(UnknownReason::SoftTimeout)));
}

#[test]
fn 首条候选内部错误立即传播() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![
        dag.path("P", 101, P, |s, p| {
            read(s, p, bv(A), 1, None);
        }),
        dag.producer(102, 0x4000),
    ]);
    let Event::ReadMem { address, .. } = &mut dag.caches[1].paths[0].path.memory[0] else { unreachable!() };
    *address = Val::Unit;
    assert!(
        matches!(dag.query().prepend_symbolic("P",&q,None),CancelledOrError(CertifyFatal::Internal(ExecError::Type(msg,_))) if msg=="smt_value Unit")
    );
}

#[test]
fn 非末步下一地址见证满足顺序等式仍须证明唯一() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        let jump = s.declare_const(Ty::Bool, loc());
        let next = s.define_const(
            Exp::Ite(Box::new(Exp::Var(jump)), Box::new(bits64(PC + 16, 64)), Box::new(bits64(PC + 4, 64))),
            loc(),
        );
        put(p, "nextPC", Val::Symbolic(next));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    assert!(matches!(
        dag.query().prepend_symbolic("P", &sample("Q", 201, Q), None),
        Unknown(UnknownReason::StateConflict)
    ));
}
