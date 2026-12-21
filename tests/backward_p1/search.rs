use super::fixture::*;
use isla::isarch::{
    fuzz::backward::BackwardChainOutcome::*,
    resident::{PathPositionSemantics as Position, ResidentPath},
};
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::{Sample, ShadowSpec, UnknownReason},
    ir::Val,
    smt::smtlib::{bits64, Exp},
};

fn fixed_producer(dag: &Dag) -> ResidentPath<B64> {
    dag.path("P", 101, P, |solver, path| {
        solver.assert_eq(Exp::Var(sym(path, "PC")), bits64(PC + 4, 64));
        solver.assert_eq(Exp::Var(sym(path, "nextPC")), bits64(PC + 8, 64));
        preserve(path, "x1", 101);
        put(path, "x5", bv(0x4000));
    })
}

fn with_legacy_first(second: bool) -> (Dag, Sample) {
    let mut dag = Dag::new();
    let mut paths = vec![fixed_producer(&dag)];
    if second {
        paths.push(dag.producer(102, 0x4000));
    }
    dag.add(paths);
    dag.caches[0].paths[0].coverage.position = Position::Fixed { pc: PC + 4 };
    let q = dag.anchor();
    (dag, q)
}

#[test]
fn r07_唯一候选在求解前无法重定位() {
    let (dag, q) = with_legacy_first(false);
    assert!(matches!(dag.query().prepend("P", &q, None), Unknown(UnknownReason::Relocation)));
}

#[test]
fn r08_首条不相容且仍有未搜候选() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x10), dag.producer(102, 0x4000)]);
    assert!(matches!(dag.query().prepend("P", &q, Some(1)), BudgetExhausted { had_unknown: false }));
}

#[test]
fn r13_唯一可满足候选的数据槽与扩展后载荷冲突() {
    let mut dag = Dag::new();
    // P 单独安装时数据槽在代码之后。加入 Q、R 后，R 占用了该槽的低四字节。
    dag.isa.platform.harness.reserved[0] = PC + 0x100;
    dag.add(vec![dag.path("P", 101, P, |solver, path| write(solver, path, PC + 15, 1, 0x11, None))]);
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    dag.add(vec![dag.path("R", 301, R, |_, _| {})]);
    let mut qr = sample("Q", 201, Q);
    qr.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![R.to_le_bytes().to_vec()],
        ..Default::default()
    });
    qr.post_registers.insert("PC".into(), bits(PC + 4));
    qr.post_registers.insert("nextPC".into(), bits(PC + 8));
    assert!(matches!(dag.query().prepend("P", &qr, None), Unknown(UnknownReason::AddressConflict)));
}

#[test]
fn r14_见证可取目标值但后缀不能读取非确定寄存器() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let free = solver.declare_bitvector(64, loc());
        put(path, "x5", Val::Symbolic(free));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        let src = solver.declare_bitvector(64, loc());
        path.pre.insert("x5".into(), Val::Symbolic(src));
        path.post.insert("x5".into(), Val::Symbolic(src));
        path.register_write_guards.insert("x5".into(), Exp::Bool(false));
        put(path, "x6", Val::Symbolic(src));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_registers.insert("x5".into(), bits(0x4000));
    q.post_registers.insert("x5".into(), bits(0x4000));
    q.post_registers.insert("x6".into(), bits(0x4000));
    q.checks.preserved_registers.insert("x5".into());
    q.checks.written_registers.insert("x6".into());
    assert!(matches!(dag.query().prepend("P", &q, None), Unknown(UnknownReason::StateConflict)));
}

#[test]
fn r15_后缀的异常竞争路径也须参加认证() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    // 该竞争路径不可能作为前导退休，但作为末步不能被预筛掉。
    dag.add(vec![dag.path("other", 301, Q, |solver, path| {
        preserve(path, "x5", 0x4000);
        let data = read(solver, path, bv(A), 1, None);
        solver.assert_eq(Exp::Var(data), bits64(0x11, 8));
        path.result = Val::Ctor(dag.exception, Box::new(Val::Unit));
    })]);
    assert!(matches!(dag.query().prepend("P", &q, None), Unknown(UnknownReason::MissingInput)));
}

#[test]
fn r18_首条未决且仍有未搜候选() {
    let (dag, q) = with_legacy_first(true);
    assert!(matches!(dag.query().prepend("P", &q, Some(1)), BudgetExhausted { had_unknown: true }));
}

#[test]
fn 预算恰好覆盖全部不相容候选时才可证明不可满足() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x10)]);
    assert!(matches!(dag.query().prepend("P", &q, Some(1)), ProvenUnsat));
}

#[test]
fn 先未决后可满足时接纳第二条() {
    let (dag, q) = with_legacy_first(true);
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.judged.path_signature, 102);
}

#[test]
fn 先未决其余路径均不可满足时保留未决() {
    let mut dag = Dag::new();
    dag.add(vec![fixed_producer(&dag), dag.producer(102, 0x10), dag.producer(103, 0x20)]);
    dag.caches[0].paths[0].coverage.position = Position::Fixed { pc: PC + 4 };
    let q = dag.anchor();
    assert!(matches!(dag.query().prepend("P", &q, None), Unknown(UnknownReason::Relocation)));
}

#[test]
fn 搜索完整且所有候选不可满足() {
    let mut dag = Dag::new();
    dag.add(vec![dag.producer(101, 0x10), dag.producer(102, 0x20)]);
    let q = dag.anchor();
    assert!(matches!(dag.query().prepend("P", &q, None), ProvenUnsat));
}
