use super::fixture::*;
use isla::isarch::fuzz::{backward::Certification, input_key};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::{
        path_cache::Facts,
        samples::{fast::FastFacts, CertifyOutcome, CertifyResult, JudgeReject, JudgedSample, Sample, UnknownReason},
    },
    ir::Val,
    smt::{
        smtlib::{bits64, Exp, Ty},
        Event, Model, SmtResult, Solver, WriteOpts,
    },
};
use std::collections::BTreeMap;

fn reject(result: CertifyResult<JudgedSample>, expected: JudgeReject) {
    let CertifyOutcome::Rejected(reason) = result.unwrap() else { panic!("应拒绝样本并返回明确原因") };
    assert_eq!(reason, expected);
}

fn tag(n: u64) -> Val<B64> {
    Val::Bits(B64::new(n, 1))
}

fn tag_store(free: bool) -> (Dag, Sample) {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let value = if free { Val::Symbolic(solver.declare_bitvector(1, loc())) } else { tag(1) };
        write(solver, path, A, 0, 0, Some(value));
    })]);
    let mut input = sample("P", 101, P);
    input.pre_tags.insert(A, false);
    input.post_tags.insert(A, true);
    (dag, input)
}

#[test]
fn r01_步内最后写覆盖跨步写() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| write(solver, path, A, 1, 0x11, None))]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        write(solver, path, A, 1, 0x22, None);
        let byte = read(solver, path, bv(A), 1, None);
        let data = solver.define_bitvector(Exp::ZeroExtend(56, Box::new(Exp::Var(byte))), loc());
        put(path, "x6", Val::Symbolic(data));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_memory = cells(A, &[None]);
    q.post_memory = cells(A, &[Some(0x22)]);
    q.checks.written_memory.insert(A);
    q.post_registers.insert("x6".into(), bits(0x22));
    q.checks.written_registers.insert("x6".into());
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.steps[1].post_registers["x6"], bits(0x22));
    assert_eq!(memory(&proof.judged.sample.post_memory), [(A, 1, Some(0x22))]);
}

#[test]
fn r02_零字节提交写的标签跨步前递() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let before = solver.declare_bitvector(1, loc());
        let byte = read(solver, path, bv(A), 1, Some(before));
        solver.assert_eq(Exp::Var(before), bits64(0, 1));
        solver.assert_eq(Exp::Var(byte), bits64(0x33, 8));
        write(solver, path, A, 0, 0, Some(tag(1)));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        let after = solver.declare_bitvector(1, loc());
        read(solver, path, bv(A), 1, Some(after));
        let data = solver.define_bitvector(Exp::ZeroExtend(63, Box::new(Exp::Var(after))), loc());
        put(path, "x6", Val::Symbolic(data));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_tags.insert(A, true);
    q.post_tags.insert(A, true);
    q.pre_memory = cells(A, &[Some(0x33)]);
    q.post_memory = q.pre_memory.clone();
    q.post_registers.insert("x6".into(), bits(1));
    q.checks.written_registers.insert("x6".into());
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.steps[1].post_registers["x6"], bits(1));
    let chain = proof.judged.sample;
    assert_eq!(chain.pre_tags, BTreeMap::from([(A, false)]));
    assert_eq!(chain.post_tags, BTreeMap::from([(A, true)]));
    assert_eq!(memory(&chain.post_memory), [(A, 1, Some(0x33))]);
}

#[test]
fn r03_去重键只纳入初始标签() {
    let (_, zero) = tag_store(false);
    let mut one = zero.clone();
    one.pre_tags.insert(A, true);
    let mut changed_post = zero.clone();
    changed_post.post_tags.insert(A, false);
    assert_eq!(input_key(&zero), input_key(&changed_post));
    assert_ne!(input_key(&zero), input_key(&one));
}

#[test]
fn r04_外部语料拒绝被篡改的标签后态() {
    let (dag, input) = tag_store(false);
    let mut external = serde_json::to_value(input).unwrap();
    external["post_tags"][A.to_string()] = false.into();
    let tampered = serde_json::from_value(external).unwrap();
    reject(dag.query().certify(&tampered, Certification::ExternalCorpus), JudgeReject::PostStateMismatch);
}

#[test]
fn r04_未篡改的外部语料可重验() {
    let (dag, input) = tag_store(false);
    let external = serde_json::from_value(serde_json::to_value(input).unwrap()).unwrap();
    let CertifyOutcome::Accepted(row) = dag.query().certify(&external, Certification::ExternalCorpus).unwrap() else {
        panic!("原始样本应获接纳")
    };
    assert_eq!(row.sample.post_tags, BTreeMap::from([(A, true)]));
}

#[test]
fn r05_同一前态允许两个标签后态() {
    let (dag, input) = tag_store(true);
    reject(dag.query().certify(&input, Certification::Full), JudgeReject::NonUniquePostState);
}

#[test]
fn r09_无证明版本的旧缓存不能免除纯标签写唯一性() {
    let (mut dag, input) = tag_store(true);
    let legacy: Facts = serde_json::from_str(r#"{"guard_unique":true,"post_unique":true,"simple_pre":true}"#).unwrap();
    dag.clauses[0].paths[0].facts = Some((None, legacy));
    reject(dag.query().certify(&input, Certification::Fast), JudgeReject::NonUniquePostState);
}

#[test]
fn r09_新分析不能为自由标签签发完整快速证明() {
    let (dag, _) = tag_store(true);
    let p = &dag.clauses[0].paths[0].path;
    let mut solver = Solver::from_checkpoint(&dag.context, p.checkpoint.clone());
    let facts = FastFacts::analyze(&p.path, &mut solver, &p.records).unwrap();
    assert_eq!(facts.is_complete(), false);
}

#[test]
fn r10_当前求解器原地认证也须拒绝非唯一标签() {
    let (dag, _) = tag_store(true);
    let p = &dag.clauses[0].paths[0].path;
    let mut solver = Solver::from_checkpoint(&dag.context, p.checkpoint.clone());
    let facts = FastFacts::analyze(&p.path, &mut solver, &p.records).unwrap();
    assert!(matches!(solver.check_sat(loc()), SmtResult::Sat));
    let mut witness = p.path.materialize(&mut Model::new(&solver), &dag.shared, "fork", 101, Some(9)).unwrap();
    witness.clause_id = "P".into();
    witness.pre_tags.insert(A, false);
    reject(
        p.path.certify_materialized_typed(
            &mut solver,
            &dag.shared,
            witness,
            String::new(),
            &p.records,
            101,
            &facts,
            |_, _| Ok(()),
        ),
        JudgeReject::NonUniquePostState,
    );
}

#[test]
fn r11_纯标签写占用禁止区域的起始地址() {
    let (mut dag, input) = tag_store(false);
    dag.layout.memory.regions[1].forbidden = true;
    reject(dag.query().certify(&input, Certification::Full), JudgeReject::UninstallableLayout);
}

#[test]
fn r12_平台可安装却不能观测标签后态() {
    let (mut dag, input) = tag_store(false);
    dag.layout.observe_tags = false;
    reject(dag.query().certify(&input, Certification::Full), JudgeReject::UninstallableLayout);
}

fn load_input() -> Sample {
    let mut input = sample("Q", 201, Q);
    input.pre_memory = cells(A, &[Some(0x11)]);
    input.post_memory = input.pre_memory.clone();
    input
}

#[test]
fn r17_不可缓存只读区域的数据读取不可安装() {
    let mut dag = Dag::new();
    let data = &mut dag.layout.memory.regions[1];
    data.writable = false;
    data.cacheable = false;
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
    })]);
    reject(dag.query().certify(&load_input(), Certification::Full), JudgeReject::UninstallableLayout);
}

#[test]
fn 同值写仍须检查写权限() {
    let mut dag = Dag::new();
    dag.layout.memory.regions[1].writable = false;
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
        write(solver, path, A, 1, 0x11, None);
    })]);
    let mut input = load_input();
    input.checks.written_memory.insert(A);
    reject(dag.query().certify(&input, Certification::Full), JudgeReject::UninstallableLayout);
}

#[test]
fn 载荷必须可执行() {
    let mut dag = Dag::new();
    dag.layout.memory.regions[0].executable = false;
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    reject(dag.query().certify(&sample("Q", 201, Q), Certification::Full), JudgeReject::UninstallableLayout);
}

#[test]
fn 载荷之后恰余二百五十六字节仍不足以安装测试桩() {
    let mut dag = Dag::new();
    dag.layout.reserved[1] = PC + 4 + 256;
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    reject(dag.query().certify(&sample("Q", 201, Q), Certification::Full), JudgeReject::UninstallableLayout);
}

#[test]
fn 载荷之后余二百五十七字节可安装测试桩() {
    let mut dag = Dag::new();
    dag.layout.reserved[1] = PC + 4 + 257;
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    let CertifyOutcome::Accepted(row) = dag.query().certify(&sample("Q", 201, Q), Certification::Full).unwrap() else {
        panic!("测试桩应有足够空间")
    };
    assert_eq!(row.path_signature, 201);
}

fn competing_load(mode: Certification, expected: u64) -> CertifyResult<JudgedSample> {
    let mut dag = Dag::new();
    dag.add(vec![
        dag.path("Q", 201, Q, |solver, path| {
            read(solver, path, bv(A), 1, None);
        }),
        dag.path("Q", 202, Q, |solver, path| {
            let data = read(solver, path, bv(A + 7), 1, None);
            solver.assert_eq(Exp::Var(data), bits64(expected, 8));
        }),
    ]);
    dag.query().certify(&load_input(), mode)
}

#[test]
fn r19_竞争路径读取同槽补齐字节() {
    reject(competing_load(Certification::Full, 0x5a), JudgeReject::AmbiguousCrossPath);
}

#[test]
fn r19_快速分类也能接纳读取补齐字节的竞争路径() {
    reject(competing_load(Certification::Fast, 0x5a), JudgeReject::AmbiguousCrossPath);
}

#[test]
fn r19_补齐字节不能任意取值() {
    let CertifyOutcome::Accepted(row) = competing_load(Certification::Fast, 0x59).unwrap() else {
        panic!("补齐字节应排除要求 0x59 的路径")
    };
    assert_eq!(row.path_signature, 201);
}

#[test]
fn r20_缺失初始标签不能排除竞争路径() {
    let mut dag = Dag::new();
    dag.add(vec![
        dag.path("Q", 201, Q, |solver, path| {
            read(solver, path, bv(A), 1, None);
        }),
        dag.path("Q", 202, Q, |solver, path| {
            let unknown = solver.declare_bitvector(1, loc());
            read(solver, path, bv(A), 1, Some(unknown));
            solver.assert_eq(Exp::Var(unknown), bits64(1, 1));
        }),
    ]);
    assert!(matches!(
        dag.query().certify(&load_input(), Certification::Full),
        Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput))
    ));
}

#[test]
fn r25_同路径读已知或补齐字节使返回值不唯一() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        let choice = solver.declare_const(Ty::Bool, loc());
        let address = solver.define_bitvector(
            Exp::Ite(Box::new(Exp::Var(choice)), Box::new(bits64(A, 64)), Box::new(bits64(A + 1, 64))),
            loc(),
        );
        let data = read(solver, path, Val::Symbolic(address), 1, None);
        path.result = Val::Symbolic(data);
    })]);
    let mut input = load_input();
    input.result = serde_json::json!({"bits":"00010001"});
    reject(dag.query().certify(&input, Certification::Full), JudgeReject::NonUniquePostState);
}

#[test]
fn r26_竞争读取显式空初值安装时的反码() {
    let mut dag = Dag::new();
    dag.add(vec![
        dag.path("Q", 201, Q, |solver, path| write(solver, path, A, 1, 0x11, None)),
        dag.path("Q", 202, Q, |solver, path| {
            let data = read(solver, path, bv(A), 1, None);
            solver.assert_eq(Exp::Var(data), bits64(0xee, 8));
        }),
    ]);
    let mut input = load_input();
    input.pre_memory = cells(A, &[None]);
    input.checks.written_memory.insert(A);
    reject(dag.query().certify(&input, Certification::Fast), JudgeReject::AmbiguousCrossPath);
}

#[test]
fn 失败的独占写不提交数据和标签() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        write(solver, path, A, 1, 0x22, Some(tag(1)));
        let Event::WriteMem { value, opts, .. } = &mut path.memory[0] else { unreachable!() };
        *opts = WriteOpts::exclusive();
        *value = solver.define_const(Exp::Bool(false), loc());
        let after = solver.declare_bitvector(1, loc());
        let data = read(solver, path, bv(A), 1, Some(after));
        path.result = Val::Symbolic(
            solver.define_bitvector(Exp::Concat(Box::new(Exp::Var(after)), Box::new(Exp::Var(data))), loc()),
        );
    })]);
    let mut input = load_input();
    input.pre_tags.insert(A, false);
    let CertifyOutcome::Accepted(row) = dag.query().certify(&input, Certification::Full).unwrap() else {
        panic!("应接纳失败的独占写")
    };
    assert_eq!(row.sample.result, serde_json::json!({"bits":"000010001"}));
    assert_eq!(row.sample.checks.written_memory.len(), 0);
    assert_eq!(row.sample.post_tags, BTreeMap::from([(A, false)]));
}
