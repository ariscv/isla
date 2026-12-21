use super::fixture::*;
use isla::isarch::fuzz::{
    backward::BackwardChainOutcome, input_key, prepare_chain_submission, Classification, DagClassKey,
};
use isla_lib::{
    executor::{
        samples::{CertifyOutcome, JudgedSample, Sample, ShadowSpec, Terminal},
        RegionMergeRecord, RegionRecordOutcome,
    },
    ir::{regions::RegionPoint, Val, TOP_LEVEL_LET},
    smt::{
        checkpoint,
        smtlib::{bits64, Exp},
        Solver,
    },
};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

#[test]
fn a01_同子句第二条路径满足具体前态() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x10), dag.producer(102, 0x4000)]);
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.judged.path_signature, 102);
    assert_eq!(
        proof.judged.sample.pre_registers,
        BTreeMap::from([
            ("PC".into(), bits(PC)),
            ("nextPC".into(), bits(PC + 4)),
            ("$encoding".into(), json!({"bits":format!("{P:032b}")})),
            ("x1".into(), bits(102)),
        ])
    );
    assert_eq!(proof.judged.sample.post_registers["x5"], bits(0x4000));
}

#[test]
fn a02_八条可退休路径中仅第七条相容() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(
        [1, 2, 3, 4, 5, 6, 0x4000, 8].into_iter().enumerate().map(|(i, x)| dag.producer(101 + i as u64, x)).collect(),
    );
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.judged.sample.path_signature, 107);
    assert_eq!(proof.judged.sample.pre_registers["x1"], bits(107));
}

#[test]
fn a03_静态排除异常且合并路径必须顺序退休() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    let trap = dag.path("P", 101, P, |_, path| {
        preserve(path, "x1", 2);
        put(path, "x5", bv(0x4000));
        path.result = Val::Ctor(dag.exception, Box::new(Val::Unit));
    });
    let merged = dag.path("P", 102, P, |solver, path| {
        let src = solver.declare_bitvector(64, loc());
        solver.assert(Exp::Bvule(Box::new(Exp::Var(src)), Box::new(bits64(1, 64))));
        path.pre.insert("x1".into(), Val::Symbolic(src));
        path.post.insert("x1".into(), Val::Symbolic(src));
        path.register_write_guards.insert("x1".into(), Exp::Bool(false));
        put(path, "x5", bv(0x4000));
        let tag = solver.define_const(
            Exp::Ite(
                Box::new(Exp::Eq(Box::new(Exp::Var(src)), Box::new(bits64(1, 64)))),
                Box::new(dag.success.to_smt()),
                Box::new(dag.exception.to_smt()),
            ),
            loc(),
        );
        path.result =
            Val::SymbolicCtor(tag, [(dag.success, Val::Unit), (dag.exception, Val::Unit)].into_iter().collect());
    });
    dag.add(vec![trap, merged]);
    // 静态排除的路径不占求解预算。
    let proof = sat(dag.query().prepend("P", &q, Some(1)));
    assert_eq!(proof.judged.path_signature, 102);
    let [p, q] = proof.steps.as_slice() else { panic!("需要两步证明") };
    assert_eq!(p.terminal, Terminal::Normal);
    assert_eq!(p.result, json!({"ctor":"Retire_Success","value":{"unit":true}}));
    assert_eq!(p.pre_registers["x1"], bits(1));
    assert_eq!(p.pre_registers["PC"], bits(0x8000_1000));
    assert_eq!(p.post_registers["nextPC"], bits(0x8000_1004));
    assert_eq!(q.pre_registers["PC"], bits(0x8000_1004));
    assert_eq!(q.pre_registers["nextPC"], bits(0x8000_1008));
}

#[test]
fn a04_已退休的跳转不能作为顺序前导() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.path("P", 101, P, |_, path| {
        put(path, "x5", bv(0x4000));
        put(path, "nextPC", bv(PC + 12));
    })]);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}

#[test]
fn a05_sd_给_ld_前递八字节而不固定初始内存() {
    const SD: u32 = 0x0050_b023;
    const LD: u32 = 0x0000_b303;
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, SD, |solver, path| write(solver, path, A, 8, 0x42, None))]);
    dag.add(vec![dag.path("Q", 201, LD, |solver, path| {
        let data = read(solver, path, bv(A), 8, None);
        put(path, "x6", Val::Symbolic(data));
    })]);
    let mut q = sample("Q", 201, LD);
    q.pre_memory = cells(A, &[Some(0x42), Some(0), Some(0), Some(0), Some(0), Some(0), Some(0), Some(0)]);
    q.post_memory = q.pre_memory.clone();
    q.post_registers.insert("x6".into(), bits(0x42));
    q.checks.written_registers.insert("x6".into());
    let proof = sat(dag.query().prepend("P", &q, None));
    let chain = proof.judged.sample;
    assert_eq!(memory(&chain.pre_memory), memory(&cells(A, &[None; 8])));
    assert_eq!(memory(&chain.post_memory), memory(&q.pre_memory));
    assert_eq!(chain.post_registers["x6"], bits(0x42));
    assert_eq!(chain.checks.written_memory, BTreeSet::from([A, A + 1, A + 2, A + 3, A + 4, A + 5, A + 6, A + 7]));
}

fn guarded_chain() -> (Dag, Sample) {
    let mut dag = Dag::new();
    for (clause, sig, word, reg, addr, byte, id, guard) in [
        ("P", 101, P, "x5", A, 0x11, 7, true),
        ("Q", 201, Q, "x6", A + 1, 0x22, 9, false),
        ("R", 301, R, "x7", A + 2, 0x33, 12, true),
    ] {
        let mut path = dag.path(clause, sig, word, |solver, path| {
            put(path, reg, bv(byte));
            write(solver, path, addr, 1, byte, None);
        });
        let mut solver = Solver::from_checkpoint(&dag.context, path.checkpoint);
        let condition = solver.define_const(Exp::Bool(guard), loc());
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
        dag.register(clause, sig, if guard { "1" } else { "0" }, id);
    }
    let mut qr = sample("Q", 201, Q);
    qr.mode = "merge".into();
    qr.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![R.to_le_bytes().to_vec()],
        ..Default::default()
    });
    qr.post_registers = BTreeMap::from([
        ("$encoding".into(), json!({"bits": format!("{Q:032b}")})),
        ("PC".into(), bits(PC + 4)),
        ("nextPC".into(), bits(PC + 8)),
        ("x6".into(), bits(0x22)),
        ("x7".into(), bits(0x33)),
    ]);
    qr.pre_memory = cells(A + 1, &[None, None]);
    qr.post_memory = cells(A + 1, &[Some(0x22), Some(0x33)]);
    qr.checks.written_registers = BTreeSet::from(["x6".into(), "x7".into()]);
    qr.checks.written_memory = BTreeSet::from([A + 1, A + 2]);
    (dag, qr)
}

fn check_submission(dag: &Dag, judged: &JudgedSample, steps: &[DagClassKey]) {
    let mut claimed = None;
    let submitted = prepare_chain_submission(&dag.directory, "test", judged, steps, |candidate, signature| {
        claimed = Some((signature, input_key(candidate)));
        true
    })
    .expect("首次提交必须认领成功");
    assert_eq!(claimed, Some((101, input_key(&submitted.sample))));
    assert_eq!(submitted.identity, dag.directory.entries[&101]);
    assert_eq!(submitted.certificate["path_signature"], 101);
    assert_eq!(submitted.certificate["sample"], serde_json::to_value(&submitted.sample).unwrap());
    assert_eq!(submitted.certificate["chain_step_classes"], serde_json::to_value(steps).unwrap());
    let sample = &submitted.sample;
    assert_eq!((sample.clause_id.as_str(), sample.path_signature, sample.class_id), ("P", 101, Some(7)));
    assert_eq!(sample.pre_registers["$encoding"], json!({"bits": format!("{P:032b}")}));
    assert_eq!(sample.post_registers["$encoding"], sample.pre_registers["$encoding"]);
    let spec = sample.shadow.as_ref().unwrap();
    assert!(spec.chain_is_certified());
    assert_eq!(spec.chained_suffix, [Q.to_le_bytes(), R.to_le_bytes()]);
    assert_eq!(submitted.payload_chain_classes, [DagClassKey::new("Q", 201, "0"), DagClassKey::new("R", 301, "1")]);
    assert_eq!(
        submitted.payload_classes(),
        [DagClassKey::new("P", 101, "1"), DagClassKey::new("Q", 201, "0"), DagClassKey::new("R", 301, "1")]
    );
}

fn check_external(dag: &Dag, chain: &Sample) {
    let external = serde_json::from_slice(&serde_json::to_vec(chain).unwrap()).unwrap();
    let CertifyOutcome::Accepted((row, steps)) =
        dag.query().certify_with_steps(&external, Classification::ExternalCorpus).unwrap()
    else {
        panic!("三步外部链应通过重验")
    };
    assert_eq!((row.sample.clause_id.as_str(), row.path_signature, row.guard_vector.as_str()), ("P", 101, "1"));
    assert_eq!(row.sample.class_id, Some(7));
    assert_eq!(steps, [DagClassKey::new("Q", 201, "0"), DagClassKey::new("R", 301, "1")]);
    assert_eq!(row.sample.post_registers, chain.post_registers);
    assert_eq!(memory(&row.sample.post_memory), memory(&chain.post_memory));
    assert_eq!(row.sample.post_tags, chain.post_tags);
    assert_eq!(serde_json::to_value(&row.sample.checks).unwrap(), serde_json::to_value(&chain.checks).unwrap());
    check_submission(dag, &row, &steps);
}

#[test]
fn a06_前插重组主指令身份后缀守卫类和累计后态() {
    let (dag, qr) = guarded_chain();
    let mut query = dag.query();
    assert!(query.catalog.signature_for("P", 101).is_some());
    let proof = sat(query.prepend("P", &qr, None));
    check_submission(&dag, &proof.judged, &proof.chain_step_classes);
    assert_eq!(proof.judged.path_signature, 101);
    assert_eq!(proof.judged.guard_vector, "1");
    let chain = proof.judged.sample;
    assert_eq!((chain.clause_id.as_str(), chain.path_signature, chain.class_id), ("P", 101, Some(7)));
    assert_eq!(chain.pre_registers["$encoding"], json!({"bits":format!("{P:032b}")}));
    assert_eq!(chain.shadow.as_ref().unwrap().chained_suffix, [Q.to_le_bytes(), R.to_le_bytes()]);
    assert_eq!(proof.chain_step_classes, [DagClassKey::new("Q", 201, "0"), DagClassKey::new("R", 301, "1")]);
    assert_eq!(
        chain.post_registers,
        BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{P:032b}")})),
            ("PC".into(), bits(PC + 8)),
            ("nextPC".into(), bits(PC + 12)),
            ("x5".into(), bits(0x11)),
            ("x6".into(), bits(0x22)),
            ("x7".into(), bits(0x33))
        ])
    );
    assert_eq!(memory(&chain.post_memory), vec![(A, 1, Some(0x11)), (A + 1, 1, Some(0x22)), (A + 2, 1, Some(0x33))]);
    assert_eq!(chain.checks.written_registers, BTreeSet::from(["x5".into(), "x6".into(), "x7".into()]));
    assert_eq!(chain.checks.written_memory, BTreeSet::from([A, A + 1, A + 2]));
    check_external(&dag, &chain);
}

#[test]
fn a06_独立三步外部链验证提交身份和覆盖归属() {
    let (dag, qr) = guarded_chain();
    let mut pqr = chain(6);
    pqr.mode = "merge".into();
    pqr.class_id = Some(7);
    pqr.shadow.as_mut().unwrap().chained_suffix.push(R.to_le_bytes().to_vec());
    pqr.post_registers.extend([
        ("PC".into(), bits(PC + 8)),
        ("nextPC".into(), bits(PC + 12)),
        ("x5".into(), bits(0x11)),
        ("x6".into(), bits(0x22)),
        ("x7".into(), bits(0x33)),
    ]);
    pqr.pre_memory = cells(A, &[None; 3]);
    pqr.post_memory = cells(A, &[Some(0x11), Some(0x22), Some(0x33)]);
    pqr.checks.written_registers = BTreeSet::from(["x5".into(), "x6".into(), "x7".into()]);
    pqr.checks.written_memory = BTreeSet::from([A, A + 1, A + 2]);
    let CertifyOutcome::Accepted((q, suffix)) =
        dag.query().certify_with_steps(&qr, Classification::ExternalCorpus).unwrap()
    else {
        panic!("双步锚点应通过重验")
    };
    assert_eq!(q.sample.post_registers, qr.post_registers);
    assert_eq!(suffix, [DagClassKey::new("R", 301, "1")]);
    check_external(&dag, &pqr);
}

#[test]
fn a06_前向合成的提交样本保留主编码并通过外部重验() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        put(path, "x5", bv(0x11));
        write(solver, path, A, 1, 0x11, None);
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        preserve(path, "x5", 0x11);
        put(path, "x6", bv(0x31));
        write(solver, path, A + 1, 1, 0x31, None);
    })]);
    dag.register("P", 101, "", 7);
    dag.register("Q", 201, "", 9);
    let mut query = dag.query();
    let CertifyOutcome::Accepted(parent) = query.certify(&sample("P", 101, P), Classification::Certified).unwrap()
    else {
        panic!("单指令父样本应通过认证")
    };
    assert!(parent.sample.shadow.is_none());
    assert!(!parent.sample.post_registers.contains_key("$encoding"));
    let mut rng = ChaCha8Rng::seed_from_u64(42);
    let Ok((judged, steps)) = query.synthesize_chained_sequence(parent, &mut rng, Duration::from_secs(5)) else {
        panic!("应从单指令父样本合成 P → Q")
    };
    let submitted = prepare_chain_submission(&dag.directory, "test", &judged, &steps, |_, _| true).unwrap();
    let chain = &submitted.sample;
    assert_eq!(chain.shadow.as_ref().unwrap().chained_suffix, [Q.to_le_bytes()]);
    assert_eq!(submitted.payload_chain_classes, [DagClassKey::new("Q", 201, "")]);
    assert_eq!(chain.pre_registers["$encoding"], json!({"bits": format!("{P:032b}")}));
    assert_eq!(chain.post_registers.get("$encoding"), Some(&chain.pre_registers["$encoding"]), "提交后态应保留主编码");

    // 直接导出提交样本，跨进程重验不能借用合成时的认证位。
    let external: Sample = serde_json::from_slice(&serde_json::to_vec(chain).unwrap()).unwrap();
    assert!(!external.shadow.as_ref().unwrap().chain_is_certified());
    let CertifyOutcome::Accepted((row, suffix)) =
        query.certify_with_steps(&external, Classification::ExternalCorpus).unwrap()
    else {
        panic!("前向链的实际提交样本应通过外部重验")
    };
    assert_eq!(suffix, submitted.payload_chain_classes);
    assert_eq!(row.sample.post_registers, chain.post_registers);
    assert_eq!(
        row.sample.post_registers,
        BTreeMap::from([
            ("$encoding".into(), json!({"bits": format!("{P:032b}")})),
            ("PC".into(), bits(PC + 4)),
            ("nextPC".into(), bits(PC + 8)),
            ("x5".into(), bits(0x11)),
            ("x6".into(), bits(0x31)),
        ])
    );
    assert_eq!(memory(&row.sample.post_memory), memory(&chain.post_memory));
    assert_eq!(memory(&row.sample.post_memory), [(A, 1, Some(0x11)), (A + 1, 1, Some(0x31))]);
    assert_eq!(row.sample.post_tags, chain.post_tags);
    assert_eq!(row.sample.checks, chain.checks);
}

#[test]
fn a06_整链已有六条时拒绝前插() {
    let mut dag = Dag::new();
    let mut q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    q.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![Q.to_le_bytes().to_vec(); 5],
        ..Default::default()
    });
    q.post_registers.insert("$encoding".into(), q.pre_registers["$encoding"].clone());
    q.post_registers.insert("PC".into(), bits(PC + 20));
    q.post_registers.insert("nextPC".into(), bits(PC + 24));
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}

#[test]
fn a06_已有五条可前插至六条() {
    let mut dag = Dag::new();
    let mut q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    q.shadow = Some(ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![Q.to_le_bytes().to_vec(); 4],
        ..Default::default()
    });
    q.post_registers.insert("$encoding".into(), q.pre_registers["$encoding"].clone());
    q.post_registers.insert("PC".into(), bits(PC + 16));
    q.post_registers.insert("nextPC".into(), bits(PC + 20));
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.steps.len(), 6);
    assert_eq!(proof.judged.sample.shadow.unwrap().chained_suffix, vec![Q.to_le_bytes(); 5]);
    assert_eq!(proof.judged.sample.post_registers["nextPC"], bits(PC + 24));
}

#[test]
fn a06_含前导序列的锚点不属于合法倒接域() {
    let mut dag = Dag::new();
    let mut q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x4000)]);
    q.shadow = Some(ShadowSpec { prelude: vec![0x0ff0000fu32.to_le_bytes().to_vec()], ..Default::default() });
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}

#[test]
fn a06_生产分类和语料目录消费已认证的双步载荷() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |_, _| {})]);
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    dag.register("P", 101, "", 7);
    dag.register("Q", 201, "", 9);
    let mut query = dag.query();
    let input = chain(8);
    let isla_lib::executor::samples::CertifyOutcome::Accepted((row, steps)) =
        query.certify_with_steps(&input, Classification::Certified).unwrap()
    else {
        panic!("合法链必须可重验")
    };
    let (identity, entry) = query.corpus_entry(&row, &steps);
    assert_eq!(identity, dag.directory.entries[&101]);
    assert_eq!(entry.sample.class_id, Some(7));
    assert_eq!(entry.sample.pre_registers["$encoding"], json!({"bits":format!("{P:032b}")}));
    let spec = entry.sample.shadow.unwrap();
    assert!(spec.chain_is_certified());
    assert_eq!(spec.chained_suffix, [Q.to_le_bytes()]);
    assert_eq!(entry.chain_step_classes, [DagClassKey::new("Q", 201, "")]);
}
