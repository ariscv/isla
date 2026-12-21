use super::fixture::*;
use isla::isarch::fuzz::{backward::BackwardChainOutcome, input_key, Classification};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::{
        path_cache::Facts,
        samples::{
            fast::FastFacts, profile, CertifyOutcome, CertifyResult, JudgeReject, JudgedSample, Sample, UnknownReason,
        },
    },
    ir::Val,
    smt::{
        smtlib::{bits64, Exp, Ty},
        Event, Model, SmtResult, Solver, WriteOpts,
    },
};
use std::collections::BTreeMap;

fn reject(result: CertifyResult<JudgedSample>, expected: JudgeReject) {
    match result.unwrap() {
        CertifyOutcome::Rejected(reason) => assert_eq!(reason, expected),
        CertifyOutcome::Accepted(row) => panic!("期望拒绝 {expected:?}，实际接纳路径 {}", row.path_signature),
        CertifyOutcome::Unknown(reason) => panic!("期望拒绝 {expected:?}，实际未决 {reason:?}"),
    }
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
    assert_eq!(input.ret_val, "(|Retire_Success| (_ unit))");
    let mut external = serde_json::to_value(input).unwrap();
    external["post_tags"][A.to_string()] = false.into();
    let tampered = serde_json::from_value(external).unwrap();
    reject(dag.query().certify(&tampered, Classification::ExternalCorpus), JudgeReject::PostStateMismatch);
}

#[test]
fn r04_未篡改的外部语料可重验() {
    let (dag, input) = tag_store(false);
    let external = serde_json::from_value(serde_json::to_value(input).unwrap()).unwrap();
    let CertifyOutcome::Accepted(row) = dag.query().certify(&external, Classification::ExternalCorpus).unwrap() else {
        panic!("原始样本应获接纳")
    };
    assert_eq!(row.sample.ret_val, "(|Retire_Success| (_ unit))");
    assert_eq!(row.sample.pre_tags, BTreeMap::from([(A, false)]));
    assert_eq!(row.sample.post_tags, BTreeMap::from([(A, true)]));
}

#[test]
fn r05_同一前态允许两个标签后态() {
    let (dag, input) = tag_store(true);
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::NonUniquePostState);
}

#[test]
fn r09_无证明版本的旧缓存不能免除纯标签写唯一性() {
    let (mut dag, input) = tag_store(true);
    let legacy: Facts = serde_json::from_str(r#"{"guard_unique":true,"post_unique":true,"simple_pre":true}"#).unwrap();
    assert_eq!(legacy.proof_version, None);
    let saved = serde_json::to_vec(&legacy).unwrap();
    let restored: Facts = serde_json::from_slice(&saved).unwrap();
    assert_eq!(restored, legacy);
    dag.caches[0].facts[0] = restored;
    reject(dag.query().certify(&input, Classification::Fast), JudgeReject::NonUniquePostState);
}

#[test]
fn r09_新版确定标签写的证明可往返并命中快档() {
    let (mut dag, input) = tag_store(false);
    supply_v2(&mut dag);
    let saved = serde_json::to_vec(&dag.caches[0].facts[0]).unwrap();
    let restored: Facts = serde_json::from_slice(&saved).unwrap();
    assert_eq!(restored.proof_version, Some(2));
    assert_eq!(restored, dag.caches[0].facts[0]);
    dag.caches[0].facts[0] = restored;
    let CertifyOutcome::Accepted(row) = fast(&dag, &input, 1).unwrap() else { panic!("确定标签应被接纳") };
    assert_eq!(row.sample.post_tags, BTreeMap::from([(A, true)]));
}

// 消费端显式提供新版证明，只替换版本，三个证明条件仍来自真实分析器。
fn supply_v2(dag: &mut Dag) {
    for fact in dag.caches.iter_mut().flat_map(|cache| &mut cache.facts) {
        fact.proof_version = Some(FastFacts::PROOF_VERSION);
    }
}

#[test]
fn r09_旧分析器不得提前签发新版证明() {
    let (dag, _) = tag_store(true);
    assert_eq!(dag.caches[0].facts[0].proof_version, None);
}

fn fast(dag: &Dag, input: &Sample, calls: u64) -> CertifyResult<JudgedSample> {
    let mut query = dag.query();
    for fact in &query.facts {
        assert_eq!(Facts::from(fact.clone()).proof_version, Some(2));
        assert!(fact.is_complete());
    }
    profile::reset();
    let result = query.certify(input, Classification::Fast);
    let stages = profile::take();
    assert_eq!(stages.get("fast_bind").map(|m| m.calls), Some(calls));
    assert_eq!(stages.get("bind").map(|m| m.calls), None);
    result
}

#[test]
fn r09_新分析不能为自由标签签发完整快速证明() {
    let (dag, _) = tag_store(true);
    let p = &dag.caches[0].paths[0];
    let mut solver = Solver::from_checkpoint(&dag.context, p.checkpoint.clone());
    let facts = FastFacts::analyze(&p.path, &mut solver, &p.records).unwrap();
    assert_eq!(facts.is_complete(), false);
}

#[test]
fn r10_当前求解器原地认证也须拒绝非唯一标签() {
    let (dag, _) = tag_store(true);
    let p = &dag.caches[0].paths[0];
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
            Some(&facts),
            |_, _| Ok(()),
        ),
        JudgeReject::NonUniquePostState,
    );
}

#[test]
fn r11_纯标签写占用禁止区域的起始地址() {
    let (mut dag, input) = tag_store(false);
    dag.isa.platform.regions[1].forbidden = true;
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::UninstallableLayout);
}

#[test]
fn r12_平台可安装却不能观测标签后态() {
    let (mut dag, input) = tag_store(false);
    dag.isa.observe_tags = false;
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::UninstallableLayout);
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
    let data = &mut dag.isa.platform.regions[1];
    data.attributes.writable = false;
    data.attributes.cacheable = false;
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
    })]);
    reject(dag.query().certify(&load_input(), Classification::Certified), JudgeReject::UninstallableLayout);
}

#[test]
fn 同值写仍须检查写权限() {
    let mut dag = Dag::new();
    dag.isa.platform.regions[1].attributes.writable = false;
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
        write(solver, path, A, 1, 0x11, None);
    })]);
    let mut input = load_input();
    input.checks.written_memory.insert(A);
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::UninstallableLayout);
}

#[test]
fn r12_平台可观测却不能安装初始标签() {
    let (mut dag, input) = tag_store(false);
    dag.isa.install_tags = false;
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::UninstallableLayout);
}

#[test]
fn r17_可缓存只读区域可以读取() {
    let mut dag = Dag::new();
    dag.isa.platform.regions[1].attributes.writable = false;
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
    })]);
    let CertifyOutcome::Accepted(row) = dag.query().certify(&load_input(), Classification::Certified).unwrap() else {
        panic!("可缓存只读区域应可读取")
    };
    assert_eq!(memory(&row.sample.post_memory), [(A, 1, Some(0x11))]);
}

fn payload(executable: bool, remaining: u64) -> CertifyResult<JudgedSample> {
    let mut dag = Dag::new();
    dag.isa.platform.regions[0].attributes.executable = executable;
    dag.isa.platform.harness.reserved[1] = PC + 8 + remaining;
    dag.add(vec![dag.path("P", 101, P, |_, _| {})]);
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    let input = chain(1);
    assert_eq!(input.shadow.as_ref().unwrap().chained_suffix, [Q.to_le_bytes()]);
    dag.query().certify(&input, Classification::Certified)
}

#[test]
fn 载荷必须可执行() {
    reject(payload(false, 257), JudgeReject::UninstallableLayout);
}

#[test]
fn 载荷之后恰余二百五十六字节仍不足以安装测试桩() {
    reject(payload(true, 256), JudgeReject::UninstallableLayout);
}

#[test]
fn 载荷之后余二百五十七字节可安装测试桩() {
    let CertifyOutcome::Accepted(row) = payload(true, 257).unwrap() else { panic!("测试桩应有足够空间") };
    assert_eq!(row.path_signature, 101);
    assert_eq!(row.sample.shadow.unwrap().chained_suffix, [Q.to_le_bytes()]);
}

fn competing_load(mode: Classification, expected: u64) -> CertifyResult<JudgedSample> {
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
    if mode == Classification::Fast {
        supply_v2(&mut dag);
        fast(&dag, &load_input(), 2)
    } else {
        dag.query().certify(&load_input(), mode)
    }
}

#[test]
fn r19_竞争路径读取同槽补齐字节() {
    reject(competing_load(Classification::Certified, 0x5a), JudgeReject::AmbiguousCrossPath);
}

#[test]
fn r19_快速分类也能接纳读取补齐字节的竞争路径() {
    reject(competing_load(Classification::Fast, 0x5a), JudgeReject::AmbiguousCrossPath);
}

#[test]
fn r19_补齐字节不能任意取值() {
    let CertifyOutcome::Accepted(row) = competing_load(Classification::Fast, 0x59).unwrap() else {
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
        dag.query().certify(&load_input(), Classification::Certified),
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
    reject(dag.query().certify(&input, Classification::Certified), JudgeReject::NonUniquePostState);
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
    supply_v2(&mut dag);
    reject(fast(&dag, &input, 2), JudgeReject::AmbiguousCrossPath);
}

fn exclusive(success: bool, active: bool) -> Sample {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        write(solver, path, A, 1, 0x22, Some(tag(1)));
        let Event::WriteMem { value, opts, .. } = &mut path.memory[0] else { unreachable!() };
        *opts = WriteOpts::exclusive();
        *value = solver.define_const(Exp::Bool(success), loc());
        path.memory_guards.insert(0, Exp::Bool(active));
        let after = solver.declare_bitvector(1, loc());
        let data = read(solver, path, bv(A), 1, Some(after));
        path.result = Val::Symbolic(
            solver.define_bitvector(Exp::Concat(Box::new(Exp::Var(after)), Box::new(Exp::Var(data))), loc()),
        );
    })]);
    let mut input = load_input();
    input.pre_tags.insert(A, false);
    let CertifyOutcome::Accepted(row) = dag.query().certify(&input, Classification::Certified).unwrap() else {
        panic!("应接纳确定的访存结果")
    };
    row.sample
}

fn unchanged(sample: Sample) {
    assert_eq!(sample.result, serde_json::json!({"bits":"000010001"}));
    assert_eq!(sample.checks.written_memory.len(), 0);
    assert_eq!(sample.post_tags, BTreeMap::from([(A, false)]));
    assert_eq!(memory(&sample.post_memory), [(A, 1, Some(0x11))]);
}

#[test]
fn 失败的独占写不提交数据和标签() {
    unchanged(exclusive(false, true));
}

#[test]
fn 成功的独占写同时提交数据和标签() {
    let sample = exclusive(true, true);
    assert_eq!(sample.result, serde_json::json!({"bits":"100100010"}));
    assert_eq!(sample.checks.written_memory, std::collections::BTreeSet::from([A]));
    assert_eq!(sample.post_tags, BTreeMap::from([(A, true)]));
    assert_eq!(memory(&sample.post_memory), [(A, 1, Some(0x22))]);
}

#[test]
fn 访存守卫为假时即使独占写成功也不提交() {
    unchanged(exclusive(true, false));
}

fn byte_anchor(dag: &mut Dag) -> Sample {
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        read(solver, path, bv(A), 1, None);
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_memory = cells(A, &[Some(0x42)]);
    q.post_memory = q.pre_memory.clone();
    q
}

#[test]
fn a05_先读再写不能把锚点初值绑定到整链初态() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let value = read(solver, path, bv(A), 1, None);
        solver.assert_eq(Exp::Var(value), bits64(0x99, 8));
        write(solver, path, A, 1, 0x42, None);
    })]);
    let q = byte_anchor(&mut dag);
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(memory(&proof.judged.sample.pre_memory), [(A, 1, Some(0x99))]);
    assert_eq!(memory(&proof.steps[1].pre_memory), [(A, 1, Some(0x42))]);
    assert_eq!(memory(&proof.judged.sample.post_memory), [(A, 1, Some(0x42))]);
}

#[test]
fn r01_前导写入与锚点具体前态矛盾() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| write(solver, path, A, 1, 0x43, None))]);
    let q = byte_anchor(&mut dag);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}

#[test]
fn r01_两步未写时不能读取不同初值() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let value = read(solver, path, bv(A), 1, None);
        solver.assert_eq(Exp::Var(value), bits64(0x99, 8));
    })]);
    let q = byte_anchor(&mut dag);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}

#[test]
fn r02_前导清除标签与锚点要求标签为一矛盾() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| write(solver, path, A, 0, 0, Some(tag(0))))]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        let label = solver.declare_bitvector(1, loc());
        read(solver, path, bv(A), 1, Some(label));
        // 标签要求只来自锚点具体前态，路径本身不限制标签。
    })]);
    let mut q = load_input();
    q.pre_tags.insert(A, true);
    q.post_tags.insert(A, true);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::ProvenUnsat));
}
