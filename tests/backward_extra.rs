//! 补充覆盖第一期安装权限和不可满足证明边界。
#![cfg(feature = "fuzz-shadow")]
#[allow(dead_code)]
#[path = "backward_p1/fixture.rs"]
mod fixture;
use fixture::*;
use isla::isarch::{
    fuzz::{backward::BackwardChainOutcome, Classification},
    path_cache::ResidentCache,
    resident::{ClauseCoverage, ClausePositionCoverage, PathPositionSemantics},
};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::samples::{CertifyOutcome, JudgeReject, UnknownReason},
    ir::Val,
};
use std::collections::BTreeMap;

#[test]
fn 只读区域禁止同值纯标签写() {
    let mut dag = Dag::new();
    dag.isa.platform.regions[1].attributes.writable = false;
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        write(solver, path, A, 0, 0, Some(Val::Bits(B64::new(1, 1))));
    })]);
    let mut input = sample("P", 101, P);
    input.pre_tags.insert(A, true);
    input.post_tags.insert(A, true);
    for mode in [Classification::Certified, Classification::Fast] {
        assert!(matches!(
            dag.query().certify(&input, mode),
            Ok(CertifyOutcome::Rejected(JudgeReject::UninstallableLayout))
        ));
    }
}

#[test]
fn 前导无解时仍核对后缀空子句覆盖() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.producer(101, 0x10)]);
    let mut coverage = ClauseCoverage::complete(0);
    coverage.position = PathPositionSemantics::Fixed { pc: PC };
    let entry = BTreeMap::from([("PC".into(), bv(PC)), ("nextPC".into(), bv(PC + 4))]);
    dag.caches.push(ResidentCache::from_clause(
        "old".into(),
        ClausePositionCoverage { coverage, entry },
        vec![],
        vec![],
    ));
    assert!(matches!(
        dag.query().prepend("P", &q, None),
        BackwardChainOutcome::Unknown(UnknownReason::IncompleteCoverage)
    ));
}

#[test]
fn 零字节标签写缺失提交条件寄存器时不能使用快档证明() {
    use isla_lib::smt::smtlib::{Exp, Ty};
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let g = solver.declare_const(Ty::Bool, loc());
        path.pre.insert("x1".into(), Val::Symbolic(g));
        write(solver, path, A, 0, 0, Some(Val::Bits(B64::new(1, 1))));
        path.memory_guards.insert(0, Exp::Var(g));
    })]);
    let input = sample("P", 101, P);
    for mode in [Classification::Fast, Classification::Certified] {
        assert!(matches!(dag.query().certify(&input, mode), Ok(CertifyOutcome::Unknown(UnknownReason::MissingInput))));
    }
}

#[test]
fn 前插后同址覆盖写改变反码时拒绝旧安装入口的证明() {
    use isla_lib::smt::{
        smtlib::{bits64, Exp},
        Event,
    };
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| write(solver, path, A, 1, 0x11, None))]);
    dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
        let low = solver.define_const(Exp::Extract(7, 0, Box::new(Exp::Var(sym(path, "PC")))), loc());
        write(solver, path, A, 1, 0, None);
        let Event::WriteMem { data, .. } = &mut path.memory[0] else { unreachable!() };
        *data = Val::Symbolic(low);
    })]);
    dag.add(vec![dag.path("other", 301, P, |solver, path| {
        let byte = read(solver, path, bv(A), 1, None);
        solver.assert_eq(Exp::Var(byte), bits64(0xfb, 8));
    })]);
    let mut q = sample("Q", 201, Q);
    q.pre_memory = cells(A, &[None]);
    q.post_memory = cells(A, &[Some(0)]);
    q.checks.written_memory.insert(A);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::Unknown(UnknownReason::StateConflict)));
    let mut external = chain(31);
    external.pre_memory = q.pre_memory;
    external.post_memory = q.post_memory;
    external.checks.written_memory.insert(A);
    assert!(matches!(
        dag.query().certify(&external, Classification::ExternalCorpus),
        Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
    ));
    external.post_memory = cells(A, &[Some(4)]);
    assert!(matches!(
        dag.query().certify(&external, Classification::ExternalCorpus),
        Ok(CertifyOutcome::Rejected(JudgeReject::AmbiguousCrossPath))
    ));
}

#[test]
fn 缺少前态键且写守卫为假时保留锚点输入() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.path("P", 101, P, |_, path| {
        path.post.insert("x5".into(), bv(1));
        path.register_write_guards.insert("x5".into(), isla_lib::smt::smtlib::Exp::Bool(false));
    })]);
    let BackwardChainOutcome::Sat(proof) = dag.query().prepend("P", &q, None) else {
        panic!("未提交写不应改变入口")
    };
    assert_eq!(proof.steps[1].pre_registers["x5"], bits(0x4000));
    assert_eq!(proof.judged.sample.post_registers["x5"], bits(0x4000));
}

#[test]
fn 非确定寄存器按真实读取和覆盖次序连接() {
    use isla_lib::smt::Event;
    for (events, allowed) in [("", true), ("wr", true), ("rw", false), ("r", false)] {
        let mut dag = Dag::new();
        let name = dag.shared.symtab.lookup(&isla_lib::zencode::encode("x5"));
        dag.add(vec![dag.path("P", 101, P, |solver, path| {
            put(path, "x5", Val::Symbolic(solver.declare_bitvector(64, loc())));
        })]);
        dag.add(vec![dag.path("Q", 201, Q, |solver, path| {
            let x = Val::Symbolic(solver.declare_bitvector(64, loc()));
            if events != "r" {
                path.pre.insert("x5".into(), x.clone());
                path.post.insert("x5".into(), x.clone());
                path.register_write_guards.insert("x5".into(), isla_lib::smt::smtlib::Exp::Bool(false));
            }
            for event in events.chars() {
                if event == 'w' {
                    solver.add_event(Event::WriteReg(name, vec![], bv(8)));
                    put(path, "x5", bv(8));
                } else {
                    solver.add_event(Event::ReadReg(
                        name,
                        vec![],
                        path.post.get("x5").cloned().unwrap_or_else(|| x.clone()),
                    ));
                }
            }
        })]);
        let result = dag.query().certify(&chain(1), Classification::Certified);
        if allowed {
            let Ok(CertifyOutcome::Accepted(row)) = result else { panic!("应接纳事件序列 {events}") };
            assert_eq!(row.sample.checks.nondeterministic_registers.contains("x5"), events.is_empty());
        } else {
            assert!(matches!(result, Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))));
        }
    }
}

#[test]
fn 前导缺少位置字段为未决() {
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.path("P", 101, P, |_, path| {
        path.post.remove("nextPC");
    })]);
    assert!(matches!(dag.query().prepend("P", &q, None), BackwardChainOutcome::Unknown(UnknownReason::StateConflict)));
}

#[test]
fn 并行停止优先于早先未决且不提交隔离() {
    use isla::isarch::fuzz::certify_corpus_parallel;
    use isla_lib::executor::samples::CertifyFatal;
    let mut corpus = vec![chain(1), chain(2), chain(3)];
    let mut rejected = BTreeMap::new();
    let result = certify_corpus_parallel::<(), _, _, _>(
        &mut corpus,
        true,
        &mut rejected,
        2,
        || (),
        |_, input| match input.sample_id {
            1 => Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch)),
            2 => Ok(CertifyOutcome::Unknown(UnknownReason::SoftTimeout)),
            3 => Err(CertifyFatal::Stopped),
            _ => unreachable!(),
        },
    );
    assert!(matches!(result, BackwardChainOutcome::CancelledOrError(CertifyFatal::Stopped)));
    assert_eq!(corpus.iter().map(|c| c.sample_id).collect::<Vec<_>>(), [1, 2, 3]);
    assert_eq!(rejected.len(), 0);
}

#[test]
fn 旧标签证明恢复失败沿认证通道报告() {
    use isla_lib::{error::ExecError, executor::samples::CertifyFatal, smt::Event};
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |solver, path| {
        let tag = solver.declare_bitvector(1, loc());
        read(solver, path, bv(A), 1, Some(tag));
    })]);
    dag.caches[0].facts[0].proof_version = None;
    let Event::ReadMem { address, .. } = &mut dag.caches[0].paths[0].path.memory[0] else { unreachable!() };
    *address = Val::Unit;
    assert!(matches!(dag.query().certify(&sample("P",101,P),Classification::Fast),
        Err(CertifyFatal::Internal(ExecError::Type(message,_))) if message=="smt_value Unit"));
}

#[test]
fn 非确定前态的任意见证不能排除带守卫的竞争读取() {
    use isla_lib::smt::{
        smtlib::{Exp, Ty},
        Event,
    };
    for (write, read, conflict) in [(false, true, true), (true, true, false), (false, false, false)] {
        let mut dag = Dag::new();
        let name = dag.shared.symtab.lookup(&isla_lib::zencode::encode("x5"));
        dag.add(vec![dag.path("P", 101, P, |s, p| {
            put(p, "x5", Val::Symbolic(s.declare_bitvector(64, loc())));
        })]);
        dag.add(vec![dag.path("Q", 201, Q, |s, p| {
            let guard = s.declare_const(Ty::Bool, loc());
            s.assert_eq(Exp::Var(guard), Exp::Bool(write));
            let active = s.declare_const(Ty::Bool, loc());
            s.assert_eq(Exp::Var(active), Exp::Bool(read));
            p.pre.insert("x5".into(), bv(73));
            s.start_transaction_with_guard(Some(Exp::Var(guard)));
            s.add_event(Event::WriteReg(name, vec![], bv(8)));
            s.commit_transaction();
            s.start_transaction_with_guard(Some(Exp::Var(active)));
            s.add_event(Event::ReadReg(name, vec![], bv(if write { 8 } else { 73 })));
            s.commit_transaction();
            p.post.insert("x5".into(), bv(if write { 8 } else { 73 }));
            p.register_write_guards.insert("x5".into(), Exp::Var(guard));
        })]);
        let result = dag.query().certify(&chain(1), Classification::Certified);
        if conflict {
            assert!(matches!(result, Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))));
        } else {
            let Ok(CertifyOutcome::Accepted(row)) = result else { panic!("未读取原值的路径应能连接") };
            assert_eq!(row.sample.checks.nondeterministic_registers.contains("x5"), !write);
        }
    }
}

#[test]
fn 历史空子句不能证明完整覆盖() {
    let mut coverage = ClauseCoverage::complete(0);
    coverage.position = PathPositionSemantics::Independent;
    for version in [None, Some(0), Some(1)] {
        let mut dag = Dag::new();
        dag.add(vec![dag.path("P", 101, P, |_, _| {})]);
        let mut record = serde_json::to_value(coverage).unwrap();
        if let Some(version) = version {
            record["proof_version"] = version.into();
        } else {
            record.as_object_mut().unwrap().remove("proof_version");
        }
        let coverage = serde_json::from_value(record).unwrap();
        dag.caches.push(ResidentCache::from_clause(
            "empty".into(),
            ClausePositionCoverage { coverage, entry: BTreeMap::new() },
            vec![],
            vec![],
        ));
        let result = dag.query().certify(&sample("P", 101, P), Classification::Certified);
        if version == Some(1) {
            assert!(matches!(result, Ok(CertifyOutcome::Accepted(_))));
        } else {
            assert!(matches!(result, Ok(CertifyOutcome::Unknown(UnknownReason::IncompleteCoverage))));
        }
    }
}

#[test]
fn 顺序地址见证不能证明非确定的下一地址唯一() {
    use isla_lib::smt::smtlib::{bits64, Exp, Ty};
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
    let mut query = dag.query();
    let Ok(CertifyOutcome::Accepted(row)) = query.certify(&sample("P", 101, P), Classification::Certified) else {
        panic!("单步应允许非确定后态")
    };
    assert_eq!(row.sample.post_registers["nextPC"], bits(PC + 4));
    assert!(row.sample.checks.nondeterministic_registers.contains("nextPC"));
    assert!(matches!(
        query.certify(&chain(1), Classification::Certified),
        Ok(CertifyOutcome::Rejected(JudgeReject::NoMatch))
    ));
}

#[test]
fn 前插时未提交的下一地址写保留顺序入口() {
    use isla_lib::smt::smtlib::{Exp, Ty};
    let mut dag = Dag::new();
    let q = dag.anchor();
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        let guard = s.declare_const(Ty::Bool, loc());
        s.assert_eq(Exp::Var(guard), Exp::Bool(false));
        p.post.insert("nextPC".into(), bv(PC + 16));
        p.register_write_guards.insert("nextPC".into(), Exp::Var(guard));
    })]);
    let proof = sat(dag.query().prepend("P", &q, None));
    assert_eq!(proof.steps[0].post_registers["nextPC"], bits(PC + 4));
    assert!(proof.steps[0].checks.preserved_registers.contains("nextPC"));
}

#[test]
fn 单指令重新具体化改变反码时不得签发旧入口认证() {
    use isla_lib::smt::smtlib::{bits64, Exp};
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |s, p| write(s, p, A, 1, 0x11, None))]);
    dag.add(vec![dag.path("other", 301, P, |s, p| {
        let byte = read(s, p, bv(A), 1, None);
        s.assert_eq(Exp::Var(byte), bits64(0xee, 8));
    })]);
    let mut input = sample("P", 101, P);
    input.pre_memory = cells(A, &[None]);
    input.post_memory = cells(A, &[Some(0)]);
    input.checks.written_memory.insert(A);
    for mode in [Classification::Certified, Classification::Fast, Classification::ExternalCorpus] {
        assert!(matches!(dag.query().certify(&input, mode), Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))));
    }
    input.post_memory = cells(A, &[Some(0x11)]);
    assert!(matches!(
        dag.query().certify(&input, Classification::Certified),
        Ok(CertifyOutcome::Rejected(JudgeReject::AmbiguousCrossPath))
    ));
}

#[test]
fn 单指令保留显式写前字节并复核安装标签() {
    let mut dag = Dag::new();
    dag.add(vec![dag.path("P", 101, P, |s, p| write(s, p, A, 1, 0x11, None))]);
    let mut input = sample("P", 101, P);
    input.pre_memory = cells(A, &[Some(0x42)]);
    let Ok(CertifyOutcome::Accepted(row)) = dag.query().certify(&input, Classification::Certified) else {
        panic!("应按显式初值安装")
    };
    assert_eq!(memory(&row.sample.pre_memory), [(A, 1, Some(0x42))]);
    input.pre_tags.insert(A, false);
    assert!(matches!(
        dag.query().certify(&input, Classification::Certified),
        Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
    ));
}

#[test]
fn 非确定寄存器字段写仅覆盖同一字段() {
    use isla_lib::smt::{Accessor, Event};
    for same_field in [false, true] {
        let mut dag = Dag::new();
        let id = |name| dag.shared.symtab.lookup(&isla_lib::zencode::encode(name));
        let (reg, a, b) = (id("x5"), id("x6"), id("x7"));
        let pair = |x, y| Val::Struct([(a, x), (b, y)].into_iter().collect());
        dag.add(vec![dag.path("P", 101, P, |s, p| {
            put(p, "x5", pair(bv(0), Val::Symbolic(s.declare_bitvector(64, loc()))));
        })]);
        dag.add(vec![dag.path("Q", 201, Q, |s, p| {
            let y = Val::Symbolic(s.declare_bitvector(64, loc()));
            p.pre.insert("x5".into(), pair(bv(0), y.clone()));
            let post = pair(bv(8), y);
            s.add_event(Event::WriteReg(reg, vec![Accessor::Field(a)], post.clone()));
            s.add_event(Event::ReadReg(reg, vec![Accessor::Field(if same_field { a } else { b })], post.clone()));
            put(p, "x5", post);
        })]);
        let result = dag.query().certify(&chain(1), Classification::Certified);
        if same_field {
            assert!(matches!(result, Ok(CertifyOutcome::Accepted(_))));
            dag.add(vec![dag.path("R", 301, R, |s, _| {
                s.add_event(Event::ReadReg(reg, vec![Accessor::Field(b)], pair(bv(8), bv(0))));
            })]);
            let mut three = chain(2);
            three.shadow.as_mut().unwrap().chained_suffix.push(R.to_le_bytes().to_vec());
            assert!(matches!(
                dag.query().certify(&three, Classification::Certified),
                Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
            ));
        } else {
            assert!(matches!(result, Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))));
        }
    }
}

#[test]
fn 缺少读事件时不得用非确定寄存器决定访存或路径() {
    use isla_lib::smt::{
        smtlib::{bits64, Exp},
        Event,
    };
    for usage in ["数据", "地址", "标签", "断言"] {
        let mut dag = Dag::new();
        dag.add(vec![dag.path("P", 101, P, |s, p| {
            put(p, "x5", Val::Symbolic(s.declare_bitvector(64, loc())));
        })]);
        dag.add(vec![dag.path("Q", 201, Q, |s, p| {
            let x = s.declare_bitvector(64, loc());
            p.pre.insert("x5".into(), Val::Symbolic(x));
            let low = s.define_const(Exp::Extract(7, 0, Box::new(Exp::Var(x))), loc());
            if usage == "断言" {
                s.assert_eq(Exp::Var(low), bits64(0, 8));
                return;
            }
            write(s, p, A, 1, 0, None);
            let Event::WriteMem { address, data, tag_value, .. } = &mut p.memory[0] else { unreachable!() };
            match usage {
                "数据" => *data = Val::Symbolic(low),
                "地址" => *address = Val::Symbolic(x),
                "标签" => {
                    *tag_value = Some(Val::Symbolic(s.define_const(Exp::Extract(0, 0, Box::new(Exp::Var(low))), loc())))
                }
                _ => unreachable!(),
            }
        })]);
        let mut input = chain(1);
        if usage != "断言" {
            input.pre_memory = cells(A, &[None]);
            input.post_memory = cells(A, &[Some(0)]);
            input.checks.written_memory.insert(A);
        }
        assert!(
            matches!(
                dag.query().certify(&input, Classification::Certified),
                Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
            ),
            "{usage}"
        );
    }
}

#[test]
fn 混合结构体的具体字段不能按非确定见证剪掉竞争路径() {
    use isla_lib::smt::{Accessor, Event};
    let mut dag = Dag::new();
    let id = |name| dag.shared.symtab.lookup(&isla_lib::zencode::encode(name));
    let (reg, a, b) = (id("x5"), id("x6"), id("x7"));
    let pair = |x, y| Val::Struct([(a, x), (b, y)].into_iter().collect());
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        put(p, "x5", pair(Val::Symbolic(s.declare_bitvector(64, loc())), bv(0)));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |_, _| {})]);
    dag.add(vec![dag.path("other", 301, Q, |s, p| {
        let entry = pair(bv(1), Val::Symbolic(s.declare_bitvector(64, loc())));
        p.pre.insert("x5".into(), entry.clone());
        s.add_event(Event::ReadReg(reg, vec![Accessor::Field(a)], entry));
    })]);
    let mut query = dag.query();
    let Ok(CertifyOutcome::Accepted(row)) = query.certify(&sample("P", 101, P), Classification::Certified) else {
        panic!("前导应产生非确定字段")
    };
    assert_eq!(row.sample.post_registers["x5"]["struct"]["x6"], bits(0));
    assert!(matches!(
        query.certify(&chain(1), Classification::Certified),
        Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
    ));
}

#[test]
fn 已覆盖字段的读取不能掩盖另一字段的存储数据依赖() {
    use isla_lib::smt::{smtlib::Exp, Accessor, Event};
    let mut dag = Dag::new();
    let id = |name| dag.shared.symtab.lookup(&isla_lib::zencode::encode(name));
    let (reg, a, b) = (id("x5"), id("x6"), id("x7"));
    let pair = |x, y| Val::Struct([(a, x), (b, y)].into_iter().collect());
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        put(p, "x5", pair(bv(0), Val::Symbolic(s.declare_bitvector(64, loc()))));
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        let y = s.declare_bitvector(64, loc());
        p.pre.insert("x5".into(), pair(bv(0), Val::Symbolic(y)));
        let post = pair(bv(8), Val::Symbolic(y));
        s.add_event(Event::WriteReg(reg, vec![Accessor::Field(a)], post.clone()));
        s.add_event(Event::ReadReg(reg, vec![Accessor::Field(a)], post.clone()));
        put(p, "x5", post);
        write(s, p, A, 1, 0, None);
        let Event::WriteMem { data, .. } = &mut p.memory[0] else { unreachable!() };
        *data = Val::Symbolic(s.define_const(Exp::Extract(7, 0, Box::new(Exp::Var(y))), loc()));
    })]);
    let mut input = chain(1);
    input.pre_memory = cells(A, &[None]);
    input.post_memory = cells(A, &[Some(0)]);
    input.checks.written_memory.insert(A);
    assert!(matches!(
        dag.query().certify(&input, Classification::Certified),
        Ok(CertifyOutcome::Unknown(UnknownReason::StateConflict))
    ));
}

#[test]
fn 部分写入后未覆盖字段仍须与同源寄存器联合验证() {
    use isla_lib::smt::{Accessor, Event};
    let mut dag = Dag::new();
    let id = |name| dag.shared.symtab.lookup(&isla_lib::zencode::encode(name));
    let (reg, a, b) = (id("x5"), id("x6"), id("x7"));
    let pair = |x, y| Val::Struct([(a, x), (b, y)].into_iter().collect());
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        let t = Val::Symbolic(s.declare_bitvector(64, loc()));
        put(p, "x5", pair(bv(0), t.clone()));
        put(p, "x1", t);
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        let y = Val::Symbolic(s.declare_bitvector(64, loc()));
        p.pre.insert("x5".into(), pair(bv(0), y.clone()));
        let post = pair(bv(8), y);
        s.add_event(Event::WriteReg(reg, vec![Accessor::Field(a)], post.clone()));
        put(p, "x5", post);
    })]);
    let mut input = chain(1);
    input.checks.written_registers = ["x5".into(), "x1".into()].into();
    input.checks.nondeterministic_registers = input.checks.written_registers.clone();
    input.post_registers.insert("x5".into(), serde_json::json!({"struct":{"x6":bits(8),"x7":bits(0)}}));
    input.post_registers.insert("x1".into(), bits(1));
    let mut query = dag.query();
    assert!(matches!(
        query.certify(&input, Classification::ExternalCorpus),
        Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch))
    ));
    input.post_registers.get_mut("x5").unwrap()["struct"]["x7"] = bits(1);
    let Ok(CertifyOutcome::Accepted(row)) = query.certify(&input, Classification::ExternalCorpus) else {
        panic!("两个同源字段均为 1 时联合见证应可达")
    };
    assert_eq!(row.sample.post_registers["x5"], input.post_registers["x5"]);
    input.post_registers.get_mut("x5").unwrap()["struct"]["x6"] = bits(0);
    assert!(matches!(
        query.certify(&input, Classification::ExternalCorpus),
        Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch))
    ));
}

#[test]
fn 整寄存器写回后原值字段仍须与同源寄存器联合验证() {
    use isla_lib::smt::Event;
    let mut dag = Dag::new();
    let id = |name| dag.shared.symtab.lookup(&isla_lib::zencode::encode(name));
    let (reg, a, b) = (id("x5"), id("x6"), id("x7"));
    let pair = |x, y| Val::Struct([(a, x), (b, y)].into_iter().collect());
    dag.add(vec![dag.path("P", 101, P, |s, p| {
        let t = Val::Symbolic(s.declare_bitvector(64, loc()));
        put(p, "x5", pair(bv(0), t.clone()));
        put(p, "x1", t);
    })]);
    dag.add(vec![dag.path("Q", 201, Q, |s, p| {
        let y = Val::Symbolic(s.declare_bitvector(64, loc()));
        p.pre.insert("x5".into(), pair(bv(0), y.clone()));
        let post = pair(Val::Symbolic(s.declare_bitvector(64, loc())), y);
        s.add_event(Event::WriteReg(reg, vec![], post.clone()));
        put(p, "x5", post);
    })]);
    let mut query = dag.query();
    let Ok(CertifyOutcome::Accepted(first)) = query.certify(&sample("P", 101, P), Classification::Certified) else {
        panic!("前导应产生同源见证")
    };
    assert_eq!(first.sample.post_registers["x1"], bits(0));
    assert_eq!(first.sample.post_registers["x5"]["struct"]["x7"], bits(0));
    let mut input = chain(1);
    input.checks.written_registers = ["x5".into(), "x1".into()].into();
    input.checks.nondeterministic_registers = input.checks.written_registers.clone();
    input.post_registers.insert("x5".into(), serde_json::json!({"struct":{"x6":bits(8),"x7":bits(0)}}));
    input.post_registers.insert("x1".into(), bits(1));
    assert!(matches!(
        query.certify(&input, Classification::ExternalCorpus),
        Ok(CertifyOutcome::Rejected(JudgeReject::PostStateMismatch))
    ));
    input.post_registers.get_mut("x5").unwrap()["struct"]["x7"] = bits(1);
    let Ok(CertifyOutcome::Accepted(row)) = query.certify(&input, Classification::ExternalCorpus) else {
        panic!("整寄存器写回应允许两个同源字段同时取 1")
    };
    assert_eq!(row.sample.post_registers["x5"], input.post_registers["x5"]);
    assert_eq!(row.sample.post_registers["x1"], bits(1));
}
