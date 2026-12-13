//! 快档的证明边界：输入决定输出才跳过逐例查询。
use super::*;
use crate::smt::smtlib::Ty;
use crate::smt::{Config, Context};

#[test]
fn fast_facts_skip_only_proven_queries() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let free = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let mut path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
        post: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
        result: Val::Symbolic(input),
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(facts.guard_unique && facts.post_unique);
    assert!(sat(&mut solver).unwrap());
    let sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
    let trace_len = solver.trace().to_vec().len();
    profile::reset();
    let actual = path.classify(&mut solver, &shared, &sample, &[], 1, &facts, |_, _| Ok(())).unwrap().unwrap();
    let timing = profile::take();
    assert_eq!(solver.trace().to_vec().len(), trace_len, "快档查询不得改动原路径定义或断言");
    assert!(actual.sample.checks.nondeterministic_registers.is_empty());
    assert!(!timing.contains_key("post_unique"));
    assert!(!timing.contains_key("guard_unique"));
    assert!(!timing.contains_key("recheck_bind"));
    let expected = path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(serde_json::to_value(actual).unwrap(), serde_json::to_value(expected).unwrap());

    let mut partial = sample.clone();
    partial.pre_registers.clear();
    let fast_partial = path.classify(&mut solver, &shared, &partial, &[], 1, &facts, |_, _| Ok(())).unwrap().unwrap();
    let full_partial = path.judge(&mut solver, &shared, &partial, &[], 1, |_, _| Ok(())).unwrap().unwrap();
    assert_eq!(serde_json::to_value(fast_partial).unwrap(), serde_json::to_value(&full_partial).unwrap());
    assert!(full_partial.sample.pre_registers.contains_key("x"));

    path.result = Val::Symbolic(free);
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(!facts.post_unique);
    assert!(path.classify(&mut solver, &shared, &sample, &[], 1, &facts, |_, _| Ok(())).is_err());
    assert_eq!(solver.transaction_depth(), 0);
}

#[test]
fn fast_binding_rejects_encoding_width_mismatches() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let mut solver = Solver::<B64>::new(&context);
    let encoding = solver.declare_bitvector(16, SourceLoc::unknown());
    solver.assert_eq(Exp::Var(encoding), Exp::Bits64(B64::new(0x0085, 16)));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("$encoding".into(), Val::Symbolic(encoding))]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(facts.is_complete());
    assert!(sat(&mut solver).unwrap());
    let mut input = path.materialize(&mut Model::new(&solver), &shared, "fork", 0, None).unwrap();
    assert_eq!(input.pre_registers["$encoding"], json!({"bits":"0000000010000101"}));
    input.pre_registers.insert("$encoding".into(), json!({"bits":"00000000000100001000000010010011"}));
    let before = crate::smt::path_smt_stats().solver_checks;
    assert!(path.classify(&mut solver, &shared, &input, &[], 0, &facts, |_, _| Ok(())).unwrap().is_none());
    assert_eq!(crate::smt::path_smt_stats().solver_checks - before, 0);
}

#[test]
fn legacy_path_rejects_explicit_encoding_in_both_modes() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let mut solver = Solver::<B64>::new(&context);
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::new(),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(facts.is_complete());
    assert!(sat(&mut solver).unwrap());
    let mut input = path.materialize(&mut Model::new(&solver), &shared, "fork", 0, None).unwrap();
    for has_encoding in [false, true] {
        if has_encoding {
            input.pre_registers.insert("$encoding".into(), json!({"bits":"0000000010000101"}));
        }
        assert_eq!(path.check(&mut solver, &shared, &input).unwrap(), (!has_encoding).then_some(true));
        assert_eq!(path.judge(&mut solver, &shared, &input, &[], 0, |_, _| Ok(())).unwrap().is_some(), !has_encoding);
        assert_eq!(
            path.classify(&mut solver, &shared, &input, &[], 0, &facts, |_, _| Ok(())).unwrap().is_some(),
            !has_encoding
        );
    }
}

#[test]
fn unchanged_register_value_still_requires_a_unique_write_guard() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let mut solver = Solver::<B64>::new(&context);
    let guard = solver.declare_const(Ty::Bool, loc);
    let mut path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Bool(false))]),
        post: BTreeMap::from([("x".into(), Val::Bool(false))]),
        result: Val::Unit,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::from([("x".into(), Exp::Var(guard))]),
    };
    assert!(!fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap().post_unique);
    assert!(sat(&mut solver).unwrap());
    let ambiguous = path.materialize(&mut Model::new(&solver), &shared, "fork", 0, None).unwrap();
    assert_eq!(path.check(&mut solver, &shared, &ambiguous).unwrap(), Some(false));
    assert!(path.judge(&mut solver, &shared, &ambiguous, &[], 0, |_, _| Ok(())).is_err());

    path.pre.insert("g".into(), Val::Symbolic(guard));
    assert!(fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap().post_unique);
    for written in [false, true] {
        assert_eq!(
            solver.check_sat_with(&Exp::Eq(Box::new(Exp::Var(guard)), Box::new(Exp::Bool(written))), loc),
            SmtResult::Sat
        );
        let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 0, None).unwrap();
        assert_eq!(sample.checks.written_registers.contains("x"), written);
        assert_eq!(sample.checks.preserved_registers.contains("x"), !written);
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        std::mem::swap(&mut sample.checks.written_registers, &mut sample.checks.preserved_registers);
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(false));
        sample.checks = Default::default();
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(false));
    }
}

#[test]
fn fast_facts_guarded_reads_and_free_symbols() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let data = solver.declare_bitvector(8, SourceLoc::unknown());
    let result = solver.define_const(
        Exp::Ite(Box::new(Exp::Var(input)), Box::new(Exp::Var(data)), Box::new(Exp::Bits64(B64::new(7, 8)))),
        SourceLoc::unknown(),
    );
    let event = Event::ReadMem {
        value: Val::Symbolic(data),
        read_kind: Val::Unit,
        address: Val::Bits(B64::new(u64::MAX, 64)),
        bytes: 1,
        tag_value: None,
        opts: Default::default(),
        region: "test",
    };
    let mut path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(result),
        memory: vec![event],
        memory_guards: BTreeMap::from([(0, Exp::Var(input))]),
        register_write_guards: BTreeMap::new(),
    };
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(facts.guard_unique && facts.post_unique, "非活动读取不应污染结果");
    path.result = Val::Symbolic(data);
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    assert!(!facts.post_unique, "未活动的读取不能当成由输入决定");
}

#[test]
fn fast_binding_matches_byte_binding_including_wrap_and_missing_bytes() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let address = solver.declare_bitvector(64, SourceLoc::unknown());
    let data = solver.declare_bitvector(16, SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("address".into(), Val::Symbolic(address))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(data),
        memory: vec![Event::ReadMem {
            value: Val::Symbolic(data),
            read_kind: Val::Unit,
            address: Val::Symbolic(address),
            bytes: 2,
            tag_value: None,
            opts: Default::default(),
            region: "test",
        }],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    solver.assert(Exp::Eq(Box::new(Exp::Var(address)), Box::new(Exp::Bits64(B64::new(u64::MAX, 64)))));
    assert!(sat(&mut solver).unwrap());
    let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
    sample.pre_memory[0].value = Some(0x34);
    sample.pre_memory[1].value = Some(0x12);
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[]).unwrap();
    for cells in [sample.pre_memory.clone(), sample.pre_memory[..1].to_vec(), vec![]] {
        sample.pre_memory = cells;
        let fast = path.classify(&mut solver, &shared, &sample, &[], 1, &facts, |_, _| Ok(())).unwrap();
        let full = path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap();
        assert_eq!(serde_json::to_value(fast).unwrap(), serde_json::to_value(full).unwrap());
    }
}

#[test]
fn fast_facts_normalize_inactive_free_guard_and_keep_active_one_slow() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let input = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let free = solver.declare_const(Ty::Bool, SourceLoc::unknown());
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("x".into(), Val::Symbolic(input))]),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: vec![],
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let record = super::tests::judge_record(12, free);
    assert!(!fast::FastFacts::analyze(&path, &mut solver, &[record]).unwrap().guard_unique);
    solver.assert(Exp::Not(Box::new(Exp::Var(input))));
    let mut child = super::tests::judge_record(13, free);
    child.parent_record = Some(12);
    child.arm = "then";
    let facts = fast::FastFacts::analyze(&path, &mut solver, &[child, super::tests::judge_record(12, input)]).unwrap();
    assert!(facts.guard_unique && facts.post_unique);
}
