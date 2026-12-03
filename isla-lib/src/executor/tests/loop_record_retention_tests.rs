//! 循环边界压缩应保留守卫记录，只合并符号和读取载荷。
use super::*;
use crate::config::MergeEnumerationMode;
use crate::executor::tests::merge_history_tests::record;
use smtlib::Exp as SmtExp;

fn assert_closed_history(history: &MergeHistory<B64>) {
    let ids: HashSet<_> = history.iter().map(|record| record.record_id).collect();
    assert_eq!(ids.len(), history.len(), "同一历史内的记录 ID 必须唯一");
    for record in history {
        if let Some(parent) = record.parent_record {
            assert!(ids.contains(&parent), "记录 {} 的父记录 {parent} 必须存在", record.record_id);
            assert!(matches!(record.arm, "then" | "else"));
        } else {
            assert_eq!(record.arm, "root");
        }
    }
}

#[test]
fn loop_record_retention_counts_nested_early_returns() {
    if !run_in_diagnostics_process(concat!(module_path!(), "::loop_record_retention_counts_nested_early_returns")) {
        return;
    }
    run_deep_region_test(|| {
        let mut shared = empty_shared_state();
        let function = shared.symtab.intern("zmatch_entry");
        let [outer, inner, choices_a, choices_b, counter, a, b, matched] =
            [1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997].map(test_name);
        let body = vec![
            Instr::Jump(Exp::Id(outer), 3, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::End,
            Instr::Jump(Exp::Id(inner), 6, info()),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), info()),
            Instr::End,
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), info()),
            Instr::End,
        ];
        shared.functions.insert(
            function,
            (vec![(outer, &Ty::Bool), (inner, &Ty::Bool)], &Ty::Bool, Box::leak(body.into_boxed_slice())),
        );
        let access = |target, vector| {
            Instr::PrimopBinary(
                Loc::Id(target),
                primop::binary_primops()["vector_access"],
                Exp::Id(vector),
                Exp::Id(counter),
                info(),
            )
        };
        let program = vec![
            Instr::Init(counter, Ty::I128, Exp::I128(0), info()),
            Instr::Jump(Exp::Call(Op::Eq, vec![Exp::Id(counter), Exp::I128(3)]), 10, info()),
            access(a, choices_a),
            access(b, choices_b),
            Instr::Call(Loc::Id(matched), false, function, vec![Exp::Id(a), Exp::Id(b)], info()),
            Instr::Jump(Exp::Id(matched), 8, info()),
            Instr::PrimopBinary(
                Loc::Id(counter),
                primop::binary_primops()["add_int"],
                Exp::Id(counter),
                Exp::I128(1),
                info(),
            ),
            Instr::Goto(1),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(counter), info()),
            Instr::Goto(12),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(counter), info()),
            Instr::Goto(12),
            Instr::End,
        ];
        let run = |merge| {
            segment_paths(
                program.clone(),
                &shared,
                6,
                ExecutionLimits::default()
                    .with_path_merging(merge)
                    .with_region_loop_analysis(true)
                    .with_region_global_state(true),
                128,
                crate::memory::Memory::new(),
                |frame| {
                    for (offset, slot) in [(0, choices_a), (1, choices_b)] {
                        let choices = (0..3)
                            .map(|round| {
                                let UVal::Init(value) = &frame.vars()[&test_name(900 + 2 * round + offset)] else {
                                    panic!("输入必须初始化");
                                };
                                value.clone()
                            })
                            .collect();
                        frame.vars_mut().insert(slot, UVal::Init(Val::Vector(choices)));
                    }
                    for slot in [a, b, matched] {
                        frame.vars_mut().insert(slot, UVal::Uninit(&Ty::Bool));
                    }
                },
            )
        };

        assert!(crate::config::RegionOptions::current().prefix_compact);
        let ordinary = run(false);
        // 每轮有一种命中路径和两种继续路径。三轮共有 1 + 2 + 4 次命中及 8 次全未命中。
        assert_eq!(ordinary.len(), 15);
        region_merge::FOLD_SAMPLES.replace(Some(Vec::new()));
        let merged = run(true);
        let samples = region_merge::FOLD_SAMPLES.take().unwrap();
        assert_eq!(samples.len(), 2, "夹具必须压缩两个迭代边界");
        equivalent_scalar_paths(&ordinary, &merged, 6);
        let mut limits = ExecutionLimits::default().with_path_merging(true);
        limits.merge_enumeration.enabled = true;
        limits.merge_enumeration.mode = MergeEnumerationMode::Count;
        let state = TaskState::new().with_execution_limits(limits);
        let context = Context::new(Config::new());
        let mut classes = 0;
        for path in &merged {
            assert_closed_history(&path.records);
            let mut frame = make_frame(vec![Instr::End]);
            frame.region_merge_records = path.records.clone();
            let mut solver = Solver::from_checkpoint(&context, path.checkpoint.clone());
            let counts = frame.enumerate_merges(&mut solver, &state, &shared, &path.value).unwrap().unwrap();
            classes += counts["counted_classes"].as_u64().unwrap() as usize;
        }
        assert_eq!(classes, ordinary.len(), "压缩后每条普通分叉路径必须对应一个守卫类");
    });
}

#[test]
fn loop_record_retention_unions_payload_and_shares_stripped_records() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let left = solver.declare_const(smtlib::Ty::Bool, info());
    let right = solver.declare_const(smtlib::Ty::Bool, info());
    let entry: MergeHistory<_> = vec![record(0)].into();
    let mut child = record(1);
    child.condition = left;
    child.parent_record = Some(2);
    child.arm = "then";
    child.value_symbols = HashSet::from([left]).into();
    child.input_symbols = child.value_symbols.clone();
    let mut root = record(2);
    root.condition = right;
    root.value_symbols = HashSet::from([right]).into();
    root.input_symbols = root.value_symbols.clone();
    let read = |condition| GuardedRegisterRead {
        register: test_name(1990),
        accessor: Vec::new(),
        value: Val::Bool(true),
        guard: SmtExp::Var(condition),
    };
    child.single_arm_reads = vec![read(left)].into();
    root.single_arm_reads = vec![read(right)].into();
    root.memory_reads = vec![(
        0,
        SmtExp::Var(right),
        Event::ReadMem {
            value: Val::Bits(B64::new(0x42, 8)),
            read_kind: Val::Unit,
            address: Val::Bits(B64::new(0x1000, 64)),
            bytes: 1,
            tag_value: None,
            opts: Default::default(),
            region: "test",
        },
    )]
    .into();
    let mut history = entry.clone();
    history.push(child.clone());
    history.push(root.clone());
    history.compact_loop_suffix(&entry, &mut solver, info());
    assert_closed_history(&history);
    assert_eq!(history.len(), 3);
    assert!(std::ptr::eq(history.iter().next().unwrap(), entry.iter().next().unwrap()));

    let mut compacted = history.suffix(1);
    let stripped = compacted.next().unwrap();
    let combined = compacted.next().unwrap();
    let mut metadata = stripped.clone();
    metadata.value_symbols = child.value_symbols.clone();
    metadata.input_symbols = child.input_symbols.clone();
    metadata.single_arm_reads = child.single_arm_reads.clone();
    metadata.memory_reads = child.memory_reads.clone();
    assert!(metadata.same_occurrence(&child));
    assert!(stripped.value_symbols.is_empty());
    assert!(stripped.input_symbols.is_empty());
    assert!(stripped.single_arm_reads.is_empty());
    assert!(stripped.memory_reads.is_empty());
    assert_eq!(*combined.value_symbols, HashSet::from([left, right]));
    assert_eq!(*combined.input_symbols, HashSet::from([left, right]));
    assert_eq!(combined.single_arm_reads.len(), 1);
    assert_eq!(combined.single_arm_reads[0].register, read(left).register);
    assert_eq!(combined.single_arm_reads[0].value, Val::Bool(true));
    let expected = SmtExp::Or(Box::new(SmtExp::Var(left)), Box::new(SmtExp::Var(right)));
    let difference = SmtExp::Neq(Box::new(expected), Box::new(combined.single_arm_reads[0].guard.clone()));
    assert!(solver.check_sat_with(&difference, info()).is_unsat().unwrap());
    assert_eq!(combined.memory_reads.len(), 1);
    let (index, guard, event) = &combined.memory_reads[0];
    assert_eq!((*index, guard), (0, &SmtExp::Var(right)));
    assert!(matches!(event, Event::ReadMem { value: Val::Bits(bits), .. } if *bits == B64::new(0x42, 8)));

    let mut next = history.clone();
    next.attach_roots(1, 3, "else");
    next.push(record(3));
    next.mark_closed(1);
    next.compact_loop_suffix(&entry, &mut solver, info());
    assert_closed_history(&next);
    assert_eq!(next.len(), 4);
    assert!(std::ptr::eq(stripped, next.suffix(1).next().unwrap()), "已剥离载荷的记录下一轮必须复用");
    assert!(Arc::ptr_eq(&stripped.value_symbols, &next.suffix(2).next().unwrap().value_symbols));
    assert_eq!(*next.iter().last().unwrap().value_symbols, HashSet::from([left, right]));
}

#[test]
fn loop_record_retention_replacing_tail_releases_old_payload() {
    let entry: MergeHistory<_> = vec![record(0)].into();
    let mut history = entry.clone();
    let mut tail = record(1);
    tail.value_symbols = HashSet::from([tail.condition]).into();
    let previous_payload = Arc::downgrade(&tail.value_symbols);
    history.push(tail);
    history.last_mut().unwrap().value_symbols = Arc::default();
    assert!(previous_payload.upgrade().is_none(), "替换叶段不得保活旧根载荷");
    assert!(std::ptr::eq(history.iter().next().unwrap(), entry.iter().next().unwrap()));
}

#[test]
fn loop_record_retention_remap_shares_empty_payload_and_unchanged_occurrence() {
    let mut history: MergeHistory<_> = vec![record(0)].into();
    let mut original = record(1);
    original.parent_record = Some(0);
    original.arm = "then";
    let replacement = Sym::from_u32(2);
    let remap = crate::smt::SymRemap::from_pairs([(original.condition, replacement)]);
    history.push(original);
    let before = history.clone();
    history.remap_suffix(0, &remap);
    let mut remapped = history.iter();
    assert!(std::ptr::eq(remapped.next().unwrap(), before.iter().next().unwrap()));
    let changed = remapped.next().unwrap();
    let original = before.suffix(1).next().unwrap();
    assert_eq!(changed.condition, replacement);
    assert_eq!(changed.parent_record, original.parent_record);
    assert!(Arc::ptr_eq(&changed.value_symbols, &original.value_symbols));
    assert!(Arc::ptr_eq(&changed.input_symbols, &original.input_symbols));
    assert!(Arc::ptr_eq(&changed.single_arm_reads, &original.single_arm_reads));
    assert!(Arc::ptr_eq(&changed.memory_reads, &original.memory_reads));
    assert_closed_history(&history);
}
