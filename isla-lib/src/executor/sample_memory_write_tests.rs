use super::*;
use crate::bitvector::b64::B64;
use crate::smt::{Config, Context};

#[test]
fn samples_guarded_overlapping_writes_feed_reads_and_preserve_initial_bytes() {
    use Exp::{Not, Var};
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, loc);
    let written = solver.declare_const(crate::smt::smtlib::Ty::Bool, loc);
    let bits = |value, width| Val::Bits(B64::new(value, width));
    let write = |address, data, exclusive| Event::WriteMem {
        value: written,
        write_kind: Val::Unit,
        address: bits(address, 64),
        data: bits(data, 16),
        bytes: 2,
        tag_value: None,
        opts: if exclusive { crate::smt::WriteOpts::exclusive() } else { Default::default() },
        region: "ram",
    };
    let result = solver.declare_bitvector(32, loc);
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::from([("g".into(), Val::Symbolic(guard))]),
        post: BTreeMap::new(),
        result: Val::Symbolic(result),
        memory: vec![
            write(0x1000, 0x2211, false),
            write(0x1001, 0x4433, false),
            write(0x1000, 0xFFFF, true),
            Event::ReadMem {
                value: Val::Symbolic(result),
                read_kind: Val::Unit,
                address: bits(0x1000, 64),
                bytes: 4,
                tag_value: None,
                opts: Default::default(),
                region: "ram",
            },
        ],
        memory_guards: BTreeMap::from([(0, Var(guard)), (1, Var(guard)), (2, Not(Box::new(Var(guard))))]),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    solver.assert(Not(Box::new(Var(written))));
    for (direction, observed) in [(true, 0x55443311), (false, 0x55887766)] {
        let tx = solver.start_transaction_with_guard(Some(Exp::Bool(true)));
        solver.assert(Exp::Eq(Box::new(Var(guard)), Box::new(Exp::Bool(direction))));
        solver.assert(Exp::Eq(Box::new(Var(result)), Box::new(crate::smt::smtlib::bits64(observed, 32))));
        assert!(sat(&mut solver).unwrap());
        let sample = path.materialize(&mut Model::new(&mut solver), &shared, "merge", 1, None).unwrap();
        solver.rollback_transaction(tx);
        assert_eq!(sample.pre_memory.iter().filter(|cell| cell.value.is_some()).count(), if direction { 1 } else { 4 });
        assert_eq!(sample.post_memory[0].value, Some(observed as u8));
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
        assert!(path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())).unwrap().is_some());
    }
}

#[test]
fn samples_同值条件写入仍须证明写足迹唯一() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let shared = SharedState::empty(crate::ir::Symtab::new());
    let loc = SourceLoc::unknown();
    let guard = solver.declare_const(crate::smt::smtlib::Ty::Bool, loc);
    let free = solver.declare_bitvector(8, loc);
    let address = Val::Bits(B64::new(0x1000, 64));
    let byte = Val::Bits(B64::new(0x2a, 8));
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::new(),
        post: BTreeMap::from([("a".into(), Val::Symbolic(free))]),
        result: Val::Unit,
        memory: vec![
            Event::ReadMem {
                value: byte.clone(),
                read_kind: Val::Unit,
                address: address.clone(),
                bytes: 1,
                tag_value: None,
                opts: Default::default(),
                region: "ram",
            },
            Event::WriteMem {
                value: guard,
                write_kind: Val::Unit,
                address,
                data: byte,
                bytes: 1,
                tag_value: None,
                opts: Default::default(),
                region: "ram",
            },
        ],
        memory_guards: BTreeMap::from([(1, Exp::Var(guard))]),
        register_write_guards: BTreeMap::new(),
    };
    assert!(sat(&mut solver).unwrap());
    let mut sample = path.materialize(&mut Model::new(&solver), &shared, "fork", 1, None).unwrap();
    assert_eq!(sample.pre_memory[0].value, Some(0x2a));
    assert_eq!(sample.post_memory[0].value, Some(0x2a));
    assert!(matches!(
        path.judge(&mut solver, &shared, &sample, &[], 1, |_, _| Ok(())),
        Err(ExecError::Type(reason, _)) if reason == "后态不唯一：同一前态存在不同结果或后态"
    ));
    sample.checks.nondeterministic_registers.insert("a".into());
    solver.assert(Exp::Var(guard));
    for (written, valid) in [(vec![0x1000], true), (vec![], false), (vec![0x1000, 0x1001], false)] {
        sample.checks.written_memory = written.into_iter().collect();
        assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(valid));
    }
}

#[test]
fn samples_跨字读写按地址提取并认证每个后态字节() {
    use crate::memory::{install_seq_memory, Memory};
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let loc = SourceLoc::unknown();
    let mut memory = Memory::new();
    install_seq_memory(&mut memory, 64, &mut solver, false);
    let address = Val::Bits(B64::new(0x1006, 64));
    let read = |memory: &Memory<B64>, solver: &mut Solver<B64>| {
        memory.read(Val::Unit, address.clone(), Val::I128(4), solver, false, Default::default()).unwrap()
    };
    let before = read(&memory, &mut solver);
    solver.assert_eq(smt_value(&before, loc).unwrap(), crate::smt::smtlib::bits64(0x44332211, 32));
    memory
        .write(
            Val::Unit,
            Val::Bits(B64::new(0x1007, 64)),
            Val::Bits(B64::new(0xabcd, 16)),
            &mut solver,
            None,
            Default::default(),
        )
        .unwrap();
    read(&memory, &mut solver);
    let path = SamplePath {
        terminal: Default::default(),
        pre: BTreeMap::new(),
        post: BTreeMap::new(),
        result: Val::Unit,
        memory: solver.trace().to_vec().into_iter().rev().filter(|e| e.is_memory_read_or_write()).cloned().collect(),
        memory_guards: BTreeMap::new(),
        register_write_guards: BTreeMap::new(),
    };
    let shared = SharedState::empty(crate::ir::Symtab::new());
    assert!(sat(&mut solver).unwrap());
    let mut sample = path.materialize(&mut Model::new(&solver), &shared, "merge", 1, None).unwrap();
    let cells =
        |memory: &[MemoryCell]| memory.iter().map(|c| (c.address, c.value.unwrap(), c.bytes)).collect::<Vec<_>>();
    assert_eq!(cells(&sample.pre_memory), [(0x1006, 0x11, 1), (0x1007, 0x22, 1), (0x1008, 0x33, 1), (0x1009, 0x44, 1)]);
    assert_eq!(
        cells(&sample.post_memory),
        [(0x1006, 0x11, 1), (0x1007, 0xcd, 1), (0x1008, 0xab, 1), (0x1009, 0x44, 1)]
    );
    assert_eq!(sample.checks.written_memory, BTreeSet::from([0x1007, 0x1008]));
    assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(true));
    sample.post_memory[2].value = Some(0xaa);
    assert_eq!(path.check(&mut solver, &shared, &sample).unwrap(), Some(false));
}
