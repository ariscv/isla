use super::*;
use crate::bitvector::b64::B64;
use crate::smt::smtlib::Def;
use crate::smt::{Config, Context, Event, WriteOpts};

fn bits(value: u64, width: u32) -> Val<B64> {
    Val::Bits(B64::new(value, width))
}

#[test]
fn 读写按覆盖的字数构造数组操作() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        for (offset, bytes, count) in [
            (Some(0), 8, 1),
            (Some(7), 1, 1),
            (Some(6), 2, 1),
            (Some(3), 4, 1),
            (Some(6), 4, 2),
            (Some(6), 8, 2),
            (None, 1, 1),
            (None, 8, 2),
        ] {
            let mut solver = Solver::<B64>::new(&context);
            let mut memory = Memory::new();
            install_seq_memory_with_order(&mut memory, 64, order, &mut solver, false);
            let address = match offset {
                Some(off) => {
                    let base = solver.declare_bitvector(61, info);
                    solver.define_bitvector(Exp::Concat(Box::new(Exp::Var(base)), Box::new(bits64(off, 3))), info)
                }
                None => solver.declare_bitvector(64, info),
            };
            let address = Val::Symbolic(address);
            memory.read(Val::Unit, address.clone(), Val::I128(bytes), &mut solver, false, ReadOpts::default()).unwrap();
            memory
                .write(Val::Unit, address, bits(0x55, bytes as u32 * 8), &mut solver, None, WriteOpts::default())
                .unwrap();
            let version = memory.ram_version().unwrap();
            let trace = solver.trace().to_vec();
            let read = trace
                .iter()
                .find_map(|e| match e {
                    Event::Smt(Def::Assert(Exp::Eq(_, rhs)), ..) => Some(rhs.as_ref()),
                    _ => None,
                })
                .unwrap();
            let write = trace
                .iter()
                .find_map(|e| match e {
                    Event::Smt(Def::DefineConst(sym, exp), ..) if *sym == version => Some(exp),
                    _ => None,
                })
                .unwrap();
            let selects = |exp: &Exp<Sym>| exp.subexpressions().filter(|e| matches!(e, Exp::Select(..))).count();
            assert_eq!(selects(read), count);
            assert_eq!(write.subexpressions().filter(|e| matches!(e, Exp::Store(..))).count(), count);
            if bytes == 8 && offset == Some(0) {
                assert!(matches!(read, Exp::Select(..)));
                assert!(!read.subexpressions().any(|e| matches!(e, Exp::Bvadd(..) | Exp::Concat(..))));
                assert_eq!(selects(write), 0);
            }
            assert!(trace.iter().any(|e| matches!(e, Event::Smt(Def::DeclareConst(_, Ty::Array(i,v)), ..)
                if **i == Ty::BitVec(61) && **v == Ty::BitVec(64))));
        }
    }
}

#[test]
fn 跨字读写保留两端且遵从字节序() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (order, narrow, cross, full, overlap) in [
        (MemoryByteOrder::Little, [0x66, 0x7766, 0x55443322], 0x99887766, 0xddccbbaa99887766, 0xaabbccdd5544),
        (MemoryByteOrder::Big, [0x11, 0x1100, 0x55443322], 0x1100ffee, 0x1100ffeeddccbbaa, 0x3322aabbccdd),
    ] {
        for symbolic in [false, true] {
            let mut solver = Solver::<B64>::new(&context);
            let mut memory = Memory::new();
            install_seq_memory_with_order(&mut memory, 64, order, &mut solver, false);
            let address = if symbolic {
                let symbol = solver.declare_bitvector(64, info);
                solver.assert_eq(Exp::Var(symbol), bits64(0x1006, 64));
                Val::Symbolic(symbol)
            } else {
                bits(0x1006, 64)
            };
            let write = |mem: &mut Memory<B64>, solver: &mut Solver<B64>, addr, value| {
                mem.write(Val::Unit, addr, value, solver, None, WriteOpts::default()).unwrap();
            };
            let check = |mem: &Memory<B64>, solver: &mut Solver<B64>, addr, bytes, expected| {
                let value = mem.read(Val::Unit, addr, Val::I128(bytes), solver, false, ReadOpts::default()).unwrap();
                let actual = smt_value(&value, info).unwrap();
                assert!(solver.check_sat(info).is_sat().unwrap());
                assert!(
                    solver
                        .check_sat_with(&Exp::Neq(Box::new(actual), Box::new(bits64(expected, bytes as u32 * 8))), info)
                        .is_unsat()
                        .unwrap(),
                    "{order:?} {bytes}"
                );
            };
            write(&mut memory, &mut solver, bits(0x1000, 64), bits(0x7766554433221100, 64));
            write(&mut memory, &mut solver, bits(0x1008, 64), bits(0xffeeddccbbaa9988, 64));
            for (addr, len, expected) in [(0x1006, 1, narrow[0]), (0x1006, 2, narrow[1]), (0x1002, 4, narrow[2])] {
                check(&memory, &mut solver, bits(addr, 64), len, expected);
            }
            check(&memory, &mut solver, address.clone(), 4, cross);
            check(&memory, &mut solver, address.clone(), 8, full);
            write(&mut memory, &mut solver, address.clone(), bits(0xaabbccdd, 32));
            check(&memory, &mut solver, bits(0x1004, 64), 6, overlap);
            write(&mut memory, &mut solver, address, bits(0x123456789abcdef0, 64));
            check(&memory, &mut solver, bits(0x1006, 64), 8, 0x123456789abcdef0);
            check(
                &memory,
                &mut solver,
                bits(0x100e, 64),
                2,
                if order == MemoryByteOrder::Little { 0xffee } else { 0x9988 },
            );
        }
    }
}

#[test]
fn 十六字节访问跨三个字并在窄地址域回绕() {
    use crate::bitvector::b129::B129;
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        for width in [64, 4, 3, 2] {
            let mut solver = Solver::<B129>::new(&context);
            let mut memory = Memory::new();
            install_seq_memory_with_order(&mut memory, width, order, &mut solver, false);
            let address = Val::Bits(B129::new(0xe, 64));
            let value = B129::from_bytes(&[
                0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
            ]);
            memory.write(Val::Unit, address.clone(), Val::Bits(value), &mut solver, None, Default::default()).unwrap();
            let result =
                memory.read(Val::Unit, address, Val::I128(16), &mut solver, false, Default::default()).unwrap();
            let expected = match (width, order) {
                (2, MemoryByteOrder::Little) => B129::from_bytes(&[0x10, 0x11, 0x12, 0x13].repeat(4)),
                (2, MemoryByteOrder::Big) => B129::from_bytes(&[0x1c, 0x1d, 0x1e, 0x1f].repeat(4)),
                (3, MemoryByteOrder::Little) => {
                    B129::from_bytes(&[0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17].repeat(2))
                }
                (3, MemoryByteOrder::Big) => {
                    B129::from_bytes(&[0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f].repeat(2))
                }
                _ => value,
            };
            assert!(solver.check_sat(info).is_sat().unwrap());
            solver.assert_test_bitvector(&result, expected);
        }
    }
}

#[test]
fn 路径已断言对齐时直接读取整字() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut memory = Memory::new();
    install_seq_memory(&mut memory, 64, &mut solver, false);
    let addr = solver.declare_bitvector(64, SourceLoc::unknown());
    solver.assert_eq(Exp::Extract(2, 0, Box::new(Exp::Var(addr))), bits64(0, 3));
    memory.read(Val::Unit, Val::Symbolic(addr), Val::I128(8), &mut solver, false, ReadOpts::default()).unwrap();
    assert!(solver.trace().to_vec().iter().any(
        |event| matches!(event, Event::Smt(Def::Assert(Exp::Eq(_,read)),..) if matches!(read.as_ref(), Exp::Select(..)))
    ));
}

// 只遍历最终版本可达的定义，轨迹中仍需保留每次写的历史版本。
fn array_shape(solver: &Solver<B64>, version: Sym) -> (usize, usize) {
    let defs = solver
        .trace()
        .to_vec()
        .into_iter()
        .filter_map(|event| match event {
            Event::Smt(Def::DefineConst(sym, value), ..) => Some((*sym, value)),
            _ => None,
        })
        .collect::<std::collections::HashMap<_, _>>();
    let mut pending = vec![version];
    let mut seen = std::collections::HashSet::new();
    let mut stores = 0;
    let mut selects = 0;
    while let Some(sym) = pending.pop() {
        if !seen.insert(sym) {
            continue;
        }
        if let Some(value) = defs.get(&sym) {
            for exp in value.subexpressions() {
                match exp {
                    Exp::Var(input) => pending.push(*input),
                    Exp::Store(..) => stores += 1,
                    Exp::Select(..) => selects += 1,
                    _ => (),
                }
            }
        }
    }
    (stores, selects)
}

#[test]
fn 同字八次写只保留一次数组更新和一次旧值读取() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        for exclusive in [false, true] {
            let mut solver = Solver::<B64>::new(&context);
            let mut memory = Memory::new();
            install_seq_memory_with_order(&mut memory, 64, order, &mut solver, false);
            let word = solver.declare_bitvector(61, info);
            let aligned = solver.define_bitvector(Exp::Concat(Box::new(Exp::Var(word)), Box::new(bits64(0, 3))), info);
            for offset in 0..8 {
                let addr = solver
                    .define_bitvector(Exp::Bvadd(Box::new(Exp::Var(aligned)), Box::new(bits64(offset, 64))), info);
                let byte = solver.declare_bitvector(8, info);
                let opts = if exclusive { WriteOpts::exclusive() } else { WriteOpts::default() };
                memory.write(Val::Unit, Val::Symbolic(addr), Val::Symbolic(byte), &mut solver, None, opts).unwrap();
            }
            assert_eq!(array_shape(&solver, memory.ram_version().unwrap()), (1, 1));
            assert_eq!(
                solver.trace().to_vec().iter().filter(|e| matches!(e, Event::WriteMem { bytes: 1, .. })).count(),
                8
            );
        }
    }
}

fn select_at(version: Sym, index: Exp<Sym>) -> Exp<Sym> {
    Exp::Select(Box::new(Exp::Var(version)), Box::new(index))
}

// 四位地址域恰有两个字。独立地按字节定位，地址加法自然覆盖回绕。
fn byte_position(addr: Sym, i: u32, order: MemoryByteOrder) -> (Exp<Sym>, Exp<Sym>) {
    let address = Exp::Bvadd(Box::new(Exp::Var(addr)), Box::new(bits64(i.into(), 4)));
    let word = Exp::Extract(3, 3, Box::new(address.clone()));
    let offset = Exp::Extract(2, 0, Box::new(address));
    let lane = match order {
        MemoryByteOrder::Little => offset,
        MemoryByteOrder::Big => Exp::Bvnot(Box::new(offset)),
    };
    let shift = Exp::Concat(Box::new(Exp::ZeroExtend(58, Box::new(lane))), Box::new(bits64(0, 3)));
    (word, shift)
}

// 逐字节参照每次都读上一个版本，整次独占写在数组外层选择是否提交。
fn byte_stores(
    solver: &mut Solver<B64>,
    before: Sym,
    addr: Sym,
    data: Sym,
    bytes: u32,
    order: MemoryByteOrder,
    guard: Option<Sym>,
) -> Sym {
    let info = SourceLoc::unknown();
    let mut version = before;
    for i in 0..bytes {
        let (word, shift) = byte_position(addr, i, order);
        let source = match order {
            MemoryByteOrder::Little => i,
            MemoryByteOrder::Big => bytes - i - 1,
        };
        let byte = Exp::Extract(source * 8 + 7, source * 8, Box::new(Exp::Var(data)));
        let insert = Exp::Bvshl(Box::new(Exp::ZeroExtend(56, Box::new(byte))), Box::new(shift.clone()));
        let mask = Exp::Bvshl(Box::new(bits64(255, 64)), Box::new(shift));
        let keep = Exp::Bvand(Box::new(select_at(version, word.clone())), Box::new(Exp::Bvnot(Box::new(mask))));
        let value = Exp::Bvor(Box::new(keep), Box::new(insert));
        version = solver.define_const(Exp::Store(Box::new(Exp::Var(version)), Box::new(word), Box::new(value)), info);
    }
    match guard {
        Some(g) => solver.define_const(
            Exp::Ite(Box::new(Exp::Var(g)), Box::new(Exp::Var(version)), Box::new(Exp::Var(before))),
            info,
        ),
        None => version,
    }
}

#[test]
fn 同字写与逐字节写对任意读取等价并保留中间读和提交条件() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory_with_order(&mut memory, 4, order, &mut solver, false);
        let mut reference = memory.ram_version().unwrap();
        let index = solver.declare_bitvector(1, info);
        let r_addr = solver.declare_bitvector(1, info);
        let mut snapshots = Vec::new();
        let mut reads = Vec::new();
        // 前两次重叠，第三次跨界，第四次在跨界后的字上继续写。
        let at = |off| Exp::Concat(Box::new(Exp::Var(index)), Box::new(bits64(off, 3)));
        for (address, bytes, exclusive) in [
            (at(2), 3, true),
            (at(3), 2, true),
            (at(7), 3, true),
            (
                Exp::Concat(
                    Box::new(Exp::Bvadd(Box::new(Exp::Var(index)), Box::new(bits64(1, 1)))),
                    Box::new(bits64(1, 3)),
                ),
                1,
                false,
            ),
        ] {
            let addr = solver.define_bitvector(address, info);
            let data = solver.declare_bitvector(bytes * 8, info);
            let opts = if exclusive { WriteOpts::exclusive() } else { WriteOpts::default() };
            let result =
                memory.write(Val::Unit, Val::Symbolic(addr), Val::Symbolic(data), &mut solver, None, opts).unwrap();
            let Val::Symbolic(commit) = result else { panic!("符号写必须返回提交条件") };
            reference = byte_stores(&mut solver, reference, addr, data, bytes, order, exclusive.then_some(commit));
            snapshots.push((memory.ram_version().unwrap(), reference));
            let read = memory
                .read(Val::Unit, Val::Symbolic(addr), Val::I128(1), &mut solver, false, ReadOpts::default())
                .unwrap();
            let (word, shift) = byte_position(addr, 0, order);
            let word = select_at(reference, word);
            let expected = Exp::Extract(7, 0, Box::new(Exp::Bvlshr(Box::new(word), Box::new(shift))));
            reads.push((smt_value(&read, info).unwrap(), expected));
        }
        assert!(solver.check_sat(info).is_sat().unwrap());
        for (version, expected) in &snapshots {
            let read = |v| Box::new(select_at(v, Exp::Var(r_addr)));
            assert!(solver.check_sat_with(&Exp::Neq(read(*version), read(*expected)), info).is_unsat().unwrap());
        }
        for (read, expected) in reads {
            assert!(solver.check_sat_with(&Exp::Neq(Box::new(read), Box::new(expected)), info).is_unsat().unwrap());
        }
        assert_eq!(array_shape(&solver, snapshots[1].0), (1, 1));
        assert_eq!(array_shape(&solver, snapshots[2].0), (2, 2));
        assert_eq!(array_shape(&solver, snapshots[3].0), (2, 2));
    }
}

#[test]
fn 同字写合并符号偏移但保留可能不同的索引() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory_with_order(&mut memory, 4, order, &mut solver, false);
        let mut reference = memory.ram_version().unwrap();
        let first = solver.declare_bitvector(4, info);
        let second = solver.declare_bitvector(4, info);
        let index = Exp::Extract(3, 3, Box::new(Exp::Var(second)));
        let offset = solver.declare_bitvector(3, info);
        let third = solver.define_bitvector(Exp::Concat(Box::new(index), Box::new(Exp::Var(offset))), info);
        for addr in [first, second, third] {
            let data = solver.declare_bitvector(8, info);
            memory
                .write(Val::Unit, Val::Symbolic(addr), Val::Symbolic(data), &mut solver, None, WriteOpts::default())
                .unwrap();
            reference = byte_stores(&mut solver, reference, addr, data, 1, order, None);
        }
        let version = memory.ram_version().unwrap();
        assert_eq!(array_shape(&solver, version), (2, 2));
        let r_addr = solver.declare_bitvector(1, info);
        let read = |v| Box::new(select_at(v, Exp::Var(r_addr)));
        assert!(solver.check_sat_with(&Exp::Neq(read(version), read(reference)), info).is_unsat().unwrap());
    }
}

#[test]
fn 同字写在保存点回滚和检查点重放后仍使用各自版本() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let mut memory = Memory::new();
    install_seq_memory(&mut memory, 64, &mut solver, false);
    let write = |mem: &mut Memory<B64>, solver: &mut Solver<B64>, addr, value| {
        mem.write(Val::Unit, bits(addr, 64), bits(value, 8), solver, None, WriteOpts::default()).unwrap();
    };
    let check = |mem: &Memory<B64>, solver: &mut Solver<B64>, expected| {
        let read = mem.read(Val::Unit, bits(0, 64), Val::I128(2), solver, false, ReadOpts::default()).unwrap();
        solver.assert_test_bitvector(&read, B64::new(expected, 16));
    };
    write(&mut memory, &mut solver, 0, 0x11);
    let point = crate::smt::checkpoint(&mut solver);
    let mut sibling = memory.clone();
    let tx = solver.start_transaction();
    let mut pending = memory.clone();
    write(&mut pending, &mut solver, 1, 0x22);
    let saved = pending.clone();
    write(&mut pending, &mut solver, 0, 0x33);
    check(&saved, &mut solver, 0x2211);
    check(&pending, &mut solver, 0x2233);
    solver.rollback_transaction(tx);
    write(&mut memory, &mut solver, 1, 0x44);
    let mut replay = Solver::from_checkpoint(&context, point);
    write(&mut sibling, &mut replay, 1, 0x55);
    check(&memory, &mut solver, 0x4411);
    check(&sibling, &mut replay, 0x5511);
    assert_eq!(array_shape(&solver, memory.ram_version().unwrap()), (1, 1));
    assert_eq!(array_shape(&replay, sibling.ram_version().unwrap()), (1, 1));
}

#[test]
fn 同字独占写在单槽地址域内回绕时整体提交() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for order in [MemoryByteOrder::Little, MemoryByteOrder::Big] {
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory_with_order(&mut memory, 2, order, &mut solver, false);
        let initial = memory.ram_version().unwrap();
        let result =
            memory.write(Val::Unit, bits(3, 2), bits(0xbbaa, 16), &mut solver, None, WriteOpts::exclusive()).unwrap();
        let Val::Symbolic(commit) = result else { panic!("独占写必须返回提交条件") };
        let version = memory.ram_version().unwrap();
        let r_addr = solver.declare_bitvector(1, info);
        let old = select_at(initial, bits64(0, 1));
        let kept = Exp::Bvand(Box::new(old), Box::new(bits64(0x00ffff00, 64)));
        let new = Exp::Bvor(Box::new(kept), Box::new(bits64(0xaa0000bb, 64)));
        let stored = Exp::Store(Box::new(Exp::Var(initial)), Box::new(bits64(0, 1)), Box::new(new));
        let reference = solver
            .define_const(Exp::Ite(Box::new(Exp::Var(commit)), Box::new(stored), Box::new(Exp::Var(initial))), info);
        let read = |v| Box::new(select_at(v, Exp::Var(r_addr)));
        assert!(solver.check_sat_with(&Exp::Neq(read(version), read(reference)), info).is_unsat().unwrap());
        assert_eq!(array_shape(&solver, version), (1, 1));
    }
}

#[test]
fn 同字写只在对齐排除进位时合并基址加偏移() {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    let context = Context::new(Config::new());
    let info = SourceLoc::unknown();
    for (aligned, expected) in [(false, (2, 2)), (true, (1, 1))] {
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory(&mut memory, 64, &mut solver, false);
        let base = solver.declare_bitvector(64, info);
        if aligned {
            solver.assert_eq(Exp::Extract(2, 0, Box::new(Exp::Var(base))), bits64(0, 3));
        }
        for off in [1, 7] {
            let addr = solver.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(base)), Box::new(bits64(off, 64))), info);
            memory
                .write(Val::Unit, Val::Symbolic(addr), bits(off, 8), &mut solver, None, WriteOpts::default())
                .unwrap();
        }
        let version = memory.ram_version().unwrap();
        assert_eq!(array_shape(&solver, version), expected);
        if aligned {
            let index = Exp::Extract(63, 3, Box::new(Exp::Var(base)));
            let read = select_at(version, index);
            let written = Exp::Bvand(Box::new(read), Box::new(bits64(0xff0000000000ff00, 64)));
            let expected = bits64(0x0700000000000100, 64);
            assert!(solver.check_sat_with(&Exp::Neq(Box::new(written), Box::new(expected)), info).is_unsat().unwrap());
        }
    }
}
