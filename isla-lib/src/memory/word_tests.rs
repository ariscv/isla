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
