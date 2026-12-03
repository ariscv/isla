use super::*;
use crate::bitvector::b64::B64;
use crate::ir::regions::RegionPoint;
use crate::smt::{Config, Context};
use Formula::*;

fn context_for_test() -> Context {
    crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
    Context::new(Config::new())
}

fn record(id: usize, parent: Option<usize>, arm: &'static str, condition: Sym) -> RegionMergeRecord<B64> {
    RegionMergeRecord {
        record_id: id,
        parent_record: parent,
        arm,
        function: Name::from_u32(0),
        branch_pc: 0,
        join: RegionPoint::Instruction(0),
        condition,
        source_loc: SourceLoc::unknown(),
        depth: 0,
        outcome: RegionRecordOutcome::Merged,
        value_symbols: Default::default(),
        input_symbols: Default::default(),
        single_arm_reads: Vec::new().into(),
        memory_reads: Vec::new().into(),
    }
}

fn count(solver: &mut Solver<B64>, records: &[RegionMergeRecord<B64>], cap: Option<usize>) -> Value {
    let original = solver.trace().to_vec().len();
    let frame = MergeEnumeration { records, pure_definitions: &[], signature: 0 };
    let result = enumerate(&frame, solver, cap).unwrap().json();
    assert_eq!(solver.trace().to_vec().len(), original);
    assert_eq!(solver.transaction_depth(), 0);
    assert_eq!(result["mode"], "bound");
    result
}

#[test]
fn 串行分叉与大整数() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let records: Vec<_> = (0..200)
        .map(|id| record(id, None, "root", solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown())))
        .collect();
    assert_eq!(count(&mut solver, &records[..2], None)["upper_paths"], "4");
    let result = count(&mut solver, &records, None);
    assert_eq!(result["upper_paths"], (num_bigint::BigUint::from(1u8) << 200usize).to_string());
    assert!(result["queries"].as_u64().unwrap() <= 401);
}

#[test]
fn 重复条件与类数上限() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let g = solver.declare_const(smtlib::Ty::Bool, SourceLoc::unknown());
    let records = [record(0, None, "root", g), record(1, None, "root", g)];
    assert_eq!(count(&mut solver, &records, None)["upper_paths"], "2");
    let capped = count(&mut solver, &records, Some(1));
    assert_eq!(capped["upper_paths"], "4");
    assert_eq!(capped["capped"], true);
}

#[test]
fn 区间及遗忘前证明蕴含() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_const(smtlib::Ty::BitVec(64), loc);
    let y = solver.declare_const(smtlib::Ty::Bool, loc);
    let below = |n| Bvult(Box::new(Var(x)), Box::new(smtlib::bits64(n, 64)));
    let ten = solver.define_const(below(10), loc);
    let five = solver.define_const(below(5), loc);
    let mixed = solver.define_const(And(Box::new(Var(ten)), Box::new(Var(y))), loc);
    assert_eq!(
        count(&mut solver, &[record(0, None, "root", ten), record(1, None, "root", five)], None)["upper_paths"],
        "3"
    );
    assert_eq!(
        count(&mut solver, &[record(0, None, "root", mixed), record(1, None, "root", ten)], None)["upper_paths"],
        "3"
    );
}

#[test]
fn 原断言连接已遗忘输入与后续守卫() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let x = solver.declare_const(smtlib::Ty::Bool, loc);
    let y = solver.declare_const(smtlib::Ty::Bool, loc);
    solver.assert(Eq(Box::new(Var(x)), Box::new(Var(y))));
    let records = [record(0, None, "root", x), record(1, None, "root", y)];
    assert_eq!(count(&mut solver, &records, None)["upper_paths"], "2");
    solver.assert(Bool(false));
    assert_eq!(count(&mut solver, &[], None)["upper_paths"], "0");
}

#[test]
fn 嵌套守卫与祖先的后续根() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let g = solver.declare_const(smtlib::Ty::Bool, loc);
    let h = solver.declare_const(smtlib::Ty::Bool, loc);
    let j = solver.declare_const(smtlib::Ty::Bool, loc);
    let records = [
        record(2, Some(0), "then", h),
        record(3, Some(0), "then", j),
        record(0, None, "root", g),
        record(1, None, "root", h),
    ];
    assert_eq!(count(&mut solver, &records[..3], None)["upper_paths"], "5");
    assert_eq!(count(&mut solver, &records, None)["upper_paths"], "6");
}

#[test]
fn 单臂原断言与死亡记录() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let g = solver.declare_const(smtlib::Ty::Bool, loc);
    let h = solver.declare_const(smtlib::Ty::Bool, loc);
    solver.assert(Var(g));
    let mut dead = record(3, None, "root", h);
    dead.outcome = RegionRecordOutcome::Dead;
    let records = [record(2, Some(1), "then", h), record(1, None, "root", g), dead];
    let result = count(&mut solver, &records, None);
    assert_eq!(result["upper_paths"], "2");
    assert_eq!(result["guards"], 2);
}

#[test]
fn 两项关闭或连续区间共十四条() {
    let ctx = context_for_test();
    let mut solver = Solver::new(&ctx);
    let loc = SourceLoc::unknown();
    let mut input = |ty| solver.declare_const(ty, loc);
    let tor0 = input(smtlib::Ty::Bool);
    let tor1 = input(smtlib::Ty::Bool);
    let x = input(smtlib::Ty::BitVec(64));
    let b0 = input(smtlib::Ty::BitVec(64));
    let b1 = input(smtlib::Ty::BitVec(64));
    let nonempty0 = solver.define_const(Neq(Box::new(Var(b0)), Box::new(smtlib::bits64(0, 64))), loc);
    let less = |a, b| Bvult(Box::new(Var(a)), Box::new(Var(b)));
    let below0 = solver.define_const(less(x, b0), loc);
    let nonempty1 = solver.define_const(less(b0, b1), loc);
    let below1 = solver.define_const(less(x, b1), loc);
    let mut records =
        vec![record(0, None, "root", tor0), record(1, Some(0), "then", nonempty0), record(2, Some(1), "then", below0)];
    // 首项关闭、区间为空或未命中时进入第二项。三个分支都使用相同的边界公式。
    for (id, parent) in [(3, 0), (7, 1), (11, 2)] {
        records.extend([
            record(id, Some(parent), "else", tor1),
            record(id + 1, Some(id), "then", nonempty1),
            record(id + 2, Some(id + 1), "then", below0),
            record(id + 3, Some(id + 2), "else", below1),
        ]);
    }
    assert_eq!(count(&mut solver, &records, None)["upper_paths"], "14");
}
