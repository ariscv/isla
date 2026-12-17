//! 共享对齐边界的无符号比较反证。
use super::*;
use crate::executor::program_control;
use crate::smt::prefix_range::structural_suffix_zero;

// 不在原生检查槽内嵌套调用 Z3 化简。只使用结构本身已能证明的对齐位数。
pub(in crate::smt) unsafe fn alignment(ctx: &Context, term: Z3_ast) -> u32 {
    if !structural_suffix_zero(ctx, term, 1, false) {
        return 0;
    }
    let mut low = 1;
    let mut high = rewrite::bitvector_width(ctx.z3_ctx, term);
    while low < high {
        let mid = low + (high - low).div_ceil(2);
        if structural_suffix_zero(ctx, term, mid, false) {
            low = mid;
        } else {
            high = mid - 1;
        }
    }
    low
}

pub(in crate::smt) fn comparison_key<'ctx>(value: &Ast<'ctx>, width: u32, bits: u32, side: usize) -> Ast<'ctx> {
    let mut key = value.zero_extend(1);
    if side == 1 {
        let mask = Ast::mk_bv_u64(value.ctx, bits, 0).mk_bvnot().zero_extend(width + 1 - bits);
        key = key.mk_bvadd(&mask);
    }
    key.extract(width, bits)
}

// 对齐边界 b = k · 2^n。b ≤ x 只依赖 floor(x / 2^n)，x ≤ b 只依赖
// ceil(x / 2^n)。相同的商必有相同的比较结果，其余情况允许独立取值。
// 把原比较的真值赋给新命题总能扩展原模型，因而只可使用放宽式的 UNSAT。
unsafe fn prepare(ctx: &Context, exact: &Session, proof: &mut Session, roots: &[Z3_ast]) -> bool {
    let z3 = ctx.z3_ctx;
    let mut zeros = AHashMap::new();
    let mut indices = AHashMap::new();
    let mut groups = Vec::<Vec<_>>::new();
    let mut independent = Vec::new();
    for &term in &exact.translated.bounds {
        if proof.interrupt.stopped() {
            return false;
        }
        let (app, kind) = rewrite::application(z3, term).unwrap();
        let args = [Z3_get_app_arg(z3, app, 0), Z3_get_app_arg(z3, app, 1)];
        if args.iter().any(|&arg| rewrite::is_bitvector_numeral(z3, arg)) {
            continue;
        }
        let suffix = args.map(|arg| *zeros.entry(arg).or_insert_with(|| alignment(ctx, arg)));
        let side = match suffix {
            [0, 0] => continue,
            [0, _] => 1,
            [_, 0] => 0,
            // 两侧都对齐的比较不参与单边分组，也不为其展开二次配对。
            _ => {
                independent.push(term);
                continue;
            }
        };
        let group = *indices.entry((kind, side, args[side])).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        // a < b 等价于 ¬(b ≤ a)，同余键按交换后的位置取整。
        let rounding = side ^ usize::from(kind == decl_kind::ULT);
        groups[group].push((term, args[1 - side], rounding, suffix[side]));
    }
    let mut clauses = Vec::new();
    let owned = |node| witness_shadow::owned_ast(ctx, node);
    for group in groups {
        let width = rewrite::bitvector_width(z3, group[0].1);
        // 每个比较约节省一个字宽的位运算。配对成本超过它时保留原比较。
        if group.len() < 2 || group.len() > width as usize {
            continue;
        }
        let mut peers = Vec::new();
        for (term, varying, side, bits) in group {
            if proof.interrupt.stopped() {
                return false;
            }
            let key = comparison_key(&owned(varying), width, bits, side);
            let atom = owned(term);
            for (other, peer) in &peers {
                if proof.interrupt.stopped() {
                    return false;
                }
                clauses.push(key.mk_eq(other).mk_not().mk_or(&atom.mk_eq(peer)));
            }
            peers.push((key, atom));
            independent.push(term);
        }
    }
    if clauses.is_empty() {
        return false;
    }
    // 仅在独立的反证会话内替换比较。原式和所有附加关系共用同一份翻译表。
    let sort = bitwuzla_mk_bool_sort(proof.tm);
    for term in independent {
        if proof.interrupt.stopped() {
            return false;
        }
        proof.translated.terms.insert(term, bitwuzla_mk_const(proof.tm, sort, ptr::null()));
    }
    proof.assert_roots(z3, clauses.iter().map(|clause| clause.z3_ast).chain(roots.iter().copied()))
}

#[cfg(test)]
thread_local! {
    static TEST_PANIC_AFTER_SPAWN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) unsafe fn compete(
    query: &sat::Lowering<'_>,
    exact: &mut Session,
    roots: &[Z3_ast],
    complete: bool,
) -> Z3_lbool {
    let until = exact.interrupt.until;
    let done = Arc::new(AtomicBool::new(false));
    let mut proof = Session::new(query.seed, Interrupt { until, cancel: Some(done.clone()) });
    if !prepare(query.ctx, exact, &mut proof, roots) {
        if exact.interrupt.stopped() {
            return Z3_L_UNDEF;
        }
        return qfabv::search(query, exact, complete, roots.iter().copied()).0;
    }
    exact.interrupt = Interrupt { until, cancel: Some(done.clone()) }.register(exact.solver);
    let search = Search(&mut proof.solver);
    let checks = program_control::checks_enabled();
    let (result, relaxed) = std::thread::scope(|scope| {
        // 必须在作用域自动等待线程之前通知放宽式的终止回调，包括内层异常展开。
        let guard = CancelOnDrop(&done);
        let signal = done.clone();
        let worker = scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            z3_timeout::count_native_check();
            let result = search.solve();
            if result == BITWUZLA_UNSAT {
                signal.store(true, Ordering::Release);
            }
            result
        });
        #[cfg(test)]
        assert!(!TEST_PANIC_AFTER_SPAWN.take(), "注入内层查询异常");
        let result = qfabv::search(query, exact, complete, roots.iter().copied()).0;
        drop(guard);
        (result, worker.join().expect("对齐边界反证线程异常退出"))
    });
    let interrupt = Interrupt { until, cancel: None };
    if relaxed == BITWUZLA_UNSAT {
        assert_ne!(result, Z3_L_TRUE, "原式见证与对齐边界反证冲突");
        return finish(query, exact, BITWUZLA_UNSAT, &interrupt);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::{query::tests::parse_assertion, Config};

    #[test]
    fn panic_before_exact_search_cancels_relaxed_worker() {
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(
                &ctx,
                c"
                (declare-const a (_ BitVec 6))
                (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                (assert (let ((b (concat a #b00))) (and (bvule x b) (bvule y b))))",
            );
            let query = sat::Lowering::new(&ctx, None, crate::smt::Z3Backend::Bitwuzla, None);
            let mut exact = Session::new(None, Interrupt { until: None, cancel: None });
            assert!(exact.assert_roots(ctx.z3_ctx, [root.z3_ast].into_iter()));
            TEST_PANIC_AFTER_SPAWN.set(true);
            let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                compete(&query, &mut exact, &[root.z3_ast], true)
            }))
            .unwrap_err();
            assert_eq!(panic.downcast_ref::<&str>(), Some(&"注入内层查询异常"));
            assert!(exact.interrupt.stopped());
        }
    }

    unsafe fn check_bounds(ctx: &Context, root: &Ast<'_>, relaxed: u32, expected: u32) {
        let z3 = ctx.z3_ctx;
        let session = || Session::new(None, Interrupt { until: None, cancel: None });
        let mut exact = session();
        assert!(exact.assert_roots(z3, [root.z3_ast].into_iter()));
        let mut proof = session();
        assert!(prepare(ctx, &exact, &mut proof, &[root.z3_ast]));
        assert_eq!(bitwuzla_check_sat(proof.solver), relaxed);
        assert_eq!(bitwuzla_check_sat(exact.solver), expected);
        let query = sat::Lowering::new(ctx, None, crate::smt::Z3Backend::Bitwuzla, None);
        let mut full = session();
        assert!(full.assert_roots(z3, [root.z3_ast].into_iter()));
        let result = compete(&query, &mut full, &[root.z3_ast], true);
        if expected == BITWUZLA_SAT {
            assert_eq!(result, Z3_L_TRUE);
            let model = query.model.take().unwrap();
            assert!(witness_shadow::verify_complete_query(ctx, model.model, &[root.z3_ast], None));
        } else {
            assert_eq!(result, Z3_L_FALSE);
            assert!(query.model.take().is_none());
        }
    }

    #[test]
    fn aligned_bounds_preserve_rounding_and_wraparound() {
        let ctx = Context::new(Config::new());
        unsafe {
            // 低两位为零的边界。左侧向上取整，右侧向下取整，最大值向上取整需保留进位。
            for (first, second, expected) in [
                ("(bvule x b)", "(bvule y b)", BITWUZLA_UNSAT),
                ("(bvult x b)", "(bvult y b)", BITWUZLA_UNSAT),
                ("(bvult b x)", "(bvult b y)", BITWUZLA_UNSAT),
                // 4 和 5 向下取整相同，向上取整不同。严格比较应交换取整方向。
                ("(bvult b x)", "(bvult b t)", BITWUZLA_SAT),
                ("(bvult t b)", "(bvult x b)", BITWUZLA_UNSAT),
                ("(bvule b x)", "(bvule b y)", BITWUZLA_UNSAT),
                ("(bvule y b)", "(bvule z b)", BITWUZLA_SAT),
                ("(bvule b z)", "(bvule b y)", BITWUZLA_SAT),
                ("(bvule w b)", "(bvule hi b)", BITWUZLA_SAT),
                ("(bvule hi b)", "(bvule hi2 b)", BITWUZLA_UNSAT),
            ] {
                let text = std::ffi::CString::new(format!(
                    "(declare-const a (_ BitVec 6))
                     (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                     (declare-const z (_ BitVec 8)) (declare-const w (_ BitVec 8)) (declare-const t (_ BitVec 8))
                     (declare-const hi (_ BitVec 8)) (declare-const hi2 (_ BitVec 8))
                     (assert (let ((b (concat a #b00)))
                       (and (= x #x05) (= y #x07) (= z #x09) (= w #x00) (= t #x04)
                            (= hi #xff) (= hi2 #xfd) {first} (not {second}))))"
                ))
                .unwrap();
                let root = parse_assertion(&ctx, &text);
                check_bounds(&ctx, &root, expected, expected);
            }
        }
    }

    #[test]
    fn aligned_bounds_full_width_preserves_floor_and_carry() {
        let ctx = Context::new(Config::new());
        // 乘零构造非字面的全宽对齐边界。向下取整恒为零，向上取整须区分零和所有正数。
        for width in [2, 65, 129] {
            for (x, first, second, expected) in [
                (0, "(bvule b x)", "(bvule b y)", BITWUZLA_UNSAT),
                (0, "(bvule x b)", "(bvule y b)", BITWUZLA_SAT),
                (1, "(bvule x b)", "(bvule y b)", BITWUZLA_UNSAT),
            ] {
                let text = std::ffi::CString::new(format!(
                    "(declare-const a (_ BitVec {width}))
                     (declare-const x (_ BitVec {width})) (declare-const y (_ BitVec {width}))
                     (assert (let ((b (bvmul a (_ bv0 {width}))))
                       (and (= x (_ bv{x} {width})) (= y (bvnot (_ bv0 {width})))
                            {first} (not {second}))))"
                ))
                .unwrap();
                unsafe {
                    let root = parse_assertion(&ctx, &text);
                    check_bounds(&ctx, &root, expected, expected);
                }
            }
        }
    }

    #[test]
    fn aligned_bounds_relaxation_can_only_refute() {
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(
                &ctx,
                c"
                (declare-const a (_ BitVec 6))
                (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                (assert (let ((b (concat a #b00)))
                    (and (= x #x09) (= y #x01) (bvule x b) (not (bvule y b)))))",
            );
            check_bounds(&ctx, &root, BITWUZLA_SAT, BITWUZLA_UNSAT);
            let mut exact = Session::new(None, Interrupt { until: None, cancel: None });
            assert!(exact.assert_roots(ctx.z3_ctx, [root.z3_ast].into_iter()));
            let mut expired = Session::new(None, Interrupt { until: Some(Instant::now()), cancel: None });
            assert!(!prepare(&ctx, &exact, &mut expired, &[root.z3_ast]));
        }
    }
}
