//! 只对未加强的完整查询延迟启动 Z3。原上下文和模型始终归调用线程所有。
mod isolated;

use super::*;
use crate::executor::program_control;
use crate::smt::{arithmetic, dump, query::HEAVY_QUERIES};
use ahash::AHashSet;
use std::collections::VecDeque;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;

pub(super) const DELAY: Duration = Duration::from_secs(5);

// 返回值的第二项表示增量会话能否继续使用。被取消的会话连同目标层一起释放。
pub(super) unsafe fn search(
    query: &sat::Lowering<'_>,
    session: &mut Session,
    complete: bool,
    roots: impl Iterator<Item = Z3_ast>,
) -> (Z3_lbool, bool) {
    let until = session.interrupt.until;
    #[cfg(test)]
    let force = TEST_RACE_NOW.take();
    let delay = DELAY;
    #[cfg(test)]
    let delay = if force { Duration::ZERO } else { delay };
    if !complete || until.is_some_and(|end| end.saturating_duration_since(Instant::now()) <= delay) {
        return (finish(query, session, bitwuzla_check_sat(session.solver), &session.interrupt), true);
    }

    let cancel = match &session.interrupt.cancel {
        Some(flag) => flag.clone(),
        None => {
            let flag = Arc::new(AtomicBool::new(false));
            session.interrupt = Interrupt { until, cancel: Some(flag.clone()) }.register(session.solver);
            flag
        }
    };
    let checks = program_control::checks_enabled();
    let search = Search(&mut session.solver);
    let (result, proof) = std::thread::scope(|scope| {
        let (finished, wait) = mpsc::channel();
        #[cfg(test)]
        let (release, gate) = mpsc::channel();
        #[cfg(test)]
        let started = TEST_RACE_STARTED.with_borrow(Clone::clone);
        // 原上下文上的准备工作若异常展开，也必须让作用域内的搜索退出。
        let guard = CancelOnDrop(&cancel);
        let worker = scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            #[cfg(test)]
            if force {
                TEST_RACE_STARTED.replace(started);
                TEST_WAIT_FOR_Z3.set(Some(gate));
            }
            let result = search.solve();
            drop(finished);
            result
        });
        let proof = refute(query.ctx, roots, until, &cancel, wait, delay);
        #[cfg(test)]
        let _ = release.send(());
        let result = worker.join().expect("Bitwuzla 查询线程异常退出");
        std::mem::forget(guard);
        (result, proof)
    });
    #[cfg(test)]
    if let Some(proof) = proof {
        let mut results = TEST_Z3_RESULTS.take();
        results.push((proof, result == BITWUZLA_UNKNOWN));
        TEST_Z3_RESULTS.set(results);
    }
    if proof == Some(Z3_L_FALSE) {
        assert_ne!(result, BITWUZLA_SAT, "完整查询的 Bitwuzla 见证与 Z3 反证冲突");
        return (finish(query, session, BITWUZLA_UNSAT, &Interrupt { until, cancel: None }), false);
    }
    (finish(query, session, result, &session.interrupt), true)
}

// 降低时可能在目标后追加常量绑定和范围约束，只越过这些附加项。
unsafe fn guard_split(z3: Z3_context, roots: &[Z3_ast], canceled: impl Fn() -> bool) -> Option<(usize, Z3_ast)> {
    use decl_kind::*;
    let mut terms = roots.iter().rev();
    let target = loop {
        if canceled() {
            return None;
        }
        let (mut app, mut kind) = rewrite::application(z3, *terms.next()?)?;
        if matches!(kind, EQ | ULT | ULEQ)
            && arithmetic::bitvector_constant_operand(z3, app).is_some_and(|(var, ..)| {
                matches!(rewrite::application(z3, var), Some((symbol, UNINTERPRETED)) if Z3_get_app_num_args(z3, symbol) == 0)
            })
        {
            continue;
        }
        if kind == NOT {
            (app, kind) = rewrite::application(z3, Z3_get_app_arg(z3, app, 0))?;
        }
        if !matches!(kind, EQ | DISTINCT) || Z3_get_app_num_args(z3, app) != 2 {
            return None;
        }
        break app;
    };

    // 两侧同步按深度扩展，首次相遇使两侧较深的那一侧也尽可能浅。
    // 遇到 ite 即停止下探，守卫和分支内部的选择均不参与拆分。
    const MAX_DEPTH: usize = 8;
    let mut pending = VecDeque::from([false, true].map(|side| (Z3_get_app_arg(z3, target, side.into()), side, 0)));
    let mut visited = AHashSet::new();
    let mut guards = AHashSet::new();
    let guard = loop {
        let (node, side, depth) = pending.pop_front()?;
        if canceled() {
            return None;
        }
        if !visited.insert((node, side)) {
            continue;
        }
        let (app, kind) = rewrite::application(z3, node)?;
        match kind {
            ITE => {
                let guard = Z3_get_app_arg(z3, app, 0);
                if guards.contains(&(guard, !side)) {
                    break guard;
                }
                guards.insert((guard, side));
            }
            NOT | BNOT | BAND | BOR | BXOR | CONCAT | EXTRACT | ZERO_EXT | SIGN_EXT if depth < MAX_DEPTH => {
                for i in 0..Z3_get_app_num_args(z3, app) {
                    pending.push_back((Z3_get_app_arg(z3, app, i), side, depth + 1));
                }
            }
            _ => {}
        }
    };

    // 分支条件是单元子句。放在最后一个直接使用它的析取子句之后，便于传播。
    // 没有这样的子句时追加到末尾，保持原有断言的相对次序。
    for (i, &term) in roots.iter().enumerate().rev() {
        if canceled() {
            return None;
        }
        let Some((app, OR)) = rewrite::application(z3, term) else { continue };
        for j in 0..Z3_get_app_num_args(z3, app) {
            if Z3_get_app_arg(z3, app, j) == guard {
                return Some((i + 1, guard));
            }
        }
    }
    Some((roots.len(), guard))
}

pub(super) unsafe fn refute(
    source: &Context,
    roots: impl Iterator<Item = Z3_ast>,
    until: Option<Instant>,
    cancel: &AtomicBool,
    mut wait: mpsc::Receiver<()>,
    delay: Duration,
) -> Option<Z3_lbool> {
    if until.is_some_and(|end| end.saturating_duration_since(Instant::now()) <= delay) {
        return None;
    }
    let mut interval = delay;
    let _permit = loop {
        if wait.recv_timeout(interval) != Err(RecvTimeoutError::Timeout)
            || cancel.load(Ordering::Acquire)
            || sat::interrupted(until)
        {
            return None;
        }
        if let Some(permit) = HEAVY_QUERIES.try_acquire() {
            break permit;
        }
        #[cfg(test)]
        if let Some(waiting) = crate::smt::query::TEST_ADMISSION_WAITING.take() {
            waiting.send(()).unwrap();
        }
        // 额度暂满时仍由原式完成通知唤醒，重试不得越过本次查询的截止时间。
        interval = Duration::from_millis(100);
        if let Some(end) = until {
            interval = interval.min(end.saturating_duration_since(Instant::now()));
        }
    };
    let canceled = |wait: &mpsc::Receiver<()>| {
        cancel.load(Ordering::Acquire) || sat::interrupted(until) || wait.try_recv() != Err(mpsc::TryRecvError::Empty)
    };
    // roots 已按顺序包含整式断言和本次假设。导出期间只有调用线程访问原上下文。
    let mut roots: Vec<_> = roots.collect();
    if canceled(&wait) {
        return None;
    }
    // 快照把全部断言装进一个 and。还原这一层，追加守卫时与逐条断言保持
    // 相同的合取结构。不能递归展平或去重，否则会改变原式的项序和重复项。
    let z3 = source.z3_ctx;
    if let [root] = roots.as_slice() {
        if let Some((app, decl_kind::AND)) = rewrite::application(z3, *root) {
            roots = (0..Z3_get_app_num_args(z3, app)).map(|i| Z3_get_app_arg(z3, app, i)).collect();
        }
    }
    let split = guard_split(z3, &roots, || canceled(&wait));
    let mut check = |terms: &[Z3_ast]| {
        if canceled(&wait) {
            return None;
        }
        let text = dump::benchmark_to_smt2(z3, terms, &[]);
        #[cfg(test)]
        if let Some(after_export) = TEST_AFTER_EXPORT.take() {
            after_export();
        }
        if canceled(&wait) {
            return None;
        }
        let isolated = isolated::Context::new();
        if canceled(&wait) {
            return None;
        }
        let answer = eval(isolated, &text, until, cancel, &mut wait);
        Some(if canceled(&wait) { Z3_L_UNDEF } else { answer })
    };
    if let Some((index, guard)) = split {
        // F 等价于 (F ∧ g) ∨ (F ∧ ¬g)。第一支未证伪时无需导出第二支。
        roots.insert(index, guard);
        if check(&roots)? != Z3_L_FALSE {
            return None;
        }
        let opposite = witness_shadow::owned_ast(source, guard).mk_not();
        roots[index] = opposite.z3_ast;
        if check(&roots)? != Z3_L_FALSE {
            return None;
        }
    } else {
        let answer = check(&roots)?;
        if answer != Z3_L_FALSE {
            return Some(answer);
        }
    }
    cancel.store(true, Ordering::Release);
    Some(Z3_L_FALSE)
}

fn eval(
    isolated: isolated::Context,
    text: &str,
    until: Option<Instant>,
    cancel: &AtomicBool,
    wait: &mut mpsc::Receiver<()>,
) -> Z3_lbool {
    // 外层调用的看门线程仍守护原上下文。这里只允许向新上下文发出中断，
    // 直至原生检查退出，防止进入资源作用域时清掉先到的取消信号。
    let interrupt = isolated.interrupt_handle();
    let checks = program_control::checks_enabled();
    let stopped = AtomicBool::new(false);
    let done = &stopped;
    let mut interrupted = false;
    let aborted = &mut interrupted;
    let answer = std::thread::scope(|scope| {
        let _stop = CancelOnDrop(done);
        scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            while !done.load(Ordering::Acquire) {
                if cancel.load(Ordering::Acquire)
                    || sat::interrupted(until)
                    || wait.recv_timeout(Duration::from_millis(1)) != Err(RecvTimeoutError::Timeout)
                {
                    *aborted = true;
                    interrupt.interrupt();
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
        });
        z3_timeout::count_native_check();
        #[cfg(test)]
        if let Some(started) = TEST_RACE_STARTED.take() {
            started.send(()).unwrap();
        }
        isolated.eval(text)
    });
    if interrupted {
        Z3_L_UNDEF
    } else {
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::{query::tests::parse_assertion, Config};

    #[test]
    fn shared_guard_stops_at_outer_choices_and_first_sat() {
        if !crate::run_in_test_process(concat!(module_path!(), "::shared_guard_stops_at_outer_choices_and_first_sat")) {
            return;
        }
        let ctx = Context::new(Config::new());
        z3_timeout::enable_native_check_count();
        unsafe {
            for (input, expected) in [
                (
                    c"(declare-const g Bool) (declare-const h Bool)
                   (assert (= (ite g (ite h #x1 #x2) #x3) (ite h #x1 #x3)))",
                    Some(Z3_L_TRUE),
                ),
                (
                    c"(declare-const g Bool)
                   (assert (= (ite g #x1 #x2) (ite g #x1 #x3)))",
                    None,
                ),
            ] {
                let formula = parse_assertion(&ctx, input);
                let (finished, wait) = mpsc::channel();
                let cancel = AtomicBool::new(false);
                let before = z3_timeout::native_check_count();
                assert_eq!(refute(&ctx, [formula.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO), expected);
                assert_eq!(z3_timeout::native_check_count() - before, 1);
                assert!(!cancel.load(Ordering::Acquire));
                drop(finished);
            }
        }
    }

    #[test]
    fn shared_guard_refutes_both_branches_with_all_premises() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::shared_guard_refutes_both_branches_with_all_premises"
        )) {
            return;
        }
        let ctx = Context::new(Config::new());
        z3_timeout::enable_native_check_count();
        unsafe {
            let formula = parse_assertion(
                &ctx,
                c"
                (declare-const g Bool) (declare-const x (_ BitVec 4))
                (assert (and (= x #xa) (or g (= x #xa))
                    (not (= ((_ zero_extend 4) (ite g x #x5))
                            (bvand #x0f (bvnot (concat #xf (ite g #x5 x))))))
                    (bvult x #xf)))",
            );
            let (finished, wait) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            assert_eq!(
                refute(&ctx, [formula.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO),
                Some(Z3_L_FALSE)
            );
            assert_eq!(z3_timeout::native_check_count(), 2);
            assert!(cancel.load(Ordering::Acquire));
            drop(finished);
        }
    }

    #[test]
    fn shared_guard_sat_branch_keeps_complete_search() {
        if !crate::run_in_test_process(concat!(module_path!(), "::shared_guard_sat_branch_keeps_complete_search")) {
            return;
        }
        let ctx = Context::new(Config::new());
        z3_timeout::enable_native_check_count();
        unsafe {
            let formula = parse_assertion(
                &ctx,
                c"
                (declare-const g Bool)
                (assert (distinct (ite g #x1 #x2) (ite g #x1 #x3)))",
            );
            let roots = [formula.z3_ast];
            let query = sat::Lowering::new(&ctx, None, crate::smt::Z3Backend::Bitwuzla, None);
            let mut session = Session::new(None, Interrupt { until: None, cancel: None });
            assert!(session.assert_roots(ctx.z3_ctx, roots.into_iter()));
            TEST_RACE_NOW.set(true);
            assert_eq!(search(&query, &mut session, true, roots.into_iter()), (Z3_L_TRUE, true));
            assert_eq!(z3_timeout::native_check_count(), 2);
            assert!(TEST_Z3_RESULTS.take().is_empty());
            assert!(witness_shadow::verify_complete_query(
                &ctx,
                query.model.borrow().as_ref().unwrap().model,
                &roots,
                None
            ));
        }
    }

    #[test]
    fn shared_guard_deadline_stops_first_branch() {
        if !crate::run_in_test_process(concat!(module_path!(), "::shared_guard_deadline_stops_first_branch")) {
            return;
        }
        let ctx = Context::new(Config::new());
        z3_timeout::enable_native_check_count();
        unsafe {
            libc::alarm(15);
            let formula = parse_assertion(
                &ctx,
                c"
                (declare-const g Bool) (declare-const x (_ BitVec 128)) (declare-const y (_ BitVec 128))
                (assert (= (ite g (bvmul ((_ zero_extend 128) x) ((_ zero_extend 128) y)) (_ bv0 256))
                           (ite g (_ bv170141183460469231731687303715884105727 256) (_ bv1 256))))",
            );
            let (finished, wait) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            let until = Instant::now() + Duration::from_secs(60);
            let (started, ready) = mpsc::channel();
            TEST_RACE_STARTED.replace(Some(started));
            std::thread::scope(|scope| {
                scope.spawn(move || {
                    ready.recv().unwrap();
                    sat::TEST_EXPIRED.set(until).unwrap();
                });
                assert_eq!(
                    refute(&ctx, [formula.z3_ast].into_iter(), Some(until), &cancel, wait, Duration::ZERO),
                    None
                );
            });
            assert_eq!(z3_timeout::native_check_count(), 1);
            assert!(!cancel.load(Ordering::Acquire));
            drop(finished);
            libc::alarm(0);
        }
    }

    #[test]
    fn export_preserves_arrays_functions_and_indexed_operators() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::export_preserves_arrays_functions_and_indexed_operators"
        )) {
            return;
        }
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(
                &ctx,
                c"
                (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
                (declare-fun f ((_ BitVec 8)) (_ BitVec 128))
                (assert (and (= (f #x03) #x123456789abcdef0123456789abcdef0)
                    (= ((_ extract 15 8) (f (select (store a #x01 #x03) #x01))) #xde)
                    (distinct #x01 #x02 #x03)))",
            );
            let (finished, wait) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            assert_eq!(refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO), Some(Z3_L_TRUE));
            assert!(!cancel.load(Ordering::Acquire));
            drop(finished);
        }
    }

    #[test]
    fn eval_requires_one_exact_result() {
        for (script, expected) in [
            ("(assert false)(check-sat)", Z3_L_FALSE),
            ("(check-sat)", Z3_L_TRUE),
            ("(assert false)(check-sat)(check-sat)", Z3_L_UNDEF),
            ("(echo \"unknown\")", Z3_L_UNDEF),
            ("(echo \"unsat extra\")", Z3_L_UNDEF),
            ("(assert missing)(assert false)(check-sat)", Z3_L_UNDEF),
            ("", Z3_L_UNDEF),
        ] {
            assert_eq!(isolated::Context::new().eval(script), expected, "{script:?}");
        }
    }

    #[test]
    fn concurrent_eval_leaves_host_parameters_unchanged() {
        if !crate::run_in_test_process(concat!(module_path!(), "::concurrent_eval_leaves_host_parameters_unchanged")) {
            return;
        }
        let check_host = || {
            let _lock = crate::smt::Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
            unsafe {
                assert!(crate::smt::z3_global_bool(c"ctrl_c"));
                assert!(!crate::smt::z3_global_bool(c"rewriter.blast_select_store"));
            }
        };
        check_host();
        let gate = std::sync::Barrier::new(crate::smt::query::HEAVY_QUERY_CAPACITY);
        std::thread::scope(|scope| {
            for _ in 0..crate::smt::query::HEAVY_QUERY_CAPACITY {
                scope.spawn(|| {
                    gate.wait();
                    for _ in 0..16 {
                        let ctx = isolated::Context::new();
                        check_host();
                        assert_eq!(
                            ctx.eval(
                                "(declare-const x (_ BitVec 8))
                                 (assert (= (bvmul x x) #x03))(check-sat)"
                            ),
                            Z3_L_FALSE
                        );
                    }
                });
            }
        });
        check_host();
    }

    #[test]
    fn peer_finishes_during_export_or_eval() {
        if !crate::run_in_test_process(concat!(module_path!(), "::peer_finishes_during_export_or_eval")) {
            return;
        }
        let ctx = Context::new(Config::new());
        unsafe {
            libc::alarm(15);
            let root = parse_assertion(
                &ctx,
                c"(declare-const x (_ BitVec 128)) (declare-const y (_ BitVec 128))
                (assert (and (bvugt x (_ bv1 128)) (bvugt y (_ bv1 128))
                (= (bvmul ((_ zero_extend 128) x) ((_ zero_extend 128) y))
                   (_ bv170141183460469231731687303715884105727 256))))",
            );
            let cancel = AtomicBool::new(false);
            let (finished, wait) = mpsc::channel();
            TEST_AFTER_EXPORT.set(Some(Box::new(move || drop(finished))));
            assert_eq!(refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO), None);

            let (finished, wait) = mpsc::channel();
            let (started, ready) = mpsc::channel();
            TEST_RACE_STARTED.replace(Some(started));
            std::thread::scope(|scope| {
                let peer = scope.spawn(move || {
                    ready.recv().unwrap();
                    std::thread::sleep(Duration::from_millis(50));
                    drop(finished);
                    Instant::now()
                });
                assert_eq!(
                    refute(&ctx, [root.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO),
                    Some(Z3_L_UNDEF)
                );
                assert!(peer.join().unwrap().elapsed() < Duration::from_secs(2));
            });
            assert!(!cancel.load(Ordering::Acquire));
            libc::alarm(0);
        }
    }
}
