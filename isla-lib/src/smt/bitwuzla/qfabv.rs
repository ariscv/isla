//! 只对未加强的完整查询延迟启动 Z3。原上下文和模型始终归调用线程所有。
use super::*;
use crate::executor::program_control;
use crate::smt::{query::HEAVY_QUERIES, sat::Pipeline, Config};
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

pub(super) unsafe fn refute(
    source: &Context,
    roots: impl Iterator<Item = Z3_ast>,
    until: Option<Instant>,
    cancel: &AtomicBool,
    wait: mpsc::Receiver<()>,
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
    let isolated = Context::new(Config::new());
    let ctx = isolated.z3_ctx;
    let canceled = || {
        cancel.load(Ordering::Acquire) || sat::interrupted(until) || wait.try_recv() != Err(mpsc::TryRecvError::Empty)
    };
    // 整式的 Z3_translate 无法中途取消。只跨上下文复制声明，在调用线程上按
    // 后序重建应用项。所有断言共用翻译表，宽节点也逐个参数检查取消。
    let z3 = source.z3_ctx;
    let mut copied = AHashMap::<Z3_ast, Ast>::new();
    let mut pending = Vec::new();
    let mut args = Vec::new();
    for root in roots {
        pending.push((root, 0));
        while let Some((node, next)) = pending.pop() {
            if canceled() {
                return None;
            }
            if let Some(term) = copied.get(&node) {
                args.push(term.z3_ast);
                continue;
            }
            let app = rewrite::ast_as_app_unchecked(z3, node);
            let arity = Z3_get_app_num_args(z3, app);
            let decl = Z3_func_decl_to_ast(z3, Z3_get_app_decl(z3, app));
            let local = copied.entry(decl).or_insert_with(|| {
                let ast = Z3_translate(z3, decl, ctx);
                assert!(!ast.is_null(), "复制完整查询的声明失败");
                witness_shadow::owned_ast(&isolated, ast)
            });
            if next < arity {
                pending.push((node, next + 1));
                pending.push((Z3_get_app_arg(z3, app, next), 0));
                continue;
            }
            let start = args.len() - arity as usize;
            let term = Z3_mk_app(ctx, Z3_to_func_decl(ctx, local.z3_ast), arity, args[start..].as_ptr());
            assert!(!term.is_null(), "重建完整查询的应用项失败");
            copied.insert(node, witness_shadow::owned_ast(&isolated, term));
            args.truncate(start);
            args.push(term);
            #[cfg(test)]
            {
                TEST_COPIED.set(TEST_COPIED.get() + 1);
                if let Some(on_copy) = TEST_ON_COPY.take() {
                    on_copy(node);
                }
            }
        }
    }
    if canceled() {
        return None;
    }
    // 保持原整式的合取和断言顺序，避免改变 QF_ABV 的预处理和搜索顺序。
    let formula = witness_shadow::owned_ast(&isolated, sat::conjunction(ctx, &args));
    drop(args);
    if canceled() {
        return None;
    }
    // Z3 按引用计数决定是否展开共享子式。让 copied 持有各节点直至检查结束，
    // 并在 qfaufbv 内缓存重写结果。显式展开条件数组的读取，才能继续展开分支里的写入。
    let solve = Pipeline::retain(ctx, Z3_mk_tactic(ctx, c"qfaufbv".as_ptr()));
    let params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    for name in [c"blast_select_store", c"expand_select_ite", c"cache_all"] {
        Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, name.as_ptr()), true);
    }
    let pipeline = Pipeline::retain(ctx, Z3_tactic_using_params(ctx, solve.1, params));
    Z3_params_dec_ref(ctx, params);
    let solver = Z3_mk_solver_from_tactic(ctx, pipeline.1);
    Z3_solver_inc_ref(ctx, solver);
    let solver = witness_shadow::LocalSolver { ctx: &isolated, solver };
    // SIGINT 只交给 ProgramControl，避免 Z3 在检查期间替换进程信号处理器。
    let params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"ctrl_c".as_ptr()), false);
    Z3_solver_set_params(ctx, solver.solver, params);
    Z3_params_dec_ref(ctx, params);

    Z3_solver_assert(ctx, solver.solver, formula.z3_ast);
    if canceled() {
        return None;
    }

    // 外层调用的看门线程仍守护原上下文。这里只允许向新上下文发出中断，
    // 直至原生检查退出，防止进入资源作用域时清掉先到的取消信号。
    let interrupt = z3_timeout::Z3InterruptHandle::from_context(ctx);
    let checks = program_control::checks_enabled();
    let stopped = AtomicBool::new(false);
    let done = &stopped;
    let answer = std::thread::scope(|scope| {
        let _stop = CancelOnDrop(done);
        scope.spawn(move || {
            let _checks = program_control::CheckScope::enter(checks);
            while !done.load(Ordering::Acquire) {
                if cancel.load(Ordering::Acquire)
                    || sat::interrupted(until)
                    || wait.recv_timeout(Duration::from_millis(1)) != Err(RecvTimeoutError::Timeout)
                {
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
        let answer = Z3_solver_check(ctx, solver.solver);
        if answer == Z3_L_FALSE {
            cancel.store(true, Ordering::Release);
        }
        answer
    });
    Some(answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::query::tests::parse_assertion;

    #[test]
    fn copy_preserves_arrays_functions_and_indexed_operators() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::copy_preserves_arrays_functions_and_indexed_operators"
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
    fn peer_finishes_inside_shared_dag_copy() {
        if !crate::run_in_test_process(concat!(module_path!(), "::peer_finishes_inside_shared_dag_copy")) {
            return;
        }
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))");
            let opposite = root.mk_not();
            let cancel = AtomicBool::new(false);
            for (stop, expected, nodes) in [(true, None, 1), (false, Some(Z3_L_FALSE), 5)] {
                let (finished, wait) = mpsc::channel();
                if stop {
                    // 第一个完成复制的节点是共享叶子 x。断开通道模拟原式搜索完成。
                    let x = root.rewrite_args()[0].rewrite_args()[0].z3_ast;
                    TEST_ON_COPY.set(Some(Box::new(move |node| {
                        assert_eq!(node, x);
                        drop(finished);
                    })));
                }
                let answer =
                    refute(&ctx, [root.z3_ast, opposite.z3_ast].into_iter(), None, &cancel, wait, Duration::ZERO);
                assert_eq!(answer, expected);
                assert_eq!(TEST_COPIED.take(), nodes);
                assert_eq!(cancel.load(Ordering::Acquire), !stop);
            }
        }
    }
}
