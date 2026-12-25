//! 进程内 SAT 后端。所有原生对象只在创建它们的查询线程上使用。
use super::*;
use crate::executor::program_control::stopping;
use std::ffi::{c_char, c_int, c_void};
use witness_shadow::ModelCopy;

type Handle = *mut c_void;
type Terminate = unsafe extern "C" fn(Handle) -> c_int;

extern "C" {
    fn ccadical_init() -> Handle;
    fn ccadical_release(s: Handle);
    fn ccadical_add(s: Handle, lit: c_int);
    fn ccadical_set_option(s: Handle, name: *const c_char, value: c_int);
    fn ccadical_set_terminate(s: Handle, state: Handle, callback: Terminate);
    fn ccadical_solve(s: Handle) -> c_int;
    fn ccadical_val(s: Handle, lit: c_int) -> c_int;
    fn kissat_init() -> Handle;
    fn kissat_release(s: Handle);
    fn kissat_add(s: Handle, lit: c_int);
    fn kissat_set_option(s: Handle, name: *const c_char, value: c_int) -> c_int;
    fn kissat_set_terminate(s: Handle, state: Handle, callback: Terminate);
    fn kissat_solve(s: Handle) -> c_int;
    fn kissat_value(s: Handle, lit: c_int) -> c_int;
}

#[cfg(test)]
thread_local! {
    pub(super) static TEST_WAIT_FOR_DEADLINE: Cell<bool> = const { Cell::new(false) };
}

// 仅在独立子进程内推进指定查询的截止时间，包括原生回调和看门线程。
#[cfg(all(test, has_bitwuzla))]
pub(super) static TEST_EXPIRED: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();

pub(super) fn interrupted(until: Option<Instant>) -> bool {
    #[cfg(all(test, has_bitwuzla))]
    if until.is_some_and(|end| TEST_EXPIRED.get() == Some(&end)) {
        return true;
    }
    stopping() || until.is_some_and(|end| Instant::now() >= end)
}

pub(super) unsafe extern "C" fn terminate(state: Handle) -> c_int {
    let until = *state.cast::<Option<Instant>>();
    #[cfg(test)]
    if TEST_WAIT_FOR_DEADLINE.replace(false) {
        std::thread::sleep(until.unwrap().saturating_duration_since(Instant::now()));
    }
    interrupted(until).into()
}

struct TerminateState {
    until: Option<Instant>,
    requested: Cell<bool>,
}

unsafe extern "C" fn terminate_native(state: Handle) -> c_int {
    let state = &*state.cast::<TerminateState>();
    let stop = terminate(ptr::from_ref(&state.until).cast_mut().cast()) != 0;
    if stop {
        state.requested.set(true);
    }
    stop.into()
}

fn decode_solve_result(backend: Z3Backend, result: c_int, terminate_requested: bool) -> Z3_lbool {
    match result {
        20 => Z3_L_FALSE,
        10 => Z3_L_TRUE,
        0 => {
            assert!(terminate_requested, "SAT 搜索无故中断");
            Z3_L_UNDEF
        }
        -1 if backend == Z3Backend::Cadical => {
            assert!(terminate_requested, "CaDiCaL 非中断异常返回 -1");
            Z3_L_UNDEF
        }
        other => panic!("无效 SAT 结果 {other}"),
    }
}

struct Native {
    handle: Handle,
    add: unsafe extern "C" fn(Handle, c_int),
    solve: unsafe extern "C" fn(Handle) -> c_int,
    value: unsafe extern "C" fn(Handle, c_int) -> c_int,
    release: unsafe extern "C" fn(Handle),
    // 回调状态的生命周期覆盖求解和释放，且独立于 Native 自身的移动。
    state: *mut TerminateState,
}

impl Native {
    fn new(backend: Z3Backend, seed: Option<u32>, until: Option<Instant>) -> Self {
        let seed = (seed.unwrap_or(0) % 2_000_000_001) as i32;
        unsafe {
            let (handle, add, solve, value, release) = match backend {
                Z3Backend::Cadical => {
                    let handle = ccadical_init();
                    assert!(!handle.is_null());
                    (
                        handle,
                        ccadical_add as unsafe extern "C" fn(Handle, c_int),
                        ccadical_solve as unsafe extern "C" fn(Handle) -> c_int,
                        ccadical_val as unsafe extern "C" fn(Handle, c_int) -> c_int,
                        ccadical_release as unsafe extern "C" fn(Handle),
                    )
                }
                Z3Backend::Kissat => {
                    let handle = kissat_init();
                    assert!(!handle.is_null());
                    (
                        handle,
                        kissat_add as unsafe extern "C" fn(Handle, c_int),
                        kissat_solve as unsafe extern "C" fn(Handle) -> c_int,
                        kissat_value as unsafe extern "C" fn(Handle, c_int) -> c_int,
                        kissat_release as unsafe extern "C" fn(Handle),
                    )
                }
                Z3Backend::Z3 | Z3Backend::Bitwuzla => unreachable!("该后端不使用 CNF 接口"),
            };
            let state = Box::into_raw(Box::new(TerminateState { until, requested: Cell::new(false) }));
            let solver = Self { handle, add, solve, value, release, state };
            match backend {
                Z3Backend::Cadical => {
                    ccadical_set_option(handle, c"seed".as_ptr(), seed);
                    ccadical_set_option(handle, c"quiet".as_ptr(), 1);
                    ccadical_set_terminate(handle, state.cast(), terminate_native);
                }
                Z3Backend::Kissat => {
                    kissat_set_option(handle, c"seed".as_ptr(), seed);
                    kissat_set_option(handle, c"quiet".as_ptr(), 1);
                    kissat_set_terminate(handle, state.cast(), terminate_native);
                }
                Z3Backend::Z3 | Z3Backend::Bitwuzla => unreachable!(),
            }
            solver
        }
    }

    fn until(&self) -> Option<Instant> {
        unsafe { (*self.state).until }
    }

    fn terminate_requested(&self) -> bool {
        unsafe { (*self.state).requested.get() }
    }
}

impl Drop for Native {
    fn drop(&mut self) {
        unsafe {
            (self.release)(self.handle);
            drop(Box::from_raw(self.state));
        }
    }
}

pub(super) struct AstVector(Z3_context, pub(super) Z3_ast_vector);

impl AstVector {
    pub(super) unsafe fn retain(ctx: Z3_context, vector: Z3_ast_vector) -> Self {
        Z3_ast_vector_inc_ref(ctx, vector);
        Self(ctx, vector)
    }
}

impl Drop for AstVector {
    fn drop(&mut self) {
        unsafe { Z3_ast_vector_dec_ref(self.0, self.1) };
    }
}

// 保留断言顺序，单个根不再包一层 and。独立求解和超时快照共用相同的装配方式。
pub(super) unsafe fn conjunction(ctx: Z3_context, terms: &[Z3_ast]) -> Z3_ast {
    match terms {
        [] => Z3_mk_true(ctx),
        [root] => *root,
        _ => Z3_mk_and(ctx, terms.len().try_into().expect("断言数超出 Z3 接口"), terms.as_ptr()),
    }
}

/// 同一个函数声明只安装一个解释。未观察到的入参可取首个结果。
pub(super) unsafe fn add_entry(
    z3: Z3_context,
    model: Z3_model,
    decl: Z3_func_decl,
    inputs: &[Ast<'_>],
    value: &Ast<'_>,
) {
    let f = if Z3_model_has_interp(z3, model, decl) {
        Z3_model_get_func_interp(z3, model, decl)
    } else {
        Z3_add_func_interp(z3, model, decl, value.z3_ast)
    };
    Z3_func_interp_inc_ref(z3, f);
    let args = AstVector::retain(z3, Z3_mk_ast_vector(z3));
    for input in inputs {
        Z3_ast_vector_push(z3, args.1, input.z3_ast);
    }
    Z3_func_interp_add_entry(z3, f, args.1, value.z3_ast);
    Z3_func_interp_dec_ref(z3, f);
}

#[cfg(test)]
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Releases {
    pub(super) goals: usize,
    pub(super) tactics: usize,
    pub(super) results: usize,
    pub(super) solvers: usize,
}

#[cfg(test)]
thread_local! {
    pub(super) static TEST_RELEASES: RefCell<Releases> = RefCell::default();
}

pub(super) struct Goal(Z3_context, pub(super) Z3_goal);
impl Goal {
    pub(super) unsafe fn retain(ctx: Z3_context, goal: Z3_goal) -> Self {
        Z3_goal_inc_ref(ctx, goal);
        Self(ctx, goal)
    }
}
impl Drop for Goal {
    fn drop(&mut self) {
        unsafe { Z3_goal_dec_ref(self.0, self.1) };
        #[cfg(test)]
        TEST_RELEASES.with_borrow_mut(|counts| counts.goals += 1);
    }
}

pub(super) struct Pipeline(Z3_context, pub(super) Z3_tactic);
impl Pipeline {
    pub(super) unsafe fn retain(ctx: Z3_context, tactic: Z3_tactic) -> Self {
        Z3_tactic_inc_ref(ctx, tactic);
        Self(ctx, tactic)
    }
}
impl Drop for Pipeline {
    fn drop(&mut self) {
        unsafe { Z3_tactic_dec_ref(self.0, self.1) };
        #[cfg(test)]
        TEST_RELEASES.with_borrow_mut(|counts| counts.tactics += 1);
    }
}

pub(super) struct Applied(Z3_context, pub(super) Z3_apply_result);
impl Drop for Applied {
    fn drop(&mut self) {
        unsafe { Z3_apply_result_dec_ref(self.0, self.1) };
        #[cfg(test)]
        TEST_RELEASES.with_borrow_mut(|counts| counts.results += 1);
    }
}

impl Applied {
    pub(super) unsafe fn apply(ctx: Z3_context, pipeline: Z3_tactic, goal: Z3_goal) -> Option<Self> {
        let result = Z3_tactic_apply(ctx, pipeline, goal);
        if result.is_null() {
            return None;
        }
        Z3_apply_result_inc_ref(ctx, result);
        Some(Self(ctx, result))
    }
}

// 官方 Z3 5.4 的 Z3_tactic_apply_ex 会拒绝本策略链的 rlimit 和 timeout 参数，
// 且只有 solver_check 会安装 scoped_rlimit。用同一 Context 的空求解器提供资源作用域，
// 在其最终检查回调内同步执行策略。空求解器从不接收查询断言，CNF 仍由原生后端求解。
struct LimitedApply {
    ctx: Z3_context,
    pipeline: Z3_tactic,
    goal: Z3_goal,
    invoked: bool,
    result: Option<Applied>,
}

impl LimitedApply {
    unsafe fn run(mut self, limit: u32) -> Option<Applied> {
        // z3-sys 0.5 尚未声明用户传播器接口。
        extern "C" {
            fn Z3_solver_propagate_init(
                ctx: Z3_context,
                solver: Z3_solver,
                state: Handle,
                push: unsafe extern "C" fn(Handle, Handle),
                pop: unsafe extern "C" fn(Handle, Handle, u32),
                fresh: unsafe extern "C" fn(Handle, Z3_context) -> Handle,
            );
            fn Z3_solver_propagate_final(
                ctx: Z3_context,
                solver: Z3_solver,
                check: unsafe extern "C" fn(Handle, Handle),
            );
        }
        unsafe extern "C" fn push(_: Handle, _: Handle) {}
        unsafe extern "C" fn pop(_: Handle, _: Handle, _: u32) {}
        unsafe extern "C" fn fresh(_: Handle, _: Z3_context) -> Handle {
            // 空的 simple solver 不应复制到其它 Context。
            std::process::abort()
        }
        unsafe extern "C" fn check(state: Handle, _: Handle) {
            let state = &mut *state.cast::<LimitedApply>();
            // Z3 取消时可能再次调用最终检查。
            if !state.invoked {
                state.invoked = true;
                state.result = Applied::apply(state.ctx, state.pipeline, state.goal);
            }
        }
        unsafe extern "C" fn limited_error(ctx: Z3_context, code: ErrorCode) {
            if code != ErrorCode::Exception
                || CStr::from_ptr(Z3_get_error_msg(ctx, code)) != c"max. resource limit exceeded"
            {
                z3_error_handler(ctx, code);
            }
        }

        let ctx = self.ctx;
        let solver = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        let params = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, params);
        Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"rlimit".as_ptr()), limit);
        // 统一由外层看门线程按共享截止时间取消，避免第二个计时器抢先触发。
        Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"timeout".as_ptr()), u32::MAX);
        Z3_solver_set_params(ctx, solver, params);
        Z3_params_dec_ref(ctx, params);
        Z3_solver_propagate_init(ctx, solver, ptr::from_mut(&mut self).cast(), push, pop, fresh);
        Z3_solver_propagate_final(ctx, solver, check);
        Z3_set_error_handler(ctx, Some(limited_error));
        let status = Z3_solver_check(ctx, solver);
        Z3_set_error_handler(ctx, Some(z3_error_handler));
        Z3_solver_dec_ref(ctx, solver);
        match status {
            Z3_L_TRUE => self.result,
            Z3_L_UNDEF => None,
            _ => panic!("空求解器不应返回不可满足"),
        }
    }
}

pub(super) struct Lowering<'ctx> {
    pub(super) ctx: &'ctx Context,
    pipeline: Option<Pipeline>,
    backend: Z3Backend,
    pub(super) seed: Option<u32>,
    pub(super) reason: Cell<&'static str>,
    pub(super) probe_timeout: Cell<Option<Duration>>,
    pub(super) timeout: Cell<Option<Duration>>,
    pub(super) model: RefCell<Option<ModelCopy<'ctx>>>,
    #[cfg(has_bitwuzla)]
    pub(super) bitwuzla_abstraction: bool,
    #[cfg(has_bitwuzla)]
    pub(super) incremental: Option<bitwuzla::Incremental<'ctx>>,
    #[cfg(test)]
    pub(super) variables: Cell<usize>,
}

impl<'ctx> Lowering<'ctx> {
    // 接收流水线已有的引用。
    pub(super) unsafe fn new(
        ctx: &'ctx Context,
        pipeline: Option<Pipeline>,
        backend: Z3Backend,
        seed: Option<u32>,
    ) -> Self {
        Self {
            ctx,
            pipeline,
            backend,
            seed,
            reason: Cell::new("unknown"),
            probe_timeout: Cell::new(None),
            timeout: Cell::new(None),
            model: RefCell::new(None),
            #[cfg(has_bitwuzla)]
            bitwuzla_abstraction: true,
            #[cfg(has_bitwuzla)]
            incremental: None,
            #[cfg(test)]
            variables: Cell::new(0),
        }
    }

    pub(super) unsafe fn check(
        &self,
        solver: Z3_solver,
        assumptions: &[Z3_ast],
        until: Option<Instant>,
        complete: bool,
    ) -> Z3_lbool {
        let ctx = self.ctx.z3_ctx;
        self.model.take();
        self.reason.set("unknown");
        #[cfg(has_bitwuzla)]
        if self.backend == Z3Backend::Bitwuzla {
            return bitwuzla::check(self, solver, assumptions, until, complete);
        }
        let pipeline = self.pipeline.as_ref().expect("CNF 后端缺少预处理策略").1;
        let goal = Goal::retain(ctx, Z3_mk_goal(ctx, true, false, false));
        let assertions = AstVector::retain(ctx, Z3_solver_get_assertions(ctx, solver));
        for i in 0..Z3_ast_vector_size(ctx, assertions.1) {
            if i % 256 == 0 && interrupted(until) {
                return Z3_L_UNDEF;
            }
            Z3_goal_assert(ctx, goal.1, Z3_ast_vector_get(ctx, assertions.1, i));
        }
        drop(assertions);
        for (i, &term) in assumptions.iter().enumerate() {
            if i % 256 == 0 && interrupted(until) {
                return Z3_L_UNDEF;
            }
            Z3_goal_assert(ctx, goal.1, term);
        }
        if interrupted(until) {
            return Z3_L_UNDEF;
        }
        let applied = if let Some(limit) = self.ctx.config.rlimit {
            let before = proof_profile::resource_count(self.ctx, solver).unwrap_or(0);
            let scope = LimitedApply { ctx, pipeline, goal: goal.1, invoked: false, result: None };
            let applied = scope.run(limit);
            if applied.is_none() && !interrupted(until) {
                let after = proof_profile::resource_count(self.ctx, solver).expect("缺少 Z3 资源计数");
                assert!(after >= before + u64::from(limit), "Z3 预处理无故中断");
                self.reason.set("max. resource limit exceeded");
                return Z3_L_UNDEF;
            }
            applied
        } else {
            Applied::apply(ctx, pipeline, goal.1)
        };
        let Some(applied) = applied else {
            assert!(interrupted(until), "Z3 降低失败");
            return Z3_L_UNDEF;
        };
        for i in 0..Z3_apply_result_get_num_subgoals(ctx, applied.1) {
            if interrupted(until) {
                return Z3_L_UNDEF;
            }
            let subgoal = Goal::retain(ctx, Z3_apply_result_get_subgoal(ctx, applied.1, i));
            assert_eq!(Z3_goal_precision(ctx, subgoal.1), GoalPrec::Precise);
            if Z3_goal_is_decided_unsat(ctx, subgoal.1) {
                continue;
            }
            let model = Z3_mk_model(ctx);
            Z3_model_inc_ref(ctx, model);
            let partial = ModelCopy { ctx: self.ctx, model };
            if !Z3_goal_is_decided_sat(ctx, subgoal.1) {
                let native = Native::new(self.backend, self.seed, until);
                match self.solve_cnf(&native, subgoal.1, partial.model) {
                    Z3_L_FALSE => continue,
                    Z3_L_TRUE => (),
                    _ => return Z3_L_UNDEF,
                }
            }
            // 官方 Z3 5.4 将模型转换器挂在各自的子目标上。
            let model = Z3_goal_convert_model(ctx, subgoal.1, partial.model);
            if model.is_null() {
                assert!(interrupted(until), "Z3 无法恢复求解模型");
                return Z3_L_UNDEF;
            }
            Z3_model_inc_ref(ctx, model);
            self.model.replace(Some(ModelCopy { ctx: self.ctx, model }));
            return Z3_L_TRUE;
        }
        Z3_L_FALSE
    }

    unsafe fn solve_cnf(&self, native: &Native, goal: Z3_goal, model: Z3_model) -> Z3_lbool {
        let ctx = self.ctx.z3_ctx;
        let mut ids = ahash::AHashMap::new();
        let mut atoms = Vec::new();
        let mut clause = Vec::new();
        let mut work = 0usize;
        'clauses: for i in 0..Z3_goal_size(ctx, goal) {
            if i % 256 == 0 && interrupted(native.until()) {
                return Z3_L_UNDEF;
            }
            let formula = Z3_goal_formula(ctx, goal, i);
            let (app, kind) = rewrite::application(ctx, formula).expect("CNF 子句不是应用");
            let disjunction = kind == decl_kind::OR;
            let count = if disjunction { Z3_get_app_num_args(ctx, app) } else { 1 };
            clause.clear();
            for j in 0..count {
                work += 1;
                if work % 1024 == 0 && interrupted(native.until()) {
                    return Z3_L_UNDEF;
                }
                let literal = if disjunction { Z3_get_app_arg(ctx, app, j) } else { formula };
                let (app, kind) = rewrite::application(ctx, literal).expect("CNF 文字不是应用");
                let negative = kind == decl_kind::NOT;
                let atom = if negative { Z3_get_app_arg(ctx, app, 0) } else { literal };
                let (app, kind) = if negative {
                    rewrite::application(ctx, atom).expect("CNF 否定项不是应用")
                } else {
                    (app, kind)
                };
                if kind == decl_kind::TRUE || kind == decl_kind::FALSE {
                    if (kind == decl_kind::TRUE) != negative {
                        continue 'clauses;
                    }
                    continue;
                }
                assert!(
                    kind == decl_kind::UNINTERPRETED
                        && Z3_get_app_num_args(ctx, app) == 0
                        && rewrite::sort_kind_raw(ctx, Z3_get_sort(ctx, atom)) == SortKind::Bool as u32,
                    "CNF 中存在非零元布尔原子或嵌套公式，声明种类为 {kind}"
                );
                clause.push((atom, negative));
            }
            for &(atom, negative) in &clause {
                work += 1;
                if work % 1024 == 0 && interrupted(native.until()) {
                    return Z3_L_UNDEF;
                }
                let id = *ids.entry(atom).or_insert_with(|| {
                    atoms.push(atom);
                    i32::try_from(atoms.len()).expect("SAT 变量数溢出")
                });
                (native.add)(native.handle, if negative { -id } else { id });
            }
            (native.add)(native.handle, 0);
        }
        #[cfg(test)]
        self.variables.set(atoms.len());
        let result = (native.solve)(native.handle);
        match decode_solve_result(self.backend, result, native.terminate_requested()) {
            Z3_L_FALSE => return Z3_L_FALSE,
            Z3_L_TRUE => (),
            Z3_L_UNDEF => return Z3_L_UNDEF,
            _ => unreachable!(),
        }
        let yes = Ast::mk_bool(self.ctx, true);
        let no = Ast::mk_bool(self.ctx, false);
        for (i, atom) in atoms.into_iter().enumerate() {
            if i % 256 == 0 && interrupted(native.until()) {
                return Z3_L_UNDEF;
            }
            let id = i32::try_from(i + 1).unwrap();
            let value = (native.value)(native.handle, id);
            // Kissat 允许部分赋值，其完整见证约定将未约束位补为真。
            assert!(value == id || value == -id || (value == 0 && self.backend == Z3Backend::Kissat));
            let decl = Z3_get_app_decl(ctx, rewrite::ast_as_app_unchecked(ctx, atom));
            Z3_add_const_interp(ctx, model, decl, if value >= 0 { yes.z3_ast } else { no.z3_ast });
        }
        Z3_L_TRUE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::executor::program_control;

    #[test]
    fn stop_during_wide_clause_scan_and_import() {
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        unsafe {
            let goal = Goal::retain(z3, Z3_mk_goal(z3, true, false, false));
            let atom = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"atom".as_ptr(), Z3_mk_bool_sort(z3)));
            let args = [atom.z3_ast; 1025];
            Z3_goal_assert(z3, goal.1, Z3_mk_or(z3, 1025, args.as_ptr()));
            for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
                let pipeline = Pipeline::retain(z3, Z3_mk_tactic(z3, c"skip".as_ptr()));
                let lowering = Lowering::new(&ctx, Some(pipeline), backend, None);
                let model = Z3_mk_model(z3);
                Z3_model_inc_ref(z3, model);
                let model = ModelCopy { ctx: &ctx, model };
                for checks in [1, 2] {
                    let native = Native::new(backend, None, None);
                    let result =
                        program_control::stop_after_checks(checks, || lowering.solve_cnf(&native, goal.1, model.model));
                    assert_eq!(result, Z3_L_UNDEF);
                    assert_eq!(lowering.variables.get(), 0, "中断必须早于原生搜索");
                }
            }
        }
    }

    #[test]
    fn native_instances_solve_and_terminate_concurrently() {
        let ready = std::sync::Barrier::new(8);
        std::thread::scope(|scope| {
            for i in 0..8 {
                let ready = &ready;
                scope.spawn(move || {
                    let backend = if i % 2 == 0 { Z3Backend::Cadical } else { Z3Backend::Kissat };
                    ready.wait();
                    for n in 0..16 {
                        let sat = Native::new(backend, Some(n), None);
                        let sign = if (n + i) % 2 == 0 { 1 } else { -1 };
                        unsafe {
                            for lit in [sign, 2, 0, sign, -2, 0, -sign, 2, 0] {
                                (sat.add)(sat.handle, lit);
                            }
                            assert_eq!((sat.solve)(sat.handle), 10);
                            assert_eq!((sat.value)(sat.handle, 1), sign);
                            assert_eq!((sat.value)(sat.handle, 2), 2);
                        }
                    }
                    // 鸽巢原理保证进入实际搜索。中断必须经 C 回调返回 0。
                    for stop in [true, false] {
                        let until = (!stop).then(Instant::now);
                        let solver = Native::new(backend, None, until);
                        let add = |lit| unsafe { (solver.add)(solver.handle, lit) };
                        for pigeon in 0..11 {
                            for hole in 1..=10 {
                                add(pigeon * 10 + hole);
                            }
                            add(0);
                            for earlier in 0..pigeon {
                                for hole in 1..=10 {
                                    add(-(pigeon * 10 + hole));
                                    add(-(earlier * 10 + hole));
                                    add(0);
                                }
                            }
                        }
                        let check = || unsafe { assert_eq!((solver.solve)(solver.handle), 0) };
                        if stop {
                            program_control::stop_after_checks(0, check);
                        } else {
                            check();
                        }
                    }
                });
            }
        });
    }

    #[test]
    fn decode_solve_result_maps_valid_and_interrupted_codes() {
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            for was_interrupted in [false, true] {
                assert_eq!(decode_solve_result(backend, 20, was_interrupted), Z3_L_FALSE);
                assert_eq!(decode_solve_result(backend, 10, was_interrupted), Z3_L_TRUE);
            }
            assert_eq!(decode_solve_result(backend, 0, true), Z3_L_UNDEF);
        }
        assert_eq!(decode_solve_result(Z3Backend::Cadical, -1, true), Z3_L_UNDEF);
    }

    #[test]
    #[should_panic(expected = "SAT 搜索无故中断")]
    fn decode_solve_result_rejects_uninterrupted_zero() {
        let _ = decode_solve_result(Z3Backend::Cadical, 0, false);
    }

    #[test]
    #[should_panic(expected = "CaDiCaL 非中断异常返回 -1")]
    fn decode_solve_result_rejects_uninterrupted_cadical_minus_one() {
        let _ = decode_solve_result(Z3Backend::Cadical, -1, false);
    }

    #[test]
    #[should_panic(expected = "无效 SAT 结果 -1")]
    fn decode_solve_result_rejects_kissat_minus_one() {
        let _ = decode_solve_result(Z3Backend::Kissat, -1, true);
    }

    #[test]
    #[should_panic(expected = "无效 SAT 结果 42")]
    fn decode_solve_result_rejects_unknown_code() {
        let _ = decode_solve_result(Z3Backend::Cadical, 42, true);
    }

    #[test]
    fn cadical_lucky_phases_async_termination_never_leaks_negative_result() {
        struct TerminateAfter {
            remaining: usize,
            triggered: bool,
        }

        unsafe extern "C" fn terminate_after(state: Handle) -> c_int {
            let state = &mut *state.cast::<TerminateAfter>();
            if state.remaining == 0 {
                state.triggered = true;
                return 1;
            }
            state.remaining -= 1;
            0
        }

        // 分别覆盖 trivially_false_satisfiable（全含负文字）与 trivially_true_satisfiable
        // （首个子句纯正文字迫使跳过 trivially_false_satisfiable 后进入 trivially_true_satisfiable）
        // 在第 0..=16 次异步终止检查时触发中断，验证 ccadical_solve 绝不泄漏 -1。
        for trivial_true_phase in [false, true] {
            let mut saw_interrupted_zero = false;
            for remaining in 0..=16 {
                let mut state = TerminateAfter { remaining, triggered: false };
                unsafe {
                    let handle = ccadical_init();
                    assert!(!handle.is_null());
                    ccadical_set_option(handle, c"quiet".as_ptr(), 1);
                    ccadical_set_option(handle, c"terminateint".as_ptr(), 1);
                    ccadical_set_terminate(handle, ptr::from_mut(&mut state).cast(), terminate_after);
                    if trivial_true_phase {
                        ccadical_add(handle, 1);
                        ccadical_add(handle, 2);
                        ccadical_add(handle, 0);
                        for v in 1..=2000 {
                            ccadical_add(handle, v);
                            ccadical_add(handle, -(v + 1));
                            ccadical_add(handle, 0);
                        }
                    } else {
                        for v in 1..=2000 {
                            ccadical_add(handle, -v);
                            ccadical_add(handle, v + 1);
                            ccadical_add(handle, 0);
                        }
                    }
                    let result = ccadical_solve(handle);
                    ccadical_release(handle);
                    assert!(
                        result == 0 || result == 10,
                        "CaDiCaL lucky_phases 异步终止泄漏非法结果 {result}（phase={trivial_true_phase}, remaining={remaining}）"
                    );
                    if state.triggered {
                        assert_eq!(result, 0);
                        saw_interrupted_zero = true;
                    }
                }
            }
            assert!(saw_interrupted_zero, "测试未命中异步终止路径（phase={trivial_true_phase}）");
        }
    }

    #[test]
    fn cadical_solve_cnf_expired_deadline_returns_undef() {
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        unsafe {
            let goal = Goal::retain(z3, Z3_mk_goal(z3, true, false, false));
            let a = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"a".as_ptr(), Z3_mk_bool_sort(z3)));
            let b = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"b".as_ptr(), Z3_mk_bool_sort(z3)));
            let clause = Z3_mk_or(z3, 2, [a.z3_ast, b.z3_ast].as_ptr());
            Z3_goal_assert(z3, goal.1, clause);
            let pipeline = Pipeline::retain(z3, Z3_mk_tactic(z3, c"skip".as_ptr()));
            let lowering = Lowering::new(&ctx, Some(pipeline), Z3Backend::Cadical, None);
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            let model = ModelCopy { ctx: &ctx, model };
            let until = Some(Instant::now());
            let native = Native::new(Z3Backend::Cadical, None, until);
            assert_eq!(lowering.solve_cnf(&native, goal.1, model.model), Z3_L_UNDEF);
        }
    }

    #[test]
    fn terminate_requested_tracks_callback_across_return_boundary() {
        // 1. 求解返回前未触发终止回调，即使返回后截止时间立即到期，terminate_requested 仍为 false，
        //    不会误将非中断异常码 -1 吞成 UNDEF。
        let until = Some(Instant::now() + Duration::from_millis(20));
        let native = Native::new(Z3Backend::Cadical, None, until);
        unsafe {
            (native.add)(native.handle, 1);
            (native.add)(native.handle, 0);
            assert_eq!((native.solve)(native.handle), 10);
        }
        assert!(!native.terminate_requested());
        std::thread::sleep(until.unwrap().saturating_duration_since(Instant::now()) + Duration::from_millis(2));
        assert!(interrupted(until));
        let requested = native.terminate_requested();
        assert!(!requested);
        assert!(std::panic::catch_unwind(|| decode_solve_result(Z3Backend::Cadical, -1, requested)).is_err());

        // 2. 求解期间实际触发过软停止回调后，即使作用域退出并清除软停止标志，
        //    terminate_requested 仍保持 true，不会误判为无故中断。
        let native = Native::new(Z3Backend::Cadical, None, None);
        for pigeon in 0..11 {
            for hole in 1..=10 {
                unsafe { (native.add)(native.handle, pigeon * 10 + hole) };
            }
            unsafe { (native.add)(native.handle, 0) };
            for earlier in 0..pigeon {
                for hole in 1..=10 {
                    unsafe {
                        (native.add)(native.handle, -(pigeon * 10 + hole));
                        (native.add)(native.handle, -(earlier * 10 + hole));
                        (native.add)(native.handle, 0);
                    }
                }
            }
        }
        let result = program_control::stop_after_checks(0, || unsafe { (native.solve)(native.handle) });
        assert_eq!(result, 0);
        assert!(!interrupted(None));
        assert!(native.terminate_requested());
        assert_eq!(decode_solve_result(Z3Backend::Cadical, result, native.terminate_requested()), Z3_L_UNDEF);
        assert_eq!(decode_solve_result(Z3Backend::Cadical, -1, native.terminate_requested()), Z3_L_UNDEF);
    }
}
