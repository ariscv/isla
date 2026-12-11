//! 查询资源边界：事务内复用完整约束前缀，事务外保留既有策略及显式增量范围。
use super::*;
use crate::executor::program_control::{self, stopping, StopListener};
use crate::smt::finite_domain::singleton::DivisorDomains;
use std::sync::{Arc, Condvar, LazyLock};

#[cfg(test)]
thread_local! {
    static TEST_OBLIGATION_SELECTORS: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(super) static TEST_ADMISSION_WAITING: Cell<Option<std::sync::mpsc::Sender<()>>> = const { Cell::new(None) };
}

#[cfg(test)]
pub(super) fn take_test_obligation_selectors() -> Vec<usize> {
    TEST_OBLIGATION_SELECTORS.take()
}

// 大型前缀搜索和冻结认证共享原生工作空间额度。每个重型查询占一份额度。
pub(super) const HEAVY_QUERY_CAPACITY: usize = 8;
pub(super) static HEAVY_QUERIES: LazyLock<QueryAdmission> = LazyLock::new(|| QueryAdmission::new(HEAVY_QUERY_CAPACITY));

pub(super) struct QueryAdmission {
    capacity: usize,
    state: Arc<AdmissionState>,
}

struct AdmissionState {
    active: Mutex<usize>,
    changed: Condvar,
}

pub(super) struct QueryPermit<'a>(&'a QueryAdmission);

impl QueryAdmission {
    const HEAVY_REPLAY_EVENTS: usize = 4096;

    pub(super) fn new(capacity: usize) -> Self {
        assert!(capacity > 0);
        Self { capacity, state: Arc::new(AdmissionState { active: Mutex::new(0), changed: Condvar::new() }) }
    }

    pub(super) fn acquire(&self) -> Result<QueryPermit<'_>, SmtError> {
        let mut listener = None;
        let mut active = self.state.active.lock().unwrap();
        loop {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if *active < self.capacity {
                *active += 1;
                return Ok(QueryPermit(self));
            }
            if listener.is_none() && program_control::checks_enabled() && program_control::active() {
                // 登记时也可能同步收到已发布的停止事件，因此先让出准入锁。
                drop(active);
                let state = Arc::clone(&self.state);
                listener = StopListener::if_active(move || {
                    let _active = state.active.lock().unwrap();
                    state.changed.notify_all();
                });
                active = self.state.active.lock().unwrap();
                continue;
            }
            #[cfg(test)]
            if let Some(waiting) = TEST_ADMISSION_WAITING.take() {
                let _ = waiting.send(());
            }
            active = self.state.changed.wait(active).unwrap();
        }
    }

    pub(super) fn with_certification_context<T>(
        &self,
        source: &Context,
        replay_events: usize,
        run: impl FnOnce(&Context) -> T,
    ) -> Result<T, SmtError> {
        if crate::executor::program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let _permit = if replay_events >= Self::HEAVY_REPLAY_EVENTS { Some(self.acquire()?) } else { None };
        // 认证器及其 Context 先销毁，随后才归还额度。结果不得借用该 Context。
        let context = Context::from_config(Rc::clone(&source.config));
        Ok(run(&context))
    }

    #[cfg(test)]
    pub(super) fn active(&self) -> usize {
        *self.state.active.lock().unwrap()
    }
}

impl Drop for QueryPermit<'_> {
    fn drop(&mut self) {
        let mut active = self.0.state.active.lock().unwrap();
        *active = active.checked_sub(1).expect("重型查询计数失衡");
        // 已取消的等待者会退出，仍需让独立查询重新竞争这份许可。
        self.0.state.changed.notify_all();
    }
}

impl Context {
    fn query_config(&self) -> impl Fn() -> Config + 'static {
        let (options, validation) = (self.config.solver_options, self.config.validation);
        let params = self.config.native_params.clone();
        move || {
            let mut config = Config::new();
            (config.solver_options, config.validation) = (options, validation);
            for (name, value) in &params {
                config.set_param_value(name, value);
            }
            config
        }
    }
}

pub(super) enum QueryPurpose<'a> {
    General,
    ExitObligationGroup,
    RangeProof,
    BooleanProof,
    BranchFeasibility,
    EntryBranchFeasibility(Option<&'a Exp<Sym>>),
    PrefixGroupFeasibility,
}

impl QueryPurpose<'_> {
    pub(super) fn requests_snapshot<B: BV>(&self, solver: &Solver<B>, ast: &Ast) -> bool {
        match self {
            Self::General
            | Self::ExitObligationGroup
            | Self::EntryBranchFeasibility(_)
            | Self::PrefixGroupFeasibility => false,
            Self::RangeProof => true,
            Self::BooleanProof | Self::BranchFeasibility => large_default_query(solver, ast),
        }
    }

    pub(super) fn uses_fresh_prefix_solver<B: BV>(&self, solver: &Solver<B>, ast: &Ast) -> bool {
        matches!(self, Self::PrefixGroupFeasibility)
            && solver.region_queries_deferred()
            && large_default_query(solver, ast)
    }

    pub(super) fn flat_query_mode<B: BV>(
        &self,
        solver: &Solver<B>,
        snapshot_requested: bool,
        active_assumptions: &[Z3_ast],
    ) -> Option<FlatQueryMode> {
        match self {
            Self::General | Self::BranchFeasibility => Some(FlatQueryMode::AllowSlices),
            Self::BooleanProof if snapshot_requested => Some(FlatQueryMode::AllowSlices),
            // 只有当前活动臂或缓冲前提达到规模门槛时，小目标才改用整式降低。
            Self::BooleanProof
                if solver.transaction_depth() > 0
                    && SMT_CONFIG.get().unwrap().tactic == Tactic::Default
                    && !solver.incremental_checks
                    && large_query_dag(
                        solver.ctx.z3_ctx,
                        active_assumptions
                            .iter()
                            .copied()
                            .chain(solver.native_arm_guards().iter().map(|ast| ast.z3_ast)),
                    ) =>
            {
                Some(FlatQueryMode::Complete)
            }
            _ => None,
        }
    }
}

pub(super) fn large_default_query<B: BV>(solver: &Solver<B>, ast: &Ast) -> bool {
    SMT_CONFIG.get().unwrap().tactic == Tactic::Default
        && !solver.incremental_checks
        && large_query_dag(solver.ctx.z3_ctx, [ast.z3_ast])
}

fn large_query_dag(ctx: Z3_context, roots: impl IntoIterator<Item = Z3_ast>) -> bool {
    // 统计翻译后 DAG 的节点和边，沿内联定义识别大型目标。
    let mut pending: Vec<_> = roots.into_iter().collect();
    let mut visited = HashSet::new();
    let mut work = 0;
    while let Some(node) = pending.pop() {
        if !visited.insert(node) {
            continue;
        }
        work += 1;
        if work >= 256 {
            return true;
        }
        unsafe {
            if Z3_get_ast_kind(ctx, node) == AstKind::App {
                let app = Z3_to_app(ctx, node);
                for index in 0..Z3_get_app_num_args(ctx, app) {
                    work += 1;
                    if work >= 256 {
                        return true;
                    }
                    pending.push(Z3_get_app_arg(ctx, app, index));
                }
            }
        }
    }
    false
}

unsafe fn complete_model_asts(ctx: &Context, model: Z3_model, asts: &[Z3_ast]) -> Result<(), SmtError> {
    let z3 = ctx.z3_ctx;
    for &ast in asts {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let mut evaluated = ptr::null_mut();
        let success = z3_timeout::program_call(z3, || Z3_model_eval(z3, model, ast, true, &mut evaluated))
            .ok_or(SmtError::ProgramStopped)?;
        assert!(success && !evaluated.is_null(), "补全数组索引必须得到模型值");
    }
    Ok(())
}

struct SatLoweringFragment {
    nodes: usize,
    contains_datatype: bool,
    enum_ite: bool,
    ackermann_pairs: u64,
    array_indices: Vec<Z3_ast>,
}

/// 识别可降低的完整公式，统计共享节点、枚举值 ITE、自由数组读索引及配对数。
unsafe fn sat_lowering_fragment(
    context: &Context,
    assertions: &[Z3_ast],
    allow_array: bool,
) -> Result<Option<SatLoweringFragment>, SmtError> {
    let ctx = context.z3_ctx;
    let free = context.small_simplifications.borrow_mut().uninterpreted_kind(ctx);
    let boolean_ops = DeclKind::TRUE as u32..=DeclKind::IMPLIES as u32;
    let bitvector_ops = DeclKind::BNUM as u32..DeclKind::PR_UNDEF as u32;
    let enum_ops = DeclKind::DT_CONSTRUCTOR as u32..=DeclKind::DT_IS as u32;
    let mut pending = assertions.to_vec();
    let mut visited = ahash::AHashSet::new();
    let mut enums = HashSet::new();
    let mut array_reads = HashMap::<Z3_ast, u64>::new();
    let mut ackermann_pairs = 0;
    let mut array_indices = Vec::new();
    let mut contains_datatype = false;
    let mut enum_ite = false;
    while let Some(node) = pending.pop() {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if !visited.insert(node) {
            continue;
        }
        let Some((app, kind)) = rewrite::application(ctx, node) else {
            return Ok(None);
        };
        let sort = Z3_get_sort(ctx, node);
        match rewrite::sort_kind_raw(ctx, sort) {
            kind if kind == SortKind::Bool as u32 || kind == SortKind::BV as u32 => (),
            sort_kind if sort_kind == SortKind::Datatype as u32 => {
                contains_datatype = true;
                if enums.insert(sort) {
                    for i in 0..Z3_get_datatype_sort_num_constructors(ctx, sort) {
                        if stopping() {
                            return Err(SmtError::ProgramStopped);
                        }
                        if Z3_get_domain_size(ctx, Z3_get_datatype_sort_constructor(ctx, sort, i)) != 0 {
                            return Ok(None);
                        }
                    }
                }
                enum_ite |= kind == DeclKind::ITE as u32;
            }
            _ => return Ok(None),
        }
        let arity = Z3_get_app_num_args(ctx, app);
        match kind {
            kind if allow_array && kind == DeclKind::SELECT as u32 && arity == 2 => {
                // bvarray2uf 可直接转换对自由位向量数组的读取。其它位置的数组类型由常规遍历排除。
                let array = Z3_get_app_arg(ctx, app, 0);
                let Some((array_app, array_kind)) = rewrite::application(ctx, array) else {
                    return Ok(None);
                };
                let array_sort = Z3_get_sort(ctx, array);
                if array_kind != free
                    || Z3_get_app_num_args(ctx, array_app) != 0
                    || rewrite::sort_kind_raw(ctx, Z3_get_array_sort_domain(ctx, array_sort)) != SortKind::BV as u32
                    || rewrite::sort_kind_raw(ctx, Z3_get_array_sort_range(ctx, array_sort)) != SortKind::BV as u32
                {
                    return Ok(None);
                }
                // 每次读与同一数组中已经访问的不同读各组成一对。
                let reads = array_reads.entry(array).or_default();
                ackermann_pairs += *reads;
                *reads += 1;
                let index = Z3_get_app_arg(ctx, app, 1);
                array_indices.push(index);
                pending.push(index);
            }
            kind if kind == free && arity == 0 => (),
            kind if boolean_ops.contains(&kind) || bitvector_ops.contains(&kind) || enum_ops.contains(&kind) => {
                for i in 0..arity {
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    pending.push(Z3_get_app_arg(ctx, app, i));
                }
            }
            _ => return Ok(None),
        }
    }
    if stopping() {
        return Err(SmtError::ProgramStopped);
    }
    Ok(Some(SatLoweringFragment { nodes: visited.len(), contains_datatype, enum_ite, ackermann_pairs, array_indices }))
}

fn sat_lowering_tactic_names(fragment: &SatLoweringFragment) -> impl Iterator<Item = &'static CStr> + '_ {
    [
        c"propagate-values",
        c"solve-eqs",
        c"elim-term-ite",
        c"dt2bv",
        c"bvarray2uf",
        c"ackermannize_bv",
        c"simplify",
        c"solve-eqs",
        c"bit-blast",
        // 在转换为 CNF 前化简布尔门，减少冗余逻辑进入 SAT 搜索。
        c"aig",
        c"sat",
    ]
    .into_iter()
    // 全量消除会同时改写位向量 ITE，并显著增加 SAT 搜索开销。
    .filter(move |&name| {
        (fragment.enum_ite || name != c"elim-term-ite") && (fragment.contains_datatype || name != c"dt2bv")
    })
}

/// 在正位置展开同类连接词，保持原顺序并避免重复遍历共享子式。
pub(super) unsafe fn flatten_connective(
    ctx: Z3_context,
    roots: &[Z3_ast],
    connective: DeclKind,
) -> Option<Vec<Z3_ast>> {
    let mut terms = Vec::new();
    visit_flattened_connective(ctx, roots.iter().copied(), connective, &mut ahash::AHashSet::new(), |term| {
        terms.push(term);
        Some(())
    })?;
    Some(terms)
}

pub(super) unsafe fn visit_flattened_connective(
    ctx: Z3_context,
    roots: impl IntoIterator<Item = Z3_ast>,
    connective: DeclKind,
    visited: &mut ahash::AHashSet<Z3_ast>,
    mut visit: impl FnMut(Z3_ast) -> Option<()>,
) -> Option<()> {
    let mut pending = Vec::new();
    for root in roots {
        pending.push(root);
        while let Some(term) = pending.pop() {
            if stopping() {
                return None;
            }
            if !visited.insert(term) {
                continue;
            }
            match rewrite::application(ctx, term) {
                Some((app, kind)) if kind == connective as u32 => {
                    for i in (0..Z3_get_app_num_args(ctx, app)).rev() {
                        if stopping() {
                            return None;
                        }
                        pending.push(Z3_get_app_arg(ctx, app, i));
                    }
                }
                _ => visit(term)?,
            }
        }
    }
    (!stopping()).then_some(())
}

unsafe fn new_sat_lowering_solver(ctx: Z3_context, fragment: &SatLoweringFragment) -> Z3_solver {
    let mut pipeline = Z3_mk_tactic(ctx, c"simplify".as_ptr());
    Z3_tactic_inc_ref(ctx, pipeline);
    for name in sat_lowering_tactic_names(fragment) {
        let mut step = Z3_mk_tactic(ctx, name.as_ptr());
        Z3_tactic_inc_ref(ctx, step);
        if name == c"simplify" {
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"blast_distinct".as_ptr()), true);
            let configured = Z3_tactic_using_params(ctx, step, params);
            Z3_tactic_inc_ref(ctx, configured);
            Z3_params_dec_ref(ctx, params);
            Z3_tactic_dec_ref(ctx, step);
            step = configured;
        } else if name == c"ackermannize_bv" {
            // Z3 将 0 视为跳过 Ackermann 化，单次数组读也需要转换。
            let limit = u32::try_from(fragment.ackermann_pairs.max(1)).expect("数组读配对数超出 Z3 参数的表示范围");
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"div0_ackermann_limit".as_ptr()), limit);
            let configured = Z3_tactic_using_params(ctx, step, params);
            Z3_tactic_inc_ref(ctx, configured);
            Z3_params_dec_ref(ctx, params);
            Z3_tactic_dec_ref(ctx, step);
            step = configured;
        } else if name == c"sat" {
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"probing".as_ptr()), false);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"subsumption".as_ptr()), false);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"scc.tr".as_ptr()), false);
            let configured = Z3_tactic_using_params(ctx, step, params);
            Z3_tactic_inc_ref(ctx, configured);
            Z3_params_dec_ref(ctx, params);
            Z3_tactic_dec_ref(ctx, step);
            step = configured;
        }
        let combined = Z3_tactic_and_then(ctx, pipeline, step);
        Z3_tactic_inc_ref(ctx, combined);
        Z3_tactic_dec_ref(ctx, step);
        Z3_tactic_dec_ref(ctx, pipeline);
        pipeline = combined;
    }
    // tactic 求解器保留整条流水线的模型转换器，get_model 时恢复原始声明的解释。
    let solver = Z3_mk_solver_from_tactic(ctx, pipeline);
    Z3_solver_inc_ref(ctx, solver);
    Z3_tactic_dec_ref(ctx, pipeline);
    solver
}

pub(super) fn floating_type(ty: &smtlib::Ty) -> bool {
    match ty {
        smtlib::Ty::Float(..) | smtlib::Ty::RoundingMode => true,
        smtlib::Ty::Array(index, value) => floating_type(index) || floating_type(value),
        _ => false,
    }
}

/// 完整约束的可重用查询上下文；固化基础为单个合取断言，可撤销后缀按共同前缀逐项pop。
/// 不修改执行solver的scope／缓冲／迹，模型仍通过既有record_check_result管理。
pub(super) struct RegionQuery<'ctx> {
    ctx: &'ctx Context,
    z3_solver: Z3_solver,
    prefix: Vec<Ast<'ctx>>,
    /// 逻辑前缀的前base_len项已合取为基础层，不能逐项pop。
    base_len: usize,
}

impl<'ctx> RegionQuery<'ctx> {
    fn with_base<B: BV>(solver: &Solver<'ctx, B>, base: &[Z3_ast]) -> Result<Self, SmtError> {
        let ctx = solver.ctx;
        let config = SMT_CONFIG.get().unwrap();
        unsafe {
            let z3_solver = new_z3_solver(
                ctx.z3_ctx,
                config.tactic.as_c_str(),
                solver.seed.value().map(|seed| (config.seed_param, seed)),
            );
            let mut query = Self { ctx, z3_solver, prefix: Vec::with_capacity(base.len()), base_len: base.len() };
            if !base.is_empty() {
                let conjunction = witness_shadow::owned_ast(
                    ctx,
                    Z3_mk_and(ctx.z3_ctx, base.len().try_into().expect("基础断言数超出Z3接口"), base.as_ptr()),
                );
                if !rewrite::narrow::assert_all(ctx, z3_solver, &[conjunction.z3_ast]) {
                    return Err(SmtError::ProgramStopped);
                }
            }
            for &ast in base {
                if stopping() {
                    return Err(SmtError::ProgramStopped);
                }
                query.prefix.push(witness_shadow::owned_ast(ctx, ast));
            }
            Ok(query)
        }
    }
}

#[cfg(test)]
impl<'ctx> RegionQuery<'ctx> {
    pub(super) fn empty_for_test(ctx: &'ctx Context) -> Self {
        let z3_solver = unsafe { new_z3_solver(ctx.z3_ctx, Tactic::Qfaufbv.as_c_str(), None) };
        Self { ctx, z3_solver, prefix: Vec::new(), base_len: 0 }
    }
}

impl Drop for RegionQuery<'_> {
    fn drop(&mut self) {
        unsafe { Z3_solver_dec_ref(self.ctx.z3_ctx, self.z3_solver) };
    }
}

pub(super) struct QuerySolver<'ctx> {
    ctx: &'ctx Context,
    pub(super) z3_solver: Z3_solver,
    independent: bool,
    pub(super) complete_on_sat: Vec<Z3_ast>,
}

pub(super) enum FlatQuery<'ctx> {
    VerifiedSat,
    Complete(QuerySolver<'ctx>),
}

pub(super) enum FlatQueryMode {
    Complete,
    AllowSlices,
}

pub(super) struct ObligationGroupSelection<'ctx> {
    pub(super) assumptions: Vec<Ast<'ctx>>,
    pub(super) selectors: Vec<Ast<'ctx>>,
}

const ARM_ERROR_BATCH_SIZE: usize = 64;

pub(crate) struct ArmErrorQueries<'ctx, B> {
    replay: arm_error_replay::ArmErrorReplay<'ctx, B>,
    ctx: &'ctx Context,
    active: Option<QuerySolver<'ctx>>,
    checked: usize,
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 只对可增量回放的叶启动私有 Context。慢查询文件编号继续由单线程按序分配。
    pub(crate) fn arm_error_worker_config(&self) -> Option<impl Fn() -> Config + 'static> {
        if !self.validates_candidates()
            || SMT_CONFIG.get().unwrap().tactic != Tactic::Default
            || dump::dumps_slow_queries()
        {
            return None;
        }
        Some(self.ctx.query_config())
    }

    pub(crate) fn arm_error_queries(&self, count: usize) -> Option<ArmErrorQueries<'ctx, B>> {
        let config = SMT_CONFIG.get().unwrap();
        (count > 1 && self.validates_candidates() && config.tactic == Tactic::Default).then(|| ArmErrorQueries {
            replay: arm_error_replay::ArmErrorReplay::new(self.ctx),
            ctx: self.ctx,
            active: None,
            checked: 0,
        })
    }

    /// 每个选择符只启用自己的冻结公式。只把这个模型逐叶验真后的 Sat 交给发布者。
    pub(crate) fn check_arm_error_disjunction(
        &self,
        replay: &mut ArmErrorReplay<'ctx, B>,
        leaves: &[(Sym, &Checkpoint<B>, SourceLoc)],
    ) -> Option<Vec<Option<SmtResult>>> {
        if leaves.len() < 2
            || !self.validates_candidates()
            || SMT_CONFIG.get().unwrap().tactic != Tactic::Default
            || dump::dumps_slow_queries()
        {
            return None;
        }
        let ctx = self.ctx;
        let z3_solver = unsafe { new_z3_solver(ctx.z3_ctx, Tactic::Default.as_c_str(), None) };
        let query = QuerySolver { ctx, z3_solver, independent: false, complete_on_sat: Vec::new() };
        let mut selectors = Vec::new();
        let mut formulas = Vec::new();
        for &(guard, point, _) in leaves {
            if crate::executor::program_control::stopping() {
                return Some(vec![Some(Error(SmtError::ProgramStopped)); leaves.len()]);
            }
            let verifier = replay.restore(point);
            let (selector, formula) = query.assert_arm_error(verifier, &Exp::Var(guard));
            selectors.push(selector);
            formulas.push(formula);
        }
        let goal = query.selector_disjunction(&selectors);
        let _scope = crate::executor::stats::region_progress::QueryScope::enter("arm_error_batch");
        let info = leaves[0].2;
        let result = match timeout_Z3_solver_check_assumptions(ctx.z3_ctx, z3_solver, &[goal.z3_ast], info) {
            Ok(Z3_L_FALSE) => vec![Some(Unsat); leaves.len()],
            Ok(Z3_L_TRUE) => witness_shadow::verify_query_formulas(ctx, z3_solver, &formulas)
                .into_iter()
                .map(|verified| verified.then_some(Sat))
                .collect(),
            _ => vec![None; leaves.len()],
        };
        if crate::executor::program_control::interrupted() {
            Some(vec![Some(Error(SmtError::ProgramStopped)); leaves.len()])
        } else {
            Some(result)
        }
    }
}

impl<B: BV> ArmErrorQueries<'_, B> {
    pub(super) fn check(&mut self, point: &Checkpoint<B>, target: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        let verifier = self.replay.restore(point);
        let active = self.active.get_or_insert_with(|| {
            let ctx = self.ctx;
            let z3_solver = unsafe { new_z3_solver(ctx.z3_ctx, Tactic::Default.as_c_str(), None) };
            QuerySolver { ctx, z3_solver, independent: false, complete_on_sat: Vec::new() }
        });
        let result = active.check_arm_error(verifier, target, info);
        self.checked += 1;
        if self.checked == ARM_ERROR_BATCH_SIZE {
            self.active = None;
            self.checked = 0;
        }
        result
    }
}

pub(super) struct ResourceBudget {
    limit: u32,
    before: u64,
}

impl<'ctx> QuerySolver<'ctx> {
    unsafe fn with_assertions(ctx: &'ctx Context, z3_solver: Z3_solver, assertions: &[Z3_ast]) -> Self {
        let query = Self { ctx, z3_solver, independent: true, complete_on_sat: Vec::new() };
        rewrite::narrow::assert_all(ctx, z3_solver, assertions);
        query
    }

    pub(super) fn record_result<B: BV>(&self, solver: &mut Solver<B>, result: &SmtResult) -> Result<(), SmtError> {
        solver.record_check_result_with(result, self.z3_solver, |model| unsafe {
            complete_model_asts(self.ctx, model, &self.complete_on_sat)
        })
    }

    pub(super) fn set_timeout_ms(&self, milliseconds: u32) {
        assert!(self.independent, "局部预算只能设置在独立求解器上");
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"timeout".as_ptr()), milliseconds);
            Z3_solver_set_params(ctx, self.z3_solver, params);
            Z3_params_dec_ref(ctx, params);
        }
    }

    pub(super) fn resource_budget(&self) -> Option<ResourceBudget> {
        let limit = self.ctx.config.rlimit?;
        let before = unsafe { proof_profile::resource_count(self.ctx, self.z3_solver).unwrap_or(0) };
        Some(ResourceBudget { limit, before })
    }

    pub(super) fn failure(&self, info: SourceLoc, elapsed: Duration, budget: Option<ResourceBudget>) -> SmtError {
        if crate::executor::program_control::checks_enabled() && crate::executor::program_control::reason().is_some() {
            return SmtError::ProgramStopped;
        }
        let reason = z3_reason_unknown(self.ctx, self.z3_solver);
        // 策略型查询耗尽 rlimit 时也可能只返回 canceled。只有计数触及限额才归到资源耗尽。
        let rlimit_exhausted = matches!(reason.trim(), "canceled" | "sat.canceled")
            && budget.is_some_and(|budget| unsafe {
                proof_profile::resource_count(self.ctx, self.z3_solver)
                    .is_some_and(|after| after.saturating_sub(budget.before) >= u64::from(budget.limit))
            });
        z3_query_error(info, elapsed, self.ctx.config.native_timeout, reason, rlimit_exhausted)
    }

    /// 公式持有重放当时的 AST，后续恢复其它叶的常量绑定不影响此项。
    fn assert_arm_error<B: BV>(&self, verifier: &Solver<B>, target: &Exp<Sym>) -> (Ast<'_>, Ast<'_>) {
        let ctx = self.ctx;
        let goal = verifier.translate_exp(target);
        unsafe {
            let mut terms: Vec<_> = verifier.replay_assertions.as_ref().unwrap().iter().map(|a| a.z3_ast).collect();
            terms.push(goal.z3_ast);
            let formula =
                witness_shadow::owned_ast(ctx, Z3_mk_and(ctx.z3_ctx, terms.len().try_into().unwrap(), terms.as_ptr()));
            (self.assert_selector(&formula, c"isla_arm_error"), formula)
        }
    }

    /// 选择子为新鲜常量，只在本次检查的假设中启用其公式。
    fn assert_selector(&self, formula: &Ast<'ctx>, name: &CStr) -> Ast<'ctx> {
        let ctx = self.ctx;
        unsafe {
            let flag = Z3_mk_fresh_const(ctx.z3_ctx, name.as_ptr(), Z3_mk_bool_sort(ctx.z3_ctx));
            let selector = witness_shadow::owned_ast(ctx, flag);
            let implication = witness_shadow::owned_ast(ctx, Z3_mk_implies(ctx.z3_ctx, flag, formula.z3_ast));
            rewrite::narrow::assert_all(ctx, self.z3_solver, &[implication.z3_ast]);
            selector
        }
    }

    fn selector_disjunction(&self, selectors: &[Ast<'_>]) -> Ast<'ctx> {
        let ctx = self.ctx;
        let terms: Vec<_> = selectors.iter().map(|selector| selector.z3_ast).collect();
        unsafe { witness_shadow::owned_ast(ctx, Z3_mk_or(ctx.z3_ctx, terms.len().try_into().unwrap(), terms.as_ptr())) }
    }

    /// 一次性选择子固定为假后，其蕴含式恒真。
    /// 添加断言会清除策略求解器的原生失败原因，调用前须先读取未决结果的诊断。
    pub(super) fn deactivate_selectors(&self, selectors: &[Ast<'ctx>]) {
        let ctx = self.ctx.z3_ctx;
        for selector in selectors {
            unsafe {
                Z3_solver_assert(ctx, self.z3_solver, Z3_mk_not(ctx, selector.z3_ast));
            }
        }
    }

    /// 每项通过独立的选择子单向启用。组内公共前提与选择子的析取共同作为假设。
    pub(super) fn select_obligation_group(&self, target: &Ast<'ctx>) -> ObligationGroupSelection<'ctx> {
        let (prefix, alternatives) = if target.rewrite_kind(DeclKind::AND) {
            let [prefix, alternatives]: [Ast; 2] = target.rewrite_args().try_into().ok().unwrap();
            (Some(prefix), alternatives)
        } else {
            (None, target.clone())
        };
        let selectors: Vec<_> = alternatives
            .rewrite_args()
            .iter()
            .map(|formula| self.assert_selector(formula, c"isla_exit_obligation"))
            .collect();
        let selected = self.selector_disjunction(&selectors);
        #[cfg(test)]
        TEST_OBLIGATION_SELECTORS.with_borrow_mut(|groups| groups.push(selected.rewrite_args().len()));
        let assumptions = prefix.into_iter().chain(std::iter::once(selected)).collect();
        ObligationGroupSelection { assumptions, selectors }
    }

    fn check_arm_error<B: BV>(&self, verifier: &Solver<B>, target: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        let native = self.z3_solver;
        let ctx = self.ctx;
        let _scope = crate::executor::stats::region_progress::QueryScope::fallback("arm_error");
        let (selector, _formula) = self.assert_arm_error(verifier, target);
        let slow = verifier.slow_query_begin(native);
        let resource_budget = self.resource_budget();
        let started = Instant::now();
        let z3_result = match timeout_Z3_solver_check_assumptions(ctx.z3_ctx, native, &[selector.z3_ast], info) {
            Ok(result) => result,
            Err(Z3TimeoutError::Interrupted(limit)) => {
                let dump = timeout_dump_from_checkpoint(
                    verifier.checkpoint_snapshot(),
                    SmtDumpRequest::CheckSatWith(target.clone()),
                );
                return Error(z3_timeout_error(SmtOperation::CheckSatAssuming, info, started.elapsed(), limit, dump));
            }
        };
        let elapsed = started.elapsed();
        let result = match z3_result {
            Z3_L_TRUE => Sat,
            Z3_L_FALSE => Unsat,
            Z3_L_UNDEF => Error(self.failure(info, elapsed, resource_budget)),
            _ => panic!("Z3 返回无效的求解结果：{z3_result}"),
        };
        if result != Sat && result != Error(SmtError::ProgramStopped) {
            self.deactivate_selectors(std::slice::from_ref(&selector));
        }
        verifier.slow_query_finish(slow, native, Some(target), info, z3_result);
        result
    }
}

#[cfg(test)]
impl<B> ArmErrorQueries<'_, B> {
    pub(crate) fn used_for_last_check(&self) -> bool {
        self.active.as_ref().is_some_and(|batch| z3_timeout::last_solver_query().0 == batch.z3_solver as usize)
    }

    pub(crate) fn batch_released(&self) -> bool {
        self.active.is_none()
    }
}

impl QuerySolver<'_> {
    pub(super) fn assumptions<'a>(&self, conditions: &'a [Z3_ast]) -> &'a [Z3_ast] {
        if self.independent {
            &[]
        } else {
            conditions
        }
    }
}

impl Drop for QuerySolver<'_> {
    fn drop(&mut self) {
        unsafe { Z3_solver_dec_ref(self.ctx.z3_ctx, self.z3_solver) };
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 为大前缀首查准备无作用域求解器。只有通过原式核验的试片可以交付 Sat。
    pub(super) fn flat_query(
        &mut self,
        assumptions: &[Z3_ast],
        path_len: usize,
        derived: &[Ast<'ctx>],
        original_target: Option<&Ast<'ctx>>,
        info: SourceLoc,
        mode: FlatQueryMode,
    ) -> Result<Option<FlatQuery<'ctx>>, SmtError> {
        const MIN_DAG_NODES: usize = 2000;
        const MIN_DISJUNCTS: usize = 8;
        const SLICE_ATTEMPTS: usize = 4;
        const SLICE_TIMEOUT_MS: u32 = 250;
        const SLICE_TOTAL_BUDGET: Duration = Duration::from_millis(500);

        let config = SMT_CONFIG.get().unwrap();
        if config.tactic != Tactic::Default
            || self.incremental_checks
            || self.ctx.config.proof
            || self.ctx.config.unsat_core
        {
            return Ok(None);
        }
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let (mut complete, _) = self.region_query_complete(assumptions, None);
        complete.extend(derived.iter().map(|ast| ast.z3_ast));
        let ctx = self.ctx.z3_ctx;
        let Some(fragment) = (unsafe { sat_lowering_fragment(self.ctx, &complete, true) })? else {
            return Ok(None);
        };
        if fragment.nodes < MIN_DAG_NODES {
            return Ok(None);
        }
        {
            // Z3 的 tactic 求解器还会读取当前全局不可满足核配置。
            let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
            if unsafe { z3_global_bool(c"unsat_core") } {
                return Ok(None);
            }
        }
        if crate::executor::stats::region_progress::needs_footprint() {
            self.profile_query_footprint(assumptions, path_len);
        }

        // 显式查询预算优先，仍可对完整公式使用无作用域检查。
        if matches!(mode, FlatQueryMode::AllowSlices)
            && self.ctx.config.rlimit.is_none()
            && self.ctx.config.native_timeout.is_none()
            && configured_smt_operation_timeout().is_none()
        {
            let slice = {
                let _setup = WorkTimer::start(WorkKind::QuerySetup);
                let mut conjuncts =
                    unsafe { flatten_connective(ctx, &complete, DeclKind::AND) }.ok_or(SmtError::ProgramStopped)?;
                let mut largest = Vec::new();
                let mut selected = 0;
                for (index, &term) in conjuncts.iter().enumerate() {
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    if unsafe { rewrite::application(ctx, term) }.is_some_and(|(_, kind)| kind == DeclKind::OR as u32) {
                        let disjuncts = unsafe { flatten_connective(ctx, &[term], DeclKind::OR) }
                            .ok_or(SmtError::ProgramStopped)?;
                        if disjuncts.len() > largest.len() {
                            selected = index;
                            largest = disjuncts;
                        }
                    }
                }
                if largest.len() >= MIN_DISJUNCTS {
                    conjuncts.remove(selected);
                    largest.retain(|&term| unsafe { Z3_get_bool_value(ctx, term) } != Z3_L_FALSE);
                    largest.sort_by_cached_key(|&term| unsafe { self.bounded_ast_nodes(vec![term], usize::MAX).0 });
                    Some((conjuncts, largest))
                } else {
                    None
                }
            };
            if let Some((conjuncts, arms)) = slice {
                let global_timeout_ms = {
                    let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
                    let mut value = ptr::null();
                    let milliseconds = unsafe {
                        assert!(Z3_global_param_get(c"timeout".as_ptr(), &mut value), "Z3 缺少全局 timeout 参数");
                        CStr::from_ptr(value).to_str().unwrap().parse::<u32>().expect("Z3 全局 timeout 必须是毫秒数")
                    };
                    // Z3 用 0 或 u32::MAX 表示无限时。
                    if milliseconds == 0 {
                        u32::MAX
                    } else {
                        milliseconds
                    }
                };
                let started = Instant::now();
                for arm in arms.into_iter().take(SLICE_ATTEMPTS) {
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    let remaining = SLICE_TOTAL_BUDGET.saturating_sub(started.elapsed()).as_millis();
                    if remaining == 0 {
                        break;
                    }
                    let mut query = {
                        let _setup = WorkTimer::start(WorkKind::QuerySetup);
                        unsafe {
                            let solver = new_sat_lowering_solver(ctx, &fragment);
                            set_z3_solver_seed(ctx, solver, self.seed.value().map(|seed| (config.seed_param, seed)));
                            rewrite::narrow::assert_all(self.ctx, solver, &[arm]);
                            QuerySolver::with_assertions(self.ctx, solver, &conjuncts)
                        }
                    };
                    query.set_timeout_ms(remaining.min(u128::from(global_timeout_ms.min(SLICE_TIMEOUT_MS))) as u32);
                    let result = timeout_Z3_solver_check(ctx, query.z3_solver, &[], info);
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    if result.ok() == Some(Z3_L_TRUE) {
                        let verified = witness_shadow::verify_complete_query(
                            self.ctx,
                            query.z3_solver,
                            &complete,
                            original_target,
                        );
                        if stopping() {
                            return Err(SmtError::ProgramStopped);
                        }
                        if verified {
                            query.complete_on_sat = fragment.array_indices;
                            query.record_result(self, &Sat)?;
                            return Ok(Some(FlatQuery::VerifiedSat));
                        }
                    }
                }
            }
        }
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        let solver = {
            let _setup = WorkTimer::start(WorkKind::QuerySetup);
            unsafe {
                let z3_solver = new_sat_lowering_solver(ctx, &fragment);
                set_z3_solver_seed(ctx, z3_solver, self.seed.value().map(|seed| (config.seed_param, seed)));
                let mut query = QuerySolver::with_assertions(self.ctx, z3_solver, &complete);
                query.complete_on_sat = fragment.array_indices;
                query
            }
        };
        Ok(Some(FlatQuery::Complete(solver)))
    }

    pub(super) fn query_solver(
        &mut self,
        assumptions: &[Z3_ast],
        path_len: usize,
        snapshot_requested: bool,
    ) -> Result<QuerySolver<'ctx>, SmtError> {
        if stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if crate::executor::stats::region_progress::needs_footprint() {
            self.profile_query_footprint(assumptions, path_len);
        }
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        let config = SMT_CONFIG.get().expect("查询前必须初始化SMT");
        // 实验性的原生快照边界：同一完整公式在首次check前批量装入，不预先push。
        // 只改变求解调用形态；结果及模型仍须满足全部已发布/缓冲/活动臂前提。
        let native_snapshot = snapshot_requested && crate::config::RegionOptions::current().native_snapshot;
        if config.tactic == Tactic::Default
            && !native_snapshot
            && !self.incremental_checks
            && self.transaction_depth() > 0
            && (snapshot_requested
                || self.floating_point_seen.get()
                || large_query_dag(self.ctx.z3_ctx, assumptions[..path_len].iter().copied()))
        {
            // 路径前提先进入基础层，Z3 可以在首次 push 前化简完整前缀。仅活动臂
            // 和目标随查询撤销；基础层变化时释放上次位爆破的搜索状态。
            unsafe {
                let (complete, stable_len) = self.region_query_complete(assumptions, Some(path_len));
                let mut common = self.region_query.as_ref().map_or(0, |query| {
                    query.prefix.iter().zip(&complete).take_while(|(old, new)| old.z3_ast == **new).count()
                });
                if self.region_query.as_ref().is_none_or(|query| query.base_len != stable_len || common < stable_len) {
                    self.region_query = Some(RegionQuery::with_base(self, &complete[..stable_len])?);
                    common = stable_len;
                }
                let reusable = self.region_query.as_mut().unwrap();
                let remove = reusable.prefix.len() - common;
                if remove > 0 {
                    Z3_solver_pop(
                        self.ctx.z3_ctx,
                        reusable.z3_solver,
                        remove.try_into().expect("查询断言层数超出Z3接口"),
                    );
                }
                reusable.prefix.truncate(common);
                let mut domains = DivisorDomains::default();
                for &original in &complete[common..] {
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    let lowered = rewrite::narrow::lower_in_batch(self.ctx, original, &mut domains, |scanned| {
                        reusable.prefix[scanned..].iter().map(|ast| ast.z3_ast)
                    });
                    if stopping() {
                        return Err(SmtError::ProgramStopped);
                    }
                    Z3_solver_push(self.ctx.z3_ctx, reusable.z3_solver);
                    Z3_solver_assert(
                        self.ctx.z3_ctx,
                        reusable.z3_solver,
                        lowered.as_ref().map_or(original, |ast| ast.z3_ast),
                    );
                    reusable.prefix.push(witness_shadow::owned_ast(self.ctx, original));
                }
                Z3_solver_inc_ref(self.ctx.z3_ctx, reusable.z3_solver);
                // 全部假设已逐项断言；外层不再以assumptions重复提交。
                return Ok(QuerySolver {
                    ctx: self.ctx,
                    z3_solver: reusable.z3_solver,
                    independent: true,
                    complete_on_sat: Vec::new(),
                });
            }
        }

        // 普通BV深路径保留增量学习。数值范围和复杂布尔证明是反例或可行性查询，真实公式显示
        // 首次普通check显著快于增量假设；仍复制全部前提，不弱化证明。
        let independent = config.tactic == Tactic::Default
            && (snapshot_requested || self.floating_point_seen.get())
            && !self.incremental_checks;
        if independent {
            Ok(self.copy_query(assumptions))
        } else {
            unsafe { Z3_solver_inc_ref(self.ctx.z3_ctx, self.z3_solver) };
            Ok(QuerySolver { ctx: self.ctx, z3_solver: self.z3_solver, independent, complete_on_sat: Vec::new() })
        }
    }

    pub(super) fn query_from_assertions(&self, assertions: &[Z3_ast]) -> QuerySolver<'ctx> {
        self.query_from_assertions_in(self.ctx, assertions)
    }

    pub(super) fn query_from_assertions_in<'query>(
        &self,
        ctx: &'query Context,
        assertions: &[Z3_ast],
    ) -> QuerySolver<'query> {
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        self.build_query_from_assertions(ctx, assertions)
    }

    fn build_query_from_assertions<'query>(&self, ctx: &'query Context, assertions: &[Z3_ast]) -> QuerySolver<'query> {
        let config = SMT_CONFIG.get().expect("查询前必须初始化SMT");
        unsafe {
            let z3_solver = new_z3_solver(
                ctx.z3_ctx,
                config.tactic.as_c_str(),
                self.seed.value().map(|seed| (config.seed_param, seed)),
            );
            QuerySolver::with_assertions(ctx, z3_solver, assertions)
        }
    }

    pub(super) fn sat_lowering_query(
        &self,
        target: Option<&Ast>,
        assumptions: &[Z3_ast],
    ) -> Result<Option<QuerySolver<'ctx>>, SmtError> {
        let config = SMT_CONFIG.get().unwrap();
        let ctx = self.ctx.z3_ctx;
        if config.tactic != Tactic::Default
            || self.incremental_checks
            || self.ctx.config.proof
            || self.ctx.config.unsat_core
            || target.is_some_and(|ast| !large_query_dag(ctx, [ast.z3_ast]))
        {
            return Ok(None);
        }
        {
            // Z3 的 tactic 求解器还会读取当前全局不可满足核配置。
            let _lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
            if unsafe { z3_global_bool(c"unsat_core") } {
                return Ok(None);
            }
        }
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        self.with_witness_terms(assumptions, |assertions| unsafe {
            // 无额外目标的完整检查，按全部断言的共享 DAG 判断规模。
            if target.is_none() && !large_query_dag(ctx, assertions.iter().copied()) {
                return Ok(None);
            }
            let Some(fragment) = sat_lowering_fragment(self.ctx, assertions, true)? else {
                return Ok(None);
            };
            let z3_solver = new_sat_lowering_solver(ctx, &fragment);
            set_z3_solver_seed(ctx, z3_solver, self.seed.value().map(|seed| (config.seed_param, seed)));
            let mut query = QuerySolver::with_assertions(self.ctx, z3_solver, assertions);
            query.complete_on_sat = fragment.array_indices;
            Ok(Some(query))
        })
    }

    /// 同 Context、同配置和种子，复制完整逻辑式。
    pub(super) fn independent_query(&self, assumptions: &[Z3_ast]) -> QuerySolver<'ctx> {
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        self.copy_query(assumptions)
    }

    fn copy_query(&self, assumptions: &[Z3_ast]) -> QuerySolver<'ctx> {
        self.with_witness_terms(assumptions, |assertions| self.build_query_from_assertions(self.ctx, assertions))
    }

    /// 每条回边之间只采第一条真实查询；复用已经翻译的断言，不额外translate或check。
    pub(super) fn profile_query_footprint(&self, assumptions: &[Z3_ast], path_len: usize) {
        let timer = WorkTimer::start(WorkKind::Profiling);
        let buffered = self.buffered_assertion_len(path_len);
        let mut expression_nodes = 0;
        let mut expression_bytes = 0;
        for event in self.transaction_events.iter().map(Arc::as_ref) {
            if let Event::Smt(Def::Assert(exp), ..) = event {
                let (nodes, heap) = crate::executor::stats::memory_stats::exp_stats(exp);
                expression_nodes += nodes;
                expression_bytes += std::mem::size_of_val(exp) + heap;
            }
        }
        assert!(assumptions.len() >= buffered, "查询必须包含全部缓冲断言");
        let mut context: Vec<_> = self.native_assertion_asts().collect();
        let active = context.len();
        context.extend_from_slice(&assumptions[..buffered]);
        unsafe {
            let (context_nodes, context_truncated) = self.profile_ast_nodes(context);
            let (goal_nodes, goal_truncated) = self.profile_ast_nodes(assumptions[buffered..].to_vec());
            crate::executor::stats::region_progress::footprint(serde_json::json!({
                "active_assertions":active,"buffered_assertions":buffered,
                "buffered_expression_nodes":expression_nodes,"buffered_expression_bytes":expression_bytes,
                "context_ast_dag_nodes":context_nodes,"context_ast_truncated":context_truncated,
                "goal_ast_dag_nodes":goal_nodes,"goal_ast_truncated":goal_truncated,
                "note":"每轮第一条真实查询之前；bytes为Rust表达式载荷，nodes分别为原始树/展开DAG；不等于Z3/RSS字节"}));
        }
        drop(timer);
    }

    pub(super) unsafe fn profile_ast_nodes(&self, pending: Vec<Z3_ast>) -> (usize, bool) {
        self.bounded_ast_nodes(pending, 100_000)
    }

    pub(super) unsafe fn bounded_ast_nodes(&self, mut pending: Vec<Z3_ast>, limit: usize) -> (usize, bool) {
        let mut seen = HashSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node as usize) {
                continue;
            }
            if seen.len() >= limit {
                return (seen.len(), true);
            }
            match Z3_get_ast_kind(self.ctx.z3_ctx, node) {
                AstKind::App => {
                    let app = Z3_to_app(self.ctx.z3_ctx, node);
                    for i in 0..Z3_get_app_num_args(self.ctx.z3_ctx, app) {
                        pending.push(Z3_get_app_arg(self.ctx.z3_ctx, app, i));
                    }
                }
                AstKind::Quantifier => pending.push(Z3_get_quantifier_body(self.ctx.z3_ctx, node)),
                _ => (),
            }
        }
        (seen.len(), false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::ir::Name;

    #[test]
    fn sat_lowering_removes_complementary_guards_before_cnf() {
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        let info = SourceLoc::unknown();
        unsafe {
            let sort = Z3_mk_bool_sort(z3);
            let assertions: Vec<_> = (0..24)
                .map(|_| {
                    let guard = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"guard".as_ptr(), sort));
                    let value = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"value".as_ptr(), sort));
                    guard.mk_and(&value).mk_or(&guard.mk_not().mk_and(&value))
                })
                .collect();
            let roots: Vec<_> = assertions.iter().map(|term| term.z3_ast).collect();
            let fragment = sat_lowering_fragment(&ctx, &roots, true).unwrap().unwrap();
            let query = QuerySolver::with_assertions(&ctx, new_sat_lowering_solver(z3, &fragment), &roots);
            assert!(matches!(timeout_Z3_solver_check(z3, query.z3_solver, &[], info), Ok(Z3_L_TRUE)));
            assert!(witness_shadow::verify_query_formulas(&ctx, query.z3_solver, &assertions).into_iter().all(|v| v));

            let stats = Z3_solver_get_statistics(z3, query.z3_solver);
            Z3_stats_inc_ref(z3, stats);
            let variables = (0..Z3_stats_size(z3, stats))
                .find(|&index| CStr::from_ptr(Z3_stats_get_key(z3, stats, index)) == c"sat mk var")
                .map(|index| Z3_stats_get_uint_value(z3, stats, index));
            Z3_stats_dec_ref(z3, stats);
            let variables = variables.expect("Z3 缺少 SAT 变量统计") as usize;
            assert!(variables <= roots.len() + 1, "互补守卫不应占用 SAT 变量：{variables}");
        }
    }

    fn native_assertions(ctx: &Context, solver: Z3_solver) -> Vec<Ast<'_>> {
        let z3 = ctx.z3_ctx;
        unsafe {
            let assertions = Z3_solver_get_assertions(z3, solver);
            Z3_ast_vector_inc_ref(z3, assertions);
            let terms = (0..Z3_ast_vector_size(z3, assertions))
                .map(|index| witness_shadow::owned_ast(ctx, Z3_ast_vector_get(z3, assertions, index)))
                .collect();
            Z3_ast_vector_dec_ref(z3, assertions);
            terms
        }
    }

    #[test]
    fn obligation_groups_deactivate_each_old_selector_and_preserve_the_sat_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (first_result, conflict) in [(None, true), (Some(Z3_L_UNDEF), false)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let native = solver.z3_solver;
            let [left, right, guard, violation] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
            let choices = Exp::Or(Box::new(Exp::Var(left)), Box::new(Exp::Var(right)));
            solver.assert(if conflict { Exp::Not(Box::new(choices.clone())) } else { Exp::Var(left) });
            let first = Exp::And(Box::new(Exp::Var(guard)), Box::new(choices));
            let target = solver.translate_exp(&first);
            let result = test_queries::with_results([first_result], || {
                solver.check_sat_with_target(&first, info, QueryPurpose::ExitObligationGroup, Some(target))
            });
            assert_eq!(z3_timeout::last_solver_query(), (native as usize, 2));
            if conflict {
                assert_eq!(result, Unsat);
            } else {
                assert!(result.is_unknown(), "{result:?}");
            }

            let assertions = native_assertions(&ctx, native);
            assert_eq!(assertions.len(), 5);
            let inactive: Vec<_> = assertions[1..3]
                .iter()
                .map(|implies| {
                    assert!(implies.rewrite_kind(DeclKind::IMPLIES));
                    implies.rewrite_args()[0].mk_not()
                })
                .collect();
            assert_eq!(assertions[3].z3_ast, inactive[0].z3_ast);
            assert_eq!(assertions[4].z3_ast, inactive[1].z3_ast);

            let choices = Exp::Or(Box::new(Exp::Var(violation)), Box::new(Exp::Not(Box::new(Exp::Var(guard)))));
            let second = Exp::And(Box::new(Exp::Var(guard)), Box::new(choices));
            let target = solver.translate_exp(&second);
            assert_eq!(
                solver.check_sat_with_target(&second, info, QueryPurpose::ExitObligationGroup, Some(target.clone())),
                Sat
            );
            assert_eq!(z3_timeout::last_solver_query(), (native as usize, 2));
            assert_eq!(native_assertions(&ctx, native).len(), 7);
            assert_eq!(solver.cached_bool_value(&second).unwrap(), Some(true));
            assert_eq!(
                witness_shadow::verify_query_formulas(
                    &ctx,
                    native,
                    &[target, inactive[0].clone(), inactive[1].clone()]
                ),
                [true, true, true]
            );
        }
    }

    #[test]
    fn arm_error_deactivates_the_unsat_selector_and_preserves_the_next_sat_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut source = Solver::<B64>::new(&ctx);
        let guard = Exp::Var(source.declare_const(Ty::Bool, info));
        let dead = Exp::Not(Box::new(guard.clone()));
        source.assert(guard.clone());
        let mut replay = ArmErrorReplay::new(&ctx);
        let point = source.checkpoint_snapshot();
        let verifier = replay.restore(&point);
        let query = source.query_from_assertions(&[]);
        let native = query.z3_solver;
        assert_eq!(query.check_arm_error(verifier, &dead, info), Unsat);
        assert_eq!(z3_timeout::last_solver_query(), (native as usize, 1));
        let assertions = native_assertions(&ctx, native);
        assert_eq!(assertions.len(), 2);
        assert!(assertions[0].rewrite_kind(DeclKind::IMPLIES));
        let inactive = assertions[0].rewrite_args()[0].mk_not();
        assert_eq!(assertions[1].z3_ast, inactive.z3_ast);

        assert_eq!(query.check_arm_error(verifier, &guard, info), Sat);
        assert_eq!(z3_timeout::last_solver_query(), (native as usize, 1));
        assert_eq!(native_assertions(&ctx, native).len(), 3);
        let guard = verifier.translate_exp(&guard);
        assert_eq!(witness_shadow::verify_query_formulas(&ctx, native, &[guard, inactive]), [true, true]);
    }

    fn selector_query(ctx: &Context, exit_group: bool) -> (SmtResult, Vec<Ast<'_>>) {
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(ctx);
        let left = Exp::Var(solver.declare_const(Ty::Bool, info));
        let right = Exp::Var(solver.declare_const(Ty::Bool, info));
        let goal = Exp::Or(Box::new(left), Box::new(right));
        let query = solver.query_from_assertions(&[]);
        let (native, result) = if exit_group {
            let target = solver.translate_exp(&goal);
            let result = solver.check_sat_with_target(&goal, info, QueryPurpose::ExitObligationGroup, Some(target));
            (solver.z3_solver, result)
        } else {
            let mut replay = ArmErrorReplay::new(ctx);
            let point = solver.checkpoint_snapshot();
            (query.z3_solver, query.check_arm_error(replay.restore(&point), &goal, info))
        };
        assert_eq!(z3_timeout::last_solver_query(), (native as usize, 1));
        (result, native_assertions(ctx, native))
    }

    #[test]
    fn selector_queries_keep_the_native_resource_limit_reason() {
        configure_tastic(Tactic::Qfaufbv);
        for (exit_group, selectors, purpose) in [(true, 2, "exit_obligations"), (false, 1, "arm_error")] {
            let mut config = Config::new();
            config.set_param_value("rlimit", "1");
            let ctx = Context::new(config);
            let (result, assertions) = selector_query(&ctx, exit_group);
            let Error(SmtError::Z3ResourceExhausted(failure)) = result else {
                panic!("{purpose} 应报告 Z3 资源耗尽：{result:?}");
            };
            assert_eq!(failure.reason, "max. resource limit exceeded", "{purpose}");
            assert_eq!(failure.purpose, purpose);
            assert_eq!(assertions.len(), 2 * selectors);
            let (implications, inactive) = assertions.split_at(selectors);
            for (implies, inactive) in implications.iter().zip(inactive) {
                assert!(implies.rewrite_kind(DeclKind::IMPLIES));
                assert_eq!(inactive.z3_ast, implies.rewrite_args()[0].mk_not().z3_ast);
            }
        }
    }

    #[test]
    fn lowering_fragment_stops_during_the_shared_dag_scan() {
        let ctx = Context::new(Config::new());
        let formula = Ast::mk_bool(&ctx, true).mk_and(&Ast::mk_bool(&ctx, false));
        program_control::stop_after_checks(1, || {
            let result = unsafe { sat_lowering_fragment(&ctx, &[formula.z3_ast], true) };
            assert!(matches!(result, Err(SmtError::ProgramStopped)));
        });
    }

    unsafe fn check_sat_lowering(ctx: &Context, fragment: &SatLoweringFragment, assertion: Z3_ast) -> Z3_lbool {
        let solver = new_sat_lowering_solver(ctx.z3_ctx, fragment);
        assert!(rewrite::narrow::assert_all(ctx, solver, &[assertion]));
        let result = Z3_solver_check(ctx.z3_ctx, solver);
        Z3_solver_dec_ref(ctx.z3_ctx, solver);
        result
    }

    #[test]
    fn sat_lowering_skips_dt2bv_without_datatypes() {
        let ctx = Context::new(Config::new());
        let formula = Ast::mk_bool(&ctx, true).mk_and(&Ast::mk_bool(&ctx, false));
        let fragment = unsafe { sat_lowering_fragment(&ctx, &[formula.z3_ast], true) }
            .unwrap()
            .expect("布尔公式应满足 SAT 降低的准入条件");
        assert!(!fragment.contains_datatype);
        assert!(!sat_lowering_tactic_names(&fragment).any(|name| name == c"dt2bv"), "不含数据类型的公式不得进入 dt2bv");
        assert_eq!(unsafe { check_sat_lowering(&ctx, &fragment, formula.z3_ast) }, Z3_L_FALSE);
    }

    #[test]
    fn sat_lowering_keeps_dt2bv_for_finite_datatypes() {
        if !default_tactic_child("smt::query::tests::sat_lowering_keeps_dt2bv_for_finite_datatypes") {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let enum_id = solver.get_enum(Name::from_u32(702), 2);
        let choice = solver.declare_const(Ty::Enum(enum_id), info);
        let formula = solver.translate_exp(&Exp::Eq(
            Box::new(Exp::Var(choice)),
            Box::new(Exp::Enum(EnumMember { enum_id, member: 1 })),
        ));
        let fragment = unsafe { sat_lowering_fragment(&ctx, &[formula.z3_ast], true) }
            .unwrap()
            .expect("有限枚举公式应满足 SAT 降低的准入条件");
        assert!(fragment.contains_datatype);
        assert!(sat_lowering_tactic_names(&fragment).any(|name| name == c"dt2bv"));
        assert_eq!(unsafe { check_sat_lowering(&ctx, &fragment, formula.z3_ast) }, Z3_L_TRUE);
    }

    #[test]
    fn sat_lowering_uses_independent_contexts_concurrently() {
        use std::sync::{Arc, Barrier};

        if !default_tactic_child("smt::query::tests::sat_lowering_uses_independent_contexts_concurrently") {
            return;
        }
        configure_tastic(Tactic::Default);
        let workers = 8;
        let start = Arc::new(Barrier::new(workers + 1));
        std::thread::scope(|scope| {
            for worker in 0..workers {
                let start = Arc::clone(&start);
                scope.spawn(move || {
                    start.wait();
                    for iteration in 0..16 {
                        let ctx = Context::new(Config::new());
                        let info = SourceLoc::unknown();
                        let mut solver = Solver::<B64>::new(&ctx);
                        let formula = if worker % 2 == 0 {
                            let value = solver.declare_bitvector(32, info);
                            solver.translate_exp(&Exp::Eq(
                                Box::new(Exp::Var(value)),
                                Box::new(smtlib::bits64(iteration, 32)),
                            ))
                        } else {
                            let enum_id = solver.get_enum(Name::from_u32(800 + worker as u32), 2);
                            let choice = solver.declare_const(Ty::Enum(enum_id), info);
                            solver.translate_exp(&Exp::Eq(
                                Box::new(Exp::Var(choice)),
                                Box::new(Exp::Enum(EnumMember { enum_id, member: iteration as usize % 2 })),
                            ))
                        };
                        let fragment = unsafe { sat_lowering_fragment(&ctx, &[formula.z3_ast], true) }
                            .unwrap()
                            .expect("并发回归公式应满足 SAT 降低的准入条件");
                        assert_eq!(fragment.contains_datatype, worker % 2 != 0);
                        assert_eq!(sat_lowering_tactic_names(&fragment).any(|name| name == c"dt2bv"), worker % 2 != 0);
                        assert_eq!(unsafe { check_sat_lowering(&ctx, &fragment, formula.z3_ast) }, Z3_L_TRUE);
                    }
                });
            }
            start.wait();
        });
    }

    #[test]
    fn array_index_completion_stops_between_model_evaluations() {
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        unsafe {
            let sort = Z3_mk_bv_sort(z3, 8);
            let first = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"first_index".as_ptr(), sort));
            let second = witness_shadow::owned_ast(&ctx, Z3_mk_fresh_const(z3, c"second_index".as_ptr(), sort));
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            let result = program_control::stop_after_checks(3, || {
                complete_model_asts(&ctx, model, &[first.z3_ast, second.z3_ast])
            });
            let count = Z3_model_get_num_consts(z3, model);
            Z3_model_dec_ref(z3, model);
            assert_eq!(result, Err(SmtError::ProgramStopped));
            assert_eq!(count, 1);
        }
    }

    #[test]
    fn selector_queries_leave_assertions_unchanged_after_program_stop() {
        use crate::executor::program_control::{CheckScope, ProgramControl};

        if !default_tactic_child("smt::query::tests::selector_queries_leave_assertions_unchanged_after_program_stop") {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        for (exit_group, selectors) in [(true, 2), (false, 1)] {
            let _control = ProgramControl::install();
            let _checks = CheckScope::enter(true);
            assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK
                .replace(Some(Box::new(move |ctx, native| {
                    unsafe {
                        let assertions = Z3_solver_get_assertions(ctx, native);
                        assert_eq!(Z3_ast_vector_size(ctx, assertions) as usize, selectors);
                        assert_eq!(libc::raise(libc::SIGTERM), 0);
                    }
                })))
                .is_none());
            let (result, assertions) = selector_query(&ctx, exit_group);
            assert_eq!(result, Error(SmtError::ProgramStopped));
            assert_eq!(assertions.len(), selectors);
        }
    }

    // SMT配置在进程内固定；沿用隔离子进程测试，避免其他回归先选Qfaufbv。
    fn default_tactic_child(name: &str) -> bool {
        if std::env::var("ISLA_REGION_QUERY_LIFETIME_TEST").as_deref() == Ok(name) {
            return true;
        }
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture", "--test-threads=1"])
            .env("ISLA_REGION_QUERY_LIFETIME_TEST", name)
            .status()
            .unwrap();
        assert!(status.success(), "默认策略的资源生命周期子测试失败");
        false
    }

    #[test]
    fn region_query_released_after_outer_commit() {
        if !default_tactic_child("smt::query::tests::region_query_released_after_outer_commit") {
            return;
        }
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let value = solver.declare_const(Ty::Bool, info);
        solver.start_transaction();
        solver.assert(Exp::Var(value));
        assert!(solver.check_sat_with_for_range(&Exp::Var(value), info).is_sat().unwrap());
        assert!(solver.region_query.is_some());
        solver.commit_transaction();
        assert!(solver.region_query.is_none(), "区域已结束，临时查询不能继续持有前缀");
        assert!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(value))), info).is_unsat().unwrap());
    }

    #[test]
    fn region_query_released_after_outer_rollback_but_not_inner_rollback() {
        if !default_tactic_child("smt::query::tests::region_query_released_after_outer_rollback_but_not_inner_rollback")
        {
            return;
        }
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let value = solver.declare_const(Ty::Bool, info);
        let outer = solver.start_transaction();
        let inner = solver.start_transaction();
        solver.assert(Exp::Var(value));
        assert!(solver.check_sat_with_for_range(&Exp::Var(value), info).is_sat().unwrap());
        assert!(solver.region_query.is_some());
        solver.rollback_transaction(inner);
        assert!(solver.region_query.is_some(), "活动外层仍可复用查询资源");
        solver.rollback_transaction(outer);
        assert!(solver.region_query.is_none(), "回滚必须释放已废弃的查询前缀");
        assert!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(value))), info).is_sat().unwrap());
    }

    #[test]
    fn temporary_guard_restores_unchanged_caller_witness() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let value = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(value));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let tx = solver.start_transaction();
        let before = test_query_count();
        solver.with_transaction_condition(&Exp::Not(Box::new(Exp::Var(value))), |solver| {
            assert_eq!(solver.cached_bool_value(&Exp::Var(value)).unwrap(), None, "调用者见证不能用于临时的相反条件");
            solver.define_const(Exp::Var(value), info);
        });
        assert_eq!(
            solver.cached_bool_value(&Exp::Var(value)).unwrap(),
            Some(true),
            "仅新增定义并退出临时条件后，调用者的完整见证仍然有效"
        );
        assert!(solver.check_sat(info).is_sat().unwrap());
        assert_eq!(test_query_count(), before, "只读范围结束不应重查同一前提");
        solver.rollback_transaction(tx);
    }

    #[test]
    fn z3_failure_reason_classifies_native_results() {
        for (native_reason, expected) in [
            ("timeout", "SpeculativeRejectReason::Z3Timeout"),
            ("interrupted", "SpeculativeRejectReason::Z3Timeout"),
            ("interrupted from keyboard", "SpeculativeRejectReason::Z3Timeout"),
            ("canceled", "SpeculativeRejectReason::Z3Timeout"),
            ("sat.canceled", "SpeculativeRejectReason::Z3Timeout"),
            ("max. resource limit exceeded", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("(resource limits reached)", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("max. memory exceeded", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("out of memory", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("memout", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("max-conflicts-reached", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("max. scopes exceeded", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("max. steps exceeded", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("max. frames exceeded", "SpeculativeRejectReason::Z3ResourceExhausted"),
            ("(incomplete (theory arithmetic))", "SpeculativeRejectReason::UnknownZ3"),
            ("", "SpeculativeRejectReason::UnknownZ3"),
        ] {
            let error = z3_query_error(SourceLoc::unknown(), Duration::ZERO, None, native_reason.into(), false);
            assert_eq!(error.reject_reason().to_string(), expected, "{native_reason:?}");
            assert_eq!(error.diagnostic()["reason_unknown"], native_reason);
            assert_eq!(Error(error).is_unknown(), expected == "SpeculativeRejectReason::UnknownZ3");
        }
        for native_reason in ["canceled", "sat.canceled"] {
            let error = z3_query_error(SourceLoc::unknown(), Duration::ZERO, None, native_reason.into(), true);
            assert_eq!(
                error.reject_reason().to_string(),
                "SpeculativeRejectReason::Z3ResourceExhausted",
                "{native_reason}"
            );
        }
    }

    #[test]
    fn witness_native_sat_refreshes_pool_after_fast_miss() {
        if !default_tactic_child("smt::query::tests::witness_native_sat_refreshes_pool_after_fast_miss") {
            return;
        }
        crate::config::RegionOptions { witness_eval: true, ..Default::default() }.configure();
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let old = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(0, 8))));
        assert!(solver.check_sat_with(&old, info).is_sat().unwrap());
        let tx = solver.start_transaction();
        let goal = Exp::Eq(
            Box::new(Exp::Bvmul(Box::new(Exp::Var(x)), Box::new(Exp::Var(x)))),
            Box::new(Exp::Bits64(B64::new(9, 8))),
        );
        let before = test_query_count();
        assert!(solver.check_sat_with(&goal, info).is_sat().unwrap());
        assert_eq!(test_query_count(), before + 1, "快路未证明时确实交回原搜索");
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true), "真实SAT更新当前见证");
        let ast = solver.translate_exp(&goal);
        assert_eq!(solver.shadow_witnesses.evaluate(&[ast.z3_ast])["method"], "retained", "新模型确实回写见证池");
        solver.clear_stashed_model();
        assert!(solver.check_sat_with(&goal, info).is_sat().unwrap());
        assert_eq!(test_query_count(), before + 1, "清除当前缓存后也能从池取回刚才的新模型");
        solver.rollback_transaction(tx);
    }
    #[test]
    fn witness_eval_fast_sat_keeps_symbolic_both_arms_and_never_skips_unsat() {
        if !default_tactic_child(
            "smt::query::tests::witness_eval_fast_sat_keeps_symbolic_both_arms_and_never_skips_unsat",
        ) {
            return;
        }
        crate::config::RegionOptions { witness_eval: true, ..Default::default() }.configure();
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let zero = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(0, 8))));
        assert!(solver.check_sat_with(&zero, info).is_sat().unwrap());
        let tx = solver.start_transaction();
        solver.assert(Exp::Bool(true));
        // 不建立诊断上下文，快路也必须生效。
        let goal = Exp::Eq(Box::new(Exp::Extract(4, 3, Box::new(Exp::Var(x)))), Box::new(Exp::Bits64(B64::new(1, 2))));
        let before = test_query_count();
        assert!(solver.check_sat_with_for_bool(&goal, info).is_sat().unwrap());
        assert_eq!(test_query_count(), before, "满足完整前提的见证应避免SAT搜索");
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true), "快路必须交付满足目标的真实模型");
        assert!(solver.check_sat_with_for_bool(&Exp::Not(Box::new(goal.clone())), info).is_sat().unwrap());
        assert_eq!(test_query_count(), before, "另一臂也必须保留，前态不能被第一次见证钉死");
        solver.assert(goal.clone());
        assert!(solver.check_sat_with_for_bool(&Exp::Not(Box::new(goal)), info).is_unsat().unwrap());
        assert_eq!(test_query_count(), before + 1, "见证未证明时仍必须由原Z3判UNSAT");
        solver.rollback_transaction(tx);
    }

    #[test]
    fn witness_eval_rechecks_current_assertions_after_symbol_rebinding() {
        if !default_tactic_child("smt::query::tests::witness_eval_rechecks_current_assertions_after_symbol_rebinding") {
            return;
        }
        crate::config::RegionOptions { witness_eval: true, ..Default::default() }.configure();
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let parent = solver.declare_const(Ty::Bool, info);
        let x = solver.declare_const(Ty::Bool, info);
        let g = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(parent));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let tx = solver.start_transaction();
        solver.assert(Exp::Var(x));
        let mut progress = crate::executor::stats::region_progress::AttemptGuard::start(
            serde_json::json!({"function":"unit_witness","pc":0}),
        );
        assert!(solver.check_sat_with_for_bool(&Exp::Var(g), info).is_sat().unwrap());
        solver.add(Def::DefineConst(x, Exp::Bool(false)));
        let before = test_query_count();
        assert!(solver.check_sat_with_for_bool(&Exp::Var(g), info).is_unsat().unwrap());
        assert_eq!(test_query_count(), before + 1, "旧见证不能忽略改绑后的假前提");
        solver.rollback_transaction(tx);
        assert!(solver.check_sat(info).is_sat().unwrap());
        assert_eq!(solver.cached_bool_value(&Exp::Var(parent)).unwrap(), Some(true));
        progress.finish("test_complete");
    }

    #[test]
    fn region_prefix_compaction_keeps_full_model_and_bounds_scopes() {
        if !default_tactic_child("smt::query::tests::region_prefix_compaction_keeps_full_model_and_bounds_scopes") {
            return;
        }
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let parent = solver.declare_const(Ty::Bool, info);
        let target = solver.declare_const(Ty::Bool, info);
        let symbols = (0..24).map(|_| solver.declare_const(Ty::Bool, info)).collect::<Vec<_>>();
        solver.assert(Exp::Var(parent));
        let tx = solver.start_transaction();
        for x in &symbols {
            solver.assert(Exp::Var(*x));
        }
        assert!(solver.check_sat_with_for_range(&Exp::Var(target), info).is_sat().unwrap());
        solver.compact_region_query_prefix();
        let pending = solver.transaction_assertions();
        let goal = solver.translate_exp(&Exp::Var(target));
        let mut assumptions = pending.iter().map(|a| a.z3_ast).collect::<Vec<_>>();
        assumptions.push(goal.z3_ast);
        let query = solver.query_solver(&assumptions, pending.len(), true).unwrap();
        assert!(
            unsafe { Z3_solver_get_num_scopes(context.z3_ctx, query.z3_solver) } <= 1,
            "25条已提交前提应固化为一个基础断言，只给当前目标保留scope"
        );
        drop(query);
        for x in std::iter::once(&parent).chain(symbols.iter()) {
            assert!(solver.check_sat_with_for_range(&Exp::Not(Box::new(Exp::Var(*x))), info).is_unsat().unwrap());
        }
        assert!(solver.check_sat_with_for_range(&Exp::Var(target), info).is_sat().unwrap());
        for x in std::iter::once(&parent).chain(symbols.iter()).chain(std::iter::once(&target)) {
            assert_eq!(solver.cached_bool_value(&Exp::Var(*x)).unwrap(), Some(true));
        }
        let nested = solver.start_transaction();
        solver.assert(Exp::Not(Box::new(Exp::Var(symbols[0]))));
        assert!(solver.check_sat_for_arm(info).unwrap().is_unsat().unwrap());
        solver.rollback_transaction(nested);
        assert!(solver.check_sat(info).is_sat().unwrap());
        solver.rollback_transaction(tx);
        assert!(solver.region_query.is_none());
    }

    #[test]
    fn region_prefix_compaction_preserves_guard_polarity_and_invalidates_changed_base() {
        if !default_tactic_child(
            "smt::query::tests::region_prefix_compaction_preserves_guard_polarity_and_invalidates_changed_base",
        ) {
            return;
        }
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let x = solver.declare_const(Ty::Bool, info);
        let tx = solver.start_transaction();
        solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.assert(Exp::Var(x));
        solver.commit_transaction();
        assert!(solver.check_sat_with_for_range(&Exp::Var(guard), info).is_sat().unwrap());
        solver.compact_region_query_prefix();
        assert!(
            solver.check_sat_with_for_range(&Exp::Not(Box::new(Exp::Var(guard))), info).is_sat().unwrap(),
            "临时臂条件不能固化成跨臂前提"
        );
        let contradiction = Exp::And(Box::new(Exp::Var(guard)), Box::new(Exp::Not(Box::new(Exp::Var(x)))));
        assert!(solver.check_sat_with_for_range(&contradiction, info).is_unsat().unwrap());
        solver.add(Def::DefineConst(x, Exp::Bool(false)));
        assert!(
            solver.check_sat_with_for_range(&Exp::Var(guard), info).is_unsat().unwrap(),
            "改绑导致已固化前缀变化时必须丢弃旧基础并完整重建"
        );
        assert!(solver.check_sat_with_for_range(&Exp::Not(Box::new(Exp::Var(guard))), info).is_sat().unwrap());
        solver.rollback_transaction(tx);
    }

    #[test]
    fn same_context_diagnostic_replay_keeps_buffer_and_leaves_original_untouched() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, info);
        let guard = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(x));
        let tx = solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.assert(Exp::Not(Box::new(Exp::Var(x))));
        let pending = solver.transaction_assertions();
        let assumptions = pending.iter().map(|ast| ast.z3_ast).collect::<Vec<_>>();
        let query = solver.query_solver(&assumptions, pending.len(), false).unwrap();
        let before = solver.diagnostic_solver_stats(query.z3_solver);
        let (assertions, _) = solver.region_query_complete(&assumptions, None);
        let replay = solver.diagnostic_fresh_query(&assertions, 1000);
        assert_eq!(replay["result"], "unsat", "缓冲断言不得漏掉");
        assert_eq!(replay["assertions"], 3, "父断言、活动臂、缓冲断言都必须复制");
        assert_eq!(replay["scopes"], 0, "新solver应在首次check前完整装配且不push");
        let after = solver.diagnostic_solver_stats(query.z3_solver);
        assert_eq!(before["assertions"], after["assertions"]);
        assert_eq!(before["scopes"], after["scopes"]);
        drop(query);
        solver.rollback_transaction(tx);
        assert!(solver.check_sat(info).is_sat().unwrap(), "诊断不得污染原solver");
    }

    #[test]
    fn temporary_guard_changed_constraints_never_restore_caller_witness() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, info);
        let y = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(x));
        solver.assert(Exp::Not(Box::new(Exp::Var(y))));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let tx = solver.start_transaction();
        solver.with_transaction_condition(&Exp::Var(x), |solver| solver.assert(Exp::Var(y)));
        assert_eq!(solver.cached_bool_value(&Exp::Var(x)).unwrap(), None);
        assert!(solver.check_sat(info).is_unsat().unwrap(), "新断言必须生效，不能沿用旧SAT");
        solver.rollback_transaction(tx);
        assert!(solver.check_sat(info).is_sat().unwrap());
        let tx = solver.start_transaction();
        solver.with_transaction_condition(&Exp::Var(x), |solver| {
            solver.add(Def::DefineConst(x, Exp::Bool(false)));
        });
        assert_eq!(solver.cached_bool_value(&Exp::Var(x)).unwrap(), None, "符号改绑即使不新增逻辑断言也必须清见证");
        solver.rollback_transaction(tx);
    }

    #[test]
    fn native_region_snapshot_has_no_scopes_and_preserves_complete_model() {
        if !default_tactic_child("smt::query::tests::native_region_snapshot_has_no_scopes_and_preserves_complete_model")
        {
            return;
        }
        crate::config::RegionOptions { native_snapshot: true, ..Default::default() }.configure();
        configure_tastic(Tactic::Default);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let parent = solver.declare_const(Ty::Bool, info);
        let guard = solver.declare_const(Ty::Bool, info);
        let buffered = solver.declare_const(Ty::Bool, info);
        let target = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(parent));
        let tx = solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.assert(Exp::Var(buffered));
        let pending = solver.transaction_assertions();
        let goal = solver.translate_exp(&Exp::Var(target));
        let mut assumptions = pending.iter().map(|a| a.z3_ast).collect::<Vec<_>>();
        assumptions.push(goal.z3_ast);
        let query = solver.query_solver(&assumptions, pending.len(), true).unwrap();
        assert_eq!(
            unsafe { Z3_solver_get_num_scopes(context.z3_ctx, query.z3_solver) },
            0,
            "原生快照必须在第一条check前批量装入全部断言，不能预先进入push路径"
        );
        drop(query);
        assert!(solver.region_query.is_none());
        for symbol in [parent, guard, buffered] {
            assert!(
                solver.check_sat_with_for_range(&Exp::Not(Box::new(Exp::Var(symbol))), info).is_unsat().unwrap(),
                "快照不得丢父前提、缓冲断言或当前臂条件"
            );
        }
        assert!(solver.check_sat_with_for_range(&Exp::Var(target), info).is_sat().unwrap());
        for symbol in [parent, guard, buffered, target] {
            assert_eq!(
                solver.cached_bool_value(&Exp::Var(symbol)).unwrap(),
                Some(true),
                "查询返回的模型必须满足完整前提和目标"
            );
        }
        solver.rollback_transaction(tx);
        assert!(solver.check_sat_with(&Exp::Not(Box::new(Exp::Var(guard))), info).is_sat().unwrap());
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn native_assertion_asts(&self) -> impl Iterator<Item = Z3_ast> + '_ {
        self.arm_entry_z3.installed_assertions().chain(self.native_assertions.iter().map(|ast| ast.z3_ast))
    }

    pub(super) fn native_arm_guards(&self) -> &[Ast<'ctx>] {
        let count = self.transaction_condition_scopes.iter().filter(|scope| scope.is_none()).count();
        let first = self.native_assertions.len().checked_sub(count).expect("每个原生臂条件必须对应一个主求解器断言");
        &self.native_assertions[first..]
    }

    fn buffered_assertion_len(&self, path_len: usize) -> usize {
        let deferred_guards = self.transaction_condition_scopes.iter().flatten().count();
        path_len.checked_sub(deferred_guards).expect("区域查询不能缺可撤销臂条件")
    }

    /// 辅助查询的完整前提。按稳定前缀排序时，先放稳定断言，再放当前臂和目标。
    /// 活动guard必须留在可撤销后缀，不能被固化成跨臂事实。
    pub(super) fn region_query_complete(
        &self,
        assumptions: &[Z3_ast],
        path_len: Option<usize>,
    ) -> (Vec<Z3_ast>, usize) {
        // 零层检查返回 Unknown 后，Z3 可能只公开预处理产生的子目标。
        let mut complete: Vec<_> = self.native_assertion_asts().collect();
        let Some(path_len) = path_len else {
            complete.extend_from_slice(assumptions);
            let len = complete.len();
            return (complete, len);
        };
        assert!(assumptions.len() >= path_len, "区域查询不能缺缓冲断言");
        let buffered = self.buffered_assertion_len(path_len);
        let parent = complete.len() - self.native_arm_guards().len();
        complete.splice(parent..parent, assumptions[..buffered].iter().copied());
        complete.extend_from_slice(&assumptions[buffered..]);
        (complete, parent + buffered)
    }

    /// 只在成功提交的迭代合并边界调用；辅助solver的逻辑前提不变，执行solver/trace不变。
    pub(crate) fn compact_region_query_prefix(&mut self) {
        if self.region_query.is_none() {
            return;
        }
        assert!(self.transaction_depth() > 0, "前缀固化只用于活动区域");
        let pending = self.transaction_assertions();
        if stopping() {
            return;
        }
        let assumptions = pending.iter().map(|a| a.z3_ast).collect::<Vec<_>>();
        let (complete, stable_len) = self.region_query_complete(&assumptions, Some(pending.len()));
        unsafe {
            let before_scopes =
                Z3_solver_get_num_scopes(self.ctx.z3_ctx, self.region_query.as_ref().unwrap().z3_solver);
            let Ok(query) = RegionQuery::with_base(self, &complete[..stable_len]) else { return };
            let fresh = query.z3_solver;
            self.region_query = Some(query);
            if crate::executor::stats::region_progress::enabled() {
                use std::sync::atomic::{AtomicUsize, Ordering};
                static ROWS: AtomicUsize = AtomicUsize::new(0);
                if ROWS.fetch_add(1, Ordering::Relaxed) < 2048 {
                    eprintln!(
                        "{}",
                        serde_json::json!({"kind":"region_prefix_compact","base_assertions":stable_len,"before_scopes":before_scopes,"after_scopes":Z3_solver_get_num_scopes(self.ctx.z3_ctx,fresh)})
                    );
                }
            }
        }
    }
}
