//! 查询资源边界：事务内复用完整约束前缀，事务外保留既有策略及显式增量范围。
mod field_slice;
mod guard_cut;
#[cfg(has_bitwuzla)]
pub(super) mod partition;

use super::*;
use crate::executor::program_control::{self, stopping, StopListener};
use crate::smt::finite_domain::singleton::DivisorDomains;
use std::sync::{Arc, Condvar, LazyLock};

#[cfg(test)]
thread_local! {
    static TEST_LOCAL_GUARDS: std::cell::RefCell<Option<Vec<Z3_ast>>> = const { std::cell::RefCell::new(None) };
    static TEST_PAIRED_LEMMAS: Cell<usize> = const { Cell::new(0) };
    static TEST_EXPIRE_CANDIDATE: Cell<bool> = const { Cell::new(false) };
    static TEST_EARLY_START: Cell<Option<Instant>> = const { Cell::new(None) };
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
        self.acquire_until(None).map(|permit| permit.expect("无限时的准入等待必须取得许可"))
    }

    #[cfg(has_bitwuzla)]
    pub(super) fn try_acquire(&self) -> Option<QueryPermit<'_>> {
        let mut active = self.state.active.lock().unwrap();
        if *active == self.capacity {
            return None;
        }
        *active += 1;
        Some(QueryPermit(self))
    }

    pub(super) fn acquire_until(&self, deadline: Option<Instant>) -> Result<Option<QueryPermit<'_>>, SmtError> {
        let mut listener = None;
        let mut active = self.state.active.lock().unwrap();
        loop {
            if stopping() {
                return Err(SmtError::ProgramStopped);
            }
            let remaining = deadline.map(|until| until.saturating_duration_since(Instant::now()));
            if remaining.is_some_and(|remaining| remaining.is_zero()) {
                return Ok(None);
            }
            if *active < self.capacity {
                *active += 1;
                return Ok(Some(QueryPermit(self)));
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
            active = match remaining {
                Some(remaining) => self.state.changed.wait_timeout(active, remaining).unwrap().0,
                None => self.state.changed.wait(active).unwrap(),
            };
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
    pub(super) fn label(&self) -> &'static str {
        match self {
            Self::General | Self::EntryBranchFeasibility(_) | Self::PrefixGroupFeasibility => "general",
            Self::ExitObligationGroup => "exit_obligations",
            Self::RangeProof => "range_proof",
            Self::BooleanProof => "boolean_proof",
            Self::BranchFeasibility => "branch_feasibility",
        }
    }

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
        let mode = match self {
            Self::General | Self::BranchFeasibility => Some(FlatQueryMode::AllowSlices),
            Self::BooleanProof if snapshot_requested => Some(FlatQueryMode::AllowSlices),
            // 范围反例和入口分支的代价也来自已发布前缀和目标本身。由 flat_query 按完整 DAG
            // 判断规模和可降低性，避免在大前缀上逐轮释放旧见证的赋值锁。
            Self::RangeProof | Self::EntryBranchFeasibility(_) => Some(FlatQueryMode::Complete),
            // 前缀组的目标可能很小，但要在完整前提下认证。沿用整式的规模和可降低性检查。
            Self::PrefixGroupFeasibility if SMT_CONFIG.get().unwrap().backend == Z3Backend::Bitwuzla => {
                Some(FlatQueryMode::Complete)
            }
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
        };
        match (self, mode) {
            (Self::BooleanProof, Some(_)) if SMT_CONFIG.get().unwrap().backend == Z3Backend::Bitwuzla => {
                Some(FlatQueryMode::BooleanProof)
            }
            (_, mode) => mode,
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

#[derive(Debug)]
enum ModelPreparationError {
    ProbeCanceled,
    Solver(SmtError),
}

unsafe fn complete_model_asts(ctx: &Context, model: Z3_model, asts: &[Ast<'_>]) -> Result<(), ModelPreparationError> {
    for ast in asts {
        completed_model_ast(ctx.z3_ctx, model, ast.z3_ast)?;
    }
    Ok(())
}

unsafe fn completed_model_ast(z3: Z3_context, model: Z3_model, ast: Z3_ast) -> Result<Z3_ast, ModelPreparationError> {
    if stopping() {
        return Err(ModelPreparationError::Solver(SmtError::ProgramStopped));
    }
    z3_timeout::verify_model_eval(z3, model, ast, z3_timeout::ModelEvalMode::RequireValue)
        .map_err(ModelPreparationError::Solver)?
        .ok_or(ModelPreparationError::ProbeCanceled)
}

pub(super) const MIN_DAG_NODES: usize = 2000;

struct SatLoweringFragment<'ctx> {
    nodes: usize,
    may_share_divisor: bool,
    enums: HashSet<Z3_sort>,
    ackermann_pairs: u64,
    array_indices: Vec<Ast<'ctx>>,
    string_constants: ahash::AHashSet<Z3_ast>,
    functions: ahash::AHashSet<Z3_func_decl>,
    expanded_reads: ahash::AHashMap<Z3_ast, Ast<'ctx>>,
}

impl SatLoweringFragment<'_> {
    unsafe fn fresh_const(&self, z3: Z3_context, sort: Z3_sort) -> Result<Z3_ast, SmtError> {
        loop {
            let constant = Z3_mk_fresh_const(z3, ptr::null(), sort);
            // Z3 可复用同名同排序的字符串常量。AST 相同即表示声明冲突。
            if !self.string_constants.contains(&constant) {
                break Ok(constant);
            }
            z3_timeout::check_query()?;
        }
    }
}

/// 识别可降低的完整公式，记录有限枚举排序、自由数组读索引及配对数。
unsafe fn sat_lowering_fragment<'ctx>(
    context: &'ctx Context,
    assertions: &[Z3_ast],
    expand_stores: bool,
) -> Result<Option<SatLoweringFragment<'ctx>>, SmtError> {
    let ctx = context.z3_ctx;
    // 首次 SAT 降低仍按原顺序创建新鲜声明，避免改变 Z3 位爆破时的 AST 分配顺序。
    // 这里只核对动态库和头文件，分派始终使用构建期常量。
    context.sat_decl_kind_check.get_or_init(|| {
        let constant = Z3_mk_fresh_const(ctx, ptr::null(), Z3_mk_bool_sort(ctx));
        let (_, kind) = rewrite::application(ctx, constant).unwrap();
        assert_eq!(kind, decl_kind::UNINTERPRETED, "Z3 动态库与构建头文件的未解释声明编号不一致");
    });
    let boolean_ops = decl_kind::TRUE..=decl_kind::IMPLIES;
    let bitvector_ops = decl_kind::BNUM..decl_kind::PR_UNDEF;
    let enum_ops = decl_kind::DT_CONSTRUCTOR..=decl_kind::DT_IS;
    let mut pending = assertions.to_vec();
    let mut visited = ahash::AHashSet::new();
    let mut enums = HashSet::new();
    let mut expanded_reads = ahash::AHashMap::new();
    let mut expansion_budget = None;
    let mut array_reads = HashMap::<Z3_ast, u64>::new();
    let mut ackermann_pairs = 0;
    let mut array_indices = Vec::new();
    let mut string_constants = ahash::AHashSet::new();
    let mut functions = ahash::AHashSet::new();
    let mut remainders = 0usize;
    let mut has_shift = false;
    let bitwuzla = SMT_CONFIG.get().is_some_and(|config| config.backend == Z3Backend::Bitwuzla);
    let has_string_name =
        |app| Z3_get_symbol_kind(ctx, Z3_get_decl_name(ctx, Z3_get_app_decl(ctx, app))) == SymbolKind::String;
    while let Some(node) = pending.pop() {
        z3_timeout::check_query()?;
        if !visited.insert(node) {
            continue;
        }
        let Some((app, kind)) = rewrite::application(ctx, node) else {
            return Ok(None);
        };
        let sort = Z3_get_sort(ctx, node);
        let sort_kind = rewrite::sort_kind_raw(ctx, sort);
        let arity = Z3_get_app_num_args(ctx, app);
        let array = sort_kind == SortKind::Array as u32;
        if (kind == decl_kind::SELECT && arity != 2)
            || (kind == decl_kind::STORE && arity != 3)
            || (array && (!bitwuzla || rewrite::Z3_get_array_arity(ctx, sort) != 1))
        {
            return Ok(None);
        }
        let scalars;
        let sorts = if array {
            scalars = [Z3_get_array_sort_domain(ctx, sort), Z3_get_array_sort_range(ctx, sort)];
            scalars.as_slice()
        } else {
            std::slice::from_ref(&sort)
        };
        for &scalar in sorts {
            match if array { rewrite::sort_kind_raw(ctx, scalar) } else { sort_kind } {
                k if k == SortKind::Bool as u32 || k == SortKind::BV as u32 => (),
                k if k == SortKind::Datatype as u32 => {
                    if enums.insert(scalar) {
                        for i in 0..Z3_get_datatype_sort_num_constructors(ctx, scalar) {
                            z3_timeout::check_query()?;
                            if Z3_get_domain_size(ctx, Z3_get_datatype_sort_constructor(ctx, scalar, i)) != 0 {
                                return Ok(None);
                            }
                        }
                    }
                }
                _ => return Ok(None),
            }
        }
        // Bitwuzla 直接接收一维数组。只有位爆破管线需要把写后读改写成条件值。
        if !bitwuzla && expand_stores && kind == decl_kind::SELECT {
            let array = Z3_get_app_arg(ctx, app, 0);
            if let Some((store_app, decl_kind::STORE)) = rewrite::application(ctx, array) {
                if Z3_get_app_num_args(ctx, store_app) != 3 {
                    return Ok(None);
                }
                // 第一次遇到写后读才扫描原始共享 DAG。每个不同的（写节点，读索引）
                // 最多生成一个条件值，生成前扣费，防止新引入的节点反过来增加预算。
                let (nodes, interrupted) = *expansion_budget.get_or_insert_with(|| {
                    count_ast_nodes(ctx, assertions.to_vec(), |_| z3_timeout::check_query().is_err())
                });
                if interrupted {
                    return Err(z3_timeout::expired_bool_proof().unwrap_or(SmtError::ProgramStopped));
                }
                if expanded_reads.len() >= nodes {
                    return Ok(None);
                }
                // 先读最近一次写入。未命中时的读重新进入同一 DAG 扫描，
                // 因而别名配对、枚举边界和模型恢复只需处理最终的自由数组读。
                let store = witness_shadow::owned_ast(context, array);
                let args = store.rewrite_args();
                let index = witness_shadow::owned_ast(context, Z3_get_app_arg(ctx, app, 1));
                let read = args[1].mk_eq(&index).ite(&args[2], &args[0].mk_select(&index));
                pending.push(read.z3_ast);
                expanded_reads.insert(node, read);
                continue;
            }
        }
        if bitwuzla && arity > 0 {
            match kind {
                decl_kind::BSREM | decl_kind::BSREM_I | decl_kind::BUREM | decl_kind::BUREM_I => remainders += 1,
                decl_kind::BSHL | decl_kind::BLSHR | decl_kind::BASHR => has_shift = true,
                _ => (),
            }
            if kind == decl_kind::UNINTERPRETED {
                functions.insert(Z3_get_app_decl(ctx, app));
                if array {
                    return Ok(None);
                }
            }
            // 有限枚举的数组只按读取位置恢复。数组等式会观察编码域外的位置。
            if matches!(kind, decl_kind::UNINTERPRETED | decl_kind::EQ | decl_kind::DISTINCT) {
                for i in 0..arity {
                    let arg = Z3_get_sort(ctx, Z3_get_app_arg(ctx, app, i));
                    if rewrite::sort_kind_raw(ctx, arg) == SortKind::Array as u32
                        && (kind == decl_kind::UNINTERPRETED
                            || rewrite::Z3_get_array_arity(ctx, arg) != 1
                            || [Z3_get_array_sort_domain(ctx, arg), Z3_get_array_sort_range(ctx, arg)]
                                .into_iter()
                                .any(|s| rewrite::sort_kind_raw(ctx, s) == SortKind::Datatype as u32))
                    {
                        return Ok(None);
                    }
                }
            }
            if kind == decl_kind::SELECT {
                array_indices.push(witness_shadow::owned_ast(context, Z3_get_app_arg(ctx, app, 1)));
            }
        }
        match kind {
            decl_kind::SELECT if !bitwuzla && arity == 2 => {
                // 自由数组的索引和元素经枚举编码后都必须是位向量。数组仅能用于读取。
                let array = Z3_get_app_arg(ctx, app, 0);
                let Some((array_app, array_kind)) = rewrite::application(ctx, array) else {
                    return Ok(None);
                };
                let array_sort = Z3_get_sort(ctx, array);
                let domain = rewrite::sort_kind_raw(ctx, Z3_get_array_sort_domain(ctx, array_sort));
                if array_kind != decl_kind::UNINTERPRETED
                    || Z3_get_app_num_args(ctx, array_app) != 0
                    || (domain != SortKind::BV as u32 && domain != SortKind::Datatype as u32)
                    || (sort_kind != SortKind::BV as u32 && sort_kind != SortKind::Datatype as u32)
                {
                    return Ok(None);
                }
                // 每次读与同一数组中已经访问的不同读各组成一对。
                let reads = array_reads.entry(array).or_default();
                if *reads == 0 && has_string_name(array_app) {
                    string_constants.insert(array);
                }
                ackermann_pairs += *reads;
                *reads += 1;
                let index = Z3_get_app_arg(ctx, app, 1);
                array_indices.push(witness_shadow::owned_ast(context, index));
                pending.push(index);
            }
            decl_kind::UNINTERPRETED if arity == 0 => {
                if has_string_name(app) {
                    string_constants.insert(node);
                }
            }
            kind if boolean_ops.contains(&kind)
                || bitvector_ops.contains(&kind)
                || enum_ops.contains(&kind)
                || bitwuzla
                    && matches!(
                        kind,
                        decl_kind::UNINTERPRETED | decl_kind::SELECT | decl_kind::STORE | decl_kind::CONST_ARRAY
                    ) =>
            {
                for i in 0..arity {
                    z3_timeout::check_query()?;
                    pending.push(Z3_get_app_arg(ctx, app, i));
                }
            }
            _ => return Ok(None),
        }
    }
    z3_timeout::check_query()?;
    Ok(Some(SatLoweringFragment {
        nodes: visited.len(),
        may_share_divisor: has_shift && remainders >= 2,
        enums,
        ackermann_pairs,
        array_indices,
        string_constants,
        functions,
        expanded_reads,
    }))
}

fn sat_lowering_tactic_names(backend: Z3Backend) -> [&'static CStr; 9] {
    [
        c"propagate-values",
        c"solve-eqs",
        c"bvarray2uf",
        c"ackermannize_bv",
        c"simplify",
        c"solve-eqs",
        c"bit-blast",
        // 在转换为 CNF 前化简布尔门，减少冗余逻辑进入 SAT 搜索。
        c"aig",
        if backend == Z3Backend::Z3 { c"sat" } else { c"tseitin-cnf" },
    ]
}

struct EnumEncoding<'ctx> {
    bitvector_sort: Sort<'ctx>,
    bound: Option<Ast<'ctx>>,
}

#[cfg(has_bitwuzla)]
pub(super) struct BooleanPrefix<'ctx> {
    session: bitwuzla::Prefix<'ctx>,
    codes: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

#[derive(Default)]
struct LoweredEnumModel<'ctx> {
    constants: Vec<(Ast<'ctx>, Ast<'ctx>)>,
    arrays: ahash::AHashMap<Z3_ast, LoweredArrayReads<'ctx>>,
    applications: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

struct LoweredArrayReads<'ctx> {
    original: Ast<'ctx>,
    #[cfg(has_bitwuzla)]
    encoded: Ast<'ctx>,
    reads: Vec<(Ast<'ctx>, Ast<'ctx>)>,
}

#[derive(Default)]
struct EnumLowering<'ctx> {
    terms: ahash::AHashMap<Z3_ast, Option<Ast<'ctx>>>,
    bounds: Vec<Ast<'ctx>>,
    model: LoweredEnumModel<'ctx>,
}

impl<'ctx> EnumLowering<'ctx> {
    fn term(&self, original: Z3_ast) -> Z3_ast {
        self.terms.get(&original).and_then(Option::as_ref).map_or(original, |ast| ast.z3_ast)
    }

    /// 对共享 DAG 按子节点优先改写。原排序发生变化的运算需要重新构造声明。
    unsafe fn new(
        ctx: &'ctx Context,
        assertions: &[Z3_ast],
        fragment: &SatLoweringFragment<'_>,
        previous: &[(Ast<'ctx>, Ast<'ctx>)],
    ) -> Result<Self, SmtError> {
        let mut lowered = Self::default();
        if fragment.enums.is_empty() && fragment.expanded_reads.is_empty() {
            return Ok(lowered);
        }
        lowered.terms.reserve(fragment.nodes);
        let z3 = ctx.z3_ctx;
        let mut encodings = ahash::AHashMap::new();
        let mut members = ahash::AHashMap::new();
        let mut functions = ahash::AHashMap::new();
        // 标量和自由数组按零元应用匹配，函数按声明匹配。当前公式直接引用的旧编码是独立输入。
        let mut codes = ahash::AHashMap::new();
        for (original, code) in previous {
            z3_timeout::check_query()?;
            if Z3_get_ast_kind(z3, original.z3_ast) == AstKind::FuncDecl {
                let function = Z3_to_func_decl(z3, code.z3_ast);
                if !fragment.functions.contains(&function) {
                    functions.insert(Z3_to_func_decl(z3, original.z3_ast), function);
                }
            } else if !fragment.string_constants.contains(&code.z3_ast) {
                codes.insert(original.z3_ast, code.z3_ast);
            }
        }
        for &sort in &fragment.enums {
            z3_timeout::check_query()?;
            let count = Z3_get_datatype_sort_num_constructors(z3, sort);
            let width = (u32::BITS - count.checked_sub(1).unwrap().leading_zeros()).max(1);
            let bitvector_sort = Sort::bitvec(ctx, width);
            let bound = (u64::from(count) < (1u64 << width)).then(|| {
                witness_shadow::owned_ast(ctx, Z3_mk_unsigned_int64(z3, u64::from(count), bitvector_sort.z3_sort))
            });
            encodings.insert(sort, EnumEncoding { bitvector_sort, bound });
            for member in 0..count {
                z3_timeout::check_query()?;
                members.insert(Z3_get_datatype_sort_constructor(z3, sort, member), member);
            }
        }
        let encode_sort = |sort| encodings.get(&sort).map_or(sort, |encoding| encoding.bitvector_sort.z3_sort);
        let mut pending = Vec::new();
        let mut args = Vec::new();
        for &root in assertions {
            pending.push((root, false));
            while let Some((node, ready)) = pending.pop() {
                z3_timeout::check_query()?;
                if lowered.terms.contains_key(&node) {
                    continue;
                }
                if let Some(read) = fragment.expanded_reads.get(&node) {
                    if ready {
                        let term = lowered.term(read.z3_ast);
                        lowered.terms.insert(node, Some(witness_shadow::owned_ast(ctx, term)));
                    } else {
                        pending.push((node, true));
                        pending.push((read.z3_ast, false));
                    }
                    continue;
                }
                let app = rewrite::ast_as_app_unchecked(z3, node);
                let arity = Z3_get_app_num_args(z3, app);
                if !ready && arity > 0 {
                    pending.push((node, true));
                    for index in (0..arity).rev() {
                        z3_timeout::check_query()?;
                        pending.push((Z3_get_app_arg(z3, app, index), false));
                    }
                    continue;
                }
                args.clear();
                let mut changed = false;
                for index in 0..arity {
                    z3_timeout::check_query()?;
                    let original = Z3_get_app_arg(z3, app, index);
                    let rewritten = lowered.term(original);
                    changed |= original != rewritten;
                    args.push(rewritten);
                }
                let decl = Z3_get_app_decl(z3, app);
                let kind = rewrite::decl_kind_raw(z3, decl);
                let sort = Z3_get_sort(z3, node);
                let encoding = encodings.get(&sort);
                if arity != 0 && !changed && encoding.is_none() && kind != decl_kind::CONST_ARRAY {
                    lowered.terms.insert(node, None);
                    continue;
                }
                let rewritten = match kind {
                    decl_kind::DT_CONSTRUCTOR => {
                        let member = members[&decl];
                        Z3_mk_unsigned_int64(z3, u64::from(member), encoding.unwrap().bitvector_sort.z3_sort)
                    }
                    decl_kind::UNINTERPRETED if arity > 0 => {
                        let function = *functions.entry(decl).or_insert_with(|| {
                            let domain: Vec<_> = args.iter().map(|&arg| Z3_get_sort(z3, arg)).collect();
                            if encoding.is_none()
                                && (0..arity).all(|i| domain[i as usize] == Z3_get_domain(z3, decl, i))
                            {
                                return decl;
                            }
                            loop {
                                let fresh =
                                    Z3_mk_fresh_func_decl(z3, ptr::null(), arity, domain.as_ptr(), encode_sort(sort));
                                if !fragment.functions.contains(&fresh) {
                                    break fresh;
                                }
                            }
                        });
                        Z3_mk_app(z3, function, arity, args.as_ptr())
                    }
                    decl_kind::UNINTERPRETED if encoding.is_some() => match codes.get(&node) {
                        Some(&code) => code,
                        None => fragment.fresh_const(z3, encoding.unwrap().bitvector_sort.z3_sort)?,
                    },
                    decl_kind::UNINTERPRETED if rewrite::sort_kind_raw(z3, sort) == SortKind::Array as u32 => {
                        let domain = Z3_get_array_sort_domain(z3, sort);
                        let range = Z3_get_array_sort_range(z3, sort);
                        let (bv_domain, bv_range) = (encode_sort(domain), encode_sort(range));
                        if domain == bv_domain && range == bv_range {
                            node
                        } else if let Some(&code) = codes.get(&node) {
                            code
                        } else {
                            let bv_array = Z3_mk_array_sort(z3, bv_domain, bv_range);
                            fragment.fresh_const(z3, bv_array)?
                        }
                    }
                    decl_kind::DT_IS | decl_kind::DT_RECOGNISER => {
                        // 旧式辨别器与索引式辨别器的首个声明参数均为原构造子。
                        let constructor = Z3_get_decl_func_decl_parameter(z3, decl, 0);
                        let code = Z3_mk_unsigned_int64(z3, u64::from(members[&constructor]), Z3_get_sort(z3, args[0]));
                        Z3_mk_eq(z3, args[0], code)
                    }
                    decl_kind::CONST_ARRAY => {
                        Z3_mk_const_array(z3, encode_sort(Z3_get_array_sort_domain(z3, sort)), args[0])
                    }
                    decl_kind::STORE => Z3_mk_store(z3, args[0], args[1], args[2]),
                    _ if !changed => node,
                    decl_kind::EQ => Z3_mk_eq(z3, args[0], args[1]),
                    decl_kind::DISTINCT => Z3_mk_distinct(z3, arity, args.as_ptr()),
                    decl_kind::ITE => Z3_mk_ite(z3, args[0], args[1], args[2]),
                    decl_kind::SELECT => Z3_mk_select(z3, args[0], args[1]),
                    _ => Z3_update_term(z3, node, arity, args.as_ptr()),
                };
                let replacement = (rewritten != node).then(|| witness_shadow::owned_ast(ctx, rewritten));
                if kind == decl_kind::UNINTERPRETED || kind == decl_kind::SELECT {
                    if let Some(bound) = encoding.and_then(|encoding| encoding.bound.as_ref()) {
                        lowered.bounds.push(replacement.as_ref().unwrap().mk_bvult(bound));
                    }
                }
                if let Some(encoded) = &replacement {
                    if kind == decl_kind::UNINTERPRETED && arity > 0 {
                        if functions[&decl] != decl {
                            lowered.model.applications.push((witness_shadow::owned_ast(ctx, node), encoded.clone()));
                        }
                    } else if kind == decl_kind::UNINTERPRETED && encoding.is_some() {
                        lowered.model.constants.push((witness_shadow::owned_ast(ctx, node), encoded.clone()));
                    } else if kind == decl_kind::SELECT {
                        // 写链可能覆盖这次读。只给叶子自由数组安装解释，避免把 store 当作声明。
                        let mut bases = vec![Z3_get_app_arg(z3, app, 0)];
                        let mut visited = ahash::AHashSet::new();
                        while let Some(array) = bases.pop() {
                            z3_timeout::check_query()?;
                            if !visited.insert(array) || lowered.term(array) == array {
                                continue;
                            }
                            let (base, op) = rewrite::application(z3, array).unwrap();
                            if op == decl_kind::STORE {
                                bases.push(Z3_get_app_arg(z3, base, 0));
                            } else if op == decl_kind::ITE {
                                bases.extend([Z3_get_app_arg(z3, base, 1), Z3_get_app_arg(z3, base, 2)]);
                            } else if op == decl_kind::UNINTERPRETED {
                                let index = witness_shadow::owned_ast(ctx, args[1]);
                                let encoded_array = lowered.term(array);
                                let read = witness_shadow::owned_ast(ctx, Z3_mk_select(z3, encoded_array, args[1]));
                                if read.z3_ast != rewritten {
                                    if let Some(bound) = encoding.and_then(|e| e.bound.as_ref()) {
                                        lowered.bounds.push(read.mk_bvult(bound));
                                    }
                                }
                                let reads = lowered.model.arrays.entry(array).or_insert_with(|| LoweredArrayReads {
                                    original: witness_shadow::owned_ast(ctx, array),
                                    #[cfg(has_bitwuzla)]
                                    encoded: witness_shadow::owned_ast(ctx, encoded_array),
                                    reads: Vec::new(),
                                });
                                reads.reads.push((index, read));
                            } else {
                                assert_eq!(op, decl_kind::CONST_ARRAY);
                            }
                        }
                    }
                }
                lowered.terms.insert(node, replacement);
            }
        }
        Ok(lowered)
    }
}

unsafe fn restore_enum_value(ctx: &Context, sort: Z3_sort, code: Z3_ast) -> Ast<'_> {
    let z3 = ctx.z3_ctx;
    if rewrite::sort_kind_raw(z3, sort) != SortKind::Datatype as u32 {
        return witness_shadow::owned_ast(ctx, code);
    }
    let mut index = 0;
    assert!(Z3_get_numeral_uint(z3, code, &mut index), "枚举编码必须是位向量字面量");
    assert!(index < Z3_get_datatype_sort_num_constructors(z3, sort), "求解模型选中了越界枚举编码");
    let constructor = Z3_get_datatype_sort_constructor(z3, sort, index);
    witness_shadow::owned_ast(ctx, Z3_mk_app(z3, constructor, 0, ptr::null()))
}

impl<'ctx> LoweredEnumModel<'ctx> {
    #[cfg(has_bitwuzla)]
    fn codes(&self) -> Vec<(Ast<'ctx>, Ast<'ctx>)> {
        let mut codes = self.constants.clone();
        codes.extend(self.arrays.values().map(|array| (array.original.clone(), array.encoded.clone())));
        // 每个函数只保活一对声明，不在前缀缓存中保留各次应用的实参。
        let mut seen = ahash::AHashSet::new();
        for (original, encoded) in &self.applications {
            let ctx = original.ctx;
            let z3 = ctx.z3_ctx;
            unsafe {
                let decl = |ast| Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, ast));
                let function = decl(original.z3_ast);
                if seen.insert(function) {
                    codes.push((
                        witness_shadow::owned_ast(ctx, Z3_func_decl_to_ast(z3, function)),
                        witness_shadow::owned_ast(ctx, Z3_func_decl_to_ast(z3, decl(encoded.z3_ast))),
                    ));
                }
            }
        }
        codes
    }

    unsafe fn restore(&self, ctx: &Context, model: Z3_model) -> Result<(), ModelPreparationError> {
        let z3 = ctx.z3_ctx;
        for (original, encoded) in &self.constants {
            let code = completed_model_ast(z3, model, encoded.z3_ast)?;
            let sort = Z3_get_sort(z3, original.z3_ast);
            let value = restore_enum_value(ctx, sort, code);
            let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, original.z3_ast));
            Z3_add_const_interp(z3, model, decl, value.z3_ast);
        }
        for (original, encoded) in &self.applications {
            let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, original.z3_ast));
            let app = rewrite::ast_as_app_unchecked(z3, encoded.z3_ast);
            let mut args = Vec::new();
            for i in 0..Z3_get_app_num_args(z3, app) {
                let code = completed_model_ast(z3, model, Z3_get_app_arg(z3, app, i))?;
                args.push(restore_enum_value(ctx, Z3_get_domain(z3, decl, i), code));
            }
            let result = completed_model_ast(z3, model, encoded.z3_ast)?;
            let value = restore_enum_value(ctx, Z3_get_range(z3, decl), result);
            sat::add_entry(z3, model, decl, &args, &value);
        }
        // Ackermann 化保持读的别名关系。以合法默认值和各已读单元构造原排序的数组解释。
        for LoweredArrayReads { original, reads, .. } in self.arrays.values() {
            if stopping() {
                return Err(ModelPreparationError::Solver(SmtError::ProgramStopped));
            }
            let sort = Z3_get_sort(z3, original.z3_ast);
            let domain = Z3_get_array_sort_domain(z3, sort);
            let range = Z3_get_array_sort_range(z3, sort);
            let default = if rewrite::sort_kind_raw(z3, range) == SortKind::Bool as u32 {
                Ast::mk_bool(ctx, false)
            } else if rewrite::sort_kind_raw(z3, range) == SortKind::BV as u32 {
                Ast::mk_bv_u64(ctx, Z3_get_bv_sort_size(z3, range), 0)
            } else {
                let constructor = Z3_get_datatype_sort_constructor(z3, range, 0);
                witness_shadow::owned_ast(ctx, Z3_mk_app(z3, constructor, 0, ptr::null()))
            };
            let mut value = witness_shadow::owned_ast(ctx, Z3_mk_const_array(z3, domain, default.z3_ast));
            for (index, read) in reads {
                let code = completed_model_ast(z3, model, index.z3_ast)?;
                let index = restore_enum_value(ctx, domain, code);
                let code = completed_model_ast(z3, model, read.z3_ast)?;
                let element = restore_enum_value(ctx, range, code);
                value = value.mk_store(&index, &element);
            }
            let decl = Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, original.z3_ast));
            Z3_add_const_interp(z3, model, decl, value.z3_ast);
        }
        Ok(())
    }
}

struct SatLoweringModel<'ctx> {
    enums: LoweredEnumModel<'ctx>,
    array_indices: Vec<Ast<'ctx>>,
}

impl SatLoweringModel<'_> {
    unsafe fn prepare(&self, ctx: &Context, model: Z3_model) -> Result<bool, SmtError> {
        // 原索引可依赖枚举等式或枚举数组读，必须在安装这些声明的解释后求值。
        match self.enums.restore(ctx, model).and_then(|()| complete_model_asts(ctx, model, &self.array_indices)) {
            Ok(()) => Ok(true),
            Err(ModelPreparationError::ProbeCanceled) => {
                z3_timeout::check_build_budget()?;
                Ok(false)
            }
            Err(ModelPreparationError::Solver(error)) => Err(error),
        }
    }

    fn record_verified_sat<B: BV>(
        &self,
        solver: &mut Solver<B>,
        query: &QuerySolver,
        complete: &[Z3_ast],
        original_target: Option<&Ast>,
    ) -> Result<bool, SmtError> {
        solver.record_check_result_with(
            &Sat,
            || query.model(),
            |model| {
                if !unsafe { self.prepare(query.ctx, model)? } {
                    return Ok(false);
                }
                let verified = witness_shadow::verify_complete_query(query.ctx, model, complete, original_target);
                z3_timeout::check_query()?;
                if let Some(error) = z3_timeout::verification_error() {
                    return Err(error);
                }
                // 复制或求值期间，外层软超时使本次查询未决，局部试探取消只放弃候选。
                if !z3_timeout::continue_probe()? {
                    z3_timeout::check_build_budget()?;
                    return Ok(false);
                }
                Ok(verified)
            },
        )
    }
}

/// 在正位置展开同类连接词，保持原顺序并避免重复遍历共享子式。
pub(super) unsafe fn flatten_connective(ctx: Z3_context, roots: &[Z3_ast], connective: u32) -> Option<Vec<Z3_ast>> {
    let mut terms = Vec::new();
    visit_flattened_connective(
        ctx,
        roots.iter().copied(),
        connective,
        &mut ahash::AHashSet::new(),
        stopping,
        |term| {
            terms.push(term);
            Some(())
        },
    )?;
    Some(terms)
}

/// 普通展开只响应整场停止，改写前缀还需在展开宽连接词时逐项检查局部时限。
pub(super) unsafe fn visit_flattened_connective(
    ctx: Z3_context,
    roots: impl IntoIterator<Item = Z3_ast>,
    connective: u32,
    visited: &mut ahash::AHashSet<Z3_ast>,
    stopping: impl Fn() -> bool,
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
                Some((app, kind)) if kind == connective => {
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

unsafe fn sat_pipeline(ctx: Z3_context, pairs: u64, steps: impl IntoIterator<Item = &'static CStr>) -> sat::Pipeline {
    use sat::Pipeline;
    let mut pipeline = Pipeline::retain(ctx, Z3_mk_tactic(ctx, c"simplify".as_ptr()));
    for name in steps {
        let mut step = Pipeline::retain(ctx, Z3_mk_tactic(ctx, name.as_ptr()));
        if name == c"simplify" {
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_bool(ctx, params, Z3_mk_string_symbol(ctx, c"blast_distinct".as_ptr()), true);
            step = Pipeline::retain(ctx, Z3_tactic_using_params(ctx, step.1, params));
            Z3_params_dec_ref(ctx, params);
        } else if name == c"ackermannize_bv" {
            // Z3 将 0 视为跳过 Ackermann 化，单次数组读也需要转换。
            let limit = u32::try_from(pairs.max(1)).expect("数组读配对数超出 Z3 参数的表示范围");
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"div0_ackermann_limit".as_ptr()), limit);
            step = Pipeline::retain(ctx, Z3_tactic_using_params(ctx, step.1, params));
            Z3_params_dec_ref(ctx, params);
        }
        pipeline = Pipeline::retain(ctx, Z3_tactic_and_then(ctx, pipeline.1, step.1));
    }
    pipeline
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
                    return Err(z3_timeout::interrupted_build_error());
                }
            }
            for &ast in base {
                z3_timeout::check_query()?;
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
    lowering: Option<sat::Lowering<'ctx>>,
    sat_model: Option<SatLoweringModel<'ctx>>,
}

pub(super) enum FlatQuery<'ctx> {
    VerifiedSat,
    ProvenUnsat,
    Complete(QuerySolver<'ctx>),
}

pub(super) enum FlatQueryMode {
    BooleanProof,
    Complete,
    AllowSlices,
}

pub(super) struct FlatQueryPlan<'ctx> {
    complete: Vec<Z3_ast>,
    fragment: SatLoweringFragment<'ctx>,
    mode: FlatQueryMode,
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
    /// 只对可增量回放的叶启动私有 Context。
    pub(crate) fn arm_error_worker_config(&self) -> Option<impl Fn() -> Config + 'static> {
        if !self.validates_candidates() || SMT_CONFIG.get().unwrap().tactic != Tactic::Default {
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
        if leaves.len() < 2 || !self.validates_candidates() || SMT_CONFIG.get().unwrap().tactic != Tactic::Default {
            return None;
        }
        let ctx = self.ctx;
        let z3_solver = unsafe { new_z3_solver(ctx.z3_ctx, Tactic::Default.as_c_str(), None) };
        let query = QuerySolver { ctx, z3_solver, independent: false, lowering: None, sat_model: None };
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
            QuerySolver { ctx, z3_solver, independent: false, lowering: None, sat_model: None }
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
    unsafe fn lowered(ctx: &'ctx Context, pairs: u64, backend: Z3Backend, seed: Option<u32>) -> Self {
        let z3 = ctx.z3_ctx;
        if backend == Z3Backend::Bitwuzla {
            assert!(
                ctx.config.rlimit.is_none() && z3_global_uint(c"rlimit") == 0,
                "Bitwuzla 不支持 Z3 的 rlimit 资源计数"
            );
        }
        let pipeline =
            (backend != Z3Backend::Bitwuzla).then(|| sat_pipeline(z3, pairs, sat_lowering_tactic_names(backend)));
        let (z3_solver, lowering) = if backend == Z3Backend::Z3 {
            let solver = Z3_mk_solver_from_tactic(z3, pipeline.as_ref().unwrap().1);
            Z3_solver_inc_ref(z3, solver);
            set_z3_solver_seed(z3, solver, seed.map(|seed| (SMT_CONFIG.get().unwrap().seed_param, seed)));
            (solver, None)
        } else {
            // 只存放位宽收窄后的断言，供目标装配、诊断和超时导出共用。
            // skip 保留断言顺序，避免初始化通用求解器时额外分配 AST 干扰位爆破。
            let solver = new_z3_solver(z3, c"skip", None);
            (solver, Some(sat::Lowering::new(ctx, pipeline, backend, seed)))
        };
        Self { ctx, z3_solver, independent: true, lowering, sat_model: None }
    }

    #[cfg(has_bitwuzla)]
    pub(super) fn boolean_prefix(&self) -> Option<BooleanPrefix<'ctx>> {
        let session = self.lowering.as_ref().unwrap().incremental.as_ref().unwrap().cache.take()?;
        Some(BooleanPrefix { session, codes: self.sat_model.as_ref().unwrap().enums.codes() })
    }

    pub(super) fn check_lowered(
        &self,
        operation: SmtOperation,
        assumptions: &[Z3_ast],
        info: SourceLoc,
    ) -> Result<Z3_lbool, Z3TimeoutError> {
        z3_timeout::check_and_report(
            operation,
            info,
            self.ctx.z3_ctx,
            self.z3_solver,
            assumptions,
            self.lowering.as_ref(),
        )
    }

    fn model(&self) -> Z3_model {
        match &self.lowering {
            Some(lowering) => lowering.model.borrow().as_ref().expect("SAT 查询缺少恢复的模型").model,
            None => unsafe { Z3_solver_get_model(self.ctx.z3_ctx, self.z3_solver) },
        }
    }

    unsafe fn with_assertions(ctx: &'ctx Context, z3_solver: Z3_solver, assertions: &[Z3_ast]) -> Option<Self> {
        let query = Self { ctx, z3_solver, independent: true, lowering: None, sat_model: None };
        rewrite::narrow::assert_all(ctx, z3_solver, assertions).then_some(query)
    }

    pub(super) fn record_complete_sat<B: BV>(
        &self,
        solver: &mut Solver<B>,
        assumptions: &[Z3_ast],
        derived: &[Ast],
        original_target: Option<&Ast>,
    ) -> Result<(), SmtError> {
        let (mut complete, _) = solver.region_query_complete(assumptions, None);
        complete.extend(derived.iter().map(|ast| ast.z3_ast));
        let model = self.sat_model.as_ref().expect("完整降低查询必须保留模型恢复信息");
        assert!(
            model.record_verified_sat(solver, self, &complete, original_target)?,
            "完整查询的求解模型未通过原式验真"
        );
        Ok(())
    }

    pub(super) fn record_result<B: BV>(&self, solver: &mut Solver<B>, result: &SmtResult) -> Result<(), SmtError> {
        solver
            .record_check_result_with(
                result,
                || self.model(),
                |model| {
                    if let Some(sat_model) = &self.sat_model {
                        assert!(unsafe { sat_model.prepare(self.ctx, model)? }, "完整查询的模型补全不能被试探取消");
                    }
                    Ok(true)
                },
            )
            .map(|_| ())
    }

    pub(super) fn set_timeout_ms(&self, milliseconds: u32) {
        assert!(self.independent, "局部预算只能设置在独立求解器上");
        if let Some(lowering) = &self.lowering {
            lowering.probe_timeout.set(Some(Duration::from_millis(milliseconds.into())));
            return;
        }
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let params = Z3_mk_params(ctx);
            Z3_params_inc_ref(ctx, params);
            Z3_params_set_uint(ctx, params, Z3_mk_string_symbol(ctx, c"timeout".as_ptr()), milliseconds);
            Z3_solver_set_params(ctx, self.z3_solver, params);
            Z3_params_dec_ref(ctx, params);
        }
    }

    pub(super) fn check_probe(
        &self,
        operation: SmtOperation,
        info: SourceLoc,
        assumptions: &[Z3_ast],
    ) -> Result<Z3_lbool, SmtError> {
        z3_timeout::check_probe(operation, info, self.ctx.z3_ctx, self.z3_solver, assumptions, self.lowering.as_ref())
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
        let reason = if let Some(lowering) = &self.lowering {
            lowering.reason.get().to_owned()
        } else {
            z3_reason_unknown(self.ctx, self.z3_solver)
        };
        // 策略型查询耗尽 rlimit 时也可能只返回 canceled。只有计数触及限额才归到资源耗尽。
        let rlimit_exhausted = matches!(reason.trim(), "canceled" | "sat.canceled")
            && budget.is_some_and(|budget| unsafe {
                proof_profile::resource_count(self.ctx, self.z3_solver)
                    .is_some_and(|after| after.saturating_sub(budget.before) >= u64::from(budget.limit))
            });
        let timeout = self.lowering.as_ref().map_or(self.ctx.config.native_timeout, |lowering| lowering.timeout.get());
        z3_query_error(info, elapsed, timeout, reason, rlimit_exhausted)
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
    pub(super) fn deactivate_selectors(&self, selectors: &[Ast<'_>]) {
        let ctx = self.ctx.z3_ctx;
        for selector in selectors {
            unsafe {
                Z3_solver_assert(ctx, self.z3_solver, Z3_mk_not(ctx, selector.z3_ast));
            }
        }
    }

    /// 每项通过独立的选择子单向启用。组内公共前提与选择子的析取共同作为假设。
    pub(super) fn select_obligation_group(&self, target: &Ast<'ctx>) -> ObligationGroupSelection<'ctx> {
        let (prefix, alternatives) = if target.rewrite_kind(decl_kind::AND) {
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
        let resource_budget = self.resource_budget();
        let started = Instant::now();
        let z3_result = match timeout_Z3_solver_check_assumptions(ctx.z3_ctx, native, &[selector.z3_ast], info) {
            Ok(result) => result,
            Err(Z3TimeoutError::ProgramStopped) => return Error(SmtError::ProgramStopped),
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
    unsafe fn build_sat_lowering_query(
        &self,
        fragment: &SatLoweringFragment<'_>,
        lowering: &EnumLowering<'ctx>,
        assertions: &[Z3_ast],
        arm: Option<Z3_ast>,
    ) -> Result<QuerySolver<'ctx>, SmtError> {
        self.build_sat_lowering_probe(fragment, lowering, assertions, arm)?
            .ok_or_else(z3_timeout::interrupted_build_error)
    }

    unsafe fn build_sat_lowering_probe(
        &self,
        fragment: &SatLoweringFragment<'_>,
        lowering: &EnumLowering<'ctx>,
        assertions: &[Z3_ast],
        arm: Option<Z3_ast>,
    ) -> Result<Option<QuerySolver<'ctx>>, SmtError> {
        if !z3_timeout::continue_probe()? {
            return Ok(None);
        }
        let config = SMT_CONFIG.get().unwrap();
        let lowered;
        let assertions = if fragment.enums.is_empty() && fragment.expanded_reads.is_empty() {
            assertions
        } else {
            let mut terms = Vec::with_capacity(assertions.len() + lowering.bounds.len());
            for &assertion in assertions {
                if !z3_timeout::continue_probe()? {
                    return Ok(None);
                }
                terms.push(lowering.term(assertion));
            }
            for bound in &lowering.bounds {
                if !z3_timeout::continue_probe()? {
                    return Ok(None);
                }
                terms.push(bound.z3_ast);
            }
            lowered = terms;
            &lowered
        };
        let query = QuerySolver::lowered(self.ctx, fragment.ackermann_pairs, config.backend, self.seed.value());
        let z3_solver = query.z3_solver;
        // 试片的析取臂单独装入，保留原先与合取前提各自进行位宽收窄的边界。
        let installed = arm.is_none_or(|arm| rewrite::narrow::assert_all(self.ctx, z3_solver, &[lowering.term(arm)]))
            && rewrite::narrow::assert_all(self.ctx, z3_solver, assertions);
        if !z3_timeout::continue_probe()? {
            return Ok(None);
        }
        if !installed {
            return Err(SmtError::ProgramStopped);
        }
        Ok(Some(query))
    }

    pub(super) fn flat_query(
        &mut self,
        assumptions: &[Z3_ast],
        path_len: usize,
        derived: &[Ast<'ctx>],
        original_target: Option<&Ast<'ctx>>,
        info: SourceLoc,
        mode: FlatQueryMode,
    ) -> Result<Option<FlatQuery<'ctx>>, SmtError> {
        let Some(plan) = self.prepare_flat_query(assumptions, derived, mode)? else {
            return Ok(None);
        };
        self.run_flat_query(assumptions, path_len, original_target, info, plan)
    }

    /// 只判断完整 DAG 的规模和可降低性，前缀组取得许可后才能开始搜索。
    pub(super) fn prepare_flat_query(
        &self,
        assumptions: &[Z3_ast],
        derived: &[Ast<'ctx>],
        mode: FlatQueryMode,
    ) -> Result<Option<FlatQueryPlan<'ctx>>, SmtError> {
        let config = SMT_CONFIG.get().unwrap();
        if config.tactic != Tactic::Default
            || self.incremental_checks
            || self.ctx.config.proof
            || self.ctx.config.unsat_core
        {
            return Ok(None);
        }
        z3_timeout::check_query()?;
        let (mut complete, _) = self.region_query_complete(assumptions, None);
        complete.extend(derived.iter().map(|ast| ast.z3_ast));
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
        Ok(Some(FlatQueryPlan { complete, fragment, mode }))
    }

    /// 为大前缀首查准备无作用域求解器。加强式须核验原式见证，放宽式只交付不可满足结论。
    pub(super) fn run_flat_query(
        &mut self,
        assumptions: &[Z3_ast],
        path_len: usize,
        original_target: Option<&Ast<'ctx>>,
        info: SourceLoc,
        plan: FlatQueryPlan<'ctx>,
    ) -> Result<Option<FlatQuery<'ctx>>, SmtError> {
        const MIN_DISJUNCTS: usize = 8;
        const SLICE_ATTEMPTS: usize = 4;
        const SLICE_TIMEOUT_MS: u32 = 250;
        const SLICE_TOTAL_BUDGET: Duration = Duration::from_millis(500);

        let FlatQueryPlan { complete, mut fragment, mode } = plan;
        let ctx = self.ctx.z3_ctx;
        let config = SMT_CONFIG.get().unwrap();
        if unsafe { finite_domain::exhausted_by_disequalities(ctx, &complete)? } {
            self.record_check_result(&Unsat, self.z3_solver);
            return Ok(Some(FlatQuery::ProvenUnsat));
        }
        if crate::executor::stats::region_progress::needs_footprint() {
            self.profile_query_footprint(assumptions, path_len);
        }
        let (lowering, sat_model) = {
            let _setup = WorkTimer::start(WorkKind::QuerySetup);
            #[cfg(has_bitwuzla)]
            let previous = match (&mode, &self.bitwuzla_boolean) {
                (FlatQueryMode::BooleanProof, Some(prefix)) => prefix.codes.as_slice(),
                _ => &[],
            };
            #[cfg(not(has_bitwuzla))]
            let previous = &[];
            let mut lowering = unsafe { EnumLowering::new(self.ctx, &complete, &fragment, previous)? };
            let sat_model = SatLoweringModel {
                enums: mem::take(&mut lowering.model),
                array_indices: mem::take(&mut fragment.array_indices),
            };
            (lowering, sat_model)
        };

        // 相邻布尔目标共享稳定前缀和可撤销的臂层。目标及推论仅在本次完整检查中生效。
        #[cfg(has_bitwuzla)]
        if matches!(mode, FlatQueryMode::BooleanProof) {
            let _setup = WorkTimer::start(WorkKind::QuerySetup);
            let mut query = unsafe { self.build_sat_lowering_query(&fragment, &lowering, &complete, None)? };
            let (ordered, stable_len) = self.region_query_complete(assumptions, Some(path_len));
            let path_end = ordered.len() - (assumptions.len() - path_len);
            let lowered = |&term| {
                z3_timeout::check_query()?;
                Ok(unsafe { witness_shadow::owned_ast(self.ctx, lowering.term(term)) })
            };
            query.lowering.as_mut().unwrap().incremental = Some(bitwuzla::Incremental {
                stable: ordered[..stable_len].iter().map(lowered).collect::<Result<_, SmtError>>()?,
                guards: ordered[stable_len..path_end].iter().map(lowered).collect::<Result<_, SmtError>>()?,
                cache: Cell::new(self.bitwuzla_boolean.take().map(|prefix| prefix.session)),
            });
            query.sat_model = Some(sat_model);
            return Ok(Some(FlatQuery::Complete(query)));
        }

        // Context 自带的预算优先。试片和完整检查使用同一个查询截止时间。
        if self.ctx.config.rlimit.is_none() && self.ctx.config.native_timeout.is_none() {
            let verified_slice = |solver: &mut Self, query: &QuerySolver<'ctx>| -> Result<bool, SmtError> {
                let result = query.check_probe(SmtOperation::CheckSat, info, &[])?;
                z3_timeout::check_query()?;
                if result != Z3_L_TRUE {
                    return Ok(false);
                }
                sat_model.record_verified_sat(solver, query, &complete, original_target)
            };
            #[cfg(has_bitwuzla)]
            let finish_partition =
                |solver: &mut Self, outcome: partition::Outcome<'ctx>| -> Result<Option<FlatQuery<'ctx>>, SmtError> {
                    match outcome {
                        partition::Outcome::Unsat => {
                            solver.record_check_result(&Unsat, solver.z3_solver);
                            return Ok(Some(FlatQuery::ProvenUnsat));
                        }
                        partition::Outcome::Candidate(bindings) => 'candidate: {
                            #[cfg(test)]
                            if TEST_EXPIRE_CANDIDATE.replace(false) {
                                z3_timeout::ProbeBudget::expire_for_test();
                            }
                            let Some(query) =
                                (unsafe { solver.build_sat_lowering_probe(&fragment, &lowering, &complete, None)? })
                            else {
                                break 'candidate;
                            };
                            for eq in bindings {
                                if !z3_timeout::continue_probe()? {
                                    break 'candidate;
                                }
                                unsafe { Z3_solver_assert(ctx, query.z3_solver, eq.z3_ast) };
                            }
                            if z3_timeout::continue_probe()? && verified_slice(solver, &query)? {
                                return Ok(Some(FlatQuery::VerifiedSat));
                            }
                        }
                        partition::Outcome::Unknown => (),
                    }
                    Ok(None)
                };
            // 相同位域的自由输入先试取相等的值。附加等式仅存在于独立试片内。
            let (fields, comparisons) = unsafe { field_slice::equalities(self.ctx, &complete)? };
            let dense_fields = !fields.is_empty() && comparisons.saturating_mul(comparisons) >= fragment.nodes;
            let try_proofs = |solver: &mut Self, parallel: bool| -> Result<Option<FlatQuery<'ctx>>, SmtError> {
                let normalize = |solver: &Self| unsafe {
                    let terms: Vec<_> = complete
                        .iter()
                        .map(|&term| lowering.term(term))
                        .chain(lowering.bounds.iter().map(|term| term.z3_ast))
                        .collect();
                    guard_cut::preprocess(solver.ctx, &fragment, &terms)
                };
                let prepared = if parallel && (fragment.may_share_divisor || dense_fields) {
                    let Some(original) = normalize(solver)? else { return Ok(None) };
                    #[cfg(has_bitwuzla)]
                    {
                        let budget = z3_timeout::ProbeBudget::half_remaining();
                        let outcome = unsafe { partition::solve(solver, &fragment, &original, info, &budget)? };
                        if let Some(answer) = finish_partition(solver, outcome)? {
                            return Ok(Some(answer));
                        }
                    }
                    Some(original)
                } else {
                    None
                };
                if !z3_timeout::continue_probe()?
                    || (parallel
                        && z3_timeout::query_deadline().is_some_and(|deadline| Instant::now() >= deadline.until))
                {
                    return Ok(None);
                }
                if !fields.is_empty() {
                    // 见证搜索和守卫反证共用一个线程。平分剩余时间，见证提前结束时
                    // 全部余量仍留给反证；独立整式搜索始终保留原截止时间。
                    let witness_until = z3_timeout::query_deadline()
                        .filter(|_| config.backend == Z3Backend::Bitwuzla)
                        .map(|deadline| {
                            let now = Instant::now();
                            now + deadline.until.saturating_duration_since(now) / 2
                        });
                    let try_witness = |solver: &mut Self, query: &QuerySolver<'ctx>| {
                        if !z3_timeout::continue_probe()? {
                            return Ok(false);
                        }
                        if let Some(until) = witness_until {
                            let remaining = until.saturating_duration_since(Instant::now()).as_millis();
                            if remaining == 0 {
                                return Ok(false);
                            }
                            query.set_timeout_ms(remaining.min(u128::from(u32::MAX)) as u32);
                        }
                        verified_slice(solver, query)
                    };
                    let Some(query) =
                        (unsafe { solver.build_sat_lowering_probe(&fragment, &lowering, &complete, None)? })
                    else {
                        return Ok(None);
                    };
                    for eq in &fields {
                        if !z3_timeout::continue_probe()? {
                            return Ok(None);
                        }
                        unsafe { Z3_solver_assert(ctx, query.z3_solver, eq.z3_ast) };
                    }
                    #[cfg(has_bitwuzla)]
                    let query = {
                        let mut query = query;
                        if config.backend == Z3Backend::Bitwuzla {
                            // 相等关系只在此试片内固定。下次使用时仍须核对实际降低后的断言集。
                            if !z3_timeout::continue_probe()? {
                                return Ok(None);
                            }
                            let (ordered, stable_len) = solver.region_query_complete(assumptions, Some(path_len));
                            let mut stable = Vec::with_capacity(stable_len + fields.len());
                            for term in ordered[..stable_len].iter().copied().chain(fields.iter().map(|eq| eq.z3_ast)) {
                                if !z3_timeout::continue_probe()? {
                                    return Ok(None);
                                }
                                stable.push(unsafe { witness_shadow::owned_ast(solver.ctx, term) });
                            }
                            query.lowering.as_mut().unwrap().incremental = Some(bitwuzla::Incremental {
                                stable,
                                guards: Vec::new(),
                                cache: Cell::new(solver.bitwuzla_trial.take()),
                            });
                        }
                        query
                    };
                    let verified = try_witness(solver, &query)?;
                    #[cfg(has_bitwuzla)]
                    if let Some(trial) = query.lowering.as_ref().and_then(|lowering| lowering.incremental.as_ref()) {
                        solver.bitwuzla_trial = trial.cache.take();
                    }
                    if verified {
                        return Ok(Some(FlatQuery::VerifiedSat));
                    }
                    drop(query);
                    #[cfg(has_bitwuzla)]
                    if bitwuzla::exact_done() {
                        return Ok(None);
                    }
                    // 相同用途的输入未必能取相同值。若已有见证能固定更多独立输入，
                    // 允许保留各自的旧值，重新求解当前目标和所有依赖定义。
                    #[cfg(has_bitwuzla)]
                    if config.backend == Z3Backend::Bitwuzla
                        && path_len < assumptions.len()
                        && witness_until.is_none_or(|until| Instant::now() < until)
                    {
                        let mut targets = assumptions[path_len..].to_vec();
                        targets.extend(original_target.map(|term| term.z3_ast));
                        let locks = solver.input_witness_locks(&complete, &targets)?;
                        if locks.len() > fields.len() && !bitwuzla::exact_done() {
                            let Some(query) =
                                (unsafe { solver.build_sat_lowering_probe(&fragment, &lowering, &complete, None)? })
                            else {
                                return Ok(None);
                            };
                            for eq in locks {
                                if !z3_timeout::continue_probe()? {
                                    return Ok(None);
                                }
                                unsafe { Z3_solver_assert(ctx, query.z3_solver, eq.z3_ast) };
                            }
                            if try_witness(solver, &query)? {
                                return Ok(Some(FlatQuery::VerifiedSat));
                            }
                        }
                        if bitwuzla::exact_done() {
                            return Ok(None);
                        }
                    }
                    // 反证只读取原始前提及枚举编码的界，不能复用加强试片中的附加等式。
                    let original = if let Some(original) = prepared {
                        original
                    } else if let Some(original) = normalize(solver)? {
                        original
                    } else {
                        return Ok(None);
                    };
                    #[cfg(has_bitwuzla)]
                    if bitwuzla::exact_done() {
                        return Ok(None);
                    }
                    // 先反证，再试取共享位域。加强式无解不能交付结论，原式已矛盾时可省去这次搜索。
                    if unsafe { guard_cut::proves_unsat(solver, &fragment, &original, comparisons, info)? } {
                        solver.record_check_result(&Unsat, solver.z3_solver);
                        return Ok(Some(FlatQuery::ProvenUnsat));
                    }
                    #[cfg(has_bitwuzla)]
                    if bitwuzla::exact_done() {
                        return Ok(None);
                    }
                    if let Some(choice) = unsafe { field_slice::shared_choice(&original)? } {
                        let Some(query) = (unsafe {
                            solver.build_sat_lowering_probe(&fragment, &lowering, &complete, Some(choice))?
                        }) else {
                            return Ok(None);
                        };
                        if verified_slice(solver, &query)? {
                            return Ok(Some(FlatQuery::VerifiedSat));
                        }
                    }
                }
                let slice = if matches!(mode, FlatQueryMode::AllowSlices) {
                    let _setup = WorkTimer::start(WorkKind::QuerySetup);
                    let mut conjuncts = unsafe { flatten_connective(ctx, &complete, decl_kind::AND) }
                        .ok_or(SmtError::ProgramStopped)?;
                    let mut largest = Vec::new();
                    let mut selected = 0;
                    for (index, &term) in conjuncts.iter().enumerate() {
                        z3_timeout::check_query()?;
                        if unsafe { rewrite::application(ctx, term) }.is_some_and(|(_, kind)| kind == decl_kind::OR) {
                            let disjuncts = unsafe { flatten_connective(ctx, &[term], decl_kind::OR) }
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
                        largest
                            .sort_by_cached_key(|&term| unsafe { solver.bounded_ast_nodes(vec![term], usize::MAX).0 });
                        Some((conjuncts, largest))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((conjuncts, arms)) = slice {
                    let global_timeout_ms = z3_global_timeout_ms();
                    let started = Instant::now();
                    for arm in arms.into_iter().take(SLICE_ATTEMPTS) {
                        z3_timeout::check_query()?;
                        let remaining = SLICE_TOTAL_BUDGET.saturating_sub(started.elapsed()).as_millis();
                        if remaining == 0 {
                            break;
                        }
                        let query = {
                            let _setup = WorkTimer::start(WorkKind::QuerySetup);
                            let Some(query) = (unsafe {
                                solver.build_sat_lowering_probe(&fragment, &lowering, &conjuncts, Some(arm))?
                            }) else {
                                return Ok(None);
                            };
                            query
                        };
                        query.set_timeout_ms(remaining.min(u128::from(global_timeout_ms.min(SLICE_TIMEOUT_MS))) as u32);
                        if verified_slice(solver, &query)? {
                            return Ok(Some(FlatQuery::VerifiedSat));
                        }
                    }
                }
                Ok(None)
            };
            // 有共同截止时间时，连续试探可能耗尽整式搜索所需的时间。只借用空闲额度，
            // 整式和试探各自保留独立的原生状态，只有当前线程提取并验真模型。
            #[cfg(has_bitwuzla)]
            let parallel = z3_timeout::query_deadline()
                .filter(|_| {
                    (fragment.may_share_divisor || !fields.is_empty())
                        && config.backend == Z3Backend::Bitwuzla
                        && z3_global_timeout_ms() == u32::MAX
                })
                .and_then(|deadline| HEAVY_QUERIES.try_acquire().map(|permit| (deadline, permit)));
            #[cfg(has_bitwuzla)]
            if let Some((deadline, _permit)) = parallel {
                let query = unsafe { self.build_sat_lowering_query(&fragment, &lowering, &complete, None)? };
                let (ordered, stable_len) = self.region_query_complete(assumptions, Some(path_len));
                let mut prefix = self.bitwuzla_prefix.take();
                let result = unsafe {
                    bitwuzla::compete(
                        query.lowering.as_ref().unwrap(),
                        &mut prefix,
                        &ordered[..stable_len],
                        query.z3_solver,
                        deadline.until,
                        info,
                        |roots, finished| {
                            // 原来的快速试探优先，稠密比较在整式仍未决时才切换到进位分区。
                            let start = Instant::now();
                            #[cfg(test)]
                            let start = TEST_EARLY_START.take().unwrap_or(start);
                            let early = z3_timeout::QueryDeadline::new(start, bitwuzla::DELAY, info);
                            if !dense_fields || early.until >= deadline.until || deadline.deferred().is_some() {
                                return try_proofs(self, true);
                            }
                            let fast = {
                                let _budget = z3_timeout::ProbeBudget::until(early);
                                try_proofs(self, true)?
                            };
                            if fast.is_some() || bitwuzla::exact_done() {
                                return Ok(fast);
                            }
                            // 旧试探提前用尽时，由整式完成通知唤醒。不为快查询遍历或复制表达式。
                            let remaining = early.until.saturating_duration_since(Instant::now());
                            if !remaining.is_zero()
                                && finished.recv_timeout(remaining) != Err(std::sync::mpsc::RecvTimeoutError::Timeout)
                            {
                                return Ok(None);
                            }
                            if !z3_timeout::continue_probe()? || Instant::now() >= deadline.until {
                                return Ok(None);
                            }
                            if let Some(permit) = HEAVY_QUERIES.try_acquire() {
                                let root = witness_shadow::owned_ast(self.ctx, sat::conjunction(ctx, roots));
                                let _budget = z3_timeout::ProbeBudget::until(deadline);
                                let outcome = partition::carry(self.ctx, &fragment, &root, info, permit)?;
                                if let Some(answer) = finish_partition(self, outcome)? {
                                    return Ok(Some(answer));
                                }
                            }
                            if remaining.is_zero() && z3_timeout::continue_probe()? && Instant::now() < deadline.until {
                                return try_proofs(self, true);
                            }
                            Ok(None)
                        },
                    )?
                };
                self.bitwuzla_prefix = prefix;
                z3_timeout::check_query()?;
                if Instant::now() >= deadline.until {
                    return Err(z3_timeout::probe_error(
                        SmtOperation::CheckSat,
                        info,
                        ctx,
                        query.z3_solver,
                        &[],
                        deadline.started.elapsed(),
                        Z3TimeoutError::Interrupted(deadline.limit),
                    ));
                }
                match result {
                    bitwuzla::Outcome::Probe(answer) => return Ok(Some(answer)),
                    bitwuzla::Outcome::Exact(Z3_L_FALSE) => {
                        self.record_check_result(&Unsat, self.z3_solver);
                        return Ok(Some(FlatQuery::ProvenUnsat));
                    }
                    bitwuzla::Outcome::Exact(Z3_L_TRUE) => {
                        if sat_model.record_verified_sat(self, &query, &complete, original_target)? {
                            return Ok(Some(FlatQuery::VerifiedSat));
                        }
                    }
                    bitwuzla::Outcome::Exact(other) => panic!("Bitwuzla 整式检查意外结束 {other}"),
                }
            } else if let Some(answer) = try_proofs(self, false)? {
                return Ok(Some(answer));
            }
            #[cfg(not(has_bitwuzla))]
            if let Some(answer) = try_proofs(self, false)? {
                return Ok(Some(answer));
            }
        }
        z3_timeout::check_query()?;
        let solver = {
            let _setup = WorkTimer::start(WorkKind::QuerySetup);
            let mut query = unsafe { self.build_sat_lowering_query(&fragment, &lowering, &complete, None)? };
            query.sat_model = Some(sat_model);
            query
        };
        Ok(Some(FlatQuery::Complete(solver)))
    }

    pub(super) fn query_solver(
        &mut self,
        assumptions: &[Z3_ast],
        path_len: usize,
        snapshot_requested: bool,
    ) -> Result<QuerySolver<'ctx>, SmtError> {
        z3_timeout::check_query()?;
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
                    z3_timeout::check_query()?;
                    let lowered = rewrite::narrow::lower_in_batch(self.ctx, original, &mut domains, |scanned| {
                        reusable.prefix[scanned..].iter().map(|ast| ast.z3_ast)
                    });
                    z3_timeout::check_query()?;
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
                    lowering: None,
                    sat_model: None,
                });
            }
        }

        // 普通BV深路径保留增量学习。数值范围和复杂布尔证明是反例或可行性查询，真实公式显示
        // 首次普通check显著快于增量假设；仍复制全部前提，不弱化证明。
        let independent = config.tactic == Tactic::Default
            && (snapshot_requested || self.floating_point_seen.get())
            && !self.incremental_checks;
        if independent {
            self.copy_query(assumptions)
        } else {
            unsafe { Z3_solver_inc_ref(self.ctx.z3_ctx, self.z3_solver) };
            Ok(QuerySolver { ctx: self.ctx, z3_solver: self.z3_solver, independent, lowering: None, sat_model: None })
        }
    }

    pub(super) fn query_from_assertions(&self, assertions: &[Z3_ast]) -> Result<QuerySolver<'ctx>, SmtError> {
        self.query_from_assertions_in(self.ctx, assertions).ok_or_else(z3_timeout::interrupted_build_error)
    }

    pub(super) fn query_from_assertions_in<'query>(
        &self,
        ctx: &'query Context,
        assertions: &[Z3_ast],
    ) -> Option<QuerySolver<'query>> {
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        self.build_query_from_assertions(ctx, assertions)
    }

    fn build_query_from_assertions<'query>(
        &self,
        ctx: &'query Context,
        assertions: &[Z3_ast],
    ) -> Option<QuerySolver<'query>> {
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
            let partition = target
                .filter(|_| self.ctx.has_unbounded_rewriting())
                .and_then(|goal| finite_domain::singleton::partition_shift(goal, assertions));
            let mut specialized;
            let assertions = if let Some(partition) = &partition {
                specialized = assertions.to_vec();
                let goal = target.unwrap().z3_ast;
                *specialized.iter_mut().find(|term| **term == goal).expect("完整查询必须包含目标") = partition.z3_ast;
                &specialized[..]
            } else {
                assertions
            };
            // 大型入口和整式查询共用后端的数组处理方式。无目标的出口保持原有准入范围。
            let Some(fragment) = sat_lowering_fragment(self.ctx, assertions, target.is_some())? else {
                return Ok(None);
            };
            if !fragment.expanded_reads.is_empty() && fragment.nodes < MIN_DAG_NODES {
                return Ok(None);
            }
            let lowering = EnumLowering::new(self.ctx, assertions, &fragment, &[])?;
            let mut query = self.build_sat_lowering_query(&fragment, &lowering, assertions, None)?;
            query.sat_model = Some(SatLoweringModel { enums: lowering.model, array_indices: fragment.array_indices });
            Ok(Some(query))
        })
    }

    /// 同 Context、同配置和种子，复制完整逻辑式。
    pub(super) fn independent_query(&self, assumptions: &[Z3_ast]) -> Result<QuerySolver<'ctx>, SmtError> {
        let _setup = WorkTimer::start(WorkKind::QuerySetup);
        self.copy_query(assumptions)
    }

    fn copy_query(&self, assumptions: &[Z3_ast]) -> Result<QuerySolver<'ctx>, SmtError> {
        self.with_witness_terms(assumptions, |assertions| self.build_query_from_assertions(self.ctx, assertions))
            .ok_or_else(z3_timeout::interrupted_build_error)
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

    pub(super) unsafe fn bounded_ast_nodes(&self, pending: Vec<Z3_ast>, limit: usize) -> (usize, bool) {
        count_ast_nodes(self.ctx.z3_ctx, pending, |count| count >= limit)
    }
}

unsafe fn count_ast_nodes(ctx: Z3_context, mut pending: Vec<Z3_ast>, stop: impl Fn(usize) -> bool) -> (usize, bool) {
    let mut seen = HashSet::new();
    while let Some(node) = pending.pop() {
        if !seen.insert(node as usize) {
            continue;
        }
        if stop(seen.len()) {
            return (seen.len(), true);
        }
        match Z3_get_ast_kind(ctx, node) {
            AstKind::App => {
                let app = Z3_to_app(ctx, node);
                for i in 0..Z3_get_app_num_args(ctx, app) {
                    pending.push(Z3_get_app_arg(ctx, app, i));
                }
            }
            AstKind::Quantifier => pending.push(Z3_get_quantifier_body(ctx, node)),
            _ => (),
        }
    }
    (seen.len(), false)
}

#[cfg(test)]
pub(super) mod tests {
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
            let query = QuerySolver::lowered(&ctx, fragment.ackermann_pairs, Z3Backend::Cadical, None);
            assert!(rewrite::narrow::assert_all(&ctx, query.z3_solver, &roots));
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
            assert!(witness_shadow::verify_complete_query(&ctx, query.model(), &roots, None));
            let variables = query.lowering.as_ref().unwrap().variables.get();
            assert_eq!(variables, 24, "互补守卫不应占用 SAT 变量");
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
    fn finite_shift_partition_preserves_all_guards_and_mixed_disjunctions() {
        if !backend_child("smt::query::tests::finite_shift_partition_preserves_all_guards_and_mixed_disjunctions") {
            return;
        }
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (mixed, input, output, expected) in [
            (false, 2, 8, Z3_L_TRUE),
            (false, 3, 16, Z3_L_TRUE),
            (false, 2, 16, Z3_L_FALSE),
            (false, 4, 32, Z3_L_FALSE),
            (true, 4, 32, Z3_L_TRUE),
        ] {
            let mut solver = Solver::<B64>::new(&ctx);
            let variable = solver.declare_bitvector(8, info);
            let value = solver.translate_exp(&Exp::Var(variable));
            let bits = |number| Ast::mk_bv_u64(&ctx, 8, number);
            let shift = value.mk_bvadd(&bits(1));
            let other = if mixed { value.mk_eq(&bits(4)) } else { bits(4).mk_eq(&shift) };
            let domain = shift.mk_eq(&bits(3)).mk_or(&other);
            let mut target = domain.mk_and(&bits(1).mk_bvshl(&shift).mk_eq(&bits(output)));
            for _ in 0..160 {
                let flag = solver.declare_const(Ty::Bool, info);
                target = target.mk_and(&solver.translate_exp(&Exp::Var(flag)));
            }
            solver.assert(Exp::Eq(Box::new(Exp::Var(variable)), Box::new(smtlib::bits64(input, 8))));
            let query = solver.sat_lowering_query(Some(&target), &[target.z3_ast]).unwrap().unwrap();
            let terms = native_assertions(&ctx, query.z3_solver);
            assert_eq!(terms.last().unwrap().rewrite_kind(decl_kind::OR), !mixed);
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(expected));
        }
    }

    #[test]
    fn large_obligation_groups_lower_the_complete_guarded_query() {
        if !backend_child("smt::query::tests::large_obligation_groups_lower_the_complete_guarded_query") {
            return;
        }
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        for (blocked, expected) in [(true, Unsat), (false, Sat)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let left = solver.declare_const(Ty::Bool, info);
            let right = solver.declare_const(Ty::Bool, info);
            let prefix = (0..160)
                .map(|_| Exp::Var(solver.declare_const(Ty::Bool, info)))
                .reduce(|earlier, fact| Exp::And(Box::new(earlier), Box::new(fact)))
                .unwrap();
            solver.assert(Exp::Not(Box::new(Exp::Var(left))));
            if blocked {
                solver.assert(Exp::Not(Box::new(Exp::Var(right))));
            }
            let alternatives = Exp::Or(Box::new(Exp::Var(left)), Box::new(Exp::Var(right)));
            let goal = Exp::And(Box::new(prefix), Box::new(alternatives));
            let target = solver.translate_exp(&goal);
            let result = solver.check_sat_with_target(&goal, info, QueryPurpose::ExitObligationGroup, Some(target));
            assert_eq!(result, expected);
            assert_eq!(take_test_obligation_selectors().len(), 0);
            if !blocked {
                assert_eq!(solver.cached_bool_value(&Exp::Var(left)).unwrap(), Some(false));
                assert_eq!(solver.cached_bool_value(&Exp::Var(right)).unwrap(), Some(true));
                assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
            }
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
                    assert!(implies.rewrite_kind(decl_kind::IMPLIES));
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
        let query = source.query_from_assertions(&[]).unwrap();
        let native = query.z3_solver;
        assert_eq!(query.check_arm_error(verifier, &dead, info), Unsat);
        assert_eq!(z3_timeout::last_solver_query(), (native as usize, 1));
        let assertions = native_assertions(&ctx, native);
        assert_eq!(assertions.len(), 2);
        assert!(assertions[0].rewrite_kind(decl_kind::IMPLIES));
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
        let query = solver.query_from_assertions(&[]).unwrap();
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
                assert!(implies.rewrite_kind(decl_kind::IMPLIES));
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

    #[test]
    fn sat_lowering_keeps_pure_boolean_terms() {
        let ctx = Context::new(Config::new());
        let formula = Ast::mk_bool(&ctx, true).mk_and(&Ast::mk_bool(&ctx, false));
        let assertions = [formula.z3_ast];
        unsafe {
            let fragment = sat_lowering_fragment(&ctx, &assertions, true).unwrap().unwrap();
            assert!(fragment.enums.is_empty());
            let lowering = EnumLowering::new(&ctx, &assertions, &fragment, &[]).unwrap();
            assert_eq!(lowering.term(formula.z3_ast), formula.z3_ast);
            assert!(lowering.bounds.is_empty());
            let query = QuerySolver::lowered(&ctx, fragment.ackermann_pairs, Z3Backend::Cadical, None);
            assert!(rewrite::narrow::assert_all(&ctx, query.z3_solver, &assertions));
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()), Ok(Z3_L_FALSE));
        }
    }

    pub(in crate::smt) unsafe fn parse_assertion<'ctx>(ctx: &'ctx Context, input: &CStr) -> Ast<'ctx> {
        let z3 = ctx.z3_ctx;
        // z3-sys 0.5 将 Z3_ast_vector 的返回类型声明成了 Z3_ast。
        let terms =
            Z3_parse_smtlib2_string(z3, input.as_ptr(), 0, ptr::null(), ptr::null(), 0, ptr::null(), ptr::null())
                .cast();
        let terms = sat::AstVector::retain(z3, terms);
        assert_eq!(Z3_ast_vector_size(z3, terms.1), 1);
        witness_shadow::owned_ast(ctx, Z3_ast_vector_get(z3, terms.1, 0))
    }

    unsafe fn lower_assertion<'ctx>(solver: &Solver<'ctx, B64>, assertion: &Ast<'ctx>) -> QuerySolver<'ctx> {
        let assertions = [assertion.z3_ast];
        let fragment = sat_lowering_fragment(solver.ctx, &assertions, true).unwrap().unwrap();
        let lowering = EnumLowering::new(solver.ctx, &assertions, &fragment, &[]).unwrap();
        let mut query = solver.build_sat_lowering_query(&fragment, &lowering, &assertions, None).unwrap();
        query.sat_model = Some(SatLoweringModel { enums: lowering.model, array_indices: fragment.array_indices });
        query
    }

    #[test]
    fn interruptible_timeout_expiry_in_build_sat_lowering_query_returns_deferred_without_panic() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let assertion = unsafe { parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x01))") };
        let assertions = [assertion.z3_ast];
        unsafe {
            let fragment = sat_lowering_fragment(solver.ctx, &assertions, true).unwrap().unwrap();
            let lowering = EnumLowering::new(solver.ctx, &assertions, &fragment, &[]).unwrap();
            let res = z3_timeout::with_interruptible_timeout(Duration::from_nanos(1), || {
                std::thread::sleep(Duration::from_millis(2));
                assert!(!z3_timeout::partition_active(), "soft timeout must not activate partition_active()");
                solver.build_sat_lowering_query(&fragment, &lowering, &assertions, None)
            });
            assert!(
                matches!(res, Err(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. })),
                "expired interruptible timeout in build_sat_lowering_query must return DeferredQuery instead of panicking"
            );
        }
    }

    #[test]
    fn interruptible_全局停止优先于软截止和未知结果() {
        use crate::{error::ExecError, executor::program_control::stop_after_checks};
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(8, SourceLoc::unknown());
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
        let mut model = Model::new(&solver);
        model.set_complete_model(true);
        let eval = z3_timeout::with_interruptible_timeout(Duration::ZERO, || {
            z3_timeout::with_interruptible_timeout(Duration::from_secs(60), || model.get_exp(&Exp::Var(x)))
        });
        assert!(matches!(eval, Err(ExecError::Smt(SmtError::DeferredQuery { .. }))));
        stop_after_checks(0, || {
            let eval = z3_timeout::with_interruptible_timeout(Duration::ZERO, || model.get_exp(&Exp::Var(x)));
            assert!(matches!(eval, Err(ExecError::ProgramStopped)));
            let result = z3_timeout::with_interruptible_query::<()>(Duration::ZERO, || {
                Err(ExecError::Unproven(SmtError::DeferredQuery { source_loc: SourceLoc::unknown(), purpose: "test" }))
            });
            assert!(matches!(result, Err(ExecError::ProgramStopped)));
        });
        assert!(model.get_exp(&Exp::Var(x)).is_ok());
        drop(model);
        stop_after_checks(0, || {
            let result =
                z3_timeout::with_interruptible_timeout(Duration::ZERO, || solver.check_sat(SourceLoc::unknown()));
            assert_eq!(result, SmtResult::Error(SmtError::ProgramStopped));
            // 绕过上面的模型缓存，直接验证原生查询入口。
            let native = z3_timeout::with_interruptible_timeout(Duration::ZERO, || {
                z3_timeout::timeout_Z3_solver_check(ctx.z3_ctx, solver.z3_solver, &[], SourceLoc::unknown())
            });
            assert_eq!(native, Err(z3_timeout::Z3TimeoutError::ProgramStopped));
        });
    }

    #[test]
    fn interruptible_query_converts_soft_program_stopped_into_ok_none() {
        let res = z3_timeout::with_interruptible_query::<()>(Duration::from_millis(5), || {
            Err(crate::error::ExecError::Smt(SmtError::ProgramStopped))
        });
        assert!(matches!(res, Ok(None)), "soft-timeout ProgramStopped must map to Ok(None), got {res:?}");
    }

    #[test]
    fn flat_shared_store_chain_uses_native_arrays_or_declines_expansion() {
        if !backend_child("smt::query::tests::flat_shared_store_chain_uses_native_arrays_or_declines_expansion") {
            return;
        }
        let ctx = Context::new(Config::new());
        let mut text = String::from("(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))");
        let mut stores = String::from("a");
        let mut reads = String::new();
        for i in 0..32 {
            text.push_str(&format!("(declare-const x{i} (_ BitVec 8))"));
            stores = format!("(store {stores} x{i} #x01)");
            reads.push_str(&format!(" (= (select m x{i}) #x01)"));
        }
        let input = CString::new(format!("{text}(assert (let ((m {stores})) (and {reads})))")).unwrap();
        unsafe {
            let root = parse_assertion(&ctx, &input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap();
            if SMT_CONFIG.get().unwrap().backend == Z3Backend::Bitwuzla {
                let fragment = fragment.unwrap();
                assert_eq!(fragment.expanded_reads.len(), 0);
                assert_eq!(fragment.array_indices.len(), 32);
                let lowering = EnumLowering::new(&ctx, &[root.z3_ast], &fragment, &[]).unwrap();
                assert_eq!(lowering.term(root.z3_ast), root.z3_ast);
            } else {
                assert!(fragment.is_none());
            }
        }
    }

    #[test]
    fn flat_reads_over_stores_preserve_aliases_and_last_write() {
        if !backend_child("smt::query::tests::flat_reads_over_stores_preserve_aliases_and_last_write") {
            return;
        }
        let ctx = Context::new(Config::new());
        let cases = [
            ("i", "#x22", Z3_L_TRUE),
            ("i", "#x11", Z3_L_FALSE),
            ("j", "#x11", Z3_L_TRUE),
            ("j", "#x33", Z3_L_FALSE),
            ("k", "#x33", Z3_L_TRUE),
            ("k", "#x22", Z3_L_FALSE),
        ];
        let mut inputs = Vec::new();
        for (index, value, expected) in cases {
            let text = CString::new(format!(
                "(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
                 (declare-const i (_ BitVec 8)) (declare-const j (_ BitVec 8)) (declare-const k (_ BitVec 8))
                 (assert (let ((m (store (store a j #x11) i #x22)))
                    (and (distinct i j k) (= (select a k) #x33) (= (select m {index}) {value})
                         (= (select (store m j #x44) j) #x44))))"
            ))
            .unwrap();
            inputs.push((text, expected));
        }
        for (value, expected) in [("C", Z3_L_TRUE), ("B", Z3_L_FALSE)] {
            let text = CString::new(format!(
                "(declare-datatype E ((A) (B) (C))) (declare-const a (Array E E))
                 (declare-const x E) (declare-const y E)
                 (assert (and (distinct x y) (= (select a y) C)
                              (= (select (store a x B) y) {value}) (= (select (store a x B) x) B)))"
            ))
            .unwrap();
            inputs.push((text, expected));
        }
        for (text, expected) in inputs {
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(Z3_solver_check(ctx.z3_ctx, original.z3_solver), expected);
                let query = lower_assertion(&solver, &root);
                assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), expected);
                if expected == Z3_L_TRUE {
                    let model = query.model();
                    assert!(query.sat_model.as_ref().unwrap().prepare(&ctx, model).unwrap());
                    assert!(witness_shadow::verify_complete_query(&ctx, model, &[root.z3_ast], None));
                }
            }
        }
    }

    fn replay_backend() -> Z3Backend {
        std::env::var_os("ISLA_TEST_BACKEND")
            .map_or_else(Z3Backend::default, |name| name.to_str().unwrap().parse().unwrap())
    }

    #[test]
    #[ignore = "需要通过 ISLA_FLAT_SMT2 指定含完整断言的 SMT-LIB2 导出"]
    fn replay_flat_dump() {
        configure_solver(Tactic::Default, replay_backend());
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let z3 = ctx.z3_ctx;
        let path = CString::new(std::env::var("ISLA_FLAT_SMT2").unwrap()).unwrap();
        unsafe {
            let terms =
                Z3_parse_smtlib2_file(z3, path.as_ptr(), 0, ptr::null(), ptr::null(), 0, ptr::null(), ptr::null())
                    .cast();
            let terms = sat::AstVector::retain(z3, terms);
            let roots: Vec<_> =
                (0..Z3_ast_vector_size(z3, terms.1)).map(|i| Z3_ast_vector_get(z3, terms.1, i)).collect();
            let info = SourceLoc::unknown();
            #[cfg(has_bitwuzla)]
            if std::env::var_os("ISLA_REPLAY_BOOLEAN").is_some() {
                let start = Instant::now();
                let deadline = z3_timeout::QueryDeadline::new(start, Duration::from_secs(600), info);
                z3_timeout::with_query_deadline(deadline, || {
                    let Some(FlatQuery::Complete(query)) =
                        solver.flat_query(&roots, 0, &[], None, info, FlatQueryMode::BooleanProof).unwrap()
                    else {
                        panic!("重放必须进入布尔整式查询")
                    };
                    assert_eq!(query.check_lowered(SmtOperation::CheckSatAssuming, &[], info), Ok(Z3_L_FALSE));
                    assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_FALSE, true)]);
                    eprintln!("布尔整式 Z3 UNSAT，Bitwuzla 已中断，耗时 {:?}", start.elapsed());
                });
                return;
            }
            let query = if std::env::var_os("ISLA_REPLAY_ENTRY").is_some() {
                let target = witness_shadow::owned_ast(&ctx, roots[0]);
                FlatQuery::Complete(solver.sat_lowering_query(Some(&target), &roots).unwrap().expect("应进入入口降低"))
            } else {
                solver.flat_query(&roots, 0, &[], None, info, FlatQueryMode::AllowSlices).unwrap().unwrap()
            };
            match query {
                FlatQuery::ProvenUnsat => eprintln!("反证 UNSAT"),
                FlatQuery::VerifiedSat => eprintln!("验真 SAT"),
                FlatQuery::Complete(q) => {
                    let result = q.check_lowered(SmtOperation::CheckSat, &[], info).unwrap();
                    if result == Z3_L_TRUE {
                        let model = q.model();
                        assert!(q.sat_model.as_ref().unwrap().prepare(&ctx, model).unwrap());
                        assert!(witness_shadow::verify_complete_query(&ctx, model, &roots, None));
                    } else {
                        assert_eq!(result, Z3_L_FALSE);
                    }
                    eprintln!("完整检查 {result:?}");
                }
            }
        }
    }

    // 超时文件可能已经把数组读改写为函数应用。按输入 DAG 的实际应用数配置 Ackermann 化。
    #[test]
    #[ignore = "需要通过 ISLA_UNSAT_SMT2 指定一份已知不可满足的 SMT-LIB2 导出"]
    fn replay_unsat_dump() {
        replay_dump(false);
    }

    #[test]
    #[ignore = "需要通过 ISLA_UNSAT_SMT2 指定一份可由守卫反证的 SMT-LIB2 导出"]
    fn replay_guard_cut_dump() {
        replay_dump(true);
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_candidate_keeps_bound_free_for_complete_query() {
        if !default_tactic_child("smt::query::tests::partition_candidate_keeps_bound_free_for_complete_query") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        // 比较表没有单调性，两种方向在表里都可满足。原式只有一个方向可满足。
        for (left, right, expected) in [("x", "next", Z3_L_FALSE), ("next", "x", Z3_L_TRUE)] {
            let input = CString::new(format!(
                "(declare-const n (_ BitVec 8)) (declare-const x (_ BitVec 8)) (declare-const b (_ BitVec 8))
                 (define-fun d () (_ BitVec 8) (bvshl #x01 n))
                 (define-fun limit () (_ BitVec 8) (bvmul #x04 b))
                 (define-fun next () (_ BitVec 8) (bvadd x #x04))
                 (assert (and (bvule n #x01) (bvule x #x7f)
                    (= (bvurem x d) #x00) (= (bvurem next d) #x00)
                    (bvule limit {left}) (not (bvule limit {right}))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &input);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let partition::Outcome::Candidate(bindings) =
                    partition::solve(&solver, &fragment, &root, info, &z3_timeout::ProbeBudget::half_remaining())
                        .unwrap()
                else {
                    panic!("放宽式必须给出候选输入")
                };
                let query = lower_assertion(&solver, &root);
                let mut inputs = Vec::new();
                for binding in bindings {
                    let app = rewrite::ast_as_app_unchecked(ctx.z3_ctx, binding.z3_ast);
                    let term = Z3_get_app_arg(ctx.z3_ctx, app, 0);
                    inputs.push(CStr::from_ptr(Z3_ast_to_string(ctx.z3_ctx, term)).to_str().unwrap().to_owned());
                    Z3_solver_assert(ctx.z3_ctx, query.z3_solver, binding.z3_ast);
                }
                inputs.sort();
                assert_eq!(inputs, ["x"]);
                assert_eq!(query.check_probe(SmtOperation::CheckSat, info, &[]), Ok(expected));
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_covers_implicit_shift_domain_without_guard() {
        if !default_tactic_child("smt::query::tests::partition_covers_implicit_shift_domain_without_guard") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        for (condition, expected) in [
            ("(not (= (bvurem (bvadd x d) d) #x00))", true),
            ("(not (= (bvurem (bvadd x #x01) d) #x00))", false),
            ("(= (bvurem (bvadd x #x01) d) #x00)", false),
        ] {
            let input = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const n (_ BitVec 8))
                 (define-fun d () (_ BitVec 8) (bvshl #x01 n))
                 (assert (and (bvule n #x01) (= (bvurem x d) #x00) {condition}))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &input);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                assert_eq!(
                    lower_assertion(&solver, &root)
                        .check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown())
                        .unwrap(),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(
                    matches!(
                        partition::solve(
                            &solver,
                            &fragment,
                            &root,
                            SourceLoc::unknown(),
                            &z3_timeout::ProbeBudget::half_remaining()
                        )
                        .unwrap(),
                        partition::Outcome::Unsat
                    ),
                    expected,
                    "{condition}"
                );
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_shares_truncated_bounds_only_when_high_bits_match() {
        if !default_tactic_child("smt::query::tests::partition_shares_truncated_bounds_only_when_high_bits_match") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        for (high, expected) in [("#x0", true), ("#x1", false)] {
            let input = CString::new(format!(
                "(declare-const tag (_ BitVec 2)) (declare-const gate Bool)
                 (declare-const bound (_ BitVec 8)) (declare-const x (_ BitVec 4))
                 (declare-const y (_ BitVec 4)) (declare-const top (_ BitVec 4)) (declare-const a Bool) (declare-const b Bool)
                 (define-fun narrow () (_ BitVec 4) (bvmul #x4 ((_ extract 3 0) bound)))
                 (define-fun wide () (_ BitVec 8) (bvmul #x04 bound))
                 (define-fun word () (_ BitVec 4) (bvxor (bvnot x) y))
                 (assert (and (or (= tag #b00) (= tag #b10)) (ite (or gate (= tag #b00)) a b)
                    (= ((_ extract 7 4) wide) #x0)
                    (= top {high}) (bvule wide (concat top word)) (not (bvule narrow word))
                    (or a (bvule wide (concat top (bvnot word))))
                    (or a (bvule narrow (bvnot word)))))"
            )).unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &input);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, solver.query_from_assertions(&[root.z3_ast]).unwrap().z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(
                    matches!(
                        partition::solve(
                            &solver,
                            &fragment,
                            &root,
                            SourceLoc::unknown(),
                            &z3_timeout::ProbeBudget::half_remaining()
                        )
                        .unwrap(),
                        partition::Outcome::Unsat
                    ),
                    expected
                );
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_checks_every_case_and_only_refutes() {
        if !default_tactic_child("smt::query::tests::partition_checks_every_case_and_only_refutes") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        for (index, (condition, expected)) in [
            ("(and (bvule limit (bvadd word #x01)) (not (bvule limit (bvadd word #x03))))", false),
            ("(and (bvule limit (bvadd word #x01)) (not (bvule limit (bvadd word #x03))) (bvule word #x10))", false),
            ("(and (bvule limit (concat high #b00)) (not (bvule limit (concat high #b01))))", true),
            ("(and (bvule (concat high #b01) limit) (not (bvule (concat high #b11) limit)))", true),
            ("(and (bvule (concat high #b00) limit) (not (bvule (concat high #b01) limit)))", false),
            ("(and (= high #b111111) (not (bvule (concat high #b11) limit)) (bvule (concat (bvxor high high) #b00) limit))", false),
        ]
        .into_iter()
        .enumerate()
        {
            let selector = if index == 0 || index == 5 {
                "(bvule (ite (or gate (= tag #b00)) (bvadd word #x01) (bvadd word #x02)) word)"
            } else {
                "(bvule (ite (or gate (= tag #b00)) word (bvadd word #x01)) #x10)"
            };
            let input = CString::new(format!(
                "(declare-const tag (_ BitVec 2)) (declare-const gate Bool)
                (declare-const bound (_ BitVec 8)) (declare-const source (_ BitVec 8)) (declare-const mask (_ BitVec 8))
                (define-fun word () (_ BitVec 8) (bvxor source mask))
                (define-fun high () (_ BitVec 6) ((_ extract 5 0) word))
                (define-fun limit () (_ BitVec 8) (bvmul #x04 bound))
                (assert (and (or (= tag #b00) (= tag #b10) (= tag #b11))
                    {selector} {condition}))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &input);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                assert_eq!(
                    matches!(partition::solve(&solver, &fragment, &root, SourceLoc::unknown(), &z3_timeout::ProbeBudget::half_remaining()).unwrap(), partition::Outcome::Unsat),
                    expected,
                    "{condition}"
                );
            }
        }
    }

    #[cfg(has_bitwuzla)]
    fn carry_formula<'ctx>(ctx: &'ctx Context, last: &str) -> Ast<'ctx> {
        // a 为奇数。低三位只有取 7 时加 2 才会进位，最后一格同时要求 tag = 2。
        let input = CString::new(format!(
            "(declare-const x (_ BitVec 8)) (declare-const tag (_ BitVec 2))
             (declare-const choice (_ BitVec 1)) (declare-const p Bool) (declare-const q Bool)
             (define-fun a () (_ BitVec 8) (bvadd x (ite (= choice #b0) #x03 #x01)))
             (define-fun y () (_ BitVec 8) (bvadd a #x02))
             (assert (and (not (= ((_ extract 0 0) a) #b0))
                          (or (= tag #b00) (or (= tag #b01) (= tag #b10)))
                          (or (and {} (= tag #b10) (= ((_ extract 2 0) a) #b111))
                              (and (= tag #b00) (= ((_ extract 7 3) y) ((_ extract 7 3) a))
                                   (bvult ((_ extract 2 0) y) ((_ extract 2 0) a))))))",
            last
        ))
        .unwrap();
        unsafe { parse_assertion(ctx, &input) }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn carry_after_dense_divisor_window() {
        if !default_tactic_child("smt::query::tests::carry_after_dense_divisor_window") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let root = carry_formula(&ctx, "false");
        let mut input = String::from("(declare-const n (_ BitVec 8)) (define-fun d () (_ BitVec 8) (bvshl #x01 n))");
        let mut clauses = String::from("(= (bvurem n d) #x00) (= (bvurem (bvadd n #x02) d) #x00)");
        for i in 0..MIN_DAG_NODES / 2 {
            input.push_str(&format!("(declare-const v{i} (_ BitVec 9))"));
            clauses.push_str(&format!(" (bvule ((_ extract 7 0) v{i}) n)"));
        }
        let input = CString::new(format!("{input}(assert (and {clauses}))")).unwrap();
        let extra = unsafe { parse_assertion(&ctx, &input) };
        let mut terms: Vec<_> = root.rewrite_args().iter().map(|a| a.z3_ast).collect();
        terms.push(extra.z3_ast);
        let fragment = unsafe { sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap() };
        assert!(fragment.may_share_divisor);
        let (fields, comparisons) = unsafe { field_slice::equalities(&ctx, &terms).unwrap() };
        assert_eq!((fields.len(), comparisons), (MIN_DAG_NODES / 2 - 2, MIN_DAG_NODES / 2 + 1));
        // 固定窗口起点，模拟早期试探已耗尽预算。整式等试探结束再启动。
        assert_eq!(bitwuzla::DELAY, Duration::from_secs(5));
        TEST_EARLY_START.set(Some(Instant::now() - bitwuzla::DELAY));
        let (release, start) = std::sync::mpsc::channel();
        bitwuzla::TEST_START_SEARCH.set(Some(start));
        bitwuzla::TEST_AFTER_PROBE.set(Some(release));
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(30), info);
        let answer = z3_timeout::with_query_deadline(deadline, || {
            solver.flat_query(&terms, 0, &[], None, info, FlatQueryMode::AllowSlices).unwrap()
        });
        assert_eq!(partition::TEST_GRID.take(), (2, 3));
        assert!(matches!(answer, Some(FlatQuery::ProvenUnsat)));
        assert_eq!(HEAVY_QUERIES.active(), 0);
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn carry_resamples_constant_sum() {
        if !default_tactic_child("smt::query::tests::carry_resamples_constant_sum") {
            return;
        }
        // 换样发生在断言基项定义之前，此时只有一条局部前提。
        z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|ctx, solver| unsafe {
            assert_eq!(Z3_ast_vector_size(ctx, Z3_solver_get_assertions(ctx, solver)), 1);
        })));
        // 首个局部模型选择零，重取样必须选择 x。原式只有选择零时才有见证。
        check_carry_grid(
            "(ite (= choice #b0) #x00 x)",
            "(not (= ((_ extract 0 0) a) #b0))",
            "(= choice #b0)",
            Some((3, true)),
        );
        assert!(z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.take().is_none());
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn carry_splits_parity_and_excludes_unreachable_rows() {
        if !default_tactic_child("smt::query::tests::carry_splits_parity_and_excludes_unreachable_rows") {
            return;
        }
        for (arm, sat) in
            [("false", false), ("(= ((_ extract 2 0) a) #b110)", true), ("(= ((_ extract 2 0) a) #b111)", true)]
        {
            check_carry_grid("x", "(not (= a #x04))", arm, Some((6, sat)));
        }
        // 偶数组的中间一行只含低三位为 4 的值。若放宽前提后仍保留该行，就会得到伪候选。
        check_carry_grid(
            "x",
            "(not (= ((_ extract 2 0) a) #b100))",
            "(= ((_ extract 2 0) a) (concat ((_ extract 0 0) tag) #b00))",
            Some((5, false)),
        );
        // 偶数组能证明选择器为 1，奇数组无法证明。不能只交付偶数组的反证。
        check_carry_grid(
            "(bvadd x (ite (= choice #b0) #x00 #x02))",
            "(not (and (= ((_ extract 0 0) a) #b0) (= choice #b0)))",
            "(= choice #b0)",
            None,
        );
    }

    #[cfg(has_bitwuzla)]
    fn check_carry_grid(addend: &str, premise: &str, arm: &str, expected: Option<(usize, bool)>) {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        // 加 4 和加 2 把低三位分成三段。加 2 后低位回绕且高位不变的分支恒假。
        let input = CString::new(format!(
            "(declare-const x (_ BitVec 8)) (declare-const tag (_ BitVec 2))
             (declare-const choice (_ BitVec 1)) (declare-const p Bool) (declare-const q Bool)
             (define-fun a () (_ BitVec 8) (bvadd {addend} #x03))
             (define-fun y () (_ BitVec 8) (bvadd a #x02))
             (define-fun z () (_ BitVec 8) (bvadd a #x04))
             (assert (and {premise} (or (= tag #b00) (= tag #b01))
                          (or (and {arm} (or p q) (= tag #b01))
                              (and (= tag #b00) (= ((_ extract 7 3) z) ((_ extract 7 3) a))
                                   (= ((_ extract 7 3) y) ((_ extract 7 3) a))
                                   (bvult ((_ extract 2 0) y) ((_ extract 2 0) a))))))"
        ))
        .unwrap();
        let root = unsafe { parse_assertion(&ctx, &input) };
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(20), info);
        z3_timeout::with_query_deadline(deadline, || unsafe {
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let outcome = partition::carry(&ctx, &fragment, &root, info, HEAVY_QUERIES.try_acquire().unwrap()).unwrap();
            assert_eq!(HEAVY_QUERIES.active(), 0);
            let Some((rows, sat)) = expected else {
                assert_eq!(partition::TEST_GRID.take(), (0, 0));
                assert!(matches!(outcome, partition::Outcome::Unknown));
                return;
            };
            assert_eq!(partition::TEST_GRID.take(), (rows, 2), "{premise} {arm}");
            if !sat {
                assert!(matches!(outcome, partition::Outcome::Unsat));
                return;
            }
            let partition::Outcome::Candidate(locks) = outcome else { panic!("遗漏可满足分支 {arm}") };
            let solver = Solver::<B64>::new(&ctx);
            let exact = lower_assertion(&solver, &root);
            for lock in locks {
                Z3_solver_assert(ctx.z3_ctx, exact.z3_solver, lock.z3_ast);
            }
            assert_eq!(exact.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
            assert!(witness_shadow::verify_complete_query(&ctx, exact.model(), &[root.z3_ast], None));
        });
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn carry_partition_requires_every_cell() {
        if !default_tactic_child("smt::query::tests::carry_partition_requires_every_cell") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        // None 表示全部反证，Some 记录唯一可满足格化简后剩余的自由输入数。
        // 后两次把原始加数也暴露在边界上。任一固定的选择器猜测都会漏掉其中一个见证。
        for (last, expected_locks) in [
            ("false", None),
            ("true", Some(0)),
            ("(or p q)", Some(2)),
            ("(= ((_ extract 2 0) x) (concat tag #b0))", Some(0)),
            ("(= ((_ extract 2 0) x) (concat #b1 tag))", Some(1)),
        ] {
            let root = carry_formula(&ctx, last);
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(20), info);
            z3_timeout::with_query_deadline(deadline, || unsafe {
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let outcome =
                    partition::carry(&ctx, &fragment, &root, info, HEAVY_QUERIES.try_acquire().unwrap()).unwrap();
                assert_eq!(partition::TEST_GRID.take(), (2, 3));
                assert_eq!(HEAVY_QUERIES.active(), 0);
                let Some(expected_locks) = expected_locks else {
                    assert!(matches!(outcome, partition::Outcome::Unsat));
                    return;
                };
                let exact = lower_assertion(&solver, &root);
                if expected_locks == 0 {
                    // 消去等式后已无输入可固定，单独核对原式仍有见证。
                    assert!(matches!(outcome, partition::Outcome::Unknown));
                } else {
                    let partition::Outcome::Candidate(locks) = outcome else {
                        panic!("最后一格必须产生候选，条件为 {last}")
                    };
                    assert_eq!(locks.len(), expected_locks);
                    for lock in locks {
                        Z3_solver_assert(ctx.z3_ctx, exact.z3_solver, lock.z3_ast);
                    }
                }
                assert_eq!(exact.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
                assert!(witness_shadow::verify_complete_query(&ctx, exact.model(), &[root.z3_ast], None));
            });
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn carry_partition_joins_canceled_cells() {
        use crate::executor::program_control::{CheckScope, ProgramControl};
        if !default_tactic_child("smt::query::tests::carry_partition_joins_canceled_cells") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let root = carry_formula(&ctx, "false");
        for stop in [false, true] {
            let _control = ProgramControl::install();
            let _checks = CheckScope::enter(true);
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(20), info);
            bitwuzla::TEST_GRID_START.set(Some(Box::new(move || {
                assert_eq!(HEAVY_QUERIES.active(), 2);
                if stop {
                    assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
                } else {
                    sat::TEST_EXPIRED.set(deadline.until).unwrap();
                }
            })));
            let result = z3_timeout::with_query_deadline(deadline, || unsafe {
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                partition::carry(&ctx, &fragment, &root, info, HEAVY_QUERIES.try_acquire().unwrap())
            });
            assert!(bitwuzla::TEST_GRID_START.take().is_none());
            if stop {
                assert!(matches!(result, Err(SmtError::ProgramStopped)));
            } else {
                assert!(matches!(result, Ok(partition::Outcome::Unknown)));
            }
            assert_eq!(HEAVY_QUERIES.active(), 0);
        }
    }

    #[cfg(has_bitwuzla)]
    fn partition_formula<'ctx>(ctx: &'ctx Context, size: usize, winner: &str) -> Ast<'ctx> {
        // limit 为 4 的倍数，两次比较不可能同时成立。保留自由布尔量，
        // 让每个分区都实际经过比较表和求解器，避免常量折叠掩盖漏查。
        let arms = (0..size).map(|i| format!("(= tag #x{i:x})")).collect::<Vec<_>>().join(" ");
        let input = CString::new(format!(
            "(declare-const tag (_ BitVec 4)) (declare-const peer Bool)
             (declare-const bound (_ BitVec 8)) (declare-const word (_ BitVec 8))
             (define-fun high () (_ BitVec 6) ((_ extract 5 0) word))
             (declare-const flag Bool) (declare-const x Bool) (declare-const y Bool)
             (define-fun limit () (_ BitVec 8) (bvmul #x04 bound))
             (assert (and (or {arms})
                          (ite (or peer (= tag #x0)) x y)
                          (or {winner} flag)
                          (or (not flag) (and (bvule limit (concat high #b00))
                                              (not (bvule limit (concat high #b01)))))))"
        ))
        .unwrap();
        unsafe { parse_assertion(ctx, &input) }
    }

    #[cfg(has_bitwuzla)]
    fn check_partition_winner(winner: &str, probes: u64) {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let root = partition_formula(&ctx, 9, winner);
        let info = SourceLoc::unknown();
        unsafe {
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            assert_eq!(lower_assertion(&solver, &root).check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
            z3_timeout::enable_native_check_count();
            assert!(matches!(
                partition::solve(&solver, &fragment, &root, info, &z3_timeout::ProbeBudget::half_remaining()),
                Ok(partition::Outcome::Unknown)
            ));
            assert_eq!(z3_timeout::native_check_count(), probes);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_only_last_arm_is_sat() {
        if default_tactic_child("smt::query::tests::partition_only_last_arm_is_sat") {
            check_partition_winner("(and (= tag #x8) (not peer))", 10);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn partition_only_true_peer_is_sat() {
        if default_tactic_child("smt::query::tests::partition_only_true_peer_is_sat") {
            check_partition_winner("(and (= tag #x1) peer)", 2);
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    fn partition_candidate_timeout_continues_without_field_pairs() {
        if !default_tactic_child("smt::query::tests::partition_candidate_timeout_continues_without_field_pairs") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut input = String::from(
            "(declare-const n (_ BitVec 8)) (declare-const x (_ BitVec 8))
            (define-fun d () (_ BitVec 8) (bvshl #x01 n))",
        );
        for index in 0..MIN_DAG_NODES {
            input.push_str(&format!("(declare-const p{index} Bool)"));
        }
        input.push_str(
            "(assert (and (bvule n #x01) (bvule (bvmul x x) #x64) (= (bvurem x d) #x00)
            (= (bvurem (bvadd x #x04) d) #x00) (or p0 p1 p2 p3 p4 p5 p6 p7)",
        );
        for index in 8..MIN_DAG_NODES {
            input.push_str(&format!(" p{index}"));
        }
        input.push_str("))");
        let root = unsafe { parse_assertion(&ctx, &CString::new(input).unwrap()) };
        let terms = [root.z3_ast];
        let (fields, comparisons) = unsafe { field_slice::equalities(&ctx, &terms).unwrap() };
        assert_eq!((fields.len(), comparisons), (0, 0));
        for (expire_before_build, expected_queries) in [(true, 3), (false, 4)] {
            let mut solver = Solver::<B64>::new(&ctx);
            let (release, start) = std::sync::mpsc::channel();
            bitwuzla::TEST_START_SEARCH.set(Some(start));
            bitwuzla::TEST_AFTER_PROBE.set(Some(release));
            TEST_EXPIRE_CANDIDATE.set(expire_before_build);
            if !expire_before_build {
                z3_timeout::TEST_AFTER_MODEL_EVAL.set(Some(Box::new(|success| {
                    assert!(success);
                    z3_timeout::ProbeBudget::expire_for_test();
                })));
            }
            let before = z3_timeout::test_query_count();
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(30), info);
            let answer = z3_timeout::with_query_deadline(deadline, || {
                solver.flat_query(&terms, 0, &[], None, info, FlatQueryMode::AllowSlices).unwrap()
            });
            assert!(!TEST_EXPIRE_CANDIDATE.get(), "无位域配对也应生成分区候选");
            assert!(z3_timeout::TEST_AFTER_MODEL_EVAL.take().is_none());
            assert!(!z3_timeout::partition_active());
            assert_eq!(z3_timeout::test_query_count() - before, expected_queries, "候选到期后仍应检查析取试片");
            assert!(matches!(answer, Some(FlatQuery::VerifiedSat)));
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    fn interrupt_partition(exact_wins: bool) {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let root = partition_formula(&ctx, 3, "(and (= tag #x2) (not peer))");
        let terms = [root.z3_ast];
        let info = SourceLoc::unknown();
        unsafe {
            let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
            let exact = lower_assertion(&solver, &root);
            let lowering = EnumLowering::new(&ctx, &terms, &fragment, &[]).unwrap();
            let witness = lower_assertion(&solver, &root);
            assert_eq!(witness.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
            let before = z3_timeout::path_smt_stats();
            let (release, start) = std::sync::mpsc::channel();
            bitwuzla::TEST_START_SEARCH.set(Some(start));
            z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
            // 未启用整场检查时也须逐节点代入。首次原生化简登记后，
            // 或立即放行整式，或等分区局部限时到期再放行整式。
            assert!(!program_control::checks_enabled());
            sat::TEST_RELEASES.set(Default::default());
            let mut release = Some(release);
            if exact_wins {
                z3_timeout::TEST_ON_ARM.set(release.take());
            }
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(2), info);
            let calls = AST_SIMPLIFY_CALLS.get();
            let result = z3_timeout::with_query_deadline(deadline, || {
                bitwuzla::compete(
                    exact.lowering.as_ref().unwrap(),
                    &mut None,
                    &[],
                    exact.z3_solver,
                    deadline.until,
                    info,
                    |_, _| {
                        let budget = z3_timeout::ProbeBudget::half_remaining();
                        let proof = partition::solve(&solver, &fragment, &root, info, &budget);
                        let canceled = bitwuzla::exact_done();
                        assert_eq!(budget.next_group(Instant::now()), Ok(false));
                        if canceled {
                            assert!(solver.build_sat_lowering_probe(&fragment, &lowering, &terms, None)?.is_none());
                        }
                        // 分区已被取消或局部限时已到，完整试片的模型求值也必须停止。
                        let verified = witness_shadow::verify_complete_query(&ctx, witness.model(), &terms, None);
                        let copied = witness_shadow::verify_complete_query(&ctx, witness.model(), &[], None);
                        if let Some(release) = release {
                            release.send(()).unwrap();
                        }
                        assert!(matches!(proof, Ok(partition::Outcome::Unknown)));
                        assert!(!verified);
                        assert!(!copied, "即使没有待求值项，也必须中止复制");
                        assert_eq!(canceled, exact_wins);
                        Ok(None::<()>)
                    },
                )
            });
            assert!(!z3_timeout::TEST_WAIT_FOR_WATCHDOG.get());
            assert_eq!(AST_SIMPLIFY_CALLS.get() - calls, 1);
            assert_eq!(sat::TEST_RELEASES.take().goals, 0, "取消后不能再进入策略预处理");
            assert!(matches!(result, Ok(bitwuzla::Outcome::Exact(Z3_L_TRUE))));
            assert!(deadline.started.elapsed() < if exact_wins { deadline.limit / 2 } else { deadline.limit });
            assert_eq!(z3_timeout::path_smt_stats().timeouts, before.timeouts);
            assert!(witness_shadow::verify_complete_query(&ctx, exact.model(), &terms, None));
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    fn partition_cancellation_preserves_exact_result() {
        if default_tactic_child("smt::query::tests::partition_cancellation_preserves_exact_result") {
            interrupt_partition(true);
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    fn partition_local_timeout_preserves_exact_result() {
        if default_tactic_child("smt::query::tests::partition_local_timeout_preserves_exact_result") {
            interrupt_partition(false);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    #[ignore = "需要通过 ISLA_UNSAT_SMT2 指定一份分区反证导出"]
    fn replay_partition_dump() {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let input = CString::new(std::fs::read(std::env::var_os("ISLA_UNSAT_SMT2").unwrap()).unwrap()).unwrap();
        unsafe {
            let root = parse_assertion(&ctx, &input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let normalized = guard_cut::preprocess(&ctx, &fragment, &[root.z3_ast]).unwrap().unwrap();
            assert!(matches!(
                partition::solve(
                    &solver,
                    &fragment,
                    &normalized,
                    SourceLoc::unknown(),
                    &z3_timeout::ProbeBudget::half_remaining()
                )
                .unwrap(),
                partition::Outcome::Unsat
            ));
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    #[ignore = "需要通过 ISLA_UNSAT_SMT2 指定一份完整查询导出"]
    fn replay_partition_race() {
        replay_race(false);
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    #[ignore = "需要通过 ISLA_SAT_SMT2 指定一份可满足的完整查询导出"]
    fn replay_sat_partition_race() {
        replay_race(true);
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    fn replay_race(sat: bool) {
        let path = if sat { "ISLA_SAT_SMT2" } else { "ISLA_UNSAT_SMT2" };
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let input = CString::new(std::fs::read(std::env::var_os(path).unwrap()).unwrap()).unwrap();
        let root = unsafe { parse_assertion(&ctx, &input) };
        let info = SourceLoc::unknown();
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(600), info);
        z3_timeout::with_query_deadline(deadline, || {
            let answer = solver.flat_query(&[root.z3_ast], 0, &[], None, info, FlatQueryMode::AllowSlices).unwrap();
            eprintln!("完整查询耗时 {:?}，进位网格 {:?}", deadline.started.elapsed(), partition::TEST_GRID.get());
            assert_eq!(HEAVY_QUERIES.active(), 0);
            if sat {
                assert!(matches!(answer, Some(FlatQuery::VerifiedSat)));
            } else {
                assert!(matches!(answer, Some(FlatQuery::ProvenUnsat)));
            }
        });
    }

    fn replay_dump(guard_proof: bool) {
        let path = CString::new(std::env::var("ISLA_UNSAT_SMT2").unwrap()).unwrap();
        let backend = replay_backend();
        configure_solver(Tactic::Default, backend);
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        unsafe {
            let terms =
                Z3_parse_smtlib2_file(z3, path.as_ptr(), 0, ptr::null(), ptr::null(), 0, ptr::null(), ptr::null())
                    .cast();
            let terms = sat::AstVector::retain(z3, terms);
            let roots: Vec<_> =
                (0..Z3_ast_vector_size(z3, terms.1)).map(|i| Z3_ast_vector_get(z3, terms.1, i)).collect();
            // 与独立回放器一致，输入上下文在应用策略前不引入新鲜声明。
            let mut pending = roots.clone();
            let mut seen = ahash::AHashSet::new();
            let mut counts = ahash::AHashMap::<Z3_ast, u64>::new();
            let mut pairs = 0;
            while let Some(term) = pending.pop() {
                if !seen.insert(term) {
                    continue;
                }
                let (app, kind) = rewrite::application(z3, term).unwrap();
                let arity = Z3_get_app_num_args(z3, app);
                let key = if kind == decl_kind::SELECT {
                    Some(Z3_get_app_arg(z3, app, 0))
                } else if kind == decl_kind::UNINTERPRETED && arity > 0 {
                    Some(Z3_func_decl_to_ast(z3, Z3_get_app_decl(z3, app)))
                } else {
                    None
                };
                if let Some(key) = key {
                    let count = counts.entry(key).or_default();
                    pairs += *count;
                    *count += 1;
                }
                pending.extend((0..arity).map(|i| Z3_get_app_arg(z3, app, i)));
            }
            if guard_proof {
                // 导出的数组可能已变为函数。沿用整式回放的配对计数，并避开输入中的已有常量。
                let fragment = SatLoweringFragment {
                    nodes: seen.len(),
                    may_share_divisor: false,
                    enums: HashSet::new(),
                    ackermann_pairs: pairs,
                    array_indices: Vec::new(),
                    string_constants: seen,
                    functions: ahash::AHashSet::new(),
                    expanded_reads: ahash::AHashMap::new(),
                };
                let solver = Solver::<B64>::new(&ctx);
                let (_, comparisons) = field_slice::equalities(&ctx, &roots).unwrap();
                let root = guard_cut::preprocess(&ctx, &fragment, &roots).unwrap().unwrap();
                assert!(guard_cut::proves_unsat(&solver, &fragment, &root, comparisons, SourceLoc::unknown()).unwrap());
                eprintln!("UNSAT {backend:?} pairs={pairs} comparisons={comparisons}");
                return;
            }
            let query = QuerySolver::lowered(&ctx, pairs, backend, None);
            for root in roots {
                Z3_solver_assert(z3, query.z3_solver, root);
            }
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()), Ok(Z3_L_FALSE));
            eprintln!(
                "UNSAT {backend:?} pairs={pairs} variables={}",
                query.lowering.as_ref().map_or(0, |l| l.variables.get())
            );
        }
    }

    #[test]
    fn native_goal_loading_stops_before_preprocessing() {
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let ctx = Context::new(config);
        let term = Ast::mk_bool(&ctx, true);
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            for assumptions in [true, false] {
                unsafe {
                    let query = QuerySolver::lowered(&ctx, 0, backend, None);
                    let terms = [term.z3_ast; 257];
                    if !assumptions {
                        for &term in &terms {
                            Z3_solver_assert(ctx.z3_ctx, query.z3_solver, term);
                        }
                    }
                    let before = query.resource_budget().unwrap().before;
                    let lowering = query.lowering.as_ref().unwrap();
                    let result = program_control::stop_after_checks(1, || {
                        lowering.check(query.z3_solver, if assumptions { &terms } else { &[] }, None, true)
                    });
                    assert_eq!(result, Z3_L_UNDEF);
                    assert_eq!(query.resource_budget().unwrap().before, before, "装入中断不应启动预处理");
                }
            }
        }
    }

    #[test]
    fn native_preprocessing_obeys_rlimit() {
        let info = SourceLoc::unknown();
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            for (limit, expected) in [("1", 2), ("1000", 1001)] {
                let mut config = Config::new();
                config.set_param_value("rlimit", limit);
                let ctx = Context::new(config);
                unsafe {
                    let query = QuerySolver::lowered(&ctx, 0, backend, None);
                    let formula = parse_assertion(
                        &ctx,
                        c"(declare-const x (_ BitVec 64)) (assert (bvugt (bvmul x x) (_ bv1 64)))",
                    );
                    Z3_solver_assert(ctx.z3_ctx, query.z3_solver, formula.z3_ast);
                    let budget = query.resource_budget().unwrap();
                    assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_UNDEF));
                    let after = proof_profile::resource_count(&ctx, query.z3_solver).unwrap();
                    assert_eq!(after - budget.before, expected, "{backend:?}");
                    let SmtError::Z3ResourceExhausted(failure) = query.failure(info, Duration::ZERO, Some(budget))
                    else {
                        panic!("预处理应耗尽资源");
                    };
                    assert_eq!(failure.reason, "max. resource limit exceeded");
                    assert_eq!(query.lowering.as_ref().unwrap().variables.get(), 0);
                }
            }
        }
    }

    #[test]
    fn native_preprocessing_keeps_model_with_sufficient_rlimit() {
        let mut config = Config::new();
        config.set_param_value("rlimit", "1000000");
        let ctx = Context::new(config);
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            unsafe {
                let query = QuerySolver::lowered(&ctx, 0, backend, None);
                let formula = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))");
                Z3_solver_assert(ctx.z3_ctx, query.z3_solver, formula.z3_ast);
                assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()), Ok(Z3_L_TRUE));
                assert!(witness_shadow::verify_complete_query(&ctx, query.model(), &[formula.z3_ast], None));
            }
        }
    }

    #[test]
    fn native_preprocessing_obeys_global_timeout() {
        if !default_tactic_child("smt::query::tests::native_preprocessing_obeys_global_timeout") {
            return;
        }
        let info = SourceLoc::unknown();
        for (global, local, rlimit) in
            [("1", None, None), ("1", Some("60000"), None), ("60000", Some("1"), None), ("1", None, Some("1000000"))]
        {
            global_set_param_value("timeout", global);
            for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
                let mut config = Config::new();
                if let Some(local) = local {
                    config.set_param_value("timeout", local);
                }
                if let Some(limit) = rlimit {
                    config.set_param_value("rlimit", limit);
                }
                let ctx = Context::new(config);
                unsafe {
                    let query = QuerySolver::lowered(&ctx, 0, backend, None);
                    let formula = parse_assertion(
                        &ctx,
                        c"(declare-const x (_ BitVec 64)) (assert (bvugt (bvmul x x) (_ bv1 64)))",
                    );
                    Z3_solver_assert(ctx.z3_ctx, query.z3_solver, formula.z3_ast);
                    assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_UNDEF));
                    let SmtError::Z3Timeout(Z3Timeout::Native(failure)) = query.failure(info, Duration::ZERO, None)
                    else {
                        panic!("预处理应超时");
                    };
                    assert_eq!(failure.reason, "timeout");
                    assert_eq!(failure.limit, Some(Duration::from_millis(1)));
                    assert_eq!(query.lowering.as_ref().unwrap().variables.get(), 0);
                }
            }
        }
    }

    #[test]
    fn native_timeout_clears_cancellation_with_a_small_rlimit() {
        let mut config = Config::new();
        config.set_param_value("rlimit", "1");
        let ctx = Context::new(config);
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            let query = unsafe { QuerySolver::lowered(&ctx, 0, backend, None) };
            query.set_timeout_ms(10);
            z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
            assert_eq!(query.check_probe(SmtOperation::CheckSat, SourceLoc::unknown(), &[]), Ok(Z3_L_UNDEF));
            assert_eq!(query.lowering.as_ref().unwrap().reason.get(), "timeout");
        }
    }

    #[test]
    fn local_sat_probe_budget_does_not_count_as_a_query_timeout() {
        let ctx = Context::new(Config::new());
        for backend in [Z3Backend::Cadical, Z3Backend::Kissat] {
            let query = unsafe { QuerySolver::lowered(&ctx, 0, backend, None) };
            let before = z3_timeout::path_smt_stats();
            query.set_timeout_ms(0);
            assert_eq!(query.check_probe(SmtOperation::CheckSat, SourceLoc::unknown(), &[]), Ok(Z3_L_UNDEF));
            let after = z3_timeout::path_smt_stats();
            assert_eq!(after.calls, before.calls + 1);
            assert_eq!(after.timeouts, before.timeouts);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_races_only_complete_queries_with_assumptions() {
        if !default_tactic_child("smt::query::tests::bitwuzla_qfabv_races_only_complete_queries_with_assumptions") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        unsafe {
            let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))");
            Z3_solver_assert(ctx.z3_ctx, query.z3_solver, root.z3_ast);
            let opposite = root.mk_not();
            let assumptions = [opposite.z3_ast];
            bitwuzla::TEST_RACE_NOW.set(true);
            assert_eq!(query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions), Ok(Z3_L_FALSE));
            assert!(bitwuzla::TEST_Z3_RESULTS.take().is_empty());
            bitwuzla::TEST_RACE_NOW.set(true);
            assert_eq!(query.check_lowered(SmtOperation::CheckSatAssuming, &assumptions, info), Ok(Z3_L_FALSE));
            assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_FALSE, true)]);
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_retries_after_full_admission() {
        if !crate::run_in_test_process(concat!(module_path!(), "::bitwuzla_qfabv_retries_after_full_admission")) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        unsafe {
            let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))");
            Z3_solver_assert(ctx.z3_ctx, query.z3_solver, root.z3_ast);
            let opposite = root.mk_not();
            let mut permits: Vec<_> = (0..HEAVY_QUERY_CAPACITY).map(|_| HEAVY_QUERIES.try_acquire().unwrap()).collect();
            let permit = permits.pop().unwrap();
            let (waiting, ready) = std::sync::mpsc::channel();
            TEST_ADMISSION_WAITING.set(Some(waiting));
            bitwuzla::TEST_RACE_NOW.set(true);
            std::thread::scope(|scope| {
                scope.spawn(move || {
                    // 等首次申请确实失败再归还一份额度，不依赖线程调度顺序。
                    ready.recv_timeout(Duration::from_secs(5)).unwrap();
                    drop(permit);
                });
                let answer =
                    query.check_lowered(SmtOperation::CheckSatAssuming, &[opposite.z3_ast], SourceLoc::unknown());
                assert_eq!(answer, Ok(Z3_L_FALSE));
                assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_FALSE, true)]);
            });
            assert_eq!(HEAVY_QUERIES.active(), HEAVY_QUERY_CAPACITY - 1);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_deadline_during_export_skips_z3_check() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::bitwuzla_qfabv_deadline_during_export_skips_z3_check"
        )) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        unsafe {
            let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))");
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(60), info);
            bitwuzla::TEST_RACE_NOW.set(true);
            bitwuzla::TEST_AFTER_EXPORT.set(Some(Box::new(move || {
                sat::TEST_EXPIRED.set(deadline.until).unwrap();
                z3_timeout::probe_interrupt()();
            })));
            let result = z3_timeout::with_query_deadline(deadline, || {
                query.check_lowered(SmtOperation::CheckSatAssuming, &[root.z3_ast], info)
            });
            assert_eq!(result, Err(Z3TimeoutError::Interrupted(deadline.limit)));
            assert!(bitwuzla::TEST_AFTER_EXPORT.take().is_none());
            assert!(bitwuzla::TEST_Z3_RESULTS.take().is_empty());
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_deadline_cancels_both_searches() {
        if crate::run_in_test_process(concat!(module_path!(), "::bitwuzla_qfabv_deadline_cancels_both_searches")) {
            check_qfabv_stop(None);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_first_sigint_cancels_both_searches() {
        if crate::run_in_test_process(concat!(module_path!(), "::bitwuzla_qfabv_first_sigint_cancels_both_searches")) {
            check_qfabv_stop(Some(|| {
                assert_eq!(unsafe { libc::raise(libc::SIGINT) }, 0);
                assert_eq!(program_control::reason(), Some("SIGINT"));
            }));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_qfabv_internal_stop_cancels_both_searches() {
        if crate::run_in_test_process(concat!(module_path!(), "::bitwuzla_qfabv_internal_stop_cancels_both_searches")) {
            check_qfabv_stop(Some(program_control::cancel_internal));
        }
    }

    #[cfg(has_bitwuzla)]
    fn check_qfabv_stop(stop_program: Option<fn()>) {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        unsafe {
            let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            let hard = parse_assertion(
                &ctx,
                c"(declare-const x (_ BitVec 128)) (declare-const y (_ BitVec 128))
                (assert (and (bvugt x (_ bv1 128)) (bvugt y (_ bv1 128))
                (= (bvmul ((_ zero_extend 128) x) ((_ zero_extend 128) y))
                   (_ bv170141183460469231731687303715884105727 256))))",
            );
            // 子进程的保险限时只负责报告死锁。触发停止不依赖墙钟或线程调度速度。
            libc::alarm(30);
            let control = program_control::ProgramControl::install();
            let checks = program_control::CheckScope::enter(true);
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(60), info);
            let expire = z3_timeout::probe_interrupt();
            let (started, ready) = std::sync::mpsc::channel();
            bitwuzla::TEST_RACE_STARTED.replace(Some(started));
            bitwuzla::TEST_RACE_NOW.set(true);
            let mut clock = 0;
            assert_eq!(libc::pthread_getcpuclockid(libc::pthread_self(), &mut clock), 0);
            std::thread::scope(|scope| {
                scope.spawn(move || {
                    // Bitwuzla 已进入终止回调，Z3 已到达 FFI 入口。再等调用线程实际
                    // 消耗 CPU，避免在线程刚要进入 Z3 时提前发出停止信号。
                    ready.recv().unwrap();
                    ready.recv().unwrap();
                    let cpu = || {
                        let mut value = std::mem::zeroed();
                        assert_eq!(libc::clock_gettime(clock, &mut value), 0);
                        Duration::new(value.tv_sec as u64, value.tv_nsec as u32)
                    };
                    let start = cpu();
                    while cpu() - start < Duration::from_millis(5) {
                        std::thread::yield_now();
                    }
                    if let Some(stop) = stop_program {
                        stop();
                    } else {
                        sat::TEST_EXPIRED.set(deadline.until).unwrap();
                        expire();
                    }
                });
                let check = || query.check_lowered(SmtOperation::CheckSatAssuming, &[hard.z3_ast], info);
                if stop_program.is_some() {
                    assert_eq!(check(), Err(Z3TimeoutError::ProgramStopped));
                } else {
                    assert_eq!(
                        z3_timeout::with_query_deadline(deadline, check),
                        Err(Z3TimeoutError::Interrupted(deadline.limit))
                    );
                }
            });
            assert_eq!(bitwuzla::TEST_Z3_RESULTS.take(), vec![(Z3_L_UNDEF, true)]);
            drop(checks);
            drop(control);
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
            libc::alarm(0);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_native_timeouts_use_the_termination_callback() {
        if !default_tactic_child("smt::query::tests::bitwuzla_native_timeouts_use_the_termination_callback") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let info = SourceLoc::unknown();
        for (global, local) in [("60000", "100"), ("100", "60000"), ("100", "0")] {
            global_set_param_value("timeout", global);
            let mut config = Config::new();
            config.set_param_value("timeout", local);
            let ctx = Context::new(config);
            let solver = Solver::<B64>::new(&ctx);
            let formula =
                unsafe { parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))") };
            let query = unsafe { lower_assertion(&solver, &formula) };
            let lowering = query.lowering.as_ref().expect("原生时限不得切换到 Z3");
            sat::TEST_WAIT_FOR_DEADLINE.set(true);
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_UNDEF));
            assert!(!sat::TEST_WAIT_FOR_DEADLINE.get());
            assert_eq!(lowering.timeout.get(), Some(Duration::from_millis(100)));
            assert_eq!(lowering.reason.get(), "timeout");
            assert!(lowering.model.borrow().is_none());
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_compete_releases_uncached_session_before_trim() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::bitwuzla_compete_releases_uncached_session_before_trim"
        )) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        for probe in [None, Some(())] {
            let mut cache = None;
            let query = unsafe { QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None) };
            *memory_reclaim::TEST_RECLAIM_EVENTS.lock().unwrap() = Some(Vec::new());
            let answer = unsafe {
                Z3_solver_assert(ctx.z3_ctx, query.z3_solver, Z3_mk_false(ctx.z3_ctx));
                bitwuzla::compete(
                    query.lowering.as_ref().unwrap(),
                    &mut cache,
                    &[],
                    query.z3_solver,
                    Instant::now() + Duration::from_secs(30),
                    SourceLoc::unknown(),
                    |_, _| Ok(probe),
                )
                .unwrap()
            };
            assert!(matches!(
                (probe, answer),
                (None, bitwuzla::Outcome::Exact(Z3_L_FALSE)) | (Some(()), bitwuzla::Outcome::Probe(()))
            ));
            assert!(cache.is_none());
            let events = memory_reclaim::TEST_RECLAIM_EVENTS.lock().unwrap().take().unwrap();
            assert_eq!(events, ["session", "bitwuzla::compete"]);
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_compete_skips_only_whole_replay_under_pressure() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::bitwuzla_compete_skips_only_whole_replay_under_pressure"
        )) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        crate::log::set_flags(crate::log::MEMORY);
        for (budget_mb, bytes, sessions, samples) in
            [(1, 2 * 1024 * 1024, 1, 1), (1, 0, 2, 1), (0, 2 * 1024 * 1024, 2, 0)]
        {
            let mut config = Config::new();
            config.solver_options.memory.budget_mb = budget_mb;
            let ctx = Context::new(config);
            let mut solver = Solver::<B64>::new(&ctx);
            let info = SourceLoc::unknown();
            let premises: Vec<_> = (0..MIN_DAG_NODES)
                .map(|_| {
                    let var = solver.declare_const(Ty::Bool, info);
                    solver.translate_exp(&Exp::Var(var))
                })
                .collect();
            let stable: Vec<_> = premises.iter().map(|term| term.z3_ast).collect();
            let goal = premises[0].mk_not();
            memory_reclaim::TEST_ESTIMATED_BYTES.set(Some(bytes));
            let before = bitwuzla::TEST_SESSIONS.get();
            let (release, gate) = std::sync::mpsc::channel();
            bitwuzla::TEST_START_SEARCH.set(Some(gate));
            unsafe {
                let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
                assert!(rewrite::narrow::assert_all(&ctx, query.z3_solver, &stable));
                Z3_solver_assert(ctx.z3_ctx, query.z3_solver, goal.z3_ast);
                memory_reclaim::TEST_SAMPLES.set(0);
                *memory_reclaim::TEST_RECLAIM_EVENTS.lock().unwrap() = Some(Vec::new());
                let mut cache = None;
                let answer = bitwuzla::compete(
                    query.lowering.as_ref().unwrap(),
                    &mut cache,
                    &stable,
                    query.z3_solver,
                    Instant::now() + Duration::from_secs(30),
                    info,
                    |_, finished| {
                        assert_eq!(memory_reclaim::TEST_SAMPLES.get(), samples);
                        // 若已启动整式重放，等它完成再放行增量搜索，避免重放在创建会话前被撤销。
                        if HEAVY_QUERIES.active() == 1 {
                            finished.recv_timeout(Duration::from_secs(5)).unwrap();
                        }
                        release.send(()).unwrap();
                        Ok(None::<()>)
                    },
                )
                .unwrap();
                assert!(matches!(answer, bitwuzla::Outcome::Exact(Z3_L_FALSE)));
                // 退出时宿主堆回收仍需独立判断一次水位。
                assert_eq!(memory_reclaim::TEST_SAMPLES.get(), samples + 1);
                let events = memory_reclaim::TEST_RECLAIM_EVENTS.lock().unwrap().take().unwrap();
                if sessions == 1 {
                    assert!(cache.is_some());
                    assert_eq!(events, ["bitwuzla::compete"]);
                } else {
                    assert!(cache.is_none());
                    assert_eq!(events, ["session", "session", "bitwuzla::compete"]);
                }
            }
            assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, sessions);
            assert_eq!(HEAVY_QUERIES.active(), 0);
        }
        memory_reclaim::TEST_ESTIMATED_BYTES.set(None);
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_whole_query_can_finish_before_incremental_search() {
        if !default_tactic_child("smt::query::tests::bitwuzla_whole_query_can_finish_before_incremental_search") {
            return;
        }
        check_bitwuzla_race(0);
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_incremental_search_cancels_whole_translation() {
        if !default_tactic_child("smt::query::tests::bitwuzla_incremental_search_cancels_whole_translation") {
            return;
        }
        check_bitwuzla_race(1);
    }

    #[cfg(has_bitwuzla)]
    fn check_bitwuzla_race(blocked: usize) {
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        z3_timeout::enable_native_check_count();
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let mut premises: Vec<_> = (0..MIN_DAG_NODES)
            .map(|i| {
                let input = solver.declare_bitvector(32, info);
                solver.translate_exp(&Exp::Eq(Box::new(Exp::Var(input)), Box::new(smtlib::bits64(i as u64, 32))))
            })
            .collect();
        // 整式线程还要独立重建数组、函数、带索引的算子和超过 64 位的字面量。
        premises.push(unsafe {
            parse_assertion(
                &ctx,
                c"(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
                  (declare-fun f ((_ BitVec 8)) (_ BitVec 128))
                  (assert (and (= a ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x12))
                    (= (f (select a #x03)) #x123456789abcdef0123456789abcdef0)
                    (= ((_ extract 15 8) (f #x12)) #xde)))",
            )
        });
        let both = premises[0].mk_and(&premises[1]);
        let opposite = both.mk_not();
        let stable: Vec<_> = premises.iter().map(|a| a.z3_ast).collect();
        let mut prefix = None;
        for (goal, expected) in [(&both, Z3_L_TRUE), (&opposite, Z3_L_FALSE)] {
            let mut roots = stable.clone();
            roots.push(goal.z3_ast);
            unsafe {
                let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
                for &root in &roots {
                    Z3_solver_assert(ctx.z3_ctx, query.z3_solver, root);
                }
                let (release, start) = std::sync::mpsc::channel();
                let (notify, done) = std::sync::mpsc::channel();
                bitwuzla::TEST_RACE.set(Some((blocked, notify, start)));
                let checks = z3_timeout::native_check_count();
                let until = Instant::now() + Duration::from_secs(30);
                let answer = bitwuzla::compete(
                    query.lowering.as_ref().unwrap(),
                    &mut prefix,
                    &stable,
                    query.z3_solver,
                    until,
                    info,
                    |_, _| {
                        done.recv().unwrap();
                        assert!(bitwuzla::exact_done());
                        release.send(()).unwrap();
                        Ok(None::<()>)
                    },
                )
                .unwrap();
                assert!(matches!(answer, bitwuzla::Outcome::Exact(actual) if actual == expected));
                assert_eq!(z3_timeout::path_smt_stats().timeouts, 0);
                if blocked == 1 {
                    assert_eq!(z3_timeout::native_check_count() - checks, 1, "已取消的整式不得开始搜索");
                    assert!(prefix.is_some());
                }
                if expected == Z3_L_TRUE {
                    assert!(witness_shadow::verify_complete_query(&ctx, query.model(), &roots, None));
                }
                assert!(!bitwuzla::exact_done());
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_incremental_search_retracts_goals_and_replaced_premises() {
        if !default_tactic_child("smt::query::tests::bitwuzla_incremental_search_retracts_goals_and_replaced_premises")
        {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        unsafe {
            let base = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (bvult x #x10))");
            let inclusive = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (bvule x #x0f))");
            let target = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x07))");
            let other = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #xff))");
            let reversed = base.mk_not();
            let before = bitwuzla::TEST_SESSIONS.get();
            let mut prefix = None;
            for (premise, goal, expected, sessions) in [
                (&base, &target, Z3_L_TRUE, 1),
                (&base, &other, Z3_L_FALSE, 1),
                (&base, &target, Z3_L_TRUE, 1),
                (&reversed, &other, Z3_L_TRUE, 2),
                (&reversed, &target, Z3_L_FALSE, 2),
                (&inclusive, &target, Z3_L_TRUE, 3),
                (&inclusive, &other, Z3_L_FALSE, 3),
            ] {
                let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
                let roots = [premise.z3_ast, goal.z3_ast];
                assert!(rewrite::narrow::assert_all(&ctx, query.z3_solver, &roots));
                let until = Instant::now() + Duration::from_secs(30);
                let answer = bitwuzla::compete(
                    query.lowering.as_ref().unwrap(),
                    &mut prefix,
                    &[premise.z3_ast],
                    query.z3_solver,
                    until,
                    info,
                    |_, _| Ok(None::<()>),
                )
                .unwrap();
                assert!(matches!(answer, bitwuzla::Outcome::Exact(actual) if actual == expected));
                if expected == Z3_L_TRUE {
                    assert!(witness_shadow::verify_complete_query(&ctx, query.model(), &roots, None));
                }
                assert_eq!(bitwuzla::TEST_SESSIONS.get() - before, sessions);
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    #[should_panic(expected = "补全求解模型必须得到具体值")]
    fn bitwuzla_exact_completion_after_model_eval_failure_preserves_invariant() {
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        let info = SourceLoc::unknown();
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(30), info);
        unsafe {
            let exact = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            Z3_solver_assert(z3, exact.z3_solver, Z3_mk_true(z3));
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            let model = witness_shadow::ModelCopy { ctx: &ctx, model };
            // 排序是合法 AST，但不能作为表达式求值。让 Z3 返回错误而不终止进程。
            let sort = Z3_sort_to_ast(z3, Z3_mk_bool_sort(z3));
            Z3_set_error_handler(z3, None);
            let (failed, start) = std::sync::mpsc::channel();
            bitwuzla::TEST_START_SEARCH.set(Some(start));
            z3_timeout::TEST_AFTER_MODEL_EVAL.set(Some(Box::new(move |success| {
                assert!(!success);
                assert_eq!(Z3_get_error_code(z3), ErrorCode::InvalidArg);
                // 失败后才放行整式，等中断落在尚未注销的调用槽上。
                failed.send(()).unwrap();
                while !z3_timeout::watchdog_canceled(z3) {
                    assert!(deadline.started.elapsed() < Duration::from_secs(5));
                    std::thread::yield_now();
                }
                assert!(bitwuzla::exact_done());
            })));
            z3_timeout::with_query_deadline(deadline, || {
                bitwuzla::compete(
                    exact.lowering.as_ref().unwrap(),
                    &mut None,
                    &[],
                    exact.z3_solver,
                    deadline.until,
                    info,
                    |_, _| {
                        let _ = completed_model_ast(z3, model.model, sort);
                        Ok(None::<()>)
                    },
                )
            })
            .unwrap();
        }
    }

    #[cfg(all(has_bitwuzla, feature = "smt-thread-interrupt"))]
    #[test]
    fn bitwuzla_exact_search_cancels_guard_calls_and_preserves_the_context() {
        if !default_tactic_child(
            "smt::query::tests::bitwuzla_exact_search_cancels_guard_calls_and_preserves_the_context",
        ) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let solver = Solver::<B64>::new(&ctx);
        unsafe {
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x17))");
            let terms = [root.z3_ast];
            let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
            let exact = lower_assertion(&solver, &root);
            let core_query = solver.query_from_assertions(&terms).unwrap();
            let opposite = root.mk_not();
            let assumptions = [opposite.z3_ast];
            let check = || core_query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions);
            let core = || z3_timeout::assumption_core(ctx.z3_ctx, core_query.z3_solver, &assumptions, info);
            let hard = parse_assertion(
                &ctx,
                c"(declare-const a (_ BitVec 128)) (declare-const b (_ BitVec 128))
                (assert (= (bvmul ((_ zero_extend 128) a) ((_ zero_extend 128) b))
                    #x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed))",
            );
            let native = solver.query_from_assertions(&[hard.z3_ast]).unwrap();
            for operation in ["预处理", "取核", "检查", "补全模型", "直接模型求值"] {
                assert_eq!(check(), Ok(Z3_L_FALSE));
                let before = z3_timeout::path_smt_stats();
                let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(4), info);
                let (armed, start) = std::sync::mpsc::channel();
                bitwuzla::TEST_START_SEARCH.set(Some(start));
                z3_timeout::TEST_ON_ARM.set(Some(armed));
                z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
                let result = z3_timeout::with_query_deadline(deadline, || {
                    bitwuzla::compete(
                        exact.lowering.as_ref().unwrap(),
                        &mut None,
                        &[],
                        exact.z3_solver,
                        deadline.until,
                        info,
                        |_, _| {
                            match operation {
                                "预处理" => assert!(guard_cut::preprocess(&ctx, &fragment, &terms)?.is_none()),
                                "取核" => assert_eq!(core(), Ok(None)),
                                "补全模型" => {
                                    let model = Z3_mk_model(ctx.z3_ctx);
                                    Z3_model_inc_ref(ctx.z3_ctx, model);
                                    let prepared = complete_model_asts(&ctx, model, std::slice::from_ref(&root));
                                    Z3_model_dec_ref(ctx.z3_ctx, model);
                                    assert!(matches!(prepared, Err(ModelPreparationError::ProbeCanceled)));
                                }
                                "直接模型求值" => {
                                    let model = Z3_mk_model(ctx.z3_ctx);
                                    Z3_model_inc_ref(ctx.z3_ctx, model);
                                    let mut out = std::ptr::null_mut();
                                    let evaluated = z3_timeout::timeout_Z3_model_eval(
                                        ctx.z3_ctx,
                                        model,
                                        root.z3_ast,
                                        true,
                                        &mut out,
                                        info,
                                    );
                                    Z3_model_dec_ref(ctx.z3_ctx, model);
                                    assert_eq!(evaluated, Ok(None));
                                }
                                "检查" => {
                                    z3_timeout::TEST_EXPECT_CHECK_CANCELED.set(true);
                                    assert_eq!(native.check_probe(SmtOperation::CheckSat, info, &[])?, Z3_L_UNDEF);
                                    assert!(!z3_timeout::TEST_EXPECT_CHECK_CANCELED.get());
                                }
                                _ => unreachable!(),
                            }
                            Ok(None::<()>)
                        },
                    )
                });
                assert!(matches!(result, Ok(bitwuzla::Outcome::Exact(Z3_L_TRUE))), "{operation}不应覆盖整式结论");
                assert!(deadline.started.elapsed() < Duration::from_secs(2));
                assert_eq!(z3_timeout::path_smt_stats().timeouts, before.timeouts);
                assert!(!z3_timeout::TEST_WAIT_FOR_WATCHDOG.get());
                assert!(witness_shadow::verify_complete_query(&ctx, exact.model(), &terms, None));
                let mut evaluated = std::ptr::null_mut();
                assert_eq!(
                    z3_timeout::timeout_Z3_model_eval(
                        ctx.z3_ctx,
                        exact.model(),
                        root.z3_ast,
                        true,
                        &mut evaluated,
                        info
                    ),
                    Ok(Some(true))
                );
                assert_eq!(Z3_get_bool_value(ctx.z3_ctx, evaluated), Z3_L_TRUE);
                assert_eq!(check(), Ok(Z3_L_FALSE));
                assert_eq!(core().unwrap(), Some(ahash::AHashSet::from_iter(assumptions)));
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_parallel_search_releases_the_peer_after_proof_error_and_unwind() {
        if !default_tactic_child(
            "smt::query::tests::bitwuzla_parallel_search_releases_the_peer_after_proof_error_and_unwind",
        ) {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let info = SourceLoc::unknown();
        let ctx = Context::new(Config::new());
        unsafe {
            let query = QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            let lowering = query.lowering.as_ref().unwrap();
            let root = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x7f))");
            Z3_solver_assert(ctx.z3_ctx, query.z3_solver, root.z3_ast);
            let until = Instant::now() + Duration::from_secs(30);
            let race = |probe: fn() -> Result<Option<()>, SmtError>| {
                bitwuzla::compete(lowering, &mut None, &[], query.z3_solver, until, info, |_, _| probe())
            };
            assert!(matches!(race(|| Ok(Some(()))), Ok(bitwuzla::Outcome::Probe(()))));
            assert!(matches!(race(|| Err(SmtError::ProgramStopped)), Err(SmtError::ProgramStopped)));
            let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| race(|| panic!("模拟试探中断"))));
            assert!(panic.is_err());
            assert!(matches!(race(|| Ok(None)), Ok(bitwuzla::Outcome::Exact(Z3_L_TRUE))));
            assert!(witness_shadow::verify_complete_query(&ctx, query.model(), &[root.z3_ast], None));
            Z3_solver_assert(ctx.z3_ctx, query.z3_solver, root.mk_not().z3_ast);
            assert!(matches!(race(|| Ok(None)), Ok(bitwuzla::Outcome::Exact(Z3_L_FALSE))));
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_FALSE));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_rejects_native_resource_limits() {
        if !default_tactic_child("smt::query::tests::bitwuzla_rejects_native_resource_limits") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        for (global, local) in [("0", "17"), ("23", "0")] {
            global_set_param_value("rlimit", global);
            let mut config = Config::new();
            config.set_param_value("rlimit", local);
            let ctx = Context::new(config);
            let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                QuerySolver::lowered(&ctx, 0, Z3Backend::Bitwuzla, None);
            }))
            .expect_err("必须拒绝 rlimit");
            assert_eq!(failure.downcast_ref::<&str>(), Some(&"Bitwuzla 不支持 Z3 的 rlimit 资源计数"));
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_rejects_multi_index_arrays() {
        if !default_tactic_child("smt::query::tests::bitwuzla_rejects_multi_index_arrays") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        for input in [
            c"(declare-const a (Array Bool Bool Bool))
              (assert (distinct (select a true true) (select a true false)))",
            c"(declare-const a (Array Bool Bool Bool))
              (assert (= (store a true false true) a))",
            c"(declare-const a (Array Bool Bool Bool)) (declare-const b (Array Bool Bool Bool))
              (assert (distinct a b))",
        ] {
            unsafe {
                let formula = parse_assertion(&ctx, input);
                assert!(sat_lowering_fragment(&ctx, &[formula.z3_ast], true).unwrap().is_none(), "{input:?}");
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_negated_singleton_distinct_is_unsat() {
        if !default_tactic_child("smt::query::tests::bitwuzla_negated_singleton_distinct_is_unsat") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        unsafe {
            let formula = parse_assertion(&ctx, c"(declare-const x Bool) (assert (not (distinct x)))");
            assert!(formula.rewrite_args()[0].rewrite_kind(decl_kind::DISTINCT));
            let empty = witness_shadow::owned_ast(&ctx, Z3_mk_distinct(ctx.z3_ctx, 0, ptr::null()));
            for assertion in [formula, empty.mk_not()] {
                let query = lower_assertion(&solver, &assertion);
                assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()), Ok(Z3_L_FALSE));
                assert!(query.lowering.as_ref().unwrap().model.borrow().is_none());
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_stops_and_reuses_a_deep_shared_query() {
        if !default_tactic_child("smt::query::tests::bitwuzla_stops_and_reuses_a_deep_shared_query") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let sym = solver.declare_const(Ty::Bool, info);
        let leaf = solver.translate_exp(&Exp::Var(sym));
        let formula = (0..8192).fold(leaf.clone(), |term, _| term.mk_or(&term));
        let query = unsafe { lower_assertion(&solver, &formula) };
        let backend = query.lowering.as_ref().unwrap();
        assert!(backend.model.borrow().is_none());
        program_control::stop_after_checks(100, || {
            assert_eq!(
                query.check_lowered(SmtOperation::CheckSatAssuming, &[formula.z3_ast], info),
                Err(Z3TimeoutError::ProgramStopped)
            );
        });
        assert!(query.lowering.as_ref().unwrap().model.borrow().is_none());
        assert_eq!(
            query.check_lowered(SmtOperation::CheckSatAssuming, &[formula.z3_ast, leaf.mk_not().z3_ast], info),
            Ok(Z3_L_FALSE)
        );
        assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], info), Ok(Z3_L_TRUE));
        query.record_result(&mut solver, &Sat).unwrap();
        assert_eq!(Model::new(&solver).get_var(sym).unwrap().unwrap_exp(), Exp::Bool(true));
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_restores_bitvectors_arrays_and_functions() {
        if !default_tactic_child("smt::query::tests::bitwuzla_restores_bitvectors_arrays_and_functions") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new_seeded(&ctx, 113);
        for (input, expected) in [
            (
                c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const p Bool)
              (assert (and (= x #xf6) (= y #x03) p (or (not p) (xor p false)) (=> p (distinct x y #x00))
              (= (ite p x y) #xf6) (= (bvneg x) #x0a) (= (bvadd x y) #xf9) (= (bvsub x y) #xf3)
              (= (bvmul x y) #xe2) (= (bvudiv x y) #x52) (= (bvurem x y) #x00)
              (= (bvsdiv x y) #xfd) (= (bvsrem x y) #xff) (= (bvsmod x y) #x02)
              (= (bvudiv x #x00) #xff) (= (bvsdiv x #x00) #x01) (= (bvurem x #x00) x)
              (= (bvand x y) #x02) (= (bvor x y) #xf7) (= (bvxor x y) #xf5) (= (bvnot x) #x09)
              (= (bvnand x y) #xfd) (= (bvnor x y) #x08) (= (bvxnor x y) #x0a)
              (= (bvashr x y) #xfe) (= (bvlshr x y) #x1e) (= (bvshl x y) #xb0)
              (bvult y x) (bvule y x) (bvugt x y) (bvuge x y) (bvslt x y) (bvsle x y) (bvsgt y x) (bvsge y x)
              (= (concat x y) #xf603) (= ((_ extract 5 2) x) #xd) (= ((_ repeat 2) x) #xf6f6)
              (= ((_ sign_extend 8) x) #xfff6) (= ((_ zero_extend 8) x) #x00f6)
              (= ((_ rotate_left 2) x) #xdb) (= ((_ rotate_right 2) x) #xbd)
              (= (ext_rotate_left x y) #xb7) (= (ext_rotate_right x y) #xde)
              (= (bvredor x) #b1) (= (bvredand x) #b0) (= (bvcomp x y) #b0)))",
                Z3_L_TRUE,
            ),
            (
                c"(declare-const x (_ BitVec 129))
              (assert (= x (_ bv340282366920938463463374607431768211457 129)))",
                Z3_L_TRUE,
            ),
            (c"(declare-const x (_ BitVec 8)) (assert (and (= (bvadd x #x01) #x00) (bvult x #xff)))", Z3_L_FALSE),
            (
                c"(declare-datatype E ((A) (B) (C))) (declare-fun f ((_ BitVec 8)) E)
               (assert (distinct (f #x01) A B C))",
                Z3_L_FALSE,
            ),
            (
                c"(declare-const words (Array (_ BitVec 61) (_ BitVec 64)))
              (assert (and (= (select words (_ bv512 61)) #x7766554433221100)
                (= (select words (_ bv513 61)) #xffeeddccbbaa9988)
                (= ((_ extract 79 48) (concat (select words (_ bv513 61)) (select words (_ bv512 61)))) #x99887766)
                (= (select (store words (_ bv512 61) #x0123456789abcdef) (_ bv513 61)) #xffeeddccbbaa9988)))",
                Z3_L_TRUE,
            ),
            (
                c"(declare-const a (Array Bool Bool)) (declare-const b (Array Bool Bool))
               (assert (and (select a true) (not (select a false)) (= a b)))",
                Z3_L_TRUE,
            ),
            (
                c"(declare-datatype E ((A) (B) (C))) (declare-const e E)
              (declare-const a (Array E E)) (declare-fun f (E (_ BitVec 8)) E)
              (declare-fun g ((_ BitVec 8)) Bool)
              (assert (and (= e B) (= (select a A) C) (= (select (store a e A) C) B)
                (= (select (store a e A) B) A) (= (f e #x02) C) (= (f A #x02) A)
                (= (f B #x02) C) (g #x01) (not (g #x02))))",
                Z3_L_TRUE,
            ),
            (
                c"(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
              (assert (and (= a (store ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x08) #x03 #x02))
                (= (select a #x01) #x08) (= (select a #x03) #x02)))",
                Z3_L_TRUE,
            ),
            (
                c"(declare-fun f ((_ BitVec 8)) Bool) (declare-const x (_ BitVec 8))
              (assert (and (= x #x01) (distinct (f x) (f #x01))))",
                Z3_L_FALSE,
            ),
        ] {
            unsafe {
                let formula = parse_assertion(&ctx, input);
                let query = lower_assertion(&solver, &formula);
                assert!(query.lowering.is_some());
                let actual = query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap();
                assert_eq!(actual, expected, "{input:?}");
                query.record_result(&mut solver, &if actual == Z3_L_TRUE { Sat } else { Unsat }).unwrap();
                if actual == Z3_L_TRUE {
                    let value = completed_model_ast(ctx.z3_ctx, solver.stashed_model.unwrap(), formula.z3_ast).unwrap();
                    assert_eq!(Z3_get_bool_value(ctx.z3_ctx, value), Z3_L_TRUE, "{input:?}");
                }
            }
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn bitwuzla_roundtrips_exact_numerals_on_eight_threads() {
        if !default_tactic_child("smt::query::tests::bitwuzla_roundtrips_exact_numerals_on_eight_threads") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let start = std::sync::Barrier::new(8);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| unsafe {
                    let ctx = Context::new(Config::new());
                    let z3 = ctx.z3_ctx;
                    let solver = Solver::<B64>::new(&ctx);
                    start.wait();
                    for (width, digits) in [
                        (1, ["0", "1", "1"]),
                        (64, ["0", "18446744073709551615", "9223372036854775808"]),
                        (65, ["0", "36893488147419103231", "18446744073709551616"]),
                        (
                            129,
                            ["0", "680564733841876926926749214863536422911", "340282366920938463463374607431768211456"],
                        ),
                    ] {
                        for expected in digits {
                            let input = std::ffi::CString::new(format!(
                                "(declare-const x (_ BitVec {width})) (assert (= x (_ bv{expected} {width})))"
                            ))
                            .unwrap();
                            let formula = parse_assertion(&ctx, &input);
                            let variable = Z3_get_app_arg(z3, rewrite::ast_as_app_unchecked(z3, formula.z3_ast), 0);
                            let query = lower_assertion(&solver, &formula);
                            assert_eq!(
                                query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()),
                                Ok(Z3_L_TRUE)
                            );
                            let actual = completed_model_ast(z3, query.model(), variable).unwrap();
                            assert_eq!(Z3_get_bv_sort_size(z3, Z3_get_sort(z3, actual)), width);
                            assert_eq!(
                                CStr::from_ptr(Z3_get_numeral_string(z3, actual)).to_bytes(),
                                expected.as_bytes()
                            );
                        }
                    }
                });
            }
        });
    }

    const BACKENDS: &[&str] = &[
        "cadical",
        "kissat",
        #[cfg(has_bitwuzla)]
        "bitwuzla",
        "z3",
    ];

    pub(in crate::smt) fn backend_child(name: &str) -> bool {
        let Ok(backend) = std::env::var("ISLA_TEST_BACKEND") else {
            for backend in BACKENDS {
                assert!(std::process::Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", name, "--nocapture"])
                    .env("ISLA_TEST_BACKEND", backend)
                    .status()
                    .unwrap()
                    .success());
            }
            return false;
        };
        configure_solver(Tactic::Default, backend.parse().unwrap());
        true
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn guard_cut_cancellation_during_substitution_is_inconclusive() {
        if !default_tactic_child("smt::query::tests::guard_cut_cancellation_during_substitution_is_inconclusive") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let solver = Solver::<B64>::new(&ctx);
        let input = c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const a Bool)
            (assert (let ((g (or a (bvule x y))) (h (or a (bvule y x))))
                (and (or (and g h) a) (not g) (not h) (not a))))";
        unsafe {
            let root = parse_assertion(&ctx, input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let prove = || guard_cut::proves_unsat(&solver, &fragment, &root, 0, info);
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(20), info);
            z3_timeout::with_query_deadline(deadline, || {
                let before = z3_timeout::test_query_count();
                {
                    let _budget = z3_timeout::ProbeBudget::half_remaining();
                    z3_timeout::TEST_ON_SUBSTITUTION.set(Some(Box::new(z3_timeout::ProbeBudget::expire_for_test)));
                    assert_eq!(prove(), Ok(false));
                    assert!(z3_timeout::TEST_ON_SUBSTITUTION.take().is_none());
                    assert_eq!(z3_timeout::test_query_count(), before);
                }
                assert_eq!(prove(), Ok(true));

                // 等代入开始再放行整式，确保整式结论不会被试探的取消覆盖。
                let exact = lower_assertion(&solver, &root);
                let (release, start) = std::sync::mpsc::channel();
                bitwuzla::TEST_START_SEARCH.set(Some(start));
                let result = bitwuzla::compete(
                    exact.lowering.as_ref().unwrap(),
                    &mut None,
                    &[],
                    exact.z3_solver,
                    deadline.until,
                    info,
                    |_, _| {
                        let _budget = z3_timeout::ProbeBudget::half_remaining();
                        z3_timeout::TEST_ON_SUBSTITUTION.set(Some(Box::new(move || {
                            release.send(()).unwrap();
                            while !bitwuzla::exact_done() {
                                assert!(Instant::now() < deadline.until);
                                std::thread::yield_now();
                            }
                        })));
                        assert_eq!(prove(), Ok(false));
                        assert!(bitwuzla::exact_done());
                        Ok(None::<()>)
                    },
                );
                assert!(matches!(result, Ok(bitwuzla::Outcome::Exact(Z3_L_FALSE))));
            });
        }
    }

    #[cfg(has_bitwuzla)]
    #[test]
    fn guard_cut_native_check_and_core_obey_probe_budget() {
        if !default_tactic_child("smt::query::tests::guard_cut_native_check_and_core_obey_probe_budget") {
            return;
        }
        configure_solver(Tactic::Default, Z3Backend::Bitwuzla);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let a = unsafe { parse_assertion(&ctx, c"(declare-const a Bool) (assert a)") };
        let query = solver.query_from_assertions(&[a.z3_ast]).unwrap();
        let opposite = a.mk_not();
        let assumptions = [opposite.z3_ast];
        let check = || query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions);
        let core = || z3_timeout::assumption_core(ctx.z3_ctx, query.z3_solver, &assumptions, info);
        let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::from_secs(20), info);
        z3_timeout::with_query_deadline(deadline, || {
            assert_eq!(check(), Ok(Z3_L_FALSE));
            let before = z3_timeout::path_smt_stats();
            {
                let _budget = z3_timeout::ProbeBudget::half_remaining();
                z3_timeout::TEST_BEFORE_ASSUMPTION_CHECK.set(Some(Box::new(|_, _| {
                    z3_timeout::ProbeBudget::expire_for_test();
                })));
                assert_eq!(check(), Ok(Z3_L_UNDEF));
                assert_eq!(core(), Ok(None));
                assert_eq!(query.check_probe(SmtOperation::CheckSat, info, &[]), Ok(Z3_L_UNDEF));
            }
            assert_eq!(z3_timeout::path_smt_stats().timeouts, before.timeouts);
            assert_eq!(z3_timeout::query_deadline().unwrap().until, deadline.until);
            assert_eq!(check(), Ok(Z3_L_FALSE));
            assert_eq!(core(), Ok(Some(ahash::AHashSet::from_iter(assumptions))));
        });
    }

    #[test]
    fn guard_cut_assumption_core_is_complete_or_interrupted() {
        if !backend_child("smt::query::tests::guard_cut_assumption_core_is_complete_or_interrupted") {
            return;
        }
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let [a, b, c] = std::array::from_fn(|_| {
            let symbol = solver.declare_const(smtlib::Ty::Bool, info);
            solver.translate_exp(&smtlib::Exp::Var(symbol))
        });
        let premise = a.mk_and(&b).mk_not();
        let query = solver.query_from_assertions(&[premise.z3_ast]).unwrap();
        let assumptions = [a.z3_ast, b.z3_ast, c.z3_ast];
        assert_eq!(query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions), Ok(Z3_L_FALSE));
        let core = || z3_timeout::assumption_core(ctx.z3_ctx, query.z3_solver, &assumptions, info);
        let expected = Some(ahash::AHashSet::from_iter([a.z3_ast, b.z3_ast]));
        assert_eq!(core().unwrap(), expected);
        for checks in [0, 2] {
            program_control::stop_after_checks(checks, || assert_eq!(core(), Err(Z3TimeoutError::ProgramStopped)));
        }
        #[cfg(feature = "smt-thread-interrupt")]
        for limit in [Duration::ZERO, Duration::from_millis(100)] {
            z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(!limit.is_zero());
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), limit, info);
            let result = z3_timeout::with_query_deadline(deadline, core);
            assert_eq!(result, Err(Z3TimeoutError::Interrupted(limit)));
            assert!(!z3_timeout::TEST_WAIT_FOR_WATCHDOG.get());
        }
        assert_eq!(query.check_probe(SmtOperation::CheckSatAssuming, info, &assumptions), Ok(Z3_L_FALSE));
        assert_eq!(core().unwrap(), expected);
    }

    #[test]
    fn guard_cut_keeps_the_source_model_alive_while_copying() {
        if !backend_child("smt::query::tests::guard_cut_keeps_the_source_model_alive_while_copying") {
            return;
        }
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        unsafe {
            let solver = Solver::<B64>::new(&ctx);
            let premise = parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x17))");
            let query = lower_assertion(&solver, &premise);
            assert_eq!(query.check_probe(SmtOperation::CheckSat, info, &[]), Ok(Z3_L_TRUE));
            let formulas = [premise.clone(), premise.mk_not()];
            assert_eq!(witness_shadow::verify_model_formulas(&ctx, query.model(), &formulas), [true, false]);
        }
    }

    #[cfg(feature = "smt-thread-interrupt")]
    #[test]
    fn guard_cut_preprocess_releases_handles_on_timeout_panic() {
        use super::super::timeout_report::*;
        if !backend_child("smt::query::tests::guard_cut_preprocess_releases_handles_on_timeout_panic") {
            return;
        }
        let directory = std::env::temp_dir().join(format!("isla-guard-panic-{}", std::process::id()));
        configure_smt_timeout_dump(SmtTimeoutDumpConfig { directory: directory.clone(), ..Default::default() });
        let ctx = Context::new(Config::new());
        let term = Ast::mk_bool(&ctx, false);
        let terms = [term.z3_ast];
        unsafe {
            let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
            let run = || guard_cut::preprocess(&ctx, &fragment, &terms);
            sat::TEST_RELEASES.set(Default::default());
            let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::ZERO, SourceLoc::unknown());
            let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                z3_timeout::with_query_deadline(deadline, || {
                    let _ = run();
                });
            }))
            .unwrap_err();
            assert!(panic.downcast_ref::<String>().unwrap().starts_with(SMT_TIMEOUT_PANIC_PREFIX));
            // 初始策略和两个步骤各自构造的单步与组合策略都必须释放。
            assert_eq!(sat::TEST_RELEASES.take(), sat::Releases { goals: 1, tactics: 5, results: 0, solvers: 1 });
            assert_eq!(run().unwrap().unwrap().get_bool_value(), Some(false));
            assert_eq!(sat::TEST_RELEASES.take(), sat::Releases { goals: 1, tactics: 5, results: 1, solvers: 0 });
        }
        let files: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|f| f.unwrap().path()).collect();
        assert_eq!(files.len(), 1);
        let dump = CString::new(std::fs::read(&files[0]).unwrap()).unwrap();
        assert_eq!(unsafe { parse_assertion(&ctx, &dump) }.get_bool_value(), Some(false));
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn backends_restore_all_assertions_and_prove_unsat() {
        let name = "smt::query::tests::backends_restore_all_assertions_and_prove_unsat";
        if !backend_child(name) {
            return;
        }
        let backend = SMT_CONFIG.get().unwrap().backend;
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        for (input, variables) in [
            (
                c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
              (assert (and (= (bvmul x y) #x15) (bvugt x #x01) (bvult x #x06) (bvult y #x08)))",
                105,
            ),
            (
                c"(declare-datatype E ((A) (B) (C))) (declare-const e E) (declare-const a (Array E E))
              (declare-const x (_ BitVec 8))
              (assert (and (= e B) (= (select a e) C) (= (select a A) B) (= (bvmul x x) #x09) (bvugt x #x02)))",
                98,
            ),
        ] {
            unsafe {
                let formula = parse_assertion(&ctx, input);
                let query = lower_assertion(&solver, &formula);
                assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()), Ok(Z3_L_TRUE));
                if matches!(backend, Z3Backend::Cadical | Z3Backend::Kissat) {
                    assert_eq!(query.lowering.as_ref().unwrap().variables.get(), variables);
                }
                query.record_result(&mut solver, &Sat).unwrap();
                drop(query);
                let model = solver.stashed_model.unwrap();
                for term in formula.rewrite_args() {
                    let value = completed_model_ast(ctx.z3_ctx, model, term.z3_ast).unwrap();
                    assert_eq!(Z3_get_bool_value(ctx.z3_ctx, value), Z3_L_TRUE);
                }
            }
        }
        unsafe {
            let formula = parse_assertion(
                &ctx,
                c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                (assert (and (bvugt x #x02) (bvult x #x05) (bvugt y #x02) (bvult y #x05) (= (bvmul x y) #x0b)))",
            );
            let query = lower_assertion(&solver, &formula);
            assert_eq!(query.check_lowered(SmtOperation::CheckSatAssuming, &[], SourceLoc::unknown()), Ok(Z3_L_FALSE));
            if matches!(backend, Z3Backend::Cadical | Z3Backend::Kissat) {
                let lowering = query.lowering.as_ref().unwrap();
                assert_eq!(lowering.variables.get(), 113);
                assert!(lowering.model.borrow().is_none());
            }
            program_control::stop_after_checks(0, || {
                assert_eq!(
                    query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()),
                    Err(Z3TimeoutError::ProgramStopped)
                );
            });
        }
    }

    #[cfg(feature = "smt-thread-interrupt")]
    #[test]
    fn backend_timeout_reports_atomic_dump() {
        use super::super::timeout_report::*;
        let name = "smt::query::tests::backend_timeout_reports_atomic_dump";
        let Ok(mode) = std::env::var("ISLA_TEST_CADICAL_ACTION") else {
            for backend in BACKENDS {
                for mode in ["panic", "silent"] {
                    assert!(std::process::Command::new(std::env::current_exe().unwrap())
                        .args(["--exact", name, "--nocapture"])
                        .env("ISLA_TEST_BACKEND", backend)
                        .env("ISLA_TEST_CADICAL_ACTION", mode)
                        .status()
                        .unwrap()
                        .success());
                }
            }
            return;
        };
        let backend = std::env::var("ISLA_TEST_BACKEND").unwrap().parse().unwrap();
        configure_solver(Tactic::Default, backend);
        let ctx = Context::new(Config::new());
        let solver = Solver::<B64>::new(&ctx);
        let formula = unsafe { parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= (bvmul x x) #x09))") };
        let query = unsafe { lower_assertion(&solver, &formula) };
        let directory = std::env::temp_dir().join(format!("isla-cadical-{}", std::process::id()));
        let action = if mode == "panic" { SmtTimeoutAction::Panic } else { SmtTimeoutAction::Silent };
        configure_smt_timeout_dump(SmtTimeoutDumpConfig { directory: directory.clone(), action, ..Default::default() });
        let info = SourceLoc::unknown();
        let limit = Duration::from_millis(100);
        if backend == Z3Backend::Z3 {
            z3_timeout::TEST_WAIT_FOR_WATCHDOG.set(true);
        } else {
            sat::TEST_WAIT_FOR_DEADLINE.set(true);
        }
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            z3_timeout::with_query_deadline(z3_timeout::QueryDeadline::new(Instant::now(), limit, info), || {
                query.check_lowered(SmtOperation::CheckSat, &[], info)
            })
        }));
        assert!(!sat::TEST_WAIT_FOR_DEADLINE.get());
        if mode == "panic" {
            assert!(result.unwrap_err().downcast_ref::<String>().unwrap().starts_with(SMT_TIMEOUT_PANIC_PREFIX));
        } else {
            assert_eq!(result.unwrap(), Err(Z3TimeoutError::Interrupted(limit)));
        }
        let files: Vec<_> = std::fs::read_dir(&directory).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].extension().unwrap(), "smt2");
        let text = std::fs::read_to_string(&files[0]).unwrap();
        assert!(text.contains("bvmul") && text.contains("(check-sat)"));
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(feature = "smt-thread-interrupt")]
    #[test]
    fn guard_cut_preprocessing_obeys_expired_deadline_and_stop() {
        if !backend_child("smt::query::tests::guard_cut_preprocessing_obeys_expired_deadline_and_stop") {
            return;
        }
        let ctx = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let term = Ast::mk_bool(&ctx, false);
        let terms = [term.z3_ast];
        unsafe {
            let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
            let run = || guard_cut::preprocess(&ctx, &fragment, &terms);
            program_control::stop_after_checks(0, || assert!(matches!(run(), Err(SmtError::ProgramStopped))));
            z3_timeout::with_query_deadline(
                z3_timeout::QueryDeadline::new(Instant::now(), Duration::ZERO, info),
                || {
                    assert!(matches!(run(), Err(SmtError::Z3Timeout(_))));
                },
            );
            assert_eq!(run().unwrap().unwrap().get_bool_value(), Some(false));
        }
    }

    #[test]
    fn guard_cut_preserves_comparison_congruence_and_direction() {
        if !backend_child("smt::query::tests::guard_cut_preserves_comparison_congruence_and_direction") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 只有同方向、另一操作数也相同的比较，才能在 x = y 时共用结果。
        // 少数局部候选均无固定真值，跨层比较之间的同余关系仍足以排除矛盾。
        let independent = "(or (= i j) (distinct i j))
                           (or (and f b) (not f) f (bvule k x) (bvule k y) (bvule k i) (bvule k j))";
        // 即使局部前提能固定 f，替换它也不能单独排除不一致的重复比较。
        let fixed = format!("(= i j) {independent}");
        // 可见守卫与局部前提共用比较，重取核也无法固定真值。投影前仍有跨层同余关系。
        let shared = "(or (bvule i j) (bvule j i)) (or (= (ite f i j) i) (= (ite f i j) j))
                      (or (not f) (not (or b (bvule j i))))
                      (or (and f (or b (bvule j i)))
                          (bvule k x) (bvule k y) (bvule k i) (bvule k j) (bvule k v) (bvule k w))";
        for (relation, rhs, expected, extra) in [
            ("=", "(bvule y u)", true, shared),
            ("distinct", "(bvule y u)", false, shared),
            ("=", "(bvule y u)", true, fixed.as_str()),
            ("distinct", "(bvule y u)", false, fixed.as_str()),
            ("=", "(bvule y u)", true, independent),
            ("distinct", "(bvule y u)", false, independent),
            ("=", "(bvule y u)", true, ""),
            ("distinct", "(bvule y u)", false, ""),
            ("=", "(bvule u y)", false, ""),
            ("=", "(bvule y (bvnot u))", false, ""),
        ] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const w (_ BitVec 8)) (declare-const b Bool) (declare-const c Bool)
                 (declare-const i (_ BitVec 8)) (declare-const j (_ BitVec 8))
                 (declare-const k (_ BitVec 8))
                 (assert (let ((f (or b (bvule i j))) (g (or b (bvule x u))) (h (or c {rhs})))
                    (and {extra} (not b) (not c) ({relation} x y)
                         (or (bvule x v) (bvule y v)) (or (bvule x w) (bvule y w))
                         (or (and g h) (not h))
                         (or (and g (not h)) (and (not g) h)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 6, SourceLoc::unknown()).unwrap(),
                    expected
                );
            }
        }
    }

    #[test]
    fn guard_cut_pairs_only_under_the_proved_predecessor() {
        if !backend_child("smt::query::tests::guard_cut_pairs_only_under_the_proved_predecessor") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 只有前驱要求 x <= y 时，两种写法才等价。
        // 让配对的守卫全部可见，另有不可见比较。配对不能依赖于守卫是否可见。
        let visible = "(or (= x y) (distinct x y)) (or (= x z) (distinct x z)) (or b (not b))
                       (or (and p g) (not g) g (bvule u x) (bvule u y) (bvule u z) (bvule u v))";
        // 只有一个独立守卫可见时，也应当检查其余守卫的关系。
        let independent = "(or (= u v) (distinct u v)) (or (and f a) (not f) f)";
        for (extra, premise, comparison, expected) in [
            (visible, "(or p a)", "(bvule (bvnot y) (bvnot x))", true),
            (visible, "(or p a)", "(bvule y x)", false),
            (independent, "(or p a)", "(bvule (bvnot y) (bvnot x))", true),
            (independent, "(not p)", "(bvule (bvnot y) (bvnot x))", false),
            ("", "(or p a)", "(bvule (bvnot y) (bvnot x))", true),
            ("", "(not p)", "(bvule (bvnot y) (bvnot x))", false),
            ("", "(or p a)", "(bvule y x)", false),
        ] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const z (_ BitVec 8)) (declare-const a Bool) (declare-const b Bool)
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (assert (let ((f (or a (bvule u v))) (p (or (bvule x y) (= x y)))
                               (g (or b (bvule x z) (not (bvule x y))))
                               (h (or b (and (bvule x z) {comparison}))))
                    (and (not a) {extra} {premise} (or (not p) (not h))
                         (or (and p g) (and p (not g)) (not p))
                         (or (and p h) (not h)) (and g (not h)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                let before = z3_timeout::test_query_count();
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 3, SourceLoc::unknown()).unwrap(),
                    expected
                );
                if extra.is_empty() {
                    assert_eq!(z3_timeout::test_query_count() - before, if premise == "(not p)" { 2 } else { 3 });
                }
            }
        }
    }

    #[test]
    fn guard_cut_uses_only_boolean_structure_to_select_local_proofs() {
        if !backend_child("smt::query::tests::guard_cut_uses_only_boolean_structure_to_select_local_proofs") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 只有一个不可见比较。两个位向量等式不能同时成立，但布尔结构本身并不排斥 g。
        // 在原式中可以令 g 为假。取核时无需为这两个等式启动位向量推理和后续局部检查。
        let text = c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
             (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
             (declare-const w (_ BitVec 8)) (declare-const z (_ BitVec 8))
             (declare-const a Bool) (declare-const b Bool)
             (assert (let ((g (or (bvule x y) a)) (h (or (bvule u v) b)))
                (and (bvule y x) (bvule u v) (not a) (not b) (= w #x00)
                     (or (not g) (= w #x01)) (or (not h) (not a)) (or (and g h) (bvule z x)))))";
        unsafe {
            let root = parse_assertion(&ctx, text);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let solver = Solver::<B64>::new(&ctx);
            let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
            assert_eq!(Z3_solver_check(ctx.z3_ctx, original.z3_solver), Z3_L_TRUE);
            let before = z3_timeout::test_query_count();
            assert!(!guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap());
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    }

    #[test]
    fn guard_cut_skips_pairs_for_boolean_contradictions() {
        if !backend_child("smt::query::tests::guard_cut_skips_pairs_for_boolean_contradictions") {
            return;
        }
        let ctx = Context::new(Config::new());
        let input = c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8)) (declare-const a Bool)
            (assert (let ((g (or a (bvule x y))) (h (or a (bvule y x))))
                (and (or (and g h) a) (not g) (not h) (not a))))";
        unsafe {
            let root = parse_assertion(&ctx, input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let solver = Solver::<B64>::new(&ctx);
            let before = z3_timeout::test_query_count();
            TEST_PAIRED_LEMMAS.set(0);
            assert!(guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap());
            assert_eq!(TEST_PAIRED_LEMMAS.get(), 0);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
            assert_eq!(z3_timeout::last_solver_query().1, 0);

            #[cfg(feature = "smt-thread-interrupt")]
            {
                // 模拟首轮刚返回 SAT 时逻辑查询已到期，不能继续构造等价假设。
                let info = SourceLoc::unknown();
                let deadline = z3_timeout::QueryDeadline::new(Instant::now(), Duration::ZERO, info);
                let result = z3_timeout::with_query_deadline(deadline, || {
                    test_queries::with_results([Some(Z3_L_TRUE)], || {
                        guard_cut::proves_unsat(&solver, &fragment, &root, 0, info)
                    })
                });
                assert!(matches!(result, Err(SmtError::Z3Timeout(_))));
                assert_eq!(TEST_PAIRED_LEMMAS.get(), 0);
                assert_eq!(z3_timeout::test_query_count() - before, 2);
            }
        }
    }

    #[test]
    fn guard_cut_declines_quadratic_pair_groups() {
        if !backend_child("smt::query::tests::guard_cut_declines_quadratic_pair_groups") {
            return;
        }
        let ctx = Context::new(Config::new());
        let mut input = String::from(
            "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                                      (declare-const a Bool) (assert (and",
        );
        for i in 0..32 {
            input.push_str(&format!(" (let ((g (or a (bvule x (bvadd y #x{i:02x}))))) (or (and g a) (not g)))"));
        }
        let input = CString::new(format!("{input}))")).unwrap();
        unsafe {
            let root = parse_assertion(&ctx, &input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            assert!(fragment.nodes < 32 * 31 / 2);
            let solver = Solver::<B64>::new(&ctx);
            let before = z3_timeout::test_query_count();
            TEST_PAIRED_LEMMAS.set(0);
            assert!(!guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap());
            assert_eq!(TEST_PAIRED_LEMMAS.get(), 0);
            assert_eq!(z3_timeout::test_query_count() - before, 1);
        }
    }

    #[test]
    fn guard_cut_proves_the_shared_guard_once_across_overlapping_cores() {
        if !backend_child("smt::query::tests::guard_cut_proves_the_shared_guard_once_across_overlapping_cores") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 假设依次为 g、h、k。先由 g 和 h 冲突。局部前提不能推出 h，撤回后只剩 g 和 k 冲突。
        let input = c"(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
            (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
            (declare-const w (_ BitVec 8)) (declare-const t (_ BitVec 8)) (declare-const z (_ BitVec 8))
            (declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (declare-const d Bool)
            (assert (let ((g (or (bvule x y) a)) (h (or (bvule u v) b)) (k (or (bvule w t) (not c))))
                (and (bvule x y) (bvule v u) (bvule w t) (not a) (not b) c
                     (or (not g) (not h)) (or (not g) (not k) d) (or (not g) (not k) (not d))
                     (or (and g h k) (bvule z x) (bvule z u)))))";
        unsafe {
            let root = parse_assertion(&ctx, input);
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let solver = Solver::<B64>::new(&ctx);
            let guards = root.rewrite_args().last().unwrap().rewrite_args()[0].rewrite_args();
            assert_eq!(guards.len(), 3);
            TEST_LOCAL_GUARDS.replace(Some(Vec::new()));
            let before = z3_timeout::test_query_count();
            assert!(guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap());
            // 两次取核，g、h、k 各反证一次。
            assert_eq!(z3_timeout::test_query_count() - before, 5);
            assert_eq!(TEST_LOCAL_GUARDS.take().unwrap(), guards.iter().map(|g| g.z3_ast).collect::<Vec<_>>());
        }
    }

    #[test]
    fn guard_cut_checks_alternative_cores_when_a_guard_is_not_implied() {
        if !backend_child("smt::query::tests::guard_cut_checks_alternative_cores_when_a_guard_is_not_implied") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 任一守卫成立都会导致矛盾，但只有一个守卫能从局部前提推出。交换次序覆盖两种选核顺序。
        for (first, second, expected) in [
            ("(bvule y x)", "(bvule u v)", true),
            ("(bvule x y)", "(bvule v u)", true),
            ("(bvule y x)", "(bvule v u)", false),
        ] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const z (_ BitVec 8)) (declare-const a Bool) (declare-const b Bool)
                 (assert (let ((g (or (bvule x y) a)) (h (or (bvule u v) b)))
                    (and {first} {second} (not a) (not b) (not g) (not h)
                         (or (and g h) (bvule z x)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap(),
                    expected
                );
            }
        }
    }

    #[test]
    fn guard_cut_proves_shared_local_guards_after_projection() {
        if !backend_child("smt::query::tests::guard_cut_proves_shared_local_guards_after_projection") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 投影已将外层比较替换为独立命题。剩余比较均可见，仍可先用布尔核选择待证守卫。
        for (comparison, expected) in [("(bvule u v)", true), ("(bvule v u)", false)] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const a Bool) (declare-const b Bool) (declare-const p Bool)
                 (assert (let ((g (or (bvule x y) a)) (h (or b {comparison})))
                    (and (bvule x y) (bvule u v) (not a) (not b)
                         (or (not g) (not h)) (or (and g h) p))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap(),
                    expected
                );
            }
        }
    }

    #[test]
    fn guard_cut_keeps_conditional_values_when_projection_loses_a_contradiction() {
        if !backend_child("smt::query::tests::guard_cut_keeps_conditional_values_when_projection_loses_a_contradiction")
        {
            return;
        }
        let ctx = Context::new(Config::new());
        // 取值相等强制 g、h 同真。切掉条件值后，单靠局部比较无法决定任一守卫。
        for (last, expected) in [("x", true), ("y", false)] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const z (_ BitVec 8)) (declare-const a Bool) (declare-const b Bool)
                 (assert (let ((g (or (bvule x y) a)) (h (or (bvule u v) b)))
                    (and (distinct x y) (or a b) (or (bvule x y) (bvule u v)) (or (bvule y x) a) (or (bvule u y) a)
                         (= (ite g x y) x) (= (ite h x y) {last}) (or (not g) (not h))
                         (or (and g h) (bvule z x) (bvule z y) (bvule z u) (bvule z v)
                             (bvule x z) (bvule y z) (bvule u z) (bvule v z)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                // 预处理可能消去大量比较。两种预算下都应保留条件值，并拒绝可满足的反例。
                for original_comparisons in [0, fragment.nodes] {
                    let before = z3_timeout::test_query_count();
                    TEST_PAIRED_LEMMAS.set(0);
                    assert_eq!(
                        guard_cut::proves_unsat(&solver, &fragment, &root, original_comparisons, SourceLoc::unknown())
                            .unwrap(),
                        expected
                    );
                    if expected && original_comparisons > 0 {
                        // 先无引理首查，再按需加入成对守卫假设，最后保留条件值联合反证。
                        assert!(TEST_PAIRED_LEMMAS.get() > 0);
                        assert_eq!(z3_timeout::test_query_count() - before, 3);
                    }
                }
            }
        }
    }

    #[test]
    fn guard_cut_preserves_relations_between_unfixed_visible_guards() {
        if !backend_child("smt::query::tests::guard_cut_preserves_relations_between_unfixed_visible_guards") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 两个可见守卫都没有固定真值，局部等式只约束它们之间的关系。
        for (comparison, expected, premise, checks) in [
            ("(bvule u v)", true, "(bvule t y)", 1),
            ("(bvule v u)", false, "(bvule t y)", 1),
            // 局部前提虽与守卫共享比较，也不能独立证明其中任一个为真。
            ("(bvule u v)", true, "(or b (bvule x y))", 3),
            ("(bvule v u)", false, "(or b (bvule x y))", 3),
        ] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const w (_ BitVec 8)) (declare-const z (_ BitVec 8))
                 (declare-const a Bool) (declare-const b Bool) (declare-const t (_ BitVec 8))
                 (assert (let ((g (or (bvule x y) a)) (h (or {comparison} a)))
                    (and (= x u) (= y v) (or a b)
                         (bvule x w) (bvule y w) (bvule u w) (bvule v w) (bvule t x) {premise}
                         (or (and g (not h)) (and h (not g)))
                         (or (and g h) (bvule z x) (bvule z y) (bvule z u) (bvule z v) (bvule z w)
                             (bvule x z) (bvule y z) (bvule u z) (bvule v z)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                let before = z3_timeout::test_query_count();
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap(),
                    expected
                );
                assert_eq!(z3_timeout::test_query_count() - before, checks);
            }
        }
    }

    #[test]
    fn guard_cut_reuses_only_sort_preserving_renamings_of_complete_local_checks() {
        if !backend_child("smt::query::tests::guard_cut_reuses_only_sort_preserving_renamings_of_complete_local_checks")
        {
            return;
        }
        let ctx = Context::new(Config::new());
        // 两个对称局部问题只有变量名和析取顺序不同。颠倒比较方向后，第二个守卫有反例。
        for (comparison, expected, checks) in [("(bvule u v)", true, 2), ("(bvule v u)", false, 3)] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const z (_ BitVec 8)) (declare-const a Bool) (declare-const b Bool)
                 (assert (let ((g (or (bvule x y) a)) (h (or b {comparison})))
                    (and (bvule x y) (bvule u v) (not a) (not b)
                        (or (not g) (not h)) (or (and g h) (bvule z x)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let (_, comparisons) = field_slice::equalities(&ctx, &[root.z3_ast]).unwrap();
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                let before = z3_timeout::test_query_count();
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, comparisons, SourceLoc::unknown()).unwrap(),
                    expected
                );
                assert_eq!(z3_timeout::test_query_count() - before, checks);
            }
        }
    }

    #[test]
    fn guard_cut_separates_families_with_different_shared_inputs() {
        if !backend_child("smt::query::tests::guard_cut_separates_families_with_different_shared_inputs") {
            return;
        }
        let ctx = Context::new(Config::new());
        // g、h 共用 x，另一个必要守卫 k 不用 x。不可把两个局部问题各自的输入一起固定。
        for (fact, expected) in [("(bvule x v)", true), ("(bvule v x)", false)] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const w (_ BitVec 8)) (declare-const z (_ BitVec 8))
                 (declare-const a Bool) (declare-const b Bool) (declare-const c Bool)
                 (assert (let ((g (or (bvule x u) a)) (h (or (bvule x v) b)) (k (or (bvule y w) c)))
                    (and (bvule x u) {fact} (bvule y w) (not a) (not b) (not c)
                         (or (not g) (not h) (not k)) (or (and g h k) (bvule z x)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                let before = z3_timeout::test_query_count();
                assert_eq!(
                    guard_cut::proves_unsat(&solver, &fragment, &root, 0, SourceLoc::unknown()).unwrap(),
                    expected
                );
                if expected {
                    assert_eq!(z3_timeout::test_query_count() - before, 3);
                }
            }
        }
    }

    #[test]
    fn guard_cut_checks_every_required_assumption_in_its_own_neighborhood() {
        if !backend_child("smt::query::tests::guard_cut_checks_every_required_assumption_in_its_own_neighborhood") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 核中必须同时有 g 和 h。第三个守卫 k 的真值不受约束，不得为它要求证明。
        for (fact, expected) in [("(bvule u v)", true), ("(bvule v u)", false)] {
            let text = CString::new(format!(
                "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                 (declare-const u (_ BitVec 8)) (declare-const v (_ BitVec 8))
                 (declare-const w (_ BitVec 8)) (declare-const z (_ BitVec 8))
                 (declare-const a Bool) (declare-const b Bool)
                 (assert (let ((g (or (bvule x y) a)) (h (or (bvule u v) b)) (k (or (bvule w y) b)))
                    (and (bvule x y) {fact} (bvule y w) (not a) (not b)
                        (or (not g) (not h))
                        (or (and g h k) (bvule z x))
                        (or (not k) (bvule z u)))))"
            ))
            .unwrap();
            unsafe {
                let root = parse_assertion(&ctx, &text);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let (_, comparisons) = field_slice::equalities(&ctx, &[root.z3_ast]).unwrap();
                let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                assert_eq!(
                    Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                    if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                );
                assert_eq!(comparisons, if expected { 6 } else { 7 });
                // 原始输入只有一个直接的无符号小于等于，其余比较可由预处理产生。
                // 两种输入统计都必须允许证明同一个已展开的图。
                for input_count in [comparisons, 1] {
                    let before = z3_timeout::test_query_count();
                    assert_eq!(
                        guard_cut::proves_unsat(&solver, &fragment, &root, input_count, SourceLoc::unknown()).unwrap(),
                        expected
                    );
                    if expected {
                        assert_eq!(z3_timeout::test_query_count() - before, 3);
                    }
                }
            }
        }
    }

    #[test]
    fn guard_cut_only_proves_contradictions_under_the_local_premises() {
        if !backend_child("smt::query::tests::guard_cut_only_proves_contradictions_under_the_local_premises") {
            return;
        }
        let ctx = Context::new(Config::new());
        // 同一个守卫既有肯定使用，也有否定使用。局部可满足模型只能用于猜测极性。
        for (layered, costly, folded) in
            [(false, false, false), (true, false, false), (true, true, false), (true, true, true)]
        {
            let costly_fact = if costly { "(bvule w x)" } else { "" };
            // 投影会移除整个条件值。代价基准必须包含该值内部的比较。
            let extra = if folded {
                "(= (ite g (ite (bvule y x) #x01 #x00) #x01) w) (or (not g) (bvule z x))"
            } else if layered {
                "(= (ite g #x00 #x01) w) (or (not g) (bvule z x))"
            } else {
                ""
            };
            let skip = !layered || (costly && !folded);
            for (premise, expected) in [
                ("(and (= x #x01) (= y #x02))", true),
                ("(and (= x #x02) (= y #x01))", false),
                ("(distinct x y)", false),
            ] {
                let text = CString::new(format!(
                    "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
                    (declare-const a Bool) (declare-const b Bool)
                    (declare-const z (_ BitVec 8)) (declare-const w (_ BitVec 8))
                    (assert (let ((g (or (bvule x y) b)) (h (or (bvule x y) a)))
                        (and {premise} {extra} {costly_fact} (not a) (not b)
                            (or (and g a) (and (not g) (not a)))
                            (or (and h b) (and (not h) (not b))))))"
                ))
                .unwrap();
                unsafe {
                    let root = parse_assertion(&ctx, &text);
                    let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                    let solver = Solver::<B64>::new(&ctx);
                    let (_, comparisons) = field_slice::equalities(&ctx, &[root.z3_ast]).unwrap();
                    let before = z3_timeout::test_query_count();
                    assert_eq!(
                        guard_cut::proves_unsat(&solver, &fragment, &root, comparisons, SourceLoc::unknown()).unwrap(),
                        expected && !skip
                    );
                    if skip {
                        assert_eq!(z3_timeout::test_query_count(), before);
                    } else if premise == "(distinct x y)" {
                        // 一个反例同时排除两个猜测，局部检查只携带本轮的反面假设。
                        assert_eq!(z3_timeout::last_solver_query().1, 1);
                        assert_eq!(z3_timeout::test_query_count() - before, 2);
                    }
                    let original = solver.query_from_assertions(&[root.z3_ast]).unwrap();
                    assert_eq!(
                        Z3_solver_check(ctx.z3_ctx, original.z3_solver),
                        if expected { Z3_L_FALSE } else { Z3_L_TRUE }
                    );
                }
            }
        }
    }

    #[test]
    fn sat_lowering_encodes_both_smtlib_recognizer_forms() {
        if !default_tactic_child("smt::query::tests::sat_lowering_encodes_both_smtlib_recognizer_forms") {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        let mut solver = Solver::<B64>::new(&ctx);
        for (input, expected_kind) in [
            (c"(declare-datatype E ((A) (B))) (declare-const x E) (assert (is-B x))", decl_kind::DT_RECOGNISER),
            (c"(declare-datatype E ((A) (B))) (declare-const x E) (assert ((_ is B) x))", decl_kind::DT_IS),
        ] {
            unsafe {
                let formula = parse_assertion(&ctx, input);
                let (app, kind) = rewrite::application(z3, formula.z3_ast).unwrap();
                assert_eq!(kind, expected_kind);
                let choice = Z3_get_app_arg(z3, app, 0);
                let query = lower_assertion(&solver, &formula);
                assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), Z3_L_TRUE);
                query.record_result(&mut solver, &Sat).unwrap();
                let actual = completed_model_ast(z3, solver.stashed_model.unwrap(), choice).unwrap();
                assert_eq!(CStr::from_ptr(Z3_ast_to_string(z3, actual)), c"B");
            }
        }
    }

    #[test]
    #[cfg(has_bitwuzla)]
    fn enum_lowering_separates_new_array_and_function_inputs_from_previous_codes() {
        if !backend_child(
            "smt::query::tests::enum_lowering_separates_new_array_and_function_inputs_from_previous_codes",
        ) || SMT_CONFIG.get().unwrap().backend != Z3Backend::Bitwuzla
        {
            return;
        }
        for formula in [
            c"(declare-datatype E ((A) (B))) (declare-const a (Array E E)) (assert (= (select a A) B))",
            c"(declare-datatype E ((A) (B))) (declare-fun f (E) E) (assert (= (f A) B))",
        ] {
            let ctx = Context::new(Config::new());
            unsafe {
                let root = parse_assertion(&ctx, formula);
                let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
                let first = EnumLowering::new(&ctx, &[root.z3_ast], &fragment, &[]).unwrap();
                let codes = first.model.codes();
                assert_eq!(codes.len(), 1);
                // 新输入直接使用上轮编码声明，要求同一索引或实参上的结果相反。
                let input = witness_shadow::owned_ast(&ctx, first.term(root.z3_ast)).mk_not();
                let terms = [root.z3_ast, input.z3_ast];
                let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
                let next = EnumLowering::new(&ctx, &terms, &fragment, &codes).unwrap();
                let solver = Solver::<B64>::new(&ctx);
                let query = solver.query_from_assertions(&[next.term(root.z3_ast), next.term(input.z3_ast)]).unwrap();
                assert_eq!(Z3_solver_check(ctx.z3_ctx, query.z3_solver), Z3_L_TRUE);
            }
        }
    }

    #[test]
    fn enum_lowering_separates_a_new_input_from_the_previous_code() {
        if !default_tactic_child("smt::query::tests::enum_lowering_separates_a_new_input_from_the_previous_code") {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        unsafe {
            let root = parse_assertion(&ctx, c"(declare-datatype E ((A) (B))) (declare-const x E) (assert (= x B))");
            let fragment = sat_lowering_fragment(&ctx, &[root.z3_ast], true).unwrap().unwrap();
            let first = EnumLowering::new(&ctx, &[root.z3_ast], &fragment, &[]).unwrap();
            let codes = &first.model.constants;
            assert_eq!(codes.len(), 1);
            // 新输入恰好使用上一轮的编码名，且取值与 B 的编码相反。
            let input = codes[0].1.mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0));
            let terms = [root.z3_ast, input.z3_ast];
            let fragment = sat_lowering_fragment(&ctx, &terms, true).unwrap().unwrap();
            let next = EnumLowering::new(&ctx, &terms, &fragment, codes).unwrap();
            let solver = Solver::<B64>::new(&ctx);
            let query = solver.query_from_assertions(&[next.term(root.z3_ast), next.term(input.z3_ast)]).unwrap();
            assert_eq!(Z3_solver_check(ctx.z3_ctx, query.z3_solver), Z3_L_TRUE);
        }
    }

    #[test]
    fn sat_lowering_avoids_fresh_names_already_in_the_formula() {
        if !default_tactic_child("smt::query::tests::sat_lowering_avoids_fresh_names_already_in_the_formula") {
            return;
        }
        configure_tastic(Tactic::Default);
        // 准入扫描首次查询运算种类时消耗 !0，首个编码常量会尝试 !1。
        for input in [
            c"(declare-datatype E ((A) (B))) (declare-const x E) (declare-const !0 (_ BitVec 1))
              (declare-const !1 (_ BitVec 1)) (assert (and (= x B) (= !0 #b0) (= !1 #b0)))",
            c"(declare-datatype E ((A) (B))) (declare-const a (Array E (_ BitVec 1)))
              (declare-const !0 (Array (_ BitVec 1) (_ BitVec 1))) (declare-const !1 (Array (_ BitVec 1) (_ BitVec 1)))
              (assert (and (= (select a B) #b1) (= (select !0 #b1) #b0) (= (select !1 #b1) #b0)))",
        ] {
            let ctx = Context::new(Config::new());
            let z3 = ctx.z3_ctx;
            let mut solver = Solver::<B64>::new(&ctx);
            unsafe {
                let formula = parse_assertion(&ctx, input);
                let query = lower_assertion(&solver, &formula);
                let original = solver.query_from_assertions(&[formula.z3_ast]).unwrap();
                assert_eq!(Z3_solver_check(z3, original.z3_solver), Z3_L_TRUE);
                assert_eq!(
                    query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(),
                    Z3_L_TRUE,
                    "{input:?}"
                );
                query.record_result(&mut solver, &Sat).unwrap();
                assert!(witness_shadow::verify_complete_query(
                    &ctx,
                    solver.stashed_model.unwrap(),
                    &[formula.z3_ast],
                    None,
                ));
            }
        }
    }

    #[test]
    fn sat_lowering_restores_the_model_after_original_assertions_are_dropped() {
        if !default_tactic_child(
            "smt::query::tests::sat_lowering_restores_the_model_after_original_assertions_are_dropped",
        ) {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        let mut solver = Solver::<B64>::new(&ctx);
        unsafe {
            let (query, choice_id, array_id) = {
                let formula = parse_assertion(
                    &ctx,
                    c"(declare-datatype E ((A) (B))) (declare-const x E) (declare-const a (Array E (_ BitVec 1)))
                      (assert (and (= x B) (= (select a (ite (= x B) B A)) #b1)))",
                );
                let conjuncts = formula.rewrite_args();
                let choice = &conjuncts[0].rewrite_args()[0];
                let array = &conjuncts[1].rewrite_args()[0].rewrite_args()[0];
                let decl_id = |ast: &Ast<'_>| {
                    Z3_get_func_decl_id(z3, Z3_get_app_decl(z3, rewrite::ast_as_app_unchecked(z3, ast.z3_ast)))
                };
                (lower_assertion(&solver, &formula), decl_id(choice), decl_id(array))
            };
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), Z3_L_TRUE);
            query.record_result(&mut solver, &Sat).unwrap();
            let model = solver.stashed_model.unwrap();
            let interpretation = |id| {
                let decl = (0..Z3_model_get_num_consts(z3, model))
                    .map(|i| Z3_model_get_const_decl(z3, model, i))
                    .find(|&decl| Z3_get_func_decl_id(z3, decl) == id)
                    .unwrap();
                witness_shadow::owned_ast(&ctx, Z3_model_get_const_interp(z3, model, decl))
            };
            let choice = interpretation(choice_id);
            assert_eq!(CStr::from_ptr(Z3_ast_to_string(z3, choice.z3_ast)), c"B");
            let read = interpretation(array_id).mk_select(&choice);
            let actual = completed_model_ast(z3, model, read.z3_ast).unwrap();
            assert_eq!(CStr::from_ptr(Z3_ast_to_string(z3, actual)), c"#b1");
        }
    }

    #[test]
    fn 完整查询验真软超时不发布模型() {
        if !backend_child("smt::query::tests::完整查询验真软超时不发布模型") {
            return;
        }
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let root = unsafe { parse_assertion(&ctx, c"(declare-const x (_ BitVec 8)) (assert (= x #x01))") };
        let query = unsafe { lower_assertion(&solver, &root) };
        assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), Z3_L_TRUE);
        for limit in [Duration::ZERO, Duration::from_secs(60)] {
            let result = z3_timeout::with_interruptible_timeout(limit, || {
                if !limit.is_zero() {
                    z3_timeout::TEST_AFTER_MODEL_EVAL.set(Some(Box::new(|evaluated| {
                        assert!(evaluated);
                        z3_timeout::expire_soft_deadline_for_test();
                    })));
                }
                query.record_complete_sat(&mut solver, &[root.z3_ast], &[], None)
            });
            assert!(z3_timeout::TEST_AFTER_MODEL_EVAL.take().is_none());
            assert!(matches!(result, Err(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. })));
            assert!(!solver.has_stashed_model());
            assert!(!solver.last_check_was_sat());
        }
        query.record_complete_sat(&mut solver, &[root.z3_ast], &[], None).unwrap();
        assert!(solver.has_stashed_model());
    }

    #[test]
    fn sat_lowering_records_interrupted_model_preparation_as_a_failed_check() {
        if !default_tactic_child(
            "smt::query::tests::sat_lowering_records_interrupted_model_preparation_as_a_failed_check",
        ) {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        unsafe {
            let formula = parse_assertion(&ctx, c"(declare-datatype E ((A) (B))) (declare-const x E) (assert (= x B))");
            let query = lower_assertion(&solver, &formula);
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), Z3_L_TRUE);
            let info = SourceLoc::unknown();
            let canceled = z3_timeout::with_interruptible_timeout(Duration::ZERO, || {
                query.record_complete_sat(&mut solver, &[formula.z3_ast], &[], None)
            });
            assert!(matches!(canceled, Err(SmtError::DeferredQuery { purpose: "interruptible_timeout", .. })));
            assert!(!solver.has_stashed_model());
            assert_eq!(solver.check_sat(info), Sat);
            let previous = solver.stashed_model.unwrap();
            let preparation = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                solver.record_check_result_with(&Sat, || query.model(), |_| panic!("模拟模型准备失败"))
            }));
            assert!(preparation.is_err());
            assert_eq!(solver.stashed_model, Some(previous));
            assert_eq!(solver.record_check_result_with(&Sat, || query.model(), |_| Ok(false)), Ok(false));
            assert!(solver.last_check_was_sat());
            assert_eq!(solver.stashed_model, Some(previous));

            let interrupt = |solver: &mut Solver<B64>| {
                program_control::stop_after_checks(0, || {
                    assert_eq!(query.record_result(solver, &Sat), Err(SmtError::ProgramStopped));
                });
                assert!(!solver.last_check_was_sat());
                assert_eq!(solver.asserts_since_check(), 0);
            };
            interrupt(&mut solver);
            assert_eq!(solver.stashed_model, Some(previous));

            assert_eq!(solver.check_sat(info), Sat);
            solver.assert(Exp::Bool(true));
            assert!(solver.last_check_was_sat());
            assert_eq!(solver.asserts_since_check(), 1);
            assert!(!solver.has_stashed_model());
            interrupt(&mut solver);
            assert!(!solver.has_stashed_model());
        }
    }

    #[test]
    fn sat_lowering_encodes_recognizers_and_checks_for_stop() {
        if !default_tactic_child("smt::query::tests::sat_lowering_encodes_recognizers_and_checks_for_stop") {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let z3 = ctx.z3_ctx;
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let enum_id = solver.get_enum(Name::from_u32(702), 3);
        let choice = solver.declare_const(Ty::Enum(enum_id), info);
        let value = solver.translate_exp(&Exp::Var(choice));
        let expected = Exp::Enum(EnumMember { enum_id, member: 2 });
        unsafe {
            let sort = Z3_get_sort(z3, value.z3_ast);
            let tester = Z3_get_datatype_sort_recognizer(z3, sort, 2);
            let formula = witness_shadow::owned_ast(&ctx, Z3_mk_app(z3, tester, 1, &value.z3_ast));
            let assertions = [formula.z3_ast];
            let fragment = sat_lowering_fragment(&ctx, &assertions, true).unwrap().unwrap();
            program_control::stop_after_checks(5, || {
                assert!(matches!(EnumLowering::new(&ctx, &assertions, &fragment, &[]), Err(SmtError::ProgramStopped)));
            });
            let lowering = EnumLowering::new(&ctx, &assertions, &fragment, &[]).unwrap();
            assert_eq!(lowering.bounds.len(), 1);
            let (app, kind) = rewrite::application(z3, lowering.term(formula.z3_ast)).unwrap();
            assert_eq!(kind, decl_kind::EQ);
            assert_eq!(Z3_get_bv_sort_size(z3, Z3_get_sort(z3, Z3_get_app_arg(z3, app, 0))), 2);
            let mut query = solver.build_sat_lowering_query(&fragment, &lowering, &assertions, None).unwrap();
            query.sat_model = Some(SatLoweringModel { enums: lowering.model, array_indices: fragment.array_indices });
            assert_eq!(query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(), Z3_L_TRUE);
            program_control::stop_after_checks(0, || {
                assert_eq!(query.record_result(&mut solver, &Sat), Err(SmtError::ProgramStopped));
                assert!(!solver.has_stashed_model());
            });
            query.record_result(&mut solver, &Sat).unwrap();
            assert_eq!(Model::new(&solver).get_var(choice).unwrap().unwrap_exp(), expected);
        }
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
                        let (var, expected) = if worker % 2 == 0 {
                            let value = solver.declare_bitvector(32, info);
                            (value, smtlib::bits64(iteration, 32))
                        } else {
                            let enum_id = solver.get_enum(Name::from_u32(800 + worker as u32), 5);
                            let choice = solver.declare_const(Ty::Enum(enum_id), info);
                            (choice, Exp::Enum(EnumMember { enum_id, member: iteration as usize % 5 }))
                        };
                        let formula =
                            solver.translate_exp(&Exp::Eq(Box::new(Exp::Var(var)), Box::new(expected.clone())));
                        let assertions = [formula.z3_ast];
                        unsafe {
                            let fragment = sat_lowering_fragment(&ctx, &assertions, true).unwrap().unwrap();
                            let lowering = EnumLowering::new(&ctx, &assertions, &fragment, &[]).unwrap();
                            let mut query =
                                solver.build_sat_lowering_query(&fragment, &lowering, &assertions, None).unwrap();
                            query.sat_model =
                                Some(SatLoweringModel { enums: lowering.model, array_indices: fragment.array_indices });
                            assert_eq!(
                                query.check_lowered(SmtOperation::CheckSat, &[], SourceLoc::unknown()).unwrap(),
                                Z3_L_TRUE
                            );
                            query.record_result(&mut solver, &Sat).unwrap();
                        }
                        assert_eq!(Model::new(&solver).get_var(var).unwrap().unwrap_exp(), expected);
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
            let result = program_control::stop_after_checks(3, || complete_model_asts(&ctx, model, &[first, second]));
            let count = Z3_model_get_num_consts(z3, model);
            Z3_model_dec_ref(z3, model);
            assert!(matches!(result, Err(ModelPreparationError::Solver(SmtError::ProgramStopped))));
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
    pub(in crate::smt) fn default_tactic_child(name: &str) -> bool {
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

    pub(super) fn query_witness_preferences_core(
        &mut self,
        preferences: &[Exp<Sym>],
        secondary: Option<&Exp<Sym>>,
        max_rounds: usize,
        info: SourceLoc,
    ) -> Result<WitnessPreferenceOutcome, ExecError> {
        if preferences.is_empty()
            || max_rounds == 0
            || self.no_smt()
            || (self.deferred_region_queries && !self.ordinary_region_resume_queries)
        {
            return Ok(WitnessPreferenceOutcome::Inconclusive);
        }
        z3_timeout::check_interruptible_query()?;
        let normalize_pref = |solver: &Self, exp: &Exp<Sym>| -> Result<Option<Ast<'ctx>>, ExecError> {
            z3_timeout::check_interruptible_query()?;
            let mut ast = solver.translate_exp(exp);
            while ast.rewrite_kind(decl_kind::NOT) {
                let inner = ast.rewrite_args().pop().unwrap();
                if inner.rewrite_kind(decl_kind::NOT) {
                    ast = inner.rewrite_args().pop().unwrap();
                } else {
                    break;
                }
            }
            Ok(match ast.get_bool_value() {
                Some(_) => None,
                None => Some(ast),
            })
        };
        let mut preference_asts = Vec::with_capacity(preferences.len());
        let mut seen_prefs = ahash::AHashSet::with_capacity(preferences.len());
        for exp in preferences {
            if let Some(ast) = normalize_pref(self, exp)? {
                if seen_prefs.insert(ast.z3_ast) {
                    preference_asts.push(ast);
                }
            }
        }
        if preference_asts.is_empty() {
            return Ok(WitnessPreferenceOutcome::Inconclusive);
        }
        let secondary_ast = match secondary {
            Some(exp) => normalize_pref(self, exp)?.filter(|ast| !seen_prefs.contains(&ast.z3_ast)),
            None => None,
        };
        let pending = self.transaction_assertions();
        z3_timeout::check_interruptible_query()?;
        let pending_asts: Vec<_> = pending.iter().map(|ast| ast.z3_ast).collect();
        let (complete, _) = self.region_query_complete(&pending_asts, None);

        #[cfg(has_bitwuzla)]
        {
            let config = SMT_CONFIG.get().expect("查询前必须初始化SMT");
            let global_unsat_core = {
                let lock = Z3_GLOBAL_CONFIG_LOCK.lock().unwrap();
                let enabled = unsafe { z3_global_bool(c"unsat_core") };
                drop(lock);
                enabled
            };
            if config.tactic == Tactic::Default
                && config.backend == Z3Backend::Bitwuzla
                && !self.ctx.config.proof
                && !self.ctx.config.unsat_core
                && !global_unsat_core
                && self.ctx.config.rlimit.is_none()
                && z3_global_uint(c"rlimit") == 0
            {
                let mut all_terms = Vec::with_capacity(complete.len() + preference_asts.len() + 1);
                all_terms.extend_from_slice(&complete);
                all_terms.extend(preference_asts.iter().map(|ast| ast.z3_ast));
                if let Some(sec) = &secondary_ast {
                    all_terms.push(sec.z3_ast);
                }
                let fragment_opt =
                    unsafe { sat_lowering_fragment(self.ctx, &all_terms, true) }.map_err(|error| match error {
                        SmtError::ProgramStopped => ExecError::ProgramStopped,
                        other => ExecError::Smt(other),
                    })?;
                if let Some(mut fragment) = fragment_opt {
                    if !z3_timeout::continue_probe().map_err(|error| match error {
                        SmtError::ProgramStopped => ExecError::ProgramStopped,
                        other => ExecError::Smt(other),
                    })? {
                        return Ok(WitnessPreferenceOutcome::Inconclusive);
                    }
                    let mut lowering = unsafe { EnumLowering::new(self.ctx, &all_terms, &fragment, &[]) }.map_err(
                        |error| match error {
                            SmtError::ProgramStopped => ExecError::ProgramStopped,
                            other => ExecError::Smt(other),
                        },
                    )?;
                    let sat_model = SatLoweringModel {
                        enums: mem::take(&mut lowering.model),
                        array_indices: mem::take(&mut fragment.array_indices),
                    };
                    let Some(query) = (unsafe { self.build_sat_lowering_probe(&fragment, &lowering, &complete, None) })
                        .map_err(|error| match error {
                            SmtError::ProgramStopped => ExecError::ProgramStopped,
                            other => ExecError::Smt(other),
                        })?
                    else {
                        return Ok(WitnessPreferenceOutcome::Inconclusive);
                    };
                    let z3 = self.ctx.z3_ctx;
                    let mut lowered_prefs = Vec::with_capacity(preference_asts.len());
                    let mut lowered_seen = ahash::AHashSet::with_capacity(preference_asts.len());
                    for pref in &preference_asts {
                        z3_timeout::check_interruptible_query()?;
                        let term = lowering.term(pref.z3_ast);
                        if unsafe { Z3_get_bool_value(z3, term) } == Z3_L_UNDEF && lowered_seen.insert(term) {
                            lowered_prefs.push(term);
                        }
                    }
                    if lowered_prefs.is_empty() {
                        return Ok(WitnessPreferenceOutcome::Inconclusive);
                    }
                    let lowered_sec =
                        secondary_ast.as_ref().map(|sec| lowering.term(sec.z3_ast)).filter(|&term| unsafe {
                            Z3_get_bool_value(z3, term) == Z3_L_UNDEF && !lowered_seen.contains(&term)
                        });
                    let started = Instant::now();
                    let outer_deadline = z3_timeout::query_deadline().or_else(|| {
                        configured_smt_operation_timeout()
                            .map(|limit| z3_timeout::QueryDeadline::new(started, limit, info))
                    });
                    let local_deadline = z3_timeout::effective_local_deadline()
                        .filter(|local| outer_deadline.is_none_or(|outer| local.until < outer.until));
                    let global_ms = z3_global_timeout_ms();
                    let global_until =
                        (global_ms != u32::MAX).then(|| started + Duration::from_millis(u64::from(global_ms)));
                    let native_until = self.ctx.config.native_timeout.map(|d| started + d);
                    let until =
                        [local_deadline.map(|d| d.until), outer_deadline.map(|d| d.until), global_until, native_until]
                            .into_iter()
                            .flatten()
                            .min();
                    let outcome = unsafe {
                        bitwuzla::check_assuming_relaxing_core(
                            query.lowering.as_ref().unwrap(),
                            query.z3_solver,
                            &lowered_prefs,
                            lowered_sec,
                            until,
                            max_rounds,
                        )
                    };
                    if stopping() {
                        return Err(ExecError::ProgramStopped);
                    }
                    return match outcome {
                        bitwuzla::CoreOutcome::Sat => {
                            let verified =
                                sat_model.record_verified_sat(self, &query, &complete, None).map_err(|error| {
                                    match error {
                                        SmtError::ProgramStopped => ExecError::ProgramStopped,
                                        other => ExecError::Smt(other),
                                    }
                                })?;
                            Ok(if verified {
                                WitnessPreferenceOutcome::Sat
                            } else {
                                WitnessPreferenceOutcome::Inconclusive
                            })
                        }
                        bitwuzla::CoreOutcome::BaseUnsat => {
                            self.record_check_result(&Unsat, self.z3_solver);
                            Ok(WitnessPreferenceOutcome::BaseUnsat)
                        }
                        bitwuzla::CoreOutcome::Inconclusive => {
                            z3_timeout::check_interruptible_query()?;
                            Ok(WitnessPreferenceOutcome::Inconclusive)
                        }
                    };
                }
            }
        }

        let z3 = self.ctx.z3_ctx;
        let explicit_random = matches!(self.seed, SolverSeed::Explicit(_));
        let z3_solver = unsafe {
            let solver = new_z3_solver(z3, Tactic::Default.as_c_str(), None);
            if let Some(seed) = self.seed.value() {
                set_default_z3_solver_seed(z3, solver, seed, explicit_random);
            }
            solver
        };
        let Some(query) = (unsafe { QuerySolver::with_assertions(self.ctx, z3_solver, &complete) }) else {
            z3_timeout::check_interruptible_query()?;
            return Ok(WitnessPreferenceOutcome::Inconclusive);
        };
        let mut active: Vec<Z3_ast> = preference_asts.iter().map(|ast| ast.z3_ast).collect();
        let mut secondary_raw = secondary_ast.as_ref().map(|ast| ast.z3_ast);
        let mut assumptions = Vec::with_capacity(active.len() + 1);
        let mut round = 0usize;
        while round < max_rounds {
            round += 1;
            z3_timeout::check_interruptible_query()?;
            if active.is_empty() {
                return Ok(WitnessPreferenceOutcome::Inconclusive);
            }
            assumptions.clear();
            assumptions.extend_from_slice(&active);
            if let Some(sec) = secondary_raw {
                assumptions.push(sec);
            }
            match timeout_Z3_solver_check_assumptions(z3, query.z3_solver, &assumptions, info) {
                Ok(Z3_L_TRUE) => {
                    let recorded = self
                        .record_check_result_with(
                            &Sat,
                            || query.model(),
                            |model| {
                                let verified = witness_shadow::verify_complete_query(self.ctx, model, &complete, None);
                                z3_timeout::check_build_budget()?;
                                if let Some(error) = z3_timeout::verification_error() {
                                    return Err(error);
                                }
                                Ok(verified)
                            },
                        )
                        .map_err(|error| match error {
                            SmtError::ProgramStopped => ExecError::ProgramStopped,
                            other => ExecError::Smt(other),
                        })?;
                    return Ok(if recorded {
                        WitnessPreferenceOutcome::Sat
                    } else {
                        WitnessPreferenceOutcome::Inconclusive
                    });
                }
                Ok(Z3_L_FALSE) => match z3_timeout::assumption_core(z3, query.z3_solver, &assumptions, info) {
                    Ok(Some(mut core)) => {
                        if core.is_empty() {
                            self.record_check_result(&Unsat, self.z3_solver);
                            return Ok(WitnessPreferenceOutcome::BaseUnsat);
                        }
                        if secondary_raw.is_some_and(|sec| core.contains(&sec)) {
                            secondary_raw = None;
                            continue;
                        }
                        if core.len() > 1
                            && !z3_timeout::query_deadline().is_some_and(|deadline| Instant::now() >= deadline.until)
                        {
                            assumptions.clear();
                            assumptions.extend(active.iter().rev().copied().filter(|ast| core.contains(ast)));
                            if assumptions.len() > 1 {
                                match timeout_Z3_solver_check_assumptions(z3, query.z3_solver, &assumptions, info) {
                                    Ok(Z3_L_FALSE) => {
                                        match z3_timeout::assumption_core(z3, query.z3_solver, &assumptions, info) {
                                            Ok(Some(shrunk)) => {
                                                if shrunk.is_empty() {
                                                    self.record_check_result(&Unsat, self.z3_solver);
                                                    return Ok(WitnessPreferenceOutcome::BaseUnsat);
                                                }
                                                if shrunk.len() < core.len() {
                                                    core = shrunk;
                                                }
                                            }
                                            Ok(None) | Err(Z3TimeoutError::Interrupted(_)) => (),
                                            Err(Z3TimeoutError::ProgramStopped) => {
                                                return Err(ExecError::ProgramStopped);
                                            }
                                        }
                                    }
                                    Ok(_) | Err(Z3TimeoutError::Interrupted(_)) => (),
                                    Err(Z3TimeoutError::ProgramStopped) => return Err(ExecError::ProgramStopped),
                                }
                            }
                        }
                        let before = active.len();
                        active.retain(|ast| !core.contains(ast));
                        if active.len() == before {
                            return Ok(WitnessPreferenceOutcome::Inconclusive);
                        }
                    }
                    Ok(None) | Err(Z3TimeoutError::Interrupted(_)) => {
                        z3_timeout::check_interruptible_query()?;
                        return Ok(WitnessPreferenceOutcome::Inconclusive);
                    }
                    Err(Z3TimeoutError::ProgramStopped) => return Err(ExecError::ProgramStopped),
                },
                Ok(_) | Err(Z3TimeoutError::Interrupted(_)) => {
                    z3_timeout::check_interruptible_query()?;
                    return Ok(WitnessPreferenceOutcome::Inconclusive);
                }
                Err(Z3TimeoutError::ProgramStopped) => return Err(ExecError::ProgramStopped),
            }
        }
        Ok(WitnessPreferenceOutcome::Inconclusive)
    }
}

unsafe fn set_default_z3_solver_seed(z3: Z3_context, solver: Z3_solver, seed: u32, random_phase: bool) {
    static DEFAULT_PARAMS: OnceLock<(Option<&'static CStr>, bool)> = OnceLock::new();
    let &(seed_param, has_phase_selection) = DEFAULT_PARAMS.get_or_init(|| {
        let descrs = Z3_solver_get_param_descrs(z3, solver);
        Z3_param_descrs_inc_ref(z3, descrs);
        let has_uint = |target: &'static CStr| {
            let exists = (0..Z3_param_descrs_size(z3, descrs)).any(|i| {
                let symbol = Z3_param_descrs_get_name(z3, descrs, i);
                Z3_get_symbol_kind(z3, symbol) == SymbolKind::String
                    && CStr::from_ptr(Z3_get_symbol_string(z3, symbol)) == target
            });
            exists && Z3_param_descrs_get_kind(z3, descrs, Z3_mk_string_symbol(z3, target.as_ptr())) == ParamKind::UInt
        };
        let seed_param = [c"random_seed", c"seed"].into_iter().find(|&name| has_uint(name));
        let has_phase = has_uint(c"phase_selection");
        Z3_param_descrs_dec_ref(z3, descrs);
        (seed_param, has_phase)
    });
    let params = Z3_mk_params(z3);
    Z3_params_inc_ref(z3, params);
    if let Some(name) = seed_param {
        Z3_params_set_uint(z3, params, Z3_mk_string_symbol(z3, name.as_ptr()), seed);
    }
    if random_phase && has_phase_selection {
        Z3_params_set_uint(z3, params, Z3_mk_string_symbol(z3, c"phase_selection".as_ptr()), 5);
    }
    Z3_solver_set_params(z3, solver, params);
    Z3_params_dec_ref(z3, params);
}
