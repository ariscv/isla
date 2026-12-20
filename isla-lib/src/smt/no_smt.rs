//! 未认证的候选关系构造。保留 Z3 AST 后端，但不把未检查登记为 SAT。
use super::rewrite::bitvector_numeral_u128;
use super::*;
use std::collections::BTreeMap;
use std::sync::Mutex;

static COUNTS: OnceLock<Mutex<BTreeMap<(String, String), u64>>> = OnceLock::new();

pub(crate) fn record(kind: &str, info: SourceLoc) {
    let source = serde_json::to_string(&info).unwrap();
    let count = {
        let mut counts = COUNTS.get_or_init(Default::default).lock().unwrap();
        let count = counts.entry((kind.into(), source)).or_default();
        *count += 1;
        *count
    };
    if count <= 4 || count.is_power_of_two() {
        eprintln!(
            "{}",
            serde_json::json!({"kind":"no_smt_event","category":kind,"source":info,"count":count,"certification":"uncertified"})
        );
    }
}

pub fn diagnostics() -> serde_json::Value {
    let counts = COUNTS.get_or_init(Default::default).lock().unwrap();
    serde_json::json!({"kind":"no_smt_summary", "certification":"uncertified",
        "sites":counts.iter().map(|((kind, source), count)| serde_json::json!({"category":kind,"source":serde_json::from_str::<serde_json::Value>(source).unwrap(),"count":count})).collect::<Vec<_>>()})
}

pub fn options() -> SolverOptions {
    SOLVER_OPTIONS.get().copied().unwrap_or_default()
}

impl<B: BV> Solver<'_, B> {
    pub fn no_smt(&self) -> bool {
        self.ctx.config.solver_options.no_smt
    }

    /// 候选验证返回 None 表示未查询、未认证；Some 保留实际判定或未完成查询的原因。
    /// 复用 SmtResult，不把未判定候选伪装成 Sat，也不放行必需查询。
    pub fn check_candidate_sat(&mut self, info: SourceLoc) -> Option<SmtResult> {
        self.validates_candidates().then(|| self.check_sat(info))
    }

    /// 直接检查活动事务中冻结的臂条件。正文可能重绑符号，不能在此重新翻译入口守卫。
    pub(crate) fn check_active_arm(&mut self, info: SourceLoc) -> Option<SmtResult> {
        if self.arm_error_guard_is_dead(&Exp::Bool(true)) {
            return Some(Unsat);
        }
        self.with_region_resume_queries(|solver| solver.check_candidate_sat(info))
    }

    pub(crate) fn check_domain_error_path(&mut self, info: SourceLoc) -> Result<(), crate::error::ExecError> {
        use crate::error::ExecError;
        match self.check_active_arm(info) {
            Some(result) if result.is_unsat()? => Err(ExecError::SolverDroppedPath),
            Some(_) => Ok(()),
            None => Err(ExecError::Unproven(self.no_smt_cannot_continue("primop_domain", info))),
        }
    }

    pub(crate) fn check_region_exit(
        &mut self,
        info: SourceLoc,
        partitioned_errors: bool,
        control: Sym,
    ) -> Option<SmtResult> {
        self.validates_candidates().then(|| self.check_sat_for_exit(info, partitioned_errors, Some(control), None))
    }

    pub fn check_candidate_sat_with(&mut self, condition: &Exp<Sym>, info: SourceLoc) -> Option<SmtResult> {
        self.validates_candidates().then(|| self.check_sat_with(condition, info))
    }

    /// 只有结构判定或 SMT 反例查询证实条件不可满足时才返回 true。
    /// 保存点隔离探测使用的模型，样本仍沿用原路径的见证。
    pub fn proves_infeasible(&mut self, condition: &Exp<Sym>, info: SourceLoc) -> bool {
        if self.structural_bool(condition) == Some(false) {
            return true;
        }
        if !self.validates_candidates() {
            return false;
        }
        let transaction = self.start_transaction();
        let result = self.check_sat_with(condition, info);
        self.rollback_transaction(transaction);
        result == Unsat
    }

    pub(crate) fn check_region_prefix_candidate(&mut self, guard: &Exp<Sym>, info: SourceLoc) -> SmtResult {
        assert!(self.validates_candidates(), "区域前缀必须经过求解器认证");
        self.with_region_resume_queries(|solver| {
            solver.check_sat_with_strategy(guard, info, query::QueryPurpose::PrefixGroupFeasibility)
        })
    }

    pub(crate) fn validates_candidates(&self) -> bool {
        !self.no_smt()
    }

    pub(crate) fn defer_region_checks(&self) -> bool {
        self.no_smt() || self.region_queries_deferred() || crate::config::RegionOptions::current().defer_exit_check
    }

    pub fn no_smt_cannot_continue(&self, reason: &'static str, info: SourceLoc) -> SmtError {
        record(reason, info);
        SmtError::NoSmt { reason, source_loc: info }
    }

    /// 先化简表达式，再用已启用的有限域前缀证明蕴含，不查询 SMT 或读取模型。
    pub(crate) fn structural_bool(&self, exp: &Exp<Sym>) -> Option<bool> {
        self.branch_structural_bool(exp).or_else(|| self.finite_domain_bool(exp))
    }

    pub(super) fn branch_structural_bool(&self, exp: &Exp<Sym>) -> Option<bool> {
        if self.ctx.has_unbounded_rewriting() && self.replay_mode == ReplayMode::None {
            if let Some((sym, positive)) = dedup::literal(exp) {
                let binding = self.constant_binding(sym).unwrap();
                let current = binding.current_ast();
                if let Some(truth) = binding.known_boolean(&current) {
                    return Some(truth == positive);
                }
                if current.is_open_branch_atom() {
                    return None;
                }
            }
        }
        let mut value = self.translate_exp(exp);
        if dedup::literal(exp).is_some() && self.ctx.has_unbounded_rewriting() && value.is_open_branch_atom() {
            return None;
        }
        value.structural_bool()
    }

    /// 结构范围只依赖位宽与定义，有无 SMT 都使用同一判定。
    pub(crate) fn structural_fits_i64(&self, sym: Sym) -> bool {
        let value = self.translate_exp(&Exp::Var(sym));
        unsafe { bitvector_range(self.ctx, value.z3_ast) }
            .is_some_and(|range| i64::try_from(range.min).is_ok() && i64::try_from(range.max).is_ok())
    }

    /// 沿零扩展及表达式定义计算无符号上界，不发出求解查询。
    pub fn structural_unsigned_upper(&self, sym: Sym) -> Option<u128> {
        self.translate_exp(&Exp::Var(sym)).structural_unsigned_upper()
    }

    /// 返回 true 仅表示实验模式已经处理；未证明时明确计数并加入安全前提。
    pub(crate) fn no_smt_safety(&mut self, condition: &Exp<Sym>, info: SourceLoc) -> bool {
        if !self.no_smt() {
            return false;
        }
        if self.structural_bool(condition) == Some(true) {
            record("structurally_proved_checks", info);
        } else {
            record("assumed_safe_checks", info);
            self.assert(condition.clone());
        }
        true
    }

    pub(crate) fn structural_int_bounds(&self, exp: &Exp<Sym>) -> Option<(i128, i128)> {
        let mut value = self.translate_exp(exp);
        value.simplify();
        let range = unsafe { bitvector_range(self.ctx, value.z3_ast)? };
        Some((range.min, range.max))
    }

    /// 容量只需覆盖所有值臂。读取原始绑定，避免首次读值时化简整个守卫。
    pub(crate) fn capacity_int_bounds(&self, exp: &Exp<Sym>) -> Option<(i128, i128)> {
        let value = self.translate_exp_with_replay(exp, true);
        let range = unsafe { bitvector_range_with(self.ctx, value.z3_ast, |_, _| None, RangeMode::Capacity)? };
        Some((range.min, range.max))
    }

    /// 共享常量选择的两条位宽可按偏移判等，前提是符号扩展前的偏移不会回绕。
    pub(crate) fn prove_equal_bit_width(&mut self, left: &Exp<Sym>, right: &Exp<Sym>) -> bool {
        let prove = || {
            let (left, left_outer) = self.translate_exp(left).split_constant_offset()?;
            let (right, right_outer) = self.translate_exp(right).split_constant_offset()?;
            let left = left.syntactic_sign_extension_base()?;
            let right = right.syntactic_sign_extension_base()?;
            let (left, left_inner) = left.split_constant_offset()?;
            let (right, right_inner) = right.split_constant_offset()?;
            if left.z3_ast != right.z3_ast || !left.rewrite_kind(decl_kind::ITE) {
                return None;
            }

            // 只读取共享选择的常量值臂，无需求守卫的取值，也不展开其他符号运算。
            let z3 = self.ctx.z3_ctx;
            let width = unsafe { bv_width(z3, left.z3_ast) }?;
            let [_, yes, no]: [_; 3] = left.rewrite_args().try_into().ok().expect("条件选择有三个操作数");
            let yes = unsafe { bitvector_numeral_u128(z3, yes.z3_ast) }?;
            let no = unsafe { bitvector_numeral_u128(z3, no.z3_ast) }?;
            let (yes, no) = (signed_bits(yes, width), signed_bits(no, width));
            let signed_max = i128::MAX >> (128 - width);
            let min = yes.min(no).checked_add(left_inner.min(right_inner))?;
            let max = yes.max(no).checked_add(left_inner.max(right_inner))?;
            Some(
                min >= !signed_max
                    && max <= signed_max
                    && left_inner.wrapping_add(left_outer) == right_inner.wrapping_add(right_outer),
            )
        };
        if prove() != Some(true) {
            return false;
        }
        self.record_check_result(&Unsat, self.z3_solver);
        true
    }

    pub(crate) fn structural_scalar(&mut self, sym: Sym, ty: &crate::ir::Ty<Name>) -> Option<Val<B>> {
        if matches!(ty, crate::ir::Ty::Bool) {
            return self.structural_bool(&Exp::Var(sym)).map(Val::Bool);
        }
        let value = self.structural_i128(sym)?;
        match ty {
            crate::ir::Ty::I128 => Some(Val::I128(value)),
            crate::ir::Ty::I64 => Some(Val::I64(i64::try_from(value).ok()?)),
            crate::ir::Ty::Bits(_) | crate::ir::Ty::AnyBits => {
                let width = self.length(sym)?;
                if width <= 64 {
                    Some(Val::Bits(B::new(value as u64, width)))
                } else if B::MAX_WIDTH >= 128 {
                    Some(Val::Bits(B::from_bytes(&(value as u128).to_be_bytes()).slice(0, width)?))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(crate) fn structural_i128(&mut self, sym: Sym) -> Option<i128> {
        let mut ast = self.translate_exp(&Exp::Var(sym));
        ast.simplify();
        let bits = unsafe { bitvector_numeral_u128(self.ctx.z3_ctx, ast.z3_ast)? };
        let width = self.length(sym)?;
        Some(signed_bits(bits, width))
    }
}

fn signed_bits(bits: u128, width: u32) -> i128 {
    ((bits << (128 - width)) as i128) >> (128 - width)
}

type StructuralBoolKey = (Z3_ast, bool);

// 每个 Context 独占表。键区分原生默认参数与 Isla 的三项 BV 参数。
#[derive(Default)]
pub(super) struct StructuralBoolCache {
    entries: ahash::AHashMap<StructuralBoolKey, (Option<bool>, Z3_ast)>,
    insertion_order: VecDeque<StructuralBoolKey>,
}

#[cfg(test)]
thread_local! {
    // 只记录交给缓存持有的引用。
    static CACHED_AST_REFERENCES: Cell<usize> = const { Cell::new(0) };
}

impl StructuralBoolCache {
    pub(super) fn clear(&mut self, z3: Z3_context) {
        self.insertion_order.clear();
        for ((input, _), (_, output)) in self.entries.drain() {
            release_cached_asts(z3, input, output);
        }
    }

    fn insert(&mut self, input: Ast<'_>, default_params: bool, truth: Option<bool>, residual: &Ast<'_>) {
        // 每个 Context 至多保留 16,384 对输入和残余引用。
        const MAX_ENTRIES: usize = 16_384;
        let z3 = input.ctx.z3_ctx;
        let key = (input.z3_ast, default_params);
        let output = residual.clone();
        let previous = self.entries.insert(key, (truth, output.z3_ast));
        std::mem::forget(input);
        std::mem::forget(output);
        #[cfg(test)]
        CACHED_AST_REFERENCES.set(CACHED_AST_REFERENCES.get() + 2);
        if let Some((_, output)) = previous {
            release_cached_asts(z3, key.0, output);
            return;
        }
        if self.entries.len() > MAX_ENTRIES {
            let oldest = self.insertion_order.pop_front().unwrap();
            let (_, output) = self.entries.remove(&oldest).unwrap();
            release_cached_asts(z3, oldest.0, output);
        }
        self.insertion_order.push_back(key);
    }
}

fn release_cached_asts(z3: Z3_context, input: Z3_ast, output: Z3_ast) {
    for ast in [input, output] {
        unsafe { Z3_dec_ref(z3, ast) };
        #[cfg(test)]
        CACHED_AST_REFERENCES.set(CACHED_AST_REFERENCES.get() - 1);
    }
}

impl<'ctx> Ast<'ctx> {
    fn syntactic_sign_extension_base(&self) -> Option<Self> {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let (base, repeated) = rewrite::sign_extension_base(z3, self.z3_ast)?;
            if let Some(repeated) = repeated {
                let high = rewrite::bitvector_width(z3, base) - 1;
                if rewrite::extract_bitfield(z3, repeated) != Some((base, high, high)) {
                    return None;
                }
            }
            Z3_inc_ref(z3, base);
            Some(Self { ctx: self.ctx, z3_ast: base })
        }
    }

    /// 位向量加减常量可按模累积。遇到第二个符号加数时停止判定。
    fn split_constant_offset(mut self) -> Option<(Self, i128)> {
        let z3 = self.ctx.z3_ctx;
        let width = unsafe { bv_width(z3, self.z3_ast) }.filter(|&width| width <= 128)?;
        let mut offset = 0u128;
        while !crate::executor::program_control::stopping() {
            if self.rewrite_kind(decl_kind::BADD) {
                let mut base = None;
                for arg in self.rewrite_args() {
                    if let Some(value) = unsafe { bitvector_numeral_u128(z3, arg.z3_ast) } {
                        offset = offset.wrapping_add(value);
                    } else if base.replace(arg).is_some() {
                        return None;
                    }
                }
                self = base?;
            } else if self.rewrite_kind(decl_kind::BSUB) {
                let [base, subtrahend]: [_; 2] = self.rewrite_args().try_into().ok().expect("位向量减法有两个操作数");
                offset = offset.wrapping_sub(unsafe { bitvector_numeral_u128(z3, subtrahend.z3_ast) }?);
                self = base;
            } else {
                return Some((self, signed_bits(offset, width)));
            }
        }
        None
    }

    pub(super) fn structural_bool(&mut self) -> Option<bool> {
        #[cfg(test)]
        finite_domain::STRUCTURAL_BOOLS.set(finite_domain::STRUCTURAL_BOOLS.get() + 1);
        if !self.ctx.has_unbounded_rewriting() {
            return self.structural_bool_uncached().flatten();
        }
        if let Some((truth, residual)) = self.cached_structural_bool() {
            *self = residual;
            return truth;
        }
        // 化简可能释放输入，先为缓存保活。
        let input = self.clone();
        let truth = self.structural_bool_uncached()?;
        if self.ctx.has_unbounded_rewriting() && !crate::executor::program_control::stopping() {
            input.cache_structural_bool(truth, self);
        }
        truth
    }

    fn structural_bool_key(&self) -> (Z3_ast, bool) {
        (self.z3_ast, SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default))
    }

    pub(super) fn cached_structural_bool(&self) -> Option<(Option<bool>, Self)> {
        let z3 = self.ctx.z3_ctx;
        self.ctx.structural_bools.borrow().entries.get(&self.structural_bool_key()).map(|&(truth, z3_ast)| {
            unsafe { Z3_inc_ref(z3, z3_ast) };
            (truth, Self { ctx: self.ctx, z3_ast })
        })
    }

    pub(super) fn cache_structural_bool(self, truth: Option<bool>, residual: &Self) {
        let key = self.structural_bool_key();
        let mut cache = self.ctx.structural_bools.borrow_mut();
        if cache.entries.contains_key(&key) {
            return;
        }
        cache.insert(self, key.1, truth, residual);
    }

    pub(super) fn structural_bool_uncached(&mut self) -> Option<Option<bool>> {
        if let Some(value) = self.structural_bool_fast() {
            return Some(Some(value));
        }
        self.simplify_structural().then(|| self.simplified_bool())
    }

    pub(super) fn structural_bool_fast(&mut self) -> Option<bool> {
        if let Some(value) = unsafe { structural_comparison(self.ctx, self.z3_ast) } {
            return Some(value);
        }
        if self.ctx.has_unbounded_rewriting() {
            if let Some(value) = self.get_bool_value() {
                return Some(value);
            }
            if let Some(value) = self.boolean_constant_rewrite() {
                *self = Ast::mk_bool(self.ctx, value);
                return Some(value);
            }
        }
        None
    }

    pub(super) fn simplified_bool(&self) -> Option<bool> {
        self.get_bool_value().or_else(|| unsafe { structural_comparison(self.ctx, self.z3_ast) })
    }

    #[cfg(test)]
    pub(super) fn reference_structural_bool(&mut self) -> Option<bool> {
        if let Some(value) = unsafe { structural_comparison(self.ctx, self.z3_ast) } {
            return Some(value);
        }
        self.simplify_native();
        self.get_bool_value().or_else(|| unsafe { structural_comparison(self.ctx, self.z3_ast) })
    }

    pub(super) fn boolean_constant_rewrite(&self) -> Option<bool> {
        // 这些规则的原生残余必为 true/false。即使另一侧含符号值也可判定。
        unsafe {
            let z3 = self.ctx.z3_ctx;
            let (app, kind) = rewrite::application(z3, self.z3_ast)?;
            let arg = |i| Z3_get_app_arg(z3, app, i);
            let truth = |i| match Z3_get_bool_value(z3, arg(i)) {
                Z3_L_TRUE => Some(true),
                Z3_L_FALSE => Some(false),
                _ => None,
            };
            if kind == decl_kind::EQ {
                return (arg(0) == arg(1)).then_some(true);
            }
            if kind == decl_kind::NOT {
                return truth(0).map(|value| !value);
            }
            if kind == decl_kind::AND || kind == decl_kind::OR {
                let absorbing = kind == decl_kind::OR;
                return (0..Z3_get_app_num_args(z3, app)).any(|i| truth(i) == Some(absorbing)).then_some(absorbing);
            }
            None
        }
    }
}

#[derive(Clone, Copy)]
struct BitvectorRange {
    min: i128,
    max: i128,
    unsigned_upper: u128,
}

impl Ast<'_> {
    pub(super) fn structural_unsigned_upper(&self) -> Option<u128> {
        unsafe { bitvector_range(self.ctx, self.z3_ast) }.map(|range| range.unsigned_upper)
    }

    pub(super) fn structural_signed_bounds(
        &self,
        known: impl Fn(Z3_ast, u32) -> Option<(i128, i128)>,
    ) -> Option<(i128, i128)> {
        unsafe { bitvector_range_with(self.ctx, self.z3_ast, known, RangeMode::Structural) }
            .map(|range| (range.min, range.max))
    }
}

impl BitvectorRange {
    fn from_upper(upper: u128, mask: u128) -> Self {
        let signed_max = (mask >> 1) as i128;
        Self {
            min: if upper <= signed_max as u128 { 0 } else { !signed_max },
            max: upper.min(signed_max as u128) as i128,
            unsigned_upper: upper,
        }
    }

    fn intersect_signed(self, min: i128, max: i128, mask: u128) -> Self {
        let min = self.min.max(min);
        let max = self.max.min(max);
        let upper = if min < 0 && max >= 0 { mask } else { (max as u128) & mask };
        Self { min, max, unsigned_upper: self.unsigned_upper.min(upper) }
    }
}

unsafe fn bv_width(z3: Z3_context, ast: Z3_ast) -> Option<u32> {
    let sort = Z3_get_sort(z3, ast);
    (Z3_get_sort_kind(z3, sort) == SortKind::BV).then(|| Z3_get_bv_sort_size(z3, sort))
}

unsafe fn bitvector_range(ctx: &Context, root: Z3_ast) -> Option<BitvectorRange> {
    bitvector_range_with(ctx, root, |_, _| None, RangeMode::Structural)
}

enum RangeMode {
    Structural,
    Capacity,
}

unsafe fn bitvector_range_with(
    ctx: &Context,
    root: Z3_ast,
    known: impl Fn(Z3_ast, u32) -> Option<(i128, i128)>,
    mode: RangeMode,
) -> Option<BitvectorRange> {
    enum Visit {
        Enter(Z3_ast),
        OperandsReady(Z3_ast),
        SignBaseReady { ast: Z3_ast, base: Z3_ast },
    }

    let z3 = ctx.z3_ctx;
    let mut bounds = HashMap::new();
    let mut pending = vec![Visit::Enter(root)];
    // Z3 在本次查询持有整棵 AST；共享子式可直接用 AST 指针为键。
    while let Some(visit) = pending.pop() {
        if matches!(mode, RangeMode::Capacity) && crate::executor::program_control::stopping() {
            return None;
        }
        let (ast, children_ready, sign_base) = match visit {
            Visit::Enter(ast) => (ast, false, None),
            Visit::OperandsReady(ast) => (ast, true, None),
            Visit::SignBaseReady { ast, base } => (ast, true, Some(base)),
        };
        if bounds.contains_key(&ast) {
            continue;
        }
        let Some(width) = bv_width(z3, ast).filter(|&width| width <= 128) else {
            bounds.insert(ast, None);
            continue;
        };
        let mask = u128::MAX >> (128 - width);
        let from_upper = |upper| BitvectorRange::from_upper(upper, mask);
        let full = from_upper(mask);
        let with_signed = |(min, max)| full.intersect_signed(min, max, mask);
        if let Some((min, max)) = known(ast, width) {
            bounds.insert(ast, Some(with_signed((min, max))));
            continue;
        }
        if let Some(base) = sign_base {
            let range: BitvectorRange = bounds[&base].unwrap();
            bounds.insert(ast, Some(with_signed((range.min, range.max))));
            continue;
        }
        if let Some(value) = bitvector_numeral_u128(z3, ast) {
            let signed = signed_bits(value, width);
            bounds.insert(ast, Some(with_signed((signed, signed))));
            continue;
        }
        let Some((app, kind)) = rewrite::application(z3, ast) else {
            if matches!(mode, RangeMode::Capacity) {
                return None;
            }
            bounds.insert(ast, Some(full));
            continue;
        };
        let arg = |index| Z3_get_app_arg(z3, app, index);
        let arity = Z3_get_app_num_args(z3, app);
        if !children_ready && kind == decl_kind::CONCAT && bitvector_numeral_u128(z3, arg(0)).is_none() {
            Z3_inc_ref(z3, ast);
            let concat = Ast { ctx, z3_ast: ast };
            let base = match mode {
                RangeMode::Capacity => concat.syntactic_sign_extension_base(),
                RangeMode::Structural => concat.sign_extension_parts().map(|(base, _)| base),
            };
            if let Some(base) = base {
                // base 由根 AST 保活。原生化简可中断，回访时沿用首次识别的依赖。
                pending.push(Visit::SignBaseReady { ast, base: base.z3_ast });
                pending.push(Visit::Enter(base.z3_ast));
                continue;
            }
        }
        let negated = if kind == decl_kind::BMUL && arity == 2 {
            (0..2).find(|&index| bitvector_numeral_u128(z3, arg(1 - index)) == Some(mask))
        } else {
            None
        };
        let args = match kind {
            decl_kind::ITE => 1..3,
            decl_kind::ZERO_EXT | decl_kind::SIGN_EXT | decl_kind::EXTRACT | decl_kind::BNEG => 0..1,
            decl_kind::BAND | decl_kind::CONCAT | decl_kind::BADD | decl_kind::BSUB => 0..arity,
            decl_kind::BMUL | decl_kind::BSHL => 0..arity,
            _ => {
                // 自由变量可以取遍本身的位宽。未知运算的全域只是占位，
                // 不能经零扩展变成看似可用的载荷容量。
                if matches!(mode, RangeMode::Capacity) && !(arity == 0 && kind == decl_kind::UNINTERPRETED) {
                    return None;
                }
                bounds.insert(ast, Some(full));
                continue;
            }
        };
        if !children_ready {
            pending.push(Visit::OperandsReady(ast));
            pending.extend(args.rev().map(|index| Visit::Enter(arg(index))));
            continue;
        }

        let operand = |index| bounds[&arg(index)];
        let range = (|| {
            if negated.is_some() || kind == decl_kind::BNEG {
                let value = operand(negated.unwrap_or(args.start))?;
                let (min, max) = (value.max.checked_neg()?, value.min.checked_neg()?);
                return (min >= full.min && max <= full.max).then(|| with_signed((min, max)));
            }
            match kind {
                decl_kind::SIGN_EXT => {
                    let value = operand(args.start)?;
                    Some(with_signed((value.min, value.max)))
                }
                decl_kind::ITE => {
                    let (a, b) = (operand(1)?, operand(2)?);
                    Some(from_upper(a.unsigned_upper.max(b.unsigned_upper)).intersect_signed(
                        a.min.min(b.min),
                        a.max.max(b.max),
                        mask,
                    ))
                }
                decl_kind::ZERO_EXT => Some(from_upper(operand(0)?.unsigned_upper)),
                decl_kind::EXTRACT => {
                    let decl = Z3_get_app_decl(z3, app);
                    let low = u32::try_from(Z3_get_decl_int_parameter(z3, decl, 1)).unwrap();
                    let value = operand(0)?;
                    // 截取低位且两端都能用目标有符号位宽表示时，负数也保持原值。
                    if matches!(mode, RangeMode::Capacity) && low == 0 && value.min >= full.min && value.max <= full.max
                    {
                        return Some(with_signed((value.min, value.max)));
                    }
                    Some(from_upper((value.unsigned_upper >> low).min(mask)))
                }
                decl_kind::BAND => {
                    let upper =
                        args.map(operand).try_fold(mask, |upper, value| Some(upper.min(value?.unsigned_upper)))?;
                    Some(from_upper(upper))
                }
                decl_kind::CONCAT => {
                    let mut upper = 0u128;
                    for index in args {
                        let width = bv_width(z3, arg(index)).unwrap();
                        upper = (upper.checked_shl(width).unwrap_or(0)) | operand(index)?.unsigned_upper;
                    }
                    Some(from_upper(upper))
                }
                decl_kind::BADD => {
                    let upper = args
                        .clone()
                        .map(operand)
                        .try_fold(0u128, |upper, value| upper.checked_add(value?.unsigned_upper))
                        .filter(|&upper| upper <= mask);
                    let signed = args.map(operand).try_fold((0i128, 0i128), |(min, max), value| {
                        let value = value?;
                        Some((min.checked_add(value.min)?, max.checked_add(value.max)?))
                    });
                    match signed.filter(|&(min, max)| min >= full.min && max <= full.max) {
                        Some((min, max)) => Some(from_upper(upper.unwrap_or(mask)).intersect_signed(min, max, mask)),
                        None => upper.map(from_upper),
                    }
                }
                decl_kind::BMUL => {
                    let (min, max) = args.map(operand).try_fold((1i128, 1i128), |(min, max), value| {
                        let value = value?;
                        let endpoints = [
                            min.checked_mul(value.min)?,
                            min.checked_mul(value.max)?,
                            max.checked_mul(value.min)?,
                            max.checked_mul(value.max)?,
                        ];
                        Some((*endpoints.iter().min().unwrap(), *endpoints.iter().max().unwrap()))
                    })?;
                    (min >= full.min && max <= full.max).then(|| with_signed((min, max)))
                }
                decl_kind::BSHL => {
                    let shift = bitvector_numeral_u128(z3, arg(1))?;
                    if shift >= u128::from(width) {
                        return Some(with_signed((0, 0)));
                    }
                    let factor = 1i128.checked_shl(shift as u32).filter(|&value| value > 0)?;
                    let value = operand(0)?;
                    let (min, max) = (value.min.checked_mul(factor)?, value.max.checked_mul(factor)?);
                    (min >= full.min && max <= full.max).then(|| with_signed((min, max)))
                }
                decl_kind::BSUB => {
                    let (a, b) = (operand(0)?, operand(1)?);
                    let (min, max) = (a.min.checked_sub(b.max)?, a.max.checked_sub(b.min)?);
                    (min >= full.min && max <= full.max).then(|| with_signed((min, max)))
                }
                _ => unreachable!("范围递推只访问已识别的运算"),
            }
        })();
        // 位向量越过本身的有符号边界时会回绕，未经证明不能沿用数学区间。
        let range = match mode {
            RangeMode::Structural => range.unwrap_or(full),
            RangeMode::Capacity => range?,
        };
        bounds.insert(ast, Some(range));
    }
    bounds[&root]
}

unsafe fn structural_comparison(ctx: &Context, ast: Z3_ast) -> Option<bool> {
    let z3 = ctx.z3_ctx;
    let mut ast = ast;
    let mut negated = false;
    let (app, kind) = loop {
        let (app, kind) = rewrite::application(z3, ast)?;
        if kind != decl_kind::NOT {
            break (app, kind);
        }
        negated = !negated;
        ast = Z3_get_app_arg(z3, app, 0);
    };
    if Z3_get_app_num_args(z3, app) != 2 {
        return None;
    }
    let left = Z3_get_app_arg(z3, app, 0);
    let right = Z3_get_app_arg(z3, app, 1);
    let result = match kind {
        decl_kind::ULT | decl_kind::ULEQ => {
            let limit = bitvector_numeral_u128(z3, right)?;
            let bound = bitvector_range(ctx, left)?.unsigned_upper;
            (bound < limit || (kind == decl_kind::ULEQ && bound == limit)).then_some(true)
        }
        decl_kind::SLT | decl_kind::SLEQ | decl_kind::SGT | decl_kind::SGEQ => {
            // 常量阈值与有符号区间比较。区间跨过阈值或运算可能回绕时保留未决分支。
            if !rewrite::is_bitvector_numeral(z3, left) && !rewrite::is_bitvector_numeral(z3, right) {
                return None;
            }
            let (a, b) = if kind == decl_kind::SGT || kind == decl_kind::SGEQ { (right, left) } else { (left, right) };
            let (a, b) = (bitvector_range(ctx, a)?, bitvector_range(ctx, b)?);
            let inclusive = kind == decl_kind::SLEQ || kind == decl_kind::SGEQ;
            if a.max < b.min || (inclusive && a.max == b.min) {
                Some(true)
            } else if a.min > b.max || (!inclusive && a.min == b.max) {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    };
    result.map(|value| value != negated)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    // 每层的两个输出共享上一层的选择，同一合取比较各层的输出。
    // 每条等式单独遍历值臂会重复扫描所有更浅的层。
    fn shared_choice_predicate<'ctx>(ctx: &'ctx Context, depth: usize) -> Ast<'ctx> {
        let mut solver = Solver::<B64>::new(ctx);
        let mut guard = || {
            let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(sym))
        };
        let [zero, one, two, three] = [0, 1, 2, 3].map(|v| Ast::mk_bv_u64(ctx, 129, v));
        let mut a = guard().ite(&one, &two);
        let mut b = guard().ite(&two, &three);
        let mut predicate = Ast::mk_bool(ctx, true);
        for _ in 0..depth {
            let next = guard().ite(&a, &b);
            b = guard().ite(&b, &guard().ite(&a, &three));
            a = next;
            predicate = predicate.mk_and(&a.mk_eq(&zero).mk_not()).mk_and(&b.mk_eq(&zero).mk_not());
        }
        predicate
    }

    #[test]
    fn structural_bool_folds_shared_choice_equalities_once() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut predicate = shared_choice_predicate(&ctx, 4096);
        AST_SIMPLIFY_CALLS.set(0);
        assert_eq!(predicate.structural_bool(), Some(true));
        assert_eq!(predicate.get_bool_value(), Some(true));
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 12_293);
        assert_eq!(AST_SIMPLIFY_CALLS.get(), 0);
    }

    #[test]
    fn choice_fold_reuses_shared_prefix_across_distinct_roots() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let prefix = shared_choice_predicate(&ctx, 128);
        for iteration in 0..32 {
            let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            let test = solver.translate_exp(&Exp::Var(guard));
            let mut root = prefix.mk_and(&test);
            assert_eq!(root.structural_bool(), None);
            assert_eq!(root.z3_ast, test.z3_ast);
            assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), if iteration == 0 { 389 } else { 0 });
        }
    }

    #[test]
    fn choice_fold_preserves_join_when_a_symbol_is_rebound_and_rolled_back() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let bits = |n| Exp::Bits64(B64::new(n, 8));
        let value = solver.define_const(bits(1), info);
        let [before, after] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
        // 每层都依赖当前绑定，八层使等式自身达到登记门槛。重复同一守卫便于精确核对残余。
        let joined = (0..8)
            .fold(Exp::Var(value), |arm, _| Exp::Ite(Box::new(Exp::Var(guard)), Box::new(arm), Box::new(bits(2))));
        let predicate = Exp::Eq(Box::new(joined), Box::new(bits(0)));
        let check = |solver: &Solver<'_, B64>, outer, expected, comparisons| {
            let mut result = solver.translate_exp(&outer).mk_and(&solver.translate_exp(&predicate));
            let residual = solver.translate_exp(&expected);
            assert_eq!(result.structural_bool(), residual.get_bool_value());
            assert_eq!(result.z3_ast, residual.z3_ast);
            assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), comparisons);
        };
        check(&solver, Exp::Var(before), Exp::Bool(false), 10);
        let tx = solver.start_transaction_with_guard(Some(Exp::Var(guard)));
        solver.add(Def::DefineConst(value, bits(0)));
        check(&solver, Exp::Bool(true), Exp::Var(guard), 10);
        solver.rollback_transaction(tx);
        // 更换外层守卫，整根结构布尔缓存无法命中，只有恢复的等式可以复用。
        check(&solver, Exp::Var(after), Exp::Bool(false), 0);
    }

    #[test]
    fn structural_bool_rejects_choice_unequal_to_itself_plus_zero() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let p = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let [a, b] = std::array::from_fn(|_| {
            let sym = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(sym))
        });
        let v = solver.translate_exp(&Exp::Var(p)).ite(&a, &b);
        let mut impossible = v.mk_eq(&v.mk_bvadd(&Ast::mk_bv_u64(&ctx, 8, 0))).mk_not();
        assert_eq!(impossible.structural_bool(), Some(false));
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 0);
    }

    #[test]
    fn structural_bool_skips_shared_choice_for_symbolic_targets() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut choice = Ast::mk_bv_u64(&ctx, 8, 0);
        for i in 1..=16 {
            let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            choice = solver.translate_exp(&Exp::Var(guard)).ite(&Ast::mk_bv_u64(&ctx, 8, i), &choice);
        }
        let mut predicate = Ast::mk_bool(&ctx, true);
        for _ in 0..8 {
            let target = solver.declare_bitvector(8, SourceLoc::unknown());
            predicate = predicate.mk_and(&choice.mk_eq(&solver.translate_exp(&Exp::Var(target))));
        }
        assert_eq!(predicate.structural_bool(), None);
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 0);
    }

    #[test]
    fn structural_bool_distinguishes_choice_targets() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let guard = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let [one, two, three] = [1, 2, 3].map(|v| Ast::mk_bv_u64(&ctx, 8, v));
        let choice = solver.translate_exp(&Exp::Var(guard)).ite(&one, &two);
        let mut both = choice.mk_eq(&one).mk_and(&two.mk_eq(&choice));
        assert_eq!(both.structural_bool(), Some(false));
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 6);

        let distinct = Ast::mk_distinct(&ctx, [three.z3_ast, choice.z3_ast].into_iter());
        assert_eq!(distinct.clone().structural_bool(), Some(true));
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 3);

        let mut same_target = distinct.mk_and(&choice.mk_eq(&one.mk_bvadd(&two)).mk_not());
        assert_eq!(same_target.structural_bool(), Some(true));
        assert_eq!(rewrite::choice::CHOICE_COMPARISONS.get(), 3);
    }

    #[test]
    fn interrupted_choice_fold_keeps_input_out_of_cache() {
        use crate::executor::program_control::{interrupted, stop_after_checks};
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut predicate = shared_choice_predicate(&ctx, 64);
        let original = predicate.z3_ast;
        let result = stop_after_checks(8, || (predicate.structural_bool(), interrupted()));
        assert_eq!(result, (None, true));
        assert_eq!(predicate.z3_ast, original);
        assert!(predicate.cached_structural_bool().is_none());
        assert_eq!(predicate.structural_bool(), Some(true));
    }

    #[test]
    fn structural_bool_keeps_symbolic_choice_guards_and_leaf_equalities() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let [a, b] = std::array::from_fn(|_| {
            let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(sym))
        });
        let x = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(x));
        let [one, two, three] = [1, 2, 3].map(|v| Ast::mk_bv_u64(&ctx, 8, v));
        let choice = a.ite(&one, &b.ite(&two, &x));
        let y = solver.declare_bitvector(8, SourceLoc::unknown());
        let symbolic = a.ite(&x, &solver.translate_exp(&Exp::Var(y)));
        let unknown = three.mk_eq(&choice);
        let expected = a.mk_not().mk_and(&b.mk_not()).mk_and(&x.mk_eq(&three));
        let mut residual = unknown.clone();
        assert_eq!(residual.structural_bool(), None);
        rewrite_tests::equivalent(&ctx, &residual, &expected);
        for mut impossible in [
            unknown.mk_and(&choice.mk_eq(&three).mk_not()),
            symbolic.mk_eq(&three).mk_and(&symbolic.mk_eq(&one.mk_bvadd(&two)).mk_not()),
            a.ite(&one, &two).mk_eq(&one).mk_and(&a.mk_not()),
            three.mk_eq(&b.ite(&one, &two)).mk_or(&choice.mk_eq(&choice).mk_not()),
        ] {
            assert_eq!(impossible.structural_bool(), Some(false));
            assert_eq!(impossible.get_bool_value(), Some(false));
        }
    }

    #[test]
    #[ignore = "对照原生化简与结构判定的耗时"]
    fn benchmark_shared_choice_equalities() {
        configure_tastic(Tactic::Qfaufbv);
        for depth in [512, 1024, 2048, 4096, 8192] {
            let ctx = Context::new(Config::new());
            let mut predicate = shared_choice_predicate(&ctx, depth);
            let mut native = predicate.clone();
            AST_SIMPLIFY_CALLS.set(0);
            let start = std::time::Instant::now();
            assert_eq!(native.reference_structural_bool(), Some(true));
            let baseline = start.elapsed();
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
            let start = std::time::Instant::now();
            assert_eq!(predicate.structural_bool(), Some(true));
            let elapsed = start.elapsed();
            assert_eq!(predicate.z3_ast, native.z3_ast);
            assert_eq!(AST_SIMPLIFY_CALLS.get(), 1);
            eprintln!("层数 {depth}，原生 {baseline:?}，结构判定 {elapsed:?}");
        }
    }

    #[test]
    fn structural_bool_cache_evicts_only_the_first_inserted_key_and_releases_references() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let truth = Ast::mk_bool(&context, true);
        let inputs: Vec<_> = (0..=16_384)
            .map(|value| {
                let bits = Ast::mk_bv_u64(&context, 16, value);
                truth.mk_or(&bits.mk_eq(&bits))
            })
            .collect();
        let default_params = SMT_CONFIG.get().is_some_and(|config| config.tactic == Tactic::Default);
        let key = |index: usize| (inputs[index].z3_ast, default_params);

        for input in &inputs[..16_384] {
            assert_eq!(input.clone().structural_bool(), Some(true));
        }
        {
            let mut cache = context.structural_bools.borrow_mut();
            assert_eq!(cache.entries.len(), 16_384);
            cache.insert(inputs[0].clone(), default_params, Some(true), &inputs[0]);
            assert_eq!(CACHED_AST_REFERENCES.get(), 32_768);
        }
        let mut hit = inputs[0].clone();
        assert_eq!(hit.structural_bool(), Some(true));
        assert_eq!(hit.z3_ast, inputs[0].z3_ast);
        assert_eq!(inputs[16_384].clone().structural_bool(), Some(true));

        let mut cache = context.structural_bools.borrow_mut();
        assert!(!cache.entries.contains_key(&key(0)));
        for index in 1..=16_384 {
            assert_eq!(cache.entries.get(&key(index)), Some(&(Some(true), truth.z3_ast)), "键 {index} 应当命中");
        }
        assert_eq!(CACHED_AST_REFERENCES.get(), 32_768);
        cache.clear(context.z3_ctx);
        assert_eq!(CACHED_AST_REFERENCES.get(), 0);
    }

    #[test]
    fn capacity_bounds_follow_signed_values_and_wraparound() {
        use Exp::*;
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let product = |left, right| {
            let choice = Ite(Box::new(Var(guard)), Box::new(bits64(left, 16)), Box::new(bits64(right, 16)));
            Bvmul(Box::new(choice), Box::new(bits64(3, 16)))
        };
        for (left, right, expected) in [(0xfffe, 3, (-6, 9)), (0, 0, (0, 0)), (42, 43, (-128, 127))] {
            let low = Extract(7, 0, Box::new(product(left, right)));
            let sign = Extract(7, 7, Box::new(low.clone()));
            let word = Concat(Box::new(sign), Box::new(low));
            let len = solver.define_const(SignExtend(119, Box::new(word)), info);
            let before = AST_SIMPLIFY_CALLS.get();
            assert_eq!(solver.capacity_int_bounds(&Var(len)), Some(expected));
            assert_eq!(AST_SIMPLIFY_CALLS.get() - before, 0);
        }
        let small = Ite(Box::new(Var(guard)), Box::new(bits64(42, 8)), Box::new(bits64(43, 8)));
        let wrapped = Bvmul(Box::new(small), Box::new(bits64(3, 8)));
        assert_eq!(solver.capacity_int_bounds(&wrapped), None);
        assert_eq!(solver.structural_int_bounds(&wrapped), Some((-128, 127)));
    }

    #[test]
    fn range_walk_classifies_sign_concat_once() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        let base = solver.translate_exp(&Exp::Var(symbol));
        let sign = base.extract(7, 7);
        let value = sign.mk_concat(&sign.mk_concat(&base));
        let before = crate::smt::AST_SIMPLIFY_CALLS.get();

        let range = unsafe { bitvector_range(&ctx, value.z3_ast) }.unwrap();

        assert_eq!((range.min, range.max), (-128, 127));
        // 原生化简可能被程序限时打断，已登记的依赖必须沿用首次识别结果。
        assert_eq!(crate::smt::AST_SIMPLIFY_CALLS.get() - before, 1);
    }

    #[test]
    fn define_const_simplifies_only_when_value_is_read() {
        configure_tastic(Tactic::Qfaufbv);
        let info = SourceLoc::unknown();
        for no_smt in [true, false] {
            let mut config = Config::new();
            config.solver_options.no_smt = no_smt;
            let context = Context::new(config);
            let mut solver = Solver::<B64>::new(&context);
            let input = solver.define_const(bits64(2, 8), info);
            let add = |amount| Exp::Bvadd(Box::new(Exp::Var(input)), Box::new(bits64(amount, 8)));

            // 参照原路径，在定义时解析绑定并立即化简。
            let mut expected: Vec<_> = (0..16).map(|amount| solver.translate_exp(&add(amount))).collect();
            for value in &mut expected {
                value.simplify();
            }

            let before = AST_SIMPLIFY_CALLS.get();
            let derived: Vec<_> = (0..16).map(|amount| solver.define_const(add(amount), info)).collect();
            for &symbol in &derived {
                assert_eq!(solver.length(symbol), Some(8));
                assert_eq!(solver.scalar_sort(symbol), Some(Ty::BitVec(8)));
                assert!(solver.is_bitvector(symbol));
                assert!(!solver.is_bool(symbol));
            }
            assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "未读值的定义和类型查询无需 Z3 化简");

            let tx = solver.start_transaction();
            solver.add(Def::DefineConst(input, bits64(100, 8)));
            for (index, &symbol) in derived.iter().enumerate() {
                let before = AST_SIMPLIFY_CALLS.get();
                let value = solver.translate_exp(&Exp::Var(symbol));
                assert_eq!(value.z3_ast, expected[index].z3_ast, "延迟化简必须保留定义时的绑定");
                assert_eq!(value.get_numeral_u64().unwrap(), index as u64 + 2);
                assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "读取前已知操作数全为字面量");
                assert_eq!(solver.translate_exp(&Exp::Var(symbol)).z3_ast, value.z3_ast);
                assert_eq!(AST_SIMPLIFY_CALLS.get(), before, "重复读值须复用已化简表达式");
            }
            solver.rollback_transaction(tx);
            assert_eq!(solver.translate_exp(&Exp::Var(input)).get_numeral_u64().unwrap(), 2);
        }
    }

    #[test]
    fn deep_shared_bounds_and_wrapping_arithmetic() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let info = SourceLoc::unknown();
        let condition = solver.declare_const(Ty::Bool, info);
        let mut value = solver.define_const(
            Exp::Ite(Box::new(Exp::Var(condition)), Box::new(bits64(1, 16)), Box::new(bits64(2, 16))),
            info,
        );
        for _ in 0..512 {
            value = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(value)), Box::new(bits64(1, 16))), info);
        }
        for _ in 0..64 {
            let masked = Exp::Bvand(Box::new(Exp::Var(value)), Box::new(bits64(0xfffe, 16)));
            value = solver.define_const(
                Exp::Ite(Box::new(Exp::Var(condition)), Box::new(Exp::Var(value)), Box::new(masked)),
                info,
            );
        }
        let compare = |value, limit| Exp::Bvult(Box::new(Exp::Var(value)), Box::new(bits64(limit, 16)));
        let ast = solver.translate_exp(&compare(value, 515));
        assert_eq!(unsafe { structural_comparison(&context, ast.z3_ast) }, Some(true));

        let wrapped = solver.define_const(Exp::Bvadd(Box::new(Exp::Var(value)), Box::new(bits64(65022, 16))), info);
        let ast = solver.translate_exp(&compare(wrapped, 515));
        assert_eq!(unsafe { structural_comparison(&context, ast.z3_ast) }, None);
    }
}
