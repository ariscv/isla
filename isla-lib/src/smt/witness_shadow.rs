//! 独立模型副本的见证求值；只有完整前提为真才证明SAT，不能据此判断UNSAT。
use super::rewrite::{application, bitvector_numeral_u128, extract_bitfield, sort_kind_raw};
use super::*;
use crate::executor::program_control;

mod array_reads;
mod fast_eval;
mod lock_core;
mod rotated_range;

use array_reads::{
    complete_array_reads, is_missing_concrete_read, repair_array_read_clause, repair_array_read_premises,
    verify_array_reads, verify_completed_model, verify_or_complete_array_reads,
};

const WITNESS_COMPLETION_BUDGET: Duration = Duration::from_secs(1);

#[cfg(test)]
thread_local! {
    static TEST_MODEL_COPIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static EXPIRE_AFTER_QUERY: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

fn witness_time_left(deadline: Instant) -> Duration {
    #[cfg(test)]
    if EXPIRE_AFTER_QUERY.get().is_some_and(|count| z3_timeout::test_query_count() >= count) {
        return Duration::ZERO;
    }
    deadline.saturating_duration_since(Instant::now())
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum WitnessOutcome {
    Hit(SmtResult),
    Missed,
    Expired,
}

use WitnessOutcome::{Expired, Hit, Missed};

fn simplify_witness_formula<'ctx>(
    formula: &Ast<'ctx>,
    bindings: &[(Ast<'ctx>, Ast<'ctx>)],
    deadline: Instant,
) -> Result<Ast<'ctx>, WitnessOutcome> {
    if witness_time_left(deadline).is_zero() {
        return Err(Expired);
    }
    let stopped = || Hit(Error(z3_timeout::expired_bool_proof().unwrap_or(SmtError::ProgramStopped)));
    let mut reduced = formula.substitute_bindings(bindings).ok_or_else(stopped)?;
    if witness_time_left(deadline).is_zero() {
        return Err(Expired);
    }
    if !reduced.simplify() {
        return Err(stopped());
    }
    if witness_time_left(deadline).is_zero() {
        return Err(Expired);
    }
    Ok(reduced)
}

pub(super) struct Bank<'ctx> {
    ctx: &'ctx Context,
    models: Vec<Z3_model>,
}

type WitnessInputs = Vec<(Sym, ConstantValue)>;

/// 跨线程只共享符号编号和标量具体值。接收方重建待验真的求解模型。
#[derive(Clone, Default)]
pub(crate) struct WitnessPool(Option<Arc<[WitnessInputs]>>);

impl WitnessPool {
    pub(crate) fn remap(&mut self, remap: &SymRemap) {
        let Some(mut values) = self.0.take() else { return };
        if program_control::stopping() {
            return;
        }
        for inputs in Arc::make_mut(&mut values) {
            for (sym, _) in inputs {
                if program_control::stopping() {
                    return;
                }
                *sym = remap.get(*sym);
            }
        }
        if !program_control::stopping() {
            self.0 = Some(values);
        }
    }

    pub(super) fn estimated_bytes(&self, seen: &mut HashSet<usize>) -> usize {
        let Some(pool) = &self.0 else { return 0 };
        if !seen.insert(pool.as_ptr() as usize) {
            return 0;
        }
        std::mem::size_of_val(pool.as_ref())
            + pool
                .iter()
                .map(|inputs| {
                    inputs.capacity() * std::mem::size_of::<(Sym, ConstantValue)>()
                        + inputs
                            .iter()
                            .map(|(_, value)| match value {
                                ConstantValue::WideBv(_, numeral) => numeral.to_bytes_with_nul().len(),
                                _ => 0,
                            })
                            .sum::<usize>()
                })
                .sum::<usize>()
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum ConstantValue {
    Bool(bool),
    Bv64(u32, u64),
    WideBv(u32, Box<CStr>),
    Enum(EnumMember),
}

impl<'ctx> Bank<'ctx> {
    #[cfg(test)]
    pub(super) fn len_for_test(&self) -> usize {
        self.models.len()
    }

    pub fn new(ctx: &'ctx Context) -> Self {
        Self { ctx, models: Vec::new() }
    }
    pub fn remember(&mut self, model: Z3_model) {
        if self.models.last() == Some(&model) {
            return;
        }
        unsafe {
            Z3_model_inc_ref(self.ctx.z3_ctx, model);
        }
        self.models.push(model);
        if self.models.len() > 4 {
            let old = self.models.remove(0);
            unsafe {
                Z3_model_dec_ref(self.ctx.z3_ctx, old);
            }
        }
    }

    fn remember_imported(&mut self, model: Z3_model) {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let count = Z3_model_get_num_consts(z3, model);
            if count == 0 {
                return;
            }
            // 导入模型只含接收方接受的标量。保留带其他解释的完整模型。
            let previous = self.models.iter().rposition(|&stored| {
                !program_control::stopping()
                    && Z3_model_get_num_funcs(z3, stored) == 0
                    && Z3_model_get_num_consts(z3, stored) == count
                    && (0..count).all(|index| {
                        if program_control::stopping() {
                            return false;
                        }
                        let decl = Z3_model_get_const_decl(z3, model, index);
                        let value = Z3_model_get_const_interp(z3, model, decl);
                        let stored_value = Z3_model_get_const_interp(z3, stored, decl);
                        !stored_value.is_null() && Z3_is_eq_ast(z3, value, stored_value)
                    })
            });
            if program_control::stopping() {
                return;
            }
            if let Some(index) = previous {
                let stored = self.models.remove(index);
                self.models.push(stored);
            } else {
                self.remember(model);
            }
        }
    }
    /// 优先使用解释项少的模型，避免固定区域执行期间引入的大量临时量。
    /// 批量代入会令目标恒假时拆开该批，留下仍可改变目标的输入。
    pub(super) fn compatible_inputs(
        &self,
        target: &Ast<'ctx>,
        preferred: Option<Z3_model>,
    ) -> Option<(Ast<'ctx>, Vec<(Ast<'ctx>, Ast<'ctx>)>)> {
        let z3 = self.ctx.z3_ctx;
        let inputs = unsafe {
            let Some(model) = preferred
                .or_else(|| self.models.iter().copied().min_by_key(|&model| Z3_model_get_num_consts(z3, model)))
            else {
                return Some((target.clone(), Vec::new()));
            };
            model_bindings(self.ctx, model)
        };
        compatible_bindings(target, inputs)
    }

    /// 固定见证已有的全部常量解释，只有未解释的变量可由独立solver补全。
    /// 局部UNSAT仅表示旧赋值冲突，绝不作为执行查询的UNSAT答案。
    fn local_completion(
        &self,
        terms: &[Z3_ast],
        timeout_ms: u32,
        current_model: Option<Z3_model>,
    ) -> (serde_json::Value, Option<ModelCopy<'ctx>>) {
        let started = Instant::now();
        let Some(source) = current_model.or_else(|| self.models.last().copied()) else {
            return (serde_json::json!({"class":"no_model"}), None);
        };
        unsafe {
            if Z3_model_get_num_funcs(self.ctx.z3_ctx, source) != 0 {
                return (serde_json::json!({"class":"unsupported_functions"}), None);
            }
            let root = owned_ast(
                self.ctx,
                Z3_mk_and(self.ctx.z3_ctx, terms.len().try_into().expect("局部补全前提过多"), terms.as_ptr()),
            );
            let prefix = owned_ast(
                self.ctx,
                Z3_mk_and(self.ctx.z3_ctx, terms.len().saturating_sub(1).try_into().unwrap(), terms.as_ptr()),
            );
            let current = evaluate_bool(self.ctx, source, root.z3_ast, false);
            let target = terms.last().and_then(|goal| evaluate_bool(self.ctx, source, *goal, false));
            let mut data = serde_json::json!({"class":"unclassified","source_constants":Z3_model_get_num_consts(self.ctx.z3_ctx,source),"target_current":target,"prefix_current":evaluate_bool(self.ctx,source,prefix.z3_ast,false),"whole_current":current,"solver_check":false,"timeout_ms":timeout_ms});
            if current == Some(false) {
                data["class"] = serde_json::json!("B_old_assignment_conflict");
                data["proof"] = serde_json::json!("fixed_assignment_evaluates_false");
                data["milliseconds"] = serde_json::json!(started.elapsed().as_secs_f64() * 1000.0);
                return (data, None);
            }
            if current == Some(true) {
                let model =
                    copy_witness_model(self.ctx, source).and_then(|copy| verify_completed_model(copy, root.z3_ast));
                data["class"] =
                    serde_json::json!(if model.is_some() { "already_satisfied" } else { "unverified_model" });
                return (data, model);
            }
            let Some(missing) = missing_scalars(self.ctx, source, root.z3_ast) else {
                data["class"] = serde_json::json!("unsupported_traversal");
                return (data, None);
            };
            data["new_scalars"] = serde_json::json!(missing.len());
            let local =
                LocalSolver { ctx: self.ctx, solver: new_z3_solver(self.ctx.z3_ctx, Tactic::Default.as_c_str(), None) };
            let params = Z3_mk_params(self.ctx.z3_ctx);
            Z3_params_inc_ref(self.ctx.z3_ctx, params);
            Z3_params_set_uint(
                self.ctx.z3_ctx,
                params,
                Z3_mk_string_symbol(self.ctx.z3_ctx, b"timeout\0".as_ptr().cast()),
                timeout_ms,
            );
            Z3_solver_set_params(self.ctx.z3_ctx, local.solver, params);
            Z3_params_dec_ref(self.ctx.z3_ctx, params);
            for i in 0..Z3_model_get_num_consts(self.ctx.z3_ctx, source) {
                if z3_timeout::check_query().is_err() {
                    data["class"] = serde_json::json!("stopped");
                    return (data, None);
                }
                let decl = Z3_model_get_const_decl(self.ctx.z3_ctx, source, i);
                let value = Z3_model_get_const_interp(self.ctx.z3_ctx, source, decl);
                assert!(!value.is_null(), "已枚举的旧常量必须有解释");
                let variable = owned_ast(self.ctx, Z3_mk_app(self.ctx.z3_ctx, decl, 0, std::ptr::null()));
                let fixed = owned_ast(self.ctx, Z3_mk_eq(self.ctx.z3_ctx, variable.z3_ast, value));
                Z3_solver_assert(self.ctx.z3_ctx, local.solver, fixed.z3_ast);
            }
            Z3_solver_assert(self.ctx.z3_ctx, local.solver, root.z3_ast);
            let check_started = Instant::now();
            let result = Z3_solver_check(self.ctx.z3_ctx, local.solver);
            data["solver_check"] = serde_json::json!(true);
            data["check_milliseconds"] = serde_json::json!(check_started.elapsed().as_secs_f64() * 1000.0);
            data["milliseconds"] = serde_json::json!(started.elapsed().as_secs_f64() * 1000.0);
            if result == Z3_L_TRUE {
                let Some(model) = copy_query_model(self.ctx, local.solver) else {
                    data["class"] = serde_json::json!("stopped");
                    return (data, None);
                };
                let verified = evaluate_bool(self.ctx, model.model, root.z3_ast, true);
                assert_ne!(verified, Some(false), "局部SAT模型不得违反完整前提");
                if verified != Some(true) {
                    data["class"] = serde_json::json!("unverified_model");
                    return (data, None);
                }
                data["class"] = serde_json::json!("A_new_variables");
                (data, Some(model))
            } else if result == Z3_L_FALSE {
                data["class"] = serde_json::json!("B_old_assignment_conflict");
                data["proof"] = serde_json::json!("pinned_solver_unsat");
                (data, None)
            } else {
                data["class"] = serde_json::json!("unknown");
                (data, None)
            }
        }
    }
    pub fn evaluate(&self, terms: &[Z3_ast]) -> serde_json::Value {
        self.prove(terms, false).0
    }
    fn prove(
        &self,
        terms: &[Z3_ast],
        try_disjuncts: bool,
    ) -> (serde_json::Value, Option<(Ast<'ctx>, ModelCopy<'ctx>)>) {
        let started = Instant::now();
        let mut attempts = 0;
        let mut partial_false = 0;
        let mut missing = 0;
        let repairs = std::cell::OnceCell::new();
        let premises = std::cell::OnceCell::new();
        unsafe {
            let root = Z3_mk_and(self.ctx.z3_ctx, terms.len().try_into().expect("见证前提过多"), terms.as_ptr());
            Z3_inc_ref(self.ctx.z3_ctx, root);
            let root = Ast { ctx: self.ctx, z3_ast: root };
            let stopped = || (serde_json::json!({"sat_claim":false,"reason":"stopped"}), None);
            for source in self.models.iter().rev() {
                if z3_timeout::check_query().is_err() {
                    return stopped();
                }
                attempts += 1;
                let partial = evaluate_bool(self.ctx, *source, root.z3_ast, false);
                if z3_timeout::check_query().is_err() {
                    return stopped();
                }
                match partial {
                    Some(true) => {
                        // 补全会写入模型。见证池和事务保存点可能共享原模型。
                        let Some(copy) = copy_witness_model(self.ctx, *source) else { return stopped() };
                        let Some(model) = verify_completed_model(copy, root.z3_ast) else {
                            continue;
                        };
                        return (
                            serde_json::json!({"sat_claim":true,"method":"retained","attempts":attempts,"pool_size":self.models.len(),"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
                            Some((root, model)),
                        );
                    }
                    Some(false) => {
                        partial_false += 1;
                    }
                    None => {
                        if let Some(model) = complete_array_reads(self.ctx, *source, root.z3_ast) {
                            return (
                                serde_json::json!({"sat_claim":true,"method":"retained","attempts":attempts,"pool_size":self.models.len(),"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
                                Some((root, model)),
                            );
                        }
                    }
                }
                if partial != Some(false) {
                    let declarations = std::cell::OnceCell::new();
                    for ones in [false, true] {
                        let Some(model) = copy_witness_model(self.ctx, *source) else { return stopped() };
                        if let Some(declarations) =
                            declarations.get_or_init(|| missing_scalars(self.ctx, *source, root.z3_ast))
                        {
                            missing += declarations.len();
                            for &decl in declarations {
                                if z3_timeout::check_query().is_err() {
                                    return stopped();
                                }
                                let sort = Z3_get_range(self.ctx.z3_ctx, decl);
                                let value = match Z3_get_sort_kind(self.ctx.z3_ctx, sort) {
                                    SortKind::Bool => Ast::mk_bool(self.ctx, ones),
                                    SortKind::BV => {
                                        let zero =
                                            owned_ast(self.ctx, Z3_mk_numeral(self.ctx.z3_ctx, c"0".as_ptr(), sort));
                                        if ones {
                                            let mut value =
                                                owned_ast(self.ctx, Z3_mk_bvnot(self.ctx.z3_ctx, zero.z3_ast));
                                            if !value.simplify() {
                                                return (
                                                    serde_json::json!({"sat_claim":false,"reason":"stopped"}),
                                                    None,
                                                );
                                            }
                                            value
                                        } else {
                                            zero
                                        }
                                    }
                                    _ => unreachable!("只列出缺失的Bool/BV标量"),
                                };
                                Z3_add_const_interp(self.ctx.z3_ctx, model.model, decl, value.z3_ast);
                            }
                        } else if ones {
                            continue;
                        }
                        attempts += 1;
                        if let Some(model) = verify_or_complete_array_reads(self.ctx, model, root.z3_ast) {
                            return (
                                serde_json::json!({"sat_claim":true,"method":if ones{"extend_ones"}else{"extend_zero"},"attempts":attempts,"pool_size":self.models.len(),"missing_scalar_assignments":missing,"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
                                Some((root, model)),
                            );
                        }
                    }
                }
                if let Some(&target) = terms.last() {
                    let targets = repairs.get_or_init(|| repair_targets(self.ctx, target, try_disjuncts));
                    for target in targets {
                        if z3_timeout::check_query().is_err() {
                            return stopped();
                        }
                        let field = BitfieldValue::from_target(target);
                        let model = repair_equality(target, *source, None, &mut 48, |model, budget| {
                            attempts += 1;
                            // 单个析取项只提供试值，全体断言和原始分支条件仍须为真。
                            if let Some(verified) = verify_array_reads(self.ctx, model.model, root.z3_ast) {
                                return Some(verified);
                            }
                            let field = field.as_ref()?;
                            let premise = first_violated_premise(&root, model.model, &premises)?;
                            if let Some(verified) =
                                repair_array_read_premises(self.ctx, model.model, root.z3_ast, premise)
                            {
                                return Some(verified);
                            }
                            try_joint_bitfield(self.ctx, premise, model.model, field, budget, |trial| {
                                attempts += 1;
                                verify_or_complete_array_reads(self.ctx, trial, root.z3_ast)
                            })
                        });
                        if let Some(model) = model {
                            let method = if targets.len() == 1 { "repair_eq_field" } else { "repair_eq_disjunct" };
                            return (
                                serde_json::json!({"sat_claim":true,"method":method,"attempts":attempts,"pool_size":self.models.len(),"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
                                Some((root, model)),
                            );
                        }
                    }
                    if try_disjuncts {
                        if let Some(model) = repair_compound(&root, *source, target, false) {
                            return (
                                serde_json::json!({"sat_claim":true,"method":"repair_compound_guard","attempts":attempts+1,"pool_size":self.models.len(),"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
                                Some((root, model)),
                            );
                        }
                    }
                }
            }
        }
        (
            serde_json::json!({"sat_claim":false,"reason":if self.models.is_empty(){"no_model"}else{"no_valid_witness"},"partial_false":partial_false,"missing_scalar_assignments":missing,"attempts":attempts,"pool_size":self.models.len(),"eval_milliseconds":started.elapsed().as_secs_f64()*1000.0}),
            None,
        )
    }
}
impl Drop for Bank<'_> {
    fn drop(&mut self) {
        for model in self.models.drain(..) {
            unsafe {
                Z3_model_dec_ref(self.ctx.z3_ctx, model);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn optional_bool_proof_stops_witness_repair_after_expiry() {
        if !crate::run_in_test_process(concat!(
            module_path!(),
            "::optional_bool_proof_stops_witness_repair_after_expiry"
        )) {
            return;
        }
        configure_tastic(Tactic::Default);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        let missing = solver.declare_const(Ty::Bool, info);
        let target = solver.translate_exp(&Exp::Var(missing));
        for value in [false, true] {
            solver.remember_witness_inputs(&[(flag, ConstantValue::Bool(value))]);
        }
        assert_eq!(solver.shadow_witnesses.models.len(), 2);
        // 首个模型缺少目标，快速求值无结论，原生求值期间到期。
        z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
        let proof = z3_timeout::OptionalBoolProof::start(info).unwrap();
        let (evaluation, saved) = solver.shadow_witnesses.prove(&[target.z3_ast], false);
        assert_eq!(evaluation["reason"], "stopped");
        assert!(saved.is_none());
        assert_eq!(TEST_MODEL_COPIES.get(), 0);
        drop(proof);
        z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.set(true);
        let proof = z3_timeout::OptionalBoolProof::start(info).unwrap();
        assert!(!solver.repair_boolean_target_witness(&target, Some(&target), &[target.z3_ast]));
        assert!(!z3_timeout::TEST_INTERRUPT_NEXT_MODEL_EVAL.get());
        assert_eq!(TEST_MODEL_COPIES.get(), 0);
        assert!(!solver.has_stashed_model());
        drop(proof);
        // 快速求值本身发现到期时，不应再登记原生模型核验。
        z3_timeout::TEST_OPTIONAL_BOOL_PROOF_BUDGET.set(Duration::ZERO);
        let proof = z3_timeout::OptionalBoolProof::start(info).unwrap();
        let source = solver.shadow_witnesses.models[0];
        assert_eq!(unsafe { evaluate_bool(&ctx, source, target.z3_ast, false) }, None);
        assert!(z3_timeout::verification_error().is_none());
        drop(proof);
        assert!(solver.repair_boolean_target_witness(&target, Some(&target), &[target.z3_ast]));
    }

    fn long_seed_premise<'ctx>(word: &Ast<'ctx>, expected: u64) -> Ast<'ctx> {
        let one = Ast::mk_bv_u64(word.ctx, 8, 1);
        let sum = (0..20).fold(word.clone(), |sum, _| sum.mk_bvadd(&one));
        sum.mk_eq(&Ast::mk_bv_u64(word.ctx, 8, expected + 20))
    }

    #[test]
    fn short_control_seed_recovers_original_declarations_and_completes_missing_input() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        let guard = solver.translate_exp(&Exp::Var(flag));
        let same_name = unsafe {
            let z3 = ctx.z3_ctx;
            let text = CStr::from_ptr(Z3_ast_to_string(z3, guard.z3_ast)).to_owned();
            let symbol = Z3_mk_string_symbol(z3, text.as_ptr());
            let other = owned_ast(&ctx, Z3_mk_const(z3, symbol, Z3_mk_bool_sort(z3)));
            assert_eq!(CStr::from_ptr(Z3_ast_to_string(z3, other.z3_ast)), text.as_c_str());
            assert_ne!(guard.z3_ast, other.z3_ast);
            other
        };
        let replacement = solver.declare_const(Ty::Bool, info);
        solver.add(Def::DefineConst(flag, Exp::Var(replacement)));
        let replacement = solver.translate_exp(&Exp::Var(replacement));
        assert_eq!(solver.translate_exp(&Exp::Var(flag)).z3_ast, replacement.z3_ast);

        let word = solver.declare_const(Ty::BitVec(8), info);
        let word = solver.translate_exp(&Exp::Var(word));
        let word_value = Ast::mk_bv_u64(&ctx, 8, 0xa5);
        let enum_binding = |solver: &mut Solver<'_, B64>, name, member| {
            let enum_id = solver.get_enum(Name::from_u32(name), 2);
            let symbol = solver.declare_const(Ty::Enum(enum_id), info);
            (Exp::Var(symbol), Exp::Enum(EnumMember { enum_id, member }))
        };
        let (enum_a, value_a) = enum_binding(&mut solver, 610, 1);
        let (enum_b, value_b) = enum_binding(&mut solver, 611, 0);
        let enum_a = solver.translate_exp(&enum_a);
        let enum_b = solver.translate_exp(&enum_b);
        let value_a = solver.translate_exp(&value_a);
        let value_b = solver.translate_exp(&value_b);
        let missing = solver.declare_const(Ty::BitVec(8), info);
        let missing = solver.translate_exp(&Exp::Var(missing));
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let reduced = same_name
            .mk_not()
            .mk_and(&word.mk_eq(&word_value))
            .mk_and(&enum_a.mk_eq(&value_a))
            .mk_and(&enum_b.mk_eq(&value_b))
            .mk_and(&long_seed_premise(&missing, 7));
        let before = test_query_count();
        let inputs = solver.short_control_seed(&guard, &reduced, 250, "test", info).unwrap().unwrap();
        assert_eq!(test_query_count() - before, 1);
        let bindings: HashMap<_, _> = inputs.iter().map(|(input, value)| (input.z3_ast, value.z3_ast)).collect();
        assert_eq!(
            bindings,
            HashMap::from([
                (guard.z3_ast, yes.z3_ast),
                (same_name.z3_ast, no.z3_ast),
                (word.z3_ast, word_value.z3_ast),
                (enum_a.z3_ast, value_a.z3_ast),
                (enum_b.z3_ast, value_b.z3_ast),
            ])
        );
        let original = guard.mk_and(&reduced);
        let (focus, inputs) = compatible_bindings(&original, inputs).unwrap();
        assert_eq!(inputs.len(), 5);
        let deadline = Instant::now() + WITNESS_COMPLETION_BUDGET;
        assert_eq!(solver.check_field_witness(&inputs, &focus, &original, deadline, "test", info), Hit(Sat));
        assert_eq!(test_query_count() - before, 2);
        let model = solver.stashed_model.unwrap();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, model, original.z3_ast, false), Some(true));
            let expected = missing.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 7));
            assert_eq!(evaluate_bool(&ctx, model, expected.z3_ast, false), Some(true));
        }
    }

    #[test]
    fn short_control_witness_rejects_conflicts_and_checks_original_polarity() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let guard = solver.translate_exp(&Exp::Var(guard));
        let word = solver.declare_const(Ty::BitVec(8), info);
        let word = solver.translate_exp(&Exp::Var(word));
        let short = word.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 9));
        let conflicting = short.mk_and(&long_seed_premise(&word, 7));
        let before = test_query_count();
        assert_eq!(
            solver.short_control_witness(
                &guard,
                &conflicting,
                &conflicting,
                (250, 1_000),
                ("seed", "completion"),
                info
            ),
            None
        );
        assert_eq!(test_query_count() - before, 1);
        assert!(solver.stashed_model.is_none());

        let missing = solver.declare_const(Ty::BitVec(8), info);
        let missing = solver.translate_exp(&Exp::Var(missing));
        let reduced = short.mk_and(&long_seed_premise(&missing, 7));
        let opposite = guard.mk_not().mk_and(&reduced);
        let before = test_query_count();
        assert_eq!(
            solver.short_control_witness(&guard, &reduced, &opposite, (250, 1_000), ("seed", "completion"), info),
            None
        );
        assert_eq!(test_query_count() - before, 2);
        assert!(solver.stashed_model.is_none());
    }

    #[test]
    fn short_control_seed_skips_array_interpretations() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        let guard = solver.translate_exp(&Exp::Var(flag));
        let array = solver.declare_const(Ty::Array(Box::new(Ty::Bool), Box::new(Ty::Bool)), info);
        let array = solver.translate_exp(&Exp::Var(array));
        let word = solver.declare_const(Ty::BitVec(8), info);
        let word = solver.translate_exp(&Exp::Var(word));
        let short = unsafe {
            let z3 = ctx.z3_ctx;
            let key = Ast::mk_bool(&ctx, true);
            owned_ast(&ctx, Z3_mk_select(z3, array.z3_ast, key.z3_ast))
        };
        let reduced = short.mk_and(&long_seed_premise(&word, 7));
        let before = test_query_count();
        assert!(solver.short_control_seed(&guard, &reduced, 250, "test", info).unwrap().is_none());
        assert_eq!(test_query_count() - before, 1);
        assert!(solver.stashed_model.is_none());
    }

    #[test]
    fn short_control_witness_skips_uninterpreted_function_models() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_const(Ty::Bool, info);
        let function = solver.fresh();
        solver.add(Def::DeclareFun(function, vec![Ty::Bool], Ty::Bool));
        let guard = solver.translate_exp(&Exp::Var(flag));
        let short = solver.translate_exp(&Exp::App(function, vec![Exp::Var(flag)]));
        let word = solver.declare_const(Ty::BitVec(8), info);
        let word = solver.translate_exp(&Exp::Var(word));
        let reduced = short.mk_and(&long_seed_premise(&word, 7));
        let reached = guard.mk_and(&reduced);

        let before = test_query_count();
        let result =
            solver.short_control_witness(&guard, &reduced, &reached, (250, 1_000), ("seed", "completion"), info);
        assert_eq!(test_query_count() - before, 1, "只执行一次短查询，补全查询为零次");
        assert_eq!(result, None);
        assert!(solver.stashed_model.is_none());
        assert!(solver.shadow_witnesses.models.is_empty());
    }

    #[test]
    fn depth0_second_branch_uses_pool_without_native_check() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let branch = |value| Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(value, 8))));
        assert_eq!(solver.transaction_depth(), 0);

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&branch(3), info, true), Some(Sat));
        assert_eq!(test_query_count(), before + 1, "首个分支必须实际求解");
        assert_eq!(solver.check_sat_with_for_branch(&branch(4), info, true), Some(Sat));
        assert_eq!(test_query_count(), before + 1, "第二个分支应复用池中见证");
        assert_eq!(solver.cached_bool_value(&branch(4)).unwrap(), Some(true));

        drop(solver.take_stashed_model().unwrap());
        assert_eq!(solver.check_sat(info), Sat);
        drop(solver.take_stashed_model().unwrap());
        assert_eq!(solver.check_sat_deadline(info, Duration::from_secs(1)), Sat);
        assert_eq!(test_query_count(), before + 1, "取走缓存模型后仍可使用见证池");
    }

    #[test]
    fn fast_sat_completes_a_copy_of_the_saved_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let a = solver.declare_const(Ty::Bool, info);
        let b = solver.declare_const(Ty::Bool, info);
        let a = solver.translate_exp(&Exp::Var(a));
        let b = solver.translate_exp(&Exp::Var(b));
        let goal = a.mk_or(&b);
        let seed = fixed_model(&ctx, &[(&b, &Ast::mk_bool(&ctx, true))]);
        let z3 = ctx.z3_ctx;
        let a_decl = unsafe { Z3_get_app_decl(z3, Z3_to_app(z3, a.z3_ast)) };
        assert!(!unsafe { Z3_model_has_interp(z3, seed.model, a_decl) });
        assert_eq!(unsafe { evaluate_bool(&ctx, seed.model, goal.z3_ast, false) }, Some(true));
        let parent = seed.model;
        solver.install_witness(seed);
        let tx = solver.start_transaction();
        let before = test_query_count();
        assert!(solver.witness_fast_sat(&[goal.z3_ast], true, info, SmtOperation::CheckSatAssuming));
        assert_eq!(test_query_count() - before, 0);
        let child = solver.stashed_model.unwrap();
        assert_ne!(child, parent);
        assert!(unsafe { Z3_model_has_interp(z3, child, a_decl) });
        assert_eq!(unsafe { evaluate_bool(&ctx, child, goal.z3_ast, false) }, Some(true));
        solver.rollback_transaction(tx);
        assert_eq!(solver.stashed_model, Some(parent));
        assert!(!unsafe { Z3_model_has_interp(z3, parent, a_decl) }, "子路径补全不得为父路径的 a 新增解释");
    }

    #[test]
    fn entry_branch_backtracks_into_a_satisfied_wide_guard() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_bitvector(8, info);
        let y = solver.declare_bitvector(8, info);
        let [a, b, c] = std::array::from_fn(|_| solver.declare_const(Ty::Bool, info));
        let eq = |sym, value| Box::new(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(value, 8)))));
        let wide = [Exp::And(eq(x, 2), eq(y, 0)), Exp::Var(a), Exp::Var(b), Exp::Var(c)]
            .into_iter()
            .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
            .unwrap();
        let goal = Exp::And(Box::new(Exp::Not(Box::new(wide))), eq(x, 2));
        let original = solver.translate_exp(&goal);
        let [x_ast, y_ast, a_ast, b_ast, c_ast] = [x, y, a, b, c].map(|sym| solver.translate_exp(&Exp::Var(sym)));
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let no = Ast::mk_bool(&ctx, false);
        let seed = fixed_model(&ctx, &[(&x_ast, &zero), (&y_ast, &zero), (&a_ast, &no), (&b_ast, &no), (&c_ast, &no)]);
        solver.shadow_witnesses.remember(seed.model);

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&goal, info, false), Some(Sat));
        assert_eq!(test_query_count() - before, 0, "改 x 后应回溯到宽守卫内改 y");
        assert_eq!(unsafe { evaluate_bool(&ctx, solver.stashed_model.unwrap(), original.z3_ast, false) }, Some(true));
    }

    #[test]
    fn entry_branch_fast_sat_checks_the_original_constructor_condition() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, info);
        let first = Name::from_u32(1);
        let second = Name::from_u32(2);
        let tag = solver.with_def_attrs(DefAttrs::default().join_choice(), |solver| {
            solver.define_const(
                Exp::Ite(Box::new(Exp::Var(guard)), Box::new(first.to_smt()), Box::new(second.to_smt())),
                info,
            )
        });
        let original = Exp::Var(solver.define_ctor_mismatch(tag, first, info));
        let projected = solver.project_ctor_branch(&original, info).unwrap();
        assert_eq!(projected, Exp::Not(Box::new(Exp::Var(guard))));
        let guard_ast = solver.translate_exp(&Exp::Var(guard));
        let projected_ast = solver.translate_exp(&projected);
        let original_ast = solver.translate_exp(&original);
        let seed = fixed_model(&ctx, &[(&guard_ast, &Ast::mk_bool(&ctx, false))]);
        assert_eq!(unsafe { evaluate_bool(&ctx, seed.model, projected_ast.z3_ast, false) }, Some(true));
        assert_eq!(unsafe { evaluate_bool(&ctx, seed.model, original_ast.z3_ast, false) }, Some(true));
        solver.shadow_witnesses.remember(seed.model);

        // 在投影与原条件的交接处故意传入另一构造子的条件，模拟投影留下了无效候选。
        let conflicting = Exp::Var(solver.define_ctor_mismatch(tag, second, info));
        let conflicting_ast = solver.translate_exp(&conflicting);
        assert_eq!(unsafe { evaluate_bool(&ctx, seed.model, conflicting_ast.z3_ast, false) }, Some(false));
        let before = test_query_count();
        let result = test_queries::with_results([Some(Z3_L_UNDEF)], || {
            solver.check_sat_with_strategy(
                &projected,
                info,
                query::QueryPurpose::EntryBranchFeasibility(Some(&conflicting)),
            )
        });
        assert!(matches!(result, Error(SmtError::Z3Unknown(_))), "{result:?}");
        assert_eq!(test_query_count() - before, 1);
        assert!(solver.stashed_model.is_none());

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&original, info, false), Some(Sat));
        assert_eq!(test_query_count() - before, 0);
        assert_eq!(solver.cached_bool_value(&original).unwrap(), Some(true));
    }

    #[test]
    fn entry_branch_repairs_complement_of_disjunction_with_two_fields() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let y = solver.declare_const(Ty::BitVec(8), info);
        let eq = |sym, value| Box::new(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(value, 8)))));
        assert_eq!(solver.check_sat_with(&Exp::And(eq(x, 3), eq(y, 4)), info), Sat);
        let goal = Exp::Not(Box::new(Exp::Or(eq(x, 3), eq(y, 4))));
        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&goal, info, false), Some(Sat));
        assert_eq!(solver.cached_bool_value(&goal).unwrap(), Some(true));
        assert_eq!(test_query_count() - before, 0);

        solver.assert(*eq(y, 4));
        assert_eq!(solver.check_sat_with_for_branch(&goal, info, false), Some(Unsat));
    }

    #[test]
    fn entry_branch_skips_satisfied_compound_guard() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let address = solver.declare_bitvector(8, info);
        let tag = solver.declare_bitvector(8, info);
        let enabled = solver.declare_const(Ty::Bool, info);
        let eq = |sym, value| Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(value, 8))));
        let alternatives = (2..=64)
            .map(|value| eq(address, value))
            .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
            .unwrap();
        let inactive = Exp::And(Box::new(alternatives), Box::new(Exp::Var(enabled)));
        let old_tag = eq(tag, 7);
        let target = Exp::Not(Box::new(Exp::Or(Box::new(inactive), Box::new(old_tag.clone()))));
        let original = solver.translate_exp(&target);
        let address_ast = solver.translate_exp(&Exp::Var(address));
        let tag_ast = solver.translate_exp(&Exp::Var(tag));
        let enabled_ast = solver.translate_exp(&Exp::Var(enabled));
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let seven = Ast::mk_bv_u64(&ctx, 8, 7);
        let yes = Ast::mk_bool(&ctx, true);
        let seed = fixed_model(&ctx, &[(&address_ast, &zero), (&tag_ast, &seven), (&enabled_ast, &yes)]);
        solver.assert(Exp::Var(enabled));
        solver.shadow_witnesses.remember(seed.model);
        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
        assert_eq!(test_query_count() - before, 0);
        unsafe {
            let model = solver.stashed_model.unwrap();
            assert_eq!(evaluate_bool(&ctx, model, original.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model, enabled_ast.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model, address_ast.mk_eq(&zero).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model, tag_ast.mk_eq(&zero).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, seed.model, tag_ast.mk_eq(&seven).z3_ast, true), Some(true));
        }
        solver.assert(old_tag);
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Unsat));
    }

    #[test]
    fn entry_branch_reuses_satisfied_wide_disjunction() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let address = solver.declare_bitvector(8, info);
        let tag = solver.declare_bitvector(8, info);
        let eq = |sym, value| Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(value, 8))));
        let alternatives = (1..=64)
            .chain([0])
            .map(|value| eq(address, value))
            .reduce(|left, right| Exp::Or(Box::new(left), Box::new(right)))
            .unwrap();
        // 保留宽析取项后，后续工作超过一半的试值预算，但在完整预算内可完成。
        let target = (65..=79)
            .map(|value| Exp::Not(Box::new(eq(address, value))))
            .chain([eq(tag, 7)])
            .fold(alternatives, |left, right| Exp::And(Box::new(left), Box::new(right)));
        let original = solver.translate_exp(&target);
        let address_ast = solver.translate_exp(&Exp::Var(address));
        let tag_ast = solver.translate_exp(&Exp::Var(tag));
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let seven = Ast::mk_bv_u64(&ctx, 8, 7);
        let seed = fixed_model(&ctx, &[(&address_ast, &zero), (&tag_ast, &zero)]);
        let premise = eq(address, 0);
        solver.assert(premise.clone());
        solver.shadow_witnesses.remember(seed.model);

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
        assert_eq!(test_query_count() - before, 0);
        unsafe {
            let model = solver.stashed_model.unwrap();
            assert_eq!(evaluate_bool(&ctx, model, original.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model, solver.translate_exp(&premise).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model, tag_ast.mk_eq(&seven).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, seed.model, tag_ast.mk_eq(&zero).z3_ast, true), Some(true));
        }
    }

    #[test]
    fn compound_branch_query_keeps_native_witness_after_rollback() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let word = solver.declare_bitvector(8, info);
        let tag = solver.declare_bitvector(8, info);
        let condition = |sym, value| Exp::Eq(Box::new(Exp::Var(sym)), Box::new(Exp::Bits64(B64::new(value, 8))));
        let target = Exp::And(Box::new(condition(word, 3)), Box::new(condition(tag, 7)));
        let original = solver.translate_exp(&target);
        let tx = solver.start_transaction();
        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, true), Some(Sat));
        assert_eq!(test_query_count() - before, 1);
        solver.rollback_transaction(tx);

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Sat));
        assert_eq!(test_query_count() - before, 0);
        let model = solver.stashed_model.unwrap();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, model, original.z3_ast, true), Some(true));
        }
        solver.assert(condition(tag, 9));
        assert_eq!(solver.check_sat_with_for_branch(&target, info, false), Some(Unsat));
    }

    #[test]
    fn depth0_unsat_reaches_native_check_despite_existing_witness() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let y = solver.declare_const(Ty::BitVec(8), info);
        let lt = |a, b| Exp::Bvult(Box::new(Exp::Var(a)), Box::new(Exp::Var(b)));
        solver.assert(lt(x, y));
        assert_eq!(solver.check_sat(info), Sat);
        assert_eq!(solver.transaction_depth(), 0);

        let before = test_query_count();
        assert_eq!(solver.check_sat_with_for_branch(&lt(y, x), info, true), Some(Unsat));
        assert_eq!(test_query_count(), before + 1, "见证冲突时必须完整检查");

        solver.assert(lt(y, x));
        assert_eq!(solver.check_sat(info), Unsat);
        assert_eq!(solver.check_sat_deadline(info, Duration::from_secs(1)), Unsat);
        assert_eq!(test_query_count(), before + 3);
    }

    #[test]
    fn witness_local_completion_solves_only_new_variables_and_preserves_source() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let old = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8))));
        assert!(solver.check_sat_with(&old, info).is_sat().unwrap());
        let mut bank = Bank::new(&ctx);
        bank.remember(solver.stashed_model.unwrap());
        let y = solver.declare_const(Ty::BitVec(8), info);
        let goal = Exp::And(
            Box::new(Exp::Bvult(Box::new(Exp::Var(x)), Box::new(Exp::Var(y)))),
            Box::new(Exp::Bvult(Box::new(Exp::Var(y)), Box::new(Exp::Bits64(B64::new(5, 8))))),
        );
        let old = solver.translate_exp(&old);
        let goal = solver.translate_exp(&goal);
        let before = test_query_count();
        assert_eq!(
            bank.evaluate(&[old.z3_ast, goal.z3_ast])["sat_claim"],
            false,
            "零／全1／简单等式修补覆盖不了内部区间值4"
        );
        let (data, model) = bank.local_completion(&[old.z3_ast, goal.z3_ast], 1000, None);
        assert_eq!(data["class"], "A_new_variables", "固定旧值后可只补出y=4");
        let model = model.expect("局部SAT必须提供完整见证");
        unsafe {
            assert_eq!(evaluate_bool(&ctx, model.model, old.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, goal.z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), before, "诊断搜索不能写入执行侧查询统计");
        assert_eq!(
            solver.cached_bool_value(&Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8))))).unwrap(),
            Some(true)
        );
        assert_eq!(
            solver.cached_bool_value(&Exp::Eq(Box::new(Exp::Var(y)), Box::new(Exp::Bits64(B64::new(4, 8))))).unwrap(),
            None,
            "不能改动原模型"
        );
    }
    #[test]
    fn witness_local_completion_conflict_is_not_full_query_unsat() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let old = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8))));
        assert!(solver.check_sat_with(&old, info).is_sat().unwrap());
        let mut bank = Bank::new(&ctx);
        bank.remember(solver.stashed_model.unwrap());
        let changed = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(4, 8))));
        let goal = solver.translate_exp(&changed);
        let (data, model) = bank.local_completion(&[goal.z3_ast], 1000, None);
        assert_eq!(data["class"], "B_old_assignment_conflict");
        assert!(model.is_none());
        assert!(solver.check_sat_with(&changed, info).is_sat().unwrap(), "局部UNSAT不能代替完整查询");
    }
    #[test]
    fn shadow_witness_extends_bv128_in_copy_without_search_or_model_mutation() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let p = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(p));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let model = solver.stashed_model.unwrap();
        let mut bank = Bank::new(&ctx);
        bank.remember(model);
        let y = solver.declare_const(Ty::BitVec(128), info);
        let y = solver.translate_exp(&Exp::Var(y));
        let parent = solver.translate_exp(&Exp::Var(p));
        unsafe {
            let sort = Z3_mk_bv_sort(ctx.z3_ctx, 128);
            let zero = Z3_mk_numeral(ctx.z3_ctx, b"0\0".as_ptr().cast(), sort);
            Z3_inc_ref(ctx.z3_ctx, zero);
            let one = Z3_mk_numeral(ctx.z3_ctx, b"1\0".as_ptr().cast(), sort);
            Z3_inc_ref(ctx.z3_ctx, one);
            let shift = Z3_mk_numeral(ctx.z3_ctx, b"127\0".as_ptr().cast(), sort);
            Z3_inc_ref(ctx.z3_ctx, shift);
            let negative = Z3_mk_bvslt(ctx.z3_ctx, y.z3_ast, zero);
            Z3_inc_ref(ctx.z3_ctx, negative);
            let shifted = Z3_mk_bvlshr(ctx.z3_ctx, y.z3_ast, shift);
            Z3_inc_ref(ctx.z3_ctx, shifted);
            let high = Z3_mk_eq(ctx.z3_ctx, shifted, one);
            Z3_inc_ref(ctx.z3_ctx, high);
            let decl = Z3_get_app_decl(ctx.z3_ctx, Z3_to_app(ctx.z3_ctx, y.z3_ast));
            assert!(!Z3_model_has_interp(ctx.z3_ctx, model, decl));
            let before = path_smt_stats().calls;
            let result = bank.evaluate(&[parent.z3_ast, negative, high]);
            eprintln!("影子128位补值结果：{result}");
            assert_eq!(result["sat_claim"], true, "全1补值应构成128位负数且逻辑右移127位为1的见证");
            assert_eq!(path_smt_stats().calls, before, "影子求值不能启动SMT搜索");
            assert!(!Z3_model_has_interp(ctx.z3_ctx, model, decl), "不得用completion修改真实模型");
            let fresh = Z3_mk_solver(ctx.z3_ctx);
            Z3_solver_inc_ref(ctx.z3_ctx, fresh);
            for a in [parent.z3_ast, negative, high] {
                Z3_solver_assert(ctx.z3_ctx, fresh, a);
            }
            assert_eq!(Z3_solver_check(ctx.z3_ctx, fresh), Z3_L_TRUE);
            Z3_solver_dec_ref(ctx.z3_ctx, fresh);
            for a in [zero, one, shift, negative, shifted, high] {
                Z3_dec_ref(ctx.z3_ctx, a);
            }
        }
    }
    #[test]
    fn shadow_witness_repairs_interior_bitfield_value_and_rechecks_prefix() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::BitVec(8), info);
        let old = Exp::Eq(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(0, 8))));
        assert!(solver.check_sat_with(&old, info).is_sat().unwrap());
        let source = solver.stashed_model.unwrap();
        let mut bank = Bank::new(&ctx);
        bank.remember(source);
        let value = solver.translate_exp(&Exp::Var(x));
        let old = solver.translate_exp(&old);
        unsafe {
            let field = owned_ast(&ctx, Z3_mk_extract(ctx.z3_ctx, 4, 3, value.z3_ast));
            let sort = Z3_mk_bv_sort(ctx.z3_ctx, 2);
            let one = owned_ast(&ctx, Z3_mk_numeral(ctx.z3_ctx, b"1\0".as_ptr().cast(), sort));
            let goal = owned_ast(&ctx, Z3_mk_eq(ctx.z3_ctx, field.z3_ast, one.z3_ast));
            let result = bank.evaluate(&[goal.z3_ast]);
            assert_eq!(result["sat_claim"], true, "当前值0和全1都不等于内部位域值1，需要定向试值");
            assert_eq!(bank.evaluate(&[old.z3_ast, goal.z3_ast])["sat_claim"], false, "修补不能破坏旧前提");
            let decl = Z3_get_app_decl(ctx.z3_ctx, Z3_to_app(ctx.z3_ctx, value.z3_ast));
            let unchanged = Z3_model_get_const_interp(ctx.z3_ctx, source, decl);
            assert_eq!(
                CStr::from_ptr(Z3_get_numeral_string(ctx.z3_ctx, unchanged)).to_str().unwrap(),
                "0",
                "不能修改原模型赋值"
            );
        }
    }

    fn fixed_model<'ctx>(ctx: &'ctx Context, bindings: &[(&Ast<'ctx>, &Ast<'ctx>)]) -> ModelCopy<'ctx> {
        unsafe {
            let z3 = ctx.z3_ctx;
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            for (symbol, value) in bindings {
                let decl = Z3_get_app_decl(z3, Z3_to_app(z3, symbol.z3_ast));
                Z3_add_const_interp(z3, model, decl, value.z3_ast);
            }
            ModelCopy { ctx, model }
        }
    }

    #[test]
    fn array_reads_补全跨字切片且保留未涉及的字节() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let words =
            solver.declare_const(Ty::Array(Box::new(Ty::BitVec(61)), Box::new(Ty::BitVec(64))), SourceLoc::unknown());
        let array = solver.translate_exp(&Exp::Var(words));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        unsafe {
            let z3 = ctx.z3_ctx;
            let base = owned_ast(
                &ctx,
                Z3_mk_const_array(z3, Z3_get_sort(z3, bv(61, 0).z3_ast), bv(64, 0x7766554433221100).z3_ast),
            );
            let source = fixed_model(&ctx, &[(&array, &base)]);
            let first = array.mk_select(&bv(61, 0x200));
            let second = array.mk_select(&bv(61, 0x201));
            let condition = second.mk_concat(&first).extract(79, 48).mk_eq(&bv(32, 0xaabbccdd));
            let model = verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), condition.z3_ast).unwrap();
            assert_eq!(
                evaluate_bool(&ctx, model.model, first.mk_eq(&bv(64, 0xccdd554433221100)).z3_ast, false),
                Some(true)
            );
            assert_eq!(
                evaluate_bool(&ctx, model.model, second.mk_eq(&bv(64, 0x776655443322aabb)).z3_ast, false),
                Some(true)
            );
            assert_eq!(evaluate_bool(&ctx, source.model, condition.z3_ast, false), Some(false));
        }
    }

    #[test]
    fn word_array_recomputes_scalars_and_rejects_conflicting_cross_word_bytes() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let memory = declare(Ty::Array(Box::new(Ty::BitVec(61)), Box::new(Ty::BitVec(64))));
        let input = declare(Ty::BitVec(8));
        let sum = declare(Ty::BitVec(8));
        let flag = declare(Ty::Bool);
        let payload = declare(Ty::BitVec(64));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let index = bv(61, 0x1000_0000_0000_0200);
        let next = index.mk_bvadd(&bv(61, 1));
        let first = memory.mk_select(&index);
        let second = memory.mk_select(&next);
        let original = bv(64, 0x7766554433221100);
        let target = input.extract(0, 0).mk_eq(&bv(1, 1));
        let before = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, index.z3_ast), original.z3_ast));
            for (big_endian, old, low, high) in [
                (false, 0x11007766, 0xccdd554433221100, 0x776655443322aabb),
                (true, 0x66770011, 0xbbaa554433221100, 0x776655443322ddcc),
            ] {
                let source = fixed_model(
                    &ctx,
                    &[
                        (&memory, &base),
                        (&input, &bv(8, 2)),
                        (&sum, &bv(8, 3)),
                        (&flag, &Ast::mk_bool(&ctx, false)),
                        (&payload, &bv(64, old)),
                    ],
                );
                let definitions = payload
                    .mk_eq(&flag.ite(&bv(64, 0x12345678aabbccdd), &bv(64, old)))
                    .mk_and(&flag.mk_eq(&sum.mk_eq(&bv(8, 4))))
                    .mk_and(&sum.mk_eq(&input.mk_bvadd(&bv(8, 1))));
                fn read<'ctx>(array: &Ast<'ctx>, index: &Ast<'ctx>, next: &Ast<'ctx>, big_endian: bool) -> Ast<'ctx> {
                    let left = array.mk_select(index);
                    let right = array.mk_select(next);
                    if big_endian {
                        left.extract(55, 48)
                            .mk_concat(&left.extract(63, 56))
                            .mk_concat(&right.extract(7, 0))
                            .mk_concat(&right.extract(15, 8))
                    } else {
                        right.mk_concat(&left).extract(79, 48)
                    }
                }
                let written = memory
                    .mk_store(&index, &bv(16, 0x1122).mk_concat(&first.extract(47, 0)))
                    .mk_store(&next, &second.extract(63, 16).mk_concat(&bv(16, 0x3344)));
                let roundtrip = read(&written, &index, &next, big_endian)
                    .mk_eq(&bv(32, if big_endian { 0x22114433 } else { 0x33441122 }));
                let premises = roundtrip
                    .mk_and(&read(&memory, &index, &next, big_endian).mk_eq(&payload.extract(31, 0)))
                    .mk_and(&definitions);
                let root = premises.mk_and(&target);
                let repaired = repair_compound(&root, source.model, target.z3_ast, true).unwrap();
                assert!(verify_complete_query(&ctx, repaired.model, &[root.z3_ast], Some(&target)));
                let expected = first
                    .mk_eq(&bv(64, low))
                    .mk_and(&second.mk_eq(&bv(64, high)))
                    .mk_and(&payload.mk_eq(&bv(64, 0x12345678aabbccdd)))
                    .mk_and(&flag)
                    .mk_and(&sum.mk_eq(&bv(8, 4)));
                assert_eq!(evaluate_bool(&ctx, repaired.model, expected.z3_ast, false), Some(true));
                let conflict = second.extract(7, 0).mk_eq(&bv(8, 0xff)).mk_and(&root);
                assert!(repair_compound(&conflict, source.model, target.z3_ast, true).is_none());
                let unchanged = premises.mk_and(&memory.mk_eq(&base)).mk_and(&input.mk_eq(&bv(8, 2)));
                assert_eq!(evaluate_bool(&ctx, source.model, unchanged.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, false), Some(false));
            }
        }
        assert_eq!(test_query_count(), before);
    }

    #[test]
    fn array_reads_retained_witness_preserves_source_and_existing_arrays() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8)));
        let memory = solver.declare_const(array.clone(), info);
        let known = solver.declare_const(array, info);
        let enabled = solver.declare_const(Ty::Bool, info);
        let memory = solver.translate_exp(&Exp::Var(memory));
        let known = solver.translate_exp(&Exp::Var(known));
        let enabled = solver.translate_exp(&Exp::Var(enabled));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let yes = Ast::mk_bool(&ctx, true);
        unsafe {
            let z3 = ctx.z3_ctx;
            let byte = bv(8, 0x7f);
            let existing = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, bv(64, 0).z3_ast), byte.z3_ast));
            let source = fixed_model(&ctx, &[(&enabled, &yes), (&known, &existing)]);
            let mut bank = Bank::new(&ctx);
            bank.remember(source.model);
            let read_a = memory.mk_select(&bv(64, 0x8000)).mk_eq(&bv(8, 0x12));
            let read_b = bv(8, 0x34).mk_eq(&memory.mk_select(&bv(64, 0x8001)));
            let read_known = known.mk_select(&bv(64, 0x8000)).mk_eq(&byte);
            let premise = read_a.mk_and(&read_b).mk_and(&read_known);
            let queries = z3_timeout::test_query_count();
            let (data, model) = bank.prove(&[premise.z3_ast, enabled.z3_ast], false);
            assert_eq!(data["sat_claim"], true);
            assert_eq!(data["method"], "retained");
            assert_eq!(z3_timeout::test_query_count(), queries);
            let (_, model) = model.unwrap();
            let original = premise.mk_and(&enabled);
            assert_eq!(evaluate_bool(&ctx, model.model, original.z3_ast, false), Some(true));
            let untouched = memory.mk_select(&bv(64, 0x8002)).mk_eq(&bv(8, 0));
            assert_eq!(evaluate_bool(&ctx, model.model, untouched.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, read_a.z3_ast, false), None);
            assert_eq!(evaluate_bool(&ctx, source.model, read_known.z3_ast, false), Some(true));
        }
    }

    #[test]
    fn array_reads_after_equality_and_compound_repairs() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), info);
        let x = solver.declare_const(Ty::BitVec(8), info);
        let y = solver.declare_const(Ty::BitVec(8), info);
        let memory = solver.translate_exp(&Exp::Var(memory));
        let x = solver.translate_exp(&Exp::Var(x));
        let y = solver.translate_exp(&Exp::Var(y));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let old = bv(0);
        let source = fixed_model(&ctx, &[(&x, &old), (&y, &old)]);
        let mut bank = Bank::new(&ctx);
        bank.remember(source.model);
        let read = memory.mk_select(&Ast::mk_bv_u64(&ctx, 64, 0x1000));
        let premise = read.mk_eq(&bv(0x5a));
        let eq = x.mk_eq(&bv(3));
        let compound = eq.mk_and(&y.mk_eq(&bv(4)));
        let queries = z3_timeout::test_query_count();
        unsafe {
            for (goal, expected_method) in [(&eq, "repair_eq_field"), (&compound, "repair_compound_guard")] {
                let original = premise.mk_and(goal);
                assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
                let (data, model) = bank.prove(&[premise.z3_ast, goal.z3_ast], true);
                assert_eq!(data["sat_claim"], true);
                assert_eq!(data["method"], expected_method);
                let (_, model) = model.unwrap();
                assert_eq!(evaluate_bool(&ctx, model.model, original.z3_ast, false), Some(true));
            }
            assert_eq!(evaluate_bool(&ctx, source.model, premise.z3_ast, false), None);
            assert_eq!(evaluate_bool(&ctx, source.model, x.mk_eq(&old).z3_ast, false), Some(true));
        }
        assert_eq!(z3_timeout::test_query_count(), queries);
    }

    #[test]
    fn array_reads_after_repairing_a_nested_scalar_premise() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), info);
        let x = solver.declare_const(Ty::BitVec(8), info);
        let y = solver.declare_const(Ty::BitVec(8), info);
        let memory = solver.translate_exp(&Exp::Var(memory));
        let x = solver.translate_exp(&Exp::Var(x));
        let y = solver.translate_exp(&Exp::Var(y));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let source = fixed_model(&ctx, &[(&x, &bv(0)), (&y, &bv(0))]);
        let read = memory.mk_select(&Ast::mk_bv_u64(&ctx, 64, 0x1000)).mk_eq(&bv(0x5a));
        let premise = read.mk_and(&y.mk_eq(&bv(3)));
        let target = x.mk_eq(&bv(4));
        let root = premise.mk_and(&target);
        let queries = z3_timeout::test_query_count();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, source.model, target.z3_ast, false), Some(false));
            let model = repair_compound(&root, source.model, target.z3_ast, true).unwrap();
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, false), Some(true));
        }
        assert_eq!(z3_timeout::test_query_count(), queries);
    }

    #[test]
    fn repair_compound_finds_multiple_violations_in_deep_conjunction() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_bitvector(16, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let [x, y, z, limit] = std::array::from_fn(|_| declare());
        let bv = |value| Ast::mk_bv_u64(&ctx, 16, value);
        let zero = bv(0);
        let source = fixed_model(&ctx, &[(&x, &zero), (&y, &zero), (&z, &zero), (&limit, &zero)]);
        let x_eq = x.mk_eq(&bv(3));
        let y_eq = y.mk_eq(&bv(4));
        let z_eq = z.mk_eq(&bv(5));
        let premise = (1..=4096).fold(x_eq.mk_and(&y_eq).mk_and(&z_eq), |tail, n| limit.mk_bvult(&bv(n)).mk_and(&tail));
        let target = limit.mk_eq(&zero);
        let root = premise.mk_and(&target);
        let queries = test_query_count();
        unsafe {
            let model = repair_compound(&root, source.model, target.z3_ast, true).expect("应修好深层合取中的三项违例");
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, premise.z3_ast, false), Some(false));
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_in_compound_target_are_completed_after_scalar_repair() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let x = solver.declare_bitvector(8, info);
        let index = solver.declare_bitvector(8, info);
        let array = solver.translate_exp(&Exp::Var(array));
        let x = solver.translate_exp(&Exp::Var(x));
        let index = solver.translate_exp(&Exp::Var(index));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let zero = bv(0);
        let source = fixed_model(&ctx, &[(&x, &zero), (&index, &zero)]);
        let mut bank = Bank::new(&ctx);
        bank.remember(source.model);
        let scalar = x.mk_eq(&bv(7));
        let queries = test_query_count();
        for index in [&zero, &index] {
            let read = array.mk_select(index).mk_eq(&bv(1));
            for goal in [scalar.mk_and(&read), read.mk_and(&scalar)] {
                let (data, model) = bank.prove(&[goal.z3_ast], true);
                assert_eq!(data["method"], "repair_compound_guard");
                let (_, model) = model.expect("复合目标应命中见证");
                unsafe {
                    assert_eq!(evaluate_bool(&ctx, model.model, goal.z3_ast, false), Some(true));
                    assert_eq!(evaluate_bool(&ctx, source.model, read.z3_ast, false), None);
                }
            }
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn repairs_missing_scalar_disjunction_after_changing_target_bit() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let flag = declare();
        let index = declare();
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let source = fixed_model(&ctx, &[(&flag, &bv(0xa0))]);
        let target = flag.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let admissible = target.mk_not().mk_or(&index.mk_eq(&bv(7)).mk_or(&index.mk_eq(&bv(9))));
        let complete = admissible.mk_and(&target);
        let before = test_query_count();
        unsafe {
            let model =
                repair_compound(&complete, source.model, target.z3_ast, true).expect("应为缺失的有限域选择试值");
            assert_eq!(evaluate_bool(&ctx, model.model, complete.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, index.mk_eq(&bv(7)).z3_ast, false), Some(true));
            let conflict = flag.mk_eq(&bv(0xa0)).mk_and(&complete);
            assert!(repair_compound(&conflict, source.model, target.z3_ast, true).is_none());
            assert_eq!(evaluate_bool(&ctx, source.model, index.mk_eq(&bv(7)).z3_ast, false), None);
            assert_eq!(evaluate_bool(&ctx, source.model, target.z3_ast, false), Some(false));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_bit_flip_propagates_mixed_scalar_definitions_and_rechecks_the_source() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let sym = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(sym))
        };
        let word = declare(Ty::BitVec(8));
        let sum = declare(Ty::BitVec(8));
        let flag = declare(Ty::Bool);
        let output = declare(Ty::BitVec(8));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let no = Ast::mk_bool(&ctx, false);
        let source = fixed_model(&ctx, &[(&word, &bv(2)), (&sum, &bv(3)), (&flag, &no), (&output, &bv(5))]);
        let target = word.extract(0, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let input_def = word.mk_bvadd(&bv(1)).mk_eq(&sum);
        let flag_def = flag.mk_eq(&sum.mk_eq(&bv(4)));
        let output_def = output.mk_eq(&flag.ite(&sum.mk_bvadd(&bv(3)), &bv(5)));
        let definitions = output_def.mk_and(&flag_def).mk_and(&input_def);
        let complete = definitions.mk_and(&target);
        let before = test_query_count();
        unsafe {
            let repaired = repair_compound(&complete, source.model, target.z3_ast, true)
                .expect("翻转输入位后须重算依赖的位向量与布尔定义");
            assert_eq!(evaluate_bool(&ctx, repaired.model, complete.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, output.mk_eq(&bv(7)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, definitions.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, target.z3_ast, false), Some(false));
            let conflict = output.mk_eq(&bv(5)).mk_and(&complete).mk_and(&word.mk_eq(&bv(3)));
            assert!(repair_compound(&conflict, source.model, target.z3_ast, true).is_none());
            let cycle = sum.mk_eq(&sum.mk_bvadd(&bv(1))).mk_and(&target);
            assert!(repair_compound(&cycle, source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn premise_repair_recomputes_definitions_after_a_guard_change() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let flag = solver.declare_bitvector(8, info);
        let mode = solver.declare_bitvector(8, info);
        let derived = solver.declare_const(Ty::Bool, info);
        let nested = solver.declare_const(Ty::Bool, info);
        let [flag, mode, derived, nested] =
            [flag, mode, derived, nested].map(|sym| solver.translate_exp(&Exp::Var(sym)));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let no = Ast::mk_bool(&ctx, false);
        let source = fixed_model(&ctx, &[(&flag, &bv(0)), (&mode, &bv(9)), (&derived, &no), (&nested, &no)]);
        let target = flag.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let zero_mode = mode.mk_eq(&bv(0));
        let first = derived.mk_eq(&target.mk_and(&zero_mode.mk_not()));
        let second = nested.mk_eq(&derived.mk_and(&flag.mk_eq(&bv(16))));
        let guard = zero_mode.mk_not().ite(&mode.mk_eq(&bv(9)).ite(&bv(3), &bv(4)), &bv(2)).mk_eq(&bv(2));
        let complete = guard.mk_and(&second.mk_and(&first)).mk_and(&target);
        let before = test_query_count();
        unsafe {
            let model = repair_compound(&complete, source.model, target.z3_ast, true)
                .expect("修补守卫后应重算受影响的布尔定义");
            assert_eq!(evaluate_bool(&ctx, model.model, complete.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, zero_mode.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, nested.z3_ast, false), Some(false));
            assert!(repair_compound(&nested.mk_and(&complete), source.model, target.z3_ast, true).is_none());
            assert_eq!(evaluate_bool(&ctx, source.model, mode.mk_eq(&bv(9)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, target.z3_ast, false), Some(false));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn premise_repair_propagates_guard_change_through_reverse_definitions() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let flag = declare(Ty::BitVec(8));
        let mode = declare(Ty::BitVec(8));
        let a = declare(Ty::Bool);
        let b = declare(Ty::Bool);
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let no = Ast::mk_bool(&ctx, false);
        let source = fixed_model(&ctx, &[(&flag, &bv(0)), (&mode, &bv(0)), (&a, &no), (&b, &no)]);
        let target = flag.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let old_mode = mode.mk_eq(&bv(0));
        let guard = mode.mk_eq(&bv(1));
        let def_a = a.mk_eq(&target.mk_and(&old_mode));
        let def_b = b.mk_eq(&target.mk_and(&a.mk_not()));
        let root = guard.mk_and(&def_a).mk_and(&def_b).mk_and(&target);
        let before = test_query_count();

        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("守卫改值后应按依赖重算逆序修补的布尔定义");
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, a.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, repaired.model, b.z3_ast, false), Some(true));
            let original = old_mode.mk_and(&flag.mk_eq(&bv(0))).mk_and(&a.mk_not()).mk_and(&b.mk_not());
            assert_eq!(evaluate_bool(&ctx, source.model, original.z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_boolean_equality_preserves_missing_array() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let flag = solver.declare_const(Ty::Bool, info);
        let array = solver.translate_exp(&Exp::Var(array));
        let flag = solver.translate_exp(&Exp::Var(flag));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let source = fixed_model(&ctx, &[(&flag, &Ast::mk_bool(&ctx, true))]);
        let read = array.mk_select(&bv(0));
        let zero = read.mk_eq(&bv(0));
        let one = read.mk_eq(&bv(1));
        let goal = flag.mk_eq(&zero);
        unsafe {
            let z3 = ctx.z3_ctx;
            let decl = Z3_get_app_decl(z3, Z3_to_app(z3, array.z3_ast));
            assert!(repair_equality(&goal, source.model, None, &mut 16, |trial, _| {
                assert!(!Z3_model_has_interp(z3, trial.model, decl), "布尔试值不得补写缺失的数组解释");
                Some(trial)
            })
            .is_none());
            assert!(!Z3_model_has_interp(z3, source.model, decl));

            let completed = verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), one.z3_ast).unwrap();
            let model = repair_equality(&goal, completed.model, None, &mut 16, |trial, _| Some(trial)).unwrap();
            assert_eq!(evaluate_bool(&ctx, model.model, flag.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, model.model, goal.mk_and(&one).z3_ast, false), Some(true));
        }
    }

    #[test]
    fn array_reads_conflicts_never_produce_a_witness() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let x = solver.declare_const(Ty::BitVec(8), info);
        let memory = solver.translate_exp(&Exp::Var(memory));
        let x = solver.translate_exp(&Exp::Var(x));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let read = memory.mk_select(&bv(0x80));
        let read_a = read.mk_eq(&bv(0xa5));
        let read_b = bv(0x5a).mk_eq(&read);
        let old = bv(0);
        let source = fixed_model(&ctx, &[(&x, &old)]);
        let mut bank = Bank::new(&ctx);
        bank.remember(source.model);
        let queries = z3_timeout::test_query_count();
        let scalar_conflict = x.mk_eq(&old).mk_and(&read_a);
        let goal = x.mk_eq(&bv(3));
        for terms in [[read_a.z3_ast, read_b.z3_ast], [scalar_conflict.z3_ast, goal.z3_ast]] {
            let (data, model) = bank.prove(&terms, true);
            assert_eq!(data["sat_claim"], false);
            assert!(model.is_none());
            unsafe {
                let z3 = ctx.z3_ctx;
                let verifier = LocalSolver { ctx: &ctx, solver: Z3_mk_solver(z3) };
                Z3_solver_inc_ref(z3, verifier.solver);
                for term in terms {
                    Z3_solver_assert(z3, verifier.solver, term);
                }
                assert_eq!(Z3_solver_check(z3, verifier.solver), Z3_L_FALSE);
            }
        }
        assert_eq!(z3_timeout::test_query_count(), queries);
    }

    #[test]
    fn array_reads_repair_existing_store_after_scalar_bit_flip() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let word = solver.declare_bitvector(8, info);
        let index = solver.declare_bitvector(8, info);
        let array = solver.translate_exp(&Exp::Var(array));
        let word = solver.translate_exp(&Exp::Var(word));
        let index = solver.translate_exp(&Exp::Var(index));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let queries = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let zero = bv(0);
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, zero.z3_ast), zero.z3_ast));
            let stored = owned_ast(&ctx, Z3_mk_store(z3, base.z3_ast, bv(9).z3_ast, bv(0x7f).z3_ast));
            let source = fixed_model(&ctx, &[(&array, &stored), (&word, &zero), (&index, &bv(5))]);
            let read = array.mk_select(&index);
            let premise = read.mk_eq(&word);
            let target = word.extract(5, 5).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
            let root = premise.mk_and(&target);
            let model = repair_compound(&root, source.model, target.z3_ast, true).expect("应更新已有数组的目标单元");
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, true), Some(true));
            for (evaluation_model, term, expected) in [
                (model.model, read.clone(), 0x20),
                (model.model, array.mk_select(&bv(9)), 0x7f),
                (model.model, array.mk_select(&bv(10)), 0),
                (source.model, read, 0),
                (source.model, word, 0),
            ] {
                assert_eq!(evaluate_bool(&ctx, evaluation_model, term.mk_eq(&bv(expected)).z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_native_query_writeback_preserves_solver_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let array =
            solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), SourceLoc::unknown());
        let array = solver.translate_exp(&Exp::Var(array));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let read = array.mk_select(&bv(4));
        let initial = read.mk_eq(&bv(0x91));
        let keep = array.mk_select(&bv(5)).mk_eq(&bv(0x72));
        let target = read.mk_eq(&bv(0xa6));
        unsafe {
            let z3 = ctx.z3_ctx;
            for (premise, accepted) in [(&keep, true), (&initial, false)] {
                let query = solver.query_from_assertions(&[initial.z3_ast, keep.z3_ast]).unwrap();
                assert_eq!(Z3_solver_check(z3, query.z3_solver), Z3_L_TRUE);
                let source = query_model(&ctx, query.z3_solver);
                let root = premise.mk_and(&target);
                assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, false), Some(false));

                // 拒绝场景下前提原本为真，写回后才因目标与前提冲突而被整式核验拒绝。
                let result = solver.verified_query_model(query.z3_solver, &root).unwrap();
                assert_eq!(result.is_some(), accepted);
                if let Some(result) = result {
                    assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
                }
                for assertion in [&initial, &keep] {
                    assert_eq!(evaluate_bool(&ctx, source.model, assertion.z3_ast, false), Some(true));
                    let native = query_model(&ctx, query.z3_solver);
                    assert_eq!(evaluate_bool(&ctx, native.model, assertion.z3_ast, false), Some(true));
                }
            }
        }
    }

    #[test]
    fn array_reads_verification_completes_only_an_independent_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let known = solver.declare_const(Ty::Bool, info);
        let missing = solver.declare_const(Ty::Bool, info);
        let known = solver.translate_exp(&Exp::Var(known));
        let missing = solver.translate_exp(&Exp::Var(missing));
        let source = fixed_model(&ctx, &[(&known, &Ast::mk_bool(&ctx, true))]);
        let root = known.mk_or(&missing);
        unsafe {
            let z3 = ctx.z3_ctx;
            let decl = Z3_get_app_decl(z3, Z3_to_app(z3, missing.z3_ast));
            let candidate = copy_model(&ctx, source.model);
            assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, false), Some(true));
            let verified = verify_array_reads(&ctx, source.model, root.z3_ast).unwrap();
            assert_ne!(verified.model, source.model);
            assert!(!Z3_model_has_interp(z3, source.model, decl));
            assert_eq!(evaluate_bool(&ctx, verified.model, missing.z3_ast, false), Some(false));

            let verified = verify_or_complete_array_reads(&ctx, candidate, root.z3_ast).unwrap();
            assert_eq!(evaluate_bool(&ctx, verified.model, missing.z3_ast, false), Some(false));
        }
    }

    #[test]
    fn array_reads_repair_concat_of_existing_and_missing_array_cells() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array_sort = Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8)));
        let known = solver.declare_const(array_sort.clone(), info);
        let missing = solver.declare_const(array_sort, info);
        let word = solver.declare_bitvector(16, info);
        let known = solver.translate_exp(&Exp::Var(known));
        let missing = solver.translate_exp(&Exp::Var(missing));
        let word = solver.translate_exp(&Exp::Var(word));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let queries = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, bv(0).z3_ast), bv(0xa0).z3_ast));
            let source = fixed_model(&ctx, &[(&known, &base), (&word, &Ast::mk_bv_u64(&ctx, 16, 0xa000))]);
            let high_read = known.mk_select(&bv(1));
            let low_read = missing.mk_select(&bv(2));
            let target = word.mk_eq(&Ast::mk_bv_u64(&ctx, 16, 0x3478));
            let enabled = word.extract(15, 12).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 3));
            let guarded_read = enabled.mk_not().mk_or(&word.mk_eq(&high_read.mk_concat(&low_read)));
            let root = guarded_read.mk_and(&target);
            let model = repair_compound(&root, source.model, target.z3_ast, true).expect("应同时修补两个数组");
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, true), Some(true));
            for (term, expected) in [
                (high_read.clone(), 0x34),
                (low_read.clone(), 0x78),
                (known.mk_select(&bv(2)), 0xa0),
                (missing.mk_select(&bv(1)), 0),
            ] {
                assert_eq!(evaluate_bool(&ctx, model.model, term.mk_eq(&bv(expected)).z3_ast, false), Some(true));
            }
            assert_eq!(evaluate_bool(&ctx, source.model, high_read.mk_eq(&bv(0xa0)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, low_read.mk_eq(&bv(0)).z3_ast, false), None);
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_reject_conflicting_concrete_indices_in_existing_array() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let index = solver.declare_bitvector(8, info);
        let array = solver.translate_exp(&Exp::Var(array));
        let index = solver.translate_exp(&Exp::Var(index));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let queries = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let zero = bv(0);
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, zero.z3_ast), zero.z3_ast));
            let source = fixed_model(&ctx, &[(&array, &base), (&index, &bv(4))]);
            let symbolic_read = array.mk_select(&index);
            let concrete_read = array.mk_select(&bv(4));
            let agree = symbolic_read.mk_eq(&bv(3)).mk_and(&concrete_read.mk_eq(&bv(3)));
            let disagree = symbolic_read.mk_eq(&bv(3)).mk_and(&concrete_read.mk_eq(&bv(5)));
            assert!(verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), agree.z3_ast).is_some());
            assert!(verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), disagree.z3_ast).is_none());
            assert_eq!(evaluate_bool(&ctx, source.model, concrete_read.mk_eq(&zero).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_merge_partially_overlapping_slices_at_the_same_index() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let index = solver.declare_bitvector(8, info);
        let array = solver.translate_exp(&Exp::Var(array));
        let index = solver.translate_exp(&Exp::Var(index));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let nibble = |value| Ast::mk_bv_u64(&ctx, 4, value);
        let queries = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, bv(0).z3_ast), bv(0x81).z3_ast));
            let source = fixed_model(&ctx, &[(&array, &base), (&index, &bv(4))]);
            let read = array.mk_select(&bv(4));
            let low = array.mk_select(&index).extract(4, 1).mk_eq(&nibble(0x6));
            let high = read.extract(6, 3);
            let agree = low.mk_and(&high.mk_eq(&nibble(0x9)));
            let disagree = low.mk_and(&high.mk_eq(&nibble(0xb)));

            let fixed = verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), agree.z3_ast).unwrap();
            assert_eq!(evaluate_bool(&ctx, fixed.model, agree.z3_ast, false), Some(true));
            // 位 0 和位 7 保留原值，其余位按两个位段写回。
            assert_eq!(evaluate_bool(&ctx, fixed.model, read.mk_eq(&bv(0xcd)).z3_ast, false), Some(true));
            assert!(verify_or_complete_array_reads(&ctx, copy_model(&ctx, source.model), disagree.z3_ast).is_none());
            assert_eq!(evaluate_bool(&ctx, source.model, array.mk_eq(&base).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_repair_slices_with_boolean_definitions_and_original_target() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let array = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(8)), Box::new(Ty::BitVec(8))), info);
        let word = solver.declare_bitvector(8, info);
        let mut declare_flag = || {
            let symbol = solver.declare_const(Ty::Bool, info);
            solver.translate_exp(&Exp::Var(symbol))
        };
        let flags: Vec<_> = (0..20).map(|_| declare_flag()).collect();
        let memory = solver.translate_exp(&Exp::Var(array));
        let word = solver.translate_exp(&Exp::Var(word));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let queries = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let no = Ast::mk_bool(&ctx, false);
            let base = owned_ast(&ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, bv(0).z3_ast), bv(0xa0).z3_ast));
            let initial_word = bv(0);
            let yes = Ast::mk_bool(&ctx, true);
            let mut bindings = vec![(&memory, &base), (&word, &initial_word)];
            bindings.extend(flags.iter().zip([&no, &yes].into_iter().cycle()));
            let source = fixed_model(&ctx, &bindings);
            let read = memory.mk_select(&bv(7));
            let original_target = word.extract(3, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 6));
            let first_def = flags[0].mk_eq(&original_target);
            let defs =
                flags.windows(2).fold(first_def, |prefix, pair| prefix.mk_and(&pair[1].mk_eq(&pair[0].mk_not())));
            let slice = read.extract(3, 0).mk_eq(&word.extract(3, 0));
            let root = slice.mk_and(&defs).mk_and(&original_target);
            let model = repair_compound(&root, source.model, original_target.z3_ast, true)
                .expect("应重算布尔定义链并修补数组位段");
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, read.mk_eq(&bv(0xa6)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, read.mk_eq(&bv(0xa0)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, flags[19].z3_ast, false), Some(false));
            let direct_target = read.extract(7, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 0xb));
            let original = word.mk_eq(&initial_word).mk_and(&direct_target);
            let direct = repair_compound(&original, source.model, direct_target.z3_ast, true)
                .expect("应直接修补目标里的数组读取");
            assert_eq!(evaluate_bool(&ctx, direct.model, original.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, direct.model, read.mk_eq(&bv(0xb0)).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), queries);
    }

    #[test]
    fn array_reads_model_copy_preserves_function_entries_and_default() {
        let ctx = Context::new(Config::new());
        unsafe {
            let z3 = ctx.z3_ctx;
            let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
            let default = bv(0x7f);
            let entry = bv(0x12);
            let index = bv(3);
            let sort = Z3_get_sort(z3, default.z3_ast);
            let first = owned_ast(&ctx, Z3_mk_fresh_const(z3, ptr::null(), sort));
            let second = owned_ast(&ctx, Z3_mk_fresh_const(z3, ptr::null(), sort));
            let source = fixed_model(&ctx, &[(&first, &index), (&second, &entry)]);
            let decl = Z3_mk_fresh_func_decl(z3, c"array_reads_function".as_ptr(), 1, &sort, sort);
            Z3_add_func_interp(z3, source.model, decl, default.z3_ast);
            sat::add_entry(z3, source.model, decl, std::slice::from_ref(&index), &entry);
            sat::add_entry(z3, source.model, decl, &[bv(5)], &bv(0x34));

            for cancel_at in [1, 2, 3, 4, 5, 6, 7, 8] {
                let mut checks = 0;
                let canceled = copy_model_while(&ctx, source.model, || {
                    checks += 1;
                    checks != cancel_at
                });
                assert!(canceled.is_none());
                assert_eq!(checks, cancel_at);
            }
            let copied = copy_model(&ctx, source.model);
            let apply = |arg: &Ast<'_>| owned_ast(&ctx, Z3_mk_app(z3, decl, 1, &arg.z3_ast));
            let expected = apply(&index)
                .mk_eq(&entry)
                .mk_and(&apply(&bv(5)).mk_eq(&bv(0x34)))
                .mk_and(&apply(&bv(4)).mk_eq(&default));
            drop(source);
            assert_eq!(Z3_model_get_num_consts(z3, copied.model), 2);
            assert_eq!(Z3_model_get_num_funcs(z3, copied.model), 1);
            assert_eq!(evaluate_bool(&ctx, copied.model, expected.z3_ast, false), Some(true));
        }
    }

    #[test]
    fn repair_joint_overlapping_bitfield_avoids_forbidden_combination() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let cfg = solver.declare_bitvector(8, SourceLoc::unknown());
        let cfg = solver.translate_exp(&Exp::Var(cfg));
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let source = fixed_model(&ctx, &[(&cfg, &zero)]);
        let target = cfg.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let before = test_query_count();
        let mut bank = Bank::new(&ctx);
        bank.remember(source.model);
        for hi in [4, 5] {
            let field = cfg.extract(hi, 3);
            let allowed = field.mk_eq(&Ast::mk_bv_u64(&ctx, hi - 2, 2)).mk_not();
            let premise = Ast::mk_bool(&ctx, false).mk_or(&allowed);
            // 位段跨过锁定位两侧时，两个剩余位都要翻转。
            let keep = if hi == 5 { cfg.extract(5, 5).mk_eq(&cfg.extract(3, 3)) } else { Ast::mk_bool(&ctx, true) };
            let expected = field.mk_eq(&Ast::mk_bv_u64(&ctx, hi - 2, (1 << (hi - 2)) - 1));
            let (_, result) = bank.prove(&[keep.z3_ast, premise.z3_ast, target.z3_ast], false);
            let (_, result) = result.expect("目标试值应联合调整相交位段");
            unsafe {
                let root = keep.mk_and(&premise).mk_and(&target);
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, cfg.mk_eq(&zero).z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_premise_skips_branches_conflicting_with_target_bitfield() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |width| {
            let sym = solver.declare_bitvector(width, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(sym))
        };
        let (cfg, addr, base) = (declare(8), declare(64), declare(64));
        let bv = |value| Ast::mk_bv_u64(&ctx, 64, value);
        let source = fixed_model(&ctx, &[(&cfg, &Ast::mk_bv_u64(&ctx, 8, 0)), (&addr, &bv(32)), (&base, &bv(0))]);
        let mode = |value| cfg.extract(4, 3).mk_eq(&Ast::mk_bv_u64(&ctx, 2, value));
        let end = addr.mk_bvadd(&bv(8));
        let range = end.mk_bvule(&base);
        let branches = [mode(0), mode(1).mk_and(&range), mode(3).mk_and(&range)];
        let target = cfg.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let allowed = mode(2).mk_not();
        let before = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let arms = branches.each_ref().map(|branch| branch.z3_ast);
            let disjunction = owned_ast(&ctx, Z3_mk_or(z3, 3, arms.as_ptr()));
            let conditional = mode(0).ite(&Ast::mk_bool(&ctx, true), &mode(1).ite(&range, &branches[2]));
            // 先放入超过前提修补 16 步额度的冲突支路。
            let blocked: Vec<_> = (0..20).map(|value| mode(0).mk_and(&addr.mk_eq(&bv(value)))).collect();
            let many_arms: Vec<_> = std::iter::once(arms[0])
                .chain(blocked.iter().map(|branch| branch.z3_ast))
                .chain(std::iter::once(arms[2]))
                .collect();
            let many_conflicts = owned_ast(&ctx, Z3_mk_or(z3, many_arms.len().try_into().unwrap(), many_arms.as_ptr()));
            let expected = addr.mk_eq(&bv(32)).mk_and(&base.mk_eq(&bv(u64::MAX)));
            for premise in [disjunction, conditional, many_conflicts] {
                let root = owned_ast(&ctx, Z3_mk_and(z3, 3, [premise.z3_ast, allowed.z3_ast, target.z3_ast].as_ptr()));
                assert_eq!(evaluate_bool(&ctx, source.model, premise.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, range.z3_ast, false), Some(false));
                let result = repair_compound(&root, source.model, target.z3_ast, true)
                    .expect("应保留目标位并修好兼容支路中的区间比较");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, branches[2].z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn bitfield_conflicts_refutes_shared_deep_and_wide_branches() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let cfg = solver.declare_bitvector(8, SourceLoc::unknown());
        let cfg = solver.translate_exp(&Exp::Var(cfg));
        let one = Ast::mk_bv_u64(&ctx, 1, 1);
        let zero = Ast::mk_bv_u64(&ctx, 1, 0);
        let bit = cfg.extract(4, 4);
        let target = bit.mk_eq(&one);
        let blocked = bit.mk_eq(&zero);
        let source = fixed_model(&ctx, &[(&cfg, &Ast::mk_bv_u64(&ctx, 8, 16))]);
        let before = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let locked = BitfieldValue::from_target(&target).unwrap();
            let shared = (0..12).fold(blocked.clone(), |term, _| term.mk_or(&term));
            assert!(locked.conflicts(source.model, shared.z3_ast, true), "共享子式应复用冲突判定");
            let conditional = blocked.ite(&blocked, &target);
            assert!(!locked.conflicts(source.model, conditional.z3_ast, true), "同一 AST 的两种极性必须分别判定");

            let deep = (0..256).fold(blocked.clone(), |term, _| term.mk_or(&blocked));
            assert!(locked.conflicts(source.model, deep.z3_ast, true));
            assert!(!locked.conflicts(source.model, deep.mk_or(&target).z3_ast, true));
            let wide = owned_ast(&ctx, Z3_mk_or(z3, 64, [blocked.z3_ast; 64].as_ptr()));
            assert!(locked.conflicts(source.model, wide.z3_ast, true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn budget_cleanup_witness_repairs_32_arms_with_deep_bitfield() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let cfg = solver.declare_bitvector(64, info);
        let other = solver.declare_bitvector(8, info);
        let memory = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8))), info);
        let cfg = solver.translate_exp(&Exp::Var(cfg));
        let other = solver.translate_exp(&Exp::Var(other));
        let memory = solver.translate_exp(&Exp::Var(memory));
        let source = fixed_model(&ctx, &[(&cfg, &Ast::mk_bv_u64(&ctx, 64, 0)), (&other, &Ast::mk_bv_u64(&ctx, 8, 0))]);
        let field = (32..63).rev().fold(cfg.clone(), |field, high| field.extract(high, 0)).extract(4, 4);
        let target = field.mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let overlap = cfg.extract(4, 3);
        let allowed = overlap.mk_eq(&Ast::mk_bv_u64(&ctx, 2, 2)).mk_not();
        let mut arms: Vec<_> = (1..32).map(|value| other.mk_eq(&Ast::mk_bv_u64(&ctx, 8, value))).collect();
        arms.push(allowed);
        let keep = other.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0));
        let read = memory.mk_select(&Ast::mk_bv_u64(&ctx, 64, 0x8000)).mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0x5a));
        let before = test_query_count();
        unsafe {
            let z3 = ctx.z3_ctx;
            let args: Vec<_> = arms.iter().map(|arm| arm.z3_ast).collect();
            let premise = owned_ast(&ctx, Z3_mk_or(z3, 32, args.as_ptr()));
            let mut bank = Bank::new(&ctx);
            bank.remember(source.model);
            let (status, result) = bank.prove(&[read.z3_ast, keep.z3_ast, premise.z3_ast, target.z3_ast], false);
            assert_eq!(status["sat_claim"], true);
            let (root, result) = result.unwrap();
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, read.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, read.z3_ast, false), None);
            assert_eq!(
                evaluate_bool(&ctx, result.model, overlap.mk_eq(&Ast::mk_bv_u64(&ctx, 2, 3)).z3_ast, false),
                Some(true)
            );
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn joint_bitfield_bounds_scan_and_container_width() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let before = test_query_count();
        for (width, arity, expected) in [(128, 62, true), (128, 63, true), (128, 64, true), (129, 2, false)] {
            let cfg = solver.declare_bitvector(width, SourceLoc::unknown());
            let cfg = solver.translate_exp(&Exp::Var(cfg));
            let source = fixed_model(&ctx, &[(&cfg, &Ast::mk_bv_u64(&ctx, width, 16))]);
            let target = cfg.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
            let allowed = cfg.extract(4, 3).mk_eq(&Ast::mk_bv_u64(&ctx, 2, 2)).mk_not();
            let false_term = Ast::mk_bool(&ctx, false);
            let mut arms = vec![false_term.z3_ast; arity];
            arms[0] = allowed.z3_ast;
            unsafe {
                let z3 = ctx.z3_ctx;
                let locked = BitfieldValue::from_target(&target).unwrap();
                let premise = owned_ast(&ctx, Z3_mk_or(z3, arity.try_into().unwrap(), arms.as_ptr()));
                let mut budget = 16;
                let result = try_joint_bitfield(&ctx, premise.z3_ast, source.model, &locked, &mut budget, Some);
                assert_eq!(result.is_some(), expected, "容器位宽为 {width}，支路数为 {arity}");
                if expected {
                    assert_eq!(budget, 15);
                } else {
                    assert_eq!(budget, 16);
                }
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_equality_unwraps_bitvector_ite_eq_and_neq() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |width| {
            let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let cfg = declare(8);
        let addr = declare(64);
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let cond = cfg.extract(4, 4).mk_eq(&bv(1, 1));
        let high = addr.extract(63, 9).mk_concat(&bv(9, 0x1ff));
        let low = addr.extract(63, 10).mk_concat(&bv(10, 0));
        let nonzero = cond.ite(&high, &low).mk_eq(&bv(64, 0)).mk_not();
        let nested = cfg.extract(0, 0).mk_eq(&bv(1, 1)).ite(&low, &high);
        let equality = bv(64, 0x1400).mk_eq(&cond.ite(&high, &nested));
        let initial_cfg = cfg.mk_eq(&bv(8, 3));
        let initial_addr = addr.mk_eq(&bv(64, 0x55));
        let source = fixed_model(&ctx, &[(&cfg, &bv(8, 3)), (&addr, &bv(64, 0x55))]);
        let before = test_query_count();
        for (goal, premise, expected_cfg, expected_addr) in [
            (&nonzero, &initial_cfg, 3, 0xffff_ffff_ffff_fc55),
            (&nonzero, &initial_addr, 0x13, 0x55),
            (&equality, &initial_cfg, 3, 0x1455),
        ] {
            let root = premise.mk_and(goal);
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, true), Some(false));
                let result = repair_compound(&root, source.model, goal.z3_ast, true)
                    .expect("应沿位向量 ITE 的分支修好等式及其否定");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
                let expected = cfg.mk_eq(&bv(8, expected_cfg)).mk_and(&addr.mk_eq(&bv(64, expected_addr)));
                assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, true), Some(true));
                let initial = initial_cfg.mk_and(&initial_addr);
                assert_eq!(evaluate_bool(&ctx, source.model, initial.z3_ast, true), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_equality_deep_nested_bitvector_ite_does_not_exhaust_budget() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(x));
        let guard = Ast::mk_bool(&ctx, true);
        let zero = Ast::mk_bv_u64(&ctx, 8, 0);
        let one = Ast::mk_bv_u64(&ctx, 8, 1);
        let mut nested = x.clone();
        for _ in 0..4 {
            nested = guard.ite(&nested, &zero);
            assert!(nested.rewrite_kind(decl_kind::ITE));
        }
        let goal = nested.mk_eq(&one);
        let source = fixed_model(&ctx, &[(&x, &zero)]);
        let before = test_query_count();
        let mut budget = 47;
        unsafe {
            assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
            let result = repair_equality(&goal, source.model, None, &mut budget, |copy, _| Some(copy))
                .expect("应在预算内修好四层嵌套位向量 ITE 的等式");
            assert_eq!(evaluate_bool(&ctx, result.model, goal.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, x.mk_eq(&one).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, x.mk_eq(&zero).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_coupled_premises_preserves_previously_repaired_premise() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(x));
        let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let target = solver.translate_exp(&Exp::Var(flag));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let lower = bv(0).mk_bvult(&x);
        let upper = x.mk_bvult(&bv(0x80));
        let source = fixed_model(&ctx, &[(&x, &bv(0xff)), (&target, &Ast::mk_bool(&ctx, true))]);
        let root =
            unsafe { owned_ast(&ctx, Z3_mk_and(ctx.z3_ctx, 3, [lower.z3_ast, upper.z3_ast, target.z3_ast].as_ptr())) };
        let before = test_query_count();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, source.model, lower.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, upper.z3_ast, true), Some(false));
            let result =
                repair_compound(&root, source.model, target.z3_ast, true).expect("修好区间下界时应保留已修好的上界");
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, x.mk_eq(&bv(1)).z3_ast, true), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn compound_guard_repairs_a_scalar_missing_from_the_retained_model() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let left = declare(Ty::Bool);
        let right = declare(Ty::Bool);
        let word = declare(Ty::BitVec(8));
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let target = left.mk_and(&right);
        let expected = word.mk_eq(&Ast::mk_bv_u64(&ctx, 8, 0x35));
        let root = target.mk_and(&expected);
        let source = fixed_model(&ctx, &[(&left, &yes), (&right, &no)]);
        let before = test_query_count();
        unsafe {
            let result = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("应为已命中的复合分支补齐留存见证缺少的标量");
            assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, right.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, expected.z3_ast, false), None);
            let conflict = root.mk_and(&expected.mk_not());
            assert!(repair_compound(&conflict, source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_affine_bitfield_handles_nary_bvadd() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let a = declare();
        let b = declare();
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let mut sum = bv(8, 1).mk_bvadd(&a).mk_bvadd(&b);
        assert!(sum.simplify());
        assert!(sum.rewrite_kind(decl_kind::BADD));
        assert_eq!(sum.rewrite_args().len(), 3);
        let goal = sum.extract(7, 4).mk_eq(&bv(4, 0xa));
        let source = fixed_model(&ctx, &[(&a, &bv(8, 2)), (&b, &bv(8, 3))]);
        let before = test_query_count();
        for (premise, expected_a, expected_b) in [(b.mk_eq(&bv(8, 3)), 0xa2, 3), (a.mk_eq(&bv(8, 2)), 2, 0xa3)] {
            let root = premise.mk_and(&goal);
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, true), Some(false));
                let result = repair_compound(&root, source.model, goal.z3_ast, true)
                    .expect("应从扁平加法反推写入其中一个操作数");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
                let expected = a.mk_eq(&bv(8, expected_a)).mk_and(&b.mk_eq(&bv(8, expected_b)));
                assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, true), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn affine_bitfield_repairs_symbolic_offset_with_an_active_ite_operand() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let guard = declare(Ty::Bool);
        let word = declare(Ty::BitVec(8));
        let offset = declare(Ty::BitVec(8));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let yes = Ast::mk_bool(&ctx, true);
        let value = guard.ite(&word, &bv(8, 0x70));
        let source = fixed_model(&ctx, &[(&guard, &yes), (&word, &bv(8, 0x30)), (&offset, &bv(8, 5))]);
        let before = test_query_count();
        for (sum, high, fixed, input, expected, initial) in [
            (value.mk_bvadd(&offset), 0, offset.mk_eq(&bv(8, 5)), &word, 0, 0x30),
            (value.mk_bvsub(&offset), 1, word.mk_eq(&bv(8, 0x30)), &offset, 0x15, 5),
        ] {
            let goal = sum.extract(7, 4).mk_eq(&bv(4, high));
            let root = guard.mk_and(&fixed).mk_and(&goal);
            unsafe {
                let result =
                    repair_compound(&root, source.model, goal.z3_ast, false).expect("应按当前条件分支反演二元符号偏移");
                let exact = input.mk_eq(&bv(8, expected));
                assert_eq!(evaluate_bool(&ctx, result.model, exact.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
                let old = input.mk_eq(&bv(8, initial));
                assert_eq!(evaluate_bool(&ctx, source.model, old.z3_ast, false), Some(true));
                assert!(repair_compound(&root.mk_and(&old), source.model, goal.z3_ast, false).is_none());
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn affine_bitfield_checks_wraparound_and_rejects_stale_operands() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let word = declare();
        let offset = declare();
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let nibble = |value| Ast::mk_bv_u64(&ctx, 4, value);
        let source = fixed_model(&ctx, &[(&word, &bv(0xe3)), (&offset, &bv(0x15))]);
        let sum = word.mk_bvadd(&offset);
        let goal = sum.extract(7, 4).mk_eq(&nibble(0));
        let root = offset.mk_eq(&bv(0x15)).mk_and(&goal);
        let before = test_query_count();
        unsafe {
            let result = repair_compound(&root, source.model, goal.z3_ast, false)
                .expect("应将 0x08 - 0x15 按 8 位回绕反演为 0xf3");
            let expected = word.mk_eq(&bv(0xf3)).mk_and(&sum.mk_eq(&bv(0x08)));
            assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));

            let guard = word.mk_bvule(&bv(0xe3));
            let conditional = guard.ite(&word, &bv(0x70)).mk_bvadd(&bv(0x15));
            assert_eq!(evaluate_bool(&ctx, source.model, guard.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, guard.z3_ast, false), Some(false));
            for (expression, high) in [
                (word.mk_bvadd(&word.mk_bvsub(&bv(2))), 0xb),
                (word.mk_bvsub(&word.mk_bvadd(&bv(2))), 0),
                (conditional, 0),
            ] {
                let goal = expression.extract(7, 4).mk_eq(&nibble(high));
                let mut budget = 16;
                let result = repair_equality(&goal, source.model, None, &mut budget, |_, _| {
                    panic!("共享自由符号或 ite 支路改变后，失效候选不得交给接受回调")
                });
                assert!(result.is_none());
                assert_eq!(budget, 14, "保留低位和低位清零的两个候选都应试过");
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_leaf_clears_low_bits_for_power_of_two_remainder() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |width| {
            let symbol = solver.declare_bitvector(width, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let x = declare(12);
        let w = declare(8);
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let divisor = w.sign_extend(8);
        let signed = unsafe { owned_ast(&ctx, Z3_mk_bvsrem(ctx.z3_ctx, x.zero_extend(4).z3_ast, divisor.z3_ast)) };
        let unsigned = x.extract(10, 1).sign_extend(6).mk_bvurem(&divisor);
        let before = test_query_count();
        for (remainder, initial, aligned, unaligned) in [(signed, 0x105, 0x100, 0x101), (unsigned, 0x90b, 0x901, 0x903)]
        {
            let equality = remainder.mk_eq(&bv(16, 0));
            for (goal, initial, expected) in
                [(equality.clone(), initial, aligned), (equality.mk_not(), aligned, unaligned)]
            {
                let premise = w.mk_eq(&bv(8, 8));
                let root = premise.mk_and(&goal);
                let source = fixed_model(&ctx, &[(&x, &bv(12, initial)), (&w, &bv(8, 8))]);
                unsafe {
                    assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, true), Some(false));
                    let result = repair_compound(&root, source.model, goal.z3_ast, true)
                        .expect("应试清或置位被除数自由位段的低位");
                    assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
                    assert_eq!(evaluate_bool(&ctx, result.model, x.mk_eq(&bv(12, expected)).z3_ast, true), Some(true));
                }
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_extract_bvadd_const_equality() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(64, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(x));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let offset = bv(64, 0xffff_ffff_8000_0000);
        let outer = offset.mk_bvadd(&x);
        let equality = outer.extract(63, 28).mk_eq(&bv(36, 0));
        let before = test_query_count();
        for (goal, initial, expected) in
            [(equality.clone(), 0x100, 0x8000_0100), (equality.mk_not(), 0x8000_0100, 0x9000_0100)]
        {
            let initial = bv(64, initial);
            let source = fixed_model(&ctx, &[(&x, &initial)]);
            let mut budget = 1;
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
                let repaired = repair_equality(&goal, source.model, None, &mut budget, |copy, _| Some(copy))
                    .expect("应在一步内反推位段等式");
                assert_eq!(budget, 0);
                assert_eq!(evaluate_bool(&ctx, repaired.model, goal.z3_ast, false), Some(true));
                let expected = x.mk_eq(&bv(64, expected));
                assert_eq!(evaluate_bool(&ctx, repaired.model, expected.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, x.mk_eq(&initial).z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_affine_equality_through_disjoint_bitvector_parts() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_bitvector(16, SourceLoc::unknown());
        let y = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(x));
        let y = solver.translate_exp(&Exp::Var(y));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let hi = x.extract(7, 0).mk_concat(&bv(8, 0));
        let lo = y.zero_extend(8);
        let inner = lo.mk_bvor(&hi);
        let offset = bv(16, 0x8000);
        let source = fixed_model(&ctx, &[(&x, &bv(16, 0xab00)), (&y, &bv(8, 0x05))]);
        let expected = x.mk_eq(&bv(16, 0xab80)).mk_and(&y.mk_eq(&bv(8, 0x05)));
        let before = test_query_count();
        for outer in [inner.mk_bvsub(&offset), inner.mk_bvadd(&offset)] {
            for goal in [outer.extract(15, 8).mk_eq(&bv(8, 0)), outer.mk_eq(&bv(16, 5))] {
                let mut budget = 2;
                unsafe {
                    let repaired = repair_equality(&goal, source.model, None, &mut budget, |copy, _| {
                        assert_eq!(evaluate_bool(&ctx, copy.model, goal.z3_ast, false), Some(true));
                        Some(copy)
                    })
                    .expect("应只改动自由符号中映射到高位的位段");
                    assert_eq!(evaluate_bool(&ctx, repaired.model, expected.z3_ast, false), Some(true));
                }
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_unassigned_boolean_definitions_in_dependency_order() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let word = declare(Ty::BitVec(8));
        let inner = declare(Ty::Bool);
        let outer = declare(Ty::Bool);
        let yes = Ast::mk_bool(&ctx, true);
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let target = word.extract(0, 0).mk_eq(&bv(1, 1)).mk_not();
        let inner_definition = inner.mk_eq(&word.extract(7, 7).mk_eq(&bv(1, 1)));
        let outer_definition = outer.mk_eq(&inner.mk_and(&target));
        let root = inner_definition.mk_and(&outer_definition).mk_and(&target);
        let source = fixed_model(&ctx, &[(&word, &bv(8, 0x81))]);
        let before = test_query_count();

        unsafe {
            let result = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("应从模型已知的右式补齐缺失的布尔定义");
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, inner.mk_eq(&yes).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, outer.mk_eq(&yes).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, word.mk_eq(&bv(8, 0x80)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, inner.z3_ast, false), None);
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_violated_boolean_definition_equality() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let p = declare(Ty::Bool);
        let q = declare(Ty::Bool);
        let bit = declare(Ty::BitVec(1));
        let yes = Ast::mk_bool(&ctx, true);
        let one = Ast::mk_bv_u64(&ctx, 1, 1);
        let zero = Ast::mk_bv_u64(&ctx, 1, 0);
        let is_one = bit.mk_eq(&one);
        let premise = p.mk_eq(&q.mk_and(&is_one));
        let target = is_one.mk_not();
        let root = premise.mk_and(&q).mk_and(&target);
        let source = fixed_model(&ctx, &[(&p, &yes), (&q, &yes), (&bit, &one)]);
        let after_flip = fixed_model(&ctx, &[(&p, &yes), (&q, &yes), (&bit, &zero)]);

        let before = test_query_count();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, source.model, premise.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, after_flip.model, premise.z3_ast, true), Some(false));
            let mut budget = 1;
            let result = repair_equality(&premise, after_flip.model, None, &mut budget, |trial, _| {
                (evaluate_bool(&ctx, trial.model, root.z3_ast, true) == Some(true)).then_some(trial)
            })
            .expect("翻转一位后应在一步内修好布尔定义");
            assert_eq!(budget, 0);
            assert_eq!(evaluate_bool(&ctx, result.model, p.z3_ast, true), Some(false));

            let result = repair_compound(&root, source.model, target.z3_ast, true).expect("应修好目标和全部前提");
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, p.z3_ast, true), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_long_boolean_definition_chain_after_bit_flip() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let input = declare(Ty::BitVec(8));
        let enabled = declare(Ty::Bool);
        let flags: Vec<_> = (0..12).map(|_| declare(Ty::Bool)).collect();
        let yes = Ast::mk_bool(&ctx, true);
        let old = Ast::mk_bv_u64(&ctx, 8, 0x91);
        let expected = Ast::mk_bv_u64(&ctx, 8, 0x81);
        let bit_set = input.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let definitions: Vec<_> = flags
            .iter()
            .zip(std::iter::once(&bit_set).chain(&flags))
            .map(|(flag, dependency)| flag.mk_eq(&dependency.mk_and(&enabled)))
            .collect();
        let prefix = definitions.iter().fold(enabled.clone(), |prefix, definition| prefix.mk_and(definition));
        let target = bit_set.mk_not();
        let root = prefix.mk_and(&target);
        let bindings: Vec<_> =
            [(&input, &old), (&enabled, &yes)].into_iter().chain(flags.iter().map(|flag| (flag, &yes))).collect();
        let source = fixed_model(&ctx, &bindings);
        let before = test_query_count();
        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true).expect("见证应补齐全部布尔定义");
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, input.mk_eq(&expected).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, flags.last().unwrap().z3_ast, true), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, input.mk_eq(&old).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, flags.last().unwrap().z3_ast, true), Some(true));
            let impossible = root.mk_and(flags.last().unwrap());
            assert!(repair_compound(&impossible, source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn bit_flip_repairs_a_second_guarded_premise_after_expensive_first_premise() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let input = declare(Ty::BitVec(8));
        let first_value = declare(Ty::Bool);
        let second_value = declare(Ty::Bool);
        let selector = declare(Ty::Bool);
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let old = Ast::mk_bv_u64(&ctx, 8, 0x03);
        let expected = Ast::mk_bv_u64(&ctx, 8, 0x13);
        let target = input.extract(4, 4).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1));
        let conjunction = (0..5).fold(first_value.clone(), |term, _| selector.mk_and(&term));
        let first = target.mk_not().mk_or(&conjunction);
        let second = target.mk_not().mk_or(&selector.ite(&second_value, &no));
        let root = second.mk_and(&first).mk_and(&target);
        let source = fixed_model(&ctx, &[(&input, &old), (&first_value, &no), (&second_value, &no), (&selector, &yes)]);
        let before = test_query_count();
        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true).expect("应核验两条修补后的前提");
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, input.mk_eq(&expected).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, first_value.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, second_value.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, input.mk_eq(&old).z3_ast, true), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn premise_reuses_satisfied_alternative_before_spending_budget_on_other_arm() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let word = declare(Ty::BitVec(8));
        let keep = declare(Ty::Bool);
        let required = declare(Ty::Bool);
        let flags: Vec<_> = (0..16).map(|_| declare(Ty::Bool)).collect();
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let old = Ast::mk_bv_u64(&ctx, 8, 0x15);
        let new = Ast::mk_bv_u64(&ctx, 8, 0x14);
        let target = word.extract(0, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 0));
        let expensive = flags.iter().cloned().reduce(|left, right| left.mk_and(&right)).unwrap();
        let premise = target.ite(&expensive.mk_or(&keep).mk_and(&required), &yes);
        let root = premise.mk_and(&target);
        let bindings: Vec<_> = [(&word, &old), (&keep, &yes), (&required, &no)]
            .into_iter()
            .chain(flags.iter().map(|flag| (flag, &no)))
            .collect();
        let source = fixed_model(&ctx, &bindings);
        let before = test_query_count();

        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("应保留已成立的析取臂，并在预算内修好剩余前提");
            assert_ne!(repaired.model, source.model);
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, word.mk_eq(&new).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, required.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, expensive.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, word.mk_eq(&old).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, required.z3_ast, false), Some(false));
            let conflict = root.mk_and(&required.mk_not());
            assert!(repair_compound(&conflict, source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn compound_witness_reuses_deep_guarded_conjuncts() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let required = declare();
        let flags: Vec<_> = (0..48).map(|_| declare()).collect();
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let existing = flags.iter().fold(yes.clone(), |premise, flag| flag.ite(&premise, &no));
        let goal = existing.mk_and(&required);
        let bindings: Vec<_> = std::iter::once((&required, &no)).chain(flags.iter().map(|flag| (flag, &yes))).collect();
        let source = fixed_model(&ctx, &bindings);
        let before = test_query_count();

        unsafe {
            let repaired =
                repair_compound(&goal, source.model, goal.z3_ast, true).expect("应在预算内保留源模型已满足的深层守卫");
            assert_ne!(repaired.model, source.model);
            assert_eq!(evaluate_bool(&ctx, repaired.model, goal.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, required.z3_ast, false), Some(false));
            assert!(repair_compound(&goal.mk_and(&required.mk_not()), source.model, goal.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn compound_witness_reserves_budget_to_revisit_satisfied_disjunction() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let a = declare();
        let b = declare();
        let flags: Vec<_> = (0..20).map(|_| declare()).collect();
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let rest = flags.iter().rev().cloned().reduce(|tail, flag| flag.mk_and(&tail)).unwrap();
        let goal = a.mk_or(&b).mk_and(&b.mk_not().mk_and(&rest));
        let bindings: Vec<_> =
            [(&a, &no), (&b, &yes)].into_iter().chain(flags.iter().map(|flag| (flag, &yes))).collect();
        let source = fixed_model(&ctx, &bindings);
        let before = test_query_count();

        unsafe {
            let repaired = repair_compound(&goal, source.model, goal.z3_ast, true)
                .expect("试探跳过析取失败后应有预算回溯并修好另一臂");
            assert_eq!(evaluate_bool(&ctx, repaired.model, goal.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, a.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, b.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, a.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, b.z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn premise_recomputes_boolean_definitions_after_later_guard_repair() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_const(Ty::Bool, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let target = declare();
        let p = declare();
        let d = declare();
        let dependent = declare();
        let first = declare();
        let enabled = declare();
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let guard = target.ite(&p, &yes);
        let d_definition = d.mk_eq(&target.mk_and(&p.mk_not()));
        let dependent_definition = dependent.mk_eq(&d.mk_and(&enabled));
        let first_definition = first.mk_eq(&target.mk_and(&enabled));
        let root = guard.mk_and(&d_definition).mk_and(&dependent_definition).mk_and(&first_definition).mk_and(&target);
        let source = fixed_model(
            &ctx,
            &[(&target, &no), (&p, &no), (&d, &no), (&dependent, &no), (&first, &no), (&enabled, &yes)],
        );
        let before = test_query_count();

        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("后续守卫翻转 p 时应同步重算 d 及其依赖定义");
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            for (term, value) in [(&target, true), (&p, true), (&d, false), (&dependent, false), (&first, true)] {
                assert_eq!(evaluate_bool(&ctx, repaired.model, term.z3_ast, false), Some(value));
                assert_eq!(evaluate_bool(&ctx, source.model, term.z3_ast, false), Some(false));
            }
            assert!(repair_compound(&root.mk_and(&dependent), source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn premise_repairs_boolean_dependencies_after_costly_guard() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let word = declare(Ty::BitVec(8));
        let required = declare(Ty::Bool);
        let followup = declare(Ty::Bool);
        let stable: Vec<_> = (0..4).map(|_| declare(Ty::Bool)).collect();
        let flags: Vec<_> = (0..12).map(|_| declare(Ty::Bool)).collect();
        let yes = Ast::mk_bool(&ctx, true);
        let no = Ast::mk_bool(&ctx, false);
        let old = Ast::mk_bv_u64(&ctx, 8, 0x85);
        let new = Ast::mk_bv_u64(&ctx, 8, 0x86);
        let target = word.extract(1, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 2, 2));
        let old_target = target.mk_not();
        let conjunction = stable.iter().fold(required.clone(), |term, flag| flag.mk_and(&term));
        let guard = target.ite(&conjunction, &yes);
        let definitions = flags
            .iter()
            .zip(std::iter::once(&old_target).chain(&flags))
            .map(|(flag, dependency)| flag.mk_eq(&dependency.mk_and(&stable[0])));
        let definitions = definitions.reduce(|left, right| left.mk_and(&right)).unwrap();
        let root = definitions.mk_and(&guard).mk_and(&target);
        let bindings: Vec<_> = [(&word, &old), (&required, &no), (&followup, &no)]
            .into_iter()
            .chain(stable.iter().chain(&flags).map(|flag| (flag, &yes)))
            .collect();
        let source = fixed_model(&ctx, &bindings);
        let last = flags.last().unwrap();
        let before = test_query_count();

        unsafe {
            let repaired = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("应在逐项预算耗尽前按依赖重算受影响的定义");
            assert_ne!(repaired.model, source.model);
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, word.mk_eq(&new).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, required.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, last.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, word.mk_eq(&old).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, required.z3_ast, false), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, last.z3_ast, false), Some(true));
            assert!(repair_compound(&root.mk_and(last), source.model, target.z3_ast, true).is_none());

            let shorter_guard =
                target.ite(&stable[2..].iter().fold(required.clone(), |term, flag| flag.mk_and(&term)), &yes);
            let later = last.mk_or(&followup);
            let root = definitions.mk_and(&later).mk_and(&shorter_guard).mk_and(&target);
            let repaired = repair_compound(&root, source.model, target.z3_ast, true)
                .expect("重算定义后应继续修补仍违例的普通前提");
            assert_ne!(repaired.model, source.model);
            assert_eq!(evaluate_bool(&ctx, repaired.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, repaired.model, followup.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, followup.z3_ast, false), Some(false));
            assert!(repair_compound(&root.mk_and(&followup.mk_not()), source.model, target.z3_ast, true).is_none());
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn rotated_range_repairs_the_boolean_definitions_of_its_candidate() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let value = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let flag = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let value = solver.translate_exp(&Exp::Var(value));
        let flag = solver.translate_exp(&Exp::Var(flag));
        let bv = |bits| Ast::mk_bv_u64(&ctx, 8, bits);
        let source = fixed_model(&ctx, &[(&value, &bv(0x73)), (&flag, &Ast::mk_bool(&ctx, true))]);
        let definition = flag.mk_eq(&value.extract(6, 6).mk_eq(&Ast::mk_bv_u64(&ctx, 1, 1)));
        let target = bv(6).mk_bvadd(&value).mk_bvule(&bv(26));
        let aligned = value.extract(3, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 3));
        let root = definition.mk_and(&aligned).mk_and(&target);
        let before = test_query_count();
        unsafe {
            let rotation = rotated_range::RotatedTarget::new(&target);
            let model = rotation.repair(&root, source.model).expect("旋转见证应重算其布尔定义");
            assert_eq!(evaluate_bool(&ctx, model.model, root.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, value.mk_eq(&bv(3)).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, flag.z3_ast, true), Some(false));
            assert_eq!(evaluate_bool(&ctx, source.model, value.mk_eq(&bv(0x73)).z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, flag.z3_ast, true), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repairs_bv_inequality_through_active_ite_and_concat_extract() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let cond = declare(Ty::Bool);
        let hi_var = declare(Ty::BitVec(64));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let hi =
            cond.ite(&hi_var.extract(63, 9).mk_concat(&bv(9, 0x1ff)), &hi_var.extract(63, 10).mk_concat(&bv(10, 0)));
        let factor = bv(128, 4);
        let extended = hi.zero_extend(64);
        let scaled = unsafe { owned_ast(&ctx, Z3_mk_bvmul(ctx.z3_ctx, factor.z3_ast, extended.z3_ast)) };
        let before = test_query_count();
        for (active, upper, lower, initial, expected_hi) in
            [(true, 0x16ab, 0x13ff, 0x1834, 0x15ff), (false, 0x1d00, 0x1800, 0x1834, 0x1c00)]
        {
            let source = fixed_model(&ctx, &[(&cond, &Ast::mk_bool(&ctx, active)), (&hi_var, &bv(64, initial))]);
            let target = scaled.mk_bvsle(&bv(128, 4 * upper));
            let premise = hi.mk_bvule(&bv(64, lower)).mk_not();
            let root = premise.mk_and(&target);
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, root.z3_ast, true), Some(false));
                let result = repair_compound(&root, source.model, target.z3_ast, true)
                    .expect("应按活跃分支截去的低位计算步长并修好两条比较");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, true), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, hi.mk_eq(&bv(64, expected_hi)).z3_ast, true), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, hi_var.mk_eq(&bv(64, initial)).z3_ast, true), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_rotated_subset_preserves_alignment_and_checks_all_premises() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_const(Ty::BitVec(12), SourceLoc::unknown());
        let base = solver.translate_exp(&Exp::Var(symbol));
        let bv = |value| Ast::mk_bv_u64(&ctx, 12, value);
        let address = base.mk_bvadd(&bv(0x40));
        let start = address.mk_bvsub(&bv(0x50c));
        let end = address.mk_bvadd(&bv(0x10)).mk_bvsub(&bv(0x50c));
        let target = start.mk_bvule(&bv(0x1e)).mk_and(&end.mk_bvult(&bv(0x1f))).mk_and(&start.mk_bvule(&end));
        let aligned = base.extract(3, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 5));
        let legal = aligned.mk_and(&target);
        let impossible = legal.mk_and(&base.mk_eq(&bv(0x8e5)));
        let source = fixed_model(&ctx, &[(&base, &bv(0x8e5))]);
        let before = test_query_count();
        unsafe {
            let rotation = rotated_range::RotatedTarget::new(&target);
            assert!(rotation.repair(&impossible, source.model).is_none());
            let result = rotation.repair(&legal, source.model).expect("应同时满足三个旋转比较并保留低位");
            assert_eq!(evaluate_bool(&ctx, result.model, legal.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, base.mk_eq(&bv(0x4d5)).z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, source.model, base.mk_eq(&bv(0x8e5)).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), before);
        solver.assert_native(impossible);
        assert_eq!(solver.check_sat(SourceLoc::unknown()), Unsat);
    }

    #[test]
    fn rotated_witness_repairs_split_upper_bound_on_the_full_word() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let word = solver.declare_bitvector(16, SourceLoc::unknown());
        let word = solver.translate_exp(&Exp::Var(word));
        let bv = |value| Ast::mk_bv_u64(&ctx, 16, value);
        let original = bv(0x7303);
        let source = fixed_model(&ctx, &[(&word, &original)]);
        let rotated = word.mk_bvadd(&bv(0xff00));
        let high = rotated.extract(15, 5).mk_eq(&Ast::mk_bv_u64(&ctx, 11, 0));
        let mut low = rotated.extract(4, 0);
        assert!(low.simplify_native());
        let low = low.mk_bvule(&Ast::mk_bv_u64(&ctx, 5, 19));
        let goal = high.mk_and(&low);
        let alignment = word.extract(1, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 2, 3));
        let complete = alignment.mk_and(&goal);
        let before = test_query_count();
        unsafe {
            let target = rotated_range::RotatedTarget::new(&goal);
            let model = target.repair(&complete, source.model).expect("应在原位宽的旋转坐标内试值");
            assert_eq!(evaluate_bool(&ctx, model.model, complete.z3_ast, true), Some(true));
            assert_eq!(evaluate_bool(&ctx, model.model, word.mk_eq(&bv(0x0103)).z3_ast, false), Some(true));
            assert!(target.repair(&word.mk_eq(&original).mk_and(&complete), source.model).is_none());
            assert_eq!(evaluate_bool(&ctx, source.model, word.mk_eq(&original).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_rotated_range_normalized_add_wraps_and_preserves_low_bits() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_const(Ty::BitVec(8), SourceLoc::unknown());
        let value = solver.translate_exp(&Exp::Var(input));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let rotated = bv(6).mk_bvadd(&value);
        let end = bv(22).mk_bvadd(&value);
        let interval = rotated.mk_bvule(&bv(26)).mk_and(&end.mk_bvult(&bv(27))).mk_and(&rotated.mk_bvule(&end));
        let aligned = value.extract(3, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 3));
        let source = fixed_model(&ctx, &[(&value, &bv(0x73))]);
        let before = test_query_count();
        unsafe {
            let root = aligned.mk_and(&interval);
            let rotation = rotated_range::RotatedTarget::new(&interval);
            let result = rotation.repair(&root, source.model).expect("应试到环绕后的对齐值");
            assert_eq!(evaluate_bool(&ctx, result.model, value.mk_eq(&bv(3)).z3_ast, false), Some(true));

            let zero_origin = value.mk_bvand(&bv(0xf0)).mk_bvor(&bv(5)).mk_bvule(&bv(0x45));
            let source = fixed_model(&ctx, &[(&value, &bv(0xf9))]);
            let fixed_bits = value.extract(3, 0).mk_eq(&Ast::mk_bv_u64(&ctx, 4, 9));
            let root = fixed_bits.mk_and(&zero_origin);
            let rotation = rotated_range::RotatedTarget::new(&zero_origin);
            let result = rotation.repair(&root, source.model).expect("应识别已消去减零的区间");
            assert_eq!(evaluate_bool(&ctx, result.model, value.mk_eq(&bv(0x39)).z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count(), before);
    }

    #[test]
    fn repair_bv_inequality_inverts_affine_bvadd_with_ite_offset() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = |ty| {
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let mode = declare(Ty::Bool);
        let addr = declare(Ty::BitVec(64));
        let begin = declare(Ty::BitVec(64));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let offset = mode.ite(&bv(128, 8), &bv(128, 4));
        let end = addr.zero_extend(64).mk_bvadd(&offset);
        let start =
            unsafe { owned_ast(&ctx, Z3_mk_bvmul(ctx.z3_ctx, bv(128, 4).z3_ast, begin.zero_extend(64).z3_ast)) };
        let goal = end.mk_bvsle(&start).mk_not();
        let before = test_query_count();
        for (active, expected) in [(true, 121), (false, 125)] {
            let concrete_mode = Ast::mk_bool(&ctx, active);
            let source = fixed_model(&ctx, &[(&mode, &concrete_mode), (&addr, &bv(64, 100)), (&begin, &bv(64, 32))]);
            let premise = mode
                .mk_eq(&concrete_mode)
                .mk_and(&begin.mk_eq(&bv(64, 32)))
                .mk_and(&addr.mk_bvule(&bv(64, expected + 4)));
            let root = premise.mk_and(&goal);
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
                let result = repair_compound(&root, source.model, goal.z3_ast, false)
                    .expect("应减去活跃 ITE 加数，修出严格有符号下界");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, addr.mk_eq(&bv(64, expected)).z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, addr.mk_eq(&bv(64, 100)).z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_bv_inequality_inverts_nary_bvadd_and_bvsub_unsigned() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut declare = || {
            let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
            solver.translate_exp(&Exp::Var(symbol))
        };
        let a = declare();
        let b = declare();
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let mut sum = a.mk_bvadd(&b).mk_bvadd(&bv(3));
        assert!(sum.simplify());
        assert!(sum.rewrite_kind(decl_kind::BADD));
        assert_eq!(sum.rewrite_args().len(), 3);
        let difference = a.mk_bvsub(&b);
        let bound = bv(16);
        let before = test_query_count();
        for (goal, initial_a, initial_b, expected_a, expected_b) in [
            (sum.mk_bvule(&bound), 40, 8, 5, 8),
            (sum.mk_bvult(&bound), 40, 8, 4, 8),
            (sum.mk_bvule(&bound).mk_not(), 2, 8, 6, 8),
            (sum.mk_bvult(&bound).mk_not(), 2, 8, 5, 8),
            (difference.mk_bvule(&bound), 40, 8, 24, 8),
            (difference.mk_bvult(&bound), 40, 8, 40, 25),
            (difference.mk_bvule(&bound).mk_not(), 40, 30, 40, 23),
            (difference.mk_bvult(&bound).mk_not(), 40, 30, 40, 24),
            (a.mk_bvadd(&bv(250)).mk_bvule(&bv(3)), 2, 8, 9, 8),
        ] {
            let source = fixed_model(&ctx, &[(&a, &bv(initial_a)), (&b, &bv(initial_b))]);
            let [premise_a, premise_b] =
                [(&a, initial_a, expected_a), (&b, initial_b, expected_b)].map(|(symbol, initial, expected)| {
                    bv(initial.min(expected)).mk_bvule(symbol).mk_and(&symbol.mk_bvule(&bv(initial.max(expected))))
                });
            let premise = premise_a.mk_and(&premise_b);
            let expected = a.mk_eq(&bv(expected_a)).mk_and(&b.mk_eq(&bv(expected_b)));
            let root = premise.mk_and(&goal);
            unsafe {
                assert_eq!(evaluate_bool(&ctx, source.model, premise.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
                let result =
                    repair_compound(&root, source.model, goal.z3_ast, false).expect("应按无符号边界反演加数或减数");
                assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
                assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));
            }
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_bv_inequality_checks_affine_wraparound_and_shared_symbol() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_bitvector(8, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(symbol));
        let bv = |value| Ast::mk_bv_u64(&ctx, 8, value);
        let source = fixed_model(&ctx, &[(&x, &bv(40))]);
        let wrapped = x.mk_bvadd(&bv(13));
        let before = test_query_count();
        unsafe {
            let goal = wrapped.mk_bvult(&x);
            let impossible = x.mk_bvule(&bv(242)).mk_and(&goal);
            assert!(repair_compound(&impossible, source.model, goal.z3_ast, true).is_none());
            let impossible = wrapped.mk_bvult(&x.mk_bvadd(&bv(13)));
            assert!(repair_compound(&impossible, source.model, impossible.z3_ast, true).is_none());
            let possible = x.mk_eq(&bv(250)).mk_and(&goal);
            let result = repair_compound(&possible, source.model, goal.z3_ast, true);
            assert!(result.is_some_and(|model| evaluate_bool(&ctx, model.model, possible.z3_ast, false) == Some(true)));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn repair_bv_inequality_preserves_bits_outside_affine_field() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let symbol = solver.declare_bitvector(16, SourceLoc::unknown());
        let x = solver.translate_exp(&Exp::Var(symbol));
        let bv = |width, value| Ast::mk_bv_u64(&ctx, width, value);
        let source = fixed_model(&ctx, &[(&x, &bv(16, 0xa1bb))]);
        let field = x.extract(11, 4).mk_concat(&bv(2, 1)).sign_extend(118);
        let sum = field.mk_bvadd(&bv(128, 3));
        let goal = bv(128, 112).mk_bvneg().mk_bvsge(&sum).mk_not().mk_not();
        let expected = x.mk_eq(&bv(16, 0xae3b));
        let premise = x.extract(15, 12).mk_eq(&bv(4, 0xa)).mk_and(&x.extract(3, 0).mk_eq(&bv(4, 0xb)));
        let root = premise.mk_and(&goal);
        let before = test_query_count();
        unsafe {
            assert_eq!(evaluate_bool(&ctx, source.model, goal.z3_ast, false), Some(false));
            let result = repair_compound(&root, source.model, goal.z3_ast, false)
                .expect("应保留位段外的位，并按有符号边界反演 128 位偏移");
            assert_eq!(evaluate_bool(&ctx, result.model, root.z3_ast, false), Some(true));
            assert_eq!(evaluate_bool(&ctx, result.model, expected.z3_ast, false), Some(true));
        }
        assert_eq!(test_query_count() - before, 0);
    }

    #[test]
    fn shadow_witness_never_claims_sat_for_stale_model_with_contradictory_prefix() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let p = solver.declare_const(Ty::Bool, info);
        solver.assert(Exp::Var(p));
        assert!(solver.check_sat(info).is_sat().unwrap());
        let mut bank = Bank::new(&ctx);
        bank.remember(solver.stashed_model.unwrap());
        let yes = solver.translate_exp(&Exp::Var(p));
        let no = solver.translate_exp(&Exp::Not(Box::new(Exp::Var(p))));
        assert_eq!(bank.evaluate(&[yes.z3_ast, no.z3_ast])["sat_claim"], false, "必须验证全部当前前提，不能只验证目标");
    }
}

pub(super) fn enabled() -> bool {
    shadow_enabled() || fast_enabled() || local_shadow_enabled()
}
fn fast_enabled() -> bool {
    crate::config::RegionOptions::current().witness_eval
}
fn shadow_enabled() -> bool {
    crate::config::RegionOptions::current().witness_shadow
}
fn local_shadow_enabled() -> bool {
    crate::config::RegionOptions::current().witness_local_shadow
}
pub(super) struct LocalSolver<'ctx> {
    pub(super) ctx: &'ctx Context,
    pub(super) solver: Z3_solver,
}
impl Drop for LocalSolver<'_> {
    fn drop(&mut self) {
        unsafe {
            Z3_solver_dec_ref(self.ctx.z3_ctx, self.solver);
        }
        #[cfg(test)]
        sat::TEST_RELEASES.with_borrow_mut(|counts| counts.solvers += 1);
    }
}
pub(super) struct ModelCopy<'ctx> {
    pub(super) ctx: &'ctx Context,
    pub(super) model: Z3_model,
}
impl<'ctx> ModelCopy<'ctx> {
    unsafe fn retain(ctx: &'ctx Context, model: Z3_model) -> Self {
        assert!(!model.is_null(), "可满足的查询必须提供求解模型");
        Z3_model_inc_ref(ctx.z3_ctx, model);
        Self { ctx, model }
    }
}

impl Drop for ModelCopy<'_> {
    fn drop(&mut self) {
        if !self.model.is_null() {
            unsafe {
                Z3_model_dec_ref(self.ctx.z3_ctx, self.model);
            }
        }
    }
}
unsafe fn copy_model(ctx: &Context, source: Z3_model) -> ModelCopy<'_> {
    copy_model_while(ctx, source, || true).unwrap()
}

// 普通查询保留原来的复制路径。可选证明在复制常量、函数解释及其参数时均检查截止时间。
unsafe fn copy_witness_model(ctx: &Context, source: Z3_model) -> Option<ModelCopy<'_>> {
    if z3_timeout::optional_bool_deadline().is_none() {
        return Some(copy_model(ctx, source));
    }
    z3_timeout::check_query().ok()?;
    copy_model_while(ctx, source, || z3_timeout::check_query().is_ok())
}

unsafe fn copy_model_while(
    ctx: &Context,
    source: Z3_model,
    mut proceed: impl FnMut() -> bool,
) -> Option<ModelCopy<'_>> {
    #[cfg(test)]
    TEST_MODEL_COPIES.set(TEST_MODEL_COPIES.get() + 1);
    // Z3_mk_model 会使 Z3_solver_get_model 返回的借用句柄失效。
    let retained = ModelCopy::retain(ctx, source);
    let source = retained.model;
    let z3 = ctx.z3_ctx;
    let copy = ModelCopy::retain(ctx, Z3_mk_model(z3));
    let model = copy.model;
    for i in 0..Z3_model_get_num_consts(z3, source) {
        if !proceed() {
            return None;
        }
        let decl = Z3_model_get_const_decl(z3, source, i);
        let value = Z3_model_get_const_interp(z3, source, decl);
        assert!(!value.is_null(), "已枚举的模型常量必须有解释");
        Z3_add_const_interp(z3, model, decl, value);
    }
    for i in 0..Z3_model_get_num_funcs(z3, source) {
        if !proceed() {
            return None;
        }
        let decl = Z3_model_get_func_decl(z3, source, i);
        let from = Z3_model_get_func_interp(z3, source, decl);
        assert!(!from.is_null(), "已枚举的模型函数必须有解释");
        Z3_func_interp_inc_ref(z3, from);
        let to = Z3_add_func_interp(z3, model, decl, Z3_func_interp_get_else(z3, from));
        Z3_func_interp_inc_ref(z3, to);
        let complete = (0..Z3_func_interp_get_num_entries(z3, from)).all(|index| {
            if !proceed() {
                return false;
            }
            let entry = Z3_func_interp_get_entry(z3, from, index);
            Z3_func_entry_inc_ref(z3, entry);
            let args = sat::AstVector::retain(z3, Z3_mk_ast_vector(z3));
            let ready = (0..Z3_func_entry_get_num_args(z3, entry)).all(|arg| {
                if !proceed() {
                    return false;
                }
                Z3_ast_vector_push(z3, args.1, Z3_func_entry_get_arg(z3, entry, arg));
                true
            });
            if ready {
                Z3_func_interp_add_entry(z3, to, args.1, Z3_func_entry_get_value(z3, entry));
            }
            Z3_func_entry_dec_ref(z3, entry);
            ready
        });
        Z3_func_interp_dec_ref(z3, to);
        Z3_func_interp_dec_ref(z3, from);
        if !complete {
            return None;
        }
    }
    proceed().then_some(copy)
}
pub(super) fn verify_query_formulas(ctx: &Context, query: Z3_solver, formulas: &[Ast<'_>]) -> Vec<bool> {
    unsafe {
        let source = query_model(ctx, query);
        verify_model_formulas(ctx, source.model, formulas)
    }
}

pub(super) unsafe fn verify_model_formulas(ctx: &Context, source: Z3_model, formulas: &[Ast<'_>]) -> Vec<bool> {
    unsafe {
        let model = copy_model(ctx, source);
        formulas.iter().map(|formula| evaluate_bool(ctx, model.model, formula.z3_ast, true) == Some(true)).collect()
    }
}

pub(super) fn verify_complete_query(
    ctx: &Context,
    model: Z3_model,
    terms: &[Z3_ast],
    original_target: Option<&Ast<'_>>,
) -> bool {
    unsafe {
        if z3_timeout::rewrite_stopped() {
            return false;
        }
        let Some(unknowns) = fast_eval::filter_unknown_complete_query(
            ctx,
            model,
            terms.iter().copied().chain(original_target.map(|target| target.z3_ast)),
        ) else {
            return false;
        };
        if unknowns.is_empty() {
            return true;
        }
        let Some(model) = copy_model_while(ctx, model, || !z3_timeout::rewrite_stopped()) else {
            return false;
        };
        unknowns.into_iter().all(|term| evaluate_bool(ctx, model.model, term, true) == Some(true))
    }
}

unsafe fn copy_query_model(ctx: &Context, query: Z3_solver) -> Option<ModelCopy<'_>> {
    let source = query_model(ctx, query);
    copy_witness_model(ctx, source.model)
}

unsafe fn query_model(ctx: &Context, query: Z3_solver) -> ModelCopy<'_> {
    let model = Z3_solver_get_model(ctx.z3_ctx, query);
    ModelCopy::retain(ctx, model)
}

unsafe fn evaluate_ast(ctx: &Context, model: Z3_model, ast: Z3_ast, completion: bool) -> Option<Z3_ast> {
    z3_timeout::check_query().ok()?;
    z3_timeout::verify_model_eval(ctx.z3_ctx, model, ast, z3_timeout::ModelEvalMode::Verify { completion }).ok()?
}

unsafe fn evaluate_bool(ctx: &Context, model: Z3_model, ast: Z3_ast, completion: bool) -> Option<bool> {
    if !completion {
        if let Some(value) = fast_eval::eval_bool_fast(ctx, model, ast) {
            return Some(value);
        }
    }
    let result = evaluate_ast(ctx, model, ast, completion)?;
    match Z3_get_bool_value(ctx.z3_ctx, result) {
        Z3_L_TRUE => Some(true),
        Z3_L_FALSE => Some(false),
        _ => None,
    }
}

unsafe fn concretize_bv(ctx: &Context, model: Z3_model, ast: Z3_ast) -> Option<Ast<'_>> {
    if let Some(value) = fast_eval::eval_bv_fast(ctx, model, ast) {
        return Some(value);
    }
    let result = evaluate_ast(ctx, model, ast, false)?;
    rewrite::is_bitvector_numeral(ctx.z3_ctx, result).then(|| owned_ast(ctx, result))
}

unsafe fn missing_scalars(ctx: &Context, model: Z3_model, root: Z3_ast) -> Option<Vec<Z3_func_decl>> {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    let mut decls = Vec::new();
    while let Some(node) = pending.pop() {
        z3_timeout::check_query().ok()?;
        if !seen.insert(node as usize) {
            continue;
        }
        if seen.len() > 100_000 {
            return None;
        }
        if Z3_get_ast_kind(ctx.z3_ctx, node) != AstKind::App {
            continue;
        }
        let app = Z3_to_app(ctx.z3_ctx, node);
        let n = Z3_get_app_num_args(ctx.z3_ctx, app);
        for i in 0..n {
            pending.push(Z3_get_app_arg(ctx.z3_ctx, app, i));
        }
        if n != 0 {
            continue;
        }
        let decl = Z3_get_app_decl(ctx.z3_ctx, app);
        let name = Z3_get_decl_name(ctx.z3_ctx, decl);
        if rewrite::decl_kind_raw(ctx.z3_ctx, decl) != decl_kind::UNINTERPRETED
            || Z3_get_symbol_kind(ctx.z3_ctx, name) != SymbolKind::Int
            || Z3_model_has_interp(ctx.z3_ctx, model, decl)
        {
            continue;
        }
        if matches!(Z3_get_sort_kind(ctx.z3_ctx, Z3_get_range(ctx.z3_ctx, decl)), SortKind::Bool | SortKind::BV) {
            decls.push(decl);
        }
    }
    Some(decls)
}
pub(super) struct Token {
    probe: Probe,
    evaluation: serde_json::Value,
    started: Instant,
}
enum Probe {
    Region { metadata: serde_json::Value, local_completion: Option<serde_json::Value> },
    Depth0 { source: SourceLoc, operation: SmtOperation, purpose: &'static str },
}
impl Token {
    pub fn finish(self, result: Z3_lbool) {
        let seconds = self.started.elapsed().as_secs_f64();
        let claim = self.evaluation["sat_claim"].as_bool().unwrap();
        let native_result = if result == Z3_L_TRUE {
            "sat"
        } else if result == Z3_L_FALSE {
            "unsat"
        } else {
            "unknown"
        };
        match self.probe {
            Probe::Region { metadata, local_completion } => {
                let local_claim = local_completion
                    .as_ref()
                    .is_some_and(|d| d["class"] == "A_new_variables" || d["class"] == "already_satisfied");
                let row = serde_json::json!({"local_completion":local_completion,"local_false_sat":local_claim && result==Z3_L_FALSE,"kind":"region_witness_shadow","query":metadata,"evaluation":self.evaluation,"native_result":native_result,"native_milliseconds":seconds*1000.0,"false_sat":claim && result==Z3_L_FALSE});
                eprintln!("{row}");
                assert!(!((claim || local_claim) && result == Z3_L_FALSE), "影子见证判SAT而原Z3判UNSAT，必须停止实验");
            }
            Probe::Depth0 { source, operation, purpose } => {
                // 到限后仍结算已发出的查询，中断结果计为 unknown。
                crate::log::with_path_account(|| {
                    let row = serde_json::json!({
                        "kind": "depth0_check", "source": source,
                        "operation": format!("{operation:?}"), "purpose": purpose,
                        "pool_claim": claim, "pool_size": self.evaluation["pool_size"],
                        "eval_ms": self.evaluation["eval_milliseconds"],
                        "native_result": native_result, "seconds": seconds,
                    });
                    eprintln!("{row}");
                });
            }
        }
    }
}
impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn with_witness_terms<T>(&self, assumptions: &[Z3_ast], run: impl FnOnce(&[Z3_ast]) -> T) -> T {
        let (terms, _) = self.region_query_complete(assumptions, None);
        run(&terms)
    }

    fn install_witness(&mut self, mut model: ModelCopy<'ctx>) {
        self.clear_stashed_model();
        self.stashed_model = Some(model.model);
        self.shadow_witnesses.remember(model.model);
        model.model = std::ptr::null_mut();
        self.knowledge.sat = true;
        self.last_check_sat = true;
        self.asserts_since_check = 0;
    }

    pub(super) fn witness_formula(&self, assumptions: &[Z3_ast]) -> Ast<'ctx> {
        self.with_witness_terms(assumptions, |terms| unsafe {
            owned_ast(self.ctx, Z3_mk_and(self.ctx.z3_ctx, terms.len().try_into().unwrap(), terms.as_ptr()))
        })
    }

    pub(crate) fn witness_pool(&self) -> WitnessPool {
        if !self.allows_witness_search() || program_control::stopping() {
            return WitnessPool::default();
        }
        let mut pool = Vec::new();
        let current = self.stashed_model;
        for model in self.shadow_witnesses.models.iter().copied().filter(|&model| Some(model) != current).chain(current)
        {
            let inputs = self.witness_inputs(model);
            if program_control::stopping() {
                return WitnessPool::default();
            }
            if !inputs.is_empty() && !pool.contains(&inputs) {
                pool.push(inputs);
            }
        }
        WitnessPool((!pool.is_empty()).then(|| pool.into()))
    }

    fn witness_inputs(&self, model: Z3_model) -> WitnessInputs {
        let z3 = self.ctx.z3_ctx;
        let mut inputs = unsafe {
            // 数组可能在模型中带有函数解释。可移交的标量仍可用于重建候选，
            // 接收方在使用之前照常核验全部断言。
            (0..Z3_model_get_num_consts(z3, model))
                .take_while(|_| !program_control::stopping())
                .filter_map(|index| {
                    let decl = Z3_model_get_const_decl(z3, model, index);
                    let name = Z3_get_decl_name(z3, decl);
                    let sym = self.symbol_namer.decode_symbol(self.ctx, name)?;
                    if self.witness_decl(sym) != Some(decl) {
                        return None;
                    }
                    let sort = Z3_get_range(z3, decl);
                    let value = Z3_model_get_const_interp(z3, model, decl);
                    assert!(!value.is_null(), "已枚举的入口见证常量必须有解释");
                    let concrete = match sort_kind_raw(z3, sort) {
                        kind if kind == SortKind::Bool as u32 => match Z3_get_bool_value(z3, value) {
                            Z3_L_TRUE => ConstantValue::Bool(true),
                            Z3_L_FALSE => ConstantValue::Bool(false),
                            _ => return None,
                        },
                        kind if kind == SortKind::BV as u32 && Z3_is_numeral_ast(z3, value) => {
                            let width = Z3_get_bv_sort_size(z3, sort);
                            let mut concrete = 0;
                            if Z3_get_numeral_uint64(z3, value, &mut concrete) {
                                ConstantValue::Bv64(width, concrete)
                            } else {
                                ConstantValue::WideBv(width, CStr::from_ptr(Z3_get_numeral_string(z3, value)).into())
                            }
                        }
                        kind if kind == SortKind::Datatype as u32 => {
                            let Ty::Enum(enum_id) = self.sort_type(sort, false)? else { unreachable!() };
                            let (app, _) = application(z3, value)?;
                            let constructor = Z3_get_app_decl(z3, app);
                            let member =
                                self.enums.enums[&enum_id.to_name()].consts.iter().position(|&c| c == constructor)?;
                            ConstantValue::Enum(EnumMember { enum_id, member })
                        }
                        _ => return None,
                    };
                    Some((sym, concrete))
                })
                .collect::<WitnessInputs>()
        };
        inputs.sort_unstable_by_key(|(sym, _)| sym.as_u32());
        inputs
    }

    pub(crate) fn remember_witness_pool(&mut self, pool: &WitnessPool) {
        self.remember_witness_pools(&[pool]);
    }

    pub(super) fn remember_witness_pools(&mut self, pools: &[&WitnessPool]) {
        if !self.allows_witness_search() {
            return;
        }
        let candidates = pools.iter().filter_map(|pool| pool.0.as_ref()).flat_map(|pool| pool.iter());
        for inputs in candidates.take_while(|_| !program_control::stopping()) {
            self.remember_witness_inputs(inputs);
        }
    }

    fn witness_decl(&self, sym: Sym) -> Option<Z3_func_decl> {
        let binding = self.decls.get(&sym).filter(|binding| !binding.is_deferred())?;
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let (app, kind) = application(z3, binding.current_ast().z3_ast)?;
            if kind != decl_kind::UNINTERPRETED || Z3_get_app_num_args(z3, app) != 0 {
                return None;
            }
            let decl = Z3_get_app_decl(z3, app);
            (self.symbol_namer.decode_symbol(self.ctx, Z3_get_decl_name(z3, decl)) == Some(sym)).then_some(decl)
        }
    }

    pub(super) fn remember_witness_inputs(&mut self, values: &[(Sym, ConstantValue)]) {
        let z3 = self.ctx.z3_ctx;
        unsafe {
            let model = Z3_mk_model(z3);
            Z3_model_inc_ref(z3, model);
            let candidate = ModelCopy { ctx: self.ctx, model };
            for (sym, concrete) in values {
                if program_control::stopping() {
                    return;
                }
                // 投影和改绑可能移除原声明。只为接收方仍可见的同名自由标量试值。
                let Some(decl) = self.witness_decl(*sym) else { continue };
                let sort = Z3_get_range(z3, decl);
                let value = match concrete {
                    ConstantValue::Bool(value) if sort_kind_raw(z3, sort) == SortKind::Bool as u32 => {
                        Ast::mk_bool(self.ctx, *value)
                    }
                    ConstantValue::Bv64(width, value)
                        if sort_kind_raw(z3, sort) == SortKind::BV as u32
                            && Z3_get_bv_sort_size(z3, sort) == *width =>
                    {
                        Ast::mk_bv_u64(self.ctx, *width, *value)
                    }
                    ConstantValue::WideBv(width, value)
                        if sort_kind_raw(z3, sort) == SortKind::BV as u32
                            && Z3_get_bv_sort_size(z3, sort) == *width =>
                    {
                        owned_ast(self.ctx, Z3_mk_numeral(z3, value.as_ptr(), sort))
                    }
                    ConstantValue::Enum(member)
                        if self.enums.enums.get(&member.enum_id.to_name()).is_some_and(|e| e.sort == sort) =>
                    {
                        Ast::mk_enum_member(&self.enums, member.enum_id, member.member)
                    }
                    _ => continue,
                };
                Z3_add_const_interp(z3, candidate.model, decl, value.z3_ast);
            }
            self.shadow_witnesses.remember_imported(candidate.model);
        }
    }

    fn repair_candidates(&self) -> impl Iterator<Item = Z3_model> + '_ {
        let current = self.stashed_model;
        let previous = self.shadow_witnesses.models.iter().rev().copied().filter(move |&model| Some(model) != current);
        current.into_iter().chain(previous).take_while(|_| z3_timeout::check_query().is_ok())
    }

    fn repair_target_witness(&mut self, original: &Ast<'ctx>, target: &Ast<'ctx>) -> bool {
        let model = self
            .repair_candidates()
            .find_map(|source| unsafe { repair_compound(original, source, target.z3_ast, true) });
        if let Some(model) = model {
            self.install_witness(model);
            true
        } else {
            false
        }
    }

    pub(super) fn allows_witness_search(&self) -> bool {
        !self.incremental_checks
            && self.ctx.has_unbounded_rewriting()
            && SMT_CONFIG.get().unwrap().tactic == Tactic::Default
    }

    /// 控制守卫及其否定覆盖原前提。各分片都恒假才能判不可满足。
    pub(super) fn region_exit_witness(
        &mut self,
        control: Sym,
        assumptions: &[Z3_ast],
        info: SourceLoc,
    ) -> Option<SmtResult> {
        if !self.allows_witness_search() {
            return None;
        }
        let original = self.witness_formula(assumptions);
        let control = self.translate_exp(&Exp::Var(control));
        let yes = Ast::mk_bool(self.ctx, true);
        let no = Ast::mk_bool(self.ctx, false);
        // 正侧沿原控制量的析取拆片；负侧保留整个控制量的否定。
        let shards = repair_targets(self.ctx, control.z3_ast, true)
            .into_iter()
            .map(|guard| (guard, true))
            .chain(std::iter::once((control.mk_not(), false)));
        let mut unresolved = false;
        for (guard, positive) in shards {
            if self.repair_target_witness(&original, &guard) {
                return Some(Sat);
            }
            let mut bindings = vec![(control.clone(), if positive { yes.clone() } else { no.clone() })];
            if positive && guard.z3_ast != control.z3_ast {
                bindings.push((guard.clone(), yes.clone()));
            }
            let Some(reduced) = original.substitute_and_simplify(&bindings) else {
                return Some(Error(SmtError::ProgramStopped));
            };
            if reduced.get_bool_value() == Some(false) {
                continue;
            }
            unresolved = true;
            if query::large_default_query(self, &reduced) {
                if let Some(result) = self.short_control_witness(
                    &guard,
                    &reduced,
                    &original,
                    (250, 1_000),
                    ("region_exit", "region_exit"),
                    info,
                ) {
                    return Some(result);
                }
            }
        }
        if unresolved {
            None
        } else {
            self.record_check_result(&Unsat, self.z3_solver);
            Some(Unsat)
        }
    }

    /// 局部修补已有见证，并验证完整的查询前提。
    pub(super) fn repair_boolean_target_witness(
        &mut self,
        target: &Ast<'ctx>,
        original_target: Option<&Ast<'ctx>>,
        assumptions: &[Z3_ast],
    ) -> bool {
        if !self.allows_witness_search()
            || (self.stashed_model.is_none() && self.shadow_witnesses.models.is_empty())
            || z3_timeout::check_query().is_err()
        {
            return false;
        }
        let original =
            if let Some(original_target) = original_target.filter(|original| original.z3_ast != target.z3_ast) {
                let mut complete = assumptions.to_vec();
                complete.push(original_target.z3_ast);
                self.witness_formula(&complete)
            } else {
                self.witness_formula(assumptions)
            };
        if self.repair_target_witness(&original, target) {
            return true;
        }

        let Some(original_target) = original_target else { return false };
        if z3_timeout::check_query().is_err() {
            return false;
        }
        let rotation = rotated_range::RotatedTarget::new(original_target);
        if rotation.is_empty() || z3_timeout::check_query().is_err() {
            return false;
        }
        let model = self.repair_candidates().find_map(|source| unsafe { rotation.repair(&original, source) });
        if let Some(model) = model {
            self.install_witness(model);
            true
        } else {
            false
        }
    }

    /// 标签投影及汇合守卫只提供试值。交付的模型必须满足原始分支极性和完整前提。
    pub(super) fn entry_branch_witness(
        &mut self,
        target: &Ast<'ctx>,
        pending: &[Z3_ast],
        original_condition: Option<&Exp<Sym>>,
        info: SourceLoc,
    ) -> Option<SmtResult> {
        if !self.allows_witness_search() {
            return None;
        }
        let mut join_guard = if original_condition.is_none() { Some(self.entry_join_guard(target)?) } else { None };
        let premises = self.witness_formula(pending);
        if !query::large_default_query(self, &premises) {
            return None;
        }
        let original_target = original_condition.map(|condition| self.translate_exp(condition));
        let original = premises.mk_and(original_target.as_ref().unwrap_or(target));
        let alternatives = repair_targets(self.ctx, target.z3_ast, true);
        if program_control::stopping() {
            return Some(Error(SmtError::ProgramStopped));
        }
        if alternatives.len() > 1 {
            for alternative in &alternatives {
                if program_control::stopping() {
                    return Some(Error(SmtError::ProgramStopped));
                }
                if self.repair_target_witness(&original, alternative) {
                    return Some(Sat);
                }
            }
            // 析取试值未命中后，只有真实汇合守卫可以启动原生二分。
            join_guard = join_guard.or_else(|| original_target.as_ref().and_then(|term| self.entry_join_guard(term)));
            if program_control::stopping() {
                return Some(Error(SmtError::ProgramStopped));
            }
            join_guard.as_ref()?;
        }
        // 已登记的汇合守卫仍可拆为互补的两侧。
        let seeds = join_guard.map_or(alternatives, |guard| vec![guard.clone(), guard.mk_not()]);

        let projected = premises.mk_and(target);
        let yes = Ast::mk_bool(self.ctx, true);
        let no = Ast::mk_bool(self.ctx, false);
        let label = crate::executor::stats::region_progress::query_label();
        let mut excluded = Vec::<(Ast<'ctx>, Ast<'ctx>)>::new();
        let mut remaining = Ast::mk_bool(self.ctx, true);
        for alternative in seeds {
            let guard = remaining.mk_and(&alternative);
            excluded.push((alternative.clone(), yes.clone()));
            let reduced = projected.substitute_and_simplify(&excluded);
            *excluded.last_mut().unwrap() = (alternative.clone(), no.clone());
            remaining = remaining.mk_and(&alternative.mk_not());
            let Some(reduced) = reduced else {
                return Some(Error(SmtError::ProgramStopped));
            };
            if reduced.get_bool_value() == Some(false) {
                continue;
            }
            let inputs = match self.short_control_seed(&guard, &reduced, 250, label, info) {
                Ok(Some(inputs)) => inputs,
                Ok(None) => continue,
                Err(error) => return Some(Error(error)),
            };
            let candidate = guard.mk_and(&reduced);
            let Some(focus) = candidate.substitute_and_simplify(&inputs) else {
                return Some(Error(SmtError::ProgramStopped));
            };
            let (focus, inputs) = if focus.get_bool_value() == Some(false) {
                // 短前提只决定一部分输入。将与完整候选冲突的解释留给补全。
                let Some((focus, inputs)) = compatible_bindings(&candidate, inputs) else {
                    return Some(Error(SmtError::ProgramStopped));
                };
                if inputs.is_empty() {
                    continue;
                }
                (focus, inputs)
            } else {
                (focus, inputs)
            };
            let deadline = Instant::now() + WITNESS_COMPLETION_BUDGET;
            if let Hit(result) = self.check_field_witness(&inputs, &focus, &original, deadline, label, info) {
                return Some(result);
            }
        }
        None
    }

    pub(super) fn install_verified_query_model(
        &mut self,
        query: Z3_solver,
        premises: &Ast<'ctx>,
    ) -> Result<bool, SmtError> {
        let Some(model) = self.verified_query_model(query, premises)? else { return Ok(false) };
        self.install_witness(model);
        Ok(true)
    }

    fn verified_query_model(
        &self,
        query: Z3_solver,
        premises: &Ast<'ctx>,
    ) -> Result<Option<ModelCopy<'ctx>>, SmtError> {
        unsafe {
            let Some(model) = copy_query_model(self.ctx, query) else { return Ok(None) };
            let verified = verify_or_complete_array_reads(self.ctx, model, premises.z3_ast);
            if program_control::stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if let Some(error) = z3_timeout::verification_error() {
                return Err(error);
            }
            Ok(verified)
        }
    }

    fn verify_witness_before_deadline(
        &mut self,
        query: Z3_solver,
        original: &Ast<'ctx>,
        deadline: Instant,
    ) -> WitnessOutcome {
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        match self.verified_query_model(query, original) {
            Err(error) => Hit(Error(error)),
            Ok(_) if witness_time_left(deadline).is_zero() => Expired,
            Ok(None) => Missed,
            Ok(Some(model)) => {
                self.install_witness(model);
                Hit(Sat)
            }
        }
    }

    fn check_field_witness(
        &mut self,
        bindings: &[(Ast<'ctx>, Ast<'ctx>)],
        reduced: &Ast<'ctx>,
        original: &Ast<'ctx>,
        deadline: Instant,
        purpose: &'static str,
        info: SourceLoc,
    ) -> WitnessOutcome {
        if program_control::stopping() {
            return Hit(Error(SmtError::ProgramStopped));
        }
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        if reduced.get_bool_value() == Some(false) {
            return Missed;
        }
        let fixed: Vec<_> = bindings.iter().map(|(word, value)| word.mk_eq(value)).collect();
        let mut roots: Vec<_> = fixed.iter().map(|term| term.z3_ast).collect();
        roots.push(reduced.z3_ast);
        let query = match self.query_from_assertions(&roots) {
            Ok(query) => query,
            Err(error) => return Hit(Error(error)),
        };
        match self.check_witness_query(&query, deadline, purpose, info) {
            Hit(Sat) => self.verify_witness_before_deadline(query.z3_solver, original, deadline),
            outcome => outcome,
        }
    }

    fn check_witness_query(
        &self,
        query: &query::QuerySolver<'ctx>,
        deadline: Instant,
        purpose: &'static str,
        info: SourceLoc,
    ) -> WitnessOutcome {
        if program_control::stopping() {
            return Hit(Error(SmtError::ProgramStopped));
        }
        let remaining = witness_time_left(deadline).as_millis();
        // Z3 的毫秒参数取零表示无限制，剩余不足一毫秒时结束试证。
        if remaining == 0 {
            return Expired;
        }
        query.set_timeout_ms(remaining.try_into().expect("见证预算超出 Z3 毫秒参数范围"));
        let _scope = crate::executor::stats::region_progress::QueryScope::enter(purpose);
        let result = query.check_probe(SmtOperation::CheckSatAssuming, info, &[]);
        if program_control::stopping() {
            return Hit(Error(SmtError::ProgramStopped));
        }
        let result = match result {
            Ok(result) => result,
            Err(error) => return Hit(Error(error)),
        };
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        match result {
            Z3_L_TRUE => Hit(Sat),
            Z3_L_UNDEF if z3_reason_unknown(self.ctx, query.z3_solver) == "timeout" => Expired,
            _ => Missed,
        }
    }

    fn small_witness_premises(&self, reduced: &Ast<'ctx>) -> Result<Vec<Z3_ast>, SmtError> {
        if !reduced.rewrite_kind(decl_kind::AND) {
            return Ok(Vec::new());
        }
        let mut pending = reduced.rewrite_args();
        let mut small = Vec::new();
        let mut omitted = false;
        while let Some(term) = pending.pop() {
            if crate::executor::program_control::stopping() {
                return Err(SmtError::ProgramStopped);
            }
            if term.rewrite_kind(decl_kind::AND) {
                pending.extend(term.rewrite_args());
            } else if unsafe { self.bounded_ast_nodes(vec![term.z3_ast], 17).1 } {
                omitted = true;
            } else {
                small.push(term.z3_ast);
            }
        }
        if !omitted {
            small.clear();
        }
        Ok(small)
    }

    /// 用片守卫和短合取项给长出口公式选取输入。只有在完整到达前提上验真才交付模型。
    pub(super) fn loop_slice_premise_witness(
        &mut self,
        guard: &Ast<'ctx>,
        reduced: &Ast<'ctx>,
        reached: &Ast<'ctx>,
        info: SourceLoc,
    ) -> Option<SmtResult> {
        if !self.allows_witness_search() {
            return None;
        }
        self.short_control_witness(
            guard,
            reduced,
            reached,
            (4_000, 4_000),
            ("loop_exit_witness_seed", "loop_exit_witness_completion"),
            info,
        )
    }

    fn short_control_witness(
        &mut self,
        guard: &Ast<'ctx>,
        reduced: &Ast<'ctx>,
        reached: &Ast<'ctx>,
        (seed_timeout_ms, completion_timeout_ms): (u32, u32),
        (seed_purpose, completion_purpose): (&'static str, &'static str),
        info: SourceLoc,
    ) -> Option<SmtResult> {
        let inputs = match self.short_control_seed(guard, reduced, seed_timeout_ms, seed_purpose, info) {
            Ok(inputs) => inputs?,
            Err(error) => return Some(Error(error)),
        };
        let Some(focus) = guard.mk_and(reduced).substitute_and_simplify(&inputs) else {
            return Some(Error(SmtError::ProgramStopped));
        };
        let deadline = Instant::now() + Duration::from_millis(completion_timeout_ms.into());
        match self.check_field_witness(&inputs, &focus, reached, deadline, completion_purpose, info) {
            Hit(result) => Some(result),
            Missed | Expired => None,
        }
    }

    fn short_control_seed(
        &self,
        guard: &Ast<'ctx>,
        reduced: &Ast<'ctx>,
        timeout_ms: u32,
        purpose: &'static str,
        info: SourceLoc,
    ) -> Result<Option<Vec<(Ast<'ctx>, Ast<'ctx>)>>, SmtError> {
        let mut small = self.small_witness_premises(reduced)?;
        if small.is_empty() {
            return Ok(None);
        }
        // 遍历合取用栈，反转后先提交守卫，再按原顺序提交这些前提。
        small.push(guard.z3_ast);
        small.reverse();
        let isolated = Context::new(Config::new());
        let source = self.ctx.z3_ctx;
        let z3 = isolated.z3_ctx;
        let query = unsafe {
            let mut translated = Vec::with_capacity(small.len());
            for &term in &small {
                if program_control::stopping() {
                    return Err(SmtError::ProgramStopped);
                }
                translated.push(owned_ast(&isolated, Z3_translate(source, term, z3)));
            }
            let assertions: Vec<_> = translated.iter().map(|term| term.z3_ast).collect();
            self.query_from_assertions_in(&isolated, &assertions).ok_or_else(z3_timeout::interrupted_build_error)?
        };
        query.set_timeout_ms(timeout_ms);
        let result = {
            let _scope = crate::executor::stats::region_progress::QueryScope::enter(purpose);
            query.check_probe(SmtOperation::CheckSatAssuming, info, &[])
        };
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        if result? != Z3_L_TRUE {
            return Ok(None);
        }
        let mut inputs = Vec::new();
        unsafe {
            let model = query_model(&isolated, query.z3_solver);
            if Z3_model_get_num_funcs(z3, model.model) > 0 {
                return Ok(None);
            }
            let mut seen = HashSet::new();
            while let Some(node) = small.pop() {
                if program_control::stopping() {
                    return Err(SmtError::ProgramStopped);
                }
                if !seen.insert(node) {
                    continue;
                }
                let Some((app, kind)) = application(source, node) else { continue };
                let args = Z3_get_app_num_args(source, app);
                if args != 0 || kind != decl_kind::UNINTERPRETED {
                    small.extend((0..args).map(|i| Z3_get_app_arg(source, app, i)));
                    continue;
                }

                // 用原公式中的常量反查译后的声明，保留符号身份和改绑前的引用。
                let local = owned_ast(&isolated, Z3_translate(source, node, z3));
                let decl = Z3_get_app_decl(z3, Z3_to_app(z3, local.z3_ast));
                let value = Z3_model_get_const_interp(z3, model.model, decl);
                if value.is_null() {
                    continue;
                }
                let sort = Z3_get_sort(source, node);
                let value = match sort_kind_raw(source, sort) {
                    kind if kind == SortKind::Bool as u32 || kind == SortKind::BV as u32 => {
                        owned_ast(self.ctx, Z3_translate(z3, value, source))
                    }
                    kind if kind == SortKind::Datatype as u32 => {
                        let constructors = 0..Z3_get_datatype_sort_num_constructors(source, sort);
                        if constructors.clone().any(|index| {
                            Z3_get_arity(source, Z3_get_datatype_sort_constructor(source, sort, index)) != 0
                        }) {
                            return Ok(None);
                        }
                        let local_sort = Z3_get_range(z3, decl);
                        let local_constructor = Z3_get_app_decl(z3, Z3_to_app(z3, value));
                        let index = constructors
                            .into_iter()
                            .find(|&index| Z3_get_datatype_sort_constructor(z3, local_sort, index) == local_constructor)
                            .expect("无字段枚举的解释必须是该类型的构造子");
                        let constructor = Z3_get_datatype_sort_constructor(source, sort, index);
                        owned_ast(self.ctx, Z3_mk_app(source, constructor, 0, std::ptr::null()))
                    }
                    _ => return Ok(None),
                };
                inputs.push((owned_ast(self.ctx, node), value));
            }
        }
        if program_control::stopping() {
            return Err(SmtError::ProgramStopped);
        }
        Ok((!inputs.is_empty()).then_some(inputs))
    }

    /// 小前提的模型只提供试值，完整字段约束和原始前提仍在交付前逐项核实。
    fn small_premise_field_witness(
        &mut self,
        fields: &[(Ast<'ctx>, Ast<'ctx>)],
        reduced: &Ast<'ctx>,
        original: &Ast<'ctx>,
        deadline: Instant,
        info: SourceLoc,
    ) -> WitnessOutcome {
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        let small = match self.small_witness_premises(reduced) {
            Ok(small) => small,
            Err(error) => return Hit(Error(error)),
        };
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        if small.is_empty() {
            return Missed;
        }
        let mut pending = vec![reduced.clone()];
        let mut seen = HashSet::new();
        let divisor = loop {
            if program_control::stopping() {
                return Hit(Error(SmtError::ProgramStopped));
            }
            if witness_time_left(deadline).is_zero() {
                return Expired;
            }
            let Some(term) = pending.pop() else { return Missed };
            if !seen.insert(term.z3_ast) {
                continue;
            }
            if seen.len() > 8192 {
                return Missed;
            }
            if let Some((_, divisor)) = term.divisibility_operands() {
                if !unsafe { Z3_is_numeral_ast(self.ctx.z3_ctx, divisor.z3_ast) } {
                    break divisor;
                }
            }
            if term.rewrite_decl_kind().is_some() {
                pending.extend(term.rewrite_args());
            }
        };
        let query = match self.query_from_assertions(&small) {
            Ok(query) => query,
            Err(error) => return Hit(Error(error)),
        };
        match self.check_witness_query(&query, deadline, "divisor_witness_small_premises", info) {
            Hit(Sat) => (),
            outcome => return outcome,
        }
        // 小前提的同一求解模型满足原式时，直接交付。
        match self.verify_witness_before_deadline(query.z3_solver, original, deadline) {
            Missed => (),
            outcome => return outcome,
        }
        let z3 = self.ctx.z3_ctx;
        let value = unsafe {
            if witness_time_left(deadline).is_zero() {
                return Expired;
            }
            let Some(model) = copy_query_model(self.ctx, query.z3_solver) else { return Expired };
            let mode = z3_timeout::ModelEvalMode::Verify { completion: true };
            match z3_timeout::verify_model_eval(z3, model.model, divisor.z3_ast, mode) {
                Err(error) => return Hit(Error(error)),
                Ok(_) if witness_time_left(deadline).is_zero() => return Expired,
                Ok(Some(value)) if Z3_is_numeral_ast(z3, value) => owned_ast(self.ctx, value),
                Ok(_) => return Missed,
            }
        };
        drop(query);
        let extra = [(divisor, value)];
        let focus = match simplify_witness_formula(reduced, &extra, deadline) {
            Ok(focus) => focus,
            Err(outcome) => return outcome,
        };
        let mut bindings = fields.to_vec();
        bindings.extend(extra);
        self.check_field_witness(&bindings, &focus, original, deadline, "divisor_witness_completion", info)
    }

    /// 以重复字段的一组试值构造子问题。只有完整前提与目标都验真的模型可以交付。
    pub(super) fn repeated_field_witness(
        &mut self,
        goal: Option<&Ast<'ctx>>,
        assumptions: &[Z3_ast],
        started: Instant,
        info: SourceLoc,
    ) -> WitnessOutcome {
        if program_control::stopping() {
            return Hit(Error(SmtError::ProgramStopped));
        }
        // 同一查询从调用方开始计时。种子、补全和字段试值共用剩余时间。
        let mut deadline = started + WITNESS_COMPLETION_BUDGET;
        if let Some(proof) = z3_timeout::optional_bool_deadline() {
            deadline = deadline.min(proof.until);
        }
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        if !self.allows_witness_search() {
            return Missed;
        }
        let Some(prefix) = &self.finite_prefix else { return Missed };
        let inputs = prefix.repeated_field_inputs();
        if witness_time_left(deadline).is_zero() {
            return Expired;
        }
        if inputs.is_empty() {
            return Missed;
        }
        let bindings: Vec<_> = inputs
            .into_iter()
            .map(|sym| {
                let word = self.translate_exp(&Exp::Var(sym));
                let zero = Ast::mk_bv_u64(self.ctx, word.bv_width().expect("切片输入必须是位向量"), 0);
                (word, zero)
            })
            .collect();
        let (original, purpose) = if let Some(goal) = goal {
            if witness_time_left(deadline).is_zero() {
                return Expired;
            }
            let Some(reduced_goal) = goal.substitute_bindings(&bindings) else {
                return Hit(Error(SmtError::ProgramStopped));
            };
            if witness_time_left(deadline).is_zero() {
                return Expired;
            }
            if goal.z3_ast == reduced_goal.z3_ast || reduced_goal.get_bool_value() == Some(false) {
                return Missed;
            }
            (self.witness_formula(assumptions), "repeated_field_zero_witness")
        } else {
            // 普通路径没有额外目标。只有存在大型前提时才尝试整组取零，
            // 由与分支查询相同的模型核验确认整条路径的可满足性。
            let original = self.witness_formula(assumptions);
            let large = original.rewrite_args().iter().any(|term| query::large_default_query(self, term));
            if witness_time_left(deadline).is_zero() {
                return Expired;
            }
            if !large {
                return Missed;
            }
            (original, "complete_path_field_witness")
        };
        let reduced = match simplify_witness_formula(&original, &bindings, deadline) {
            Ok(reduced) => reduced,
            Err(outcome) => return outcome,
        };
        if reduced.get_bool_value() == Some(false) {
            return Missed;
        }
        match self.small_premise_field_witness(&bindings, &reduced, &original, deadline, info) {
            Missed => self.check_field_witness(&bindings, &reduced, &original, deadline, purpose, info),
            outcome => outcome,
        }
    }

    pub(super) fn depth0_probe(
        &self,
        assumptions: &[Z3_ast],
        source: SourceLoc,
        operation: SmtOperation,
    ) -> Option<Token> {
        if self.transaction_depth() != 0 || !z3_timeout::probe_query_active() {
            return None;
        }
        // 用主求解器的断言及完整假设，以与实际快速检查相同的顺序求值。
        let evaluation = self.with_witness_terms(assumptions, |terms| self.shadow_witnesses.evaluate(terms));
        let purpose = crate::executor::stats::region_progress::query_label();
        Some(Token { probe: Probe::Depth0 { source, operation, purpose }, evaluation, started: Instant::now() })
    }

    /// 不使用旧模型的有效标记：每次重新核验真实断言及全部缓冲条件。
    pub(super) fn witness_fast_sat(
        &mut self,
        assumptions: &[Z3_ast],
        entry_branch: bool,
        source: SourceLoc,
        operation: SmtOperation,
    ) -> bool {
        let depth0 = self.transaction_depth() == 0;
        if self.shadow_witnesses.models.is_empty()
            || (!depth0 && !entry_branch && !fast_enabled() && !self.allows_witness_search())
            || z3_timeout::check_query().is_err()
        {
            return false;
        }
        let metadata = crate::executor::stats::region_progress::query_metadata();
        let (evaluation, model) =
            self.with_witness_terms(assumptions, |terms| self.shadow_witnesses.prove(terms, entry_branch));
        let Some((original, model)) = model else {
            return false;
        };
        if unsafe { evaluate_bool(self.ctx, model.model, original.z3_ast, true) } != Some(true)
            || z3_timeout::check_query().is_err()
        {
            return false;
        }
        self.install_witness(model);
        if let Some(metadata) = metadata {
            eprintln!("{}", serde_json::json!({"kind":"region_witness_fast","query":metadata,"evaluation":evaluation}));
        }
        if depth0 && z3_timeout::probe_query_active() {
            crate::log::with_path_account(|| {
                let row = serde_json::json!({
                    "kind": "depth0_witness_fast", "source": source,
                    "operation": format!("{operation:?}"),
                    "purpose": crate::executor::stats::region_progress::query_label(),
                    "entry_branch": entry_branch,
                    "evaluation": evaluation,
                });
                eprintln!("{row}");
            });
        }
        true
    }
    pub(super) fn shadow_probe(&self, assumptions: &[Z3_ast]) -> Option<Token> {
        if !shadow_enabled() && !local_shadow_enabled() {
            return None;
        }
        let metadata = crate::executor::stats::region_progress::query_metadata()?;
        self.with_witness_terms(assumptions, |terms| {
            let evaluation = self.shadow_witnesses.evaluate(terms);
            let local_completion =
                local_shadow_enabled().then(|| self.shadow_witnesses.local_completion(terms, 10, self.stashed_model).0);
            Some(Token { probe: Probe::Region { metadata, local_completion }, evaluation, started: Instant::now() })
        })
    }
}

pub(super) unsafe fn owned_ast(ctx: &Context, ast: Z3_ast) -> Ast<'_> {
    Z3_inc_ref(ctx.z3_ctx, ast);
    Ast { ctx, z3_ast: ast }
}

unsafe fn model_bindings(ctx: &Context, model: Z3_model) -> Vec<(Ast<'_>, Ast<'_>)> {
    let z3 = ctx.z3_ctx;
    (0..Z3_model_get_num_consts(z3, model))
        .map(|i| {
            let decl = Z3_model_get_const_decl(z3, model, i);
            let input = owned_ast(ctx, Z3_mk_app(z3, decl, 0, std::ptr::null()));
            let interpretation = Z3_model_get_const_interp(z3, model, decl);
            assert!(!interpretation.is_null(), "已枚举的模型常量必须有解释");
            (input, owned_ast(ctx, interpretation))
        })
        .collect()
}

fn compatible_bindings<'ctx>(
    target: &Ast<'ctx>,
    mut inputs: Vec<(Ast<'ctx>, Ast<'ctx>)>,
) -> Option<(Ast<'ctx>, Vec<(Ast<'ctx>, Ast<'ctx>)>)> {
    inputs.sort_by_key(|(input, _)| unsafe { Z3_get_ast_id(target.ctx.z3_ctx, input.z3_ast) });
    let mut residual = target.clone();
    let mut kept = Vec::new();
    let mut batches = vec![inputs.as_slice()];
    while let Some(batch) = batches.pop() {
        if batch.is_empty() {
            continue;
        }
        let candidate = residual.substitute_and_simplify(batch)?;
        if candidate.get_bool_value() == Some(false) {
            if batch.len() > 1 {
                let (first, second) = batch.split_at(batch.len() / 2);
                batches.extend([second, first]);
            }
        } else {
            kept.extend_from_slice(batch);
            residual = candidate;
        }
    }
    Some((residual, kept))
}

fn repair_targets(ctx: &Context, target: Z3_ast, try_disjuncts: bool) -> Vec<Ast<'_>> {
    let target = unsafe { owned_ast(ctx, target) };
    if !try_disjuncts {
        return vec![target];
    }
    let mut targets = Vec::new();
    let mut pending = vec![(target, true)];
    let mut seen = ahash::AHashSet::new();
    while let Some((term, positive)) = pending.pop() {
        if z3_timeout::check_query().is_err() {
            return Vec::new();
        }
        if !seen.insert((term.z3_ast, positive)) {
            continue;
        }
        if term.rewrite_kind(decl_kind::NOT) {
            pending.push((term.rewrite_args().pop().unwrap(), !positive));
        } else if term.rewrite_kind(if positive { decl_kind::OR } else { decl_kind::AND }) {
            pending.extend(term.rewrite_args().into_iter().rev().map(|operand| (operand, positive)));
        } else {
            targets.push(if positive { term } else { term.mk_not() });
        }
    }
    targets
}

struct BitfieldValue<'ctx> {
    decl: Z3_func_decl,
    lo: u32,
    hi: u32,
    value: Ast<'ctx>,
}

impl<'ctx> BitfieldValue<'ctx> {
    unsafe fn from_equality(ctx: &'ctx Context, app: Z3_app) -> Option<Self> {
        let (field, literal, _) = arithmetic::bitvector_constant_operand(ctx.z3_ctx, app)?;
        let (decl, lo, hi) = bitfield(ctx, field)?;
        Some(Self { decl, lo, hi, value: owned_ast(ctx, literal) })
    }

    unsafe fn from_target(target: &Ast<'ctx>) -> Option<Self> {
        let ctx = target.ctx;
        let z3 = ctx.z3_ctx;
        let (app, kind) = application(z3, target.z3_ast)?;
        if kind == decl_kind::EQ {
            return Self::from_equality(ctx, app);
        }
        if kind != decl_kind::NOT {
            return None;
        }
        let (app, kind) = application(z3, Z3_get_app_arg(z3, app, 0))?;
        if kind != decl_kind::EQ {
            return None;
        }
        let mut field = Self::from_equality(ctx, app)?;
        if field.hi != field.lo {
            return None;
        }
        field.value = field.value.mk_bvnot();
        Some(field)
    }

    fn overlap(&self, other: &Self) -> Option<(u32, u32)> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (self.decl == other.decl && lo <= hi).then_some((lo, hi))
    }

    /// 只在锁定位足以反证该支路时跳过，未锁定位仍可试值。
    unsafe fn conflicts(&self, model: Z3_model, term: Z3_ast, positive: bool) -> bool {
        enum Step {
            Visit(Z3_ast, bool),
            Cache(Z3_ast, bool),
            Arguments { app: Z3_app, index: u32, positive: bool, require_all: bool },
            Arm { value: Z3_ast, positive: bool },
            OtherArm { guard: Z3_ast, no: Z3_ast, positive: bool },
        }
        use Step::*;
        let ctx = self.value.ctx;
        let z3 = ctx.z3_ctx;
        let mut pending = Vec::<Step>::new();
        pending.push(Visit(term, positive));
        let mut memo = ahash::AHashMap::new();
        let mut conflict = false;
        while let Some(step) = pending.pop() {
            if z3_timeout::check_query().is_err() {
                return false;
            }
            match step {
                Visit(term, positive) => {
                    if let Some(&known) = memo.get(&(term, positive)) {
                        conflict = known;
                        continue;
                    }
                    let Some((app, kind)) = application(z3, term) else {
                        conflict = false;
                        continue;
                    };
                    let arg = |index| Z3_get_app_arg(z3, app, index);
                    pending.push(Cache(term, positive));
                    match kind {
                        decl_kind::NOT => pending.push(Visit(arg(0), !positive)),
                        decl_kind::AND | decl_kind::OR => {
                            let require_all = positive == (kind == decl_kind::AND);
                            conflict = !require_all;
                            pending.push(Arguments { app, index: 0, positive, require_all });
                        }
                        decl_kind::ITE => {
                            pending.push(OtherArm { guard: arg(0), no: arg(2), positive });
                            pending.push(Arm { value: arg(1), positive });
                            pending.push(Visit(arg(0), true));
                        }
                        decl_kind::EQ => {
                            conflict = Self::from_equality(ctx, app).is_some_and(|other| {
                                let Some((lo, hi)) = self.overlap(&other) else { return false };
                                if !positive && (lo != other.lo || hi != other.hi) {
                                    return false;
                                }
                                let fixed = self.value.extract(hi - self.lo, lo - self.lo);
                                let required = other.value.extract(hi - other.lo, lo - other.lo);
                                evaluate_bool(ctx, model, fixed.mk_eq(&required).z3_ast, false) == Some(!positive)
                            });
                        }
                        _ => conflict = false,
                    }
                }
                Cache(term, positive) => {
                    memo.insert((term, positive), conflict);
                }
                Arguments { app, index, positive, require_all } => {
                    if conflict != require_all && index < Z3_get_app_num_args(z3, app) {
                        pending.push(Arguments { app, index: index + 1, positive, require_all });
                        pending.push(Visit(Z3_get_app_arg(z3, app, index), positive));
                    }
                }
                Arm { value, positive } => {
                    if !conflict {
                        pending.push(Visit(value, positive));
                    }
                }
                OtherArm { guard, no, positive } => {
                    if conflict {
                        pending.push(Arm { value: no, positive });
                        pending.push(Visit(guard, false));
                    }
                }
            }
        }
        conflict
    }
}

unsafe fn first_violated_premise(
    root: &Ast<'_>,
    model: Z3_model,
    premises: &std::cell::OnceCell<Vec<Z3_ast>>,
) -> Option<Z3_ast> {
    if premises.get().is_none() {
        let terms = query::flatten_connective(root.ctx.z3_ctx, &[root.z3_ast], decl_kind::AND)?;
        premises.set(terms).expect("查询前提只能展开一次");
    }
    let premises = premises.get().unwrap();
    for &premise in premises.iter().rev() {
        z3_timeout::check_query().ok()?;
        if evaluate_bool(root.ctx, model, premise, false) == Some(false) {
            return Some(premise);
        }
    }
    None
}

unsafe fn repairable_premise(
    root: &Ast<'_>,
    model: Z3_model,
    premises: &std::cell::OnceCell<Vec<Z3_ast>>,
) -> Option<Z3_ast> {
    if let Some(violated) = first_violated_premise(root, model, premises) {
        return Some(violated);
    }
    // 留存模型可能早于当前前提中的自由布尔常量。优先补齐右式已可求值的定义，
    // 由后续重扫处理依赖这些常量的定义。
    let ctx = root.ctx;
    let z3 = ctx.z3_ctx;
    for &premise in premises.get()?.iter().rev() {
        z3_timeout::check_query().ok()?;
        let Some((app, kind)) = application(z3, premise) else { continue };
        if kind != decl_kind::EQ {
            continue;
        }
        let a = Z3_get_app_arg(z3, app, 0);
        let b = Z3_get_app_arg(z3, app, 1);
        if Z3_get_sort_kind(z3, Z3_get_sort(z3, a)) != SortKind::Bool {
            continue;
        }
        for (symbol, expr) in [(a, b), (b, a)] {
            if let Some((constant, kind)) = application(z3, symbol) {
                if kind == decl_kind::UNINTERPRETED
                    && Z3_get_app_num_args(z3, constant) == 0
                    && !Z3_model_has_interp(z3, model, Z3_get_app_decl(z3, constant))
                    && evaluate_bool(ctx, model, expr, false).is_some()
                {
                    return Some(premise);
                }
            }
        }
    }
    None
}

/// 只有一端为自由常量时才有明确的试值方向。
unsafe fn scalar_definition(ctx: &Context, term: Z3_ast) -> Option<(Z3_func_decl, Z3_ast)> {
    let z3 = ctx.z3_ctx;
    let (app, kind) = application(z3, term)?;
    if kind != decl_kind::EQ {
        return None;
    }
    let left = Z3_get_app_arg(z3, app, 0);
    if !matches!(Z3_get_sort_kind(z3, Z3_get_sort(z3, left)), SortKind::Bool | SortKind::BV) {
        return None;
    }
    let right = Z3_get_app_arg(z3, app, 1);
    let free_decl = |term| {
        let (app, kind) = application(z3, term)?;
        (kind == decl_kind::UNINTERPRETED && Z3_get_app_num_args(z3, app) == 0).then(|| Z3_get_app_decl(z3, app))
    };
    match (free_decl(left), free_decl(right)) {
        (Some(decl), None) => Some((decl, right)),
        (None, Some(decl)) => Some((decl, left)),
        _ => None,
    }
}

unsafe fn boolean_definition(ctx: &Context, term: Z3_ast) -> Option<(Z3_func_decl, Z3_ast)> {
    scalar_definition(ctx, term)
        .filter(|&(_, expr)| sort_kind_raw(ctx.z3_ctx, Z3_get_sort(ctx.z3_ctx, expr)) == SortKind::Bool as u32)
}

/// 传播布尔定义至不动点，使长依赖链共享一份候选模型并记录已改写的定义项。
unsafe fn repair_boolean_definitions<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    premises: impl IntoIterator<Item = Z3_ast>,
) -> Option<(ModelCopy<'ctx>, Vec<Z3_ast>)> {
    let z3 = ctx.z3_ctx;
    let mut definitions = Vec::new();
    for term in premises {
        z3_timeout::check_query().ok()?;
        if let Some((decl, expr)) = boolean_definition(ctx, term) {
            definitions.push((term, decl, expr));
        }
    }
    let mut candidate: Option<ModelCopy<'ctx>> = None;
    let mut changed_terms = Vec::new();
    let yes = Ast::mk_bool(ctx, true);
    let no = Ast::mk_bool(ctx, false);
    // 无环定义每轮至少稳定一层依赖，定义数足以覆盖最长链。
    // 下一轮核对是否已达不动点，也避免在循环定义间反复改值。
    for _ in 0..=definitions.len() {
        let mut changed = false;
        for &(term, decl, expr) in &definitions {
            z3_timeout::check_query().ok()?;
            let model = candidate.as_ref().map_or(source, |trial| trial.model);
            let Some(value) = evaluate_bool(ctx, model, expr, false) else { continue };
            let concrete = if value { &yes } else { &no };
            if Z3_model_get_const_interp(z3, model, decl) != concrete.z3_ast {
                if candidate.is_none() {
                    candidate = Some(copy_witness_model(ctx, source)?);
                }
                let trial = candidate.as_ref().unwrap();
                Z3_add_const_interp(z3, trial.model, decl, concrete.z3_ast);
                if !changed_terms.contains(&term) {
                    changed_terms.push(term);
                }
                changed = true;
            }
        }
        if !changed {
            return candidate.map(|trial| (trial, changed_terms));
        }
    }
    None
}

/// 保留已试出的目标位，只翻转首个违例前提中相交排斥位段的剩余位。
unsafe fn try_joint_bitfield<'ctx>(
    ctx: &'ctx Context,
    premise: Z3_ast,
    model: Z3_model,
    locked: &BitfieldValue<'ctx>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    if *budget == 0 || z3_timeout::check_query().is_err() {
        return None;
    }
    let z3 = ctx.z3_ctx;
    let width = Z3_get_bv_sort_size(z3, Z3_get_range(z3, locked.decl));
    if width > 128 {
        return None;
    }
    let mut pending = vec![(premise, true)];
    let mut seen = ahash::AHashSet::new();
    while let Some((term, positive)) = pending.pop() {
        if *budget == 0 || z3_timeout::check_query().is_err() {
            return None;
        }
        if !seen.insert((term, positive)) {
            continue;
        }
        let Some((app, kind)) = application(z3, term) else { continue };
        let arg = |index| Z3_get_app_arg(z3, app, index);
        let mut push_arg = |index, side| {
            z3_timeout::check_query().ok()?;
            pending.push((arg(index), side));
            Some(())
        };
        if kind == decl_kind::NOT {
            push_arg(0, !positive)?;
        } else if kind == decl_kind::AND || kind == decl_kind::OR {
            for index in (0..Z3_get_app_num_args(z3, app)).rev() {
                push_arg(index, positive)?;
            }
        } else if kind == decl_kind::ITE {
            if let Some(side) = evaluate_bool(ctx, model, arg(0), false) {
                push_arg(if side { 1 } else { 2 }, positive)?;
            }
        } else if !positive && kind == decl_kind::EQ {
            let Some(forbidden) = BitfieldValue::from_equality(ctx, app) else { continue };
            let Some((lo, hi)) = locked.overlap(&forbidden) else { continue };
            let extra = (lo - forbidden.lo) + (forbidden.hi - hi);
            if !(1..=2).contains(&extra) || evaluate_bool(ctx, model, term, false) != Some(true) {
                continue;
            }
            let value = Z3_model_get_const_interp(z3, model, locked.decl);
            assert!(!value.is_null(), "已核验的目标位段必须有模型解释");
            let value = owned_ast(ctx, value);
            let one = Ast::mk_bv_u64(ctx, width, 1);
            let mut masks = (forbidden.lo..lo)
                .chain(hi + 1..=forbidden.hi)
                .map(|bit| one.mk_bvshl(&Ast::mk_bv_u64(ctx, width, bit.into())));
            let first = masks.next().unwrap();
            let flips = if let Some(second) = masks.next() {
                [Some(first.clone()), Some(second.clone()), Some(first.mk_bvor(&second))]
            } else {
                [Some(first), None, None]
            };
            for flip in flips.into_iter().flatten() {
                z3_timeout::check_query().ok()?;
                *budget = budget.checked_sub(1)?;
                let candidate = value.mk_bvxor(&flip);
                let candidate = concretize_bv(ctx, model, candidate.z3_ast)?;
                let copy = copy_witness_model(ctx, model)?;
                Z3_add_const_interp(z3, copy.model, locked.decl, candidate.z3_ast);
                if let Some(copy) = verify_or_complete_array_reads(ctx, copy, premise) {
                    if let Some(found) = accept(copy) {
                        return Some(found);
                    }
                }
            }
        }
    }
    None
}

/// 沿布尔结构组合叶节点试值。每次改动只作用于模型副本，最终核验完整前提。
unsafe fn repair_compound<'ctx>(
    root: &Ast<'ctx>,
    source: Z3_model,
    target: Z3_ast,
    repair_premises: bool,
) -> Option<ModelCopy<'ctx>> {
    let ctx = root.ctx;
    let locked = BitfieldValue::from_target(&owned_ast(ctx, target));
    let mut budget = 48;
    let mut rejected = None;
    let premises = std::cell::OnceCell::new();
    let mut verify = |copy: ModelCopy<'ctx>, budget: &mut usize| {
        if let Some(verified) = verify_array_reads(ctx, copy.model, root.z3_ast) {
            return Some(verified);
        }
        if (repair_premises || locked.is_some())
            && rejected.is_none()
            && evaluate_bool(ctx, copy.model, target, false) == Some(true)
        {
            let premise = first_violated_premise(root, copy.model, &premises);
            if premise.is_none_or(|term| scalar_definition(ctx, term).is_some()) {
                if let Some(verified) = fast_eval::recompute_witness(root, copy.model, premises.get()?) {
                    return Some(verified);
                }
            }
            if let Some(verified) =
                premise.and_then(|premise| repair_array_read_premises(ctx, copy.model, root.z3_ast, premise))
            {
                return Some(verified);
            }
            if let Some((locked, premise)) = locked.as_ref().zip(premise) {
                if let Some(result) = try_joint_bitfield(ctx, premise, copy.model, locked, budget, |trial| {
                    if let Some(verified) = verify_array_reads(ctx, trial.model, root.z3_ast) {
                        return Some(verified);
                    }
                    if repair_premises && rejected.is_none() {
                        rejected = Some((trial, Some(premise), None));
                    }
                    None
                }) {
                    return Some(result);
                }
            }
            if repair_premises && rejected.is_none() {
                rejected = Some((copy, None, premise));
            }
        }
        None
    };

    z3_timeout::check_query().ok()?;
    // 池中的求解模型可能满足目标，却仍带有较旧的前提。只在副本上补全。
    let result = if repair_premises && evaluate_bool(ctx, source, target, false) != Some(false) {
        z3_timeout::check_query().ok()?;
        let copy = copy_witness_model(ctx, source)?;
        if let Some(copy) = verify_or_complete_array_reads(ctx, copy, target) {
            verify(copy, &mut budget)
        } else {
            search(ctx, source, vec![(target, true)], None, &mut budget, &mut verify)
        }
    } else {
        search(ctx, source, vec![(target, true)], None, &mut budget, &mut verify)
    };
    if let Some(model) = result {
        return (evaluate_bool(ctx, model.model, root.z3_ast, true) == Some(true)).then_some(model);
    }

    // 先试完只改目标的候选，再在保留目标的前提下修补失败的断言。
    let (mut copy, jointly_repaired, mut violated) = rejected?;
    const PREMISE_BUDGET: usize = 16;
    let mut budget = PREMISE_BUDGET;
    let single_bit = locked.as_ref().is_some_and(|field| field.lo == field.hi);
    let mut repaired_premises: Vec<_> = jointly_repaired.into_iter().collect();
    let mut repaired_definition = false;
    let mut recomputed_definitions = false;
    while budget > 0 && z3_timeout::check_query().is_ok() {
        let premise = violated.take().or_else(|| repairable_premise(root, copy.model, &premises)).or_else(|| {
            z3_timeout::check_query().ok()?;
            // 留存模型可能缺少臂内声明的标量。只在副本上查出默认解释违反的前提。
            let completed = copy_witness_model(ctx, copy.model)?;
            for &premise in premises.get().expect("查询前提必须已展开").iter().rev() {
                z3_timeout::check_query().ok()?;
                if evaluate_bool(ctx, completed.model, premise, true) == Some(false) {
                    return Some(premise);
                }
            }
            None
        })?;
        let preserves_premises = |model| {
            evaluate_bool(ctx, model, target, false) == Some(true)
                && repaired_premises.iter().all(|&repaired| {
                    z3_timeout::check_query().is_ok() && evaluate_bool(ctx, model, repaired, false) == Some(true)
                })
        };
        let definition = boolean_definition(ctx, premise).is_some();
        // 第二个违例定义出现时成批重算，避免其他前提抢先耗尽定义链的试值预算。
        if definition && repaired_definition && !recomputed_definitions {
            recomputed_definitions = true;
            let conjuncts = premises.get().expect("候选模型的查询前提必须已展开");
            if let Some((trial, changed)) = repair_boolean_definitions(ctx, copy.model, conjuncts.iter().copied()) {
                if let Some(verified) = verify_array_reads(ctx, trial.model, root.z3_ast) {
                    return Some(verified);
                }
                // 若定义已修复，继续处理新候选中仍然违例的前提。
                if preserves_premises(trial.model) && evaluate_bool(ctx, trial.model, premise, false) == Some(true) {
                    copy = trial;
                    repaired_premises.push(premise);
                    repaired_premises.extend(
                        changed.into_iter().filter(|&term| {
                            term != premise && evaluate_bool(ctx, copy.model, term, false) == Some(true)
                        }),
                    );
                    continue;
                }
            }
        }
        let mut accept_premise = |trial, _: &mut usize| {
            let trial = verify_or_complete_array_reads(ctx, trial, premise)?;
            if preserves_premises(trial.model) {
                return Some(trial);
            }
            if !repaired_definition && !single_bit {
                return None;
            }
            // 后续前提可能改动已修定义的依赖。在独立副本上将已修定义同步传播至不动点，
            // 再检查当前前提、目标和先前修好的前提。
            let conjuncts = premises.get().expect("候选模型的查询前提必须已展开");
            let definitions = conjuncts.iter().copied().filter(|term| repaired_premises.contains(term));
            let (trial, _) = repair_boolean_definitions(ctx, trial.model, definitions)?;
            let trial = verify_or_complete_array_reads(ctx, trial, premise)?;
            preserves_premises(trial.model).then_some(trial)
        };
        let mut premise_ast = owned_ast(ctx, premise);
        if single_bit && premise_ast.rewrite_kind(decl_kind::EQ) {
            let app = Z3_to_app(ctx.z3_ctx, premise);
            if arithmetic::bitvector_constant_operand(ctx.z3_ctx, app).is_some_and(|(term, _, _)| {
                application(ctx.z3_ctx, term).is_some_and(|(_, kind)| kind == decl_kind::ITE)
            }) && !premise_ast.simplify_native()
            {
                return None;
            }
        }
        copy = repair_array_read_clause(&premise_ast, copy.model)
            .and_then(|trial| {
                budget = budget.checked_sub(1)?;
                accept_premise(trial, &mut budget)
            })
            .or_else(|| {
                search(
                    ctx,
                    copy.model,
                    vec![(premise_ast.z3_ast, true)],
                    locked.as_ref(),
                    &mut budget,
                    &mut accept_premise,
                )
            })?;
        repaired_premises.push(premise);
        repaired_definition |= definition;
        if let Some(verified) = verify_array_reads(ctx, copy.model, root.z3_ast) {
            return Some(verified);
        }
        // 首个前提已经修好时，给锁定单比特的候选留一次后续试值。
        // 剩余不足四步时，连一层守卫、叶节点和回填都可能走不完。
        if repaired_premises.len() == 1 && budget < 4 && single_bit {
            budget = PREMISE_BUDGET;
        }
    }
    None
}

unsafe fn search<'ctx>(
    ctx: &'ctx Context,
    model: Z3_model,
    mut pending: Vec<(Z3_ast, bool)>,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    accept: &mut dyn FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    while let Some((term, positive)) = pending.pop() {
        *budget = budget.checked_sub(1)?;
        z3_timeout::check_query().ok()?;
        let z3 = ctx.z3_ctx;
        let (app, kind) = application(z3, term)?;
        let arg = |index| Z3_get_app_arg(z3, app, index);
        let connective = kind == decl_kind::AND || kind == decl_kind::OR;
        if (connective || kind == decl_kind::ITE) && evaluate_bool(ctx, model, term, false) == Some(positive) {
            // 为验真失败后展开守卫保留四分之一余量，给宽守卫后的子项留下多数步数。
            let reserve = budget.div_ceil(4);
            let mut remaining = *budget - reserve;
            let result = search(ctx, model, pending.clone(), locked, &mut remaining, accept);
            *budget = remaining + reserve;
            if result.is_some() {
                return result;
            }
            if *budget == 0 {
                return None;
            }
        }
        if kind == decl_kind::NOT {
            pending.push((arg(0), !positive));
        } else if connective {
            let count = Z3_get_app_num_args(z3, app);
            let children = (0..count).map(|index| (arg(index), positive));
            let require_all = positive == (kind == decl_kind::AND);
            if require_all {
                if count as usize > *budget {
                    // 已满足的分量留给完整前提验真，保留试值预算处理当前未满足的项。
                    // 改动若让已满足的分量变假，验真会拒绝此候选。
                    for (child, side) in children.rev() {
                        z3_timeout::check_query().ok()?;
                        if evaluate_bool(ctx, model, child, false) != Some(side) {
                            pending.push((child, side));
                        }
                    }
                } else {
                    pending.extend(children.rev());
                }
            } else {
                for child in children {
                    if *budget == 0 || z3_timeout::check_query().is_err() {
                        return None;
                    }
                    if locked.is_some_and(|field| field.conflicts(model, child.0, child.1)) {
                        continue;
                    }
                    let mut trial = pending.clone();
                    trial.push(child);
                    if let Some(found) = search(ctx, model, trial, locked, budget, accept) {
                        return Some(found);
                    }
                }
                return None;
            }
        } else if kind == decl_kind::ITE {
            let current = evaluate_bool(ctx, model, arg(0), false).unwrap_or(true);
            return [current, !current].into_iter().find_map(|side| {
                let branch = arg(if side { 1 } else { 2 });
                if z3_timeout::check_query().is_err()
                    || locked.is_some_and(|field| {
                        field.conflicts(model, arg(0), side) || field.conflicts(model, branch, positive)
                    })
                {
                    return None;
                }
                let mut trial = pending.clone();
                trial.push((branch, positive));
                trial.push((arg(0), side));
                search(ctx, model, trial, locked, budget, accept)
            });
        } else {
            let residual = evaluate_ast(ctx, model, term, false)?;
            match Z3_get_bool_value(z3, residual) {
                Z3_L_TRUE if positive => continue,
                Z3_L_FALSE if !positive => continue,
                // 具体读取留到完整验真，届时统一检查同一数组的各项要求。
                Z3_L_UNDEF if positive && is_missing_concrete_read(ctx, model, residual) => continue,
                _ => (),
            }
            if locked.is_some_and(|field| field.conflicts(model, term, positive)) {
                return None;
            }
            let term = owned_ast(ctx, term);
            let goal = if positive { term } else { term.mk_not() };
            return repair_leaf(&goal, model, locked, budget, |copy, budget| {
                if pending.is_empty() {
                    accept(copy, budget)
                } else {
                    search(ctx, copy.model, pending.clone(), locked, budget, accept)
                }
            });
        }
    }
    accept(copy_witness_model(ctx, model)?, budget)
}

unsafe fn repair_leaf<'ctx>(
    goal: &Ast<'ctx>,
    source: Z3_model,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    repair_equality(goal, source, locked, budget, &mut accept)
        .or_else(|| repair_zero_remainder(goal, source, locked, budget, &mut accept))
        .or_else(|| repair_bv_inequality(goal, source, locked, budget, &mut accept))
        .or_else(|| {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            let copy = repair_array_read_clause(goal, source)?;
            *budget -= 1;
            accept(copy, budget)
        })
}

/// 二次幂除数的余数是否为零，只取决于被除数的低位。
unsafe fn repair_zero_remainder<'ctx>(
    goal: &Ast<'ctx>,
    source: Z3_model,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    if *budget == 0 || z3_timeout::check_query().is_err() {
        return None;
    }
    let ctx = goal.ctx;
    let z3 = ctx.z3_ctx;
    let (equality, positive) = if goal.rewrite_kind(decl_kind::NOT) {
        let not = Z3_to_app(z3, goal.z3_ast);
        (Z3_get_app_arg(z3, not, 0), false)
    } else {
        (goal.z3_ast, true)
    };
    let (app, kind) = application(z3, equality)?;
    if kind != decl_kind::EQ {
        return None;
    }
    let (signed, mut dividend, divisor) = arithmetic::zero_remainder_operands(z3, app)?;
    let concrete_divisor = concretize_bv(ctx, source, divisor)?;
    let width = concrete_divisor.bv_width().expect("余数除数必须是位向量");
    let bits = CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(z3, concrete_divisor.z3_ast)).to_bytes();
    let [b'1', low_bits @ ..] = bits else { return None };
    if low_bits.is_empty() || (signed && bits.len() == width as usize) || low_bits.iter().any(|&bit| bit != b'0') {
        return None;
    }
    let low_width = u32::try_from(low_bits.len()).unwrap();
    while let Some((app, kind)) = application(z3, dividend) {
        z3_timeout::check_query().ok()?;
        if kind != decl_kind::ZERO_EXT && kind != decl_kind::SIGN_EXT {
            break;
        }
        dividend = Z3_get_app_arg(z3, app, 0);
    }
    let (_, lo, hi) = bitfield(ctx, dividend)?;
    let checked_bits = if positive { low_width.min(hi - lo + 1) } else { 1 };
    let dividend = owned_ast(ctx, dividend);
    let slice = if checked_bits == hi - lo + 1 { dividend } else { dividend.extract(checked_bits - 1, 0) };
    let desired = slice.mk_eq(&Ast::mk_bv_u64(ctx, checked_bits, u64::from(!positive)));
    repair_equality(&desired, source, locked, budget, |copy, budget| {
        accept(verify_or_complete_array_reads(ctx, copy, goal.z3_ast)?, budget)
    })
}

#[derive(Clone, Copy)]
struct ScaledBvDecl {
    decl: Z3_func_decl,
    input_lo: u32,
    output_lo: u32,
    field_width: u32,
}

/// 沿活跃分支查找自由位段，以及它在比较操作数中的位置。
unsafe fn scaled_bv_decl(ctx: &Context, source: Z3_model, mut node: Z3_ast, max_width: u32) -> Option<ScaledBvDecl> {
    let z3 = ctx.z3_ctx;
    let width = |term| Z3_get_bv_sort_size(z3, Z3_get_sort(z3, term));
    let mut input_lo = 0;
    let mut output_lo = 0;
    let mut field_width = width(node);
    let mut evaluation_model = None;
    for _ in 0..16 {
        let node_width = width(node);
        if node_width > max_width || z3_timeout::check_query().is_err() {
            return None;
        }
        let (app, kind) = application(z3, node)?;
        let arg = |index| Z3_get_app_arg(z3, app, index);
        if kind == decl_kind::UNINTERPRETED && Z3_get_app_num_args(z3, app) == 0 {
            return Some(ScaledBvDecl { decl: Z3_get_app_decl(z3, app), input_lo, output_lo, field_width });
        }
        if kind == decl_kind::EXTRACT {
            let (inner, lo, _) = extract_bitfield(z3, node).unwrap();
            input_lo += lo;
            node = inner;
            continue;
        }
        let (inner, offset) = match kind {
            decl_kind::ZERO_EXT | decl_kind::SIGN_EXT => (arg(0), 0),
            decl_kind::ITE => {
                // 模型补全可能添加解释，只在副本上完成。
                if evaluation_model.is_none() {
                    evaluation_model = Some(copy_witness_model(ctx, source)?);
                }
                let model = evaluation_model.as_ref().unwrap();
                let active = evaluate_bool(ctx, model.model, arg(0), true)?;
                (arg(if active { 1 } else { 2 }), 0)
            }
            decl_kind::BSHL => {
                let mut distance = 0;
                if !Z3_is_numeral_ast(z3, arg(1)) || !Z3_get_numeral_uint64(z3, arg(1), &mut distance) {
                    return None;
                }
                (arg(0), u32::try_from(distance).ok()?)
            }
            decl_kind::BMUL if Z3_get_app_num_args(z3, app) == 2 => {
                let (operand, factor, _) = arithmetic::bitvector_constant_operand(z3, app)?;
                let text = CStr::from_ptr(Z3_get_numeral_string(z3, factor));
                let factor = num_bigint::BigUint::parse_bytes(text.to_bytes(), 10).expect("位向量乘数应为十进制整数");
                let distance = factor.trailing_zeros()?;
                if factor.bits() != distance + 1 {
                    return None;
                }
                (operand, u32::try_from(distance).ok()?)
            }
            decl_kind::CONCAT => {
                let mut operand = None;
                let mut offset = node_width;
                for index in 0..Z3_get_app_num_args(z3, app) {
                    z3_timeout::check_query().ok()?;
                    let part = arg(index);
                    offset -= width(part);
                    if !rewrite::is_bitvector_numeral(z3, part) && operand.replace((part, offset)).is_some() {
                        return None;
                    }
                }
                operand?
            }
            _ => return None,
        };
        let start = input_lo.max(offset);
        let end = (input_lo + field_width).min(offset.saturating_add(width(inner)));
        if start >= end {
            return None;
        }
        output_lo += start - input_lo;
        input_lo = start - offset;
        field_width = end - start;
        node = inner;
    }
    None
}

unsafe fn repair_bv_inequality<'ctx>(
    goal: &Ast<'ctx>,
    source: Z3_model,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    if *budget == 0 || z3_timeout::check_query().is_err() {
        return None;
    }
    let ctx = goal.ctx;
    let z3 = ctx.z3_ctx;
    let (mut app, mut kind) = application(z3, goal.z3_ast)?;
    let mut positive = true;
    for _ in 0..4 {
        if kind != decl_kind::NOT {
            break;
        }
        positive = !positive;
        (app, kind) = application(z3, Z3_get_app_arg(z3, app, 0))?;
    }
    let signed = if [decl_kind::SLEQ, decl_kind::SLT, decl_kind::SGEQ, decl_kind::SGT].contains(&kind) {
        true
    } else if [decl_kind::ULEQ, decl_kind::ULT, decl_kind::UGEQ, decl_kind::UGT].contains(&kind) {
        false
    } else {
        return None;
    };
    let lhs = Z3_get_app_arg(z3, app, 0);
    let rhs = Z3_get_app_arg(z3, app, 1);
    // 广度优先遍历两侧，先访问直接作为操作数的常量。
    let mut pending = VecDeque::from([lhs, rhs]);
    let mut seen = HashSet::new();
    let mut declarations = Vec::new();
    for _ in 0..256 {
        z3_timeout::check_query().ok()?;
        let Some(node) = pending.pop_front() else {
            break;
        };
        if !seen.insert(node) {
            continue;
        }
        let Some((app, kind)) = application(z3, node) else {
            continue;
        };
        let arity = Z3_get_app_num_args(z3, app);
        if kind == decl_kind::UNINTERPRETED && arity == 0 {
            let decl = Z3_get_app_decl(z3, app);
            if sort_kind_raw(z3, Z3_get_range(z3, decl)) == SortKind::BV as u32 && !declarations.contains(&decl) {
                declarations.push(decl);
                if declarations.len() == 4 {
                    break;
                }
            }
        } else if kind == decl_kind::ITE {
            if let Some(side) = evaluate_bool(ctx, source, Z3_get_app_arg(z3, app, 0), false) {
                pending.push_back(Z3_get_app_arg(z3, app, if side { 1 } else { 2 }));
            }
        } else {
            let remaining = 256 - pending.len();
            pending.extend((0..arity).take(remaining).map(|index| Z3_get_app_arg(z3, app, index)));
        }
    }

    if let Some(locked) = locked {
        declarations.sort_by_key(|decl| *decl == locked.decl);
    }
    let mut try_value = |decl, mut value: Ast<'ctx>, budget: &mut usize| {
        z3_timeout::check_query().ok()?;
        *budget = budget.checked_sub(1)?;
        if let Some(locked) = locked.filter(|field| field.decl == decl) {
            value = replace_bv_slice(&value, locked.lo, locked.value.clone());
        }
        if !value.simplify() {
            return None;
        }
        assert!(Z3_is_numeral_ast(z3, value.z3_ast), "位向量试值化简后必须是数值");
        let copy = copy_witness_model(ctx, source)?;
        Z3_add_const_interp(z3, copy.model, decl, value.z3_ast);
        accept(verify_or_complete_array_reads(ctx, copy, goal.z3_ast)?, budget)
    };
    for &decl in &declarations {
        let width = Z3_get_bv_sort_size(z3, Z3_get_range(z3, decl));
        let zero = Ast::mk_bv_u64(ctx, width, 0);
        let one = Ast::mk_bv_u64(ctx, width, 1);
        let values = if width == 1 {
            [Some(zero), Some(one), None, None]
        } else {
            let sign_bit = one.mk_bvshl(&Ast::mk_bv_u64(ctx, width, u64::from(width - 1)));
            let all_ones = zero.mk_bvnot();
            if signed {
                let signed_max = sign_bit.mk_bvsub(&one);
                [Some(zero), Some(sign_bit), Some(signed_max), Some(all_ones)]
            } else {
                [Some(zero), Some(all_ones), Some(one), Some(sign_bit)]
            }
        };
        for value in values.into_iter().flatten() {
            if let Some(result) = try_value(decl, value, budget) {
                return Some(result);
            }
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
        }
    }

    let sides = [(lhs, rhs), (rhs, lhs)];
    let mut scaled = sides.map(|(operand, other)| (scaled_bv_decl(ctx, source, operand, u32::MAX), other));
    if let Some(locked) = locked {
        scaled.sort_by_key(|(operand, _)| operand.is_some_and(|operand| operand.decl == locked.decl));
    }
    let mut try_scaled = |field: ScaledBvDecl, boundary: Ast<'ctx>, budget: &mut usize| {
        if *budget == 0 || z3_timeout::check_query().is_err() {
            return None;
        }
        let ScaledBvDecl { decl, input_lo, output_lo, field_width } = field;
        let boundary = if output_lo == 0 && boundary.bv_width() == Some(field_width) {
            boundary
        } else {
            boundary.extract(output_lo + field_width - 1, output_lo)
        };
        let one = Ast::mk_bv_u64(ctx, field_width, 1);
        let width = Z3_get_bv_sort_size(z3, Z3_get_range(z3, decl));
        let base = if field_width != width {
            let current = Z3_model_get_const_interp(z3, source, decl);
            if current.is_null() {
                return None;
            }
            Some(owned_ast(ctx, current))
        } else {
            None
        };
        for mut value in [boundary.clone(), boundary.mk_bvsub(&one), boundary.mk_bvadd(&one)] {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            if let Some(base) = &base {
                value = replace_bv_slice(base, input_lo, value);
            }
            if let Some(result) = try_value(decl, value, budget) {
                return Some(result);
            }
        }
        None
    };
    for (operand, other) in scaled {
        if *budget == 0 || z3_timeout::check_query().is_err() {
            return None;
        }
        let Some(operand) = operand else { continue };
        let Some(other) = concretize_bv(ctx, source, other) else { continue };
        if let Some(result) = try_scaled(operand, other, budget) {
            return Some(result);
        }
    }

    let small_bv_eval_term = |root: Z3_ast| -> bool {
        let mut seen = ahash::AHashSet::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if z3_timeout::check_query().is_err() {
                return false;
            }
            if !seen.insert(node) {
                continue;
            }
            let sort = Z3_get_sort(z3, node);
            if crate::smt::rewrite::sort_kind_raw(z3, sort) == SortKind::BV as u32
                && Z3_get_bv_sort_size(z3, sort) > 128
            {
                return false;
            }
            if let Some((app, _)) = application(z3, node) {
                let arity = Z3_get_app_num_args(z3, app);
                for i in 0..arity {
                    if z3_timeout::check_query().is_err() {
                        return false;
                    }
                    pending.push(Z3_get_app_arg(z3, app, i));
                }
            }
        }
        true
    };
    let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, lhs));
    if width <= 128 {
        let strict = [decl_kind::ULT, decl_kind::SLT, decl_kind::UGT, decl_kind::SGT].contains(&kind);
        let less = [decl_kind::ULT, decl_kind::SLT, decl_kind::ULEQ, decl_kind::SLEQ].contains(&kind);
        let strict = strict == positive;
        let less = less == positive;
        let sign = if signed { 1u128 << (width - 1) } else { 0 };
        let mask = crate::bitvector::bzhi_u128(u128::MAX, width);
        for ((operand, other), less) in sides.into_iter().zip([less, !less]) {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            let Some((app, kind)) = application(z3, operand) else { continue };
            let subtract = kind == decl_kind::BSUB;
            if !subtract && kind != decl_kind::BADD {
                continue;
            }
            let arity = Z3_get_app_num_args(z3, app);
            let arg = |index| Z3_get_app_arg(z3, app, index);
            let mut desired = None;
            'operands: for index in 0..arity {
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                *budget -= 1;
                let Some(field) = scaled_bv_decl(ctx, source, arg(index), 128) else { continue };
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                let boundary = if let Some(value) = desired {
                    value
                } else {
                    if !small_bv_eval_term(other) {
                        break;
                    }
                    let Some(concrete_bound) = concretize_bv(ctx, source, other) else { break };
                    let bound = bitvector_numeral_u128(z3, concrete_bound.z3_ast).unwrap();
                    // 翻转符号位后，有符号比较的顺序与无符号顺序相同。
                    let ordered = bound ^ sign;
                    let boundary = match (strict, less) {
                        (true, true) if ordered > 0 => ordered - 1,
                        (true, false) if ordered < mask => ordered + 1,
                        (true, _) => break,
                        (false, _) => ordered,
                    } ^ sign;
                    desired = Some(boundary);
                    boundary
                };
                let mut offset = 0u128;
                for other_index in (0..index).chain(index + 1..arity) {
                    if *budget == 0 || z3_timeout::check_query().is_err() {
                        return None;
                    }
                    *budget -= 1;
                    let term = arg(other_index);
                    let concrete = if let Some(bits) = bitvector_numeral_u128(z3, term) {
                        bits
                    } else {
                        if !small_bv_eval_term(term) {
                            continue 'operands;
                        }
                        let Some(value) = concretize_bv(ctx, source, term) else { continue 'operands };
                        bitvector_numeral_u128(z3, value.z3_ast).unwrap()
                    };
                    offset = if subtract && other_index == 1 {
                        offset.wrapping_sub(concrete)
                    } else {
                        offset.wrapping_add(concrete)
                    };
                }
                // 减数系数为 -1，回填时还需取反。截取原位宽即模 2^width。
                let inverse =
                    if subtract && index == 1 { offset.wrapping_sub(boundary) } else { boundary.wrapping_sub(offset) };
                let inverse = inverse & mask;
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                let boundary = if let Ok(value) = u64::try_from(inverse) {
                    Ast::mk_bv_u64(ctx, width, value)
                } else {
                    let bits: [bool; 128] = std::array::from_fn(|index| (inverse >> index) & 1 != 0);
                    Ast::mk_bv(ctx, width, &bits)
                };
                if let Some(result) = try_scaled(field, boundary, budget) {
                    return Some(result);
                }
            }
        }
    }

    for decl in declarations {
        z3_timeout::check_query().ok()?;
        let current = Z3_model_get_const_interp(z3, source, decl);
        if current.is_null() || !Z3_is_numeral_ast(z3, current) {
            continue;
        }
        let current = owned_ast(ctx, current);
        let width = current.bv_width().expect("求解模型中的当前值必须是位向量");
        let one = Ast::mk_bv_u64(ctx, width, 1);
        let low_ignored_bits = scaled
            .iter()
            .filter_map(|(operand, _)| *operand)
            .filter(|operand| operand.decl == decl)
            .map(|operand| operand.input_lo)
            .min()
            .unwrap_or(0);
        let candidates: Vec<_> = if low_ignored_bits == 0 {
            vec![current.mk_bvsub(&one), current.mk_bvadd(&one)]
        } else {
            let step = one.mk_bvshl(&Ast::mk_bv_u64(ctx, width, low_ignored_bits.into()));
            let aligned = current.mk_bvand(&step.mk_bvsub(&one).mk_bvnot());
            // 先按粗步长尝试有效高位，若活跃 ITE 条件依赖被截低位再尝试 ±1。
            vec![aligned.mk_bvsub(&step), aligned.mk_bvadd(&step), current.mk_bvsub(&one), current.mk_bvadd(&one)]
        };
        for value in candidates {
            if let Some(result) = try_value(decl, value, budget) {
                return Some(result);
            }
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
        }
    }
    None
}

/// 按布尔文字、布尔定义或位段等式生成试值。位段不等式也可保留其余位，只翻转一位。
unsafe fn repair_equality<'ctx>(
    target: &Ast<'ctx>,
    source: Z3_model,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    if *budget == 0 || z3_timeout::check_query().is_err() {
        return None;
    }
    let ctx = target.ctx;
    let z3 = ctx.z3_ctx;
    let mut goal = target.z3_ast;
    let mut positive = true;
    let (mut app, mut kind) = application(z3, goal)?;
    while kind == decl_kind::NOT {
        z3_timeout::check_query().ok()?;
        goal = Z3_get_app_arg(z3, app, 0);
        (app, kind) = application(z3, goal)?;
        positive = !positive;
    }
    let equality = kind == decl_kind::EQ;
    let boolean_constant = !equality && Z3_get_app_num_args(z3, app) == 0 && kind == decl_kind::UNINTERPRETED;
    if (!equality && !boolean_constant) || evaluate_bool(ctx, source, target.z3_ast, false) == Some(true) {
        return None;
    }
    if boolean_constant {
        *budget = budget.checked_sub(1)?;
        let copy = copy_witness_model(ctx, source)?;
        let value = Ast::mk_bool(ctx, positive);
        Z3_add_const_interp(z3, copy.model, Z3_get_app_decl(z3, app), value.z3_ast);
        return accept(copy, budget);
    }
    let a = Z3_get_app_arg(z3, app, 0);
    let b = Z3_get_app_arg(z3, app, 1);
    if Z3_get_sort_kind(z3, Z3_get_sort(z3, a)) == SortKind::Bool {
        for (symbol, expr) in [(a, b), (b, a)] {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            let Some((app, kind)) = application(z3, symbol) else { continue };
            if kind != decl_kind::UNINTERPRETED || Z3_get_app_num_args(z3, app) != 0 {
                continue;
            }
            let Some(value) = evaluate_bool(ctx, source, expr, false) else { continue };
            *budget = budget.checked_sub(1)?;
            let copy = copy_witness_model(ctx, source)?;
            let desired = Ast::mk_bool(ctx, if positive { value } else { !value });
            Z3_add_const_interp(z3, copy.model, Z3_get_app_decl(z3, app), desired.z3_ast);
            if let Some(copy) = verify_or_complete_array_reads(ctx, copy, target.z3_ast) {
                if let Some(model) = accept(copy, budget) {
                    return Some(model);
                }
            }
        }
        return None;
    }
    if Z3_get_sort_kind(z3, Z3_get_sort(z3, a)) != SortKind::BV {
        return None;
    }
    let mut verify_composite = |copy: ModelCopy<'ctx>, budget: &mut usize| {
        accept(verify_or_complete_array_reads(ctx, copy, target.z3_ast)?, budget)
    };
    for (field, other) in [(a, b), (b, a)] {
        let Some((ite, kind)) = application(z3, field) else { continue };
        if kind != decl_kind::ITE {
            continue;
        }
        let condition = Z3_get_app_arg(z3, ite, 0);
        let current = evaluate_bool(ctx, source, condition, false).unwrap_or(true);
        let other = owned_ast(ctx, other);
        for side in [current, !current] {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            if locked.is_some_and(|field| field.conflicts(source, condition, side)) {
                continue;
            }
            let branch = owned_ast(ctx, Z3_get_app_arg(z3, ite, if side { 1 } else { 2 }));
            let branch_equality = branch.mk_eq(&other);
            let pending = vec![(branch_equality.z3_ast, positive), (condition, side)];
            // 余量足够时为切换分支预留四步，供守卫和分支等式各检查一次、试值一次。
            let switch_reserve = if side == current && *budget > 6 { 4 } else { 0 };
            let mut remaining = *budget - switch_reserve;
            let result = search(ctx, source, pending, locked, &mut remaining, &mut verify_composite);
            *budget = remaining + switch_reserve;
            if result.is_some() {
                return result;
            }
        }
        return None;
    }
    let (field, literal, _) = arithmetic::bitvector_constant_operand(z3, app)?;
    let literal = owned_ast(ctx, literal);
    if let Some((app, kind)) = application(z3, field) {
        if kind == decl_kind::SIGN_EXT || kind == decl_kind::ZERO_EXT {
            *budget = budget.checked_sub(1)?;
            // 扩展是单射。只有字面量的高位能由低位重新扩展时，窄等式才等价。
            let input = owned_ast(ctx, Z3_get_app_arg(z3, app, 0));
            let width = input.bv_width().unwrap();
            let low = literal.extract(width - 1, 0);
            let extra = literal.bv_width().unwrap() - width;
            let extended = if kind == decl_kind::SIGN_EXT { low.sign_extend(extra) } else { low.zero_extend(extra) };
            if evaluate_bool(ctx, source, extended.mk_eq(&literal).z3_ast, false) != Some(true) {
                return None;
            }
            let mut low = low;
            if !low.simplify_native() {
                return None;
            }
            let narrowed = input.mk_eq(&low);
            let narrowed = if positive { narrowed } else { narrowed.mk_not() };
            return repair_equality(&narrowed, source, locked, budget, accept);
        }
        if kind == decl_kind::CONCAT {
            let mut end = literal.bv_width().expect("拼接等式的字面量必须是位向量");
            let mut parts = Vec::new();
            for index in 0..Z3_get_app_num_args(z3, app) {
                z3_timeout::check_query().ok()?;
                let part = owned_ast(ctx, Z3_get_app_arg(z3, app, index));
                let lo = end - part.bv_width().expect("拼接项必须是位向量");
                let mut desired = literal.extract(end - 1, lo);
                if !desired.simplify() {
                    return None;
                }
                end = lo;
                if rewrite::is_bitvector_numeral(z3, part.z3_ast) {
                    if Z3_is_eq_ast(z3, part.z3_ast, desired.z3_ast) {
                        continue;
                    }
                    if positive {
                        return None;
                    }
                }
                parts.push(part.mk_eq(&desired));
            }
            if positive {
                let pending = parts.iter().rev().map(|part| (part.z3_ast, true)).collect();
                return search(ctx, source, pending, locked, budget, &mut verify_composite);
            }
            for part in parts {
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                if let Some(model) =
                    search(ctx, source, vec![(part.z3_ast, false)], locked, budget, &mut verify_composite)
                {
                    return Some(model);
                }
            }
            return None;
        }
    }
    let Some((decl, lo, hi)) = bitfield(ctx, field) else {
        return repair_affine_bitfield_equality(target, field, &literal, positive, source, locked, budget, accept);
    };
    let width = Z3_get_bv_sort_size(z3, Z3_get_range(z3, decl));
    let field_width = hi - lo + 1;
    assert_eq!(literal.bv_width(), Some(field_width));
    let base = Z3_model_get_const_interp(z3, source, decl);
    let base = if base.is_null() { Ast::mk_bv_u64(ctx, width, 0) } else { owned_ast(ctx, base) };
    let locked = locked.filter(|field| field.decl == decl);
    let mut try_field = |value: Ast<'ctx>, budget: &mut usize| {
        z3_timeout::check_query().ok()?;
        *budget = budget.checked_sub(1)?;
        let mut value = replace_bv_slice(&base, lo, value);
        if let Some(locked) = locked {
            value = replace_bv_slice(&value, locked.lo, locked.value.clone());
        }
        if !value.simplify() {
            return None;
        }
        assert!(rewrite::is_bitvector_numeral(z3, value.z3_ast), "位段试值化简后必须是数值");
        let copy = copy_witness_model(ctx, source)?;
        Z3_add_const_interp(z3, copy.model, decl, value.z3_ast);
        if locked.is_some() && evaluate_bool(ctx, copy.model, target.z3_ast, false) != Some(true) {
            return None;
        }
        accept(copy, budget)
    };
    if positive {
        return try_field(literal, budget);
    }
    let zero = Ast::mk_bv_u64(ctx, field_width, 0);
    let literal_is_zero = CStr::from_ptr(Z3_get_numeral_string(z3, literal.z3_ast)) == c"0";
    let extreme = if literal_is_zero { zero.mk_bvnot() } else { zero };
    if let Some(model) = try_field(extreme, budget) {
        return Some(model);
    }
    if field_width == 1 {
        return None;
    }
    let one = Ast::mk_bv_u64(ctx, field_width, 1);
    for bit in 0..field_width {
        if *budget == 0 || z3_timeout::check_query().is_err() {
            break;
        }
        let mask = one.mk_bvshl(&Ast::mk_bv_u64(ctx, field_width, bit.into()));
        if let Some(model) = try_field(literal.mk_bvxor(&mask), budget) {
            return Some(model);
        }
    }
    None
}

fn replace_bv_slice<'ctx>(base: &Ast<'ctx>, lo: u32, mut value: Ast<'ctx>) -> Ast<'ctx> {
    let width = base.bv_width().expect("位段容器必须是位向量");
    let end = lo + value.bv_width().expect("替换位段必须是位向量");
    assert!(end <= width);
    if lo > 0 {
        value = value.mk_concat(&base.extract(lo - 1, 0));
    }
    if end < width {
        value = base.extract(width - 1, end).mk_concat(&value);
    }
    value
}

/// 反演位向量常量偏移，再将候选值的位段回填到一个自由符号。
unsafe fn repair_affine_bitfield_equality<'ctx>(
    target: &Ast<'ctx>,
    field: Z3_ast,
    literal: &Ast<'ctx>,
    positive: bool,
    source: Z3_model,
    locked: Option<&BitfieldValue<'ctx>>,
    budget: &mut usize,
    mut accept: impl FnMut(ModelCopy<'ctx>, &mut usize) -> Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    let ctx = target.ctx;
    let z3 = ctx.z3_ctx;
    let (outer, lo) = extract_bitfield(z3, field).map_or((field, 0), |(outer, lo, _)| (outer, lo));
    let (app, kind) = application(z3, outer)?;
    let subtract = kind == decl_kind::BSUB;
    if !subtract && kind != decl_kind::BADD {
        return None;
    }
    if *budget == 0 || z3_timeout::check_query().is_err() {
        return None;
    }
    let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, outer));
    let arity = Z3_get_app_num_args(z3, app);
    let literal_offset = (arity == 2).then(|| arithmetic::bitvector_constant_operand(z3, app)).flatten();
    let (base_offset, operands) = if let Some((inner, offset, offset_on_left)) = literal_offset {
        let mut offset = owned_ast(ctx, offset);
        if subtract && !offset_on_left {
            offset = offset.mk_bvneg();
        }
        (offset, vec![(inner, None, subtract && offset_on_left)])
    } else {
        let mut operands = Vec::new();
        let mut sum = Ast::mk_bv_u64(ctx, width, 0);
        let mut unknown = None;
        for index in 0..arity {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            let operand = Z3_get_app_arg(z3, app, index);
            let negative = subtract && index == 1;
            let literal = rewrite::is_bitvector_numeral(z3, operand);
            let concrete = if literal { Some(owned_ast(ctx, operand)) } else { concretize_bv(ctx, source, operand) };
            if let Some(value) = concrete {
                sum = if negative { sum.mk_bvsub(&value) } else { sum.mk_bvadd(&value) };
                if !literal {
                    operands.push((operand, Some(value), negative));
                }
            } else if unknown.replace((operand, None, negative)).is_some() {
                return None;
            }
        }
        if !sum.simplify() {
            return None;
        }
        let operands = if let Some(operand) = unknown { vec![operand] } else { operands };
        (sum, operands)
    };
    let mut outer_candidates = None;
    for (inner, concrete_operand, negative) in operands {
        if *budget == 0 || z3_timeout::check_query().is_err() {
            return None;
        }
        let inputs = affine_input_fields(ctx, source, inner, width);
        if inputs.is_empty() {
            continue;
        }
        z3_timeout::check_query().ok()?;
        // 只为当前可试值的操作数构造偏移。尚无具体值的操作数已从总和中排除。
        let offset = concrete_operand.as_ref().map(|value| {
            if negative {
                base_offset.mk_bvadd(value)
            } else {
                base_offset.mk_bvsub(value)
            }
        });
        let offset = offset.as_ref().unwrap_or(&base_offset);
        let (desired_outer, zero_low) = outer_candidates.get_or_insert_with(|| {
            let base = concretize_bv(ctx, source, outer).unwrap_or_else(|| Ast::mk_bv_u64(ctx, width, 0));
            let desired = if positive {
                literal.clone()
            } else {
                let field_width = literal.bv_width().expect("等式字面量必须是位向量");
                literal.mk_bvxor(&Ast::mk_bv_u64(ctx, field_width, 1))
            };
            let desired_outer = replace_bv_slice(&base, lo, desired);
            let zero_low = (lo > 0).then(|| replace_bv_slice(&desired_outer, 0, Ast::mk_bv_u64(ctx, lo, 0)));
            (desired_outer, zero_low)
        });
        for desired_outer in std::iter::once(&*desired_outer).chain(zero_low.as_ref()) {
            if *budget == 0 || z3_timeout::check_query().is_err() {
                return None;
            }
            let desired_inner = if negative { offset.mk_bvsub(desired_outer) } else { desired_outer.mk_bvsub(offset) };
            for &(decl, start, len, output_lo) in &inputs {
                if *budget == 0 || z3_timeout::check_query().is_err() {
                    return None;
                }
                let current = Z3_model_get_const_interp(z3, source, decl);
                let decl_width = Z3_get_bv_sort_size(z3, Z3_get_range(z3, decl));
                let base = if current.is_null() { Ast::mk_bv_u64(ctx, decl_width, 0) } else { owned_ast(ctx, current) };
                let slice = desired_inner.extract(output_lo + len - 1, output_lo);
                let mut value = replace_bv_slice(&base, start, slice);
                if let Some(locked) = locked.filter(|field| field.decl == decl) {
                    value = replace_bv_slice(&value, locked.lo, locked.value.clone());
                }
                if !value.simplify() {
                    return None;
                }
                assert!(rewrite::is_bitvector_numeral(z3, value.z3_ast), "仿射位段试值化简后必须是数值");
                if value.z3_ast == current {
                    continue;
                }
                *budget -= 1;
                let copy = copy_witness_model(ctx, source)?;
                Z3_add_const_interp(z3, copy.model, decl, value.z3_ast);
                if let Some(copy) = verify_or_complete_array_reads(ctx, copy, target.z3_ast) {
                    if let Some(model) = accept(copy, budget) {
                        return Some(model);
                    }
                }
            }
        }
    }
    None
}

/// 记录自由符号的起始位、有效位宽及它在偏移操作数中的起始位。
unsafe fn affine_input_fields(
    ctx: &Context,
    model: Z3_model,
    inner: Z3_ast,
    width: u32,
) -> Vec<(Z3_func_decl, u32, u32, u32)> {
    let z3 = ctx.z3_ctx;
    let bv_width = |node| Z3_get_bv_sort_size(z3, Z3_get_sort(z3, node));
    let mut fields = Vec::new();
    let mut pending = vec![(inner, 0, width, 0)];
    let mut seen = HashSet::new();
    while let Some((node, lo, len, output_lo)) = pending.pop() {
        if z3_timeout::check_query().is_err() {
            break;
        }
        if !seen.insert((node, lo, len, output_lo)) {
            continue;
        }
        if let Some((decl, start, _)) = bitfield(ctx, node) {
            fields.push((decl, start + lo, len, output_lo));
            continue;
        }
        let Some((app, kind)) = application(z3, node) else { continue };
        let arg = |index| Z3_get_app_arg(z3, app, index);
        if kind == decl_kind::BOR {
            // 两侧分别提供试值，另一侧的重叠位由原目标求值检验。
            pending.extend((0..Z3_get_app_num_args(z3, app)).rev().map(|i| (arg(i), lo, len, output_lo)));
            continue;
        }
        if kind == decl_kind::ITE {
            // 沿源模型中的活跃支路找试值，候选仍须通过包含 ITE 的原目标。
            if let Some(active) = evaluate_bool(ctx, model, arg(0), false) {
                pending.push((arg(if active { 1 } else { 2 }), lo, len, output_lo));
            }
            continue;
        }
        if let Some((part, part_lo, _)) = extract_bitfield(z3, node) {
            pending.push((part, lo + part_lo, len, output_lo));
            continue;
        }
        let mut project = |part, offset, width| {
            let start = lo.max(offset);
            let end = (lo + len).min(offset + width);
            if start < end {
                pending.push((part, start - offset, end - start, output_lo + (start - lo)));
            }
        };
        if kind == decl_kind::CONCAT {
            let mut offset = bv_width(node);
            for i in 0..Z3_get_app_num_args(z3, app) {
                if z3_timeout::check_query().is_err() {
                    return Vec::new();
                }
                let part = arg(i);
                let width = bv_width(part);
                offset -= width;
                project(part, offset, width);
            }
        } else if kind == decl_kind::ZERO_EXT {
            project(arg(0), 0, bv_width(arg(0)));
        } else if kind == decl_kind::BSHL && rewrite::is_bitvector_numeral(z3, arg(1)) {
            let mut shift = 0;
            let width = bv_width(node);
            if Z3_get_numeral_uint64(z3, arg(1), &mut shift) && shift < u64::from(width) {
                let shift = u32::try_from(shift).unwrap();
                project(arg(0), shift, width - shift);
            }
        }
    }
    fields
}

unsafe fn bitfield(ctx: &Context, mut ast: Z3_ast) -> Option<(Z3_func_decl, u32, u32)> {
    let z3 = ctx.z3_ctx;
    let mut offset = 0;
    let mut width = None;
    while z3_timeout::check_query().is_ok() {
        let (app, _) = application(z3, ast)?;
        let decl = Z3_get_app_decl(z3, app);
        if Z3_get_app_num_args(z3, app) == 0 {
            let symbol = Z3_get_decl_name(z3, decl);
            let sort = Z3_get_range(z3, decl);
            if Z3_get_symbol_kind(z3, symbol) != SymbolKind::Int || Z3_get_sort_kind(z3, sort) != SortKind::BV {
                return None;
            }
            let width = width.unwrap_or_else(|| Z3_get_bv_sort_size(z3, sort));
            return Some((decl, offset, offset + width - 1));
        }
        let (inner, lo, hi) = extract_bitfield(z3, ast)?;
        // 截取链每步都沿唯一的真子项，原位段宽度保持不变。
        width.get_or_insert(hi - lo + 1);
        offset += lo;
        ast = inner;
    }
    None
}
