//! 在已知可满足的路径或守卫类中随机选择代表。
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct WitnessRandomization {
    pub seed: u64,
    pub attempted: usize,
    pub injected: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessPreferenceOutcome {
    Sat,
    BaseUnsat,
    Inconclusive,
}

fn draw(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut value = *state;
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

/// 随机流取决于代表的身份，与输出线程的完成顺序无关。
pub fn sample_witness_seed(seed: u64, path: u64, class: usize, solution: usize) -> u64 {
    let mut state = seed;
    for part in [path, class as u64, solution as u64] {
        state ^= part;
        state = draw(&mut state);
    }
    state
}

fn random_bits(state: &mut u64, width: u32) -> Exp<Sym> {
    if width <= 64 {
        return smtlib::bits64(draw(state) & (u64::MAX >> (64 - width)), width);
    }
    let mut bits = Vec::with_capacity(width as usize);
    for low in (0..width).step_by(64) {
        let word = draw(state);
        bits.extend((0..(width - low).min(64)).map(|bit| word >> bit & 1 != 0));
    }
    Exp::Bits(bits)
}

fn candidate(state: &mut u64, width: u32) -> Exp<Sym> {
    assert!(width > 0);
    if width <= 64 {
        let word = draw(state);
        let value = match word & 7 {
            0 => 0,
            1 => 1,
            2..=5 => (word >> 3) & 63,
            _ => draw(state),
        };
        return smtlib::bits64(value & (u64::MAX >> (64 - width)), width);
    }
    random_bits(state, width)
}

/// 固定子策略顺序，避免 qfaufbv 的进程内存分支影响同随机种子的代表。
unsafe fn tactic_sequence(ctx: Z3_context, names: &[&CStr]) -> Z3_tactic {
    let make = |name: &CStr| {
        let tactic = Z3_mk_tactic(ctx, name.as_ptr());
        Z3_tactic_inc_ref(ctx, tactic);
        tactic
    };
    let mut sequence = make(names[0]);
    for name in &names[1..] {
        let next = make(name);
        let joined = Z3_tactic_and_then(ctx, sequence, next);
        Z3_tactic_inc_ref(ctx, joined);
        Z3_tactic_dec_ref(ctx, sequence);
        Z3_tactic_dec_ref(ctx, next);
        sequence = joined;
    }
    sequence
}

pub(super) unsafe fn random_phase_solver(context: &Context, seed: u32) -> Z3_solver {
    let ctx = context.z3_ctx;
    let simplify = tactic_sequence(
        ctx,
        &[
            c"simplify",
            c"fpa2bv",
            c"propagate-values",
            c"solve-eqs",
            c"elim-uncnstr",
            c"reduce-bv-size",
            c"max-bv-sharing",
            c"ackermannize_bv",
        ],
    );
    let bv = tactic_sequence(ctx, &[c"bit-blast", c"simplify", c"solve-eqs", c"aig", c"sat"]);
    let smt = tactic_sequence(ctx, &[c"smt"]);
    let probe = Z3_mk_probe(ctx, c"is-qfbv".as_ptr());
    Z3_probe_inc_ref(ctx, probe);
    let dispatch = Z3_tactic_cond(ctx, probe, bv, smt);
    Z3_tactic_inc_ref(ctx, dispatch);
    let tactic = Z3_tactic_and_then(ctx, simplify, dispatch);
    Z3_tactic_inc_ref(ctx, tactic);
    let solver = Z3_mk_solver_from_tactic(ctx, tactic);
    Z3_solver_inc_ref(ctx, solver);
    for owned in [tactic, dispatch, bv, smt, simplify] {
        Z3_tactic_dec_ref(ctx, owned);
    }
    Z3_probe_dec_ref(ctx, probe);

    let phase = Z3_mk_string_symbol(ctx, c"phase".as_ptr());
    let random_seed = Z3_mk_string_symbol(ctx, c"random_seed".as_ptr());
    static PARAMS_CHECKED: OnceLock<()> = OnceLock::new();
    PARAMS_CHECKED.get_or_init(|| {
        let descrs = Z3_solver_get_param_descrs(ctx, solver);
        Z3_param_descrs_inc_ref(ctx, descrs);
        assert_eq!(Z3_param_descrs_get_kind(ctx, descrs, phase), ParamKind::Symbol);
        assert_eq!(Z3_param_descrs_get_kind(ctx, descrs, random_seed), ParamKind::UInt);
        Z3_param_descrs_dec_ref(ctx, descrs);
    });
    let params = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, params);
    Z3_params_set_symbol(ctx, params, phase, Z3_mk_string_symbol(ctx, c"random".as_ptr()));
    Z3_params_set_uint(ctx, params, random_seed, seed);
    Z3_solver_set_params(ctx, solver, params);
    Z3_params_dec_ref(ctx, params);
    solver
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    /// 样本导出独立重放路径，随机相位只作用于本求解器。
    pub fn new_for_randomized_witness(ctx: &'ctx Context, seed: u64) -> Self {
        Self::new_with_symbol_namer(ctx, Z3SymbolNamer::Integer, Some(seed as u32), true)
    }

    /// 复用随机相位求解器的基础断言。旧见证不能替代新种子的求解。
    pub fn reseed_randomized_witness(&mut self, seed: u64) {
        assert_eq!(self.transaction_depth(), 0);
        assert!(matches!(self.seed, SolverSeed::Explicit(_)));
        let seed = seed as u32;
        if self.seed.value() == Some(seed) {
            return;
        }
        self.clear_stashed_model();
        self.last_check_sat = false;
        self.reclaim_transient_caches_for_sleep();
        self.seed = SolverSeed::Explicit(seed);
        unsafe { set_z3_solver_seed(self.ctx.z3_ctx, self.z3_solver, Some((c"random_seed", seed))) };
    }

    /// 初次模型须满足所有断言。补全未赋值的底层声明，固定已取值的标量，
    /// 让别名、访存和后态从补全后的同一个模型重新计算。
    pub fn fill_unassigned_witness(&mut self, seed: u64) -> Result<(), ExecError> {
        let mut state = seed;
        let mut model = Model::new(self);
        let mut equalities = Vec::new();
        let mut filled = false;
        for event in self.trace.to_vec().into_iter().rev() {
            let (symbol, declared) = match event {
                Event::Smt(smtlib::Def::DeclareConst(symbol, _), ..) => (*symbol, true),
                Event::Smt(smtlib::Def::DefineConst(symbol, _), ..) => (*symbol, false),
                _ => continue,
            };
            if !matches!(self.scalar_sort(symbol), Some(Ty::Bool | Ty::BitVec(_))) {
                continue;
            }
            let value = match model.get_var(symbol)? {
                ModelVal::Exp(value) => value,
                ModelVal::Arbitrary(_) if !declared => continue,
                ModelVal::Arbitrary(ty) => {
                    filled = true;
                    match ty {
                        Ty::Bool => Exp::Bool(draw(&mut state) & 1 != 0),
                        Ty::BitVec(width) => random_bits(&mut state, width),
                        _ => unreachable!("模型未赋值的标量类型 {ty:?}"),
                    }
                }
            };
            equalities.push(Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(value)));
        }
        drop(model);
        if filled {
            for equality in equalities {
                self.assert(equality);
            }
            assert!(self.check_sat(SourceLoc::unknown()).is_sat()?, "无约束变量填值必须保留可满足性");
        }
        Ok(())
    }
}

impl<B: BV> Solver<'_, B> {
    /// 成功时由调用方决定保存点的生存期。冲突、未决和错误均不留下断言。
    pub(crate) fn start_witness_preference(
        &mut self,
        preference: Exp<Sym>,
        check: impl FnOnce(&mut Self) -> Result<bool, ExecError>,
    ) -> Result<Option<SolverTransaction>, ExecError> {
        let tx = self.start_transaction();
        self.assert(preference);
        let result = check(self);
        let stopped = crate::executor::program_control::stopping();
        if matches!(result, Ok(true)) && !stopped {
            return Ok(Some(tx));
        }
        self.rollback_transaction(tx);
        result?;
        if stopped {
            return Err(ExecError::ProgramStopped);
        }
        Ok(None)
    }

    /// 仅用于单个见证的独立求解器或外层事务。返回 false 时仍须按原约束求解。
    pub fn try_witness_preference(&mut self, preference: Option<Exp<Sym>>) -> Result<bool, ExecError> {
        self.try_witness_preference_with(preference, |solver| solver.check_sat(SourceLoc::unknown()).is_sat())
    }

    /// 在断言偏好后由调用方按当前剩余时限检查，超时与其他错误共用回滚路径。
    pub fn try_witness_preference_with(
        &mut self,
        preference: Option<Exp<Sym>>,
        check: impl FnOnce(&mut Self) -> Result<bool, ExecError>,
    ) -> Result<bool, ExecError> {
        let Some(preference) = preference else { return Ok(false) };
        let Some(_) = self.start_witness_preference(preference, check)? else { return Ok(false) };
        self.commit_transaction();
        Ok(true)
    }

    /// 偏好冲突只能撤销偏好，只有原约束不可满足时才返回 false。
    pub fn check_sat_for_witness(&mut self, preference: Option<Exp<Sym>>) -> Result<bool, ExecError> {
        Ok(self.try_witness_preference(preference)? || self.check_sat(SourceLoc::unknown()).is_sat()?)
    }

    /// 利用原生 `check_sat_assuming` 与 `unsat_core`/`unsat_assumptions` 逐轮剥离冲突软假设，
    /// 在单次已验真求解中保持无冲突主偏好成立；次级偏好冲突时优先让位于主偏好，空核直接证明 `BaseUnsat`。
    pub fn try_witness_preferences_core(
        &mut self,
        preferences: &[Exp<Sym>],
        secondary: Option<&Exp<Sym>>,
        max_rounds: usize,
    ) -> Result<WitnessPreferenceOutcome, ExecError> {
        self.query_witness_preferences_core(preferences, secondary, max_rounds, SourceLoc::unknown())
    }

    /// 尝试用满足偏好的完整模型替换已缓存见证。偏好不满足或未证实时保留已认证模型。
    pub fn randomize_witness(&mut self, symbols: &[Sym], seed: u64, path: u64) -> WitnessRandomization {
        assert!(self.has_stashed_model(), "随机化前必须持有已认证的模型");
        let mut symbols = symbols.to_vec();
        symbols.sort_unstable_by_key(|sym| sym.as_u32());
        symbols.dedup();
        let mut state = seed ^ path.rotate_left(17);
        let mut preferences: Vec<_> = symbols
            .into_iter()
            .filter_map(|symbol| {
                assert!(self.decls.contains_key(&symbol), "随机化符号 {symbol} 未在求解器中登记");
                let value = match self.scalar_sort(symbol)? {
                    Ty::Bool => Exp::Bool(draw(&mut state) & 1 != 0),
                    Ty::BitVec(width) => candidate(&mut state, width),
                    Ty::Float(exponent, significand) => Exp::FPUnary(
                        smtlib::FPUnary::FromIEEE(exponent, significand),
                        Box::new(candidate(&mut state, exponent + significand)),
                    ),
                    _ => return None,
                };
                Some(Exp::Eq(Box::new(Exp::Var(symbol)), Box::new(value)))
            })
            .collect();
        for index in (1..preferences.len()).rev() {
            let swap = (draw(&mut state) % (index as u64 + 1)) as usize;
            preferences.swap(index, swap);
        }
        let attempted = preferences.len();
        let mut keep = attempted;
        let mut injected = 0;
        while keep != 0 {
            let assumption = preferences[..keep]
                .iter()
                .cloned()
                .reduce(|left, right| Exp::And(Box::new(left), Box::new(right)))
                .unwrap();
            match self.check_sat_with(&assumption, SourceLoc::unknown()) {
                SmtResult::Sat => {
                    injected = keep;
                    break;
                }
                SmtResult::Unsat => keep /= 2,
                // 这是对代表值的可选偏好。当前求解器始终持有满足原路径的模型。
                SmtResult::Unproven(_) | SmtResult::Error(_) => break,
            }
        }
        assert!(self.has_stashed_model(), "随机偏好不应丢弃已认证的模型");
        WitnessRandomization { seed, attempted, injected }
    }
}

#[cfg(test)]
mod tests;
