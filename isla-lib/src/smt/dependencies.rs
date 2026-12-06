//! 辅助求解只重建可访问输入和断言的传递依赖；原执行保存点不变。
use super::*;

/// 从目标出发同时沿定义和共享符号的前提取闭包。
pub(super) fn connected_partition<T: Copy + Eq + std::hash::Hash>(
    supports: &[Vec<T>],
    mut symbols: HashSet<T, impl std::hash::BuildHasher>,
    mut expand_definition: impl FnMut(T, &mut Vec<T>),
) -> Vec<bool> {
    let mut users = HashMap::<_, Vec<_>>::new();
    let mut keep = vec![false; supports.len()];
    for (index, support) in supports.iter().enumerate() {
        // 无自由符号的断言可能恒假，直接保留。
        keep[index] = support.is_empty();
        for &symbol in support {
            users.entry(symbol).or_default().push(index);
        }
    }
    let mut pending: Vec<_> = symbols.iter().copied().collect();
    let mut reached = Vec::new();
    while let Some(symbol) = pending.pop() {
        expand_definition(symbol, &mut reached);
        for index in users.remove(&symbol).into_iter().flatten() {
            if !std::mem::replace(&mut keep[index], true) {
                reached.extend_from_slice(&supports[index]);
            }
        }
        pending.extend(reached.drain(..).filter(|symbol| symbols.insert(*symbol)));
    }
    keep
}

impl<B: BV> Checkpoint<B> {
    /// 生成不读取历史事件的辅助SMT上下文。调用者须给出所有可访问初始值的符号。
    /// 所有断言和类型/声明保留，只移除无关定义与非SMT历史事件；保留原符号编号空间。
    pub fn smt_for_inputs(&self, inputs: &HashSet<Sym, ahash::RandomState>) -> Self {
        let events = self.trace.as_ref().as_ref().into_iter().flat_map(Trace::events_rev);
        let head = smt_dependencies(events, &mut inputs.clone(), true);
        Checkpoint {
            num: 1,
            next_var: self.next_var,
            trace: Arc::new(Some(
                Trace {
                    checkpoints: 0,
                    head,
                    event_guards: Vec::new(),
                    sealed_head: None,
                    head_prefix: None,
                    projected: None,
                    tail: Arc::new(None),
                }
                .seal(),
            )),
            cycles: 0,
        }
    }

    /// 保留入口约束和反例所用的定义。额外输入事实位于区域后缀的末尾。
    pub(super) fn obligation_slice(&self, bad: &Exp<Sym>, fact_count: usize) -> (Self, [usize; 2], usize) {
        let trace = self.trace.as_ref().as_ref().expect("义务检查点必须有区域后缀");
        let head = trace.head_slice();
        let (body, facts) = head.split_at(head.len() - fact_count);
        let entry_events = || {
            trace
                .head_prefix
                .iter()
                .flat_map(|prefix| prefix.events.iter().rev())
                .chain(trace.tail.as_ref().as_ref().into_iter().flat_map(Trace::events_rev))
        };
        let mut needed = bad.variables();
        let keep_facts = if facts.is_empty() {
            Vec::new()
        } else {
            let mut roots = needed.clone();
            let mut definitions = HashMap::<_, Vec<_>>::new();
            let projected = trace.projected.iter().flat_map(|segment| segment.iter());
            for event in body.iter().chain(projected).chain(entry_events()) {
                match event {
                    Event::Smt(Def::Assert(exp), attrs, _) if attrs.is_abbreviation() => {
                        let (symbol, rhs) = abbreviation_parts(exp);
                        definitions.entry(symbol).or_default().push(rhs);
                    }
                    Event::Smt(Def::Assert(exp), ..) => roots.extend(support(exp)),
                    Event::Smt(Def::DefineConst(sym, exp), ..) => definitions.entry(*sym).or_default().push(exp),
                    _ => (),
                }
            }
            let supports: Vec<_> = facts
                .iter()
                .map(|event| {
                    let Event::Smt(Def::Assert(exp), ..) = event else { unreachable!("输入事实必须是断言") };
                    support(exp).collect::<Vec<_>>()
                })
                .collect();
            // 事实同时引用多个绑定时，把新符号加入同一工作队列，直到无新依赖。
            connected_partition(&supports, roots, |sym, reached| {
                for exp in definitions.remove(&sym).into_iter().flatten() {
                    reached.extend(support(exp));
                }
            })
        };
        let omitted = keep_facts.iter().filter(|&&keep| !keep).count();
        let head = smt_dependencies(
            facts
                .iter()
                .zip(keep_facts)
                .rev()
                .filter_map(|(event, keep)| keep.then_some(event))
                .chain(body.iter().rev()),
            &mut needed,
            false,
        );
        let projected = trace.projected.as_ref().and_then(|segment| {
            segment.select_rev(|event| {
                if let Event::Smt(Def::Assert(exp), attrs, _) = event {
                    if attrs.is_abbreviation() && !needed.contains(&abbreviation_parts(exp).0) {
                        return false;
                    }
                }
                keep_smt_dependency(event, &mut needed, false)
            })
        });
        let tail = smt_dependencies(entry_events(), &mut needed, false);
        let tail_count = tail.len();
        let tail = Arc::new(Some(Trace::from_path_cache_parts(0, tail, Vec::new(), None, Arc::new(None))));
        let mut body = Trace::from_path_cache_parts(1, head, Vec::new(), None, tail);
        body.projected = projected;
        let counts = [body.local_len(), tail_count];
        let trace = Arc::new(Some(body));
        (Checkpoint { num: 2, next_var: self.next_var, trace, cycles: 0 }, counts, omitted)
    }
}

pub(super) fn support(exp: &Exp<Sym>) -> impl Iterator<Item = Sym> + '_ {
    exp.subexpressions().filter_map(|part| match part {
        Exp::Var(sym) | Exp::App(sym, _) => Some(*sym),
        _ => None,
    })
}

fn smt_dependencies<'a, B: BV>(
    events_rev: impl Iterator<Item = &'a Event<B>>,
    needed: &mut HashSet<Sym, ahash::RandomState>,
    keep_declarations: bool,
) -> Vec<Event<B>> {
    // 按逆时间标活，每次引用沿该位置可见的定义向前追溯。
    let mut events: Vec<_> =
        events_rev.filter(|event| keep_smt_dependency(event, needed, keep_declarations)).cloned().collect();
    events.reverse();
    events
}

fn keep_smt_dependency<B>(
    event: &Event<B>,
    needed: &mut HashSet<Sym, ahash::RandomState>,
    keep_declarations: bool,
) -> bool {
    match event {
        Event::Smt(Def::Assert(exp), ..) => {
            exp.collect_variables(needed);
            true
        }
        Event::Smt(Def::DefineConst(sym, exp), ..) if needed.remove(sym) => {
            exp.collect_variables(needed);
            true
        }
        Event::Smt(Def::DeclareConst(sym, _), ..) => keep_declarations || needed.remove(sym),
        // 类型和函数没有常量定义边，保留原声明顺序。
        Event::Smt(Def::DeclareFun(..) | Def::DefineEnum(..), ..) => true,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn obligation_projection_shares_only_live_buffered_definitions() {
        configure_tastic(Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let info = SourceLoc::unknown();
        let mut source = Solver::<B64>::new(&context);
        let input = source.declare_const(Ty::Bool, info);
        source.assert(Exp::Var(input));
        let entry = checkpoint(&mut source);
        source.start_transaction();
        let target = source.define_const(Exp::Var(input), info);
        let unused = source.define_const(Exp::Not(Box::new(Exp::Var(input))), info);
        let events = &source.transaction_events;
        let projected = error_snapshot::SnapshotBlocks::default().project(events, &[true, true]);
        let mut trace = Trace::new();
        trace.checkpoints = entry.num;
        trace.projected = projected;
        trace.tail = entry.trace;
        let point =
            Checkpoint { num: entry.num + 1, next_var: source.next_var, trace: Arc::new(Some(trace)), cycles: 0 };
        let (slice, [body, _], omitted) = point.obligation_slice(&Exp::Var(target), 0);
        assert_eq!(omitted, 0);
        assert_eq!(body, 1, "出口片应只保留依赖的定义");
        let trace = slice.trace.as_ref().as_ref().unwrap();
        let retained = trace.head_events().next().unwrap();
        assert!(std::ptr::eq(retained, events[0].as_ref()), "出口重放必须共享原缓冲定义的载荷");
        assert!(!trace.head_events().any(|event| event.defines() == Some(unused)));
        let mut verifier = Solver::<B64>::from_arm_checkpoint(&context, slice);
        assert_eq!(verifier.check_sat_with(&Exp::Not(Box::new(Exp::Var(target))), info), Unsat);
        assert_eq!(verifier.check_sat_with(&Exp::Var(target), info), Sat);
    }

    #[test]
    fn dependency_slice_keeps_input_aliases_and_every_assertion() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut source = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = source.declare_bitvector(8, loc);
        let checked =
            source.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(1, 8)))), loc);
        let alias =
            source.define_bitvector(Exp::Bvadd(Box::new(Exp::Var(x)), Box::new(Exp::Bits64(B64::new(3, 8)))), loc);
        let unused = source.define_bitvector(Exp::Bvmul(Box::new(Exp::Var(x)), Box::new(Exp::Var(alias))), loc);
        source.assert_eq(Exp::Var(checked), Exp::Bits64(B64::new(7, 8)));
        source.add_event(Event::WriteReg(Name::from_u32(91), vec![], Val::Symbolic(unused)));
        let full = checkpoint(&mut source);
        let isolated = full.smt_for_inputs(&Val::<B64>::Symbolic(alias).symbolic_variables());
        let events = isolated.trace().as_ref().unwrap().to_vec();
        assert!(!events
            .iter()
            .any(|event| matches!(event, Event::Smt(Def::DefineConst(sym, _), _, _) if *sym==unused)));
        assert!(events.iter().all(|event| matches!(event, Event::Smt(..))));
        let helper_ctx = Context::new(Config::new());
        let mut helper = Solver::from_checkpoint(&helper_ctx, isolated.clone());
        assert!(helper.is_sail_bitvector(alias));
        assert_eq!(helper.check_sat(loc), SmtResult::Sat);
        assert_eq!(
            helper.check_sat_with(&Exp::Neq(Box::new(Exp::Var(alias)), Box::new(Exp::Bits64(B64::new(9, 8)))), loc),
            SmtResult::Unsat
        );
        helper.assert_eq(Exp::Var(alias), Exp::Bits64(B64::new(10, 8)));
        let combined = full.with_suffix_from(&isolated, &checkpoint(&mut helper));
        assert!(combined.trace().as_ref().unwrap().to_vec().iter().any(|event| matches!(event, Event::WriteReg(..))));
        let final_ctx = Context::new(Config::new());
        let mut final_solver = Solver::from_checkpoint(&final_ctx, combined);
        assert_eq!(final_solver.check_sat(loc), SmtResult::Unsat);
    }

    #[test]
    fn dependency_slice_keeps_definitions_used_only_by_constraints() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut source = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let x = source.declare_const(Ty::Bool, loc);
        let required = source.define_const(Exp::Not(Box::new(Exp::Var(x))), loc);
        let unused = source.define_const(Exp::Var(x), loc);
        source.assert(Exp::Var(required));
        let slice = checkpoint(&mut source).smt_for_inputs(&Default::default());
        assert!(!slice
            .trace()
            .as_ref()
            .unwrap()
            .to_vec()
            .iter()
            .any(|event| matches!(event, Event::Smt(Def::DefineConst(sym, _), _, _) if *sym==unused)));
        let other = Context::new(Config::new());
        let mut replay = Solver::from_checkpoint(&other, slice);
        assert_eq!(replay.check_sat_with(&Exp::Var(x), loc), SmtResult::Unsat);
    }
}

#[test]
fn shared_context_replay_preserves_independent_constraints_and_values() {
    use crate::bitvector::b64::B64;
    configure_tastic(Tactic::Qfaufbv);
    let ctx = Context::new(Config::new());
    let mut original = Solver::<B64>::new(&ctx);
    let loc = SourceLoc::unknown();
    let input = original.declare_bitvector(8, loc);
    let value =
        original.define_bitvector(Exp::Bvxor(Box::new(Exp::Var(input)), Box::new(Exp::Bits64(B64::new(0xA5, 8)))), loc);
    original.assert_eq(Exp::Var(input), Exp::Bits64(B64::new(0x42, 8)));
    let cp = checkpoint(&mut original);
    let mut replay = Solver::from_checkpoint(original.context(), cp);
    assert_eq!(original.decls[&value].ast().z3_ast, replay.decls[&value].ast().z3_ast);
    replay.assert_eq(Exp::Var(input), Exp::Bits64(B64::new(0x43, 8)));
    assert_eq!(replay.check_sat(loc), SmtResult::Unsat);
    assert_eq!(original.check_sat(loc), SmtResult::Sat);
    assert_eq!(Model::new(&original).get_var(value).unwrap().unwrap_exp(), Exp::Bits64(B64::new(0xE7, 8)));
}
