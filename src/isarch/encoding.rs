use super::is_mapping_rejection;
use super::target::InstructionCodec;
use isla_lib::bitvector::BV;
use isla_lib::error::{ExecError, SmtError};
use isla_lib::executor::stats::solver_failures::is_solver_failure;
use isla_lib::executor::{execute_ir_function_with_checkpoint_and_limits, Run, TaskState};
use isla_lib::ir::{Bindings, SharedState, UVal, Val};
use isla_lib::log;
use isla_lib::primop_util::length_bits;
use isla_lib::register::RegisterBindings;
use isla_lib::smt::{checkpoint, Checkpoint, Config, Context, SmtResult, Solver};
use isla_lib::source_loc::SourceLoc;
use std::sync::Mutex;

pub(super) struct Encoded<B> {
    pub value: Val<B>,
    pub width: u32,
    pub checkpoint: Checkpoint<B>,
}

struct MappingPaths<B> {
    encoded: Vec<Encoded<B>>,
    rejected: Vec<Checkpoint<B>>,
    error: Option<ExecError>,
}

/// 编码分支在保留定义的辅助上下文中探索，终态先在完整执行约束下验证。
fn mapping_paths<B: BV>(
    function_name: &str,
    instruction: &Val<B>,
    shared_state: &SharedState<B>,
    pre_regs: &RegisterBindings<B>,
    lets: &Bindings<B>,
    start: Checkpoint<B>,
    execution: &Checkpoint<B>,
    width_execution: &Checkpoint<B>,
    isolated: &Checkpoint<B>,
) -> Result<MappingPaths<B>, ExecError> {
    let paths = Mutex::new(MappingPaths { encoded: Vec::new(), rejected: Vec::new(), error: None });
    execute_ir_function_with_checkpoint_and_limits(
        function_name,
        &[instruction.clone()],
        shared_state,
        pre_regs,
        lets,
        &paths,
        &|_, _, result, shared_state, mut solver, paths| {
            if let Err((error, frame)) = &result {
                if is_solver_failure(error)
                    || matches!(
                        error,
                        ExecError::ProgramStopped | ExecError::Smt(SmtError::ProgramStopped) | ExecError::Unproven(_)
                    )
                {
                    frame.configure_timeout_smt_dump(error, shared_state);
                    let mut paths = paths.lock().expect("编码收集器锁中毒");
                    if paths.error.is_none() {
                        paths.error = Some(error.clone());
                    }
                    return;
                }
            }
            let frame = match &result {
                Ok((_, frame)) | Err((_, frame)) => frame,
            };
            if frame.has_sampled_branch() {
                let mut paths = paths.lock().expect("编码收集器锁中毒");
                if paths.error.is_none() {
                    paths.error = Some(ExecError::Unreachable(format!("{} 编码阶段发生符号分支采样", function_name)));
                }
                return;
            }
            // Dead 已在辅助域不可满足；完整执行域是它的子集。
            if matches!(&result, Ok((Run::Dead, _))) {
                return;
            }
            let rejected = matches!(&result, Err((error, frame))
                if is_mapping_rejection(function_name, error, frame, shared_state));
            let candidate = checkpoint(&mut solver);
            // 拒绝域会交给下一宽度。只有该宽度的候选终态需要满足它的入口约束。
            let base = if rejected { execution } else { width_execution };
            let combined = base.with_suffix_from(isolated, &candidate);
            let ctx = Context::new(Config::new());
            // 可满足性只依赖断言，不需要为它重建未参与约束的终态运算。
            // 返回给最终状态求值的combined仍保留完整执行定义和事件。
            let mut verified = Solver::from_checkpoint(&ctx, combined.smt_for_inputs(&Default::default()));
            let viability = match verified.check_candidate_sat(SourceLoc::unknown()) {
                None | Some(SmtResult::Sat) => Ok(()),
                Some(SmtResult::Unsat) => return,
                Some(SmtResult::Unproven(error)) => Err(ExecError::Unproven(error)),
                Some(SmtResult::Error(error)) => Err(ExecError::Smt(error)),
            };
            if let Err(error) = viability {
                let mut paths = paths.lock().expect("编码收集器锁中毒");
                if paths.error.is_none() {
                    paths.error = Some(error);
                }
                return;
            }
            let outcome = match result {
                Ok((Run::Dead, _)) => unreachable!("Dead 已在辅助域提前过滤"),
                Ok((Run::Finished(Val::Poison), frame)) => Err(ExecError::Unreachable(format!(
                    "{} {}",
                    function_name,
                    super::poison_diagnostic(&frame, shared_state)
                ))),
                Ok((Run::Finished(value), _)) => length_bits(&value, &mut solver, SourceLoc::unknown())
                    .map(|width| Some(Encoded { value, width, checkpoint: combined })),
                Ok((Run::Exit | Run::Suspended, _)) => {
                    Err(ExecError::Unreachable(format!("{} 未正常返回编码", function_name)))
                }
                Err((error, frame)) => {
                    if rejected {
                        paths.lock().expect("编码收集器锁中毒").rejected.push(candidate);
                        Ok(None)
                    } else {
                        frame.configure_timeout_smt_dump(&error, shared_state);
                        Err(error)
                    }
                }
            };
            let mut paths = paths.lock().expect("编码收集器锁中毒");
            match outcome {
                Ok(Some(encoding)) => paths.encoded.push(encoding),
                Ok(None) => (),
                Err(error) if paths.error.is_none() => paths.error = Some(error),
                Err(_) => (),
            }
        },
        start,
        None,
        TaskState::new().for_validation(),
    );
    let mut paths = paths.into_inner().expect("编码收集器锁中毒");
    match paths.error.take() {
        Some(error) => Err(error),
        None => Ok(paths),
    }
}

pub(super) fn encoding_paths<'a, 'ir: 'a, B: BV + 'a>(
    codecs: &[InstructionCodec],
    instruction: &Val<B>,
    shared_state: &SharedState<B>,
    lets: &Bindings<B>,
    execution: &Checkpoint<B>,
    entry: impl Fn(u32) -> (&'a RegisterBindings<'ir, B>, &'a Checkpoint<B>),
) -> Result<Vec<Encoded<B>>, ExecError> {
    let mut inputs = instruction.symbolic_variables();
    for codec in codecs {
        let (pre_regs, _) = entry(codec.width);
        for (_, reg) in pre_regs.iter() {
            reg.collect_symbolic_variables(&mut inputs);
        }
    }
    for value in lets.values() {
        if let UVal::Init(value) = value {
            value.collect_symbolic_variables(&mut inputs);
        }
    }
    // 辅助编码从这些初始值出发；不重建只供最终状态使用的数学定义。
    let isolated = execution.with_instruction_assertions(instruction).smt_for_inputs(&inputs);
    isla_lib::log!(
        isla_lib::log::VERBOSE,
        format!(
            "SMT_REPLAY_SCOPE {}",
            serde_json::json!({"phase":"encoding", "full_events":execution.trace().as_ref().map(|t|t.to_vec().len()).unwrap_or(0),"retained_events":isolated.trace().as_ref().map(|t|t.to_vec().len()).unwrap_or(0),"normal_simplification":true,"final_context_reused":true})
        )
    );
    assert!(!codecs.is_empty(), "目标必须提供编码入口");
    let mut encoded = Vec::new();
    let mut pending = vec![isolated.clone()];
    // 编码按目标声明的顺序尝试，只有正常拒绝域继续到下一入口。
    for codec in codecs {
        let (pre_regs, width_execution) = entry(codec.width);
        let mut rejected = Vec::new();
        for start in pending {
            let paths = mapping_paths(
                codec.encoder,
                instruction,
                shared_state,
                pre_regs,
                lets,
                start,
                execution,
                width_execution,
                &isolated,
            )?;
            assert!(
                paths.encoded.iter().all(|encoding| encoding.width == codec.width),
                "编码器返回位宽与入口声明不一致"
            );
            encoded.extend(paths.encoded);
            rejected.extend(paths.rejected);
        }
        pending = rejected;
    }
    Ok(encoded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::target::riscv::INSTRUCTION_CODECS;
    use isla_lib::bitvector::b64::B64;
    use isla_lib::ir::ExitCause;
    use isla_lib::ir::{Def, Exp, IRTypeInfo, Instr, Loc, Name, SharedState, Symtab, Ty, UVal, RETURN};
    use isla_lib::ir::{CURRENT_EXCEPTION, HAVE_EXCEPTION, THROW_LOCATION};
    use isla_lib::smt::smtlib::{self, Exp as SmtExp};
    use isla_lib::smt::Tactic;
    use std::collections::HashSet;

    #[test]
    fn nested_encoding_propagates_program_stop() {
        let thread = std::thread::current();
        let args = ["--exact", thread.name().unwrap(), "--nocapture"];
        if !std::env::args().skip(1).eq(args) {
            let child = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
            assert!(
                child.status.success(),
                "{}{}",
                String::from_utf8_lossy(&child.stdout),
                String::from_utf8_lossy(&child.stderr),
            );
            return;
        }
        use isla_lib::executor::program_control::{self, CheckScope, ProgramControl};
        use std::time::{Duration, Instant};

        isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
        let mut symtab = Symtab::new();
        let encoder = symtab.intern(INSTRUCTION_CODECS[0].encoder);
        let arg = symtab.intern("zargument");
        let defs: Vec<Def<Name, B64>> = vec![
            Def::Val(encoder, vec![Ty::Unit], Ty::Bits(32)),
            Def::Fn(
                encoder,
                vec![arg],
                vec![
                    Instr::PrimopUnary(
                        Loc::Id(RETURN),
                        |value, _, _| {
                            if program_control::stopping() {
                                return Err(ExecError::ProgramStopped);
                            }
                            Ok(value)
                        },
                        Exp::Bits(B64::new(0x13, 32)),
                        SourceLoc::unknown(),
                    ),
                    Instr::End,
                ],
            ),
        ];
        let shared = SharedState::new(
            symtab,
            &defs,
            IRTypeInfo::new(&defs),
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let regs = RegisterBindings::new();
        let lets = Bindings::default();
        let base = Checkpoint::new();
        let encode = || encoding_paths(&INSTRUCTION_CODECS[..1], &Val::Unit, &shared, &lets, &base, |_| (&regs, &base));
        let mut control = ProgramControl::install();
        let limit = Duration::from_secs(1);
        control.set_timeout(Instant::now() - limit, limit);
        assert_eq!(encode().unwrap().len(), 1);
        {
            let _checks = CheckScope::enter(true);
            assert!(matches!(encode(), Err(ExecError::ProgramStopped)));
            assert!(program_control::stopping());
        }
        assert!(!program_control::stopping());
    }

    #[test]
    fn encoding_poison_preserves_sail_exception_and_source() {
        isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
        let loc = SourceLoc::unknown();
        let mut symtab = Symtab::new();
        let normal = symtab.intern("zencdec_forwards");
        let arg = symtab.intern("zargument");
        let defs: Vec<Def<Name, B64>> = vec![
            Def::Val(normal, vec![Ty::Unit], Ty::Bits(32)),
            Def::Fn(
                normal,
                vec![arg],
                vec![
                    Instr::Copy(Loc::Id(HAVE_EXCEPTION), Exp::Bool(true), loc),
                    Instr::Copy(Loc::Id(CURRENT_EXCEPTION), Exp::String("非法架构".to_string()), loc),
                    Instr::Copy(Loc::Id(THROW_LOCATION), Exp::String("core/types.sail:61".to_string()), loc),
                    Instr::Arbitrary,
                ],
            ),
        ];
        let shared = SharedState::new(
            symtab,
            &defs,
            IRTypeInfo::new(&defs),
            HashSet::new(),
            HashSet::new(),
            HashSet::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let lets = Bindings::from_iter([
            (HAVE_EXCEPTION, UVal::Init(Val::Bool(false))),
            (CURRENT_EXCEPTION, UVal::Init(Val::String(String::new()))),
            (THROW_LOCATION, UVal::Init(Val::String(String::new()))),
        ]);
        let base = Checkpoint::new();
        let regs = RegisterBindings::new();
        let error = encoding_paths(INSTRUCTION_CODECS, &Val::Unit, &shared, &lets, &base, |_| (&regs, &base))
            .err()
            .unwrap()
            .to_string();
        assert!(error.contains("current_exception"), "{error}");
        assert!(error.contains("core/types.sail:61"), "{error}");
        assert!(error.contains("非法架构"), "{error}");
    }

    #[test]
    fn nested_generated_mapping_rejects_only_its_partial_domain() {
        isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
        let loc = SourceLoc::unknown();
        for mode in 0..6 {
            let mut symtab = Symtab::new();
            let normal = symtab.intern("zencdec_forwards");
            let compressed = symtab.intern("zencdec_compressed_forwards");
            let helper = symtab.intern(if mode == 2 { "zordinary_helper" } else { "zfield_forwards" });
            let companion =
                symtab.intern(if mode == 2 { "zordinary_helper_infallible" } else { "zfield_forwards_infallible" });
            let bridge = symtab.intern("zordinary_guard");
            let arg = symtab.intern("zargument");
            let condition = symtab.intern("zcondition");
            let helper_body = vec![
                Instr::Decl(condition, Ty::Bool, loc),
                Instr::PrimopBinary(
                    Loc::Id(condition),
                    isla_lib::primop::binary_primops::<B64>()["neq_bits"],
                    Exp::Id(arg),
                    Exp::Bits(B64::new(0, 2)),
                    loc,
                ),
                Instr::Jump(Exp::Id(condition), 5, loc),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x13, 32)), loc),
                Instr::End,
                Instr::PrimopBinary(
                    Loc::Id(condition),
                    isla_lib::primop::binary_primops::<B64>()["neq_bits"],
                    Exp::Id(arg),
                    Exp::Bits(B64::new(1, 2)),
                    loc,
                ),
                Instr::Jump(Exp::Id(condition), 9, loc),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x93, 32)), loc),
                Instr::End,
                Instr::Exit(if mode == 3 { ExitCause::AssertionFailure } else { ExitCause::MatchFailure }, loc),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0, 32)), loc),
                Instr::End,
            ];
            let mut defs: Vec<Def<Name, B64>> = vec![
                Def::Val(helper, vec![Ty::Bits(2)], Ty::Bits(32)),
                Def::Fn(helper, vec![arg], helper_body),
                Def::Val(normal, vec![Ty::Bits(2)], Ty::Bits(32)),
                Def::Fn(
                    normal,
                    vec![arg],
                    vec![
                        Instr::Call(
                            Loc::Id(RETURN),
                            false,
                            if mode == 4 { bridge } else { helper },
                            vec![Exp::Id(arg)],
                            loc,
                        ),
                        Instr::End,
                    ],
                ),
                Def::Val(compressed, vec![Ty::Bits(2)], Ty::Bits(16)),
                Def::Fn(
                    compressed,
                    vec![arg],
                    vec![
                        Instr::Exit(ExitCause::MatchFailure, loc),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0, 16)), loc),
                        Instr::End,
                    ],
                ),
            ];
            if mode != 1 {
                defs.extend([
                    Def::Val(companion, vec![Ty::Bits(if mode == 5 { 3 } else { 2 })], Ty::Bits(32)),
                    Def::Fn(
                        companion,
                        vec![arg],
                        vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x13, 32)), loc), Instr::End],
                    ),
                ]);
            }
            if mode == 4 {
                defs.extend([
                    Def::Val(bridge, vec![Ty::Bits(2)], Ty::Bits(32)),
                    Def::Fn(
                        bridge,
                        vec![arg],
                        vec![Instr::Call(Loc::Id(RETURN), false, helper, vec![Exp::Id(arg)], loc), Instr::End],
                    ),
                ]);
            }
            let shared = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let input = solver.declare_bitvector(2, loc);
            let base = checkpoint(&mut solver);
            let regs = RegisterBindings::new();
            let result =
                encoding_paths(INSTRUCTION_CODECS, &Val::Symbolic(input), &shared, &Bindings::default(), &base, |_| {
                    (&regs, &base)
                });
            if !matches!(mode, 0 | 3) {
                assert!(matches!(result, Err(ExecError::MatchFailure(..))), "普通函数／缺少生成配对证据的错误必须传播");
                continue;
            }
            let paths = result.expect("嵌套Sail mapping的默认拒绝不得抹掉合法编码");
            assert_eq!(paths.len(), 2);
            let mut encoded = HashSet::new();
            for Encoded { value, checkpoint: cp, .. } in paths {
                let Val::Bits(bits) = value else { panic!("编码必须为位串") };
                encoded.insert(bits.lower_u64());
                let expected = if bits.lower_u64() == 0x13 { 0 } else { 1 };
                let mut checked = Solver::from_checkpoint(&ctx, cp);
                assert_eq!(
                    checked.check_sat_with(
                        &SmtExp::Not(Box::new(SmtExp::Eq(
                            Box::new(SmtExp::Var(input)),
                            Box::new(smtlib::bits64(expected, 2))
                        ))),
                        loc
                    ),
                    SmtResult::Unsat
                );
            }
            assert_eq!(encoded, HashSet::from([0x13, 0x93]));
        }
    }

    #[test]
    fn isolated_candidates_keep_only_full_execution_feasible_encodings() {
        use isla_lib::smt::{enable_native_check_count, native_check_count};

        let thread = std::thread::current();
        let args = ["--exact", thread.name().unwrap(), "--nocapture"];
        if !std::env::args().skip(1).eq(args) {
            let child = std::process::Command::new(std::env::current_exe().unwrap()).args(args).output().unwrap();
            assert!(
                child.status.success(),
                "{}{}",
                String::from_utf8_lossy(&child.stdout),
                String::from_utf8_lossy(&child.stderr)
            );
            return;
        }
        enable_native_check_count();
        isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
        let loc = SourceLoc::unknown();
        for mode in 0..3 {
            let rejected = mode == 1;
            let unreachable_error = mode == 2;
            let mut symtab = Symtab::new();
            let normal = symtab.intern("zencdec_forwards");
            let compressed = symtab.intern("zencdec_compressed_forwards");
            let arg = symtab.intern("zargument");
            let mut normal_body = vec![
                Instr::Jump(Exp::Id(arg), 3, loc),
                Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x13, 32)), loc),
                Instr::End,
            ];
            if rejected {
                normal_body.extend([
                    Instr::Exit(ExitCause::MatchFailure, loc),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0, 32)), loc),
                    Instr::End,
                ]);
            } else if unreachable_error {
                normal_body.push(Instr::Exit(ExitCause::AssertionFailure, loc));
            } else {
                normal_body.extend([Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x93, 32)), loc), Instr::End]);
            }
            let defs: Vec<Def<Name, B64>> = vec![
                Def::Val(normal, vec![Ty::Bool], Ty::Bits(32)),
                Def::Fn(normal, vec![arg], normal_body),
                Def::Val(compressed, vec![Ty::Bool], Ty::Bits(16)),
                Def::Fn(
                    compressed,
                    vec![arg],
                    vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(1, 16)), loc), Instr::End],
                ),
            ];
            let shared = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let condition = solver.declare_const(smtlib::Ty::Bool, loc);
            let next_pc = solver.declare_bitvector(64, loc);
            let sequential = |bytes: u64| smtlib::bits64(0x80001000 + bytes, 64);
            solver.assert_eq(SmtExp::Var(next_pc), sequential(if rejected { 2 } else { 4 }));
            if unreachable_error {
                solver.assert(SmtExp::Not(Box::new(SmtExp::Var(condition))));
            } else {
                solver.assert(SmtExp::Var(condition));
            }
            let execution = checkpoint(&mut solver);
            let input = Val::Symbolic(condition);
            let isolated = execution.with_instruction_assertions(&Val::Unit);
            if !unreachable_error {
                let all_normal = mapping_paths(
                    "zencdec_forwards",
                    &input,
                    &shared,
                    &RegisterBindings::new(),
                    &Bindings::default(),
                    isolated.clone(),
                    &isolated,
                    &isolated,
                    &isolated,
                )
                .unwrap();
                assert_eq!(all_normal.encoded.len(), if rejected { 1 } else { 2 });
                assert_eq!(all_normal.rejected.len(), if rejected { 1 } else { 0 });
            }

            let regs = RegisterBindings::new();
            let before = native_check_count();
            let baseline =
                encoding_paths(INSTRUCTION_CODECS, &input, &shared, &Bindings::default(), &execution, |_| {
                    (&regs, &execution)
                })
                .unwrap();
            let baseline_checks = native_check_count() - before;
            assert!(baseline_checks > 0);
            let base_32 =
                execution.with_assertion(SmtExp::Eq(Box::new(SmtExp::Var(next_pc)), Box::new(sequential(4))), loc);
            let base_16 =
                execution.with_assertion(SmtExp::Eq(Box::new(SmtExp::Var(next_pc)), Box::new(sequential(2))), loc);
            let before = native_check_count();
            let result =
                encoding_paths(INSTRUCTION_CODECS, &input, &shared, &Bindings::default(), &execution, |width| {
                    (&regs, if width == 32 { &base_32 } else { &base_16 })
                })
                .unwrap();
            assert!(native_check_count() - before <= baseline_checks);
            assert_eq!(baseline.len(), result.len());
            if mode == 0 {
                assert!(encoding_paths(
                    &INSTRUCTION_CODECS[..1],
                    &input,
                    &shared,
                    &Bindings::default(),
                    &execution,
                    |_| { (&regs, &base_16) }
                )
                .unwrap()
                .is_empty());
            }
            assert_eq!(result.len(), 1);
            let expected = if rejected {
                B64::new(1, 16)
            } else if unreachable_error {
                B64::new(0x13, 32)
            } else {
                B64::new(0x93, 32)
            };
            assert!(matches!(&result[0].value, Val::Bits(bits) if *bits == expected));
            let mut verified = Solver::from_checkpoint(&ctx, result.into_iter().next().unwrap().checkpoint);
            assert_eq!(verified.check_sat(loc), SmtResult::Sat);
        }
    }

    #[test]
    fn instruction_guard_prunes_auxiliary_candidates_but_keeps_state_variants() {
        for from_let in [false, true] {
            isla_lib::smt::configure_tastic(Tactic::Qfaufbv);
            let loc = SourceLoc::unknown();
            let mut symtab = Symtab::new();
            let normal = symtab.intern("zencdec_forwards");
            let compressed = symtab.intern("zencdec_compressed_forwards");
            let arg = symtab.intern("zargument");
            let state_reg = symtab.intern("zstate");
            let defs: Vec<Def<Name, B64>> = vec![
                if from_let {
                    Def::Let(vec![(state_reg, Ty::Bool)], vec![])
                } else {
                    Def::Register(state_reg, Ty::Bool, vec![])
                },
                Def::Val(normal, vec![Ty::Bool], Ty::Bits(32)),
                Def::Fn(
                    normal,
                    vec![arg],
                    vec![
                        Instr::Jump(Exp::Id(arg), 3, loc),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x13, 32)), loc),
                        Instr::End,
                        Instr::Jump(Exp::Id(state_reg), 6, loc),
                        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x93, 32)), loc),
                        Instr::End,
                        Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(0x113, 32)), loc),
                        Instr::End,
                    ],
                ),
                Def::Val(compressed, vec![Ty::Bool], Ty::Bits(16)),
                Def::Fn(
                    compressed,
                    vec![arg],
                    vec![Instr::Copy(Loc::Id(RETURN), Exp::Bits(B64::new(1, 16)), loc), Instr::End],
                ),
            ];
            let shared = SharedState::new(
                symtab,
                &defs,
                IRTypeInfo::new(&defs),
                HashSet::new(),
                HashSet::new(),
                HashSet::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            );
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let op = solver.declare_const(smtlib::Ty::Bool, loc);
            let state_input = solver.declare_const(smtlib::Ty::Bool, loc);
            let state = solver.define_const(SmtExp::Not(Box::new(SmtExp::Var(state_input))), loc);
            solver.assert(SmtExp::Var(op));
            let full = checkpoint(&mut solver);
            let instruction = Val::Symbolic(op);
            let mut regs = RegisterBindings::new();
            let mut lets = Bindings::default();
            if from_let {
                lets.insert(state_reg, UVal::Init(Val::Symbolic(state)));
            } else {
                regs.insert(state_reg, false, UVal::Init(Val::Symbolic(state)));
            }
            let baseline = full.with_instruction_assertions(&Val::Unit);
            let all = mapping_paths(
                "zencdec_forwards",
                &instruction,
                &shared,
                &regs,
                &lets,
                baseline.clone(),
                &baseline,
                &baseline,
                &baseline,
            )
            .unwrap();
            assert_eq!(all.encoded.len(), 3, "旧辅助域包含与原指令guard冲突的分支");
            let isolated = full.with_instruction_assertions(&instruction);
            let candidates = mapping_paths(
                "zencdec_forwards",
                &instruction,
                &shared,
                &regs,
                &lets,
                isolated.clone(),
                &isolated,
                &isolated,
                &isolated,
            )
            .unwrap();
            assert_eq!(candidates.encoded.len(), 2);
            let result =
                encoding_paths(INSTRUCTION_CODECS, &instruction, &shared, &lets, &full, |_| (&regs, &full)).unwrap();
            assert_eq!(result.len(), 2);
            let values: HashSet<_> = result
                .into_iter()
                .map(|encoding| match encoding.value {
                    Val::Bits(bits) => bits.lower_u64(),
                    other => panic!("预期编码位串，得到 {other:?}"),
                })
                .collect();
            assert_eq!(values, HashSet::from([0x93, 0x113]));
        }
    }
}
