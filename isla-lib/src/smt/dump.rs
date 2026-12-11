//! SMT timeout 诊断 dump 的构造与 SMT-LIB2 文本生成。

use std::convert::TryInto;
use std::ffi::{CStr, CString};
use std::sync::Arc;

use libc::c_int;
use z3_sys::*;

use super::smtlib::Exp;
use super::{Ast, Checkpoint, Config, Context, Solver, Sym, Trace, WitnessPool};
use crate::bitvector::BV;
use crate::ir::{Name, SharedState};
use crate::timeout::{SmtDumpNames, SmtDumpSource, TimeoutSmtDump};
use crate::zencode;

pub(super) enum Z3SymbolNamer {
    Integer,
    Smtlib2(SmtDumpNames),
}

impl Z3SymbolNamer {
    pub(super) fn symbol(&self, ctx: &Context, symbol: Sym) -> Z3_symbol {
        match self {
            Z3SymbolNamer::Integer => unsafe { Z3_mk_int_symbol(ctx.z3_ctx, symbol.id as c_int) },
            Z3SymbolNamer::Smtlib2(names) => {
                let name = CString::new(names.symbol_name(symbol.id)).unwrap();
                unsafe { Z3_mk_string_symbol(ctx.z3_ctx, name.as_ptr()) }
            }
        }
    }

    pub(super) fn decode_symbol(&self, ctx: &Context, name: Z3_symbol) -> Option<Sym> {
        let z3 = ctx.z3_ctx;
        let kind = unsafe { Z3_get_symbol_kind(z3, name) };
        let id = match (self, kind) {
            (Self::Integer, SymbolKind::Int) => u32::try_from(unsafe { Z3_get_symbol_int(z3, name) }).ok()?,
            (Self::Smtlib2(names), SymbolKind::String) => {
                let text = unsafe { CStr::from_ptr(Z3_get_symbol_string(z3, name)) }.to_str().ok()?;
                let id = text.rsplit_once("__s").map(|(_, id)| id).or_else(|| text.strip_prefix("isla_s"))?;
                let id = id.parse().ok()?;
                if names.symbol_name(id) != text {
                    return None;
                }
                id
            }
            _ => return None,
        };
        Some(Sym::from_u32(id))
    }

    pub(super) fn enum_sort(&self, ctx: &Context, name: Name) -> Z3_symbol {
        match self {
            Z3SymbolNamer::Integer => unsafe { Z3_mk_int_symbol(ctx.z3_ctx, name.as_u32() as c_int) },
            Z3SymbolNamer::Smtlib2(names) => {
                let name = CString::new(names.enum_sort_name(name.as_u32())).unwrap();
                unsafe { Z3_mk_string_symbol(ctx.z3_ctx, name.as_ptr()) }
            }
        }
    }

    pub(super) fn enum_member(
        &self,
        ctx: &Context,
        enum_name: Name,
        member: usize,
        generated_symbol: Sym,
    ) -> Z3_symbol {
        match self {
            Z3SymbolNamer::Integer => unsafe { Z3_mk_int_symbol(ctx.z3_ctx, generated_symbol.id as c_int) },
            Z3SymbolNamer::Smtlib2(names) => {
                let name =
                    CString::new(names.enum_member_name(enum_name.as_u32(), member, generated_symbol.id)).unwrap();
                unsafe { Z3_mk_string_symbol(ctx.z3_ctx, name.as_ptr()) }
            }
        }
    }
}

impl Context {
    fn new_smtlib2_dump(cfg: Config) -> Self {
        let context = Context::new(cfg);
        unsafe { Z3_set_ast_print_mode(context.z3_ctx, AstPrintMode::SmtLib2Compliant) };
        context
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    fn from_checkpoint_for_smtlib2_dump(
        ctx: &'ctx Context,
        Checkpoint { num, next_var, trace, .. }: Checkpoint<B>,
        names: SmtDumpNames,
    ) -> Self {
        let mut solver = Self::new_with_symbol_namer(ctx, Z3SymbolNamer::Smtlib2(names), None, false);
        solver.replay(num, trace, false).unwrap();
        solver.next_var = next_var;
        solver
    }

    pub(super) fn checkpoint_snapshot(&self) -> Checkpoint<B> {
        // 诊断快照不能只复制已发布的迹：事务内查询还使用缓冲断言和活动臂条件。
        // 条件放在定义之后，允许旧臂作用域引用同一保存点内刚声明的符号。
        let mut head = self.trace.head.clone();
        let mut memory_events = self.trace.unsealed_head_memory_events()
            + self.trace.tail.as_ref().as_ref().map_or(0, |tail| tail.memory_events);
        head.extend(self.transaction_events.iter().map(|event| {
            memory_events += usize::from(event.is_memory_read_or_write());
            event.as_ref().clone()
        }));
        head.extend(self.transaction_conditions.iter().cloned().map(|condition| {
            super::Event::Smt(super::Def::Assert(condition), super::DefAttrs::default(), super::SourceLoc::unknown())
        }));
        let trace = Arc::new(Some(
            Trace {
                checkpoints: self.trace.checkpoints,
                head,
                event_guards: self.trace.event_guards.clone(),
                sealed_head: None,
                head_prefix: None,
                projected: None,
                tail: self.trace.tail.clone(),
                memory_events,
            }
            .seal(),
        ));
        Checkpoint {
            num: self.trace.checkpoints + 1,
            next_var: self.next_var,
            trace,
            cycles: self.cycles,
            witnesses: WitnessPool::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::ir::{Name, SharedState, Symtab};
    use crate::smt::smtlib::{Def::*, Exp::*, Ty};
    use crate::smt::{checkpoint, EnumMember};
    use crate::source_loc::SourceLoc;

    #[test]
    fn checkpoint_dump_preserves_temporary_assumption_as_replayable_command() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let var = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let checkpoint = checkpoint(&mut solver);
        let dump = timeout_dump_from_checkpoint(checkpoint, SmtDumpRequest::CheckSatWith(Var(var)));

        assert!(!dump.is_materialized());
        let text = dump.materialize().unwrap();
        assert!(text.contains("check-sat"), "unexpected SMT2 dump:\n{}", text);
        assert!(text.contains("declare-fun"), "unexpected SMT2 dump:\n{}", text);
        assert!(text.contains("assert"), "temporary assumption missing from SMT2 dump:\n{}", text);
    }

    #[cfg(feature = "smt-thread-interrupt")]
    #[test]
    fn native_dump_replays_assertions_and_assumptions_together() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let enumeration = solver.get_enum(Name::from_u32(2097), 5);
        let symbol = solver.declare_const(Ty::Enum(enumeration), SourceLoc::unknown());
        let equals = Eq(Box::new(Var(symbol)), Box::new(Enum(enumeration.first_member())));
        solver.assert(equals.clone());
        let assumption = solver.translate_exp(&Not(Box::new(equals)));
        let text = unsafe { native_solver_smt2(ctx.z3_ctx, solver.z3_solver, &[assumption.z3_ast]) };
        let mut names = SmtDumpNames::default();
        names.insert_ir_name(2097, "colour".to_owned());
        names.insert_ir_name(42, "local_colour".to_owned());
        names.insert_enum_members(2097, vec!["red".to_owned()]);
        names.bind_symbol_to_ir_name(symbol.id, 42);
        let named = NativeProbeDump::from_text(text.clone()).materialize_with_names(&names).unwrap();
        for name in ["isla_colour__n2097", "isla_red__e2097_m0", &names.symbol_name(symbol.id)] {
            assert!(named.contains(name), "回放文本缺少 {name}\n{named}");
        }
        for text in [text, named] {
            let parsed = CString::new(text).unwrap();
            let replay = Solver::<B64>::new(&ctx);
            unsafe {
                Z3_set_error_handler(ctx.z3_ctx, None);
                Z3_solver_from_string(ctx.z3_ctx, replay.z3_solver, parsed.as_ptr());
                assert_eq!(Z3_get_error_code(ctx.z3_ctx), ErrorCode::OK, "{parsed:?}");
                assert_eq!(Z3_solver_check(ctx.z3_ctx, replay.z3_solver), Z3_L_FALSE);
            }
        }
    }

    #[test]
    fn model_query_dump_declares_unconstrained_symbols() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let var = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        let request = SmtDumpRequest::GetValues { expressions: vec![Var(var)] };
        let dump = timeout_dump_from_checkpoint(checkpoint(&mut solver), request);
        let text = dump.materialize().unwrap();
        let input = CString::new(text.as_bytes()).unwrap();
        let replay = Context::new(Config::new());
        let output = unsafe { CStr::from_ptr(Z3_eval_smtlib2_string(replay.z3_ctx, input.as_ptr())) };
        let output = output.to_str().unwrap();
        assert!(output.contains(&format!("(isla_s{} ", var.id)), "{text}\n{output}");
    }

    #[test]
    fn query_replay_dump_keeps_buffered_assertions_and_active_guard() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let info = SourceLoc::unknown();
        let x = solver.declare_const(Ty::Bool, info);
        let tx = solver.start_transaction_with_guard(Some(Var(x)));
        solver.assert(Not(Box::new(Var(x))));
        let dump = timeout_dump_from_checkpoint(solver.checkpoint_snapshot(), SmtDumpRequest::CheckSatWith(Bool(true)));
        let text = dump.materialize().unwrap();
        let parsed = CString::new(text.as_bytes()).unwrap();
        let replay = Solver::<B64>::new(&ctx);
        unsafe {
            Z3_solver_from_string(ctx.z3_ctx, replay.z3_solver, parsed.as_ptr());
            assert_eq!(
                Z3_solver_check(ctx.z3_ctx, replay.z3_solver),
                Z3_L_FALSE,
                "回放必须同时保留互相矛盾的活动守卫和缓冲断言"
            );
        }
        solver.rollback_transaction(tx);
        assert!(solver.check_sat(info).is_sat().unwrap());
    }

    #[test]
    fn checkpoint_dump_default_names_separate_enum_members_from_symbols() {
        let names = SmtDumpNames::default();
        for i in 0..5 {
            assert_ne!(names.symbol_name(i), names.enum_member_name(2097, i as usize, i));
            assert_ne!(names.symbol_name(i), names.enum_sort_name(i));
        }
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let x = solver.declare_const(Ty::BitVec(64), SourceLoc::unknown());
        let enumeration = solver.get_enum(Name::from_u32(2097), 5);
        let e = solver.declare_const(Ty::Enum(enumeration), SourceLoc::unknown());
        solver.assert(Eq(Box::new(Var(e)), Box::new(Enum(EnumMember { enum_id: enumeration, member: 0 }))));
        solver.assert(Eq(Box::new(Var(x)), Box::new(Bits64(B64::new(7, 64)))));
        let dump = timeout_dump_from_checkpoint(solver.checkpoint_snapshot(), SmtDumpRequest::CheckSat);
        let text = dump.materialize().unwrap();
        let parsed = CString::new(text.as_bytes()).unwrap();
        let replay = Solver::<B64>::new(&ctx);
        unsafe {
            Z3_solver_from_string(ctx.z3_ctx, replay.z3_solver, parsed.as_ptr());
            assert_eq!(Z3_solver_check(ctx.z3_ctx, replay.z3_solver), Z3_L_TRUE);
        }
    }

    #[test]
    fn checkpoint_dump_without_worker_uses_replayable_datatype_symbols() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let enum_id = solver.get_enum(Name::from_u32(2097), 5);
        let symbol = solver.declare_const(Ty::Enum(enum_id), SourceLoc::unknown());
        solver.add(Assert(Neq(Box::new(Var(symbol)), Box::new(Enum(EnumMember { enum_id, member: 4 })))));
        let dump = timeout_dump_from_checkpoint(checkpoint(&mut solver), SmtDumpRequest::CheckSat);

        let text = dump.materialize().unwrap();

        assert!(
            text.contains("(declare-datatypes ((isla_enum_n2097 0))"),
            "unexpected datatype declaration:\n{}",
            text
        );
        assert!(text.contains("() isla_enum_n2097)"), "datatype reference does not match declaration:\n{}", text);
    }

    #[test]
    fn checkpoint_dump_uses_shared_state_names_without_changing_local_symbols() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let local_text = crate::zencode::encode("local_value");
        let enum_text = crate::zencode::encode("colour");
        let red_text = crate::zencode::encode("red");
        let blue_text = crate::zencode::encode("blue");
        let mut symtab = Symtab::new();
        let local = symtab.intern(&local_text);
        let enum_name = symtab.intern(&enum_text);
        let red = symtab.intern(&red_text);
        let blue = symtab.intern(&blue_text);
        let mut shared_state: SharedState<B64> = SharedState::empty(symtab);
        shared_state.type_info.enums.insert(enum_name, vec![red, blue]);

        let symbol = Sym::from_u32(41);
        let mut names = SmtDumpNames::from_shared_state(&shared_state);
        names.bind_symbol_to_ir_name(symbol.id, local.as_u32());

        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let enum_id = solver.get_enum(enum_name, 2);
        solver.add(DeclareConst(symbol, Ty::Enum(enum_id)));
        solver.add(Assert(Neq(Box::new(Var(symbol)), Box::new(Enum(enum_id.first_member())))));
        let dump = timeout_dump_from_checkpoint(checkpoint(&mut solver), SmtDumpRequest::CheckSat);
        dump.configure_names(names);

        let text = dump.materialize().unwrap();

        for name in ["local_value", "colour", "red", "blue"] {
            assert!(text.contains(name), "SMT2 dump lost IR name {name}:\n{text}");
        }
    }
}

impl SmtDumpNames {
    pub(crate) fn from_shared_state<B: BV>(shared_state: &SharedState<B>) -> Self {
        let mut names = Self::default();
        for name in shared_state.symtab.all_names() {
            names.insert_ir_name(name.as_u32(), zencode::decode(shared_state.symtab.to_str(name)));
        }
        for (enum_id, members) in &shared_state.type_info.enums {
            names.insert_enum_members(
                enum_id.as_u32(),
                members.iter().map(|member| zencode::decode(shared_state.symtab.to_str(*member))).collect(),
            );
        }
        names
    }
}

#[derive(Clone)]
pub(super) enum SmtDumpRequest {
    CheckSat,
    CheckSatWith(Exp<Sym>),
    GetValues { expressions: Vec<Exp<Sym>> },
}

struct TypedCheckpointDumpSource<B: BV> {
    checkpoint: Checkpoint<B>,
    request: SmtDumpRequest,
}

impl<B: BV> SmtDumpSource for TypedCheckpointDumpSource<B> {
    fn materialize(&self) -> Result<String, String> {
        self.materialize_with_names(&SmtDumpNames::default())
    }

    fn materialize_with_names(&self, names: &SmtDumpNames) -> Result<String, String> {
        let ctx = Context::new_smtlib2_dump(Config::new());
        let mut solver = Solver::from_checkpoint_for_smtlib2_dump(&ctx, self.checkpoint.clone(), names.clone());
        Ok(solver.smt2_for_request(&self.request))
    }
}

pub(super) fn timeout_dump_from_checkpoint<B: BV>(
    checkpoint: Checkpoint<B>,
    request: SmtDumpRequest,
) -> Arc<TimeoutSmtDump> {
    Arc::new(TimeoutSmtDump::new(Arc::new(TypedCheckpointDumpSource { checkpoint, request })))
}

unsafe fn benchmark_to_smt2(context: Z3_context, assertions: &[Z3_ast], assumptions: &[Z3_ast]) -> String {
    let count = assertions.len().try_into().expect("SMT 导出的断言数超出 Z3 接口");
    let formula = match assertions {
        [] => Z3_mk_true(context),
        [assertion] => *assertion,
        _ => Z3_mk_and(context, count, assertions.as_ptr()),
    };
    let output = Z3_benchmark_to_smtlib_string(
        context,
        b"isla-timeout\0".as_ptr().cast(),
        b"\0".as_ptr().cast(),
        b"unknown\0".as_ptr().cast(),
        b"\0".as_ptr().cast(),
        assumptions.len().try_into().expect("SMT 导出的假设数超出 Z3 接口"),
        assumptions.as_ptr(),
        formula,
    );
    assert!(!output.is_null(), "Z3 未生成 SMT-LIB2 文本");
    CStr::from_ptr(output).to_string_lossy().into_owned()
}

#[cfg(feature = "smt-thread-interrupt")]
pub(super) unsafe fn native_solver_smt2(context: Z3_context, solver: Z3_solver, assumptions: &[Z3_ast]) -> String {
    let vector = Z3_solver_get_assertions(context, solver);
    Z3_ast_vector_inc_ref(context, vector);
    let assertions: Vec<_> =
        (0..Z3_ast_vector_size(context, vector)).map(|i| Z3_ast_vector_get(context, vector, i)).collect();
    let text = benchmark_to_smt2(context, &assertions, assumptions);
    Z3_ast_vector_dec_ref(context, vector);
    repair_native_smt2(text)
}

#[cfg(feature = "smt-thread-interrupt")]
fn repair_native_smt2(text: String) -> String {
    #[cfg(test)]
    TEST_NATIVE_DUMP_PRINTS.set(TEST_NATIVE_DUMP_PRINTS.get() + 1);
    // Z3 的 benchmark 打印器将整数命名的枚举类型引用写为 k!<id>0，
    // 声明中却保留 k!<id>。只修正本仓库使用的零参数枚举类型声明。
    static ENUM_DECLARATION: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
    let declaration =
        ENUM_DECLARATION.get_or_init(|| regex::Regex::new(r"(?m)^(\(declare-datatypes \(\(k![0-9]+) 0\)\)").unwrap());
    match declaration.replace_all(&text, "${1}0 0))") {
        std::borrow::Cow::Owned(repaired) => repaired,
        std::borrow::Cow::Borrowed(_) => text,
    }
}

#[cfg(all(test, feature = "smt-thread-interrupt"))]
thread_local! {
    pub(super) static TEST_NATIVE_DUMP_PRINTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(feature = "smt-thread-interrupt")]
struct ProbeFormula {
    context: Z3_context,
    root: Z3_ast,
}

// 这个独立上下文只含诊断公式，由 Mutex 串行访问，不被工作线程继续使用。
#[cfg(feature = "smt-thread-interrupt")]
unsafe impl Send for ProbeFormula {}

#[cfg(feature = "smt-thread-interrupt")]
impl Drop for ProbeFormula {
    fn drop(&mut self) {
        unsafe { Z3_del_context(self.context) }
    }
}

#[cfg(feature = "smt-thread-interrupt")]
pub(super) struct NativeProbeDump {
    formula: std::sync::Mutex<Option<ProbeFormula>>,
    text: std::sync::OnceLock<String>,
}

#[cfg(feature = "smt-thread-interrupt")]
impl NativeProbeDump {
    pub(super) fn from_text(text: String) -> Self {
        Self { formula: std::sync::Mutex::new(None), text: std::sync::OnceLock::from(text) }
    }

    unsafe fn snapshot(source: Z3_context, root: Z3_ast) -> Self {
        let config = Z3_mk_config();
        let context = Z3_mk_context(config);
        Z3_del_config(config);
        Z3_set_ast_print_mode(context, AstPrintMode::SmtLib2Compliant);
        let root = Z3_translate(source, root, context);
        assert!(!root.is_null(), "复制 SMT 探针公式失败");
        Self { formula: std::sync::Mutex::new(Some(ProbeFormula { context, root })), text: Default::default() }
    }

    pub(super) unsafe fn from_solver(source: Z3_context, solver: Z3_solver, assumptions: &[Z3_ast]) -> Self {
        let vector = Z3_solver_get_assertions(source, solver);
        Z3_ast_vector_inc_ref(source, vector);
        let terms: Vec<_> = (0..Z3_ast_vector_size(source, vector))
            .map(|index| Z3_ast_vector_get(source, vector, index))
            .chain(assumptions.iter().copied())
            .collect();
        let root = match terms.as_slice() {
            [] => Z3_mk_true(source),
            [root] => *root,
            _ => Z3_mk_and(source, terms.len().try_into().unwrap(), terms.as_ptr()),
        };
        let snapshot = Self::snapshot(source, root);
        Z3_ast_vector_dec_ref(source, vector);
        snapshot
    }

    pub(super) unsafe fn from_model_eval(source: Z3_context, ast: Z3_ast) -> Self {
        Self::snapshot(source, Z3_mk_eq(source, ast, ast))
    }

    pub(super) fn text(&self) -> &str {
        self.text.get_or_init(|| {
            let formula = self.formula.lock().unwrap().take().unwrap();
            repair_native_smt2(unsafe { benchmark_to_smt2(formula.context, &[formula.root], &[]) })
        })
    }
}

#[cfg(feature = "smt-thread-interrupt")]
impl SmtDumpSource for NativeProbeDump {
    fn materialize(&self) -> Result<String, String> {
        self.materialize_with_names(&SmtDumpNames::default())
    }

    fn materialize_with_names(&self, names: &SmtDumpNames) -> Result<String, String> {
        // 打印器为整数命名的声明添加尾缀 0。保留引号、注释和其他标识符。
        static FUNCTION: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
        static ENUM: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
        static CONSTRUCTOR: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
        static TOKEN: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
        let function = FUNCTION.get_or_init(|| regex::Regex::new(r"(?m)^\(declare-fun (k!([0-9]+)0) ").unwrap());
        let enumeration = ENUM
            .get_or_init(|| regex::Regex::new(r"(?m)^\(declare-datatypes \(\((k!([0-9]+)0) 0\)\) ([^\n]+)").unwrap());
        let constructor = CONSTRUCTOR.get_or_init(|| regex::Regex::new(r"\((k!([0-9]+)0)\)").unwrap());
        let token = TOKEN.get_or_init(|| regex::Regex::new(r#";[^\n]*|\|[^|]*\||"(?:[^"]|"")*"|[^\s();"|]+"#).unwrap());
        let text = self.text();
        let mut renames: std::collections::HashMap<_, _> = function
            .captures_iter(text)
            .map(|capture| {
                let symbol = capture.get(1).unwrap().as_str();
                let id = capture[2].parse().unwrap();
                (symbol, names.symbol_name(id))
            })
            .collect();
        for capture in enumeration.captures_iter(text) {
            let symbol = capture.get(1).unwrap().as_str();
            let id = capture[2].parse().unwrap();
            renames.insert(symbol, names.enum_sort_name(id));
            for (index, member) in constructor.captures_iter(capture.get(3).unwrap().as_str()).enumerate() {
                let symbol = member.get(1).unwrap().as_str();
                renames.insert(symbol, names.enum_member_name(id, index, member[2].parse().unwrap()));
            }
        }
        if renames.is_empty() {
            return Ok(text.to_owned());
        }
        let context = Context::new_smtlib2_dump(Config::new());
        // 让 Z3 决定 SMT-LIB2 标识符的引用形式。
        let renames: std::collections::HashMap<_, _> = renames
            .into_iter()
            .map(|(symbol, name)| unsafe {
                let name = CString::new(name).unwrap();
                let z3 = context.z3_ctx;
                let boolean = Z3_mk_bool_sort(z3);
                let ast = Z3_mk_const(z3, Z3_mk_string_symbol(z3, name.as_ptr()), boolean);
                let printed = CStr::from_ptr(Z3_ast_to_string(z3, ast)).to_str().unwrap().to_owned();
                (symbol, printed)
            })
            .collect();
        Ok(token
            .replace_all(text, |capture: &regex::Captures<'_>| {
                let original = capture.get(0).unwrap().as_str();
                renames.get(original).map_or(original, String::as_str).to_owned()
            })
            .into_owned())
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    fn benchmark_to_smt2(&mut self, assumptions: &[Ast<'ctx>]) -> String {
        self.sync_arm_entry_z3();
        let assertion_asts: Vec<_> = self.native_assertion_asts().collect();
        let assumptions: Vec<_> = assumptions.iter().map(|ast| ast.z3_ast).collect();
        unsafe { benchmark_to_smt2(self.ctx.z3_ctx, &assertion_asts, &assumptions) }
    }

    fn smt2_for_request(&mut self, request: &SmtDumpRequest) -> String {
        let assumptions: Vec<_> = match request {
            SmtDumpRequest::CheckSat => Vec::new(),
            SmtDumpRequest::CheckSatWith(assumption) => vec![self.translate_exp(assumption)],
            SmtDumpRequest::GetValues { expressions } => expressions
                .iter()
                .map(|expression| {
                    // 让 SMT-LIB2 声明只出现在 get-value 中的符号，同时保持公式可满足性。
                    let ast = self.translate_exp(expression);
                    ast.mk_eq(&ast)
                })
                .collect(),
        };
        let mut smt2 = self.benchmark_to_smt2(&assumptions);
        if !smt2.ends_with('\n') {
            smt2.push('\n');
        }

        match request {
            SmtDumpRequest::CheckSat | SmtDumpRequest::CheckSatWith(_) => (),
            SmtDumpRequest::GetValues { expressions, .. } => {
                smt2.push_str("(get-value (");
                for (index, expression) in expressions.iter().enumerate() {
                    if index > 0 {
                        smt2.push(' ');
                    }
                    smt2.push_str(&self.exp_to_str(expression));
                }
                smt2.push_str("))\n");
            }
        }
        smt2
    }
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn diagnostic_query_dump(&self, exp: &Exp<Sym>) -> Option<serde_json::Value> {
        let mut point = crate::executor::stats::region_progress::query_dump_point()?;
        let directory =
            crate::config::RegionOptions::current().query_dump_dir.as_ref().expect("指定导出位置时必须指定数据目录");
        std::fs::create_dir_all(&directory).expect("创建查询导出目录失败");
        let filename = format!(
            "round-{}-{}-query-{}.smt2",
            point["round"],
            point["site"].as_str().unwrap().replace('@', "-"),
            point["query_ordinal"]
        );
        let path = std::path::Path::new(&directory).join(filename);
        let dump = timeout_dump_from_checkpoint(self.checkpoint_snapshot(), SmtDumpRequest::CheckSatWith(exp.clone()));
        let text = dump.materialize().expect("生成完整查询回放失败");
        std::fs::write(&path, text.as_bytes()).expect("写出查询回放失败");
        point["path"] = serde_json::json!(path);
        Some(point)
    }
}

/// 默认关闭；只在已经选中的导出点做一次同Context对照，不参与执行决策。
pub(super) fn wants_same_context_pair(point: &serde_json::Value) -> bool {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let sites = &crate::config::RegionOptions::current().same_context_sites;
    let Some(index) = sites.iter().position(|s| Some(s.as_str()) == point["site"].as_str()) else {
        return false;
    };
    assert!(sites.len() <= 2, "有界配对最多选择两个位置");
    let round = point["round"].as_u64().expect("导出点必须包含轮号") as usize;
    assert!(round <= 8, "有界配对轮号超限");
    static DONE: AtomicUsize = AtomicUsize::new(0);
    let bit = 1usize << (round * 2 + index);
    DONE.fetch_or(bit, Ordering::Relaxed) & bit == 0
}

pub(super) unsafe fn native_solver_stats(context: Z3_context, solver: Z3_solver) -> serde_json::Value {
    let stats = Z3_solver_get_statistics(context, solver);
    Z3_stats_inc_ref(context, stats);
    let text = CStr::from_ptr(Z3_stats_to_string(context, stats)).to_string_lossy().into_owned();
    Z3_stats_dec_ref(context, stats);
    let assertions = Z3_solver_get_assertions(context, solver);
    Z3_ast_vector_inc_ref(context, assertions);
    let count = Z3_ast_vector_size(context, assertions);
    Z3_ast_vector_dec_ref(context, assertions);
    serde_json::json!({"text":text,"assertions":count,"scopes":Z3_solver_get_num_scopes(context,solver)})
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn diagnostic_solver_stats(&self, solver: Z3_solver) -> serde_json::Value {
        unsafe { native_solver_stats(self.ctx.z3_ctx, solver) }
    }

    /// 用原查询的完整逻辑前提装配同一 Context 中的求解器。
    pub(super) fn diagnostic_fresh_query(&self, assertions: &[Z3_ast], timeout_ms: u32) -> serde_json::Value {
        let setup = std::time::Instant::now();
        let query = self.query_from_assertions(assertions);
        query.set_timeout_ms(timeout_ms);
        let fresh = query.z3_solver;
        unsafe {
            let before = self.diagnostic_solver_stats(fresh);
            let setup_ms = setup.elapsed().as_secs_f64() * 1000.0;
            let started = std::time::Instant::now();
            // 诊断单独有原生timeout；不用执行侧包装器，避免把诊断计入路径查询/SMT计数。
            let result = super::z3_timeout::program_call(self.ctx.z3_ctx, || Z3_solver_check(self.ctx.z3_ctx, fresh));
            let wall_ms = started.elapsed().as_secs_f64() * 1000.0;
            let after = self.diagnostic_solver_stats(fresh);
            let (result, reason) = match result {
                Some(Z3_L_TRUE) => ("sat", String::new()),
                Some(Z3_L_FALSE) => ("unsat", String::new()),
                Some(Z3_L_UNDEF) => (
                    "unknown",
                    CStr::from_ptr(Z3_solver_get_reason_unknown(self.ctx.z3_ctx, fresh)).to_string_lossy().into_owned(),
                ),
                None => ("unknown", "program-stopped".to_string()),
                Some(result) => panic!("Z3 返回无效的求解结果：{result}"),
            };
            serde_json::json!({"result":result,"check_milliseconds":wall_ms,"setup_milliseconds":setup_ms,"statistics_before":before,"statistics_after":after,"reason_unknown":reason,"timeout_ms":timeout_ms,"seed":self.seed.value(),"assertions":assertions.len(),"scopes":0,"same_context":true,"same_ast":true})
        }
    }
}

/// 可重放的反例诊断：额外断言先作为自由别名定义，不施加真假限制，离线再逐条加回。
pub(super) fn write_obligation_diagnostic<B: BV>(
    point: Checkpoint<B>,
    goal: &Exp<Sym>,
    extras: &[(Exp<Sym>, crate::source_loc::SourceLoc)],
    values: &[(Sym, crate::source_loc::SourceLoc)],
    directory: &std::path::Path,
    ordinal: usize,
    replay_seconds: f64,
    check_seconds: f64,
) {
    use super::{
        smtlib::{Def, Ty},
        SourceLoc,
    };
    let ctx = Context::new_smtlib2_dump(Config::new());
    let mut solver = Solver::from_checkpoint_for_smtlib2_dump(&ctx, point, SmtDumpNames::default());
    let mut metadata = Vec::new();
    for (exp, loc) in extras {
        let sym = solver.declare_const(Ty::Bool, SourceLoc::unknown());
        solver.assert(Exp::Eq(Box::new(Exp::Var(sym)), Box::new(exp.clone())));
        metadata.push(serde_json::json!({"symbol":solver.exp_to_str(&Exp::Var(sym)),"expression":solver.exp_to_str(exp),"source_loc":loc}));
    }
    let mut fields = Vec::new();
    for (sym, loc) in values {
        let alias = solver.declare_const(Ty::BitVec(2), SourceLoc::unknown());
        solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(alias)), Box::new(Exp::Var(*sym)))));
        fields.push(serde_json::json!({"symbol":solver.exp_to_str(&Exp::Var(alias)),"expression":solver.exp_to_str(&Exp::Var(*sym)),"source_loc":loc}));
    }
    let smt = solver.benchmark_to_smt2(&[solver.translate_exp(goal)]);
    std::fs::create_dir_all(directory).unwrap();
    let prefix = directory.join(format!("obligation-{ordinal}"));
    std::fs::write(prefix.with_extension("smt2"), smt).unwrap();
    std::fs::write(prefix.with_extension("json"),serde_json::to_vec_pretty(&serde_json::json!({"excluded_assertions":metadata,"two_bit_values":fields,"replay_seconds":replay_seconds,"check_seconds":check_seconds})).unwrap()).unwrap();
}
