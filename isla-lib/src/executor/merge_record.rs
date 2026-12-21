//! 合并记录与 JSON Lines 输出。未开启输出时不进行依赖分析。
use super::*;
#[path = "merge_enumeration.rs"]
mod merge_enumeration;
use crate::ir::regions::RegionPoint;
use crate::primop::Effect;
pub use merge_enumeration::MergeEnumeration;
pub(crate) use merge_enumeration::{context, guard_order, model_guards};
pub use merge_enumeration::{Atom, Atoms, Support};

static PATH: std::sync::OnceLock<Option<std::path::PathBuf>> = std::sync::OnceLock::new();

/// 由 TaskState::new 在执行开始前调用，之后不再读取环境变量。
pub(super) fn initialize() {
    PATH.get_or_init(|| std::env::var_os("ISLA_MERGE_RECORDS").map(std::path::PathBuf::from));
}
pub(super) fn enabled() -> bool {
    initialize();
    PATH.get().unwrap().is_some()
}

#[cfg(test)]
pub(super) static DEPENDENCY_SCANS: AtomicUsize = AtomicUsize::new(0);

/// 主迹的寄存器读取只保证前置状态/访问足迹可信；需要逐条精确读写顺序时不可信。
/// 单臂读取保留其条件，后续记录输出可据此恢复精确路径。
#[derive(Clone, Debug)]
pub struct GuardedRegisterRead<B> {
    pub register: Name,
    pub accessor: Vec<Accessor>,
    pub value: Val<B>,
    pub guard: smtlib::Exp<Sym>,
}

/// 区分通过的汇合、两臂均死亡，以及未合并片段的守卫与事件投影。
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RegionRecordOutcome {
    Merged,
    Dead,
    Projected,
}

#[derive(Clone, Debug)]
pub struct RegionMergeRecord<B> {
    pub record_id: usize,
    pub parent_record: Option<usize>,
    /// 自己所在的父区域臂；根记录为 root。
    pub arm: &'static str,
    pub function: Name,
    pub branch_pc: usize,
    pub join: RegionPoint,
    pub condition: Sym,
    pub source_loc: SourceLoc,
    pub depth: usize,
    pub outcome: RegionRecordOutcome,
    /// 合并值中的符号；最外层提交后展开 DefineConst 依赖，得到自由输入。
    pub value_symbols: Arc<HashSet<Sym>>,
    /// 仅输出开启时计算；关闭时保留空集，避免扫描完整执行迹。
    pub input_symbols: Arc<HashSet<Sym>>,
    /// 整段读取载荷不可变共享；重命名记录不会复制 value、访问路径或守卫。
    pub single_arm_reads: Arc<[GuardedRegisterRead<B>]>,
    /// (主迹访存序号, 完整保护条件, ReadMem)。仅最外层记录保存，包含嵌套条件。
    /// 注意（ATTENTION）：合并路径的内存读取为并集语义；需要精确内存读序列时不可信。
    pub memory_reads: Arc<[(usize, smtlib::Exp<Sym>, Event<B>)]>,
}

impl<B> RegionMergeRecord<B> {
    /// 从联合求解模型读取单步守卫，沿用独立认证的记录顺序和失活臂规则。
    pub fn guard_vector(model: &mut crate::smt::Model<B>, records: &[Self]) -> Result<String, ExecError>
    where
        B: BV,
    {
        let guards = model_guards(model, records, &guard_order(records))?;
        Ok(guards.values.iter().map(|v| if *v { '1' } else { '0' }).collect())
    }

    pub(crate) fn remap_symbols(&self, remap: &crate::smt::SymRemap) -> Self
    where
        B: BV,
    {
        Self {
            record_id: self.record_id,
            parent_record: self.parent_record,
            arm: self.arm,
            function: self.function,
            branch_pc: self.branch_pc,
            join: self.join,
            condition: remap.get(self.condition),
            source_loc: self.source_loc,
            depth: self.depth,
            outcome: self.outcome,
            value_symbols: Arc::new(self.value_symbols.iter().map(|symbol| remap.get(*symbol)).collect()),
            input_symbols: Arc::new(self.input_symbols.iter().map(|symbol| remap.get(*symbol)).collect()),
            single_arm_reads: Arc::from(
                self.single_arm_reads
                    .iter()
                    .map(|read| GuardedRegisterRead {
                        register: read.register,
                        accessor: read.accessor.clone(),
                        value: read.value.remap_symbols(remap),
                        guard: remap.exp(&read.guard),
                    })
                    .collect::<Vec<_>>(),
            ),
            memory_reads: Arc::from(
                self.memory_reads
                    .iter()
                    .map(|(index, guard, event)| (*index, remap.exp(guard), remap.event(event)))
                    .collect::<Vec<_>>(),
            ),
        }
    }

    /// 更新位置元数据后，复用仍完全相同的历史前缀；载荷身份只用于共享判定。
    pub(super) fn same_occurrence(&self, other: &Self) -> bool {
        self.record_id == other.record_id
            && self.parent_record == other.parent_record
            && self.arm == other.arm
            && self.function == other.function
            && self.branch_pc == other.branch_pc
            && self.join == other.join
            && self.condition == other.condition
            && self.source_loc == other.source_loc
            && self.depth == other.depth
            && self.outcome == other.outcome
            && Arc::ptr_eq(&self.value_symbols, &other.value_symbols)
            && Arc::ptr_eq(&self.input_symbols, &other.input_symbols)
            && Arc::ptr_eq(&self.single_arm_reads, &other.single_arm_reads)
            && Arc::ptr_eq(&self.memory_reads, &other.memory_reads)
    }
}

pub(super) fn publish<B: BV>(
    records: &mut [RegionMergeRecord<B>],
    pure_definitions: &[(u32, u32)],
    task_id: TaskId,
    shared: &SharedState<B>,
    solver: &Solver<B>,
) {
    if !enabled() {
        return;
    }
    #[cfg(test)]
    DEPENDENCY_SCANS.fetch_add(1, Ordering::Relaxed);
    let (events, derived) = definition_events(solver, pure_definitions);
    let references = crate::simplify::EventReferences::from_events(&events);
    let declared: HashSet<_> = events
        .iter()
        .filter_map(|event| match event {
            Event::Smt(Def::DeclareConst(symbol, _), _, _) => Some(*symbol),
            _ => None,
        })
        .collect();
    for record in records.iter_mut() {
        record.input_symbols = Arc::new(
            record
                .value_symbols
                .iter()
                .flat_map(|symbol| references.dependencies(*symbol))
                .filter(|symbol| declared.contains(symbol) && !derived.contains(symbol))
                .collect(),
        );
    }
    emit_records(records, task_id, shared, solver);
}

/// 复用记录依赖展开所需的纯计算等式；枚举也必须沿这些定义寻找被测试的片段。
fn definition_events<B: BV>(solver: &Solver<B>, pure_definitions: &[(u32, u32)]) -> (Vec<Event<B>>, HashSet<Sym>) {
    let mut events: Vec<_> = solver.trace().to_vec().into_iter().cloned().collect();
    let fresh: HashSet<_> = events
        .iter()
        .filter_map(|event| match event {
            Event::Smt(Def::DeclareConst(symbol, _), _, _) => Some(*symbol),
            _ => None,
        })
        .collect();
    // pow_int 等纯计算用 DeclareConst + 等式共享中间结果。解开守卫后把定义依赖交给已有 EventReferences 展开。
    let pure_ranges = pure_definitions;
    let mut equations = Vec::new();
    let mut derived = HashSet::new();
    for event in &events {
        if let Event::Smt(Def::Assert(exp), attributes, location) = event {
            let mut exp = exp;
            while let smtlib::Exp::Or(left, right) = exp {
                if matches!(left.as_ref(), smtlib::Exp::Not(_)) {
                    exp = right;
                } else {
                    break;
                }
            }
            if let smtlib::Exp::Eq(left, right) = exp {
                if let smtlib::Exp::Var(symbol) = left.as_ref() {
                    if fresh.contains(symbol)
                        && pure_ranges.iter().any(|(start, end)| *start < symbol.id && symbol.id < *end)
                        && !right.variables().contains(symbol)
                    {
                        derived.insert(*symbol);
                        equations.push(Event::Smt(
                            Def::DefineConst(*symbol, right.as_ref().clone()),
                            *attributes,
                            *location,
                        ));
                    }
                }
            }
        }
    }
    events.extend(equations);
    (events, derived)
}

/// 进程内唯一写端：先完整序列化，再持锁追加整行；不依赖进程退出时析构刷新。
/// 两个入口共用真实执行器，因此环境变量在两处均生效。
fn emit_records<B: BV>(records: &[RegionMergeRecord<B>], task_id: TaskId, shared: &SharedState<B>, solver: &Solver<B>) {
    use serde_json::json;
    use std::io::Write;
    static OUTPUT: std::sync::OnceLock<Mutex<std::fs::File>> = std::sync::OnceLock::new();
    let path = PATH.get().expect("任务启动时必须缓存记录配置").as_ref().expect("发布记录必须已开启输出");
    let output = OUTPUT.get_or_init(|| {
        Mutex::new(
            std::fs::OpenOptions::new().create(true).append(true).open(path).expect("打开 ISLA_MERGE_RECORDS 失败"),
        )
    });
    let types: HashMap<_, _> = solver
        .trace()
        .to_vec()
        .iter()
        .filter_map(|event| match event {
            Event::Smt(Def::DeclareConst(symbol, ty), _, _) => Some((*symbol, ty.clone())),
            _ => None,
        })
        .collect();
    fn type_json(ty: &smtlib::Ty, symtab: &Symtab) -> serde_json::Value {
        match ty {
            smtlib::Ty::Bool => json!({"kind":"bool"}),
            smtlib::Ty::BitVec(width) => json!({"kind":"bitvector", "width":width}),
            smtlib::Ty::Enum(id) => json!({"kind":"enum", "name":zencode::decode(symtab.to_str(id.to_name()))}),
            smtlib::Ty::Array(domain, range) => {
                json!({"kind":"array", "domain":type_json(domain, symtab), "range":type_json(range, symtab)})
            }
            smtlib::Ty::Float(exponent, significand) => {
                json!({"kind":"float", "exponent":exponent, "significand":significand})
            }
            smtlib::Ty::RoundingMode => json!({"kind":"rounding_mode"}),
        }
    }
    let symbol_json = |symbol: Sym, ty: &smtlib::Ty| {
        json!({
            "name":format!("v{}", symbol.id), "smt_id":symbol.id, "type":type_json(ty, &shared.symtab)
        })
    };
    for record in records {
        let mut inputs: Vec<_> = record.input_symbols.iter().copied().collect();
        inputs.sort_by_key(|symbol| symbol.id);
        let inputs: Vec<_> = inputs
            .into_iter()
            .map(|symbol| symbol_json(symbol, types.get(&symbol).expect("自由输入必须有声明类型")))
            .collect();
        let reads: Vec<_> = record
            .single_arm_reads
            .iter()
            .map(|read| {
                let mut symbols: Vec<_> = read.guard.variables().into_iter().collect();
                symbols.sort_by_key(|symbol| symbol.id);
                let symbols: Vec<_> =
                    symbols.into_iter().map(|symbol| symbol_json(symbol, &smtlib::Ty::Bool)).collect();
                let accessor: Vec<_> =
                    read.accessor.iter().map(|accessor| accessor.to_string(&shared.symtab)).collect();
                // 复用现有 SMT-LIB 输出器，变量名与记录中的 vN 一致，不能使用 Z3 的 k!N 内部名。
                let event = Event::<B>::Smt(Def::Assert(read.guard.clone()), DefAttrs::default(), record.source_loc);
                let mut expression = Vec::new();
                crate::simplify::write_events_with_opts(
                    &mut expression,
                    &[event],
                    shared,
                    &crate::simplify::WriteOpts::smtlib(),
                )
                .expect("保护条件必须可写为 SMT-LIB");
                let expression = String::from_utf8(expression).expect("SMT-LIB 必须是 UTF-8");
                let expression = expression.trim().strip_prefix("(assert ").unwrap().strip_suffix(')').unwrap();
                json!({"register":zencode::decode(shared.symtab.to_str(read.register)), "accessor":accessor,
                "value":read.value.to_string(shared), "guard":{"expression":expression, "symbols":symbols}})
            })
            .collect();
        let join = match record.join {
            RegionPoint::Instruction(pc) => json!({"instruction":pc}),
            RegionPoint::FunctionExit => json!({"function_exit":true}),
        };
        let memory_reads: Vec<_> = record
            .memory_reads
            .iter()
            .map(|(index, guard, event)| {
                let mut text = Vec::new();
                crate::simplify::write_events_with_opts(
                    &mut text,
                    &[
                        Event::<B>::Smt(Def::Assert(guard.clone()), DefAttrs::default(), record.source_loc),
                        event.clone(),
                    ],
                    shared,
                    &crate::simplify::WriteOpts::default(),
                )
                .expect("带条件内存读必须可写为迹");
                json!({"memory_index":index,"guard_and_event":String::from_utf8(text).unwrap()})
            })
            .collect();
        let record_id = record.record_id;
        let value = json!({"schema_version":2, "record_id":record_id, "parent_record":record.parent_record, "arm":record.arm, "task_id":task_id.as_usize(),
            "function":zencode::decode(shared.symtab.to_str(record.function)), "branch_pc":record.branch_pc, "join":join,
            "source_loc":record.source_loc, "location":record.source_loc.location_string(shared.symtab.files()),
            "condition":symbol_json(record.condition, &smtlib::Ty::Bool), "input_symbols":inputs,
            "single_arm_reads":reads, "memory_reads":memory_reads, "depth":record.depth, "outcome":record.outcome});
        let mut line = serde_json::to_vec(&value).expect("合并记录必须可序列化");
        line.push(b'\n');
        output.lock().unwrap().write_all(&line).expect("写入 ISLA_MERGE_RECORDS 失败");
    }
}

/// 给纯原语生成的声明划定符号区间，区分定义等式和 assume 对已有输入的约束。
/// fresh 只预留编号，不声明变量；因此不会改变 SMT 状态，也无需新的求解器接口。
/// 普通执行可使用未注册的自定义函数指针，此时不记录纯定义；推演预检仍要求分类。
pub(super) fn evaluate_primop<'ir, B: BV>(
    frame: &mut LocalFrame<'ir, B>,
    solver: &mut Solver<B>,
    effect: Option<Effect>,
    evaluate: impl FnOnce(&mut Solver<B>, &mut LocalFrame<'ir, B>) -> Result<Val<B>, ExecError>,
) -> Result<Val<B>, ExecError> {
    let start = if (enabled() || frame.local_state.enumerate_merges) && effect == Some(Effect::Pure) {
        Some(solver.fresh())
    } else {
        None
    };
    let result = evaluate(solver, frame);
    if let Some(start) = start {
        let end = solver.fresh();
        Arc::make_mut(&mut frame.local_state).pure_definitions.push((start.id, end.id));
    }
    result
}
