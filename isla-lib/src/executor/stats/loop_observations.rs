//! 循环场景通过已有合并诊断读取的运行时观测。
use crate::bitvector::BV;
use crate::executor::{LocalFrame, SpeculationMode};
use crate::ir::regions::{EdgeKind, RegionCfg, RegionOptions, RegionPoint};
use crate::ir::{Instr, Name, Symtab, Val, HAVE_EXCEPTION};
use crate::smt::{Solver, Sym};
use crate::source_loc::SourceLoc;
use crate::zencode;
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};

#[derive(Default)]
struct LoopLayout {
    decisions: BTreeSet<usize>,
    body: BTreeSet<usize>,
}

impl LoopLayout {
    fn new<B: BV>(instrs: &[Instr<Name, B>]) -> Self {
        let mut layout = Self::default();
        if !instrs
            .iter()
            .enumerate()
            .any(|(pc, instr)| matches!(instr, Instr::Jump(_, target, _) | Instr::Goto(target) if *target <= pc))
        {
            return layout;
        }

        let cfg = RegionCfg::new(instrs, RegionOptions { have_exception: Some(HAVE_EXCEPTION), ..Default::default() });
        for (header, body, latches) in cfg.natural_loops() {
            let exits_loop = |pc| {
                let within =
                    |point: RegionPoint| matches!(point, RegionPoint::Instruction(next) if body.contains(&next));
                let mut successors = cfg.successors(pc);
                matches!((successors.next(), successors.next(), successors.next()),
                    (Some((first, EdgeKind::Jump(_))), Some((second, EdgeKind::Jump(_))), None)
                    if within(first) != within(second))
            };
            for latch in latches {
                if matches!(instrs[latch], Instr::Jump(..)) {
                    layout.decisions.insert(latch);
                }
                // repeat 的退出 Jump 可落入只含 Goto 的回边尾部。沿单一 Goto 前驱回看。
                let mut pc = latch;
                let mut visited = BTreeSet::new();
                while pc != header && matches!(instrs[pc], Instr::Goto(_)) && visited.insert(pc) {
                    let mut predecessors = cfg.predecessors(pc);
                    let Some(predecessor) = predecessors.next() else { break };
                    if predecessors.next().is_some() || !body.contains(&predecessor) {
                        break;
                    }
                    pc = predecessor;
                    if exits_loop(pc) {
                        layout.decisions.insert(pc);
                        break;
                    }
                }
            }

            // 循环头的线性前缀可以先算条件，再在第一个有真、假后继的 Jump 判定进入或退出。
            let mut pc = header;
            let mut visited = BTreeSet::new();
            while visited.insert(pc) {
                let mut successors = cfg.successors(pc);
                match (successors.next(), successors.next()) {
                    (Some((RegionPoint::Instruction(next), _)), None) if body.contains(&next) => pc = next,
                    _ if exits_loop(pc) => {
                        layout.decisions.insert(pc);
                        break;
                    }
                    _ => break,
                }
            }
            layout.body.extend(body);
        }
        layout
    }
}

#[derive(Default)]
pub(crate) struct ReadChoices {
    pub symbolic: bool,
    pub ites: usize,
    pub explicit_conditions: bool,
    pub decided: usize,
    pub incomplete: bool,
}

#[derive(Default)]
struct LoopObservations {
    layouts: HashMap<(Name, usize, usize), LoopLayout>,
    decisions: BTreeMap<(String, usize, bool), (SourceLoc, usize, usize)>,
    calls: Calls,
    decided_read_ite_refs: usize,
    read_ite_samples: usize,
    read_ite_symbolic_samples: usize,
    read_ite_observed: usize,
    read_ite_explicit_conditions: usize,
    read_ite_eligible_samples: usize,
    read_ite_incomplete_samples: usize,
}

impl LoopObservations {
    fn layout<B: BV>(&mut self, frame: &LocalFrame<B>) -> &LoopLayout {
        let key = (frame.function_name, frame.instrs.as_ptr() as usize, frame.instrs.len());
        self.layouts.entry(key).or_insert_with(|| LoopLayout::new(frame.instrs))
    }

    fn record_read(&mut self, sample: ReadChoices) {
        self.read_ite_samples += 1;
        self.read_ite_symbolic_samples += usize::from(sample.symbolic);
        self.read_ite_observed += sample.ites;
        self.read_ite_explicit_conditions += usize::from(sample.explicit_conditions);
        self.read_ite_eligible_samples += usize::from(sample.symbolic && sample.explicit_conditions);
        self.read_ite_incomplete_samples += usize::from(sample.incomplete);
        self.decided_read_ite_refs += sample.decided;
    }

    fn json(&self) -> Value {
        json!({
            "symbolic_loop_decisions": self.decisions.values().map(|(_, _, symbolic)| symbolic).sum::<usize>(),
            "loop_decision_sites": self.decisions.iter().map(|((function, pc, in_region), (source_loc, visits, symbolic))| {
                json!({"function":function,"pc":pc,"in_region":in_region,"source_loc":source_loc,"visits":visits,"symbolic":symbolic})
            }).collect::<Vec<_>>(),
            "decided_read_ite_refs": (self.read_ite_samples > 0).then_some(self.decided_read_ite_refs),
            "read_ite_samples": self.read_ite_samples,
            "read_ite_symbolic_samples": self.read_ite_symbolic_samples,
            "read_ite_observed": self.read_ite_observed,
            "read_ite_explicit_conditions": self.read_ite_explicit_conditions,
            "read_ite_eligible_samples": self.read_ite_eligible_samples,
            "read_ite_incomplete_samples": self.read_ite_incomplete_samples,
            "calls": self.calls.entries,
            "calls_truncated": self.calls.truncated,
        })
    }
}

const CALL_LIMIT: usize = 100_000;

/// 远端执行先记录候选调用，导入时才计入逐片调用观测。
#[derive(Default)]
pub(in crate::executor) struct Calls {
    entries: Vec<Value>,
    truncated: bool,
}

thread_local! {
    static ARM_CALLS: RefCell<Option<Calls>> = const { RefCell::new(None) };
}

impl Calls {
    fn can_record(&mut self) -> bool {
        if self.entries.len() == CALL_LIMIT {
            self.truncated = true;
        }
        self.entries.len() < CALL_LIMIT
    }

    pub(in crate::executor) fn publish(self) {
        let append = |calls: &mut Calls| {
            let remaining = CALL_LIMIT - calls.entries.len();
            calls.truncated |= self.truncated || self.entries.len() > remaining;
            calls.entries.extend(self.entries.into_iter().take(remaining));
        };
        ARM_CALLS.with_borrow_mut(|current| match current {
            Some(calls) => append(calls),
            None => append(&mut observations().lock().unwrap().calls),
        });
    }
}

pub(in crate::executor) fn capture_calls<T>(run: impl FnOnce() -> T) -> (T, Option<Calls>) {
    if !enabled() {
        return (run(), None);
    }
    struct Restore(Option<Calls>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ARM_CALLS.replace(self.0.take());
        }
    }
    let _restore = Restore(ARM_CALLS.replace(Some(Calls::default())));
    let result = run();
    (result, ARM_CALLS.take())
}

fn observations() -> &'static Mutex<LoopObservations> {
    static OBSERVATIONS: OnceLock<Mutex<LoopObservations>> = OnceLock::new();
    OBSERVATIONS.get_or_init(Default::default)
}

static ENABLED: AtomicBool = AtomicBool::new(false);

pub(super) fn begin() {
    *observations().lock().unwrap() = LoopObservations::default();
    ENABLED.store(true, Ordering::Relaxed);
}

pub(crate) fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

pub(super) fn report() -> Value {
    observations().lock().unwrap().json()
}

pub(crate) fn record_read(sample: ReadChoices) {
    observations().lock().unwrap().record_read(sample);
}

pub(crate) fn record_decision<B: BV>(frame: &LocalFrame<B>, symtab: &Symtab, info: SourceLoc, value: &Val<B>) {
    if !enabled() {
        return;
    }
    let mut observations = observations().lock().unwrap();
    if observations.layout(frame).decisions.contains(&frame.pc) {
        let function = zencode::decode(symtab.to_str(frame.function_name));
        let key = (function, frame.pc, frame.speculation_mode == SpeculationMode::On);
        let (_, visits, symbolic) = observations.decisions.entry(key).or_insert((info, 0, 0));
        *visits += 1;
        *symbolic += usize::from(matches!(value, Val::Symbolic(_)));
    }
}

fn argument<B: BV>(value: &Val<B>) -> Value {
    match value {
        Val::I64(value) => json!({"kind":"integer","value":value.to_string()}),
        Val::I128(value) => json!({"kind":"integer","value":value.to_string()}),
        Val::Bits(value) => {
            let digits: String = value.to_vec().into_iter().rev().map(|bit| if bit { '1' } else { '0' }).collect();
            json!({"kind":"bits","value":format!("0b{digits}"),"width":value.len()})
        }
        Val::Symbolic(value) => symbol_argument(*value),
        // 只记录当前二元选择。嵌套选择与可行值域保留原含义。
        Val::Guarded(selector, _) => json!({"kind":"guarded","selector":selector.as_u32(),"choices":2}),
        _ => json!({"kind":"other"}),
    }
}

fn symbol_argument(value: Sym) -> Value {
    json!({"kind":"symbolic","symbol":value.as_u32()})
}

pub(crate) fn record_call<B: BV>(
    frame: &LocalFrame<B>,
    solver: &Solver<B>,
    function: Name,
    args: &[Val<B>],
    caller_instance: usize,
    symtab: &Symtab,
) {
    if !enabled() {
        return;
    }

    let mut observations = observations().lock().unwrap();
    if !ARM_CALLS.with_borrow_mut(|current| current.as_mut().unwrap_or(&mut observations.calls).can_record()) {
        return;
    }
    let path_assertions = if observations.layout(frame).body.contains(&frame.pc) {
        let registers = frame.regs().into_iter().filter_map(|(name, register)| {
            let Val::Symbolic(sym) = register.read_last_if_initialized()? else { return None };
            Some((zencode::decode(symtab.to_str(*name)), *sym))
        });
        solver.observe_path_assertions(registers)
    } else {
        None
    };
    let call = json!({
        "function":zencode::decode(symtab.to_str(function)),
        "caller_function":zencode::decode(symtab.to_str(frame.function_name)),
        "caller_pc":frame.pc,
        "parent_instance":caller_instance,
        "in_region":frame.speculation_mode == SpeculationMode::On,
        "args":args.iter().map(argument).collect::<Vec<_>>(),
        "path_assertions":path_assertions,
    });
    ARM_CALLS.with_borrow_mut(|current| current.as_mut().unwrap_or(&mut observations.calls).entries.push(call));
}

#[cfg(test)]
#[path = "loop_observations_tests.rs"]
mod tests;
