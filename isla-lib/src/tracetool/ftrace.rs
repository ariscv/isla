//! 从已有 SMT Function 事件投影函数调用与返回。
use super::{TraceHandler, TracePerPath};
use crate::bitvector::BV;
use crate::error::ExecError;
use crate::ir::Symtab;
use crate::smt::{Event, Model, Trace};

impl TracePerPath {
    pub(crate) fn capture_function_trace<B: BV>(&mut self, trace: &Trace<B>) {
        // SMT trace 已经保存共享的调用/返回事件；仅在路径交付时按执行顺序投影。
        self.function_trace = trace
            .events_with_guards_rev()
            .filter_map(|(event, guard)| match event {
                Event::Function { name, call } => Some((*name, *call, guard.cloned())),
                _ => None,
            })
            .collect();
        self.function_trace.reverse();
    }

    pub(crate) fn concretize_functions<B: BV>(&mut self, model: &mut Model<B>) -> Result<(), ExecError> {
        let mut active = Vec::with_capacity(self.function_trace.len());
        for (name, call, guard) in &self.function_trace {
            if let Some(guard) = guard {
                if !model.concretize_guard(guard)? {
                    continue;
                }
            }
            active.push((*name, *call, None));
        }
        self.function_trace = active;
        Ok(())
    }
    pub(super) fn render_functions(&self, handler: &TraceHandler, symtab: &Symtab, lines: &mut Vec<String>) {
        if handler.ftrace_enabled() {
            for (name, call, guard) in &self.function_trace {
                let mut line =
                    format!("function_{} function={}", if *call { "call" } else { "return" }, symtab.to_str(*name));
                if let Some(guard) = guard {
                    use std::fmt::Write;
                    write!(line, " guard={guard:?}").unwrap();
                }
                lines.push(line);
            }
        }
    }
}
