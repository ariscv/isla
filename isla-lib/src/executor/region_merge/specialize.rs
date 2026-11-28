//! 选定分支后，只特化随后执行所读取的状态。
use crate::bitvector::BV;
use crate::executor::{frame::LocalFrame, stats::region_cost as cost};
use crate::ir::{UVal, Val};
use crate::smt::{smtlib::Exp, BranchSelection, Solver, Sym, SymRemap};
use std::collections::HashMap;

#[derive(Clone)]
pub(in crate::executor) struct RamJoin {
    pub condition: Sym,
    pub version: Sym,
    pub a: Sym,
    pub b: Sym,
}

impl RamJoin {
    pub(in crate::executor) fn remap(&mut self, remap: &SymRemap) {
        self.condition = remap.get(self.condition);
        self.version = remap.get(self.version);
        self.a = remap.get(self.a);
        self.b = remap.get(self.b);
    }
}

pub(in crate::executor) fn branch<'ctx, B: BV>(
    frame: &mut LocalFrame<'_, B>,
    solver: &mut Solver<'ctx, B>,
    guard: &Exp<Sym>,
    truth: bool,
) {
    let Some(mut selection) = solver.join_branch_selection(guard, truth) else { return };
    if frame.local_state.ram_join.is_some() {
        if let Some(version) = frame.memory.ram_version() {
            let selected = solver.select_join_symbol(version, &mut selection);
            if selected != version {
                frame.memory_mut().set_ram_version(selected);
            }
        }
    }
    let local = cost::make_mut(&mut frame.local_state);
    for slot in local.vars.values_mut().chain(local.lets.values_mut()) {
        if let UVal::Init(value) = slot {
            select_value(value, solver, &mut selection);
        }
    }
    local.regs.update_values(|value| select_value(value, solver, &mut selection));
    for value in local.expression_values.values_mut().chain(local.expression_retry_operands.iter_mut().flatten()) {
        select_value(value, solver, &mut selection);
    }
    for bindings in std::sync::Arc::make_mut(&mut frame.stack_vars) {
        for slot in bindings.values_mut() {
            if let UVal::Init(value) = slot {
                select_value(value, solver, &mut selection);
            }
        }
    }
    if let Some((_, value)) = &mut frame.pending_retry_operand {
        select_value(value, solver, &mut selection);
    }
}

fn select_value<'ctx, B: BV>(value: &mut Val<B>, solver: &mut Solver<'ctx, B>, selection: &mut BranchSelection<'ctx>) {
    if let Val::Symbolic(symbol) = value {
        *symbol = solver.select_join_symbol(*symbol, selection);
        return;
    }
    let substitutions: HashMap<_, _> = value
        .symbolic_variables()
        .into_iter()
        .filter_map(|symbol| {
            let selected = solver.select_join_symbol(symbol, selection);
            (selected != symbol).then_some((symbol, selected))
        })
        .collect();
    if !substitutions.is_empty() {
        *value = value.remap_symbols(&SymRemap::for_value_substitution(substitutions));
    }
}
