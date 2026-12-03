//! 选定分支后，只特化随后执行所读取的状态。
use crate::bitvector::BV;
use crate::executor::{frame::LocalFrame, stats::region_cost as cost};
use crate::ir::{UVal, Val};
use crate::smt::{smtlib::Exp, BranchSelection, Solver, Sym, SymRemap};
use std::collections::HashMap;

pub(in crate::executor) fn branch<'ctx, B: BV>(
    frame: &mut LocalFrame<'_, B>,
    solver: &mut Solver<'ctx, B>,
    guard: &Exp<Sym>,
    truth: bool,
) {
    let Some(mut selection) = solver.join_branch_selection(guard, truth) else { return };
    if let Some(version) = frame.memory.ram_version() {
        let selected = solver.select_join_symbol(version, &mut selection);
        if selected != version {
            frame.memory_mut().set_ram_version(selected);
        }
    }
    let local = cost::make_mut(&mut frame.local_state);
    if let Some(cycles) = &mut local.cycles {
        select_value(cycles, solver, &mut selection);
    }
    for slot in local.vars.values_mut() {
        if let UVal::Init(value) = slot {
            select_value(value, solver, &mut selection);
        }
    }
    let selected_lets: Vec<_> = local
        .lets
        .iter()
        .filter_map(|(&name, slot)| {
            let UVal::Init(value) = slot else { return None };
            if !value.is_symbolic() {
                return None;
            }
            let mut selected = value.clone();
            select_value(&mut selected, solver, &mut selection);
            (&selected != value).then_some((name, UVal::Init(selected)))
        })
        .collect();
    if !selected_lets.is_empty() {
        cost::make_mut(&mut local.lets).extend(selected_lets);
    }
    local.regs.update_values(|_, value| select_value(value, solver, &mut selection));
    for value in local.expression_values.values_mut().chain(local.expression_retry_operands.iter_mut().flatten()) {
        select_value(value, solver, &mut selection);
    }
    for bindings in std::sync::Arc::make_mut(&mut frame.stack_vars) {
        for slot in std::sync::Arc::make_mut(bindings).values_mut() {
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
    let symbols = value.symbolic_variables();
    let choices: HashMap<_, _> = symbols
        .iter()
        .filter_map(|&guard| solver.selected_join_guard(guard, selection).map(|truth| (guard, truth)))
        .collect();
    if !choices.is_empty() {
        super::super::concrete_values::select_known(value, &choices);
    }
    let substitutions: HashMap<_, _> = symbols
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
