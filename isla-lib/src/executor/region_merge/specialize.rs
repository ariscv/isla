//! 选定分支后，只特化随后执行所读取的状态。
use crate::bitvector::BV;
use crate::executor::{frame::LocalFrame, stats::region_cost as cost};
use crate::ir::{BindingSymbols, Bindings, UVal, Val};
use crate::smt::{smtlib::Exp, BranchSelection, Solver, Sym, SymRemap};
use std::collections::HashMap;
use std::sync::Arc;

pub(in crate::executor) fn branch<'ctx, B: BV>(
    frame: &mut LocalFrame<'_, B>,
    solver: &mut Solver<'ctx, B>,
    guard: &Exp<Sym>,
    truth: bool,
) {
    if !solver.has_any_join_selector() {
        return;
    }

    let val_is_candidate = |value: &Val<B>| match value {
        Val::Symbolic(symbol) => solver.has_join_choice(*symbol),
        _ => value.symbolic_variables().into_iter().any(|symbol| solver.has_join_selector(symbol)),
    };
    let has_candidate_in = |symbols: &BindingSymbols| {
        symbols.direct.iter().any(|&sym| solver.has_join_choice(sym))
            || symbols.nested.iter().any(|&sym| solver.has_join_selector(sym))
    };
    let local = &frame.local_state;
    let has_candidate = frame.memory.any_symbolic_state(|slot| solver.has_join_choice(slot.symbol))
        || local.cycles.as_ref().is_some_and(val_is_candidate)
        || binding_values(&local.vars).any(val_is_candidate)
        || has_candidate_in(local.lets.symbols())
        || has_candidate_in(local.regs.symbols())
        || local
            .expression_values
            .values()
            .chain(local.expression_retry_operands.iter().flatten())
            .any(val_is_candidate)
        || frame.stack_vars.iter().any(|bindings| has_candidate_in(bindings.symbols()))
        || frame.pending_retry_operand.as_ref().is_some_and(|(_, value)| val_is_candidate(value));
    if !has_candidate {
        return;
    }

    let mut selection = solver.live_branch_selection(guard, truth);
    let memory_matches =
        frame.memory.any_symbolic_state(|slot| solver.choice_matches_selection(slot.symbol, &selection));
    let matches = |value: &Val<B>| val_matches(value, solver, &selection);
    let cycles_match = local.cycles.as_ref().is_some_and(matches);
    let vars_match = binding_values(&local.vars).any(matches);
    let lets_match = symbols_match(local.lets.symbols(), solver, &selection);
    let regs_match = symbols_match(local.regs.symbols(), solver, &selection);
    let expressions_match =
        local.expression_values.values().chain(local.expression_retry_operands.iter().flatten()).any(matches);
    let local_matches = cycles_match || vars_match || lets_match || regs_match || expressions_match;
    let stack_matches = frame.stack_vars.iter().any(|bindings| symbols_match(bindings.symbols(), solver, &selection));
    let pending_matches = frame.pending_retry_operand.as_ref().is_some_and(|(_, value)| matches(value));
    if !(memory_matches || local_matches || stack_matches || pending_matches) {
        return;
    }

    frame.memory.validate_symbolic_state(solver);
    if memory_matches {
        crate::memory::Memory::map_symbolic_state(&mut frame.memory, |slot| {
            solver.select_join_symbol(slot.symbol, &mut selection)
        });
    }
    if local_matches {
        let local = cost::make_mut(&mut frame.local_state);
        if cycles_match {
            select_value(local.cycles.as_mut().unwrap(), solver, &mut selection);
        }
        if vars_match {
            for slot in local.vars.values_mut() {
                if let UVal::Init(value) = slot {
                    select_value(value, solver, &mut selection);
                }
            }
        }
        if lets_match {
            let selected_lets: Vec<_> = local
                .lets
                .iter()
                .filter_map(|(&name, slot)| {
                    let UVal::Init(value) = slot else { return None };
                    if !val_matches(value, solver, &selection) {
                        return None;
                    }
                    let mut selected = value.clone();
                    select_value(&mut selected, solver, &mut selection).then_some((name, UVal::Init(selected)))
                })
                .collect();
            if !selected_lets.is_empty() {
                cost::make_mut(&mut local.lets).extend(selected_lets);
            }
        }
        if regs_match {
            local.regs.update_values(|_, value| select_value(value, solver, &mut selection));
        }
        if expressions_match {
            for value in
                local.expression_values.values_mut().chain(local.expression_retry_operands.iter_mut().flatten())
            {
                select_value(value, solver, &mut selection);
            }
        }
    }

    if stack_matches {
        for bindings in Arc::make_mut(&mut frame.stack_vars) {
            if symbols_match(bindings.symbols(), solver, &selection) {
                for slot in Arc::make_mut(bindings).values_mut() {
                    if let UVal::Init(value) = slot {
                        select_value(value, solver, &mut selection);
                    }
                }
            }
        }
    }
    if pending_matches {
        let (_, value) = frame.pending_retry_operand.as_mut().unwrap();
        select_value(value, solver, &mut selection);
    }
}

fn binding_values<'a, B: BV>(bindings: &'a Bindings<'_, B>) -> impl Iterator<Item = &'a Val<B>> {
    bindings.values().filter_map(|slot| match slot {
        UVal::Init(value) => Some(value),
        UVal::Uninit(_) => None,
    })
}

fn symbols_match<'ctx, B: BV>(
    symbols: &BindingSymbols,
    solver: &Solver<'ctx, B>,
    selection: &BranchSelection<'ctx>,
) -> bool {
    symbols.direct.iter().any(|&sym| solver.choice_matches_selection(sym, selection))
        || symbols.nested.iter().any(|&sym| solver.selector_matches_selection(sym, selection))
}

fn val_matches<'ctx, B: BV>(value: &Val<B>, solver: &Solver<'ctx, B>, selection: &BranchSelection<'ctx>) -> bool {
    match value {
        Val::Symbolic(symbol) => solver.choice_matches_selection(*symbol, selection),
        _ => value.symbolic_variables().into_iter().any(|symbol| solver.selector_matches_selection(symbol, selection)),
    }
}

fn select_value<'ctx, B: BV>(
    value: &mut Val<B>,
    solver: &mut Solver<'ctx, B>,
    selection: &mut BranchSelection<'ctx>,
) -> bool {
    if let Val::Symbolic(symbol) = value {
        let selected = solver.select_join_symbol(*symbol, selection);
        return std::mem::replace(symbol, selected) != selected;
    }
    let symbols = value.symbolic_variables();
    let choices: HashMap<_, _> = symbols
        .iter()
        .filter_map(|&guard| solver.selected_join_guard(guard, selection).map(|truth| (guard, truth)))
        .collect();
    let mut changed = false;
    if !choices.is_empty() {
        let before = value.clone();
        super::super::concrete_values::select_known(value, &choices);
        changed = *value != before;
    }
    let substitutions: HashMap<_, _> = symbols
        .into_iter()
        .filter_map(|symbol| {
            let selected = solver.select_join_symbol(symbol, selection);
            (selected != symbol).then_some((symbol, selected))
        })
        .collect();
    if !substitutions.is_empty() {
        let selected = value.remap_symbols(&SymRemap::for_value_substitution(substitutions));
        changed |= selected != *value;
        *value = selected;
    }
    changed
}
