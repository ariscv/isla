// BSD 2-Clause License
//
// Copyright (c) 2022 Alasdair Armstrong
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright
// notice, this list of conditions and the following disclaimer in the
// documentation and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

use petgraph::algo::dominators::{self, Dominators};
use petgraph::graph::NodeIndex;
use petgraph::visit::EdgeRef;
use petgraph::Direction;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

use super::linearize::*;
use super::linearize_policy::closed_scalar_expression;
use super::ssa::*;
use super::*;

use crate::source_loc::SourceLoc;

fn has_phi_child<B: BV>(cfg: &CFG<B>, ix: NodeIndex) -> bool {
    for child in cfg.graph.neighbors_directed(ix, Direction::Outgoing) {
        if !cfg.graph[child].phis.is_empty() {
            return true;
        }
    }
    false
}

fn insert_block_markers<B: BV>(cfg: &mut CFG<B>, symtab: &mut Symtab) -> HashMap<NodeIndex, SSAName> {
    let mut inits = Vec::new();
    let mut markers = HashMap::new();

    for ix in cfg.graph.node_indices() {
        if !has_phi_child(cfg, ix) {
            continue;
        };

        let marker = SSAName::new(symtab.gensym());
        markers.insert(ix, marker);
        cfg.graph[ix].instrs.push(BlockInstr::Copy(BlockLoc::Id(marker), Exp::Bool(true), SourceLoc::unknown()));

        let mut children = cfg.graph.neighbors_directed(ix, Direction::Outgoing).detach();
        let mut visited = HashSet::new();
        while let Some(child) = children.next_node(&cfg.graph) {
            if !visited.contains(&child) {
                cfg.graph[child].instrs.push(BlockInstr::Copy(
                    BlockLoc::Id(marker),
                    Exp::Bool(false),
                    SourceLoc::unknown(),
                ));
                visited.insert(child);
            }
        }

        inits.push(BlockInstr::Init(marker, Ty::Bool, Exp::Bool(false), SourceLoc::unknown()))
    }

    inits.append(&mut cfg.graph[cfg.root].instrs);
    cfg.graph[cfg.root].instrs = inits;

    markers
}

// Propagate code from pure blocks upwards into parent blocks.
//
// Assumes the graph is in SSA form
fn propagate_upwards<B: BV>(cfg: &mut CFG<B>, types: &HashMap<Name, Ty<Name>>) {
    let mut upward_moves = 1;

    while upward_moves > 0 {
        upward_moves = 0;
        'each_node: for node in cfg.graph.node_indices() {
            if cfg.graph[node].instrs.is_empty() && cfg.graph[node].phis.is_empty() {
                continue;
            };

            let mut parents = cfg.graph.neighbors_directed(node, Direction::Incoming);

            if let Some(parent) = parents.next() {
                // Continue if the node has more than a single parent
                for other_parent in parents {
                    if parent != other_parent {
                        continue 'each_node;
                    };
                }

                // 单一前驱仍可能沿另一条出边绕过本块，只有全部出边到达本块才覆盖父块的到达域。
                let covers_parent =
                    cfg.graph.neighbors_directed(parent, Direction::Outgoing).all(|child| child == node);
                if !cfg.graph[node].is_pure(types, covers_parent) {
                    continue;
                }

                let mut phis = Vec::new();
                for (id, args) in std::mem::take(&mut cfg.graph[node].phis) {
                    let ty = &types[&id.base_name()];
                    // We never have to insert ites for phi functions with unit
                    // types, and in fact cannot because unit is always concrete.
                    match ty {
                        Ty::Unit => phis.push(BlockInstr::Copy(BlockLoc::Id(id), Exp::Unit, SourceLoc::unknown())),
                        _ => single_parent_phi(id, &args, node, cfg, &mut phis),
                    }
                }
                cfg.graph[parent].instrs.append(&mut phis);

                let mut child_instrs = std::mem::take(&mut cfg.graph[node].instrs);
                cfg.graph[parent].instrs.append(&mut child_instrs);

                upward_moves += 1
            }
        }
    }
}

fn single_parent_phi<B: BV>(
    id: SSAName,
    args: &[SSAName],
    n: NodeIndex,
    cfg: &CFG<B>,
    block_instrs: &mut Vec<BlockInstr<B>>,
) {
    if args.is_empty() {
        return;
    };

    let mut conds: HashMap<usize, Exp<SSAName>> = HashMap::new();

    for edge in cfg.graph.edges_directed(n, Direction::Incoming) {
        let parent = edge.source();

        let cond = cfg.graph[parent].terminator.jump_tree().unwrap().extract(edge.weight().1.path().unwrap());
        match conds.entry(edge.weight().0) {
            Entry::Occupied(o) => {
                let (edge_number, exp) = o.remove_entry();
                conds.insert(edge_number, short_circuit_or(cond, exp));
            }
            Entry::Vacant(v) => {
                v.insert(cond);
            }
        }
    }

    let mut conds: Vec<(usize, Exp<SSAName>)> = conds.drain().collect();
    conds.sort_by(|(n, _), (m, _)| n.cmp(m));

    let mut phi_ite_args: Vec<Exp<SSAName>> = Vec::new();
    for (cond, id) in conds.drain(..).zip(args.iter()) {
        phi_ite_args.push(cond.1);
        phi_ite_args.push(Exp::Id(*id));
    }

    block_instrs.push(BlockInstr::Call(BlockLoc::Id(id), false, ITE_PHI, phi_ite_args, SourceLoc::unknown()))
}

#[allow(clippy::too_many_arguments)]
fn partial_linearize_phi<B: BV>(
    label: &mut Option<usize>,
    id: SSAName,
    args: &[SSAName],
    n: NodeIndex,
    cfg: &CFG<B>,
    block_markers: &HashMap<NodeIndex, SSAName>,
    names: &mut HashMap<SSAName, Name>,
    symtab: &mut Symtab,
    linearized: &mut Vec<LabeledInstr<B>>,
) {
    let mut conds: HashMap<usize, Exp<SSAName>> = HashMap::new();

    for edge in cfg.graph.edges_directed(n, Direction::Incoming) {
        let parent = edge.source();
        let marker = block_markers[&parent];

        let cond = cfg.graph[parent].terminator.jump_tree().unwrap().extract(edge.weight().1.path().unwrap());

        match conds.entry(edge.weight().0) {
            Entry::Occupied(o) => {
                let (edge_number, exp) = o.remove_entry();
                conds.insert(edge_number, short_circuit_or(short_circuit_and(Exp::Id(marker), cond), exp));
            }
            Entry::Vacant(v) => {
                v.insert(short_circuit_and(Exp::Id(marker), cond));
            }
        }
    }

    let mut conds: Vec<(usize, Exp<SSAName>)> = conds.drain().collect();
    conds.sort_by(|(n, _), (m, _)| n.cmp(m));

    let mut phi_ite_args: Vec<Exp<Name>> = Vec::new();
    for (cond, id) in conds.iter().zip(args.iter()) {
        phi_ite_args.push(unssa_exp(&cond.1, symtab, names));
        phi_ite_args.push(Exp::Id(id.unssa(symtab, names)));
    }

    linearized.push(apply_label(
        label,
        Instr::Call(Loc::Id(id.unssa(symtab, names)), false, ITE_PHI, phi_ite_args, SourceLoc::unknown()),
    ))
}

fn partial_linearize_block<B: BV>(
    n: NodeIndex,
    cfg: &CFG<B>,
    dominators: &Dominators<NodeIndex>,
    block_markers: &HashMap<NodeIndex, SSAName>,
    names: &mut HashMap<SSAName, Name>,
    types: &HashMap<Name, Ty<Name>>,
    symtab: &mut Symtab,
    linearized: &mut Vec<LabeledInstr<B>>,
) {
    let block = cfg.graph.node_weight(n).unwrap();
    let mut label = block.label;

    for (id, args) in &block.phis {
        if args.is_empty() {
            continue;
        };

        let ty = &types[&id.base_name()];

        linearized
            .push(apply_label(&mut label, Instr::Decl(id.unssa(symtab, names), ty.clone(), SourceLoc::unknown())));

        // We never have to insert ites for phi functions with unit
        // types, and in fact cannot because unit is always concrete.
        match ty {
            Ty::Unit => (),
            _ => partial_linearize_phi(&mut label, *id, args, n, cfg, block_markers, names, symtab, linearized),
        }
    }

    for instr in &block.instrs {
        if let Some((id, prev_id)) = instr.write_ssa() {
            if instr.declares().is_none() {
                let ty = types[&id.base_name()].clone();
                let instr = match prev_id {
                    Some(prev_id) => Instr::Init(
                        id.unssa(symtab, names),
                        ty,
                        Exp::Id(prev_id.unssa_ex(symtab, names)),
                        SourceLoc::unknown(),
                    ),
                    None => Instr::Decl(id.unssa(symtab, names), ty, SourceLoc::unknown()),
                };
                linearized.push(apply_label(&mut label, instr))
            }
        }
        linearized.push(apply_label(&mut label, unssa_block_instr(instr, symtab, names)))
    }

    match &block.terminator {
        // A multi-jump terminator becomes a sequence of jump
        // instructions followed by a final goto instruction. Since
        // the condition for the final goto can be omitted, we sort
        // the conditions in the jump tree by their complexity so we
        // can omit the most complex one.
        Terminator::MultiJump(tree) => {
            let mut targets: Vec<(usize, Exp<SSAName>)> =
                tree.targets().drain(..).map(|target| (target, tree.condition_for(target))).collect();
            targets.sort_by(|(_, exp1), (_, exp2)| exp1.size_heuristic().cmp(&exp2.size_heuristic()));
            assert!(!targets.is_empty());

            for (target, exp) in &targets[0..targets.len() - 1] {
                linearized.push(apply_label(
                    &mut label,
                    Instr::Jump(unssa_exp(exp, symtab, names), *target, SourceLoc::unknown()),
                ))
            }

            linearized.push(apply_label(&mut label, Instr::Goto(targets[targets.len() - 1].0)))
        }

        // For an end terminator we need to find the last time the
        // RETURN variable was assigned to in the SSA graph. This must
        // either be in our node, or a strict dominator of our node.
        Terminator::End => {
            let mut last_return = None;

            'find_last_return: for ix in [n].iter().copied().chain(dominators.strict_dominators(n).unwrap()) {
                let node = &cfg.graph[ix];
                for instr in node.instrs.iter().rev() {
                    if let Some((id, _)) = instr.write_ssa() {
                        if id.base_name() == RETURN {
                            last_return = Some(id);
                            break 'find_last_return;
                        }
                    }
                }
                for (id, _) in &node.phis {
                    if id.base_name() == RETURN {
                        last_return = Some(*id);
                        break 'find_last_return;
                    }
                }
            }

            assert!(last_return.is_some());

            linearized.push(apply_label(
                &mut label,
                Instr::Copy(Loc::Id(RETURN), Exp::Id(last_return.unwrap().unssa(symtab, names)), SourceLoc::unknown()),
            ));
            linearized.push(apply_label(&mut label, Instr::End))
        }

        Terminator::Exit(cause, info) => linearized.push(apply_label(&mut label, Instr::Exit(*cause, *info))),
        Terminator::Arbitrary => linearized.push(apply_label(&mut label, Instr::Arbitrary)),

        Terminator::Jump(_, _, _) | Terminator::Continue | Terminator::Goto(_) => {
            panic!("Invalid terminator in partial_linearize_block")
        }
    }
}

pub fn partial_linearize<B: BV>(
    instrs: Vec<Instr<Name, B>>,
    args: &[Name],
    arg_tys: &[Ty<Name>],
    ret_ty: &Ty<Name>,
    symtab: &mut Symtab,
) -> Vec<Instr<Name, B>> {
    use LabeledInstr::*;

    assert_eq!(args.len(), arg_tys.len(), "函数参数与类型数量不一致");
    let labeled = prune_labels(label_instrs(instrs.clone()));
    let mut cfg = CFG::new(&labeled);
    let mut types = cfg.all_vars_typed(ret_ty);
    types.extend(args.iter().copied().zip(arg_tys.iter().cloned()));
    // SSA 只改写局部目的槽。合成分支条件时也会提前计算内层条件。
    if petgraph::algo::toposort(&cfg.graph, None).is_err()
        || instrs.iter().any(|instr| match instr {
            Instr::Jump(exp, ..) => !closed_scalar_expression(exp, &|id| types.get(id)),
            _ => match regions::instruction_operands(instr).1 {
                Some(Loc::Id(id)) => args.contains(id) || !types.contains_key(id),
                Some(_) => true,
                None => false,
            },
        })
    {
        return instrs;
    }
    cfg.ssa();
    cfg.label_every_block();
    cfg.to_multi_jump();

    loop {
        propagate_upwards(&mut cfg, &types);
        let merges = cfg.merge_multi_jumps();
        if merges == 0 {
            break;
        };
    }

    let block_markers = insert_block_markers(&mut cfg, symtab);
    let dominators = dominators::simple_fast(&cfg.graph, cfg.root);

    // {
    //     let stdout = std::io::stdout();
    //     let mut handle = stdout.lock();
    //     cfg.dot(&mut handle, symtab, &types);
    // }

    types.extend(cfg.all_vars_typed(ret_ty));

    let mut linearized = Vec::new();
    let mut names = HashMap::new();

    linearized.push(Unlabeled(Instr::Goto(cfg.graph[cfg.root].label.unwrap())));

    for ix in cfg.graph.node_indices() {
        partial_linearize_block(ix, &cfg, &dominators, &block_markers, &mut names, &types, symtab, &mut linearized)
    }

    unlabel_instrs(linearized)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b129::B129;
    use crate::bitvector::b64::B64;
    use crate::executor::{execute_ir_function_with_limits, Run, TaskState};
    use crate::register::RegisterBindings;
    use std::sync::Mutex;

    fn check_result<B: BV>(
        mut symtab: Symtab,
        params: Vec<Name>,
        types: Vec<Ty<Name>>,
        body: Vec<Instr<Name, B>>,
        inputs: &[Val<B>],
        expected: Val<B>,
    ) {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let entry = symtab.intern("zentry");
        let body = partial_linearize(body, &params, &types, &Ty::Bool, &mut symtab);
        let defs = [Def::Val(entry, types, Ty::Bool), Def::Fn(entry, params, body)];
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
        let output = Mutex::new(Vec::new());
        execute_ir_function_with_limits(
            "zentry",
            inputs,
            &shared,
            &RegisterBindings::new(),
            &Bindings::default(),
            &output,
            &|_, _, result, _, _, output| match result {
                Ok((Run::Finished(value), _)) => output.lock().unwrap().push(value),
                Err((error, _)) => panic!("线性化后的具体路径失败：{error}"),
                _ => panic!("线性化后的具体路径没有正常返回"),
            },
            TaskState::new(),
        );
        assert_eq!(output.into_inner().unwrap(), [expected]);
    }

    #[test]
    fn bypassed_branch_never_evaluates_overflowing_conversion() {
        for (op, zero) in [
            (Op::Unsigned(64), Exp::I64(0)),
            (Op::Signed(64), Exp::I64(0)),
            (Op::ZeroExtend(65), Exp::Call(Op::ZeroExtend(65), vec![Exp::Bits(B64::zeros(8))])),
        ] {
            let mut symtab = Symtab::new();
            let guard = symtab.intern("zguard");
            let wide = symtab.intern("zwide");
            let source = SourceLoc::unknown();
            let expr = Exp::Call(Op::Eq, vec![Exp::Call(op, vec![Exp::Id(wide)]), zero]);
            check_result(
                symtab,
                vec![guard, wide],
                vec![Ty::Bool, Ty::Bits(128)],
                vec![
                    Instr::Jump(Exp::Id(guard), 3, source),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
                    Instr::End,
                    Instr::Copy(Loc::Id(RETURN), expr, source),
                    Instr::End,
                ],
                &[Val::Bool(false), Val::Bits(B129::zeros(128).set_slice(96, B129::BIT_ONE))],
                Val::Bool(true),
            );
        }
    }

    #[test]
    fn bypassed_branch_never_evaluates_overflowing_condition() {
        let mut symtab = Symtab::new();
        let guard = symtab.intern("zguard");
        let wide = symtab.intern("zwide");
        let source = SourceLoc::unknown();
        let converted = Exp::Call(Op::Unsigned(64), vec![Exp::Id(wide)]);
        let condition = Exp::Call(Op::Eq, vec![converted, Exp::I64(0)]);
        check_result(
            symtab,
            vec![guard, wide],
            vec![Ty::Bool, Ty::Bits(128)],
            vec![
                Instr::Jump(Exp::Id(guard), 3, source),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
                Instr::End,
                Instr::Jump(condition, 6, source),
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
                Instr::End,
                Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
                Instr::End,
            ],
            &[Val::Bool(false), Val::Bits(B129::zeros(128).set_slice(96, B129::BIT_ONE))],
            Val::Bool(true),
        );
    }

    #[test]
    fn bypassed_outer_branch_never_evaluates_an_inner_phi() {
        for (outer, inner, expected) in [(false, false, true), (true, false, false), (true, true, true)] {
            let mut symtab = Symtab::new();
            let a = symtab.intern("za");
            let b = symtab.intern("zb");
            let source = SourceLoc::unknown();
            check_result::<B64>(
                symtab,
                vec![a, b],
                vec![Ty::Bool, Ty::Bool],
                vec![
                    Instr::Jump(Exp::Id(a), 3, source),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
                    Instr::End,
                    Instr::Jump(Exp::Id(b), 6, source),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
                    Instr::Goto(7),
                    Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
                    Instr::End,
                ],
                &[Val::Bool(outer), Val::Bool(inner)],
                Val::Bool(expected),
            );
        }
    }

    #[test]
    fn leaves_a_branch_that_reads_model_state_guarded() {
        let mut symtab = Symtab::new();
        let condition = symtab.intern("zcondition");
        let register = symtab.intern("zdevice_state");
        let source = SourceLoc::unknown();
        let instrs: Vec<Instr<Name, B64>> = vec![
            Instr::Jump(Exp::Id(condition), 3, source),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
            Instr::End,
            Instr::Jump(Exp::Id(register), 6, source),
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(false), source),
            Instr::End,
            Instr::Copy(Loc::Id(RETURN), Exp::Bool(true), source),
            Instr::End,
        ];
        let rewritten = partial_linearize(instrs, &[condition], &[Ty::Bool], &Ty::Bool, &mut symtab);
        assert_eq!(rewritten.len(), 8);
        assert!(matches!(rewritten[0], Instr::Jump(Exp::Id(id), 3, _) if id == condition));
        assert!(matches!(rewritten[3], Instr::Jump(Exp::Id(id), 6, _) if id == register));
    }
}
