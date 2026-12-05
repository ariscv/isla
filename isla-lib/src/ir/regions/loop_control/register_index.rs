//! 从寄存器选择操作的下标反查局部来源。写入的数据和读回的内容不会传播到下标摘要。
use super::*;
use crate::ir::{SharedState, READ_REGISTER_FROM_VECTOR, WRITE_REGISTER_FROM_VECTOR};

pub(crate) fn bank_size(ty: &Ty<Name>) -> Option<usize> {
    match ty {
        Ty::FixedVector(n, element) if matches!(**element, Ty::Ref(_)) && *n > 1 => Some(*n as usize),
        _ => None,
    }
}

#[derive(Default, Debug)]
pub(crate) struct IndexParameters {
    /// 只传播参与数值运算的实参。返回值摘要供生成基址和偏移的辅助函数使用。
    returned: Vec<usize>,
    indices: Vec<(usize, usize)>,
}

fn scalar(ty: &Ty<Name>) -> bool {
    matches!(ty, Ty::I64 | Ty::I128 | Ty::Bits(_) | Ty::AnyBits)
}

fn returned_inputs(summaries: &HashMap<Name, IndexParameters>, callee: Name) -> &[usize] {
    summaries.get(&callee).map_or(&[], |summary| summary.returned.as_slice())
}

fn index_inputs<B: BV>(
    slice: &Slice<B>,
    sites: impl Iterator<Item = usize>,
    summaries: &HashMap<Name, IndexParameters>,
    banks: &HashMap<Name, usize>,
    shared: &SharedState<B>,
) -> BTreeMap<Name, usize> {
    let mut inputs = BTreeMap::<Name, usize>::new();
    for pc in sites {
        let Instr::Call(_, false, callee, args, _) = &slice.ir[pc] else { continue };
        let direct;
        let positions = if matches!(*callee, READ_REGISTER_FROM_VECTOR | WRITE_REGISTER_FROM_VECTOR) {
            let Some(Exp::Id(bank)) = args.last() else { continue };
            let Some(&count) = banks.get(bank).or_else(|| shared.register_banks.get(bank)) else { continue };
            direct = [(0, count)];
            &direct[..]
        } else if let Some(summary) = summaries.get(callee) {
            &summary.indices
        } else {
            continue;
        };
        for &(position, count) in positions {
            for input in slice.inputs(
                pc,
                &args[position],
                |callee| returned_inputs(summaries, callee),
                |name| shared.registers.contains_key(&name),
            ) {
                inputs.entry(input).and_modify(|size| *size = (*size).max(count)).or_insert(count);
            }
        }
    }
    inputs
}

fn local_banks<B>(params: &[(Name, &Ty<Name>)], body: &[Instr<Name, B>]) -> HashMap<Name, usize> {
    params
        .iter()
        .map(|(name, ty)| (name, *ty))
        .chain(body.iter().filter_map(|instr| match instr {
            Instr::Decl(name, ty, _) | Instr::Init(name, ty, ..) => Some((name, ty)),
            _ => None,
        }))
        .filter_map(|(name, ty)| Some((*name, bank_size(ty)?)))
        .collect()
}

fn parameters<B: BV>(shared: &SharedState<B>, primitives: &Primitives<B>) -> HashMap<Name, IndexParameters> {
    let mut graph = petgraph::graph::DiGraph::<Name, ()>::new();
    let nodes: HashMap<_, _> = shared.functions.keys().map(|name| (*name, graph.add_node(*name))).collect();
    let mut has_bank_access = false;
    for (&function, (_, _, body)) in &shared.functions {
        for instr in *body {
            if let Instr::Call(_, false, callee, _, _) = instr {
                has_bank_access |= matches!(*callee, READ_REGISTER_FROM_VECTOR | WRITE_REGISTER_FROM_VECTOR);
                if let Some(&node) = nodes.get(callee) {
                    graph.update_edge(nodes[&function], node, ());
                }
            }
        }
    }
    let mut summaries = HashMap::new();
    if !has_bank_access {
        return summaries;
    }
    for component in petgraph::algo::kosaraju_scc(&graph) {
        // 与效应摘要相同，先处理被调函数。环内只使用向环外调用的摘要。
        let mut complete = Vec::new();
        for node in component {
            let function = graph[node];
            let (params, ret, body) = &shared.functions[&function];
            if !params.iter().any(|(_, ty)| scalar(ty)) {
                continue;
            }
            let banks = local_banks(params, body);
            // 回溯此函数的定义只需要控制流图及通过地址逃逸的槽。
            let cfg = RegionCfg::new(body, RegionOptions::default());
            let address_taken = address_taken(body);
            let mut returns = BTreeSet::new();
            let slice = Slice::new(body, &cfg, primitives, &address_taken);
            let reachable = cfg.reachable_instructions();
            if scalar(ret) {
                for &pc in &reachable {
                    if matches!(body.get(pc), Some(Instr::End)) {
                        returns.extend(slice.inputs(
                            pc,
                            &Exp::Id(RETURN),
                            |callee| returned_inputs(&summaries, callee),
                            |name| shared.registers.contains_key(&name),
                        ));
                    }
                }
            }
            let inputs =
                index_inputs(&slice, reachable.into_iter().filter(|&pc| pc < body.len()), &summaries, &banks, shared);
            let mut summary = IndexParameters::default();
            for (position, (name, _)) in params.iter().enumerate().filter(|(_, (_, ty))| scalar(ty)) {
                if returns.contains(name) {
                    summary.returned.push(position);
                }
                if let Some(&count) = inputs.get(name) {
                    summary.indices.push((position, count));
                }
            }
            if !summary.returned.is_empty() || !summary.indices.is_empty() {
                complete.push((function, summary));
            }
        }
        summaries.extend(complete);
    }
    summaries
}

impl<B: BV> FunctionRegions<B> {
    pub(super) fn register_index_slots(
        &self,
        function: Name,
        shared: &SharedState<B>,
        slice: &Slice<B>,
    ) -> Vec<(Name, Ty<Name>, usize)> {
        let summaries = shared.register_indices.get_or_init(|| parameters(shared, slice.primitives));
        let instrs = slice.members.iter().map(|&pc| &self.instrs[pc]);
        if !instrs.clone().any(|instr| {
            matches!(instr, Instr::Call(_, false, callee, _, _)
            if matches!(*callee, READ_REGISTER_FROM_VECTOR | WRITE_REGISTER_FROM_VECTOR)
                || summaries.get(callee).is_some_and(|summary| !summary.indices.is_empty()))
        }) {
            return Vec::new();
        }
        // 顶层 let 和寄存器初始化器没有函数签名，局部类型仍由 Decl / Init 提供。
        let params = shared.functions.get(&function).map_or(&[][..], |(params, _, _)| params.as_slice());
        let banks = local_banks(params, &self.instrs);
        index_inputs(slice, slice.members.iter().copied(), summaries, &banks, shared)
            .into_iter()
            .filter_map(|(name, count)| {
                if slice.address_taken.contains(&name) || shared.registers.contains_key(&name) {
                    return None;
                }
                let ty = self
                    .slot_type(name)
                    .or_else(|| params.iter().find(|(slot, _)| *slot == name).map(|(_, ty)| (*ty).clone()))?;
                scalar(&ty).then_some((name, ty, count))
            })
            .collect()
    }
}
