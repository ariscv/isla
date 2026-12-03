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

struct Flow<'a, B> {
    definitions: HashMap<Name, Option<&'a Instr<Name, B>>>,
    indices: Vec<(&'a Exp<Name>, usize)>,
}

impl<'a, B: BV> Flow<'a, B> {
    fn new(
        instrs: impl Iterator<Item = &'a Instr<Name, B>>,
        summaries: &HashMap<Name, IndexParameters>,
        banks: &HashMap<Name, usize>,
        shared: &SharedState<B>,
    ) -> Self {
        let mut flow = Self { definitions: HashMap::new(), indices: Vec::new() };
        for instr in instrs {
            if let Instr::Call(_, false, callee, args, _) = instr {
                if matches!(*callee, READ_REGISTER_FROM_VECTOR | WRITE_REGISTER_FROM_VECTOR) {
                    if let Some(Exp::Id(bank)) = args.last() {
                        if let Some(&count) = banks.get(bank).or_else(|| shared.register_banks.get(bank)) {
                            flow.indices.push((&args[0], count));
                        }
                    }
                } else if let Some(summary) = summaries.get(callee) {
                    flow.indices.extend(summary.indices.iter().map(|&(position, count)| (&args[position], count)));
                }
            }
            // 多次赋值的槽可能在不同轮或不同分支中含有不同值，不能作为透明的转发。
            if !matches!(instr, Instr::Decl(..)) {
                if let Some((name, _)) = destination(instr) {
                    if shared.registers.contains_key(&name) {
                        continue;
                    }
                    flow.definitions.entry(name).and_modify(|source| *source = None).or_insert(Some(instr));
                }
            }
        }
        flow
    }

    fn inputs(
        &self,
        root: &Exp<Name>,
        summaries: &HashMap<Name, IndexParameters>,
        primitives: &Primitives<B>,
    ) -> BTreeSet<Name> {
        let mut result = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![root];
        while let Some(exp) = pending.pop() {
            match exp {
                Exp::Call(op, args)
                    if matches!(
                        op,
                        Op::Add
                            | Op::Sub
                            | Op::Bvadd
                            | Op::Bvsub
                            | Op::Bvmul
                            | Op::Unsigned(_)
                            | Op::Signed(_)
                            | Op::ZeroExtend(_)
                            | Op::Bvand
                            | Op::Bvor
                            | Op::Concat
                    ) =>
                {
                    pending.extend(args);
                }
                Exp::Id(name) if seen.insert(*name) => match self.definitions.get(name) {
                    None => {
                        result.insert(*name);
                    }
                    Some(Some(Instr::Copy(Loc::Id(_), exp @ Exp::Call(Op::Add, args), _)))
                        if args.iter().any(|arg| matches!(arg, Exp::Id(input) if input == name)) =>
                    {
                        // 逐轮自增的槽也依赖入口值。加数仍参与下标来源分析。
                        result.insert(*name);
                        pending.push(exp);
                    }
                    Some(Some(Instr::Init(_, _, exp, _) | Instr::Copy(Loc::Id(_), exp, _))) => pending.push(exp),
                    Some(Some(Instr::PrimopUnary(Loc::Id(_), f, arg, _)))
                        if ["%i64->%i", "%i->%i64", "sail_unsigned", "sail_signed", "neg_int"]
                            .iter()
                            .any(|key| std::ptr::fn_addr_eq(*f, primitives.unary[*key])) =>
                    {
                        pending.push(arg)
                    }
                    Some(Some(Instr::PrimopBinary(Loc::Id(_), f, a, b, _)))
                        if [
                            "add_int",
                            "sub_int",
                            "mult_int",
                            "tdiv_int",
                            "tmod_int",
                            "add_bits",
                            "sub_bits",
                            "add_bits_int",
                            "sub_bits_int",
                            "and_bits",
                        ]
                        .iter()
                        .any(|key| std::ptr::fn_addr_eq(*f, primitives.binary[*key])) =>
                    {
                        pending.extend([a, b])
                    }
                    Some(Some(Instr::Call(Loc::Id(_), false, callee, args, _))) => {
                        if let Some(summary) = summaries.get(callee) {
                            pending.extend(summary.returned.iter().map(|position| &args[*position]));
                        }
                    }
                    _ => (),
                },
                _ => (),
            }
        }
        result
    }

    fn index_inputs(
        &self,
        summaries: &HashMap<Name, IndexParameters>,
        primitives: &Primitives<B>,
    ) -> BTreeMap<Name, usize> {
        let mut inputs = BTreeMap::<Name, usize>::new();
        for (arg, count) in &self.indices {
            for input in self.inputs(arg, summaries, primitives) {
                inputs.entry(input).and_modify(|size| *size = (*size).max(*count)).or_insert(*count);
            }
        }
        inputs
    }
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
            let flow = Flow::new(body.iter(), &summaries, &banks, shared);
            let returns =
                if scalar(ret) { flow.inputs(&Exp::Id(RETURN), &summaries, primitives) } else { BTreeSet::new() };
            let inputs = flow.index_inputs(&summaries, primitives);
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
        let flow = Flow::new(instrs, summaries, &banks, shared);
        flow.index_inputs(summaries, slice.primitives)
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
