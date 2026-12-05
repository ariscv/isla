//! 从段数与段宽的定义认证分段关系。
use super::*;
use crate::ir::SharedState;

#[derive(Clone, Copy, Debug)]
pub(crate) enum WidthInput {
    Constant(i128),
    Local(Name),
}

#[derive(Debug)]
pub(crate) struct SegmentWidth {
    pub slot: Name,
    pub ty: Ty<Name>,
    pub input: WidthInput,
    pub producer: Option<Name>,
}

impl<B: BV> FunctionRegions<B> {
    pub(crate) fn find_segment_widths(&self, site: &Site, shared: &SharedState<B>) -> Vec<SegmentWidth> {
        let (entry, count_slot) = match site.source {
            Source::Local { pc, slot } | Source::Order { pc, slot, .. } => (pc, slot),
            Source::Parameter(_) | Source::RegisterIndex { .. } | Source::CallResult { .. } | Source::Entry { .. } => {
                return Vec::new()
            }
        };
        let analysis = self.analysis();
        let cfg = &analysis.full_cfg;
        let primitives = Primitives::new();
        let excluded = analysis.address_taken.iter().chain(shared.registers.keys()).copied().collect();
        let mut slice = Slice {
            segment_arithmetic: Some(SegmentArithmetic::Caller),
            ..Slice::new(&self.instrs, cfg, &primitives, &excluded)
        };
        let Some(count) = slice.variable(entry, count_slot, &[]) else { return Vec::new() };
        let count_call = match &count {
            Term::Call(pc, fields) if !fields.is_empty() => match &self.instrs[*pc] {
                Instr::Call(_, _, producer, args, _) => shared
                    .functions
                    .get(producer)
                    .map(|(params, _, body)| (*pc, *producer, args, params, *body, fields.as_slice())),
                _ => None,
            },
            _ => None,
        };
        let live = &analysis.future_reads[cfg.pcs[entry].index()];
        let width_input = |slice: &mut Slice<'_, B>, term: &Term, operand: Option<&Exp<Name>>| {
            if let Some(width) = term.integer() {
                return Some(WidthInput::Constant(width));
            }
            let name = match (term, operand) {
                (Term::Input(name) | Term::Reaching(name, _, _), _) | (_, Some(Exp::Id(name))) => *name,
                _ => return None,
            };
            (slice.variable(entry, name, &[]).as_ref() == Some(term)).then_some(WidthInput::Local(name))
        };
        let mut widths = Vec::new();
        for instr in self.instrs.iter() {
            let (Instr::Decl(slot, ty, _) | Instr::Init(slot, ty, ..)) = instr else { continue };
            if *slot == count_slot || !live.contains(slot) || !matches!(ty, Ty::I64 | Ty::I128) {
                continue;
            }
            let (input, producer) = match slice.variable(entry, *slot, &[]) {
                Some(Term::Divide(width, n)) if *n == count => (width_input(&mut slice, &width, None), None),
                Some(Term::Call(origin, fields)) => {
                    let Some((pc, producer, args, params, body, count_fields)) = count_call else { continue };
                    if origin != pc || fields.is_empty() || fields == count_fields {
                        continue;
                    }
                    let input = params.iter().zip(args).find_map(|((param, ty), arg)| {
                        if !matches!(ty, Ty::I64 | Ty::I128)
                            || !proves_segment_product(
                                body,
                                *param,
                                count_fields,
                                &fields,
                                &primitives,
                                &shared.registers,
                            )
                        {
                            return None;
                        }
                        let term = slice.exp(pc, arg, &[])?;
                        width_input(&mut slice, &term, Some(arg))
                    });
                    (input, Some(producer))
                }
                _ => continue,
            };
            if let Some(input) = input {
                widths.push(SegmentWidth { slot: *slot, ty: ty.clone(), input, producer });
            }
        }
        widths.sort_unstable_by_key(|width| width.slot);
        widths.dedup_by_key(|width| width.slot);
        widths
    }
}

/// 正宽度和正段数下，除法方向限定乘积不会溢出。原有断言再保证整除。
fn proves_segment_product<B: BV>(
    body: &[Instr<Name, B>],
    parameter: Name,
    count_fields: &[Name],
    width_fields: &[Name],
    primitives: &Primitives<B>,
    registers: &HashMap<Name, Ty<Name>>,
) -> bool {
    if body.is_empty() {
        return false;
    }
    // 间接写入可能改变调用参数或返回字段的来源。
    if !address_taken(body).is_empty() {
        return false;
    }
    let external = registers.keys().copied().collect();
    let cfg = RegionCfg::new(body, RegionOptions::default());
    let slice = Slice {
        segment_arithmetic: Some(SegmentArithmetic::Producer),
        ..Slice::new(body, &cfg, primitives, &external)
    };
    let width = Term::Input(parameter);
    slice.all_returns(|slice, path, end| {
        let (Some(n), Some(bytes)) = (
            slice.variable(end, RETURN, count_fields),
            slice.variable(end, RETURN, width_fields),
        ) else {
            return false;
        };
        if (n.integer() == Some(1) && bytes == width) || (n == width && bytes.integer() == Some(1)) {
            return true;
        }
        let divides = |q: &Term, d: &Term| {
            matches!(q, Term::Divide(a, b) if **a == width && **b == *d)
        };
        if !divides(&n, &bytes) && !divides(&bytes, &n) {
            return false;
        }
        let product = |term: &Term| {
            matches!(term, Term::Multiply(a, b) if (**a == n && **b == bytes) || (**a == bytes && **b == n))
        };
        path.iter().enumerate().any(|(index, &pc)| {
            let (condition, polarity) = match &body[pc] {
                Instr::Jump(condition, target, _) if *target != pc + 1 => {
                    (condition, path.get(index + 1) == Some(target))
                }
                instr => {
                    let Some(condition) = assertion_condition(instr) else { return false };
                    (condition, true)
                }
            };
            matches!(slice.exp(pc, condition, &[]).and_then(|term| term.predicate(polarity)),
                Some((Relation::Eq, a, b)) if (a == width && product(&b)) || (b == width && product(&a)))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn segment_width_requires_the_same_captured_register_read() {
        use crate::ir::Symtab;
        let [reg, captured, count, width, producer, mutator, arg, result, structure, count_field, width_field] =
            std::array::from_fn(|i| Name::from_u32(120 + i as u32));
        let info = SourceLoc::unknown();
        let ty = Ty::Struct(structure);
        let producer_body = [
            Instr::Copy(
                Loc::Id(RETURN),
                Exp::Struct(structure, vec![(count_field, Exp::I128(1)), (width_field, Exp::Id(arg))]),
                info,
            ),
            Instr::End,
        ];
        let call = |out, function, args| Instr::Call(Loc::Id(out), false, function, args, info);
        let project = |slot, field| Instr::Init(slot, Ty::I128, Exp::Field(Box::new(Exp::Id(result)), field), info);
        let write_body = [Instr::Copy(Loc::Id(reg), Exp::I128(64), info), Instr::End];
        let mut shared = SharedState::<B64>::empty(Symtab::new());
        shared.registers.insert(reg, Ty::I128);
        shared.functions.insert(producer, (vec![(arg, &Ty::I128)], &ty, &producer_body));
        shared.functions.insert(mutator, (vec![], &Ty::Unit, &write_body));
        let mut body = vec![
            Instr::Init(captured, Ty::I128, Exp::Id(reg), info),
            Instr::Decl(result, ty.clone(), info),
            call(result, producer, vec![Exp::Id(captured)]),
            project(count, count_field),
            project(width, width_field),
            Instr::Decl(arg, Ty::Unit, info),
            call(arg, mutator, vec![]),
            Instr::Copy(Loc::Id(captured), Exp::Id(reg), info),
            Instr::Copy(Loc::Id(RETURN), Exp::Id(width), info),
            Instr::End,
        ];
        let site = Site {
            normal_exit: None,
            head: 8,
            comparison: 8,
            latches: vec![],
            source: Source::Local { pc: 8, slot: count },
            info,
            join: RegionPoint::FunctionExit,
            entry_pure: false,
            order_fields: None,
            region: None,
            ty: None,
            reported: Default::default(),
            order_supported: OnceLock::new(),
            shared_prefix: OnceLock::new(),
            segment_widths: OnceLock::new(),
        };
        let widths = |body: &[Instr<Name, B64>]| {
            FunctionRegions::new(body, crate::ir::HAVE_EXCEPTION).find_segment_widths(&site, &shared)
        };
        assert!(widths(&body).is_empty(), "调用前后的寄存器读取不是同一次捕获");
        body[7] = Instr::Goto(8);
        assert!(matches!(widths(&body).as_slice(), [SegmentWidth { slot, input: WidthInput::Local(name), .. }]
            if *slot == width && *name == captured));
    }

    #[test]
    fn traces_quotient_with_count_from_two_branches() {
        use crate::ir::Symtab;

        let width = Name::from_u32(100);
        let n = Name::from_u32(101);
        let bytes = Name::from_u32(102);
        let condition = Name::from_u32(103);
        let info = SourceLoc::unknown();
        let decl = |name| Instr::Decl(name, Ty::I128, info);
        let copy = |name, value| Instr::Copy(Loc::Id(name), value, info);
        let div = Primitives::<B64>::new().binary["tdiv_int"];
        let body = vec![
            decl(n),
            Instr::Jump(Exp::Id(condition), 4, info),
            copy(n, Exp::I128(1)),
            Instr::Goto(5),
            copy(n, Exp::I128(2)),
            decl(bytes),
            Instr::PrimopBinary(Loc::Id(bytes), div, Exp::Id(width), Exp::Id(n), info),
            copy(RETURN, Exp::Id(bytes)),
            Instr::End,
        ];
        let site = Site {
            normal_exit: None,
            head: 7,
            comparison: 7,
            latches: vec![],
            source: Source::Local { pc: 7, slot: n },
            info,
            join: RegionPoint::FunctionExit,
            entry_pure: false,
            order_fields: None,
            region: None,
            ty: None,
            reported: Default::default(),
            order_supported: OnceLock::new(),
            shared_prefix: OnceLock::new(),
            segment_widths: OnceLock::new(),
        };
        let shared = SharedState::empty(Symtab::new());
        let widths = FunctionRegions::new(&body, crate::ir::HAVE_EXCEPTION).find_segment_widths(&site, &shared);
        assert!(matches!(&widths[..], [SegmentWidth { slot, input: WidthInput::Local(input), .. }]
            if *slot == bytes && *input == width));
    }

    #[test]
    fn certifies_correlated_return_fields_only_with_exact_product() {
        let width = Name::from_u32(100);
        let divisor = Name::from_u32(101);
        let condition = Name::from_u32(102);
        let count = Name::from_u32(103);
        let product = Name::from_u32(104);
        let equals = Name::from_u32(105);
        let ty = Name::from_u32(106);
        let [first, second] = [Name::from_u32(107), Name::from_u32(108)];
        let output = Name::from_u32(109);
        let info = SourceLoc::unknown();
        let primitives = Primitives::<B64>::new();
        let ret = |a, b| Instr::Copy(Loc::Id(RETURN), Exp::Struct(ty, vec![(first, a), (second, b)]), info);
        let op = |out, name, a, b| Instr::PrimopBinary(Loc::Id(out), primitives.binary[name], a, b, info);
        let mut body = vec![
            Instr::Jump(Exp::Id(condition), 7, info),
            op(count, "tdiv_int", Exp::Id(width), Exp::Id(divisor)),
            op(product, "mult_int", Exp::Id(divisor), Exp::Id(count)),
            op(equals, "eq_int", Exp::Id(width), Exp::Id(product)),
            op(output, "optimistic_assert", Exp::Id(equals), Exp::String(String::new())),
            ret(Exp::Id(count), Exp::Id(divisor)),
            Instr::Goto(8),
            ret(Exp::I128(1), Exp::Id(width)),
            Instr::End,
        ];
        let proves = |body: &[Instr<_, _>]| {
            proves_segment_product(body, width, &[first], &[second], &primitives, &HashMap::new())
        };
        assert!(proves(&body));
        let mut fields_written_separately = body.clone();
        fields_written_separately[5] = ret(Exp::Id(count), Exp::I128(0));
        fields_written_separately[6] = Instr::Goto(9);
        fields_written_separately.extend([
            Instr::Copy(Loc::Field(Box::new(Loc::Id(RETURN)), second), Exp::Id(divisor), info),
            Instr::Goto(8),
        ]);
        assert!(proves(&fields_written_separately));
        let assertion = body[4].clone();
        body[4] = Instr::Goto(5);
        assert!(!proves(&body));
        body[4] = assertion;
        let mut lowered = body.clone();
        lowered[4] = Instr::Goto(9);
        lowered.extend([
            Instr::Jump(Exp::Id(equals), 11, info),
            Instr::Exit(crate::ir::ExitCause::AssertionFailure, info),
            Instr::Copy(Loc::Id(output), Exp::Unit, info),
            Instr::Goto(5),
        ]);
        assert!(proves(&lowered));
        lowered[9] = Instr::Jump(Exp::Id(condition), 11, info);
        assert!(!proves(&lowered));
        body[7] = ret(Exp::I128(1), Exp::I128(1));
        assert!(!proves(&body));
    }
}
