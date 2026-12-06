use super::*;
use crate::smt::EnumId;
use smtlib::{Def, Exp, Ty};

pub(in crate::executor) struct Terms<'a, 'ctx, B> {
    solver: &'a Solver<'ctx, B>,
    start: u32,
    symbols: Vec<(Option<Ty>, bool, Option<Arc<Exp<Sym>>>)>,
    operations: Vec<Operation<B>>,
}

pub(in crate::executor) enum Operation<B> {
    Define(Sym, Arc<Exp<Sym>>, bool, bool, SourceLoc),
    Declare(Sym, Ty, bool, SourceLoc),
    Enum(Name, usize),
    Fact(Exp<Sym>),
    AssumeReg(Name, Val<B>),
    GuardedValue,
}

pub(in crate::executor) fn emit<B: BV>(operations: Vec<Operation<B>>, solver: &mut Solver<B>) {
    for operation in operations {
        match operation {
            Operation::Define(sym, exp, bits, join, loc) => {
                let def = Def::DefineConst(sym, Arc::unwrap_or_clone(exp));
                if join {
                    solver.add_join_definition(def, bits, loc);
                } else {
                    solver.add_planned_definition(def, bits, loc);
                }
            }
            Operation::Declare(sym, ty, bits, loc) => {
                solver.add_join_definition(Def::DeclareConst(sym, ty), bits, loc);
            }
            Operation::Enum(name, size) => {
                solver.get_enum(name, size);
            }
            Operation::Fact(exp) => solver.assert_region_input_fact(exp),
            Operation::AssumeReg(reg, value) => solver.add_event(Event::AssumeReg(reg, Vec::new(), value)),
            Operation::GuardedValue => super::super::concrete_values::created(),
        }
    }
}

impl<'a, 'ctx, B: BV> Terms<'a, 'ctx, B> {
    pub(super) fn new(solver: &'a Solver<'ctx, B>) -> Self {
        Self { solver, start: solver.next_join_symbol(), symbols: Vec::new(), operations: Vec::new() }
    }

    fn plan_definition(&mut self, exp: Exp<Sym>, bits: bool, join: bool, info: SourceLoc) -> Sym {
        let sym = Sym::from_u32(self.next());
        let ty = self.expression_sort(&exp);
        let exp = Arc::new(exp);
        self.symbols.push((ty, bits, Some(exp.clone())));
        self.operations.push(Operation::Define(sym, exp, bits, join, info));
        sym
    }

    pub(super) fn mark(&self) -> usize {
        assert!(self.operations.is_empty());
        self.symbols.len()
    }

    pub(super) fn discard(&mut self, mark: usize) {
        self.symbols.truncate(mark);
        self.operations.clear();
    }

    pub(super) fn take_operations(&mut self) -> Vec<Operation<B>> {
        std::mem::take(&mut self.operations)
    }

    fn next(&self) -> u32 {
        self.start.checked_add(u32::try_from(self.symbols.len()).unwrap()).expect("汇合符号编号溢出")
    }

    pub(super) fn symbol_range(&self) -> (u32, u32) {
        (self.start, self.next())
    }

    fn index(&self, symbol: Sym) -> Option<usize> {
        symbol.as_u32().checked_sub(self.start).map(|index| index as usize)
    }
}

impl<B: BV> MergeTerms<B> for Terms<'_, '_, B> {
    fn sort(&self, symbol: Sym) -> Option<Ty> {
        match self.index(symbol) {
            Some(index) => self.symbols[index].0.clone(),
            None => self.solver.constant_sort(symbol),
        }
    }

    fn is_sail_bitvector(&self, symbol: Sym) -> bool {
        match self.index(symbol) {
            Some(index) => self.symbols[index].1,
            None => self.solver.is_sail_bitvector(symbol),
        }
    }

    fn define(&mut self, exp: Exp<Sym>, bits: bool, info: SourceLoc) -> Sym {
        self.plan_definition(exp, bits, false, info)
    }

    fn define_join(&mut self, exp: Exp<Sym>, bits: bool, info: SourceLoc) -> Sym {
        self.plan_definition(exp, bits, true, info)
    }

    fn declare(&mut self, ty: Ty, bits: bool, info: SourceLoc) -> Sym {
        let sym = Sym::from_u32(self.next());
        self.symbols.push((Some(ty.clone()), bits, None));
        self.operations.push(Operation::Declare(sym, ty, bits, info));
        sym
    }

    fn get_enum(&mut self, name: Name, size: usize) -> EnumId {
        self.operations.push(Operation::Enum(name, size));
        EnumId::from_name(name)
    }

    fn assert_region_input_fact(&mut self, exp: Exp<Sym>) {
        self.operations.push(Operation::Fact(exp));
    }

    fn assume_reg(&mut self, reg: Name, mut value: Val<B>) {
        // 定义在计划中占号，发布事件时才分配会与后续计划符号冲突。
        crate::primop_util::materialize_overlays(&mut value, self, SourceLoc::unknown())
            .expect("向量初值必须能在汇合计划内展开");
        self.operations.push(Operation::AssumeReg(reg, value));
    }

    fn structural_bool(&self, exp: &Exp<Sym>) -> Option<bool> {
        let mut pending = exp.variables().into_iter().collect::<Vec<_>>();
        let mut definitions = std::collections::HashMap::new();
        while let Some(sym) = pending.pop() {
            if let Some(index) = self.index(sym) {
                if let std::collections::hash_map::Entry::Vacant(entry) = definitions.entry(sym) {
                    let definition = self.symbols[index].2.as_deref()?;
                    pending.extend(definition.variables());
                    entry.insert(definition);
                }
            }
        }
        if definitions.is_empty() {
            self.solver.structural_bool(exp)
        } else {
            self.solver.structural_bool(&exp.clone_expand(&definitions))
        }
    }

    fn record_guarded_value(&mut self) {
        self.operations.push(Operation::GuardedValue);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[test]
    fn join_terms_preserve_bitvector_and_predicate_sorts() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = crate::smt::Context::new(crate::smt::Config::new());
        let info = SourceLoc::unknown();
        let mut solver = Solver::<B64>::new(&ctx);
        let input = solver.declare_bitvector(8, info);
        let mut terms = Terms::new(&solver);
        let extended = terms.define(Exp::SignExtend(8, Box::new(Exp::Var(input))), true, info);
        let masked =
            terms.define(Exp::Bvand(Box::new(Exp::Var(extended)), Box::new(smtlib::bits64(0x1234, 16))), true, info);
        let predicate = terms.define_join(
            Exp::Bvult(Box::new(Exp::Var(masked)), Box::new(smtlib::bits64(0x1000, 16))),
            false,
            info,
        );
        assert_eq!(terms.sort(masked), Some(Ty::BitVec(16)));
        assert_eq!(terms.sort(predicate), Some(Ty::Bool));
        let operations = terms.take_operations();
        emit(operations, &mut solver);
        assert_eq!(solver.scalar_sort(masked), Some(Ty::BitVec(16)));
        assert_eq!(solver.scalar_sort(predicate), Some(Ty::Bool));
    }
}
