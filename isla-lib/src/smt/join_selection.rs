//! 从定义时的守卫和标签关系推导汇合方向，无需原生查询。
use super::*;
use arm_replay::{EntryExp, EntryExpression, JoinReplayShape};
use std::cell::OnceCell;
use std::collections::hash_map::Entry;
use std::rc::{Rc, Weak};

struct GuardKeys {
    keys: [(Z3_ast, bool); 2],
}

impl GuardKeys {
    fn new(native: Ast<'_>, relation: Ast<'_>) -> Self {
        let keys = [without_not(native, true), without_not(relation, true)].map(|(key, positive)| {
            let ast = key.z3_ast;
            // 将 AST 引用移交给持有这些键的 GuardAsts。
            std::mem::forget(key);
            (ast, positive)
        });
        Self { keys }
    }

    fn direction(&self, selection: &BranchSelection<'_>) -> Option<bool> {
        self.keys.iter().find_map(|(ast, positive)| selection.known.get(ast).map(|(_, truth)| truth == positive))
    }
}

struct GuardAsts<'ctx> {
    ctx: &'ctx Context,
    // 单独保存上下文引用，使 Solver 对上下文生命周期保持协变。
    keys: OnceCell<GuardKeys>,
}

impl GuardAsts<'_> {
    fn register(&self, keys: &GuardKeys) {
        let mut selectors = self.ctx.join_selectors.borrow_mut();
        for (key, _) in &keys.keys {
            *selectors.entry(*key).or_default() += 1;
        }
    }

    fn unregister(&self) {
        let keys = self.keys.get().unwrap();
        let mut selectors = self.ctx.join_selectors.borrow_mut();
        for (key, _) in &keys.keys {
            let count = selectors.get_mut(key).unwrap();
            *count -= 1;
            if *count == 0 {
                selectors.remove(key);
            }
        }
    }
}

impl Drop for GuardAsts<'_> {
    fn drop(&mut self) {
        let Some(keys) = self.keys.get() else { return };
        for (key, _) in &keys.keys {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, *key) };
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct JoinMetadata<'ctx> {
    relation: Option<Relation<'ctx>>,
    selector: Option<Rc<Selector<'ctx>>>,
}

#[derive(Clone)]
enum Relation<'ctx> {
    Ready(Ast<'ctx>),
    Deferred(Rc<DeferredRelation<'ctx>>),
}

struct DeferredRelation<'ctx> {
    ctx: &'ctx Context,
    generation: usize,
    exp: EntryExp,
    kind: RelationKind,
    frozen: Option<Rc<FrozenChoiceOperand<'ctx>>>,
    value: OnceCell<Option<Z3_ast>>,
}

impl Drop for DeferredRelation<'_> {
    fn drop(&mut self) {
        if let Some(Some(ast)) = self.value.get() {
            unsafe { Z3_dec_ref(self.ctx.z3_ctx, *ast) };
        }
    }
}

enum RelationKind {
    Definition { join: bool },
    Guard,
}

struct Selector<'ctx> {
    guard: SelectorGuard<'ctx>,
    origin: Option<DeferredSelector>,
    value: OnceCell<Option<JoinChoice>>,
}

impl Selector<'_> {
    fn is_choice(&self) -> bool {
        match &self.origin {
            Some(origin) => matches!(&*origin.exp, Exp::Ite(..)),
            None => self.value.get().unwrap().is_some(),
        }
    }
}

impl Drop for Selector<'_> {
    fn drop(&mut self) {
        match &self.guard {
            SelectorGuard::Ready(asts) => asts.unregister(),
            SelectorGuard::Entry { guard, activated } if activated.get() => guard.asts.unregister(),
            SelectorGuard::Entry { .. } => {}
        }
    }
}

struct DeferredSelector {
    symbol: Sym,
    exp: EntryExp,
}

enum SelectorGuard<'ctx> {
    Ready(GuardAsts<'ctx>),
    Entry { guard: Rc<EntrySelectorGuard<'ctx>>, activated: Cell<bool> },
}

struct EntrySelectorGuard<'ctx> {
    complex_exp: Option<EntryExp>,
    symbol: Sym,
    generation: usize,
    frozen: Option<Rc<FrozenChoiceOperand<'ctx>>>,
    asts: GuardAsts<'ctx>,
    synced: Cell<bool>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<EntrySelectorGuard<'_>>() == 88);

impl<'ctx> EntrySelectorGuard<'ctx> {
    fn ensure_asts<B: BV>(&self, solver: &Solver<'ctx, B>) -> &GuardKeys {
        self.asts.keys.get_or_init(|| {
            use arm_replay::EntryRebinding;

            let variable = Exp::Var(self.symbol);
            let condition = self.complex_exp.as_deref().unwrap_or(&variable);
            let frozen = self.frozen.as_deref();
            // 原生守卫沿用入口定义读取的原始 AST。关系按定义时的恢复代次读取。
            let native = if let Exp::Var(symbol) = condition {
                match frozen.filter(|operand| operand.symbol == *symbol) {
                    Some(operand) => operand.native.clone(),
                    None => solver.constant_binding(*symbol).unwrap().raw_ast(),
                }
            } else {
                let rebinding = frozen.map(|operand| EntryRebinding::Constant(operand.symbol, operand.native.clone()));
                solver.translate_exp_with_rebindings(condition, true, rebinding.as_slice())
            };
            let inputs = ChoiceInputs { generation: Some(self.generation), frozen };
            let relation = solver.choice_guard_with(condition, inputs).unwrap_or_else(|| native.clone());
            GuardKeys::new(native, relation)
        })
    }

    fn register_sync<B: BV>(&self, solver: &Solver<'ctx, B>) {
        let keys = self.ensure_asts(solver);
        if !self.synced.replace(true) {
            self.asts.register(keys);
        }
    }
}

impl Drop for EntrySelectorGuard<'_> {
    fn drop(&mut self) {
        if self.synced.get() {
            self.asts.unregister();
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum RelationKey<'ctx> {
    None,
    Ready(Z3_ast),
    Deferred(*const DeferredRelation<'ctx>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct EntrySelectorKey<'ctx> {
    symbol: Sym,
    binding: *const (),
    relation: RelationKey<'ctx>,
}

pub(super) type EntrySelectorIndex<'ctx> = ahash::AHashMap<EntrySelectorKey<'ctx>, usize>;

#[derive(Default)]
pub(super) struct EntrySelectorGuards<'ctx> {
    guards: Vec<Weak<EntrySelectorGuard<'ctx>>>,
    registered: Cell<usize>,
}

impl EntrySelectorGuards<'_> {
    fn is_empty(&self) -> bool {
        self.guards.is_empty()
    }

    pub(super) fn len(&self) -> usize {
        self.guards.len()
    }

    pub(super) fn truncate(&mut self, len: usize) {
        assert!(len <= self.guards.len(), "恢复标记不得越过入口守卫序列末尾");
        self.guards.truncate(len);
        self.registered.set(self.registered.get().min(len));
    }
}

pub(super) struct FrozenChoiceOperand<'ctx> {
    symbol: Sym,
    pub(super) native: Ast<'ctx>,
    ast: Ast<'ctx>,
    relation: Option<Ast<'ctx>>,
    identity: Rc<()>,
}

#[derive(Clone, Copy, Default)]
struct ChoiceInputs<'a, 'ctx> {
    generation: Option<usize>,
    frozen: Option<&'a FrozenChoiceOperand<'ctx>>,
}

impl<'ctx> JoinMetadata<'ctx> {
    #[cfg(test)]
    pub(super) fn test_entry_expressions(&self) -> impl Iterator<Item = &EntryExp> {
        let relation = match &self.relation {
            Some(Relation::Deferred(relation)) => Some(&relation.exp),
            _ => None,
        };
        let (origin, guard) = match self.selector.as_deref() {
            Some(Selector { guard: SelectorGuard::Entry { guard, .. }, origin, .. }) => {
                (Some(&origin.as_ref().unwrap().exp), guard.complex_exp.as_ref())
            }
            _ => (None, None),
        };
        relation.into_iter().chain(origin).chain(guard)
    }

    pub(super) fn set_guard_relation(&mut self, relation: Option<Ast<'ctx>>) {
        self.relation = relation.map(Relation::Ready);
    }

    pub(super) fn defer_guard_relation(
        &mut self,
        ctx: &'ctx Context,
        exp: EntryExp,
        frozen: Option<Rc<FrozenChoiceOperand<'ctx>>>,
    ) {
        self.relation = Some(Relation::Deferred(Rc::new(DeferredRelation {
            ctx,
            generation: ctx.arm_entry_generation.get(),
            exp,
            kind: RelationKind::Guard,
            frozen,
            value: OnceCell::new(),
        })));
    }
}

type Operands = Vec<(Sym, Rc<()>)>;

struct JoinChoice {
    guard: Option<(Sym, Rc<()>)>,
    arms: [(Exp<Sym>, Operands); 2],
}

impl JoinChoice {
    fn new<'ctx, B: BV>(
        solver: &Solver<'ctx, B>,
        condition: &Exp<Sym>,
        arms: [&Exp<Sym>; 2],
        frozen: Option<&FrozenChoiceOperand<'ctx>>,
    ) -> Self {
        let identity = |symbol| {
            frozen
                .filter(|operand| operand.symbol == symbol)
                .map_or_else(|| solver.decls[&symbol].identity(), |operand| Rc::clone(&operand.identity))
        };
        let arms = arms.map(|arm| {
            let bindings = match arm {
                Exp::Var(symbol) => vec![(*symbol, identity(*symbol))],
                term => term.variables().into_iter().map(|sym| (sym, identity(sym))).collect(),
            };
            (arm.clone(), bindings)
        });
        let guard = match condition {
            Exp::Var(symbol) => Some((*symbol, identity(*symbol))),
            _ => None,
        };
        Self { guard, arms }
    }
}

#[derive(Default)]
pub(crate) struct BranchSelection<'ctx> {
    known: HashMap<Z3_ast, (Ast<'ctx>, bool)>,
    symbols: HashMap<Sym, Sym>,
}

impl<'ctx, B: BV> Solver<'ctx, B> {
    pub(super) fn eager_join_metadata(&self, exp: &Exp<Sym>, join: bool, ast: &Ast<'ctx>) -> JoinMetadata<'ctx> {
        let selector = if join {
            match exp {
                Exp::Ite(condition, left, right) => {
                    assert!(ast.rewrite_kind(decl_kind::ITE));
                    let [native, _, _] = ast.rewrite_args().try_into().ok().unwrap();
                    let relation = self.choice_guard(condition).unwrap_or_else(|| native.clone());
                    let choice = JoinChoice::new(self, condition, [left, right], None);
                    Some((GuardKeys::new(native, relation), Some(choice)))
                }
                Exp::Var(_) => Some((GuardKeys::new(ast.clone(), self.choice_guard(exp).unwrap()), None)),
                _ => None,
            }
        } else {
            None
        };
        let selector = selector.map(|(keys, choice)| {
            let asts = GuardAsts { ctx: self.ctx, keys: OnceCell::from(keys) };
            asts.register(asts.keys.get().unwrap());
            Rc::new(Selector { guard: SelectorGuard::Ready(asts), origin: None, value: OnceCell::from(choice) })
        });
        JoinMetadata { relation: None, selector }
    }

    pub(super) fn defer_join_metadata(
        &mut self,
        symbol: Sym,
        entry: &EntryExpression,
        frozen: Option<Rc<FrozenChoiceOperand<'ctx>>>,
        selector_index: &mut EntrySelectorIndex<'ctx>,
    ) -> JoinMetadata<'ctx> {
        let join = match entry.join_shape {
            JoinReplayShape::None => return JoinMetadata::default(),
            JoinReplayShape::Relation => false,
            JoinReplayShape::VariableGuard | JoinReplayShape::ComplexGuard => true,
        };
        let generation = self.ctx.arm_entry_generation.get();
        let relation = Some(Relation::Deferred(Rc::new(DeferredRelation {
            ctx: self.ctx,
            generation,
            exp: entry.exp.clone(),
            kind: RelationKind::Definition { join },
            frozen: frozen.clone(),
            value: OnceCell::new(),
        })));
        let selector = join.then(|| {
            // 同一恢复代次内，绑定身份和关系缓存共同标识守卫的定义现场。
            // 追加期间，撤销记录保留被替换的绑定和关系。
            let index = (entry.join_shape == JoinReplayShape::VariableGuard && frozen.is_none()).then(|| {
                let binding = &self.decls[&entry.guard_symbol];
                let relation = match &binding.join.relation {
                    None => RelationKey::None,
                    Some(Relation::Ready(ast)) => RelationKey::Ready(ast.z3_ast),
                    Some(Relation::Deferred(relation)) => RelationKey::Deferred(Rc::as_ptr(relation)),
                };
                selector_index.entry(EntrySelectorKey {
                    symbol: entry.guard_symbol,
                    binding: Rc::as_ptr(&binding.identity()),
                    relation,
                })
            });
            let guards = &mut self.arm_entry_z3.join_selectors.guards;
            let guard = match index {
                Some(Entry::Occupied(index)) => guards[*index.get()].upgrade().expect("重放必须保留入口选择器的绑定"),
                vacant => {
                    let guard = Rc::new(EntrySelectorGuard {
                        complex_exp: (entry.join_shape == JoinReplayShape::ComplexGuard)
                            .then(|| entry.exp.ite_condition()),
                        symbol: entry.guard_symbol,
                        generation,
                        frozen,
                        asts: GuardAsts { ctx: self.ctx, keys: OnceCell::new() },
                        synced: Cell::new(false),
                    });
                    if let Some(Entry::Vacant(index)) = vacant {
                        index.insert(guards.len());
                    }
                    guards.push(Rc::downgrade(&guard));
                    guard
                }
            };
            let origin = DeferredSelector { symbol, exp: entry.exp.clone() };
            Rc::new(Selector {
                guard: SelectorGuard::Entry { guard, activated: Cell::new(false) },
                origin: Some(origin),
                value: OnceCell::new(),
            })
        });
        JoinMetadata { relation, selector }
    }

    pub(super) fn frozen_choice_operand(&self, symbol: Sym) -> Rc<FrozenChoiceOperand<'ctx>> {
        let binding = self.constant_binding(symbol).unwrap();
        Rc::new(FrozenChoiceOperand {
            symbol,
            native: binding.raw_ast(),
            ast: binding.current_ast(),
            relation: self.resolve_choice_relation(symbol, ChoiceInputs::default()),
            identity: binding.identity(),
        })
    }

    pub(super) fn freeze_join_metadata(&self, symbol: Sym, references: impl Fn(&Exp<Sym>) -> bool, replacing: bool) {
        for &(dependent, ref binding) in self.decls.iter() {
            if let Some(Relation::Deferred(relation)) = &binding.join.relation {
                if relation.value.get().is_none() && relation.exp.subexpressions().any(&references) {
                    self.resolve_choice_relation(dependent, ChoiceInputs::default());
                }
            }
            if let Some(selector) = &binding.join.selector {
                // 按需构建数据臂选择后，选择器仍可能尚未独立登记。
                if matches!(&selector.guard, SelectorGuard::Entry { activated, .. } if !activated.get()) {
                    let origin = selector.origin.as_ref().unwrap();
                    if (replacing && origin.symbol == symbol) || origin.exp.subexpressions().any(&references) {
                        self.resolve_deferred_selector(selector);
                    }
                }
            }
        }
        // 旧绑定可能只由撤销记录持有，选择器仍与急切重放一样可见。
        if replacing {
            self.resolve_choice_relation(symbol, ChoiceInputs::default());
        }
    }

    pub(super) fn freeze_own_join_metadata(&self, symbol: Sym) {
        self.resolve_choice_relation(symbol, ChoiceInputs::default());
        self.resolve_selector(symbol);
    }

    fn resolve_choice_relation(&self, symbol: Sym, inputs: ChoiceInputs<'_, 'ctx>) -> Option<Ast<'ctx>> {
        if let Some(operand) = inputs.frozen.filter(|operand| operand.symbol == symbol) {
            return operand.relation.clone();
        }
        let relation = self.decls[&symbol].join.relation.as_ref()?;
        let root = match relation {
            Relation::Ready(ast) => return Some(ast.clone()),
            Relation::Deferred(root) => root,
        };
        if root.value.get().is_none() {
            let mut work = vec![(root.as_ref(), false)];
            while let Some((relation, ready)) = work.pop() {
                if relation.value.get().is_some() {
                    continue;
                }
                let inputs = ChoiceInputs { generation: Some(relation.generation), frozen: relation.frozen.as_deref() };
                if ready {
                    let value = match relation.kind {
                        RelationKind::Definition { join } => self.choice_relation_with(&relation.exp, join, inputs),
                        RelationKind::Guard => self.choice_guard_with(&relation.exp, inputs),
                    };
                    let value = value.map(|ast| {
                        let z3_ast = ast.z3_ast;
                        std::mem::forget(ast);
                        z3_ast
                    });
                    assert!(relation.value.set(value).is_ok());
                } else {
                    work.push((relation, true));
                    work.extend(relation.exp.subexpressions().filter_map(|exp| {
                        let Exp::Var(dep) = exp else { return None };
                        if inputs.frozen.is_some_and(|operand| operand.symbol == *dep) {
                            return None;
                        }
                        match &self.decls[dep].join.relation {
                            Some(Relation::Deferred(child)) if child.value.get().is_none() => {
                                Some((child.as_ref(), false))
                            }
                            _ => None,
                        }
                    }));
                }
            }
        }
        root.value.get().unwrap().map(|ast| unsafe { witness_shadow::owned_ast(self.ctx, ast) })
    }

    fn choice_operand_ast(&self, symbol: Sym, inputs: ChoiceInputs<'_, 'ctx>) -> Ast<'ctx> {
        if let Some(operand) = inputs.frozen.filter(|operand| operand.symbol == symbol) {
            return operand.ast.clone();
        }
        let binding = self.constant_binding(symbol).unwrap();
        match inputs.generation {
            Some(generation) => binding.entry_choice_ast(generation),
            None => binding.current_ast(),
        }
    }

    /// 保存定义时的局部关系。其它运算保持为不透明的原生操作数。
    pub(super) fn choice_relation(&self, exp: &Exp<Sym>, join: bool) -> Option<Ast<'ctx>> {
        self.choice_relation_with(exp, join, ChoiceInputs::default())
    }

    fn choice_relation_with(&self, exp: &Exp<Sym>, join: bool, inputs: ChoiceInputs<'_, 'ctx>) -> Option<Ast<'ctx>> {
        use Exp::*;
        let term = |exp: &Exp<Sym>| match exp {
            Var(sym) => {
                self.resolve_choice_relation(*sym, inputs).or_else(|| Some(self.choice_operand_ast(*sym, inputs)))
            }
            Bits64(bits) => Some(Ast::mk_bv_u64(self.ctx, bits.len(), bits.lower_u64())),
            Bits(bits) => Some(Ast::mk_bv(self.ctx, bits.len().try_into().unwrap(), bits)),
            Bool(truth) => Some(Ast::mk_bool(self.ctx, *truth)),
            _ => self.choice_relation_with(exp, false, inputs),
        };
        let label = |exp: &Exp<Sym>| match exp {
            Bits64(_) | Bits(_) => term(exp),
            Var(sym) => self.resolve_choice_relation(*sym, inputs).filter(|ast| ast.bv_width().is_some()),
            _ => None,
        };
        match exp {
            Var(sym) => self.resolve_choice_relation(*sym, inputs),
            Not(operand) => Some(term(operand)?.mk_not()),
            And(..) | Or(..) => {
                let mut root = exp;
                let mut spine = Vec::new();
                while let And(left, right) | Or(left, right) = root {
                    spine.push((matches!(root, And(..)), right));
                    root = left;
                }
                let mut ast = term(root)?;
                for (and, right) in spine.into_iter().rev() {
                    let right = term(right)?;
                    ast = if and { ast.mk_and(&right) } else { ast.mk_or(&right) };
                }
                Some(ast)
            }
            Eq(left, right) | Neq(left, right) => {
                let constant = |exp: &Exp<Sym>| matches!(exp, Bits64(_) | Bits(_));
                let (choice, tag) = if constant(right) {
                    (label(left)?, term(right)?)
                } else if constant(left) {
                    (label(right)?, term(left)?)
                } else {
                    return None;
                };
                if choice.bv_width()? != tag.bv_width()? {
                    return None;
                }
                let equal = choice.mk_eq(&tag);
                Some(if matches!(exp, Eq(..)) { equal } else { equal.mk_not() })
            }
            Ite(condition, left, right) if join => Some(term(condition)?.ite(&label(left)?, &label(right)?)),
            _ => None,
        }
    }

    pub(super) fn choice_guard(&self, exp: &Exp<Sym>) -> Option<Ast<'ctx>> {
        self.choice_guard_with(exp, ChoiceInputs::default())
    }

    fn choice_guard_with(&self, exp: &Exp<Sym>, inputs: ChoiceInputs<'_, 'ctx>) -> Option<Ast<'ctx>> {
        match exp {
            Exp::Var(sym) => {
                self.resolve_choice_relation(*sym, inputs).or_else(|| Some(self.choice_operand_ast(*sym, inputs)))
            }
            _ => self.choice_relation_with(exp, false, inputs),
        }
    }

    fn selector_guard_keys<'a>(&self, selector: &'a Selector<'ctx>) -> &'a GuardKeys {
        match &selector.guard {
            SelectorGuard::Ready(asts) => asts.keys.get().unwrap(),
            SelectorGuard::Entry { guard, .. } => guard.ensure_asts(self),
        }
    }

    fn selector_choice<'a>(&self, selector: &'a Selector<'ctx>) -> Option<&'a JoinChoice> {
        if !selector.is_choice() {
            return None;
        }
        match &selector.guard {
            SelectorGuard::Ready(_) => selector.value.get().unwrap().as_ref(),
            SelectorGuard::Entry { guard, .. } => selector
                .value
                .get_or_init(|| {
                    let origin = selector.origin.as_ref().unwrap();
                    let Exp::Ite(condition, left, right) = &*origin.exp else { unreachable!() };
                    Some(JoinChoice::new(self, condition, [left, right], guard.frozen.as_deref()))
                })
                .as_ref(),
        }
    }

    fn resolve_deferred_selector<'a>(&self, selector: &'a Selector<'ctx>) -> (&'a GuardKeys, Option<&'a JoinChoice>) {
        let keys = self.selector_guard_keys(selector);
        if let SelectorGuard::Entry { guard, activated } = &selector.guard {
            // 单独解析的登记随当前选择器释放，共享守卫的同步登记有独立的生命周期。
            if !activated.replace(true) {
                guard.asts.register(keys);
            }
        }
        (keys, self.selector_choice(selector))
    }

    fn resolve_selector(&self, symbol: Sym) -> Option<(&GuardKeys, Option<&JoinChoice>)> {
        Some(self.resolve_deferred_selector(self.join_selector(symbol)?))
    }

    pub(super) fn sync_entry_join_selectors(&self) {
        let entry = &self.arm_entry_z3.join_selectors;
        for guard in entry.guards[entry.registered.get()..].iter().filter_map(Weak::upgrade) {
            guard.register_sync(self);
        }
        entry.registered.set(entry.len());
    }

    pub(crate) fn define_ctor_mismatch(&mut self, tag: Sym, constructor: Name, info: SourceLoc) -> Sym {
        let predicate = Exp::Neq(Box::new(Exp::Var(tag)), Box::new(constructor.to_smt()));
        let result = self.define_const(predicate, info);
        let binding = &self.decls[&tag];
        if self.transaction_depth() == 0 && self.resolve_selector(tag).is_some_and(|(_, choice)| choice.is_some()) {
            let origin = (tag, constructor, binding.identity());
            self.decls.get_mut(&result).unwrap().ctor_test = Some(Box::new(origin));
        }
        result
    }

    /// 仅改写查询输入。执行迹保留标签比较，供解包检查复用路径守卫。
    pub(super) fn project_ctor_branch(&mut self, exp: &Exp<Sym>, info: SourceLoc) -> Option<Exp<Sym>> {
        let (guard, mismatch) = dedup::literal(exp)?;
        let (tag, constructor) = self.joined_ctor_test(guard)?;
        let matches = self.project_ctor_match(tag, constructor, info)?;
        Some(if mismatch { Exp::Not(Box::new(matches)) } else { matches })
    }

    pub(crate) fn joined_ctor_test(&self, guard: Sym) -> Option<(Sym, Name)> {
        let (tag, constructor, identity) = self.decls[&guard].ctor_test.as_deref()?;
        self.decls.get(tag).filter(|binding| binding.has_identity(identity)).map(|_| (*tag, *constructor))
    }

    fn project_ctor_match(&mut self, tag: Sym, constructor: Name, info: SourceLoc) -> Option<Exp<Sym>> {
        fn project<B: BV>(
            solver: &mut Solver<B>,
            tag: Sym,
            constructor: Name,
            info: SourceLoc,
            memo: &mut HashMap<Sym, Exp<Sym>>,
            root: bool,
        ) -> Option<Exp<Sym>> {
            use Exp::*;
            if let Some(value) = memo.get(&tag) {
                return Some(value.clone());
            }
            let choice = solver.resolve_selector(tag)?.1?;
            let (guard, identity) = choice.guard.as_ref()?;
            if !solver.decls.get(guard).is_some_and(|binding| binding.has_identity(identity))
                || choice.arms.iter().any(|(_, bindings)| {
                    bindings
                        .iter()
                        .any(|(sym, id)| !solver.decls.get(sym).is_some_and(|binding| binding.has_identity(id)))
                })
            {
                return None;
            }
            let guard = Var(*guard);
            let arms = choice.arms.each_ref().map(|(value, _)| value.clone());
            let [left, right] = arms.map(|value| match value {
                Bits64(bits) => Bool(Bits64(bits) == constructor.to_smt::<Sym>()),
                Var(child) => project(solver, child, constructor, info, memo, false)
                    .unwrap_or_else(|| Eq(Box::new(Var(child)), Box::new(constructor.to_smt()))),
                other => Eq(Box::new(other), Box::new(constructor.to_smt())),
            });
            // 只在两个标签集合都非空时保留两条带守卫的项。
            let not_guard = || Box::new(Not(Box::new(guard.clone())));
            let value = match (left, right) {
                (left, right) if left == right => left,
                (Bool(true), Bool(false)) => guard,
                (Bool(false), Bool(true)) => *not_guard(),
                (Bool(true), right) => Or(Box::new(guard), Box::new(right)),
                (left, Bool(true)) => Or(not_guard(), Box::new(left)),
                (Bool(false), right) => And(not_guard(), Box::new(right)),
                (left, Bool(false)) => And(Box::new(guard), Box::new(left)),
                (left, right) => {
                    let inactive = And(not_guard(), Box::new(right));
                    Or(Box::new(And(Box::new(guard), Box::new(left))), Box::new(inactive))
                }
            };
            if root {
                return Some(value);
            }
            // 子标签可能被多个合并节点引用，保留共享布尔定义。
            let value = match value {
                Bool(_) | Var(_) | Not(_) => value,
                value => Var(solver.define_const(value, info)),
            };
            memo.insert(tag, value.clone());
            Some(value)
        }

        project(self, tag, constructor, info, &mut HashMap::new(), true)
    }

    fn branch_selection_roots(&self, guard: &Exp<Sym>, truth: bool) -> (Ast<'ctx>, bool, Option<Ast<'ctx>>) {
        let (root, native_truth) = match dedup::literal(guard) {
            Some((symbol, positive)) => (self.constant_binding(symbol).unwrap().current_ast(), truth == positive),
            None => (self.translate_exp(guard), truth),
        };
        let frozen = self.choice_guard(guard).filter(|frozen| frozen.z3_ast != root.z3_ast || truth != native_truth);
        (root, native_truth, frozen)
    }

    #[allow(dead_code)]
    pub(crate) fn join_branch_selection(&self, guard: &Exp<Sym>, truth: bool) -> Option<BranchSelection<'ctx>> {
        self.sync_entry_join_selectors();
        if self.ctx.join_selectors.borrow().is_empty() {
            return None;
        }
        let (root, native_truth, frozen) = self.branch_selection_roots(guard, truth);
        let selectors = self.ctx.join_selectors.borrow();
        let mut selection = BranchSelection::default();
        selection.infer(&selectors, root, native_truth);
        if let Some(frozen) = frozen {
            selection.infer(&selectors, frozen, truth);
        }
        (!selection.known.is_empty()).then_some(selection)
    }

    pub(crate) fn live_branch_selection(&self, guard: &Exp<Sym>, truth: bool) -> BranchSelection<'ctx> {
        let (root, native_truth, frozen) = self.branch_selection_roots(guard, truth);
        let mut selection = BranchSelection::default();
        selection.infer_all(root, native_truth);
        if let Some(frozen) = frozen {
            selection.infer_all(frozen, truth);
        }
        selection
    }

    fn join_selector(&self, symbol: Sym) -> Option<&Selector<'ctx>> {
        self.decls.get(&symbol)?.join.selector.as_deref()
    }

    pub(crate) fn has_any_join_selector(&self) -> bool {
        !self.ctx.join_selectors.borrow().is_empty() || !self.arm_entry_z3.join_selectors.is_empty()
    }

    pub(crate) fn has_join_selector(&self, symbol: Sym) -> bool {
        self.join_selector(symbol).is_some()
    }

    pub(crate) fn has_join_choice(&self, symbol: Sym) -> bool {
        self.join_selector(symbol).is_some_and(Selector::is_choice)
    }

    fn selector_matches(&self, symbol: Sym, selector: &Selector<'ctx>, selection: &BranchSelection<'ctx>) -> bool {
        selection.symbols.get(&symbol).is_some_and(|&selected| selected != symbol)
            || self.selector_guard_keys(selector).direction(selection).is_some()
    }

    pub(crate) fn choice_matches_selection(&self, symbol: Sym, selection: &BranchSelection<'ctx>) -> bool {
        self.join_selector(symbol)
            .is_some_and(|selector| selector.is_choice() && self.selector_matches(symbol, selector, selection))
    }

    pub(crate) fn selector_matches_selection(&self, symbol: Sym, selection: &BranchSelection<'ctx>) -> bool {
        self.join_selector(symbol).is_some_and(|selector| self.selector_matches(symbol, selector, selection))
    }

    pub(crate) fn selected_join_guard(&self, symbol: Sym, selection: &BranchSelection<'ctx>) -> Option<bool> {
        let selector = self.join_selector(symbol)?;
        if selector.is_choice() {
            return None;
        }
        self.selector_guard_keys(selector).direction(selection)
    }

    /// 沿分支目标的布尔及标签结构查找已登记的汇合控制守卫。
    pub(super) fn entry_join_guard(&self, target: &Ast<'ctx>) -> Option<Ast<'ctx>> {
        self.sync_entry_join_selectors();
        let selectors = self.ctx.join_selectors.borrow();
        if selectors.is_empty() {
            return None;
        }
        let mut pending = vec![target.clone()];
        let mut seen = HashSet::new();
        let mut first = None;
        while let Some(term) = pending.pop() {
            if !seen.insert(term.z3_ast) {
                continue;
            }
            if selectors.contains_key(&term.z3_ast) {
                first.get_or_insert_with(|| term.clone());
            }
            if term.rewrite_kind(decl_kind::ITE) {
                let [guard, yes, no] = term.rewrite_args().try_into().ok().unwrap();
                let (key, _) = without_not(guard.clone(), true);
                if selectors.contains_key(&key.z3_ast) {
                    return Some(guard);
                }
                pending.extend([no, yes]);
                continue;
            }
            if [decl_kind::NOT, decl_kind::AND, decl_kind::OR, decl_kind::EQ]
                .into_iter()
                .any(|kind| term.rewrite_kind(kind))
            {
                pending.extend(term.rewrite_args().into_iter().rev());
            }
        }
        first
    }

    /// 读等式只引用本次可证明的当前数组。历史等式继续引用当时的版本。
    pub(crate) fn select_ram_for_read(&mut self, version: Sym) -> Sym {
        if !self.has_join_choice(version) || !self.transaction_choice_guards.iter().any(Option::is_some) {
            return version;
        }
        let mut selection = BranchSelection::default();
        for guard in self.transaction_choice_guards.iter().rev().flatten() {
            selection.infer_all(guard.clone(), true);
        }
        self.select_join_symbol(version, &mut selection)
    }

    /// 只拆当前版本最外层的同索引写。比较索引本身，不沿可能别名的写或汇合臂向前搜索。
    pub(crate) fn ram_store_at(&mut self, version: Sym, index: &Exp<Sym>) -> Option<(Sym, Exp<Sym>)> {
        let Exp::Store(base, written, value) = self.prefix_definition(version)? else { return None };
        if written.as_ref() != index
            && self.branch_structural_bool(&Exp::Eq(written.clone(), Box::new(index.clone()))) != Some(true)
        {
            // 两个地址都从同一对齐基址加上字内偏移时，加法不会向索引进位。
            // 先核对基址和切片，只在确有共同基址时查找已断言的对齐条件。
            let source = |index: &Exp<Sym>| {
                let Exp::Extract(hi, lo, address) = index else { return None };
                let Exp::Var(address) = **address else { return None };
                let base = match self.prefix_definition(address) {
                    Some(Exp::Bvadd(a, b)) => match (a.as_ref(), b.as_ref()) {
                        (Exp::Var(base), Exp::Bits64(off)) | (Exp::Bits64(off), Exp::Var(base))
                            if u64::BITS - off.lower_u64().leading_zeros() <= *lo =>
                        {
                            *base
                        }
                        _ => address,
                    },
                    _ => address,
                };
                Some((base, *hi, *lo))
            };
            let (base, hi, lo) = source(written)?;
            if lo == 0
                || source(index)? != (base, hi, lo)
                || !self
                    .path_implies_equality(&Exp::Extract(lo - 1, 0, Box::new(Exp::Var(base))), &smtlib::bits64(0, lo))
            {
                return None;
            }
        }
        let value = value.as_ref().clone();
        // 多字写的前几个字仍须保留，用一个定义共享它们，避免连续跨字时反复复制前缀。
        let base = match base.as_ref() {
            Exp::Var(symbol) => *symbol,
            exp => self.define_const(exp.clone(), SourceLoc::unknown()),
        };
        Some((base, value))
    }

    /// 复用实际的字读取表达式，连同部分写的掩码一起化简。可能别名的写入不能跳过。
    pub(crate) fn concrete_ram_read(&self, version: Sym, read: &Exp<Sym>, bytes: u32) -> Option<B> {
        if bytes > B::MAX_WIDTH / 8
            || !self.constant_binding(version).unwrap().current_ast().rewrite_kind(decl_kind::STORE)
        {
            return None;
        }
        self.structural_bitvector(read)
    }

    /// 只特化继续帧内的引用。绑定首次化简后仍代表同一个值。
    pub(crate) fn select_join_symbol(&mut self, original: Sym, selection: &mut BranchSelection<'ctx>) -> Sym {
        let mut symbol = original;
        loop {
            if let Some(&selected) = selection.symbols.get(&symbol) {
                symbol = selected;
                break;
            }
            let Some(selector) = self.join_selector(symbol).filter(|selector| selector.is_choice()) else { break };
            let Some(truth) = self.selector_guard_keys(selector).direction(selection) else { break };
            let choice = self.selector_choice(selector).unwrap();
            let (term, frozen) = &choice.arms[usize::from(!truth)];
            if !frozen.iter().all(|(sym, id)| self.decls.get(sym).is_some_and(|binding| binding.has_identity(id))) {
                break;
            }
            if let Exp::Var(selected) = term {
                assert!(selected.as_u32() < symbol.as_u32(), "汇合臂必须先于汇合定义");
                if self.is_sail_bitvector(symbol) && !self.is_sail_bitvector(*selected) {
                    let source = *selected;
                    let selected = self.select_join_symbol(source, selection);
                    symbol = self.define_bitvector(Exp::Var(selected), SourceLoc::unknown());
                    break;
                }
                symbol = *selected;
            } else {
                let term = term.clone();
                let info = SourceLoc::unknown();
                symbol = if self.is_sail_bitvector(symbol) {
                    self.define_bitvector(term, info)
                } else {
                    self.define_const(term, info)
                };
                break;
            }
        }
        selection.symbols.insert(original, symbol);
        symbol
    }
}

impl<'ctx> BranchSelection<'ctx> {
    fn infer(&mut self, selectors: &HashMap<Z3_ast, usize>, root: Ast<'ctx>, truth: bool) {
        self.infer_with(Some(selectors), root, truth);
    }

    fn infer_all(&mut self, root: Ast<'ctx>, truth: bool) {
        self.infer_with(None, root, truth);
    }

    fn infer_with(&mut self, filter: Option<&HashMap<Z3_ast, usize>>, root: Ast<'ctx>, truth: bool) {
        let mut seen = HashSet::new();
        let mut comparisons = HashMap::new();
        let mut pending = vec![(root, truth)];
        while let Some((test, truth)) = pending.pop() {
            let (test, truth) = without_not(test, truth);
            if !seen.insert((test.z3_ast, truth)) {
                continue;
            }
            if filter.is_none_or(|selectors| selectors.contains_key(&test.z3_ast)) {
                self.known.insert(test.z3_ast, (test.clone(), truth));
            }
            match test.rewrite_decl_kind() {
                Some(kind) if (truth && kind == decl_kind::AND) || (!truth && kind == decl_kind::OR) => {
                    pending.extend(test.rewrite_args().into_iter().map(|operand| (operand, truth)));
                }
                Some(kind) if kind == decl_kind::EQ => {
                    let [left, right] = test.rewrite_args().try_into().ok().unwrap();
                    if right.rewrite_kind(decl_kind::BNUM) && left.bv_width() == right.bv_width() {
                        compare_choice(left, &right, truth, &mut pending, &mut comparisons);
                    } else if left.rewrite_kind(decl_kind::BNUM) && right.bv_width() == left.bv_width() {
                        compare_choice(right, &left, truth, &mut pending, &mut comparisons);
                    }
                }
                _ => {}
            }
        }
    }
}

#[cfg(all(test, not(feature = "smtperf")))]
impl<B: BV> Solver<'_, B> {
    pub(crate) fn test_entry_selector_counts(&self) -> (usize, usize) {
        (self.arm_entry_z3.join_selectors.registered.get(), ARM_ENTRY_CONST_TRANSLATIONS.get())
    }

    pub(crate) fn test_is_entry_join_guard(&self, guard: Sym) -> bool {
        let (ast, _) = without_not(self.translate_exp(&Exp::Var(guard)), true);
        self.entry_join_guard(&ast).is_some_and(|found| found.z3_ast == ast.z3_ast)
    }
}

fn without_not(mut ast: Ast<'_>, mut truth: bool) -> (Ast<'_>, bool) {
    while ast.rewrite_kind(decl_kind::NOT) {
        ast = ast.rewrite_args().pop().unwrap();
        truth = !truth;
    }
    (ast, truth)
}

type Comparisons = HashMap<(Z3_ast, Z3_ast, bool), bool>;

/// 只有所有叶子都排除本次标签比较时，才能排除该子项。不穿过其它数据运算。
fn rejects(node: &Ast<'_>, tag: &Ast<'_>, equal: bool, memo: &mut Comparisons) -> bool {
    let key = (node.z3_ast, tag.z3_ast, equal);
    if let Some(&rejects) = memo.get(&key) {
        return rejects;
    }
    let result = if node.rewrite_kind(decl_kind::BNUM) {
        (node.z3_ast == tag.z3_ast) != equal
    } else if node.rewrite_kind(decl_kind::ITE) {
        let [_, left, right] = node.rewrite_args().try_into().ok().unwrap();
        rejects(&left, tag, equal, memo) && rejects(&right, tag, equal, memo)
    } else {
        false
    };
    memo.insert(key, result);
    result
}

fn compare_choice<'ctx>(
    mut choice: Ast<'ctx>,
    tag: &Ast<'ctx>,
    equal: bool,
    pending: &mut Vec<(Ast<'ctx>, bool)>,
    memo: &mut Comparisons,
) {
    while choice.rewrite_kind(decl_kind::ITE) {
        let [selector, left, right] = choice.rewrite_args().try_into().ok().unwrap();
        match (rejects(&left, tag, equal, memo), rejects(&right, tag, equal, memo)) {
            (false, true) => {
                pending.push((selector, true));
                choice = left;
            }
            (true, false) => {
                pending.push((selector, false));
                choice = right;
            }
            _ => break,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;

    #[cfg(not(feature = "smtperf"))]
    fn entry_join(solver: &mut Solver<B64>, guard: Sym, left: Sym, right: Sym) -> Sym {
        let result = solver.fresh();
        let exp = Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(left)), Box::new(Exp::Var(right)));
        solver.add_join_definition(Def::DefineConst(result, exp), false, SourceLoc::unknown());
        result
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_select_ram_for_read_resolves_only_live_chain() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let array = Ty::Array(Box::new(Ty::BitVec(64)), Box::new(Ty::BitVec(8)));
        let left = parent.declare_const(array.clone(), loc);
        let right = parent.declare_const(array, loc);
        let history: Vec<_> = (0..20)
            .map(|_| {
                let input = parent.declare_const(Ty::Bool, loc);
                let guard = parent.define_const(Exp::Not(Box::new(Exp::Var(input))), loc);
                (guard, entry_join(&mut parent, guard, left, right))
            })
            .collect();
        let inner_guard = parent.declare_const(Ty::Bool, loc);
        let outer_guard = parent.declare_const(Ty::Bool, loc);
        let unrelated = parent.declare_const(Ty::Bool, loc);
        let inner = entry_join(&mut parent, inner_guard, left, right);
        let outer = entry_join(&mut parent, outer_guard, inner, left);
        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
        assert_eq!(solver.select_ram_for_read(outer), outer);
        assert!(solver.decls[&outer].join.selector.as_ref().unwrap().value.get().is_none());

        let tx = solver.start_transaction_with_guard(Some(Exp::Var(unrelated)));
        assert_eq!(solver.select_ram_for_read(outer), outer);
        assert!(solver.decls[&outer].join.selector.as_ref().unwrap().value.get().is_none());
        solver.rollback_transaction(tx);

        let guard = Exp::And(Box::new(Exp::Var(outer_guard)), Box::new(Exp::Not(Box::new(Exp::Var(inner_guard)))));
        let tx = solver.start_transaction_with_guard(Some(guard));
        assert_eq!(solver.select_ram_for_read(outer), right);
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 0);
        assert!(worker.join_selectors.borrow().is_empty());
        for (guard, joined) in history {
            assert!(solver.decls[&guard].is_deferred());
            let selector = solver.decls[&joined].join.selector.as_ref().unwrap();
            assert!(solver.decls[&joined].is_deferred() && selector.value.get().is_none());
            let SelectorGuard::Entry { guard, .. } = &selector.guard else { unreachable!() };
            assert!(guard.asts.keys.get().is_none());
        }
        solver.rollback_transaction(tx);
        replay.finish();
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_registers_one_guard_and_builds_one_choice_on_demand() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let input = parent.declare_const(Ty::Bool, loc);
        let guard = parent.define_const(Exp::Not(Box::new(Exp::Var(input))), loc);
        let joins: Vec<_> = (0..10)
            .map(|i| {
                let left = parent.define_const(smtlib::bits64(10 + i, 8), loc);
                let right = parent.define_const(smtlib::bits64(20 + i, 8), loc);
                (entry_join(&mut parent, guard, left, right), left, right)
            })
            .collect();
        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
        let count_choices = |solver: &Solver<B64>| {
            joins
                .iter()
                .filter(|(sym, ..)| solver.decls[sym].join.selector.as_ref().unwrap().value.get().is_some())
                .count()
        };
        let count_deferred = |solver: &Solver<B64>| {
            joins
                .iter()
                .flat_map(|&(join, left, right)| [join, left, right])
                .filter(|sym| solver.decls[sym].is_deferred())
                .count()
        };
        let before = ARM_ENTRY_CONST_TRANSLATIONS.get();
        let mut selection = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 1);
        assert_eq!(ARM_ENTRY_CONST_TRANSLATIONS.get() - before, 1);
        assert_eq!(count_choices(solver), 0);
        assert_eq!(count_deferred(solver), 30);
        assert_eq!(solver.select_join_symbol(joins[3].0, &mut selection).as_u32(), 11);
        assert!(solver.decls[&joins[3].0].join.selector.as_ref().unwrap().value.get().is_some());
        assert_eq!(count_choices(solver), 1);
        assert_eq!(count_deferred(solver), 30);
        assert_eq!(ARM_ENTRY_CONST_TRANSLATIONS.get() - before, 1);
        replay.finish();
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_join_choices_match_eager_after_body_rebinding() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let eager_ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let input = parent.declare_const(Ty::Bool, loc);
        let guard = parent.define_const(Exp::Var(input), loc);
        let left = parent.define_const(smtlib::bits64(31, 8), loc);
        let right = parent.define_const(smtlib::bits64(47, 8), loc);
        let joined = entry_join(&mut parent, guard, left, right);
        let retained = parent.abbreviate_value(joined, loc).unwrap();
        let point = parent.arm_entry_checkpoint();
        for (symbol, exp, guard_selects, joined_selects, retained_selects) in [
            (guard, Exp::Bool(false), false, 2, 2),
            (left, smtlib::bits64(61, 8), true, 4, 5),
            (joined, smtlib::bits64(71, 8), true, 4, 2),
        ] {
            let mut replay = ArmReplay::new(&worker);
            let (lazy, _) = replay.restore(point.clone());
            let mut eager = Solver::from_arm_checkpoint(&eager_ctx, point.clone());
            for solver in [lazy, &mut eager] {
                let tx = solver.start_transaction();
                solver.add(Def::DefineConst(symbol, exp.clone()));
                assert_eq!(solver.join_branch_selection(&Exp::Var(guard), true).is_some(), guard_selects);
                let mut selection = solver.join_branch_selection(&Exp::Var(input), true).unwrap();
                assert_eq!(solver.select_join_symbol(joined, &mut selection).as_u32(), joined_selects);
                assert_eq!(solver.select_join_symbol(retained, &mut selection).as_u32(), retained_selects);
                solver.rollback_transaction(tx);
                let mut selection = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
                assert_eq!(solver.select_join_symbol(joined, &mut selection).as_u32(), 2);
            }
            replay.finish();
        }
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_uses_distinct_guard_bindings_within_one_restore() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let eager_ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let old = parent.declare_const(Ty::Bool, loc);
        let new = parent.declare_const(Ty::Bool, loc);
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        let guard = parent.define_const(Exp::Var(old), loc);
        let before = entry_join(&mut parent, guard, left, right);
        parent.add(Def::DefineConst(guard, Exp::Var(new)));
        let after = entry_join(&mut parent, guard, left, right);
        // 守卫表达式引用被同一条定义覆盖的旧符号。
        let frozen = Exp::Ite(
            Box::new(Exp::Not(Box::new(Exp::Var(guard)))),
            Box::new(Exp::Var(left)),
            Box::new(Exp::Var(right)),
        );
        parent.add_join_definition(Def::DefineConst(guard, frozen), false, loc);
        let point = parent.arm_entry_checkpoint();
        let mut eager = Solver::from_arm_checkpoint(&eager_ctx, point.clone());
        let mut replay = ArmReplay::new(&worker);
        let (lazy, _) = replay.restore(point);
        let SelectorGuard::Entry { guard: frozen_guard, .. } = &lazy.join_selector(guard).unwrap().guard else {
            unreachable!()
        };
        assert_eq!(frozen_guard.complex_exp.as_deref(), Some(&Exp::Not(Box::new(Exp::Var(guard)))));
        assert_eq!(frozen_guard.frozen.as_ref().unwrap().symbol, guard);
        for solver in [lazy, &mut eager] {
            let mut selection = solver.join_branch_selection(&Exp::Var(old), true).unwrap();
            assert_eq!(solver.select_join_symbol(before, &mut selection).as_u32(), 2);
            assert_eq!(solver.select_join_symbol(after, &mut selection).as_u32(), 6);
            let mut selection = solver.join_branch_selection(&Exp::Var(new), true).unwrap();
            assert_eq!(solver.select_join_symbol(before, &mut selection).as_u32(), 5);
            assert_eq!(solver.select_join_symbol(after, &mut selection).as_u32(), 2);
            assert_eq!(solver.select_join_symbol(guard, &mut selection).as_u32(), 3);
        }
        replay.finish();
    }

    #[test]
    fn arm_entry_freezes_a_variable_guard_when_it_rebinds_itself() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let input = parent.declare_const(Ty::Bool, loc);
        let guard = parent.abbreviate_guard(Exp::Not(Box::new(Exp::Var(input))), loc);
        let prefix = parent.arm_entry_checkpoint();
        parent.add_join_definition(Def::DefineConst(guard, Exp::Var(guard)), false, loc);

        let mut replay = ArmReplay::new(&worker);
        let (solver, visited) = replay.restore(prefix.clone());
        assert_eq!(visited, 3);
        let original = solver.decls[&guard].identity();
        let raw = solver.decls[&guard].raw_ast();
        replay.finish();

        let (solver, visited) = replay.restore(parent.arm_entry_checkpoint());
        assert_eq!(visited, 1);
        assert!(!solver.decls[&guard].has_identity(&original));
        let SelectorGuard::Entry { guard: entry, .. } = &solver.join_selector(guard).unwrap().guard else {
            unreachable!()
        };
        assert!(entry.complex_exp.is_none());
        assert_eq!(entry.symbol, guard);
        assert!(Rc::ptr_eq(&entry.frozen.as_ref().unwrap().identity, &original));
        let input_ast = solver.decls[&input].raw_ast();
        assert_eq!(solver.resolve_selector(guard).unwrap().0.keys, [(raw.z3_ast, true), (input_ast.z3_ast, false)]);
        for (truth, expected) in [(true, false), (false, true)] {
            let selection = solver.join_branch_selection(&Exp::Var(input), truth).unwrap();
            assert_eq!(solver.selected_join_guard(guard, &selection), Some(expected));
        }
        replay.finish();

        let (solver, visited) = replay.restore(prefix);
        assert_eq!(visited, 0);
        assert!(solver.decls[&guard].has_identity(&original));
        assert!(!solver.has_join_selector(guard));
        assert!(worker.join_selectors.borrow().is_empty());
        replay.finish();
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_drops_truncated_guard_keys_and_registers_them_again() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let first = parent.declare_const(Ty::Bool, loc);
        let second = parent.declare_const(Ty::Bool, loc);
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        entry_join(&mut parent, first, left, right);
        entry_join(&mut parent, first, right, left);
        let short = parent.arm_entry_checkpoint();
        entry_join(&mut parent, second, left, right);
        entry_join(&mut parent, second, right, left);
        let deep = parent.arm_entry_checkpoint();
        let mut replay = ArmReplay::new(&worker);
        for (point, count, second_refs) in [(deep.clone(), 2, Some(2)), (short, 1, None), (deep, 2, Some(2))] {
            let (solver, _) = replay.restore(point);
            let first_key = solver.decls[&first].raw_ast();
            let second_key = solver.decls[&second].raw_ast();
            assert!(solver.join_branch_selection(&Exp::Var(first), true).is_some());
            assert_eq!(solver.join_branch_selection(&Exp::Var(second), true).is_some(), second_refs.is_some());
            assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), count);
            {
                let keys = worker.join_selectors.borrow();
                assert_eq!(keys.len(), count);
                assert_eq!(keys.get(&first_key.z3_ast).copied(), Some(2));
                assert_eq!(keys.get(&second_key.z3_ast).copied(), second_refs);
            }
            replay.finish();
        }
        drop(replay);
        assert_eq!(worker.join_selectors.borrow().len(), 0);
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_releases_a_guard_activated_only_by_the_truncated_selector() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let guard = parent.declare_const(Ty::Bool, loc);
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        let suffix_arm = parent.declare_const(Ty::BitVec(8), loc);
        let prefix_join = entry_join(&mut parent, guard, left, right);
        let prefix = parent.arm_entry_checkpoint();
        let suffix_join = entry_join(&mut parent, guard, suffix_arm, right);
        parent.add(Def::DefineConst(suffix_arm, smtlib::bits64(42, 8)));
        let deep = parent.arm_entry_checkpoint();
        let observer = Solver::<B64>::new(&worker);
        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(deep.clone());
        let guard_ast = solver.decls[&guard].raw_ast();
        assert_eq!(solver.arm_entry_z3.join_selectors.len(), 1);
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 0);
        assert!(solver.decls[&prefix_join].join.selector.as_ref().unwrap().value.get().is_none());
        assert!(solver.decls[&suffix_join].join.selector.as_ref().unwrap().value.get().is_some());
        assert_eq!(observer.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), Some(guard_ast.z3_ast));
        assert_eq!(worker.join_selectors.borrow().get(&guard_ast.z3_ast), Some(&2));
        replay.finish();

        let (solver, _) = replay.restore(prefix.clone());
        assert!(!solver.decls.contains_key(&suffix_join));
        assert_eq!(solver.arm_entry_z3.join_selectors.len(), 1);
        assert_eq!(observer.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), None);
        assert_eq!(solver.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), Some(guard_ast.z3_ast));
        replay.finish();
        drop(replay);
        assert!(worker.join_selectors.borrow().is_empty());

        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(deep);
        let guard_ast = solver.decls[&guard].raw_ast();
        assert_eq!(solver.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), Some(guard_ast.z3_ast));
        assert_eq!(worker.join_selectors.borrow().get(&guard_ast.z3_ast), Some(&4));
        replay.finish();
        replay.restore(prefix);
        assert_eq!(observer.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), Some(guard_ast.z3_ast));
        assert_eq!(worker.join_selectors.borrow().get(&guard_ast.z3_ast), Some(&2));
        replay.finish();
        drop(replay);
        drop(observer);
        assert!(worker.join_selectors.borrow().is_empty());
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_releases_lazy_choice_registration_after_rebinding_and_prefix_rollback() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let ctx = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let guard = parent.declare_const(Ty::Bool, loc);
        let prefix = parent.arm_entry_checkpoint();
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        let joined = entry_join(&mut parent, guard, left, right);

        let observer = Solver::<B64>::new(&ctx);
        let mut replay = ArmReplay::new(&ctx);
        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
        let guard_ast = solver.decls[&guard].raw_ast();
        let mut selection = solver.live_branch_selection(&Exp::Var(guard), true);
        assert_eq!(solver.select_join_symbol(joined, &mut selection), left);
        let selector = solver.decls[&joined].join.selector.as_ref().unwrap();
        assert!(selector.value.get().is_some_and(Option::is_some));
        assert!(matches!(&selector.guard, SelectorGuard::Entry { activated, .. } if !activated.get()));
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 0);
        assert!(observer.entry_join_guard(&guard_ast).is_none());

        solver.add(Def::DefineConst(left, smtlib::bits64(42, 8)));
        let selector = solver.decls[&joined].join.selector.as_ref().unwrap();
        assert!(matches!(&selector.guard, SelectorGuard::Entry { activated, .. } if activated.get()));
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 0);
        assert_eq!(observer.entry_join_guard(&guard_ast).map(|ast| ast.z3_ast), Some(guard_ast.z3_ast));
        drop(selection);
        replay.finish();

        let (solver, _) = replay.restore(prefix);
        assert!(!solver.decls.contains_key(&joined));
        assert_eq!(solver.decls[&guard].raw_ast().z3_ast, guard_ast.z3_ast);
        assert!(observer.entry_join_guard(&guard_ast).is_none());
        assert!(ctx.join_selectors.borrow().is_empty());
        replay.finish();
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_distinguishes_replaced_guard_relations_on_the_same_binding() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let old = parent.declare_const(Ty::Bool, loc);
        let new = parent.declare_const(Ty::Bool, loc);
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        let source = parent.abbreviate_guard(Exp::Not(Box::new(Exp::Var(old))), loc);
        let guard = parent.define_const(Exp::Var(source), loc);
        let before = entry_join(&mut parent, guard, left, right);
        let assertion = Exp::Eq(Box::new(Exp::Var(guard)), Box::new(Exp::Var(new)));
        parent.add_event(Event::Smt(Def::Assert(assertion), DefAttrs { attrs: 16 }, loc));
        let after = entry_join(&mut parent, guard, left, right);

        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
        let entry = &solver.arm_entry_z3.join_selectors;
        let [first, second] = entry.guards.as_slice() else {
            panic!("守卫关系替换后必须保留两个入口守卫")
        };
        let (first, second) = (first.upgrade().unwrap(), second.upgrade().unwrap());
        assert_eq!(first.symbol, guard);
        assert_eq!(second.symbol, guard);
        assert_eq!(first.generation, 1);
        assert_eq!(second.generation, 1);
        assert!(first.complex_exp.is_none() && second.complex_exp.is_none());
        let native = solver.decls[&guard].raw_ast();
        let old_ast = solver.decls[&old].raw_ast();
        let new_ast = solver.decls[&new].raw_ast();
        assert_eq!(first.ensure_asts(solver).keys, [(native.z3_ast, true), (old_ast.z3_ast, false)]);
        assert_eq!(second.ensure_asts(solver).keys, [(native.z3_ast, true), (new_ast.z3_ast, true)]);
        for symbol in [guard, old, new] {
            let ast = solver.decls[&symbol].raw_ast();
            assert_eq!(solver.entry_join_guard(&ast).map(|ast| ast.z3_ast), Some(ast.z3_ast));
        }
        for (symbol, truth, expected_before, expected_after) in [
            (old, true, right, after),
            (old, false, left, after),
            (new, true, before, left),
            (new, false, before, right),
            (guard, true, left, left),
            (guard, false, right, right),
        ] {
            let mut selection = solver.join_branch_selection(&Exp::Var(symbol), truth).unwrap();
            assert_eq!(solver.select_join_symbol(before, &mut selection), expected_before);
            assert_eq!(solver.select_join_symbol(after, &mut selection), expected_after);
        }
        replay.finish();
    }

    #[cfg(not(feature = "smtperf"))]
    #[test]
    fn arm_entry_distinguishes_restore_generations_after_first_simplification() {
        configure_tastic(Tactic::Qfaufbv);
        let parent_ctx = Context::new(Config::new());
        let worker = Context::new(Config::new());
        let loc = SourceLoc::unknown();
        let mut parent = Solver::<B64>::new(&parent_ctx);
        let input = parent.declare_const(Ty::Bool, loc);
        let guard = parent.define_const(Exp::Eq(Box::new(Exp::Var(input)), Box::new(Exp::Bool(true))), loc);
        let left = parent.declare_const(Ty::BitVec(8), loc);
        let right = parent.declare_const(Ty::BitVec(8), loc);
        let before = entry_join(&mut parent, guard, left, right);
        let prefix = parent.arm_entry_checkpoint();
        let after = entry_join(&mut parent, guard, left, right);
        let alias = parent.fresh();
        parent.add_join_definition(Def::DefineConst(alias, Exp::Var(guard)), false, loc);

        let mut replay = ArmReplay::new(&worker);
        let (solver, _) = replay.restore(prefix);
        let binding = solver.constant_binding(guard).unwrap();
        let identity = binding.identity();
        let raw = binding.raw_ast();
        let input_ast = solver.decls[&input].raw_ast();
        let first_generation = worker.arm_entry_generation.get();
        assert_eq!(first_generation, 1);
        assert_ne!(raw.z3_ast, input_ast.z3_ast);
        assert_eq!(binding.ast().z3_ast, input_ast.z3_ast);
        assert_eq!(binding.entry_choice_ast(first_generation).z3_ast, raw.z3_ast);
        assert_eq!(solver.arm_entry_z3.join_selectors.registered.get(), 0);
        replay.finish();

        let (solver, _) = replay.restore(parent.arm_entry_checkpoint());
        let binding = solver.constant_binding(guard).unwrap();
        let second_generation = worker.arm_entry_generation.get();
        assert!(binding.has_identity(&identity));
        assert_eq!(second_generation, 2);
        assert_eq!(binding.entry_choice_ast(second_generation).z3_ast, input_ast.z3_ast);
        let entry = &solver.arm_entry_z3.join_selectors;
        let [first, second] = entry.guards.as_slice() else {
            panic!("首次化简前后的入口守卫必须按恢复代次保留")
        };
        assert_eq!(first.upgrade().unwrap().generation, 1);
        assert_eq!(second.upgrade().unwrap().generation, 2);
        assert_eq!(solver.entry_join_guard(&raw).map(|ast| ast.z3_ast), Some(raw.z3_ast));
        assert_eq!(solver.entry_join_guard(&input_ast).map(|ast| ast.z3_ast), Some(input_ast.z3_ast));
        assert_eq!(solver.resolve_selector(before).unwrap().0.keys, [(raw.z3_ast, true); 2]);
        assert_eq!(solver.resolve_selector(after).unwrap().0.keys, [(raw.z3_ast, true), (input_ast.z3_ast, true)]);
        assert!(!solver.has_join_choice(alias));
        for (truth, arm) in [(true, left), (false, right)] {
            let mut selection = solver.join_branch_selection(&Exp::Var(input), truth).unwrap();
            assert_eq!(solver.select_join_symbol(before, &mut selection), before);
            assert_eq!(solver.select_join_symbol(after, &mut selection), arm);
            assert_eq!(solver.selected_join_guard(alias, &selection), Some(truth));
            let mut selection = BranchSelection::default();
            selection.infer(&worker.join_selectors.borrow(), raw.clone(), truth);
            assert_eq!(solver.select_join_symbol(before, &mut selection), arm);
        }
        replay.finish();
    }

    #[test]
    fn nested_union_tag_inequality_selects_two_ram_versions_on_success() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let outer = solver.declare_const(Ty::Bool, loc);
        let inner = solver.declare_const(Ty::Bool, loc);
        let enclosing = solver.declare_const(Ty::Bool, loc);
        let a = solver.declare_const(Ty::BitVec(8), loc);
        let b = solver.declare_const(Ty::BitVec(8), loc);
        let ite = |condition, a, b| Exp::Ite(Box::new(Exp::Var(condition)), Box::new(a), Box::new(b));
        let inner_ram = solver.fresh();
        solver.add_join_definition(Def::DefineConst(inner_ram, ite(inner, Exp::Var(a), Exp::Var(b))), false, loc);
        let outer_ram = solver.fresh();
        solver.add_join_definition(
            Def::DefineConst(outer_ram, ite(outer, Exp::Var(inner_ram), Exp::Var(a))),
            false,
            loc,
        );
        let tag = |tag| smtlib::bits64(tag, 32);
        let inner_tags = solver.define_const(ite(inner, tag(2288), tag(2289)), loc);
        let not_outer = solver.define_const(Exp::Not(Box::new(Exp::Var(outer))), loc);
        let tags = solver.define_const(ite(not_outer, tag(2288), Exp::Var(inner_tags)), loc);
        let success = solver.define_const(Exp::Neq(Box::new(Exp::Var(tags)), Box::new(tag(2288))), loc);

        assert_eq!(solver.structural_bool(&Exp::Var(success)), None);
        let guard = Exp::And(Box::new(Exp::Var(enclosing)), Box::new(Exp::Var(success)));
        let mut selection = solver.join_branch_selection(&guard, true).expect("成功方向确定了两层选择器");
        assert_eq!(solver.select_join_symbol(outer_ram, &mut selection), b);
        assert!(solver.join_branch_selection(&Exp::Var(success), false).is_none());
    }

    #[test]
    fn merge_cond_specialize_tag_relation_survives_first_read_and_checkpoint() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let replay_ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let a = solver.declare_const(Ty::Bool, loc);
        let b = solver.declare_const(Ty::Bool, loc);
        let old = solver.declare_const(Ty::Array(Box::new(Ty::BitVec(61)), Box::new(Ty::BitVec(64))), loc);
        let payload = solver.declare_bitvector(8, loc);
        let address = smtlib::bits64(0x1000, 64);
        let write = solver.define_const(
            Exp::Store(
                Box::new(Exp::Var(old)),
                Box::new(smtlib::bits64(0x200, 61)),
                Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(payload)))),
            ),
            loc,
        );
        let ite = |guard, yes, no| Exp::Ite(Box::new(guard), Box::new(yes), Box::new(no));
        let merge = |solver: &mut Solver<B64>, guard, yes, no| {
            let result = solver.fresh();
            solver.add_join_definition(Def::DefineConst(result, ite(Exp::Var(guard), yes, no)), false, loc);
            result
        };
        let inner_ram = merge(&mut solver, b, Exp::Var(old), Exp::Var(write));
        let ram = merge(&mut solver, a, Exp::Var(inner_ram), Exp::Var(old));
        let tag = |id| smtlib::bits64(id, 32);
        let inner_tag = merge(&mut solver, b, tag(2288), tag(2289));
        let outer_tag = merge(&mut solver, a, Exp::Var(inner_tag), tag(2288));
        let tag_copy = solver.define_const(Exp::Var(outer_tag), loc);
        let success = solver.define_const(Exp::Neq(Box::new(Exp::Var(tag_copy)), Box::new(tag(2288))), loc);
        let point = checkpoint(&mut solver);
        let mut replay = Solver::<B64>::from_checkpoint(&replay_ctx, point);
        for solver in [&mut solver, &mut replay] {
            let guard = Exp::Var(success);
            let transaction = solver.start_transaction_with_guard(Some(guard.clone()));
            let before = path_smt_stats().solver_checks;
            let mut selected = solver.join_branch_selection(&guard, true).expect("成功标签决定两个方向");
            assert_eq!(solver.select_join_symbol(ram, &mut selected), write);
            assert_eq!(solver.select_ram_for_read(ram), write);
            assert_eq!(path_smt_stats().solver_checks - before, 0);
            let mut memory = crate::memory::Memory::<B64>::new();
            crate::memory::install_seq_memory(&mut memory, 64, solver, false);
            memory.set_ram_version(ram);
            let updated = memory
                .read(Val::Unit, Val::Bits(B64::new(0x1000, 64)), Val::I128(1), solver, false, ReadOpts::default())
                .unwrap();
            let Val::Symbolic(read) = updated else { panic!("顺序 RAM 返回符号字节") };
            let addr = Exp::Bvadd(Box::new(address.clone()), Box::new(Exp::ZeroExtend(56, Box::new(Exp::Var(read)))));
            assert!(solver.transaction_events.iter().any(|event| matches!(event.as_ref(),
                Event::Smt(Def::Assert(Exp::Eq(left, right)), ..) if left.as_ref() == &Exp::Var(read)
                    && matches!(right.as_ref(), Exp::Extract(7, 0, word) if matches!(word.as_ref(), Exp::Select(base, _) if base.as_ref() == &Exp::Var(write)))
            )));
            let read = Exp::Var(read);
            assert!(solver
                .check_sat_with(&Exp::Neq(Box::new(read), Box::new(Exp::Var(payload))), loc)
                .is_unsat()
                .unwrap());
            assert!(solver
                .check_sat_with(&Exp::Eq(Box::new(Exp::Var(payload)), Box::new(smtlib::bits64(7, 8))), loc)
                .is_sat()
                .unwrap());
            let input = Exp::Eq(Box::new(Exp::Var(payload)), Box::new(smtlib::bits64(7, 8)));
            let wrong_address = Exp::Neq(Box::new(addr), Box::new(smtlib::bits64(0x1007, 64)));
            assert!(solver
                .check_sat_with(&Exp::And(Box::new(input), Box::new(wrong_address)), loc)
                .is_unsat()
                .unwrap());
            // 事务安装条件后重绑守卫，不改变已经进入的作用域。
            solver.add(Def::DefineConst(success, Exp::Bool(false)));
            assert_eq!(solver.select_ram_for_read(ram), write);
            solver.rollback_transaction(transaction);
            assert_eq!(solver.select_ram_for_read(ram), ram);
            assert!(solver.join_branch_selection(&guard, false).is_none());
        }
    }

    #[test]
    fn merge_cond_specialize_ignores_rebound_join_arms() {
        configure_tastic(Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let loc = SourceLoc::unknown();
        let guard = solver.declare_const(Ty::Bool, loc);
        let original = solver.declare_const(Ty::BitVec(8), loc);
        let output = solver.fresh();
        solver.add_join_definition(
            Def::DefineConst(
                output,
                Exp::Ite(Box::new(Exp::Var(guard)), Box::new(Exp::Var(original)), Box::new(smtlib::bits64(91, 8))),
            ),
            false,
            loc,
        );
        let tx = solver.start_transaction();
        solver.add(Def::DefineConst(original, smtlib::bits64(27, 8)));
        let mut selected = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
        assert_eq!(solver.select_join_symbol(output, &mut selected), output);
        solver.rollback_transaction(tx);
        let mut selected = solver.join_branch_selection(&Exp::Var(guard), true).unwrap();
        assert_eq!(solver.select_join_symbol(output, &mut selected), original);
    }
}
