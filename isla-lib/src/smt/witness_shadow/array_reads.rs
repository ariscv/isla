//! 修补见证模型的具体位向量数组单元，并核验完整原式。
use super::*;

pub(super) unsafe fn verify_or_complete_array_reads<'ctx>(
    ctx: &'ctx Context,
    model: ModelCopy<'ctx>,
    root: Z3_ast,
) -> Option<ModelCopy<'ctx>> {
    match evaluate_bool(ctx, model.model, root, false) {
        Some(true) => verify_completed_model(model, root),
        Some(false) => {
            let violated = find_violated_conjunct(ctx, model.model, root)?;
            repair_array_read_premises(ctx, model.model, root, violated)
        }
        None => verify_unresolved(ctx, model.model, root),
    }
}

pub(super) unsafe fn verify_array_reads(ctx: &Context, source: Z3_model, root: Z3_ast) -> Option<ModelCopy<'_>> {
    match evaluate_bool(ctx, source, root, false) {
        Some(true) => verify_completed_model(copy_model(ctx, source), root),
        Some(false) => None,
        None => verify_unresolved(ctx, source, root),
    }
}

/// 模型补全会写入默认解释，调用方须传入独立模型副本。
pub(super) unsafe fn verify_completed_model(model: ModelCopy<'_>, root: Z3_ast) -> Option<ModelCopy<'_>> {
    (evaluate_bool(model.ctx, model.model, root, true) == Some(true)).then_some(model)
}

unsafe fn verify_unresolved(ctx: &Context, source: Z3_model, root: Z3_ast) -> Option<ModelCopy<'_>> {
    if program_control::stopping() {
        return None;
    }
    // 开启模型补全会写入默认解释。保留原模型用于部分求值，以识别真正缺失的数组。
    if let Some(model) = verify_completed_model(copy_model(ctx, source), root) {
        return Some(model);
    }
    complete_array_reads(ctx, source, root)
}

/// 从目标一侧按需检查合取项。找到违例后立即检查它能否产生具体数组写入。
unsafe fn find_violated_conjunct(ctx: &Context, source: Z3_model, root: Z3_ast) -> Option<Z3_ast> {
    let z3 = ctx.z3_ctx;
    if !application(z3, root).is_some_and(|(_, kind)| kind == DeclKind::AND as u32) {
        return Some(root);
    }
    let mut pending: Vec<(Z3_app, std::ops::Range<u32>)> = Vec::new();
    let mut seen = HashSet::new();
    let mut term = root;
    loop {
        if program_control::stopping() {
            return None;
        }
        if seen.insert(term) {
            match application(z3, term) {
                Some((app, kind)) if kind == DeclKind::AND as u32 => {
                    let mut args = 0..Z3_get_app_num_args(z3, app);
                    if let Some(index) = args.next_back() {
                        if args.start < args.end {
                            pending.push((app, args));
                        }
                        term = Z3_get_app_arg(z3, app, index);
                        continue;
                    }
                }
                _ if evaluate_bool(ctx, source, term, false) == Some(false) => return Some(term),
                _ => (),
            }
        }
        let (app, args) = pending.last_mut()?;
        term = Z3_get_app_arg(z3, *app, args.next_back().expect("待检查的合取必须有剩余项"));
        if args.start == args.end {
            pending.pop();
        }
    }
}

struct ReadSlice<'ctx> {
    decl: Z3_func_decl,
    select: Ast<'ctx>,
    index: Ast<'ctx>,
    lo: u32,
    value: Ast<'ctx>,
}

struct Cell<'ctx> {
    decl: Z3_func_decl,
    select: Ast<'ctx>,
    index: Ast<'ctx>,
    slices: Vec<(u32, Ast<'ctx>)>,
}

pub(super) unsafe fn complete_array_reads<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    root: Z3_ast,
) -> Option<ModelCopy<'ctx>> {
    let z3 = ctx.z3_ctx;
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    let mut assignments = HashMap::new();
    let mut cells: Vec<Cell<'ctx>> = Vec::new();
    for part in query::flatten_connective(z3, &[root], DeclKind::AND)?.into_iter().rev() {
        if program_control::stopping() {
            return None;
        }
        let residual = owned_ast(ctx, evaluate_ast(ctx, source, part, false)?);
        let truth = Z3_get_bool_value(z3, residual.z3_ast);
        if truth == Z3_L_TRUE {
            continue;
        }
        let reads = if let Some(reads) = read_clause(ctx, source, free, part) {
            reads
        } else if truth == Z3_L_UNDEF && residual.z3_ast != part {
            // 部分求值可能已选定守卫，并将缺失数组的拼接等式拆成若干读取。
            let mut reads = Vec::new();
            for term in query::flatten_connective(z3, &[residual.z3_ast], DeclKind::AND)? {
                reads.extend(read_clause(ctx, source, free, term)?);
            }
            reads
        } else {
            return None;
        };
        for ReadSlice { decl, select, index, lo, value } in reads {
            let position = assignments.entry((decl, index.z3_ast)).or_insert(cells.len());
            if *position == cells.len() {
                cells.push(Cell { decl, select, index, slices: vec![(lo, value)] });
                continue;
            }
            let cell = &mut cells[*position];
            let width = value.bv_width().unwrap();
            for (previous_lo, previous) in &cell.slices {
                let overlap_lo = lo.max(*previous_lo);
                let overlap_end = (lo + width).min(previous_lo + previous.bv_width().unwrap());
                if overlap_lo < overlap_end {
                    let left = value.extract(overlap_end - lo - 1, overlap_lo - lo);
                    let right = previous.extract(overlap_end - previous_lo - 1, overlap_lo - previous_lo);
                    if evaluate_bool(ctx, source, left.mk_eq(&right).z3_ast, false) != Some(true) {
                        return None;
                    }
                }
            }
            cell.slices.push((lo, value));
        }
    }
    if cells.is_empty() || program_control::stopping() {
        return None;
    }

    let mut arrays = HashMap::new();
    for Cell { decl, select, index, slices } in cells {
        if program_control::stopping() {
            return None;
        }
        let width = select.bv_width().unwrap();
        let has_interp = Z3_model_has_interp(z3, source, decl);
        let array = arrays.entry(decl).or_insert_with(|| {
            if has_interp {
                let base = Z3_model_get_const_interp(z3, source, decl);
                assert!(!base.is_null(), "已有解释的数组常量必须提供解释");
                owned_ast(ctx, base)
            } else {
                let zero = Ast::mk_bv_u64(ctx, width, 0);
                owned_ast(ctx, Z3_mk_const_array(z3, Z3_get_sort(z3, index.z3_ast), zero.z3_ast))
            }
        });
        let value =
            if let Some((_, full)) = slices.iter().find(|(lo, value)| *lo == 0 && value.bv_width() == Some(width)) {
                full.clone()
            } else {
                let mut value =
                    if has_interp { concretize_bv(ctx, source, select.z3_ast)? } else { Ast::mk_bv_u64(ctx, width, 0) };
                for (lo, slice) in slices {
                    value = replace_bv_slice(&value, lo, slice);
                }
                if !value.simplify() {
                    return None;
                }
                assert!(rewrite::is_bitvector_numeral(z3, value.z3_ast), "修补后的数组单元必须是位向量字面量");
                value
            };
        *array = owned_ast(ctx, Z3_mk_store(z3, array.z3_ast, index.z3_ast, value.z3_ast));
    }
    let model = copy_model(ctx, source);
    for (decl, array) in arrays {
        Z3_add_const_interp(z3, model.model, decl, array.z3_ast);
    }
    verify_completed_model(model, root)
}

pub(super) unsafe fn is_missing_concrete_read(ctx: &Context, source: Z3_model, residual: Z3_ast) -> bool {
    let z3 = ctx.z3_ctx;
    let residual = owned_ast(ctx, residual);
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    read_equality(ctx, source, free, residual.z3_ast)
        .is_some_and(|reads| reads.iter().all(|read| !Z3_model_has_interp(z3, source, read.decl)))
}

pub(super) unsafe fn repair_array_read_premises<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    root: Z3_ast,
    violated: Z3_ast,
) -> Option<ModelCopy<'ctx>> {
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(ctx.z3_ctx);
    read_clause(ctx, source, free, violated)?;
    complete_array_reads(ctx, source, root)
}

pub(super) unsafe fn repair_array_read_clause<'ctx>(goal: &Ast<'ctx>, source: Z3_model) -> Option<ModelCopy<'ctx>> {
    repair_array_read_premises(goal.ctx, source, goal.z3_ast, goal.z3_ast)
}

/// 在析取中选取唯一可修补的数组读等式。选中的分支为整个析取提供试值。
unsafe fn read_clause<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    free: u32,
    term: Z3_ast,
) -> Option<Vec<ReadSlice<'ctx>>> {
    let z3 = ctx.z3_ctx;
    let (app, kind) = application(z3, term)?;
    let read_branch = |branch| {
        if application(z3, branch)?.1 != DeclKind::AND as u32 {
            return read_equality(ctx, source, free, branch);
        }
        let mut reads = Vec::new();
        for conjunct in query::flatten_connective(z3, &[branch], DeclKind::AND)?.into_iter().rev() {
            if evaluate_bool(ctx, source, conjunct, false) != Some(true) {
                reads.extend(read_equality(ctx, source, free, conjunct)?);
            }
        }
        (!reads.is_empty()).then_some(reads)
    };
    if kind == DeclKind::IMPLIES as u32 {
        return read_branch(Z3_get_app_arg(z3, app, 1));
    }
    if kind != DeclKind::OR as u32 {
        return read_equality(ctx, source, free, term);
    }
    let mut reads = None;
    for i in 0..Z3_get_app_num_args(z3, app) {
        if let Some(branch) = read_branch(Z3_get_app_arg(z3, app, i)) {
            if reads.replace(branch).is_some() {
                return None;
            }
        }
    }
    reads
}

unsafe fn read_equality<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    free: u32,
    term: Z3_ast,
) -> Option<Vec<ReadSlice<'ctx>>> {
    let z3 = ctx.z3_ctx;
    let (eq, kind) = application(z3, term)?;
    if kind != DeclKind::EQ as u32 {
        return None;
    }
    let left = Z3_get_app_arg(z3, eq, 0);
    let right = Z3_get_app_arg(z3, eq, 1);
    for (field, expr) in [(left, right), (right, left)] {
        if !has_read_slice(z3, field) || sort_kind_raw(z3, Z3_get_sort(z3, field)) != SortKind::BV as u32 {
            continue;
        }
        if let Some(value) = concretize_bv(ctx, source, expr) {
            if let Some(reads) = read_slices(ctx, source, free, field, value) {
                return Some(reads);
            }
        }
    }
    None
}

/// 只有可展开为读取位段的操作数才需要具体化等式另一侧。
unsafe fn has_read_slice(z3: Z3_context, mut field: Z3_ast) -> bool {
    let (app, kind) = loop {
        let Some((app, kind)) = application(z3, field) else { return false };
        if kind != DeclKind::EXTRACT as u32 {
            break (app, kind);
        }
        if program_control::stopping() {
            return false;
        }
        field = Z3_get_app_arg(z3, app, 0);
    };
    if kind == DeclKind::SELECT as u32 {
        return true;
    }
    if kind != DeclKind::CONCAT as u32 {
        return false;
    }
    let mut pending: Vec<_> = (0..Z3_get_app_num_args(z3, app)).map(|i| Z3_get_app_arg(z3, app, i)).collect();
    let mut visited = HashSet::new();
    while let Some(field) = pending.pop() {
        if program_control::stopping() {
            return false;
        }
        if !visited.insert(field) {
            continue;
        }
        let Some((app, kind)) = application(z3, field) else { continue };
        if kind == DeclKind::SELECT as u32 {
            return true;
        }
        if kind == DeclKind::CONCAT as u32 || kind == DeclKind::EXTRACT as u32 {
            pending.extend((0..Z3_get_app_num_args(z3, app)).map(|i| Z3_get_app_arg(z3, app, i)));
        }
    }
    false
}

/// 把具体值按拼接和截取的位序分配给各读取，保留其余位。
unsafe fn read_slices<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    free: u32,
    field: Z3_ast,
    value: Ast<'ctx>,
) -> Option<Vec<ReadSlice<'ctx>>> {
    let z3 = ctx.z3_ctx;
    let mut pending = vec![(field, 0, value)];
    let mut reads = Vec::new();
    while let Some((field, lo, value)) = pending.pop() {
        if program_control::stopping() {
            return None;
        }
        if let Some((inner, offset, _)) = extract_bitfield(z3, field) {
            pending.push((inner, lo + offset, value));
            continue;
        }
        let (app, kind) = application(z3, field)?;
        let width = value.bv_width().unwrap();
        if kind == DeclKind::CONCAT as u32 {
            let mut end = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, field));
            for i in 0..Z3_get_app_num_args(z3, app) {
                let child = Z3_get_app_arg(z3, app, i);
                let start = end - Z3_get_bv_sort_size(z3, Z3_get_sort(z3, child));
                let child_lo = start.max(lo);
                let child_end = end.min(lo + width);
                if child_lo < child_end {
                    let mut slice = value.extract(child_end - lo - 1, child_lo - lo);
                    if !slice.simplify() {
                        return None;
                    }
                    pending.push((child, child_lo - start, slice));
                }
                end = start;
            }
        } else if kind == DeclKind::SELECT as u32 {
            let array = Z3_get_app_arg(z3, app, 0);
            let (array, kind) = application(z3, array)?;
            if kind != free || Z3_get_app_num_args(z3, array) != 0 {
                return None;
            }
            let index = concretize_bv(ctx, source, Z3_get_app_arg(z3, app, 1))?;
            let decl = Z3_get_app_decl(z3, array);
            reads.push(ReadSlice { decl, select: owned_ast(ctx, field), index, lo, value });
        } else {
            let field = owned_ast(ctx, field);
            let slice = field.extract(lo + width - 1, lo);
            if evaluate_bool(ctx, source, slice.mk_eq(&value).z3_ast, false) != Some(true) {
                return None;
            }
        }
    }
    (!reads.is_empty()).then_some(reads)
}
