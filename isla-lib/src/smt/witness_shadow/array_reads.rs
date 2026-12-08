//! 在见证模型中补齐缺失的具体位向量数组读取，并重新核验完整原式。
use super::*;

pub(super) unsafe fn verify_or_complete_array_reads<'ctx>(
    ctx: &'ctx Context,
    model: ModelCopy<'ctx>,
    root: Z3_ast,
) -> Option<ModelCopy<'ctx>> {
    match evaluate_bool(ctx, model.model, root, false) {
        Some(true) => Some(model),
        Some(false) => None,
        None => verify_unresolved(ctx, model.model, root),
    }
}

pub(super) unsafe fn verify_array_reads(ctx: &Context, source: Z3_model, root: Z3_ast) -> Option<ModelCopy<'_>> {
    match evaluate_bool(ctx, source, root, false) {
        Some(true) => {
            Z3_model_inc_ref(ctx.z3_ctx, source);
            Some(ModelCopy { ctx, model: source })
        }
        Some(false) => None,
        None => verify_unresolved(ctx, source, root),
    }
}

unsafe fn verify_unresolved(ctx: &Context, source: Z3_model, root: Z3_ast) -> Option<ModelCopy<'_>> {
    if program_control::stopping() {
        return None;
    }
    // 开启模型补全会写入默认解释。保留原模型用于部分求值，以识别真正缺失的数组。
    let model = copy_model(ctx, source);
    if evaluate_bool(ctx, model.model, root, true) == Some(true) {
        return Some(model);
    }
    drop(model);
    complete_array_reads(ctx, source, root, None)
}

pub(super) unsafe fn complete_array_reads<'ctx>(
    ctx: &'ctx Context,
    source: Z3_model,
    root: Z3_ast,
    candidate: Option<ModelCopy<'ctx>>,
) -> Option<ModelCopy<'ctx>> {
    let z3 = ctx.z3_ctx;
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    let mut residuals = Vec::new();
    let mut assignments = HashMap::new();
    let mut reads = Vec::new();
    for part in query::flatten_connective(z3, &[root], DeclKind::AND) {
        let residual = evaluate_ast(ctx, source, part, false)?;
        match Z3_get_bool_value(z3, residual) {
            Z3_L_TRUE => continue,
            Z3_L_FALSE => return None,
            _ => residuals.push(owned_ast(ctx, residual)),
        }
        for term in query::flatten_connective(z3, &[residual], DeclKind::AND) {
            let (decl, index, value) = concrete_read(z3, free, term)?;
            // 已解释的常量数组或 store 链上的具体读取在部分求值时已被核验。
            // 残留的数组可能带别名或其他非具体解释，只为缺失的声明构造值。
            if Z3_model_has_interp(z3, source, decl) {
                return None;
            }
            match assignments.entry((decl, index)) {
                std::collections::hash_map::Entry::Occupied(entry) if *entry.get() != value => return None,
                std::collections::hash_map::Entry::Occupied(_) => (),
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(value);
                    reads.push((decl, index, value));
                }
            }
        }
    }
    if reads.is_empty() || program_control::stopping() {
        return None;
    }

    let model = candidate.unwrap_or_else(|| copy_model(ctx, source));
    let mut arrays = HashMap::new();
    for (decl, index, value) in reads {
        let array = arrays.entry(decl).or_insert_with(|| {
            let domain = Z3_get_sort(z3, index);
            let width = Z3_get_bv_sort_size(z3, Z3_get_sort(z3, value));
            let zero = Ast::mk_bv_u64(ctx, width, 0);
            owned_ast(ctx, Z3_mk_const_array(z3, domain, zero.z3_ast))
        });
        *array = owned_ast(ctx, Z3_mk_store(z3, array.z3_ast, index, value));
    }
    for (decl, array) in arrays {
        Z3_add_const_interp(z3, model.model, decl, array.z3_ast);
    }
    (evaluate_bool(ctx, model.model, root, true) == Some(true)).then_some(model)
}

pub(super) unsafe fn is_missing_concrete_read(ctx: &Context, source: Z3_model, residual: Z3_ast) -> bool {
    let z3 = ctx.z3_ctx;
    let residual = owned_ast(ctx, residual);
    let free = ctx.small_simplifications.borrow_mut().uninterpreted_kind(z3);
    concrete_read(z3, free, residual.z3_ast).is_some_and(|(decl, _, _)| !Z3_model_has_interp(z3, source, decl))
}

unsafe fn concrete_read(z3: Z3_context, free: u32, term: Z3_ast) -> Option<(Z3_func_decl, Z3_ast, Z3_ast)> {
    let (eq, kind) = application(z3, term)?;
    if kind != DeclKind::EQ as u32 || Z3_get_app_num_args(z3, eq) != 2 {
        return None;
    }
    let mut select = Z3_get_app_arg(z3, eq, 0);
    let mut value = Z3_get_app_arg(z3, eq, 1);
    if rewrite::is_bitvector_numeral(z3, select) {
        std::mem::swap(&mut select, &mut value);
    }
    if !rewrite::is_bitvector_numeral(z3, value) {
        return None;
    }
    let (select, kind) = application(z3, select)?;
    if kind != DeclKind::SELECT as u32 || Z3_get_app_num_args(z3, select) != 2 {
        return None;
    }
    let index = Z3_get_app_arg(z3, select, 1);
    if !rewrite::is_bitvector_numeral(z3, index) {
        return None;
    }
    let array = Z3_get_app_arg(z3, select, 0);
    let (array, kind) = application(z3, array)?;
    (kind == free && Z3_get_app_num_args(z3, array) == 0).then(|| (Z3_get_app_decl(z3, array), index, value))
}
