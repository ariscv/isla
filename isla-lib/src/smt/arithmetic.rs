//! 在已有 AST 编码入口化简乘法、除法和余数，不依赖路径前提。
use super::*;

impl Ast<'_> {
    fn is_power_of_two_or_zero(&self) -> bool {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let width = Z3_get_bv_sort_size(ctx, Z3_get_sort(ctx, self.z3_ast));
            let zero = Ast::mk_bv_u64(self.ctx, width, 0);
            let one = Ast::mk_bv_u64(self.ctx, width, 1);
            let shift = zero.mk_bvshl(&zero);
            let choice = Ast::mk_bool(self.ctx, false).ite(&zero, &one);
            let shift_decl = Z3_get_app_decl(ctx, Z3_to_app(ctx, shift.z3_ast));
            let choice_decl = Z3_get_app_decl(ctx, Z3_to_app(ctx, choice.z3_ast));
            let mut pending = vec![self.z3_ast];
            // 只限制优化识别成本，不限制执行或求解；未识别的表达式沿用原编码。
            for _ in 0..32 {
                let Some(node) = pending.pop() else { return true };
                if Z3_is_numeral_ast(ctx, node) {
                    Z3_inc_ref(ctx, node);
                    let constant = Ast { z3_ast: node, ctx: self.ctx };
                    let mut masked = constant.mk_bvand(&constant.mk_bvsub(&one));
                    masked.simplify();
                    if !Z3_is_eq_ast(ctx, masked.z3_ast, zero.z3_ast) {
                        return false;
                    }
                } else if Z3_get_ast_kind(ctx, node) == AstKind::App {
                    let app = Z3_to_app(ctx, node);
                    let declaration = Z3_get_app_decl(ctx, app);
                    // 核对实际内建声明，不能把同名未解释函数当移位或条件表达式；
                    // 现用Z3与z3-sys的DeclKind枚举不兼容，沿用内建声明比较。
                    if Z3_is_eq_func_decl(ctx, declaration, shift_decl) {
                        pending.push(Z3_get_app_arg(ctx, app, 0));
                    } else if Z3_is_eq_func_decl(ctx, declaration, choice_decl) {
                        pending.push(Z3_get_app_arg(ctx, app, 1));
                        pending.push(Z3_get_app_arg(ctx, app, 2));
                    } else {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            pending.is_empty()
        }
    }
}

/// 返回带位向量常量的二元项及常量是否在左侧。
pub(super) unsafe fn bitvector_constant_operand(ctx: Z3_context, app: Z3_app) -> Option<(Z3_ast, Z3_ast, bool)> {
    let left = Z3_get_app_arg(ctx, app, 0);
    let right = Z3_get_app_arg(ctx, app, 1);
    if rewrite::is_bitvector_numeral(ctx, right) {
        Some((left, right, false))
    } else if rewrite::is_bitvector_numeral(ctx, left) {
        Some((right, left, true))
    } else {
        None
    }
}

/// 等于零的内建位向量余数，依次返回符号类型、被除数和除数。
pub(super) unsafe fn zero_remainder_operands(ctx: Z3_context, equality: Z3_app) -> Option<(bool, Z3_ast, Z3_ast)> {
    let (rem, constant, _) = bitvector_constant_operand(ctx, equality)?;
    let (mut app, mut kind) = rewrite::application(ctx, rem)?;
    // 符号扩展和零扩展都保留与零相等的条件。
    while kind == DeclKind::SIGN_EXT as u32 || kind == DeclKind::ZERO_EXT as u32 {
        (app, kind) = rewrite::application(ctx, Z3_get_app_arg(ctx, app, 0))?;
    }
    let signed = match kind {
        k if k == DeclKind::BSREM as u32 => true,
        k if k == DeclKind::BUREM as u32 => false,
        // 内部余数的编号随 Z3 版本变化。只在内建位向量声明范围内按名称识别。
        k if (DeclKind::BNUM as u32..DeclKind::PR_UNDEF as u32).contains(&k) => {
            let name = Z3_get_decl_name(ctx, Z3_get_app_decl(ctx, app));
            match CStr::from_ptr(Z3_get_symbol_string(ctx, name)).to_bytes() {
                b"bvsrem_i" => true,
                b"bvurem_i" => false,
                _ => return None,
            }
        }
        _ => return None,
    };
    let mut value = 0;
    (Z3_get_numeral_uint64(ctx, constant, &mut value) && value == 0)
        .then(|| (signed, Z3_get_app_arg(ctx, app, 0), Z3_get_app_arg(ctx, app, 1)))
}

impl<'ctx> Ast<'ctx> {
    pub(super) fn divisibility_operands(&self) -> Option<(Self, Self)> {
        let ctx = self.ctx.z3_ctx;
        unsafe {
            let (app, kind) = rewrite::application(ctx, self.z3_ast)?;
            if kind != DeclKind::EQ as u32 {
                return None;
            }
            let (_, value, divisor) = zero_remainder_operands(ctx, app)?;
            Some((witness_shadow::owned_ast(self.ctx, value), witness_shadow::owned_ast(self.ctx, divisor)))
        }
    }

    pub(super) fn mk_bvsrem(&self, divisor: &Self) -> Self {
        let width = unsafe { rewrite::bitvector_width(self.ctx.z3_ctx, self.z3_ast) };
        if !divisor.is_power_of_two_or_zero() {
            let (Some((left_width, left_nonnegative)), Some((right_width, _))) =
                (self.effective_signed_width(width), divisor.effective_signed_width(width))
            else {
                return z3_binary_op!(Z3_mk_bvsrem, self, divisor);
            };
            let narrow = left_width.max(right_width);
            if narrow >= width {
                return z3_binary_op!(Z3_mk_bvsrem, self, divisor);
            }
            let left = self.extract(narrow - 1, 0);
            let right = divisor.extract(narrow - 1, 0);
            let remainder = z3_binary_op!(Z3_mk_bvsrem, left, right);
            // 余数的符号随被除数，除零时为被除数，最小负数除以 -1 时为零。
            return if left_nonnegative {
                remainder.zero_extend(width - narrow)
            } else {
                remainder.sign_extend(width - narrow)
            };
        }
        let zero = Ast::mk_bv_u64(self.ctx, width, 0);
        let one = Ast::mk_bv_u64(self.ctx, width, 1);
        let mask = divisor.mk_bvsub(&one);
        // srem符号跟随被除数：先对绝对值取低位，再恢复符号。
        // 最高位置位的负除数同样有效；除数零时mask全一，结果仍为被除数。
        // 最小负数的取负按位向量模算术保持原值，也满足此恒等式。
        let positive = self.mk_bvand(&mask);
        let negative = self.mk_bvneg().mk_bvand(&mask).mk_bvneg();
        self.mk_bvslt(&zero).ite(&negative, &positive)
    }
}

impl<'ctx> Ast<'ctx> {
    /// 返回精确表示操作数所需的有符号位宽，以及操作数是否必为非负。
    fn effective_signed_width(&self, width: u32) -> Option<(u32, bool)> {
        if let Some((child, source)) = self.extension_source(width) {
            let child = unsafe { witness_shadow::owned_ast(self.ctx, child) };
            let extra = width - source;
            if self.matches_extension(&child, extra, true) {
                return Some((source, false));
            }
            if source + 1 < width && self.matches_extension(&child, extra, false) {
                // 为零扩展来源保留一位符号位。
                return Some((source + 1, true));
            }
            return None;
        }
        if !self.rewrite_kind(DeclKind::BNUM) {
            return None;
        }
        let bits =
            unsafe { CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(self.ctx.z3_ctx, self.z3_ast)).to_bytes() };
        let negative = bits.len() as u32 == width && bits[0] == b'1';
        let significant_bits =
            if negative { bits.len() - bits.iter().take_while(|&&bit| bit == b'1').count() } else { bits.len() };
        Some((((significant_bits + 1) as u32).max(2), !negative))
    }

    // 末子项由原操作数保活，读取候选时无需增加引用。
    fn extension_source(&self, width: u32) -> Option<(Z3_ast, u32)> {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let (app, _) = rewrite::application(ctx, self.z3_ast)?;
            let count = Z3_get_app_num_args(ctx, app);
            if count == 0 {
                return None;
            }
            let child = Z3_get_app_arg(ctx, app, count - 1);
            let child_sort = Z3_get_sort(ctx, child);
            if Z3_get_sort_kind(ctx, child_sort) != SortKind::BV {
                return None;
            }
            let source = Z3_get_bv_sort_size(ctx, child_sort);
            // 一位有符号数的除零结果+1无法在一位内表示，保留原编码。
            (2..width).contains(&source).then_some((child, source))
        }
    }

    fn matches_extension(&self, child: &Self, extra: u32, signed: bool) -> bool {
        let ctx = self.ctx.z3_ctx;
        let mut rebuilt = if signed { child.sign_extend(extra) } else { child.zero_extend(extra) };
        if unsafe { Z3_is_eq_ast(ctx, self.z3_ast, rebuilt.z3_ast) } {
            return true;
        }
        // DefineConst已把sign_extend化成concat并传播extract到ITE。
        // 以同一原生化简器重建后严格比较AST，不按操作符显示名猜测类型/值域。
        rebuilt.simplify_small();
        unsafe { Z3_is_eq_ast(ctx, self.z3_ast, rebuilt.z3_ast) }
    }

    fn signed_extended_source_width(&self, width: u32) -> Option<u32> {
        let (child, source) = self.extension_source(width)?;
        let child = unsafe { witness_shadow::owned_ast(self.ctx, child) };
        self.matches_extension(&child, width - source, true).then_some(source)
    }

    fn multiply_power_of_two_choice(&self, factor: &Self, width: u32, branches: &mut u8) -> Option<Self> {
        match factor.rewrite_decl_kind()? {
            kind if kind == DeclKind::ITE as u32 => {
                *branches = branches.checked_sub(1)?;
                let [guard, left, right]: [Self; 3] =
                    factor.rewrite_args().try_into().ok().expect("ITE 应有三个操作数");
                let left = self.multiply_power_of_two_choice(&left, width, branches)?;
                let right = self.multiply_power_of_two_choice(&right, width, branches)?;
                Some(guard.ite(&left, &right))
            }
            kind if kind == DeclKind::BNUM as u32 => {
                let bits = unsafe {
                    CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(self.ctx.z3_ctx, factor.z3_ast)).to_bytes()
                };
                match bits {
                    b"0" => Some(factor.clone()),
                    b"1" => Some(self.clone()),
                    [b'1', rest @ ..] if rest.iter().all(|&bit| bit == b'0') => {
                        Some(self.mk_bvshl(&Self::mk_bv_u64(self.ctx, width, rest.len() as u64)))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn mk_bvmul(&self, rhs: &Self) -> Self {
        assert_eq!(self.ctx.z3_ctx, rhs.ctx.z3_ctx, "乘法操作数必须属于同一上下文");
        let width = unsafe { Z3_get_bv_sort_size(self.ctx.z3_ctx, Z3_get_sort(self.ctx.z3_ctx, self.z3_ast)) };
        let rhs_width = unsafe { Z3_get_bv_sort_size(self.ctx.z3_ctx, Z3_get_sort(self.ctx.z3_ctx, rhs.z3_ast)) };
        assert_eq!(width, rhs_width, "乘法操作数位宽必须一致");
        // 二叉 ITE 树最多含八个叶子，即最多七个分支节点。位向量乘二的幂等价于同位宽左移。
        for (value, factor) in [(self, rhs), (rhs, self)] {
            if factor.rewrite_kind(DeclKind::ITE) {
                let mut branches = 7;
                if let Some(product) = value.multiply_power_of_two_choice(factor, width, &mut branches) {
                    return product;
                }
            }
        }
        let (Some((left_child, left_source)), Some((right_child, right_source))) =
            (self.extension_source(width), rhs.extension_source(width))
        else {
            return z3_binary_op!(Z3_mk_bvmul, self, rhs);
        };
        if left_source >= width - right_source {
            return z3_binary_op!(Z3_mk_bvmul, self, rhs);
        }
        let signedness = |operand: &Self, child, source| {
            let child = unsafe { witness_shadow::owned_ast(operand.ctx, child) };
            let extra = width - source;
            if operand.matches_extension(&child, extra, true) {
                Some(true)
            } else {
                operand.matches_extension(&child, extra, false).then_some(false)
            }
        };
        let (Some(left_signed), Some(right_signed)) =
            (signedness(self, left_child, left_source), signedness(rhs, right_child, right_source))
        else {
            return z3_binary_op!(Z3_mk_bvmul, self, rhs);
        };
        let product_width = left_source + right_source;
        let left = self.extract(product_width - 1, 0);
        let right = rhs.extract(product_width - 1, 0);
        let product = z3_binary_op!(Z3_mk_bvmul, left, right);
        // n位与m位的完整乘积在n+m位内表示；混合有/无符号时仍满足此界。
        // 保留全部乘积位后再扩展，让后续范围证明直接化简，避免求解宽乘法的高位。
        if left_signed || right_signed {
            product.sign_extend(width - product_width)
        } else {
            product.zero_extend(width - product_width)
        }
    }

    fn signed_division_by_power_of_two(&self, divisor: &Self, width: u32) -> Option<Self> {
        let bv = |value| Self::mk_bv_u64(self.ctx, width, value);
        let (shift, sign_bit_index) = match divisor.rewrite_decl_kind()? {
            kind if kind == DeclKind::BNUM as u32 => {
                // 正除数为 2 的幂时只有一个置位，且该位低于符号位。
                let bits = unsafe {
                    CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(self.ctx.z3_ctx, divisor.z3_ast)).to_bytes()
                };
                if bits.len() >= width as usize || bits[0] != b'1' || !bits[1..].iter().all(|&bit| bit == b'0') {
                    return None;
                }
                if bits.len() == 1 {
                    return Some(self.clone());
                }
                (bv((bits.len() - 1) as u64), None)
            }
            kind if kind == DeclKind::BSHL as u32 => {
                let [base, shift]: [Self; 2] = divisor.rewrite_args().try_into().ok().expect("左移应有两个操作数");
                if base.z3_ast != bv(1).z3_ast {
                    return None;
                }
                (shift, Some(bv(u64::from(width - 1))))
            }
            _ => return None,
        };

        let unbounded = self.ctx.has_unbounded_rewriting();
        let zero = bv(0);
        let nonnegative = if unbounded {
            let mut sign = self.extract(width - 1, width - 1);
            sign.simplify_small();
            sign.z3_ast == Self::mk_bv_u64(self.ctx, 1, 0).z3_ast
        } else {
            false
        };
        let negative = self.mk_bvslt(&zero);
        let logical = self.mk_bvlshr(&shift);
        // 绝对值按无符号位向量右移。INT_MIN 取负后位模式不变，仍表示正确的无符号幅值。
        // 移位量为零时，两个符号分支都返回原值。
        let quotient =
            if nonnegative { logical } else { negative.ite(&self.mk_bvneg().mk_bvlshr(&shift).mk_bvneg(), &logical) };

        let Some(sign_bit_index) = sign_bit_index else { return Some(quotient) };
        let mut positive_divisor = shift.mk_bvult(&sign_bit_index);
        if unbounded && positive_divisor.simplify_small() && positive_divisor.get_bool_value() == Some(true) {
            return Some(quotient);
        }
        let one = bv(1);
        let by_minimum = if nonnegative {
            zero
        } else {
            let minimum = one.mk_bvshl(&sign_bit_index);
            self.mk_eq(&minimum).ite(&one, &zero)
        };
        // 最高位移位产生 INT_MIN，继续移位得到零。SMT-LIB 的除零结果按被除数符号为 ±1。
        let minus_one = one.mk_bvneg();
        let by_zero = if nonnegative { minus_one } else { negative.ite(&one, &minus_one) };
        Some(positive_divisor.ite(&quotient, &shift.mk_eq(&sign_bit_index).ite(&by_minimum, &by_zero)))
    }

    pub(super) fn mk_bvsdiv(&self, rhs: &Self) -> Self {
        assert_eq!(self.ctx.z3_ctx, rhs.ctx.z3_ctx, "有符号除法操作数必须属于同一上下文");
        let width = unsafe { Z3_get_bv_sort_size(self.ctx.z3_ctx, Z3_get_sort(self.ctx.z3_ctx, self.z3_ast)) };
        let rhs_width = unsafe { Z3_get_bv_sort_size(self.ctx.z3_ctx, Z3_get_sort(self.ctx.z3_ctx, rhs.z3_ast)) };
        assert_eq!(width, rhs_width, "有符号除法操作数位宽必须一致");
        // 在 Z3 构造并化简原生 bvsdiv 之前改写，避免同一节点后来变成 bvsdiv_i。
        if let Some(quotient) = self.signed_division_by_power_of_two(rhs, width) {
            rewrite::record_sdiv_pow2();
            return quotient;
        }
        let (Some(left_source), Some(right_source)) =
            (self.signed_extended_source_width(width), rhs.signed_extended_source_width(width))
        else {
            return z3_binary_op!(Z3_mk_bvsdiv, self, rhs);
        };
        let source = left_source.max(right_source);
        let left = self.extract(source - 1, 0);
        let right = rhs.extract(source - 1, 0);
        let one = Ast::mk_bv_u64(self.ctx, source, 1);
        let shift = Ast::mk_bv_u64(self.ctx, source, u64::from(source - 1));
        let minimum = one.mk_bvshl(&shift);
        let minus_one = one.mk_bvneg();
        let overflow = left.mk_eq(&minimum).mk_and(&right.mk_eq(&minus_one));
        let positive =
            Ast::mk_bv_u64(self.ctx, width, 1).mk_bvshl(&Ast::mk_bv_u64(self.ctx, width, u64::from(source - 1)));
        // 宽除法的MIN/-1为正的2^(n-1)，不能先在n位溢出再符号扩展。
        // 其余商（含SMT除零的±1）都能在n>=2位表示，故窄除法后符号扩展恒等。
        let quotient = z3_binary_op!(Z3_mk_bvsdiv, left, right).sign_extend(width - source);
        overflow.ite(&positive, &quotient)
    }
}
