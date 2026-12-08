//! 在已有 AST 编码入口化简乘法、除法和余数，不依赖路径前提。
use super::*;

impl Ast<'_> {
    fn is_power_of_two_or_zero(&self) -> bool {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let mut pending = vec![self.z3_ast];
            let mut visited = HashSet::new();
            // 只限制优化识别成本，不限制执行或求解；未识别的表达式沿用原编码。
            while let Some(node) = pending.pop() {
                if !visited.insert(node) {
                    continue;
                }
                if visited.len() > 32 {
                    return false;
                }
                let Some((app, kind)) = rewrite::application(ctx, node) else { return false };
                match kind {
                    k if k == DeclKind::BNUM as u32 => {
                        let bits = CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(ctx, node)).to_bytes();
                        if bits[1..].contains(&b'1') {
                            return false;
                        }
                    }
                    k if [DeclKind::BSHL as u32, DeclKind::ZERO_EXT as u32, DeclKind::EXTRACT as u32].contains(&k) => {
                        pending.push(Z3_get_app_arg(ctx, app, 0));
                    }
                    k if k == DeclKind::ITE as u32 => {
                        pending.push(Z3_get_app_arg(ctx, app, 1));
                        pending.push(Z3_get_app_arg(ctx, app, 2));
                    }
                    k if k == DeclKind::CONCAT as u32 => {
                        let mut nonzero = None;
                        for i in 0..Z3_get_app_num_args(ctx, app) {
                            let child = Z3_get_app_arg(ctx, app, i);
                            let mut bits = 0;
                            if rewrite::is_bitvector_numeral(ctx, child)
                                && Z3_get_numeral_uint64(ctx, child, &mut bits)
                                && bits == 0
                            {
                                continue;
                            }
                            if nonzero.replace(child).is_some() {
                                return false;
                            }
                        }
                        pending.extend(nonzero);
                    }
                    _ => return false,
                }
            }
            true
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
        if crate::executor::program_control::stopping() {
            return None;
        }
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
    fn division_width(&self, divisor: &Self) -> u32 {
        let ctx = self.ctx.z3_ctx;
        assert_eq!(ctx, divisor.ctx.z3_ctx, "除余操作数必须属于同一上下文");
        let width = unsafe { rewrite::bitvector_width(ctx, self.z3_ast) };
        let divisor_width = unsafe { rewrite::bitvector_width(ctx, divisor.z3_ast) };
        assert_eq!(width, divisor_width, "除余操作数位宽必须一致");
        width
    }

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
        let width = self.division_width(divisor);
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
        // 一位有符号数的除零结果 +1 无法在一位内表示。
        if let Some((child, source)) = self.extension_source(width, 2) {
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

    fn effective_unsigned_width(&self, width: u32) -> Option<u32> {
        if let Some((child, source)) = self.extension_source(width, 1) {
            let child = unsafe { witness_shadow::owned_ast(self.ctx, child) };
            return self.matches_extension(&child, width - source, false).then_some(source);
        }
        if !self.rewrite_kind(DeclKind::BNUM) {
            return None;
        }
        let bits =
            unsafe { CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(self.ctx.z3_ctx, self.z3_ast)).to_bytes() };
        Some(bits.len() as u32)
    }

    // 末子项由原操作数保活，读取候选时无需增加引用。
    fn extension_source(&self, width: u32, min_source: u32) -> Option<(Z3_ast, u32)> {
        unsafe {
            let ctx = self.ctx.z3_ctx;
            let (app, _) = rewrite::application(ctx, self.z3_ast)?;
            let count = Z3_get_app_num_args(ctx, app);
            if count == 0 {
                return None;
            }
            let child = Z3_get_app_arg(ctx, app, count - 1);
            let child_sort = Z3_get_sort(ctx, child);
            if rewrite::sort_kind_raw(ctx, child_sort) != SortKind::BV as u32 {
                return None;
            }
            let source = Z3_get_bv_sort_size(ctx, child_sort);
            (min_source..width).contains(&source).then_some((child, source))
        }
    }

    fn matches_extension(&self, child: &Self, extra: u32, signed: bool) -> bool {
        let ctx = self.ctx.z3_ctx;
        if !signed {
            // 零扩展常见形态为 ZERO_EXT 或 CONCAT(0, child)，纯 AST 匹配可避开受限化简步数错误。
            if let Some((app, kind)) = unsafe { rewrite::application(ctx, self.z3_ast) } {
                if kind == DeclKind::ZERO_EXT as u32 && unsafe { Z3_get_app_arg(ctx, app, 0) } == child.z3_ast {
                    return true;
                }
                if kind == DeclKind::CONCAT as u32 && unsafe { Z3_get_app_num_args(ctx, app) } == 2 {
                    let prefix = unsafe { Z3_get_app_arg(ctx, app, 0) };
                    let suffix = unsafe { Z3_get_app_arg(ctx, app, 1) };
                    if suffix == child.z3_ast && unsafe { rewrite::is_bitvector_numeral(ctx, prefix) } {
                        let bits =
                            unsafe { CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(ctx, prefix)).to_bytes() };
                        if bits.iter().all(|&bit| bit == b'0') {
                            return true;
                        }
                    }
                }
            }
        }
        let mut rebuilt = if signed { child.sign_extend(extra) } else { child.zero_extend(extra) };
        if unsafe { Z3_is_eq_ast(ctx, self.z3_ast, rebuilt.z3_ast) } {
            return true;
        }
        if !self.ctx.has_unbounded_rewriting() {
            return false;
        }
        // DefineConst已把sign_extend化成concat并传播extract到ITE。
        // 以同一原生化简器重建后严格比较AST，不按操作符显示名猜测类型/值域。
        rebuilt.simplify_small();
        unsafe { Z3_is_eq_ast(ctx, self.z3_ast, rebuilt.z3_ast) }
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
            (self.extension_source(width, 2), rhs.extension_source(width, 2))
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

    // 有符号负 2 的幂在二进制补码中是连续的高位 1，后接若干个 0。
    fn power_of_two_literal(&self, width: u32, signed: bool) -> Option<(u64, bool)> {
        if !self.rewrite_kind(DeclKind::BNUM) {
            return None;
        }
        let ctx = self.ctx.z3_ctx;
        let bits = unsafe { CStr::from_ptr(rewrite::Z3_get_numeral_binary_string(ctx, self.z3_ast)).to_bytes() };
        if bits[0] != b'1' {
            return None;
        }
        let negative = signed && bits.len() == width as usize;
        let ones = if negative { bits.iter().take_while(|&&bit| bit == b'1').count() } else { 1 };
        bits[ones..].iter().all(|&bit| bit == b'0').then_some(((bits.len() - ones) as u64, negative))
    }

    fn power_of_two_shift(&self, width: u32) -> Option<Self> {
        if !self.rewrite_kind(DeclKind::BSHL) {
            return None;
        }
        let [base, shift]: [Self; 2] = self.rewrite_args().try_into().ok().expect("左移应有两个操作数");
        (base.z3_ast == Self::mk_bv_u64(self.ctx, width, 1).z3_ast).then_some(shift)
    }

    // 只有所有值臂都能消去除法时才保留原守卫重建 ITE。每个共享节点只改写一次，并限制不同节点数。
    fn rewrite_power_of_two_division(&self, rewrite_leaf: impl Fn(&Self) -> Option<Self>) -> Option<Self> {
        if !self.rewrite_kind(DeclKind::ITE) {
            return rewrite_leaf(self);
        }
        const MAX_ITE_NODES: usize = 32;
        let mut quotients = HashMap::<Z3_ast, Self>::new();
        let mut pending = vec![self.clone()];
        while let Some(divisor) = pending.last() {
            if quotients.len() + pending.len() > MAX_ITE_NODES {
                return None;
            }
            let quotient = if divisor.rewrite_kind(DeclKind::ITE) {
                let [guard, yes, no]: [Self; 3] =
                    divisor.rewrite_args().try_into().ok().expect("ITE 应有守卫和两个值臂");
                let Some(yes_quotient) = quotients.get(&yes.z3_ast) else {
                    pending.push(yes);
                    continue;
                };
                let Some(no_quotient) = quotients.get(&no.z3_ast) else {
                    pending.push(no);
                    continue;
                };
                guard.ite(yes_quotient, no_quotient)
            } else {
                rewrite_leaf(divisor)?
            };
            quotients.insert(divisor.z3_ast, quotient);
            pending.pop();
        }
        Some(quotients.remove(&self.z3_ast).expect("已遍历的 ITE 应有商"))
    }

    fn signed_division_by_power_of_two(&self, divisor: &Self, width: u32) -> Option<Self> {
        let bv = |value| Self::mk_bv_u64(self.ctx, width, value);
        let (shift, sign_bit_index, negative_divisor) =
            if let Some((exponent, negative)) = divisor.power_of_two_literal(width, true) {
                if exponent == 0 {
                    // 位向量取负保留最小负数除以 -1 的模溢出结果。
                    return Some(if negative { self.mk_bvneg() } else { self.clone() });
                }
                if negative && exponent == u64::from(width - 1) {
                    return Some(self.mk_eq(divisor).ite(&bv(1), &bv(0)));
                }
                (bv(exponent), None, negative)
            } else if let Some(shift) = divisor.power_of_two_shift(width) {
                (shift, Some(bv(u64::from(width - 1))), false)
            } else {
                let zero = bv(0);
                return (divisor.z3_ast == zero.z3_ast).then(|| self.mk_bvslt(&zero).ite(&bv(1), &bv(1).mk_bvneg()));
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
        let positive_quotient = if negative_divisor { logical.mk_bvneg() } else { logical };
        let quotient = if nonnegative {
            positive_quotient
        } else {
            let magnitude = self.mk_bvneg().mk_bvlshr(&shift);
            let negative_quotient = if negative_divisor { magnitude } else { magnitude.mk_bvneg() };
            negative.ite(&negative_quotient, &positive_quotient)
        };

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

    fn narrow_unsigned_operands(&self, divisor: &Self, width: u32) -> Option<(Self, Self, u32)> {
        let narrow = self.effective_unsigned_width(width)?.max(divisor.effective_unsigned_width(width)?);
        (narrow < width).then(|| (self.extract(narrow - 1, 0), divisor.extract(narrow - 1, 0), narrow))
    }

    pub(super) fn mk_bvurem(&self, divisor: &Self) -> Self {
        let width = self.division_width(divisor);
        if divisor.is_power_of_two_or_zero() {
            let one = Self::mk_bv_u64(self.ctx, width, 1);
            // 除数为零时掩码全 1，余数为被除数。
            return self.mk_bvand(&divisor.mk_bvsub(&one));
        }
        let Some((left, right, narrow)) = self.narrow_unsigned_operands(divisor, width) else {
            return z3_binary_op!(Z3_mk_bvurem, self, divisor);
        };
        z3_binary_op!(Z3_mk_bvurem, left, right).zero_extend(width - narrow)
    }

    pub(super) fn mk_bvudiv(&self, divisor: &Self) -> Self {
        let width = self.division_width(divisor);
        let bv = |value| Self::mk_bv_u64(self.ctx, width, value);
        let zero = bv(0);
        if let Some(quotient) = divisor.rewrite_power_of_two_division(|leaf| {
            if let Some((exponent, _)) = leaf.power_of_two_literal(width, false) {
                Some(self.mk_bvlshr(&bv(exponent)))
            } else if let Some(shift) = leaf.power_of_two_shift(width) {
                Some(leaf.mk_eq(&zero).ite(&zero.mk_bvnot(), &self.mk_bvlshr(&shift)))
            } else {
                (leaf.z3_ast == zero.z3_ast).then(|| zero.mk_bvnot())
            }
        }) {
            return quotient;
        }
        let Some((left, right, narrow)) = self.narrow_unsigned_operands(divisor, width) else {
            return z3_binary_op!(Z3_mk_bvudiv, self, divisor);
        };
        let quotient = z3_binary_op!(Z3_mk_bvudiv, left, right).zero_extend(width - narrow);
        // 窄除以零产生的全 1 零扩展后少了高位，必须在原位宽生成全 1。
        right.mk_eq(&Self::mk_bv_u64(self.ctx, narrow, 0)).ite(&zero.mk_bvnot(), &quotient)
    }

    pub(super) fn mk_bvsmod(&self, divisor: &Self) -> Self {
        let width = self.division_width(divisor);
        if let Some((_, false)) = divisor.power_of_two_literal(width, true) {
            let one = Self::mk_bv_u64(self.ctx, width, 1);
            return self.mk_bvand(&divisor.mk_bvsub(&one));
        }
        z3_binary_op!(Z3_mk_bvsmod, self, divisor)
    }

    pub(super) fn mk_bvsdiv(&self, rhs: &Self) -> Self {
        let width = self.division_width(rhs);
        // 在 Z3 构造并化简原生 bvsdiv 之前改写，避免同一节点后来变成 bvsdiv_i。
        if let Some(quotient) =
            rhs.rewrite_power_of_two_division(|leaf| self.signed_division_by_power_of_two(leaf, width))
        {
            rewrite::record_sdiv_pow2();
            return quotient;
        }
        let (Some((left_width, left_nonnegative)), Some((right_width, right_nonnegative))) =
            (self.effective_signed_width(width), rhs.effective_signed_width(width))
        else {
            return z3_binary_op!(Z3_mk_bvsdiv, self, rhs);
        };
        let source = left_width.max(right_width);
        if source >= width {
            return z3_binary_op!(Z3_mk_bvsdiv, self, rhs);
        }
        let left = self.extract(source - 1, 0);
        let right = rhs.extract(source - 1, 0);
        // 除零的 ±1 在至少两位内都能表示，结果统一符号扩展。
        let quotient = z3_binary_op!(Z3_mk_bvsdiv, left, right).sign_extend(width - source);
        if left_nonnegative || right_nonnegative || left_width < source {
            return quotient;
        }
        let one = Ast::mk_bv_u64(self.ctx, source, 1);
        let shift = Ast::mk_bv_u64(self.ctx, source, u64::from(source - 1));
        let minimum = one.mk_bvshl(&shift);
        let minus_one = one.mk_bvneg();
        let overflow = left.mk_eq(&minimum).mk_and(&right.mk_eq(&minus_one));
        let positive =
            Ast::mk_bv_u64(self.ctx, width, 1).mk_bvshl(&Ast::mk_bv_u64(self.ctx, width, u64::from(source - 1)));
        // 宽除法的MIN/-1为正的2^(n-1)，不能先在n位溢出再符号扩展。
        overflow.ite(&positive, &quotient)
    }
}
