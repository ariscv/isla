//! 在生成数组定义前合并同字掩码，重放和原生求解共用同一份表达式。
use super::*;

impl<B: BV> Solver<'_, B> {
    pub(crate) fn masked_word(&mut self, mut old: Exp<Sym>, keep: Exp<Sym>, data: Exp<Sym>) -> Exp<Sym> {
        use Exp::*;
        // ((x & k1) | d1) & k2 | d2 = (x & (k1 & k2)) | ((d1 & k2) | d2)。
        // 新掩码同时清除旧字和前次数据中被覆盖的位。用符号共享累积结果，避免复制整条写链。
        let update = |old, keep, data| Bvor(Box::new(Bvand(Box::new(old), Box::new(keep))), Box::new(data));
        let Bvor(kept, previous) = &mut old else { return update(old, keep, data) };
        let Bvand(original, first) = kept.as_mut() else { return update(old, keep, data) };
        let info = SourceLoc::unknown();
        let mut share_mask = |mask: Exp<Sym>| match mask.eval() {
            literal @ Bits64(_) => literal,
            exp => Var(self.define_const(exp, info)),
        };
        let keep = share_mask(keep);
        let combined = share_mask(Bvand(Box::new(first.take()), Box::new(keep.clone())));
        let data = self.define_const(update(previous.take(), keep, data), info);
        update(original.take(), combined, Var(data))
    }
}
