//! 数组内存模型：每个槽位保存按目标字节序解释的 64 位字。
//! 字索引去掉地址低三位，标签仍用完整字节地址索引。
//! 对齐整字直接读写；部分写保留其余字节，独占写按返回值整体提交。
//! - Concrete／Constrained 区域：按需将具体内容或生成器约束接入初始数组；
//!   普通具体读与符号读共享当前数组，后续写入可以覆盖初值；
//! - Custom 由 Memory 保留设备分派；Constrained 保留整区域读取合同，读值查询当前数组；
//! - **默认：全符号化**。符号读写地址全域自由、读值/写效来自
//!   字数组，`[[memory_regions]]` 的 symbolic 声明只是"这一段是 RAM、
//!   内容未知"的**纯声明**，不产生任何约束；可访问性/trap 完全交给模型
//!   自身的 PMA/PMP：可访问则正常访存，不可访问则由模型分叉出访存 trap/
//!   access fault，**fault 路径是合法输出、不许被内存层抹掉**；
//! - **判死区域（`region_type = "excluded"`）**：声明"这一段
//!   不关心，遇到了是 unsat"。符号读写地址追加 NOT(与判死区域并集重叠)
//!   约束（`smt_excluded_constraint`）。读在取初值前检查，写在添加约束后检查。
//!   与路径既有断言联立 Unsat 时立即以 `ExecError::Dead` 判死且不发出访存事件。
//!   具体地址与判死区域
//!   重叠时由 `Memory` 的具体地址分派直接返回 `ExecError::Dead`。判死对读和
//!   写一视同仁；零判死区域 = 零约束零开销，与默认一致。
//!
//! 范式来源：上游 isla-testgen 的 `SeqMemory`（esop22 谱系，与本仓 f06371f
//! 的 API 有差异，按本仓源码改写）。
//!
use super::{
    project_address, smt_excluded_constraint, smt_write_excluded_constraint, symbolic_region_matches, Memory,
    MemoryCallbacks, Region, SymbolicMemorySlot, WriteEffect, WriteRequest,
};
use crate::bitvector::{bzhi_u64, BV};
use crate::error::ExecError;
use crate::ir::Val;
use crate::log;
use crate::primop_util::{length_bits, smt_value};
use crate::smt::smtlib::{bits64, Exp, Ty};
use crate::smt::{ReadOpts, Solver, Sym};
use crate::source_loc::SourceLoc;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum MemoryByteOrder {
    #[default]
    Little,
    Big,
}

impl MemoryByteOrder {
    /// 将地址偏移映射到位向量中从最低有效字节起算的位置。
    pub fn value_byte_index(self, offset: u32, bytes: u32) -> u32 {
        match self {
            Self::Little => offset,
            Self::Big => bytes - 1 - offset,
        }
    }
}

/// 顺序内存回调：持有当前数组常量。每次符号写把数组重定义为新常量并更新此记录；
/// 读路径只读，依赖 `Clone` 快照与执行路径的 fork 语义保持各路径独立。
#[derive(Debug, Clone)]
pub struct SeqMemory {
    state: [SymbolicMemorySlot; 3],
    addr_size: u32,
    byte_order: MemoryByteOrder,
    exclusive_writes_succeed: bool,
}

// 字初值供受约束区域读取，当前字和标签数组随访存推进。
const INITIAL_WORDS: usize = 0;
pub(super) const WORDS: usize = 1;
const TAGS: usize = 2;

/// 在 solver 中声明初始字数组和标签数组常量，
/// 并把回调装入 `memory`。必须在生成后续 checkpoint 之前调用，使所有执行
/// 路径共享初始数组定义。
pub fn install_seq_memory<B: BV>(
    memory: &mut Memory<B>,
    addr_size: u32,
    solver: &mut Solver<B>,
    exclusive_writes_succeed: bool,
) {
    install_seq_memory_with_order(memory, addr_size, MemoryByteOrder::Little, solver, exclusive_writes_succeed);
}

pub fn install_seq_memory_with_order<B: BV>(
    memory: &mut Memory<B>,
    addr_size: u32,
    byte_order: MemoryByteOrder,
    solver: &mut Solver<B>,
    exclusive_writes_succeed: bool,
) {
    memory.set_address_layout(addr_size, byte_order);
    // 小于等于一个字的地址空间只用索引 0，SMT 位向量不能为零宽。
    let words_ty = Ty::Array(Box::new(Ty::BitVec(addr_size.saturating_sub(3).max(1))), Box::new(Ty::BitVec(64)));
    let tags_ty = Ty::Array(Box::new(Ty::BitVec(addr_size)), Box::new(Ty::BitVec(1)));
    let memory_var = solver.declare_const(words_ty.clone(), SourceLoc::unknown());
    let tags = solver.declare_const(tags_ty.clone(), SourceLoc::unknown());
    memory.set_client_info(Box::new(SeqMemory {
        state: [
            SymbolicMemorySlot::new("initial words", words_ty.clone(), memory_var),
            SymbolicMemorySlot::new("words", words_ty, memory_var),
            SymbolicMemorySlot::new("tags", tags_ty, tags),
        ],
        addr_size,
        byte_order,
        exclusive_writes_succeed,
    }));
    log!(log::MEMORY, &format!("数组内存模型已启用: memory_var={} addr_size={}", memory_var, addr_size));
}

/// 同一访问的读写共用字索引和位段。按目标字节序拼接后，shift 始终从低位算起。
struct WordAccess {
    indices: Vec<Exp<Sym>>,
    word_bits: u32,
    bits: u32,
    order: MemoryByteOrder,
    shift: Exp<Sym>,
    fixed_shift: Option<u32>,
}

impl WordAccess {
    fn new<B: BV>(memory: &SeqMemory, addr: &Exp<Sym>, bytes: u32, solver: &Solver<B>) -> Self {
        let order = memory.byte_order;
        let width = memory.addr_size;
        let word_bytes = 1 << width.min(3);
        let word_bits = word_bytes * 8;
        let bits = bytes.checked_mul(8).unwrap();
        let offset = project_address(addr.clone(), width, width.min(3)).eval();
        let known = match &offset {
            Exp::Bits64(bits) => Some(bits.lower_u64() as u32),
            _ => solver
                .structural_bitvector(&offset)
                .map(|value| value.lower_u64() as u32)
                .or_else(|| solver.path_implies_equality(&offset, &bits64(0, width.min(3))).then_some(0)),
        };
        // 未知偏移时，只有最后一个字可能多余。结构上能证明不跨界就省去它。
        let slack = (word_bytes - bytes % word_bytes) % word_bytes;
        let extra = match known {
            Some(off) => off > slack,
            None if slack == word_bytes - 1 => false,
            None if slack == 0 => true,
            None => {
                solver.structural_bool(&Exp::Bvule(
                    Box::new(offset.clone()),
                    Box::new(bits64(slack.into(), width.min(3))),
                )) != Some(true)
            }
        };
        let count = bytes.div_ceil(word_bytes) + u32::from(extra);
        let span = count.checked_mul(word_bits).unwrap();
        let base = if width > 3 { Exp::Extract(width - 1, 3, Box::new(addr.clone())).eval() } else { bits64(0, 1) };
        let indices = (0..count)
            .map(|i| {
                if i == 0 || width <= 3 {
                    base.clone()
                } else {
                    Exp::Bvadd(
                        Box::new(base.clone()),
                        Box::new(bits64(bzhi_u64(i.into(), (width - 3).min(64)), width - 3)),
                    )
                    .eval()
                }
            })
            .collect();
        let fixed_shift = known.map(|off| match order {
            MemoryByteOrder::Little => off * 8,
            MemoryByteOrder::Big => span - bits - off * 8,
        });
        let shift = if let Some(lo) = fixed_shift {
            bits64(lo.into(), span)
        } else {
            let shift = Exp::Bvshl(Box::new(project_address(offset, width.min(3), span)), Box::new(bits64(3, span)));
            match order {
                MemoryByteOrder::Little => shift,
                MemoryByteOrder::Big => Exp::Bvsub(Box::new(bits64((span - bits).into(), span)), Box::new(shift)),
            }
        };
        Self { indices, word_bits, bits, order, shift, fixed_shift }
    }

    fn read(&self, version: Sym) -> Exp<Sym> {
        let words = self.indices.iter().map(|index| {
            let word = Exp::Select(Box::new(Exp::Var(version)), Box::new(index.clone()));
            project_address(word, 64, self.word_bits)
        });
        let joined = words
            .reduce(|a, b| match self.order {
                MemoryByteOrder::Little => Exp::Concat(Box::new(b), Box::new(a)),
                MemoryByteOrder::Big => Exp::Concat(Box::new(a), Box::new(b)),
            })
            .unwrap();
        let span = self.indices.len() as u32 * self.word_bits;
        match self.fixed_shift {
            Some(0) if span == self.bits => joined,
            Some(lo) => Exp::Extract(lo + self.bits - 1, lo, Box::new(joined)),
            None => {
                Exp::Extract(self.bits - 1, 0, Box::new(Exp::Bvlshr(Box::new(joined), Box::new(self.shift.clone()))))
            }
        }
    }

    fn write<B: BV>(
        &self,
        previous: Sym,
        data: Exp<Sym>,
        addr_size: u32,
        commit: Option<Sym>,
        solver: &mut Solver<B>,
    ) -> Exp<Sym> {
        let count = self.indices.len() as u32;
        let span = count * self.word_bits;
        let positioned = |value| {
            let wide = project_address(value, self.bits, span);
            if self.fixed_shift == Some(0) {
                wide
            } else {
                Exp::Bvshl(Box::new(wide), Box::new(self.shift.clone()))
            }
        };
        let mut data = positioned(data);
        let mut mask = positioned(crate::primop::smt_ones(self.bits.into()));
        // 多字访问共享移位结果，避免每次切片都复制整段写数据和掩码。
        if count > 1 {
            data = Exp::Var(solver.define_const(data, SourceLoc::unknown()));
            mask = Exp::Var(solver.define_const(mask, SourceLoc::unknown()));
        }
        // 同一轮内各字索引互异。首字若覆盖上一版的末字，其余字也可直接从更早的数组读取。
        let (mut base, mut prior) = match solver.ram_store_at(previous, &self.indices[0]) {
            Some((base, word)) => (base, Some(word)),
            None => (previous, None),
        };
        let mut stored = Exp::Var(base);
        for (i, index) in self.indices.iter().enumerate() {
            let i = i as u32;
            // 窄地址域绕回同一个槽位时，须保留本次写入中先前更新的字节。
            if i != 0 && addr_size > 3 && i.trailing_zeros() >= addr_size - 3 {
                base = solver.define_const(stored, SourceLoc::unknown());
                stored = Exp::Var(base);
            }
            let lo = self.order.value_byte_index(i, count) * self.word_bits;
            let part = |value: &Exp<Sym>| {
                if count == 1 {
                    value.clone()
                } else {
                    Exp::Extract(lo + self.word_bits - 1, lo, Box::new(value.clone()))
                }
            };
            let mut value = project_address(part(&data), self.word_bits, 64);
            let full = self.fixed_shift.is_some_and(|start| start <= lo && lo + self.word_bits <= start + self.bits);
            let previous_word = prior.take();
            if !full || commit.is_some() {
                let old =
                    previous_word.unwrap_or_else(|| Exp::Select(Box::new(Exp::Var(base)), Box::new(index.clone())));
                // 窄地址域成功写入时清零槽位高位。失败时包括高位在内的整个槽位都不变。
                let mut keep = project_address(Exp::Bvnot(Box::new(part(&mask))), self.word_bits, 64);
                if let Some(guard) = commit {
                    let guarded = |yes, no| Exp::Ite(Box::new(Exp::Var(guard)), Box::new(yes), Box::new(no));
                    keep = guarded(keep, bits64(u64::MAX, 64));
                    value = guarded(value, bits64(0, 64));
                }
                value = solver.masked_word(old, keep, value);
            }
            // 整个地址域只有一个槽位时，下一片仍写同一个字，最后才生成数组更新。
            if addr_size <= 3 && i + 1 < count {
                prior = Some(value);
            } else {
                stored = Exp::Store(Box::new(stored), Box::new(index.clone()), Box::new(value));
            }
        }
        stored
    }
}

impl SeqMemory {
    /// 数组运算统一使用索引位宽；访存事件仍由 Memory 保存原始地址。
    fn array_address<B: BV>(&self, address: &Val<B>, solver: &mut Solver<B>) -> Exp<Sym> {
        let width = length_bits(address, solver, SourceLoc::unknown()).expect("数组地址必须是位向量");
        let address = smt_value(address, SourceLoc::unknown()).expect("数组地址必须具有 SMT 表示");
        project_address(address, width, self.addr_size)
    }
}

impl<B: BV> MemoryCallbacks<B> for SeqMemory {
    // 读取只向调用方的 solver 添加约束，区域／回调自身的路径状态不变。
    fn is_pure_reader(&self) -> bool {
        true
    }

    fn write_effect(&self, _: &WriteRequest<B>) -> WriteEffect {
        WriteEffect::Symbolic
    }

    fn symbolic_state(&self) -> &[SymbolicMemorySlot] {
        &self.state
    }

    fn symbolic_state_mut(&mut self) -> &mut [SymbolicMemorySlot] {
        &mut self.state
    }

    fn constrains_symbolic_writes(&self) -> bool {
        true
    }

    fn symbolic_write_exclusion(
        &self,
        regions: &[Region<B>],
        address: &Val<B>,
        bytes: u32,
        solver: &mut Solver<B>,
    ) -> Option<Exp<Sym>> {
        smt_write_excluded_constraint(regions, &self.array_address(address, solver), bytes, solver)
    }

    fn constrains_symbolic_reads(&self) -> bool {
        true
    }

    fn handles_concrete_reads(&self) -> bool {
        true
    }

    fn symbolic_read_address_constraint(
        &self,
        regions: &[Region<B>],
        solver: &mut Solver<B>,
        address: &Val<B>,
        bytes: u32,
    ) -> Option<Exp<Sym>> {
        if regions.iter().any(|region| matches!(region, Region::Excluded(_))) {
            smt_excluded_constraint(regions, &self.array_address(address, solver), bytes, solver)
        } else {
            None
        }
    }

    fn symbolic_read(
        &self,
        regions: &[Region<B>],
        solver: &mut Solver<B>,
        _read_kind: &Val<B>,
        address: &Val<B>,
        bytes: u32,
        tag: &Option<Val<B>>,
        _opts: &ReadOpts,
    ) -> (Val<B>, bool) {
        let array_addr = self.array_address(address, solver);
        if let Some(tag) = tag {
            let version = solver.select_ram_for_read(self.state[TAGS].symbol);
            solver.assert_eq(
                smt_value(tag, SourceLoc::unknown()).expect("读标签必须具有 SMT 表示"),
                Exp::Select(Box::new(Exp::Var(version)), Box::new(array_addr.clone())),
            );
        }

        let access = WordAccess::new(self, &array_addr, bytes, solver);
        let version = solver.select_ram_for_read(self.state[WORDS].symbol);
        let read = access.read(version);
        let initial = self.state[INITIAL_WORDS].symbol;
        let mut initial_value = None;
        // 只约束本次查询涉及的初始字节；Store 链仍可覆盖初值，不能钉死当前数组。
        // 沿用 Memory 的区域优先级，前序区域遮蔽后续区域的初值。
        if regions.iter().any(|region| matches!(region, Region::Concrete(..) | Region::Constrained(..))) {
            // 同次多字节读取只调用每个生成器一次，保留区域内各字节的关联。
            let mut generated = vec![None; regions.len()];
            for i in 0..bytes {
                let byte_addr = solver.define_const(
                    Exp::Bvadd(
                        Box::new(array_addr.clone()),
                        Box::new(bits64(bzhi_u64(i.into(), self.addr_size.min(64)), self.addr_size)),
                    ),
                    SourceLoc::unknown(),
                );
                let region_width = self.addr_size.min(super::Address::BITS);
                let region_addr = project_address(Exp::Var(byte_addr), self.addr_size, region_width);
                for (region_index, region, selected) in symbolic_region_matches(regions, &region_addr, region_width) {
                    let initial_byte = if let Region::Concrete(_, contents) = region {
                        let mut initial_byte = bits64(0, 8);
                        let mut entries: Vec<_> = contents.iter().collect();
                        entries.sort_unstable_by_key(|(address, _)| **address);
                        for (&address, &value) in entries {
                            if u128::from(address) >= (1u128 << region_width) {
                                continue;
                            }
                            initial_byte = Exp::Ite(
                                Box::new(Exp::Eq(
                                    Box::new(region_addr.clone()),
                                    Box::new(bits64(address, region_width)),
                                )),
                                Box::new(bits64(u64::from(value), 8)),
                                Box::new(initial_byte),
                            );
                        }
                        Some(initial_byte)
                    } else if let Region::Constrained(range, generator) = region {
                        if solver
                            .check_candidate_sat_with(&selected, SourceLoc::unknown())
                            .map(|result| result.is_unsat())
                            .transpose()
                            .expect("生成器初值的区域可达性检查必须成功")
                            .unwrap_or(false)
                        {
                            None
                        } else {
                            let width = u32::try_from(range.end - range.start)
                                .unwrap()
                                .checked_mul(8)
                                .expect("生成器区域位宽必须能用 u32 表示");
                            assert!(width >= 8, "生成器区域不能为空");
                            let generated = *generated[region_index].get_or_insert_with(|| {
                                let value = generator(solver);
                                assert_eq!(solver.length(value), Some(width), "生成器位宽必须匹配整个区域");
                                solver.mark_bitvector(value);
                                value
                            });
                            // 生成器位向量的字节位置沿用目标字节序。
                            let offset =
                                Exp::Bvsub(Box::new(region_addr.clone()), Box::new(bits64(range.start, region_width)));
                            let shift = Exp::Bvmul(
                                Box::new(project_address(offset, region_width, width)),
                                Box::new(bits64(8, width)),
                            );
                            let shift = match self.byte_order {
                                MemoryByteOrder::Little => shift,
                                MemoryByteOrder::Big => {
                                    Exp::Bvsub(Box::new(bits64(u64::from(width - 8), width)), Box::new(shift))
                                }
                            };
                            Some(Exp::Extract(
                                7,
                                0,
                                Box::new(Exp::Bvlshr(Box::new(Exp::Var(generated)), Box::new(shift))),
                            ))
                        }
                    } else {
                        None
                    };
                    if let Some(initial_byte) = initial_byte {
                        let value = initial_value
                            .get_or_insert_with(|| solver.define_const(access.read(initial), SourceLoc::unknown()));
                        let bit = self.byte_order.value_byte_index(i, bytes) * 8;
                        let initial = Exp::Extract(bit + 7, bit, Box::new(Exp::Var(*value)));
                        solver.assert(Exp::Or(
                            Box::new(Exp::Not(Box::new(selected))),
                            Box::new(Exp::Eq(Box::new(initial), Box::new(initial_byte))),
                        ));
                    }
                }
            }
        }

        if matches!(address, Val::Bits(_)) {
            if let Some(data) = solver.concrete_ram_read(version, &read, bytes) {
                return (Val::Bits(data), false);
            }
        }

        let value = solver.declare_bitvector(8 * bytes, SourceLoc::unknown());
        let read = match initial_value {
            Some(symbol) if version == initial => Exp::Var(symbol),
            _ => read,
        };
        solver.assert_eq(Exp::Var(value), read);
        (Val::Symbolic(value), false)
    }

    fn symbolic_write(
        &mut self,
        _: &[Region<B>],
        solver: &mut Solver<B>,
        value: Sym,
        request: &WriteRequest<B>,
    ) -> Result<bool, ExecError> {
        let info = SourceLoc::unknown();
        let addr = self.array_address(&request.address, solver);
        let exclusive = request.opts.is_exclusive();
        if exclusive && self.exclusive_writes_succeed {
            solver.assert(Exp::Var(value));
        }
        // 同一提交条件同时控制本次访问的全部数据和标签。
        let commit = (exclusive && !self.exclusive_writes_succeed).then_some(value);
        if request.bytes != 0 {
            let data = request.data.as_ref().expect("有数据字节的写必须提供数据");
            let data = smt_value(data, info).expect("写数据必须具有 SMT 表示");
            let previous = self.state[WORDS].symbol;
            let access = WordAccess::new(self, &addr, request.bytes, solver);
            let stored = access.write(previous, data, self.addr_size, commit, solver);
            self.state[WORDS].symbol = solver.define_const(stored, info);
        }
        if let Some(tag) = &request.tag {
            let tag = smt_value(tag, info).expect("写标签必须具有 SMT 表示");
            let previous = self.state[TAGS].symbol;
            let stored = Exp::Store(Box::new(Exp::Var(previous)), Box::new(addr), Box::new(tag));
            let next = match commit {
                Some(guard) => Exp::Ite(Box::new(Exp::Var(guard)), Box::new(stored), Box::new(Exp::Var(previous))),
                None => stored,
            };
            self.state[TAGS].symbol = solver.define_const(next, info);
        }
        Ok(false)
    }
}

#[cfg(test)]
#[path = "word_tests.rs"]
mod word_tests;
