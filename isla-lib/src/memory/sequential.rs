//! 数组内存模型：用 SMT 字节数组 `(Array (_ BitVec addr_size) (_ BitVec 8))`
//! 建模符号内存，使同一条执行路径内同地址读写保持一致：
//!
//! - 读：读值 == 逐字节 `Select` 后按目标字节序 `Concat` 拼接；
//! - 写：对写数据逐字节 `Extract` 构造 `Store` 链；普通写发出事件即提交，
//!   独占写按返回 Bool 条件提交，之后同一路径的读写都基于新数组；
//! - Concrete／Constrained 区域：按需将具体内容或生成器约束接入初始数组；
//!   普通具体读与符号读共享当前数组，后续写入可以覆盖初值；
//! - Custom 由 Memory 保留设备分派；Constrained 保留整区域读取合同，读值查询当前数组；
//! - **默认：全符号化**。符号读写地址全域自由、读值/写效来自
//!   字节数组，`[[memory_regions]]` 的 symbolic 声明只是"这一段是 RAM、
//!   内容未知"的**纯声明**，不产生任何约束；可访问性/trap 完全交给模型
//!   自身的 PMA/PMP：可访问则正常访存，不可访问则由模型分叉出访存 trap/
//!   access fault，**fault 路径是合法输出、不许被内存层抹掉**；
//! - **判死区域（`region_type = "excluded"`）**：声明"这一段
//!   不关心，遇到了是 unsat"。符号读写地址追加 NOT(与判死区域并集重叠)
//!   约束（`smt_excluded_constraint`）。读在取初值前检查，写在添加约束后检查。
//!   与路径既有断言联立 Unsat 时立即以 BadRead/BadWrite 判死且不发出访存事件。
//!   具体地址与判死区域
//!   重叠时由 `Memory` 的具体地址分派直接 BadRead/BadWrite。判死对读和
//!   写一视同仁；零判死区域 = 零约束零开销，与默认一致。
//!
//! 范式来源：上游 isla-testgen 的 `SeqMemory`（esop22 谱系，与本仓 f06371f
//! 的 API 有差异，按本仓源码改写）。
//!
use super::{
    project_address, smt_excluded_constraint, symbolic_region_matches, Memory, MemoryCallbacks, Region,
    SymbolicMemorySlot, WriteEffect, WriteRequest,
};
use crate::bitvector::BV;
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

// 字节初值供受约束区域读取，当前字节和标签数组随访存推进。
const INITIAL_BYTES: usize = 0;
pub(super) const BYTES: usize = 1;
const TAGS: usize = 2;

/// 在 solver 中声明初始字节和标签数组常量。字节数组类型为 `(Array (_ BitVec addr_size) (_ BitVec 8))`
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
    let array_type = |element_width| Ty::Array(Box::new(Ty::BitVec(addr_size)), Box::new(Ty::BitVec(element_width)));
    let bytes_ty = array_type(8);
    let tags_ty = array_type(1);
    let memory_var = solver.declare_const(bytes_ty.clone(), SourceLoc::unknown());
    let tags = solver.declare_const(tags_ty.clone(), SourceLoc::unknown());
    memory.set_client_info(Box::new(SeqMemory {
        state: [
            SymbolicMemorySlot::new("initial bytes", bytes_ty.clone(), memory_var),
            SymbolicMemorySlot::new("bytes", bytes_ty, memory_var),
            SymbolicMemorySlot::new("tags", tags_ty, tags),
        ],
        addr_size,
        byte_order,
        exclusive_writes_succeed,
    }));
    log!(log::MEMORY, &format!("数组内存模型已启用: memory_var={} addr_size={}", memory_var, addr_size));
}

/// 从最低有效字节开始构造读取值。
fn smt_read_exp(memory: Sym, addr_exp: &Exp<Sym>, addr_size: u32, bytes: u32, order: MemoryByteOrder) -> Exp<Sym> {
    let select = |index| {
        let offset = order.value_byte_index(index, bytes);
        let address = if offset == 0 {
            addr_exp.clone()
        } else {
            Exp::Bvadd(Box::new(addr_exp.clone()), Box::new(bits64(u64::from(offset), addr_size)))
        };
        Exp::Select(Box::new(Exp::Var(memory)), Box::new(address))
    };
    (1..bytes).fold(select(0), |result, index| Exp::Concat(Box::new(select(index)), Box::new(result)))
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
        smt_excluded_constraint(regions, &self.array_address(address, solver), bytes, solver)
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

        // 只约束本次查询涉及的初始字节；Store 链仍可覆盖初值，不能钉死当前数组。
        // 沿用 Memory 的区域优先级，前序区域遮蔽后续区域的初值。
        if regions.iter().any(|region| matches!(region, Region::Concrete(..) | Region::Constrained(..))) {
            // 同次多字节读取只调用每个生成器一次，保留区域内各字节的关联。
            let mut generated = vec![None; regions.len()];
            for i in 0..bytes {
                let byte_addr = solver.define_const(
                    Exp::Bvadd(Box::new(array_addr.clone()), Box::new(bits64(u64::from(i), self.addr_size))),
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
                        let initial = Exp::Select(
                            Box::new(Exp::Var(self.state[INITIAL_BYTES].symbol)),
                            Box::new(Exp::Var(byte_addr)),
                        );
                        solver.assert(Exp::Or(
                            Box::new(Exp::Not(Box::new(selected))),
                            Box::new(Exp::Eq(Box::new(initial), Box::new(initial_byte))),
                        ));
                    }
                }
            }
        }

        let version = solver.select_ram_for_read(self.state[BYTES].symbol);
        if matches!(address, Val::Bits(_)) {
            if let Some(data) = solver.concrete_ram_read(version, &array_addr, self.addr_size, bytes, self.byte_order) {
                return (Val::Bits(data), false);
            }
        }

        let value = solver.declare_bitvector(8 * bytes, SourceLoc::unknown());
        let read_prop = Exp::Eq(
            Box::new(Exp::Var(value)),
            Box::new(smt_read_exp(version, &array_addr, self.addr_size, bytes, self.byte_order)),
        );
        solver.assert(read_prop);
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
        let mut update = |previous, updated| {
            let next = if exclusive && !self.exclusive_writes_succeed {
                Exp::Ite(Box::new(Exp::Var(value)), Box::new(updated), Box::new(Exp::Var(previous)))
            } else {
                updated
            };
            solver.define_const(next, info)
        };
        if request.bytes != 0 {
            let data = request.data.as_ref().expect("有数据字节的写必须提供数据");
            let data = smt_value(data, info).expect("写数据必须具有 SMT 表示");
            let previous = self.state[BYTES].symbol;
            let mut stored = Exp::Var(previous);
            for i in 0..request.bytes {
                let index = if i == 0 {
                    addr.clone()
                } else {
                    Exp::Bvadd(Box::new(addr.clone()), Box::new(bits64(u64::from(i), self.addr_size)))
                };
                let bit = self.byte_order.value_byte_index(i, request.bytes) * 8;
                stored = Exp::Store(
                    Box::new(stored),
                    Box::new(index),
                    Box::new(Exp::Extract(bit + 7, bit, Box::new(data.clone()))),
                );
            }
            self.state[BYTES].symbol = update(previous, stored);
        }
        if let Some(tag) = &request.tag {
            let tag = smt_value(tag, info).expect("写标签必须具有 SMT 表示");
            let previous = self.state[TAGS].symbol;
            let stored = Exp::Store(Box::new(Exp::Var(previous)), Box::new(addr), Box::new(tag));
            self.state[TAGS].symbol = update(previous, stored);
        }
        Ok(false)
    }
}
