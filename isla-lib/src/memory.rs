// BSD 2-Clause License
//
// Copyright (c) 2019, 2020 Alasdair Armstrong
// Copyright (c) 2020 Brian Campbell
//
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
// 1. Redistributions of source code must retain the above copyright
// notice, this list of conditions and the following disclaimer.
//
// 2. Redistributions in binary form must reproduce the above copyright
// notice, this list of conditions and the following disclaimer in the
// documentation and/or other materials provided with the distribution.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
// "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
// LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
// A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
// HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
// SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
// LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
// DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
// THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
// (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
// OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

//! The memory is split up into various regions defined by a half-open
//! range between two addresses [base, top). This is done because we
//! want to give different semantics to various parts of memory,
//! e.g. program memory should be concrete, whereas the memory used
//! for loads and stores in litmus tests need to be totally symbolic
//! so the bevhaior can be imposed later as part of the concurrency
//! model.

use std::collections::HashMap;
use std::convert::TryFrom;
use std::fmt;
use std::ops::Range;
use std::sync::Arc;

use crate::bitvector::BV;
use crate::error::ExecError;
use crate::executor::HostMemoryReason;
use crate::ir;
use crate::ir::Val;
use crate::log;
use crate::primop_util::replace_mixed_bits;
use crate::probe;
use crate::smt::smtlib::{bits64, Def, Exp};
use crate::smt::{Event, Model, ModelVal, ReadOpts, SmtResult, Solver, Sym, WriteOpts};
use crate::source_loc::SourceLoc;

/// For now, we assume that we only deal with 64-bit architectures.
pub type Address = u64;

/// 读取通过返回值和传入求解器中的约束表达符号效果。影响返回值且随路径
/// 变化的状态必须由求解器表示，才能在汇合时按守卫合并。
/// 宿主侧状态视为与路径无关。线程安全的统计可以记录回调的实际调用次数。
pub trait CustomRegion<B> {
    /// 声明读取可在帧之间安全共享。默认 false，执行帧复制时调用 `clone_dyn`。
    fn is_pure_reader(&self) -> bool {
        false
    }

    fn read(
        &self,
        read_kind: Val<B>,
        address: Address,
        bytes: u32,
        solver: &mut Solver<B>,
        tag: bool,
    ) -> Result<Val<B>, ExecError>;

    fn write(
        &mut self,
        write_kind: Val<B>,
        address: Address,
        data: Val<B>,
        solver: &mut Solver<B>,
        tag: Option<Val<B>>,
    ) -> Result<Val<B>, ExecError>;

    fn initial_value(&self, address: Address, bytes: u32) -> Option<B>;

    /// Return a static string denoting the 'kind' or 'name' of memory
    /// this custom region is representing, e.g. "device" or
    /// "page_table". This information is only used for display
    /// purposes, and has no semantic meaning.
    fn region_name(&self) -> &'static str;

    /// Trait objects (`dyn T`) are in general not cloneable, so we
    /// require a method that allows us to implement clone ourselves
    /// for types containing `Box<dyn T>`. The implementation will
    /// nearly always be just `Box::new(self.clone())`.
    /// 克隆时隔离帧私有的宿主侧可变字段。只读数据和与路径无关的线程安全统计可以共享。
    fn clone_dyn(&self) -> Box<dyn Send + Sync + CustomRegion<B>>;
}

pub enum Region<B> {
    /// 生成器只在传入的求解器中声明或约束表示整个区域内容的位向量。
    /// 生成器必须遵守纯读取契约，因此读取可以在合并后的路径上执行。
    Constrained(Range<Address>, Arc<dyn Send + Sync + Fn(&mut Solver<B>) -> Sym>),
    /// A region of arbitrary symbolic locations
    Symbolic(Range<Address>),
    /// A read only region of arbitrary symbolic locations intended for code
    SymbolicCode(Range<Address>),
    /// 具体内存的字节表按区域共享，写入时仅分离目标区域。
    Concrete(Range<Address>, Arc<HashMap<Address, u8>>),
    /// 判死区域：声明"这一段不关心"。任何访问（读或写，符号或
    /// 具体地址）与该区域重叠即判死该执行路径——具体地址直接 BadRead/
    /// BadWrite；符号地址由回调追加 NOT(与判死区域并集重叠) 约束，与路径
    /// 既有断言联立 Unsat 时立即判死。区域内没有任何内容语义。
    Excluded(Range<Address>),
    /// A custom region
    Custom(Range<Address>, Box<dyn Send + Sync + CustomRegion<B>>),
}

impl<B> Clone for Region<B> {
    fn clone(&self) -> Self {
        use Region::*;
        match self {
            Constrained(r, contents) => Constrained(r.clone(), contents.clone()),
            Symbolic(r) => Symbolic(r.clone()),
            SymbolicCode(r) => SymbolicCode(r.clone()),
            Concrete(r, contents) => Concrete(r.clone(), Arc::clone(contents)),
            Excluded(r) => Excluded(r.clone()),
            Custom(r, contents) => Custom(r.clone(), contents.clone_dyn()),
        }
    }
}

pub enum SmtKind {
    ReadData,
    ReadInstr,
    WriteData,
}

impl<B> fmt::Debug for Region<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Region::*;
        match self {
            Constrained(r, _) => write!(f, "Constrained({:?}, <closure>)", r),
            Symbolic(r) => write!(f, "Symbolic({:?})", r),
            SymbolicCode(r) => write!(f, "SymbolicCode({:?})", r),
            Concrete(r, locs) => write!(f, "Concrete({:?}, {:?})", r, locs),
            Excluded(r) => write!(f, "Excluded({:?})", r),
            Custom(r, _) => write!(f, "Custom({:?}, <trait object>)", r),
        }
    }
}

impl<B> Region<B> {
    fn region_name(&self) -> &'static str {
        match self {
            Region::Constrained(_, _) => "constrained",
            Region::Symbolic(_) => "symbolic",
            Region::SymbolicCode(_) => "symbolic code",
            Region::Concrete(_, _) => "concrete",
            Region::Excluded(_) => "excluded",
            Region::Custom(_, contents) => contents.region_name(),
        }
    }

    pub fn region_range(&self) -> &Range<Address> {
        match self {
            Region::Constrained(r, _) => r,
            Region::Symbolic(r) => r,
            Region::SymbolicCode(r) => r,
            Region::Concrete(r, _) => r,
            Region::Excluded(r) => r,
            Region::Custom(r, _) => r,
        }
    }
}

// Optional client interface.  At the time of writing this is only
// used by the test generation to enforce sequential memory, so we
// jump through a few hoops to avoid other clients seeing it.  If it
// was used more generally then it would be better to parametrise the
// Memory struct instead.

/// 读取的符号效果由返回值和传入求解器中的约束表示。影响读值且随路径变化的状态
/// 必须由求解器表示，例如 `SeqMemory` 的 RAM 版本在汇合点按守卫合成 ITE。
/// 宿主侧状态视为与路径无关，写入通过 `&mut self` 更新各帧自己的回调。
pub trait MemoryCallbacks<B>: fmt::Debug + MemoryCallbacksClone<B> + Send + Sync {
    /// 声明读取可在各帧之间共享，允许写时复制。默认 false，回调随执行帧克隆。
    fn is_pure_reader(&self) -> bool {
        false
    }

    /// 返回当前 RAM 数组版本即声明写入仅更新 solver 和此版本。
    /// 除版本和传入 solver 外，推演写不得修改回调状态或产生宿主副作用。
    fn ram_version(&self) -> Option<Sym> {
        None
    }

    fn set_ram_version(&mut self, _version: Sym) {
        panic!("支持推演写的内存回调必须能设置 RAM 版本");
    }

    /// 回调若会用区域约束排除非符号内存的写入，可直接处理尚未收窄的符号地址。
    /// Custom 区域始终先经 Memory 检查，唯一地址调用设备，否则拆分重试。
    /// 默认仍由 Memory 提前检查可能与具体区域重叠的地址。
    fn constrains_symbolic_writes(&self) -> bool {
        false
    }

    /// 使用回调实际的地址表示生成写入排除约束，由 Memory 检查并提交。
    fn symbolic_write_exclusion(&self, _: &[Region<B>], _: &Val<B>, _: u32, _: &mut Solver<B>) -> Option<Exp<Sym>> {
        None
    }

    /// 回调能自行处理符号读地址约束时，可直接处理尚未收窄的符号地址。
    /// 回调须保留已知初值；Custom 始终经专属分派，Constrained 保留整区域读取检查。
    /// 需要接管普通具体读时另启用 handles_concrete_reads。
    /// 默认仍由 Memory 先检查具体区域重叠，必要时请求地址拆分。
    fn constrains_symbolic_reads(&self) -> bool {
        false
    }

    /// 回调维护 Concrete／Constrained 初值和更新时，普通具体读也经过同一份内存状态。
    fn handles_concrete_reads(&self) -> bool {
        false
    }

    /// 读回调返回已知数据或为本次读取分配的符号。布尔值表示是否向 solver 追加了**读地址约束**
    /// （例如数组内存模型的判死区域 NOT 链）：为真时 `read_symbolic` 会在
    /// 回调返回后立即检查可满足性，约束与路径上更早的断言矛盾（例如模型侧
    /// PMA/PMP 分支已把地址钉进判死区域）时直接以 BadRead 判死路径，而不是
    /// 把 Unsat 留到路径终值查询。
    #[allow(clippy::too_many_arguments)]
    fn symbolic_read(
        &self,
        regions: &[Region<B>],
        solver: &mut Solver<B>,
        read_kind: &Val<B>,
        address: &Val<B>,
        bytes: u32,
        tag: &Option<Val<B>>,
        opts: &ReadOpts,
    ) -> (Val<B>, bool);
    /// 符号写回调。返回值语义与 `symbolic_read` 对称：为真表示追加了写地址
    /// 约束，`write_symbolic` 随后立即做可满足性检查，矛盾时以 BadWrite 判死。
    #[allow(clippy::too_many_arguments)]
    fn symbolic_write(
        &mut self,
        regions: &[Region<B>],
        solver: &mut Solver<B>,
        value: Sym,
        write_kind: &Val<B>,
        address: &Val<B>,
        data: &Val<B>,
        bytes: u32,
        tag: &Option<Val<B>>,
        opts: &WriteOpts,
    ) -> bool;
    fn symbolic_write_tag(
        &mut self,
        regions: &[Region<B>],
        solver: &mut Solver<B>,
        value: Sym,
        write_kind: &Val<B>,
        address: &Val<B>,
        tag: &Val<B>,
    );
}

/// `clone_box` 及其使用的 Clone 须隔离帧私有的宿主侧可变字段。
/// 路径无关的线程安全统计可以在克隆之间共享。
pub trait MemoryCallbacksClone<B> {
    fn clone_box(&self) -> Box<dyn MemoryCallbacks<B>>;
}

impl<B, T> MemoryCallbacksClone<B> for T
where
    T: 'static + MemoryCallbacks<B> + Clone,
{
    fn clone_box(&self) -> Box<dyn MemoryCallbacks<B>> {
        Box::new(self.clone())
    }
}

impl<B> Clone for Box<dyn MemoryCallbacks<B>> {
    fn clone(&self) -> Box<dyn MemoryCallbacks<B>> {
        self.clone_box()
    }
}

fn make_bv_bit_pair<B>(left: Val<B>, right: Val<B>) -> Val<B> {
    let mut fields = HashMap::default();
    fields.insert(ir::BV_BIT_LEFT, left);
    fields.insert(ir::BV_BIT_RIGHT, right);
    Val::Struct(fields)
}

#[derive(Clone, Debug, Default)]
pub struct Memory<B> {
    regions: Vec<Region<B>>,
    client_info: Option<Box<dyn MemoryCallbacks<B>>>,
}

static DEFAULT_REGION_NAME: &str = "default";

enum Overlap {
    Unique(u64),
    NoOverlap,
}

impl<B> Memory<B> {
    /// 判定帧复制时能否共享内存容器。受约束区域的生成器按纯读取处理。
    pub fn is_pure_reader(&self) -> bool {
        self.client_info.as_ref().map_or(true, |client| client.is_pure_reader())
            && self.regions.iter().all(|region| match region {
                Region::Custom(_, reader) => reader.is_pure_reader(),
                _ => true,
            })
    }
}

impl<B: Clone> Memory<B> {
    /// 冻结、恢复、直接克隆与新调用必须使用同一内存隔离策略。
    pub(crate) fn fork_for_frame(memory: &Arc<Self>) -> Arc<Self> {
        if memory.is_pure_reader() {
            Arc::clone(memory)
        } else {
            Arc::new((**memory).clone())
        }
    }
}

mod sequential;
pub use sequential::{install_seq_memory, SeqMemory};

impl<B: BV> Memory<B> {
    pub fn new() -> Self {
        Memory { regions: Vec::new(), client_info: None }
    }

    pub(crate) fn ram_version(&self) -> Option<Sym> {
        self.client_info.as_ref().and_then(|client| client.ram_version())
    }

    pub(crate) fn has_mergeable_ram_writes(&self) -> bool {
        self.client_info.is_none() || self.ram_version().is_some()
    }

    pub(crate) fn set_ram_version(&mut self, version: Sym) {
        self.client_info.as_mut().expect("RAM 版本必须有内存回调").set_ram_version(version);
    }

    /// 已声明可回滚的回调才可推演写。没有回调的内存只发布带守卫的写事件。
    pub(crate) fn speculative_ram_write_rejection(
        &self,
        address: &Val<B>,
        data: Option<&Val<B>>,
        tag: Option<&Val<B>>,
        solver: &mut Solver<B>,
    ) -> Result<Option<HostMemoryReason>, ExecError> {
        let bytes = data.map(|data| data_bytes(data, solver)).transpose()?.unwrap_or(0);
        if !self.has_mergeable_ram_writes() && (bytes != 0 || tag.is_some()) {
            return Ok(Some(HostMemoryReason::MissingRamVersion));
        }
        if data.is_none() || (bytes == 0 && tag.is_none()) {
            return Ok(None);
        }
        // 零字节的带标签数据写仍按起点向设备分派。
        let bytes = bytes.max(1);
        // 在设备分派前确认访问范围不触及任意宿主写回调。
        let opaque = self.regions.iter().filter_map(|region| match region {
            Region::Custom(range, _) => Some(range),
            _ => None,
        });
        if opaque.clone().next().is_none() {
            return Ok(None);
        }
        let loc = SourceLoc::unknown();
        let overlaps = match address {
            Val::Bits(address) if address.len() >= 64 => {
                opaque.into_iter().any(|range| access_overlaps(range, address.lower_u64(), bytes))
            }
            _ => {
                let address = replace_mixed_bits(address.clone(), solver, loc)?;
                let address = crate::primop_util::smt_value(&address, loc)?;
                let disjoint = smt_disjoint_ranges(opaque, &address, bytes, solver).unwrap();
                match solver.structural_bool(&disjoint) {
                    Some(disjoint) => !disjoint,
                    None => {
                        let overlaps = crate::smt::smtlib::Exp::Not(Box::new(disjoint));
                        match solver.check_candidate_sat_with(&overlaps, loc) {
                            Some(SmtResult::Unsat) => false,
                            None | Some(SmtResult::Sat | SmtResult::Unproven(_)) => true,
                            Some(SmtResult::Error(error)) => return Err(ExecError::Smt(error)),
                        }
                    }
                }
            }
        };
        Ok(overlaps.then_some(HostMemoryReason::OpaqueRangeOverlap))
    }

    pub fn regions(&self) -> &[Region<B>] {
        &self.regions
    }

    pub fn region_name_at(&self, addr: Address) -> &'static str {
        for region in &self.regions {
            if region.region_range().contains(&addr) {
                return region.region_name();
            }
        }
        DEFAULT_REGION_NAME
    }

    pub fn log(&self) {
        for region in &self.regions {
            match region {
                Region::Constrained(range, _) => {
                    log!(log::MEMORY, &format!("Memory range: [0x{:x}, 0x{:x}) constrained", range.start, range.end))
                }
                Region::Symbolic(range) => {
                    log!(log::MEMORY, &format!("Memory range: [0x{:x}, 0x{:x}) symbolic", range.start, range.end))
                }
                Region::SymbolicCode(range) => {
                    log!(log::MEMORY, &format!("Memory range: [0x{:x}, 0x{:x}) symbolic code", range.start, range.end))
                }
                Region::Concrete(range, _) => {
                    log!(log::MEMORY, &format!("Memory range: [0x{:x}, 0x{:x}) concrete", range.start, range.end))
                }
                Region::Excluded(range) => {
                    log!(log::MEMORY, &format!("Memory range: [0x{:x}, 0x{:x}) excluded", range.start, range.end))
                }
                Region::Custom(range, contents) => log!(
                    log::MEMORY,
                    &format!(
                        "Memory range: [0x{:x}, 0x{:x}) custom {}",
                        range.start,
                        range.end,
                        contents.region_name()
                    )
                ),
            }
        }
    }

    pub fn in_custom_region(&self, addr: Address) -> Option<&dyn CustomRegion<B>> {
        for region in &self.regions {
            match region {
                Region::Custom(range, mem) if range.contains(&addr) => return Some(mem.as_ref()),
                _ => (),
            }
        }
        None
    }

    pub fn add_region(&mut self, region: Region<B>) {
        self.regions.push(region)
    }

    pub fn add_symbolic_region(&mut self, range: Range<Address>) {
        self.regions.push(Region::Symbolic(range))
    }

    pub fn add_symbolic_code_region(&mut self, range: Range<Address>) {
        self.regions.push(Region::SymbolicCode(range))
    }

    pub fn add_concrete_region(&mut self, range: Range<Address>, contents: HashMap<Address, u8>) {
        self.regions.push(Region::Concrete(range, Arc::new(contents)))
    }

    pub fn add_excluded_region(&mut self, range: Range<Address>) {
        self.regions.push(Region::Excluded(range))
    }

    pub fn add_zero_region(&mut self, range: Range<Address>) {
        self.add_concrete_region(range, HashMap::new())
    }

    pub fn set_client_info(&mut self, info: Box<dyn MemoryCallbacks<B>>) {
        self.client_info = Some(info);
    }

    pub fn write_byte(&mut self, address: Address, byte: u8) {
        for region in &mut self.regions {
            match region {
                Region::Concrete(range, contents) if range.contains(&address) => {
                    Arc::make_mut(contents).insert(address, byte);
                    return;
                }
                _ => (),
            }
        }
        self.add_concrete_region(address..address, vec![(address, byte)].into_iter().collect())
    }

    fn read_initial_byte(&self, address: Address) -> Result<u8, ExecError> {
        use Region::*;
        for region in &self.regions {
            match region {
                Constrained(range, _) | Symbolic(range) | SymbolicCode(range) if range.contains(&address) => {
                    return Err(ExecError::BadRead("Symbolic initial byte"))
                }
                Concrete(range, contents) if range.contains(&address) => {
                    return Ok(contents.get(&address).copied().unwrap_or(0))
                }
                Excluded(range) if range.contains(&address) => return Err(ExecError::BadRead("Excluded initial byte")),
                Custom(range, contents) if range.contains(&address) => {
                    return contents
                        .initial_value(address, 1)
                        .map(B::lower_u8)
                        .ok_or(ExecError::BadRead("Read of initial byte from custom region failed"))
                }
                _ => (),
            }
        }
        Err(ExecError::BadRead("Symbolic initial byte (no region)"))
    }

    pub fn read_initial(&self, address: Address, bytes: u32) -> Result<Val<B>, ExecError> {
        let mut byte_vec: Vec<u8> = Vec::with_capacity(bytes as usize);
        for i in address..(address + u64::from(bytes)) {
            byte_vec.push(self.read_initial_byte(i)?)
        }

        reverse_endianness(&mut byte_vec);

        if byte_vec.len() <= 8 {
            Ok(Val::Bits(B::from_bytes(&byte_vec)))
        } else {
            Err(ExecError::BadRead("Initial read greater than 8 bytes"))
        }
    }

    // 按调用方选择的区域检查重叠；回调只能接管普通内存，专属区域仍须具体分派。
    fn check_concrete_overlap(
        &self,
        address: Sym,
        bytes: u32,
        error: ExecError,
        include_region: impl Fn(&Region<B>) -> bool,
        solver: &mut Solver<B>,
    ) -> Result<Overlap, ExecError> {
        use Exp::*;
        use SmtResult::*;

        let mut region_constraints = Vec::new();

        let addr_size = solver.length(address).unwrap_or_else(|| panic!("address is not a bitvector"));
        let cmp_size = 64;
        // 与具体地址的 lower_u64() 一致，区域始终在 u64 地址空间中分派。
        let addr_exp = if addr_size > cmp_size {
            Extract(63, 0, Box::new(Var(address)))
        } else if addr_size < cmp_size {
            ZeroExtend(cmp_size - addr_size, Box::new(Var(address)))
        } else {
            Var(address)
        };

        let mut unmatched = Bool(true);
        for region in &self.regions {
            if matches!(region, Region::Excluded(_)) {
                continue;
            }
            let Range { start, end } = region.region_range();
            let in_region = And(
                Box::new(Bvule(Box::new(bits64(*start, cmp_size)), Box::new(addr_exp.clone()))),
                Box::new(Bvult(Box::new(addr_exp.clone()), Box::new(bits64(*end, cmp_size)))),
            );
            if include_region(region) {
                region_constraints.push(And(Box::new(unmatched.clone()), Box::new(in_region.clone())));
            }
            // 所有前序区域都参与遮蔽，不能只累计需要专属分派的区域。
            unmatched = And(Box::new(unmatched), Box::new(Not(Box::new(in_region))));
        }

        // 自约束回调负责排除区域时不请求拆分；其余调用方检查全部实际访问字节。
        if self.regions.iter().any(|region| matches!(region, Region::Excluded(_)) && include_region(region)) {
            let allowed = smt_excluded_constraint(&self.regions, &Var(address), bytes, solver)
                .expect("已选中的排除区域必须生成约束");
            // 无合法候选时无需拆分地址，交给符号读写追加排除约束并返回访问错误。
            match solver.structural_bool(&allowed) {
                Some(true) => (),
                Some(false) if self.client_info.is_none() => return Ok(Overlap::NoOverlap),
                _ => {
                    if self.client_info.is_none() && solver.check_sat_with(&allowed, SourceLoc::unknown()).is_unsat()? {
                        return Ok(Overlap::NoOverlap);
                    }
                    region_constraints.push(Not(Box::new(allowed)));
                }
            }
        }

        if let Some(r) = region_constraints.pop() {
            let constraint = region_constraints.drain(..).fold(r, |r1, r2| Or(Box::new(r1), Box::new(r2)));
            match solver.check_sat_with(&constraint, SourceLoc::unknown()) {
                Sat => {
                    let sat_address = {
                        let mut model = Model::new(solver);
                        model.set_complete_model(true);
                        let ModelVal::Exp(Bits64(sat_address)) = model.get_exp(&addr_exp)? else {
                            panic!("64 位地址投影的模型值必须是 Bits64");
                        };
                        sat_address.lower_u64()
                    };
                    // Check if the satisifiable address in the
                    // concrete region is actually unique, in which
                    // case the caller could choose to treat it as a
                    // concrete value.
                    let uniqueness_constraint = Neq(Box::new(addr_exp), Box::new(bits64(sat_address, cmp_size)));
                    match solver.check_sat_with(&uniqueness_constraint, SourceLoc::unknown()) {
                        Unsat => Ok(Overlap::Unique(sat_address)),
                        Unproven(error) => Err(ExecError::Unproven(error)),
                        Error(error) => Err(ExecError::Smt(error)),
                        Sat => {
                            log!(log::MEMORY, &format!("Overlapping satisfiable address: {:x}", sat_address));
                            probe::taint_info(log::MEMORY, address, None, solver);
                            Err(error)
                        }
                    }
                }
                Unproven(error) => Err(ExecError::Unproven(error)),
                Error(error) => Err(ExecError::Smt(error)),
                Unsat => Ok(Overlap::NoOverlap),
            }
        } else {
            // There are no concrete regions
            Ok(Overlap::NoOverlap)
        }
    }

    /// 按地址分派读取。无标签的数据读取在字节数为零时直接返回空位向量。
    /// 字节数必须是具体值，否则返回 `SymbolicLength`。
    ///
    /// # Panics
    ///
    /// Panics if the number of bytes to read is concrete but does not fit
    /// in a u32, which should never be the case.
    pub fn read(
        &self,
        read_kind: Val<B>,
        address: Val<B>,
        bytes: Val<B>,
        solver: &mut Solver<B>,
        tag: bool,
        opts: ReadOpts,
    ) -> Result<Val<B>, ExecError> {
        log!(log::MEMORY, &format!("Read: {:?} {:?} {:?} {:?}", read_kind, address, bytes, tag));
        let address = replace_mixed_bits(address, solver, SourceLoc::unknown())?;

        if let Val::I128(bytes) = bytes.widen_int() {
            let bytes = u32::try_from(bytes).expect("Bytes did not fit in u32 in memory read");

            match address {
                Val::Bits(_) | Val::Symbolic(_) if bytes == 0 && !tag && !opts.is_ifetch => {
                    Ok(Val::Bits(B::zero_width()))
                }
                Val::Bits(concrete_addr) => {
                    // 判死区域参与具体地址分派：访问与判死区域重叠直接
                    // BadRead 判死该路径，不查内容、不发事件。
                    if excluded_concrete_hit(&self.regions, concrete_addr.lower_u64(), bytes) {
                        return Err(ExecError::BadRead("excluded memory region"));
                    }
                    for region in &self.regions {
                        match region {
                            Region::Constrained(range, generator) if range.contains(&concrete_addr.lower_u64()) => {
                                if !opts.is_ifetch
                                    && self.client_info.as_ref().is_some_and(|client| client.handles_concrete_reads())
                                {
                                    if concrete_addr.lower_u64() != range.start
                                        || u64::from(bytes) != range.end - range.start
                                    {
                                        return Err(ExecError::BadRead(
                                            "Constrained read address is not within bounds",
                                        ));
                                    }
                                    return self.read_symbolic(
                                        read_kind,
                                        address,
                                        bytes,
                                        solver,
                                        tag,
                                        opts,
                                        region.region_name(),
                                    );
                                }
                                return read_constrained(
                                    range,
                                    generator.as_ref(),
                                    read_kind,
                                    concrete_addr.lower_u64(),
                                    address,
                                    bytes,
                                    solver,
                                    tag,
                                    opts,
                                    region.region_name(),
                                );
                            }

                            Region::Symbolic(range) if range.contains(&concrete_addr.lower_u64()) => {
                                return self.read_symbolic(
                                    read_kind,
                                    address,
                                    bytes,
                                    solver,
                                    tag,
                                    opts,
                                    region.region_name(),
                                )
                            }

                            Region::SymbolicCode(range) if range.contains(&concrete_addr.lower_u64()) => {
                                return self.read_symbolic(
                                    read_kind,
                                    address,
                                    bytes,
                                    solver,
                                    tag,
                                    opts,
                                    region.region_name(),
                                )
                            }

                            Region::Concrete(range, contents) if range.contains(&concrete_addr.lower_u64()) => {
                                if !opts.is_ifetch
                                    && self.client_info.as_ref().is_some_and(|client| client.handles_concrete_reads())
                                {
                                    return self.read_symbolic(
                                        read_kind,
                                        address,
                                        bytes,
                                        solver,
                                        tag,
                                        opts,
                                        region.region_name(),
                                    );
                                }
                                return read_concrete(
                                    contents,
                                    read_kind,
                                    concrete_addr.lower_u64(),
                                    address,
                                    bytes,
                                    solver,
                                    tag,
                                    opts,
                                    region.region_name(),
                                );
                            }

                            Region::Custom(range, contents) if range.contains(&concrete_addr.lower_u64()) => {
                                return contents.read(read_kind, concrete_addr.lower_u64(), bytes, solver, tag)
                            }

                            _ => continue,
                        }
                    }

                    if opts.is_ifetch {
                        Err(ExecError::BadRead("Attempted to fetch instruction from default memory"))
                    } else {
                        self.read_symbolic(read_kind, address, bytes, solver, tag, opts, DEFAULT_REGION_NAME)
                    }
                }

                Val::Symbolic(symbolic_addr) => {
                    // 自约束回调接管普通读；设备独立分派，Constrained 保留整区域读取合同。
                    let callback_reads = !opts.is_ifetch
                        && self.client_info.as_ref().is_some_and(|client| client.constrains_symbolic_reads());
                    // 低 64 位投影只用于区域分派，符号读事件保留完整的原始地址。
                    match self.check_concrete_overlap(
                        symbolic_addr,
                        bytes,
                        ExecError::SymbolicLength(
                            if tag { "read_memt_address" } else { "read_mem_address" },
                            SourceLoc::unknown(),
                        ),
                        |region| {
                            if callback_reads {
                                matches!(region, Region::Custom(..))
                                    || matches!(region, Region::Constrained(..))
                                        && !self.client_info.as_ref().unwrap().handles_concrete_reads()
                            } else {
                                !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_))
                            }
                        },
                        solver,
                    )? {
                        Overlap::Unique(concrete_addr) => {
                            if excluded_concrete_hit(&self.regions, concrete_addr, bytes) {
                                return Err(ExecError::BadRead("excluded memory region"));
                            }
                            for region in &self.regions {
                                match region {
                                    Region::Constrained(range, generator) if range.contains(&concrete_addr) => {
                                        if !opts.is_ifetch
                                            && self
                                                .client_info
                                                .as_ref()
                                                .is_some_and(|client| client.handles_concrete_reads())
                                        {
                                            if concrete_addr != range.start
                                                || u64::from(bytes) != range.end - range.start
                                            {
                                                return Err(ExecError::BadRead(
                                                    "Constrained read address is not within bounds",
                                                ));
                                            }
                                            return self.read_symbolic(
                                                read_kind,
                                                address,
                                                bytes,
                                                solver,
                                                tag,
                                                opts,
                                                region.region_name(),
                                            );
                                        }
                                        return read_constrained(
                                            range,
                                            generator.as_ref(),
                                            read_kind,
                                            concrete_addr,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        );
                                    }
                                    Region::Symbolic(range) | Region::SymbolicCode(range)
                                        if range.contains(&concrete_addr) =>
                                    {
                                        return self.read_symbolic(
                                            read_kind,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        )
                                    }
                                    Region::Concrete(range, contents) if range.contains(&concrete_addr) => {
                                        if callback_reads
                                            && self
                                                .client_info
                                                .as_ref()
                                                .is_some_and(|client| client.handles_concrete_reads())
                                        {
                                            return self.read_symbolic(
                                                read_kind,
                                                address,
                                                bytes,
                                                solver,
                                                tag,
                                                opts,
                                                region.region_name(),
                                            );
                                        }
                                        return read_concrete(
                                            contents,
                                            read_kind,
                                            concrete_addr,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        );
                                    }
                                    Region::Custom(range, contents) if range.contains(&concrete_addr) => {
                                        return contents.read(read_kind, concrete_addr, bytes, solver, tag)
                                    }
                                    _ => continue,
                                }
                            }
                            panic!("唯一重叠地址必须属于已定义区域");
                        }
                        Overlap::NoOverlap => {}
                    }
                    let info = SourceLoc::unknown();
                    let width = solver.length(symbolic_addr).expect("读地址必须是位向量");
                    let cmp_width = 64;
                    let addr_exp = if width > cmp_width {
                        Exp::Extract(63, 0, Box::new(Exp::Var(symbolic_addr)))
                    } else if width < cmp_width {
                        Exp::ZeroExtend(cmp_width - width, Box::new(Exp::Var(symbolic_addr)))
                    } else {
                        Exp::Var(symbolic_addr)
                    };
                    let mut unmatched = Exp::Bool(true);
                    for region in &self.regions {
                        if matches!(region, Region::Excluded(_)) {
                            continue;
                        }
                        let range = region.region_range();
                        let in_region = Exp::And(
                            Box::new(Exp::Bvule(Box::new(bits64(range.start, cmp_width)), Box::new(addr_exp.clone()))),
                            Box::new(Exp::Bvult(Box::new(addr_exp.clone()), Box::new(bits64(range.end, cmp_width)))),
                        );
                        // 沿用具体地址的区域优先级，证明所有候选都由同一区域处理。
                        let selected = Exp::And(Box::new(unmatched.clone()), Box::new(in_region.clone()));
                        let array_constrained = matches!(region, Region::Constrained(..))
                            && callback_reads
                            && self.client_info.as_ref().unwrap().handles_concrete_reads();
                        if array_constrained {
                            let valid = Exp::And(
                                Box::new(Exp::Bool(u64::from(bytes) == range.end - range.start)),
                                Box::new(Exp::Eq(Box::new(addr_exp.clone()), Box::new(bits64(range.start, 64)))),
                            );
                            let invalid = Exp::And(Box::new(selected.clone()), Box::new(Exp::Not(Box::new(valid))));
                            if solver.check_sat_with(&invalid, info).is_sat()? {
                                if solver.check_sat_with(&Exp::Not(Box::new(invalid)), info).is_unsat()? {
                                    return Err(ExecError::BadRead("Constrained read address is not within bounds"));
                                }
                                return Err(ExecError::SymbolicLength(
                                    if tag { "read_memt_address" } else { "read_mem_address" },
                                    info,
                                ));
                            }
                        }
                        if (array_constrained
                            || matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_))
                            || matches!(region, Region::Concrete(..))
                                && !opts.is_ifetch
                                && self.client_info.as_ref().is_some_and(|client| client.handles_concrete_reads()))
                            && solver.check_sat_with(&Exp::Not(Box::new(selected)), info).is_unsat()?
                        {
                            return self.read_symbolic(
                                read_kind,
                                address,
                                bytes,
                                solver,
                                tag,
                                opts,
                                region.region_name(),
                            );
                        }
                        unmatched = Exp::And(Box::new(unmatched), Box::new(Exp::Not(Box::new(in_region))));
                    }
                    if !opts.is_ifetch
                        && self.client_info.as_ref().is_some_and(|client| client.constrains_symbolic_reads())
                    {
                        // 普通读的地址与内容由自约束回调处理，具体区域不能截获符号写后读。
                        return self.read_symbolic(read_kind, address, bytes, solver, tag, opts, DEFAULT_REGION_NAME);
                    }
                    // 跨区域候选复用地址拆分重试；唯一低位投影用于区域分派。
                    // 取指仍须经过区域检查，不能把合法代码区当成默认内存。
                    match self.check_concrete_overlap(
                        symbolic_addr,
                        bytes,
                        ExecError::SymbolicLength(if tag { "read_memt_address" } else { "read_mem_address" }, info),
                        |_| true,
                        solver,
                    )? {
                        Overlap::Unique(concrete_addr) => {
                            if excluded_concrete_hit(&self.regions, concrete_addr, bytes) {
                                return Err(ExecError::BadRead("excluded memory region"));
                            }
                            for region in &self.regions {
                                match region {
                                    Region::Constrained(range, generator) if range.contains(&concrete_addr) => {
                                        return read_constrained(
                                            range,
                                            generator.as_ref(),
                                            read_kind,
                                            concrete_addr,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        )
                                    }
                                    Region::Symbolic(range) | Region::SymbolicCode(range)
                                        if range.contains(&concrete_addr) =>
                                    {
                                        return self.read_symbolic(
                                            read_kind,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        )
                                    }
                                    Region::Concrete(range, contents) if range.contains(&concrete_addr) => {
                                        return read_concrete(
                                            contents,
                                            read_kind,
                                            concrete_addr,
                                            address,
                                            bytes,
                                            solver,
                                            tag,
                                            opts,
                                            region.region_name(),
                                        )
                                    }
                                    Region::Custom(range, contents) if range.contains(&concrete_addr) => {
                                        return contents.read(read_kind, concrete_addr, bytes, solver, tag)
                                    }
                                    _ => continue,
                                }
                            }
                            panic!("唯一重叠地址必须属于已定义区域");
                        }
                        Overlap::NoOverlap if opts.is_ifetch => {
                            Err(ExecError::BadRead("Attempted to fetch instruction from default memory"))
                        }
                        Overlap::NoOverlap => {
                            self.read_symbolic(read_kind, address, bytes, solver, tag, opts, DEFAULT_REGION_NAME)
                        }
                    }
                }

                _ => Err(ExecError::Type("Non bitvector address in read".to_string(), SourceLoc::unknown())),
            }
        } else {
            Err(ExecError::SymbolicLength("read_symbolic", SourceLoc::unknown()))
        }
    }

    pub fn write(
        &mut self,
        write_kind: Val<B>,
        address: Val<B>,
        data: Val<B>,
        solver: &mut Solver<B>,
        tag: Option<Val<B>>,
        opts: WriteOpts,
    ) -> Result<Val<B>, ExecError> {
        self.write_request(write_kind, address, Some(data), solver, tag, opts)
    }

    /// 有数据操作数的请求按地址向设备分派。纯标签写直接交给标签回调。
    pub(crate) fn write_request(
        &mut self,
        write_kind: Val<B>,
        address: Val<B>,
        data: Option<Val<B>>,
        solver: &mut Solver<B>,
        tag: Option<Val<B>>,
        opts: WriteOpts,
    ) -> Result<Val<B>, ExecError> {
        log!(log::MEMORY, &format!("Write: {:?} {:?} {:?} {:?}", write_kind, address, data, tag));
        let address = replace_mixed_bits(address, solver, SourceLoc::unknown())?;
        let Some(data) = data else {
            assert!(tag.is_some(), "纯标签写必须提供标签");
            if !matches!(address, Val::Bits(_) | Val::Symbolic(_)) {
                return Err(ExecError::Type("Non bitvector address in write".to_string(), SourceLoc::unknown()));
            }
            return self.write_symbolic(write_kind, address, None, 0, solver, tag, opts, DEFAULT_REGION_NAME);
        };
        let bytes = data_bytes(&data, solver)?;

        match address {
            // 无字节可写时直接返回 Sail 的成功值，不记录访存事件。
            Val::Bits(_) | Val::Symbolic(_) if bytes == 0 && tag.is_none() => Ok(Val::Bool(true)),
            Val::Bits(concrete_addr) => {
                // 判死区域参与具体地址分派：访问与判死区域重叠直接
                // BadWrite 判死该路径，不写数组、不发事件。
                if excluded_concrete_hit(&self.regions, concrete_addr.lower_u64(), bytes) {
                    return Err(ExecError::BadWrite("excluded memory region"));
                }
                for region in self.regions.iter_mut() {
                    match region {
                        Region::Custom(range, contents) if range.contains(&concrete_addr.lower_u64()) => {
                            return contents.write(write_kind, concrete_addr.lower_u64(), data, solver, tag)
                        }

                        Region::Excluded(_) => continue,
                        _ if region.region_range().contains(&concrete_addr.lower_u64()) => break,
                        _ => continue,
                    }
                }

                self.write_symbolic(write_kind, address, Some(data), bytes, solver, tag, opts, DEFAULT_REGION_NAME)
            }

            Val::Symbolic(symbolic_addr) => {
                let callback_writes =
                    self.client_info.as_ref().is_some_and(|client| client.constrains_symbolic_writes());
                match self.check_concrete_overlap(
                    symbolic_addr,
                    bytes,
                    ExecError::SymbolicLength(
                        if tag.is_some() { "write_memt_address" } else { "write_mem_address" },
                        SourceLoc::unknown(),
                    ),
                    |region| {
                        if callback_writes {
                            matches!(region, Region::Custom(..))
                        } else {
                            !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_))
                        }
                    },
                    solver,
                )? {
                    Overlap::Unique(concrete_addr) => {
                        if excluded_concrete_hit(&self.regions, concrete_addr, bytes) {
                            return Err(ExecError::BadWrite("excluded memory region"));
                        }
                        for region in self.regions.iter_mut() {
                            match region {
                                Region::Custom(range, contents) if range.contains(&concrete_addr) => {
                                    return contents.write(write_kind, concrete_addr, data, solver, tag)
                                }
                                Region::Excluded(_) => continue,
                                _ if region.region_range().contains(&concrete_addr) => break,
                                _ => continue,
                            }
                        }
                        // 低 64 位投影只用于区域分派，写事件必须保留完整符号地址。
                    }
                    Overlap::NoOverlap => {}
                }
                self.write_symbolic(write_kind, address, Some(data), bytes, solver, tag, opts, DEFAULT_REGION_NAME)
            }

            _ => Err(ExecError::Type("Non bitvector address in write".to_string(), SourceLoc::unknown())),
        }
    }

    pub fn write_tag(
        &mut self,
        write_kind: Val<B>,
        address: Val<B>,
        tag: Val<B>,
        solver: &mut Solver<B>,
    ) -> Result<Val<B>, ExecError> {
        self.write_request(write_kind, address, None, solver, Some(tag), WriteOpts::default())
    }

    /// The simplest read is to symbolically read a memory location. In
    /// that case we just return a fresh SMT bitvector of the appropriate
    /// size, and add a ReadMem event to the trace. For this we need the
    /// number of bytes to be non-symbolic.
    fn read_symbolic(
        &self,
        read_kind: Val<B>,
        address: Val<B>,
        bytes: u32,
        solver: &mut Solver<B>,
        tag: bool,
        opts: ReadOpts,
        region: &'static str,
    ) -> Result<Val<B>, ExecError> {
        let tag_value = if tag { Some(solver.declare_bitvector(1, SourceLoc::unknown())) } else { None };
        let tag_ir_value = tag_value.map(Val::Symbolic);
        let (value, constrained) = if let Some(c) = &self.client_info {
            c.symbolic_read(&self.regions, solver, &read_kind, &address, bytes, &tag_ir_value, &opts)
        } else {
            let value = Val::Symbolic(solver.declare_bitvector(8 * bytes, SourceLoc::unknown()));
            let constrained = self.regions.iter().any(|region| matches!(region, Region::Excluded(_)));
            if constrained {
                let addr_exp = crate::primop_util::smt_value(&address, SourceLoc::unknown())?;
                let not_overlap = smt_excluded_constraint(&self.regions, &addr_exp, bytes, solver)
                    .expect("存在排除区域时必须生成排除约束");
                solver.add(Def::Assert(not_overlap));
            }
            (value, constrained)
        };
        // 回调追加了读地址约束（例如判死区域的 NOT 链）时立即检查可
        // 满足性。真实访存路径在读之前已先经模型侧 PMA/PMP 检查，其
        // range_subset 分支可能已把地址断言进判死区域内的 PMA 区间；不在此处
        // 判死的话路径会跑完整条指令、烧掉一次终值模型查询后才在 collector 被
        // 丢弃。
        if constrained && solver.check_sat(SourceLoc::unknown()).is_unsat()? {
            return Err(ExecError::BadRead("symbolic address falls in excluded memory region"));
        }
        solver.add_memory_read_event(Event::ReadMem {
            value: value.clone(),
            read_kind,
            address,
            bytes,
            tag_value: tag_ir_value.clone(),
            opts,
            region,
        });

        log!(log::MEMORY, &format!("Read: {:?} {:?}", value, tag_value));

        let return_value = match tag_ir_value {
            Some(v) => make_bv_bit_pair(value, v),
            None => value,
        };
        Ok(return_value)
    }

    /// `write_symbolic` just adds a WriteMem event to the trace,
    /// returning a symbolic boolean (the semantics of which is controlled
    /// by a memory model if required, but can be ignored in others).
    fn write_symbolic(
        &mut self,
        write_kind: Val<B>,
        address: Val<B>,
        data: Option<Val<B>>,
        bytes: u32,
        solver: &mut Solver<B>,
        tag: Option<Val<B>>,
        opts: WriteOpts,
        region: &'static str,
    ) -> Result<Val<B>, ExecError> {
        use crate::smt::smtlib::*;

        let info = SourceLoc::unknown();
        let mut constrained = false;
        let exclusion = if bytes == 0 || !self.regions.iter().any(|region| matches!(region, Region::Excluded(_))) {
            None
        } else if let Some(c) = &self.client_info {
            c.symbolic_write_exclusion(&self.regions, &address, bytes, solver)
        } else {
            let addr_exp = crate::primop_util::smt_value(&address, SourceLoc::unknown())?;
            smt_excluded_constraint(&self.regions, &addr_exp, bytes, solver)
        };
        if let Some(allowed) = exclusion {
            match solver.structural_bool(&allowed) {
                Some(false) => return Err(ExecError::BadWrite("symbolic address falls in excluded memory region")),
                Some(true) => (),
                None => {
                    solver.add(Def::Assert(allowed));
                    constrained = true;
                }
            }
        }

        let value = solver.fresh();
        solver.add(Def::DeclareConst(value, Ty::Bool));
        if let Some(c) = &mut self.client_info {
            match &data {
                None => {
                    c.symbolic_write_tag(&self.regions, solver, value, &write_kind, &address, tag.as_ref().unwrap())
                }
                Some(data) => {
                    constrained |=
                        c.symbolic_write(&self.regions, solver, value, &write_kind, &address, data, bytes, &tag, &opts);
                }
            }
        }
        // 与读侧对称——回调追加了写地址约束（例如判死区域的 NOT 链）
        // 时立即判死矛盾路径（见 `read_symbolic` 对可满足性的检查）。
        if constrained && solver.check_sat(info).is_unsat()? {
            return Err(ExecError::BadWrite("symbolic address falls in excluded memory region"));
        }
        let data = data.unwrap_or_else(|| Val::Bits(B::zero_width()));
        solver.add_event(Event::WriteMem { value, write_kind, address, data, bytes, tag_value: tag, opts, region });

        Ok(Val::Symbolic(value))
    }

    pub fn smt_address_constraint(
        &self,
        address: &Exp<Sym>,
        bytes: u32,
        kind: SmtKind,
        solver: &mut Solver<B>,
        tag: Option<&Exp<Sym>>,
    ) -> Exp<Sym> {
        smt_address_constraint(&self.regions, address, bytes, kind, solver, tag)
    }

    // Perform a concrete version of the address constraint
    pub fn access_check(&self, address: Address, bytes: u32, kind: SmtKind) -> bool {
        access_check(&self.regions, address, bytes, kind)
    }
}

/// 访问起点已在区域内，或沿模地址空间到区域起点的距离小于访问长度，即触碰区域。
/// 这一判断等价于逐字节检查，且不会为超大访问长度线性枚举。
fn access_overlaps(range: &Range<Address>, address: Address, bytes: u32) -> bool {
    bytes != 0
        && range.start < range.end
        && (range.contains(&address) || range.start.wrapping_sub(address) < u64::from(bytes))
}

/// 具体地址（读或写）是否落在任一判死区域内。
fn excluded_concrete_hit<B: BV>(regions: &[Region<B>], address: Address, bytes: u32) -> bool {
    regions.iter().any(|region| match region {
        Region::Excluded(range) => access_overlaps(range, address, bytes),
        _ => false,
    })
}

/// 写数据的字节长度。位长必须是 8 的倍数，否则返回类型错误。
fn data_bytes<B: BV>(data: &Val<B>, solver: &mut Solver<B>) -> Result<u32, ExecError> {
    let data_length = crate::primop_util::length_bits(data, solver, SourceLoc::unknown())?;
    if data_length % 8 != 0 {
        return Err(ExecError::Type(format!("write_symbolic {:?}", &data_length), SourceLoc::unknown()));
    }
    Ok(data_length / 8)
}

fn ranges_for_access_checks<B: BV>(
    regions: &[Region<B>],
    bytes: u32,
    kind: SmtKind,
) -> impl Iterator<Item = (&Range<Address>, bool)> {
    regions
        .iter()
        .filter(move |r| match kind {
            SmtKind::ReadData => !matches!(r, Region::Excluded(_)),
            SmtKind::ReadInstr => matches!(r, Region::SymbolicCode(_)),
            SmtKind::WriteData => matches!(r, Region::Symbolic(_)),
        })
        .map(|r| (r.region_range(), matches!(r, Region::Symbolic(_))))
        .filter(move |(r, _k)| r.end - r.start >= bytes as u64)
}

pub fn access_check<B: BV>(regions: &[Region<B>], address: Address, bytes: u32, kind: SmtKind) -> bool {
    ranges_for_access_checks(regions, bytes, kind).any(|(r, _k)| r.start <= address && address <= r.end - bytes as u64)
}

pub fn smt_address_constraint<B: BV>(
    regions: &[Region<B>],
    address: &Exp<Sym>,
    bytes: u32,
    kind: SmtKind,
    solver: &mut Solver<B>,
    tag: Option<&Exp<Sym>>,
) -> Exp<Sym> {
    use crate::smt::smtlib::Exp::*;
    let addr_var = match address {
        Var(v) => *v,
        _ => {
            let v = solver.fresh();
            solver.add(Def::DefineConst(v, address.clone()));
            v
        }
    };
    let addr_size = solver.length(addr_var).unwrap_or_else(|| panic!("address is not a bitvector"));
    ranges_for_access_checks(regions, bytes, kind)
        .map(|(r, k)| {
            let in_range = And(
                Box::new(Bvule(Box::new(bits64(r.start, addr_size)), Box::new(Var(addr_var)))),
                // Use an extra bit to prevent wrapping
                Box::new(Bvule(
                    Box::new(Bvadd(
                        Box::new(ZeroExtend(1, Box::new(Var(addr_var)))),
                        Box::new(ZeroExtend(1, Box::new(bits64(bytes as u64, addr_size)))),
                    )),
                    Box::new(ZeroExtend(1, Box::new(bits64(r.end, addr_size)))),
                )),
            );
            // If we're not in a normal Symbolic region tags must be clear
            if let (false, Some(tag)) = (k, tag) {
                And(Box::new(in_range), Box::new(Eq(Box::new(tag.clone()), Box::new(bits64(0, 1)))))
            } else {
                in_range
            }
        })
        .fold(Bool(false), |acc, e| match acc {
            Bool(false) => e,
            _ => Or(Box::new(acc), Box::new(e)),
        })
}

/// 排除每个实际访问的字节，包括按地址位宽相加回绕后的字节。
/// 使用模距离表达逐字节重叠条件，不随 bytes 增长约束规模。
/// 区域仍按低 64 位地址匹配；没有排除区域时不加约束。
pub fn smt_excluded_constraint<B: BV>(
    regions: &[Region<B>],
    address: &Exp<Sym>,
    bytes: u32,
    solver: &mut Solver<B>,
) -> Option<Exp<Sym>> {
    let excluded = regions.iter().filter_map(|region| match region {
        Region::Excluded(range) => Some(range),
        _ => None,
    });
    smt_disjoint_ranges(excluded, address, bytes, solver)
}

fn smt_disjoint_ranges<'a, B: BV>(
    ranges: impl Iterator<Item = &'a Range<Address>>,
    address: &Exp<Sym>,
    bytes: u32,
    solver: &mut Solver<B>,
) -> Option<Exp<Sym>> {
    use crate::smt::smtlib::Exp::*;
    let mut ranges = ranges.peekable();
    ranges.peek()?;
    if bytes == 0 {
        return Some(Bool(true));
    }
    let addr_var = match address {
        Var(v) => *v,
        _ => solver.define_const(address.clone(), SourceLoc::unknown()),
    };
    let addr_size = solver.length(addr_var).expect("排除检查地址必须是位向量");
    assert!(addr_size > 0, "排除检查地址位宽必须为正");
    let cmp_size = addr_size.min(64);
    let addr_exp = if addr_size > 64 { Extract(63, 0, Box::new(Var(addr_var))) } else { Var(addr_var) };
    let region_addr =
        if cmp_size < 64 { ZeroExtend(64 - cmp_size, Box::new(addr_exp.clone())) } else { addr_exp.clone() };
    let domain_end = 1u128 << cmp_size;
    let mut allowed = Bool(true);
    for range in ranges {
        // 窄地址空间无法命中域外区域，跨越域末端的区域只保留域内部分。
        let end = u128::from(range.end).min(domain_end);
        if u128::from(range.start) >= end {
            continue;
        }
        let in_range = And(
            Box::new(Bvule(Box::new(bits64(range.start, 64)), Box::new(region_addr.clone()))),
            Box::new(Bvult(Box::new(region_addr.clone()), Box::new(bits64(u64::try_from(end).unwrap(), 64)))),
        );
        let distance = Bvsub(Box::new(bits64(range.start, cmp_size)), Box::new(addr_exp.clone()));
        let distance = if cmp_size < 64 { ZeroExtend(64 - cmp_size, Box::new(distance)) } else { distance };
        // 起点在区域内，或某个字节回绕后首先触到区域起点。
        let overlap =
            Or(Box::new(in_range), Box::new(Bvult(Box::new(distance), Box::new(bits64(u64::from(bytes), 64)))));
        allowed = And(Box::new(allowed), Box::new(Not(Box::new(overlap))));
    }
    Some(allowed)
}

fn reverse_endianness(bytes: &mut [u8]) {
    if bytes.len() <= 2 {
        bytes.reverse()
    } else {
        let (bytes_upper, bytes_lower) = bytes.split_at_mut(bytes.len() / 2);
        reverse_endianness(bytes_upper);
        reverse_endianness(bytes_lower);
        bytes.rotate_left(bytes.len() / 2)
    }
}

#[allow(clippy::too_many_arguments)]
fn read_constrained<B: BV>(
    range: &Range<Address>,
    generator: &dyn Fn(&mut Solver<B>) -> Sym,
    read_kind: Val<B>,
    address: Address,
    event_address: Val<B>,
    bytes: u32,
    solver: &mut Solver<B>,
    tag: bool,
    opts: ReadOpts,
    region: &'static str,
) -> Result<Val<B>, ExecError> {
    let constrained = generator(solver);
    solver.mark_bitvector(constrained);
    if address == range.start && address + bytes as u64 == range.end {
        solver.add_memory_read_event(Event::ReadMem {
            value: Val::Symbolic(constrained),
            read_kind,
            address: event_address,
            bytes,
            tag_value: None,
            opts,
            region,
        });
        if tag {
            Ok(make_bv_bit_pair(Val::Symbolic(constrained), Val::Bits(B::zeros(1))))
        } else {
            Ok(Val::Symbolic(constrained))
        }
    } else {
        Err(ExecError::BadRead("Constrained read address is not within bounds"))
    }
}

fn read_concrete<B: BV>(
    memory: &HashMap<Address, u8>,
    read_kind: Val<B>,
    address: Address,
    event_address: Val<B>,
    bytes: u32,
    solver: &mut Solver<B>,
    tag: bool,
    opts: ReadOpts,
    region: &'static str,
) -> Result<Val<B>, ExecError> {
    let mut byte_vec: Vec<u8> = Vec::with_capacity(bytes as usize);
    for i in address..(address + u64::from(bytes)) {
        byte_vec.push(*memory.get(&i).unwrap_or(&0))
    }

    reverse_endianness(&mut byte_vec);

    if byte_vec.len() <= 8 {
        log!(log::MEMORY, &format!("Read concrete: {:?}", byte_vec));

        let value = Val::Bits(B::from_bytes(&byte_vec));
        solver.add_memory_read_event(Event::ReadMem {
            value,
            read_kind,
            address: event_address,
            bytes,
            tag_value: None,
            opts,
            region,
        });
        if tag {
            Ok(make_bv_bit_pair(Val::Bits(B::from_bytes(&byte_vec)), Val::Bits(B::zeros(1))))
        } else {
            Ok(Val::Bits(B::from_bytes(&byte_vec)))
        }
    } else {
        // TODO: Handle reads > 64 bits
        Err(ExecError::BadRead("Concrete read more than 8 bytes"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bitvector::b64::B64;
    use crate::error::ExecError;
    use crate::smt::smtlib::{bits64, Def, Exp, Ty};
    use crate::smt::{Config, Context, Solver, Sym};

    #[test]
    fn 纯读内存写入只分离目标具体区域() {
        let mut memory = Memory::<B64>::new();
        memory.add_concrete_region(0x1000..0x2000, HashMap::from([(0x1000, 42)]));
        memory.add_concrete_region(0x2000..0x3000, HashMap::from([(0x2000, 7)]));
        memory.add_zero_region(0x3000..0x4000);
        let parent = Arc::new(memory);
        let mut child = Memory::fork_for_frame(&parent);
        assert!(Arc::ptr_eq(&parent, &child));

        Arc::make_mut(&mut child).write_byte(0x1000, 99);
        assert!(!Arc::ptr_eq(&parent, &child));
        assert_eq!(child.read_initial(0x1000, 1).unwrap(), Val::Bits(B64::new(99, 8)));
        assert_eq!(parent.read_initial(0x1000, 1).unwrap(), Val::Bits(B64::new(42, 8)));
        for index in 0..3 {
            let Region::Concrete(_, parent_bytes) = &parent.regions()[index] else { panic!("预期具体区域") };
            let Region::Concrete(_, child_bytes) = &child.regions()[index] else { panic!("预期具体区域") };
            assert_eq!(Arc::ptr_eq(parent_bytes, child_bytes), index != 0);
        }

        Arc::make_mut(&mut child).write_byte(0x3000, 5);
        assert_eq!(child.read_initial(0x3000, 1).unwrap(), Val::Bits(B64::new(5, 8)));
        assert_eq!(parent.read_initial(0x3000, 1).unwrap(), Val::Bits(B64::new(0, 8)));
        let Region::Concrete(_, parent_bytes) = &parent.regions()[2] else { panic!("预期具体区域") };
        let Region::Concrete(_, child_bytes) = &child.regions()[2] else { panic!("预期具体区域") };
        assert!(!Arc::ptr_eq(parent_bytes, child_bytes));
    }

    #[test]
    fn zero_byte_write_preserves_sequential_ram() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory(&mut memory, 64, &mut solver, false);
        let address = Val::Bits(B64::new(0x1000, 64));
        let data = Val::Bits(B64::new(0xa1, 8));
        memory.write(Val::Unit, address.clone(), data.clone(), &mut solver, None, WriteOpts::default()).unwrap();
        let version = memory.ram_version();
        let symbolic_address = solver.declare_bitvector(64, SourceLoc::unknown());
        let events = solver.trace().to_vec().len();
        for address in [address.clone(), Val::Symbolic(symbolic_address)] {
            let result = memory
                .write(Val::Unit, address, Val::Bits(B64::zero_width()), &mut solver, None, WriteOpts::default())
                .unwrap();
            assert_eq!(result, Val::Bool(true));
        }
        assert_eq!(memory.ram_version(), version);
        assert_eq!(solver.trace().to_vec().len(), events);
        assert_eq!(
            memory.read(Val::Unit, address, Val::I128(1), &mut solver, false, ReadOpts::default()).unwrap(),
            data
        );
    }

    #[test]
    fn zero_byte_read_returns_empty_without_memory_events() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory(&mut memory, 64, &mut solver, false);
        let symbolic_address = solver.declare_bitvector(64, SourceLoc::unknown());
        let events = solver.trace().to_vec().len();
        for address in [Val::Symbolic(symbolic_address), Val::Bits(B64::new(0x1000, 64))] {
            let result =
                memory.read(Val::Unit, address, Val::I128(0), &mut solver, false, ReadOpts::default()).unwrap();
            assert_eq!(result, Val::Bits(B64::zero_width()));
        }
        assert_eq!(solver.trace().to_vec().len(), events);
    }

    #[test]
    #[should_panic(expected = "顺序数组内存不支持带 capability tag 的符号读")]
    fn effects155_sequential_ram_rejects_tagged_read_after_tag_write() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory(&mut memory, 64, &mut solver, false);
        let address = Val::Bits(B64::new(0x1000, 64));
        memory.write_tag(Val::Unit, address.clone(), Val::Bits(B64::new(1, 1)), &mut solver).unwrap();
        memory.read(Val::Unit, address, Val::I128(1), &mut solver, true, ReadOpts::default()).unwrap();
    }

    #[test]
    fn sequential_ram_returns_concrete_bytes_until_a_write_may_overlap() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let context = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&context);
        let mut memory = Memory::new();
        install_seq_memory(&mut memory, 64, &mut solver, false);
        let address = Val::Bits(B64::new(0x8000, 64));
        let read = |memory: &Memory<B64>, solver: &mut Solver<B64>| {
            memory.read(Val::Unit, address.clone(), Val::I128(2), solver, false, ReadOpts::default()).unwrap()
        };
        memory
            .write(Val::Unit, address.clone(), Val::Bits(B64::new(0x1234, 16)), &mut solver, None, WriteOpts::default())
            .unwrap();
        memory
            .write(
                Val::Unit,
                Val::Bits(B64::new(0x8001, 64)),
                Val::Bits(B64::new(0x56, 8)),
                &mut solver,
                None,
                WriteOpts::default(),
            )
            .unwrap();
        assert_eq!(read(&memory, &mut solver), Val::Bits(B64::new(0x5634, 16)));

        let unknown = solver.declare_bitvector(64, SourceLoc::unknown());
        memory
            .write(
                Val::Unit,
                Val::Symbolic(unknown),
                Val::Bits(B64::new(0x78, 8)),
                &mut solver,
                None,
                WriteOpts::default(),
            )
            .unwrap();
        let Val::Symbolic(value) = read(&memory, &mut solver) else { panic!("未定地址可能覆盖已写字节") };
        solver.assert_eq(Exp::Var(unknown), bits64(0x8000, 64));
        solver.assert_eq(Exp::Var(value), bits64(0x5678, 16));
        assert!(solver.check_sat(SourceLoc::unknown()).is_sat().unwrap());
    }

    #[derive(Clone, Debug)]
    struct ConstrainingReads;

    impl MemoryCallbacks<B64> for ConstrainingReads {
        fn constrains_symbolic_reads(&self) -> bool {
            true
        }

        fn symbolic_read(
            &self,
            _: &[Region<B64>],
            solver: &mut Solver<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
            bytes: u32,
            _: &Option<Val<B64>>,
            _: &ReadOpts,
        ) -> (Val<B64>, bool) {
            (Val::Symbolic(solver.declare_bitvector(8 * bytes, SourceLoc::unknown())), false)
        }

        fn symbolic_write(
            &mut self,
            _: &[Region<B64>],
            _: &mut Solver<B64>,
            _: Sym,
            _: &Val<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
            _: u32,
            _: &Option<Val<B64>>,
            _: &WriteOpts,
        ) -> bool {
            panic!("本测试不应写内存")
        }

        fn symbolic_write_tag(
            &mut self,
            _: &[Region<B64>],
            _: &mut Solver<B64>,
            _: Sym,
            _: &Val<B64>,
            _: &Val<B64>,
            _: &Val<B64>,
        ) {
            panic!("本测试不应写标签")
        }
    }

    #[test]
    fn symbolic_ifetch_callbacks_preserve_regions_and_exclusions() {
        for callback in [false, true] {
            for excluded in [false, true] {
                crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
                let ctx = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&ctx);
                let info = SourceLoc::unknown();
                let addr = solver.declare_bitvector(64, info);
                solver.assert_eq(Exp::Var(addr), bits64(0x1000, 64));
                let mut mem = Memory::<B64>::new();
                mem.add_region(Region::SymbolicCode(0x1000..0x2000));
                if callback {
                    mem.set_client_info(Box::new(ConstrainingReads));
                }
                if excluded {
                    mem.add_region(Region::Excluded(0x1000..0x1004));
                }
                let result =
                    mem.read(Val::Unit, Val::Symbolic(addr), Val::I128(4), &mut solver, false, ReadOpts::ifetch());
                if excluded {
                    assert!(matches!(result, Err(ExecError::BadRead(_))), "回调不得绕过判死区域");
                    assert!(!solver.trace().to_vec().iter().any(|event| matches!(event, Event::ReadMem { .. })));
                } else {
                    assert!(result.is_ok(), "回调不得把合法代码区误判为默认内存");
                    assert!(solver
                        .trace()
                        .to_vec()
                        .iter()
                        .any(|event| matches!(event, Event::ReadMem { region: "symbolic code", .. })));
                }
            }
        }
    }

    #[test]
    fn 宽地址唯一值保持原始位宽() {
        for width in [65, 128, 129] {
            let mut mem = Memory::<B64>::new();
            mem.add_zero_region(0x1000..0x1002);
            crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let addr = solver.declare_bitvector(width, SourceLoc::unknown());
            solver.assert_eq(Exp::Var(addr), bits64(0x1001, width));

            assert!(matches!(
                mem.check_concrete_overlap(
                    addr,
                    1,
                    ExecError::BadRead("test"),
                    |region| !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_)),
                    &mut solver
                ),
                Ok(Overlap::Unique(0x1001))
            ));
        }
    }

    #[test]
    fn 宽地址高位非零按低64位分派() {
        let mut mem = Memory::<B64>::new();
        mem.add_zero_region(0x1000..0x1002);
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let addr = solver.declare_bitvector(65, SourceLoc::unknown());
        let mut address = bits64::<Sym>(0x1001, 65);
        let Exp::Bits(bits) = &mut address else { unreachable!() };
        bits[64] = true;
        solver.assert_eq(Exp::Var(addr), address);

        assert!(matches!(
            mem.check_concrete_overlap(
                addr,
                1,
                ExecError::BadRead("test"),
                |region| !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_)),
                &mut solver
            ),
            Ok(Overlap::Unique(0x1001))
        ));
    }

    #[test]
    fn 宽地址高位可变不影响低64位唯一性() {
        for width in [65, 128, 129] {
            let mut mem = Memory::<B64>::new();
            mem.add_zero_region(0x1000..0x1002);
            crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
            let ctx = Context::new(Config::new());
            let mut solver = Solver::<B64>::new(&ctx);
            let addr = solver.declare_bitvector(width, SourceLoc::unknown());
            solver.assert_eq(Exp::Extract(63, 0, Box::new(Exp::Var(addr))), bits64(0x1001, 64));

            assert!(matches!(
                mem.check_concrete_overlap(
                    addr,
                    1,
                    ExecError::BadRead("test"),
                    |region| !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_)),
                    &mut solver
                ),
                Ok(Overlap::Unique(0x1001))
            ));
        }
    }

    #[test]
    fn 无回调符号读写必须添加排除区域约束() {
        for write in [false, true] {
            for excluded in [false, true] {
                let mut mem = Memory::<B64>::new();
                mem.add_excluded_region(0x1000..0x1002);
                crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
                let ctx = Context::new(Config::new());
                let mut solver = Solver::<B64>::new(&ctx);
                let info = SourceLoc::unknown();
                let addr = solver.declare_bitvector(65, info);
                if excluded {
                    solver.assert_eq(Exp::Extract(63, 0, Box::new(Exp::Var(addr))), bits64(0x1001, 64));
                }
                let result = if write {
                    mem.write_symbolic(
                        Val::Unit,
                        Val::Symbolic(addr),
                        Some(Val::Bits(B64::new(42, 8))),
                        1,
                        &mut solver,
                        None,
                        WriteOpts::default(),
                        DEFAULT_REGION_NAME,
                    )
                } else {
                    mem.read_symbolic(
                        Val::Unit,
                        Val::Symbolic(addr),
                        1,
                        &mut solver,
                        false,
                        ReadOpts::default(),
                        DEFAULT_REGION_NAME,
                    )
                };
                if excluded {
                    assert!(matches!(result, Err(ExecError::BadRead(_)) | Err(ExecError::BadWrite(_))));
                    assert!(!solver
                        .trace()
                        .to_vec()
                        .iter()
                        .any(|event| { matches!(event, Event::ReadMem { .. } | Event::WriteMem { .. }) }));
                } else {
                    assert!(result.is_ok());
                    assert!(solver.check_sat(info).is_sat().unwrap());
                    let in_excluded =
                        Exp::Eq(Box::new(Exp::Extract(63, 0, Box::new(Exp::Var(addr)))), Box::new(bits64(0x1001, 64)));
                    assert!(solver.check_sat_with(&in_excluded, info).is_unsat().unwrap());
                }
            }
        }
    }

    #[test]
    fn 自约束回调必须能够处理未收窄的普通读地址() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let ctx = Context::new(Config::new());
        let mut solver = Solver::<B64>::new(&ctx);
        let mut mem = Memory::<B64>::new();
        mem.add_zero_region(0x2000000..0x20c0000);
        mem.set_client_info(Box::new(ConstrainingReads));
        let address = solver.declare_bitvector(64, SourceLoc::unknown());
        let result = mem.read(Val::Unit, Val::Symbolic(address), Val::I128(8), &mut solver, false, ReadOpts::default());
        assert!(result.is_ok(), "自约束普通读不能在回调前被区域预检查拒绝：{result:?}");
        assert!(solver.trace().to_vec().iter().any(|event| matches!(event, Event::ReadMem { bytes: 8, .. })));
    }

    #[test]
    fn test_symbolic_overlap() {
        crate::smt::configure_tastic(crate::smt::Tactic::Qfaufbv);
        let mut mem = Memory::<B64>::new();
        mem.add_zero_region(0x00..0xFF);

        let cfg = Config::new();
        let ctx = Context::new(cfg);
        let mut solver = Solver::<B64>::new(&ctx);

        let addr = Sym::from_u32(0);
        solver.add(Def::DeclareConst(addr, Ty::BitVec(64)));
        solver.add(Def::Assert(Exp::Eq(Box::new(Exp::Var(addr)), Box::new(bits64(0xA0, 64)))));

        match mem.check_concrete_overlap(
            addr,
            1,
            ExecError::BadRead("test"),
            |region| !matches!(region, Region::Symbolic(_) | Region::SymbolicCode(_)),
            &mut solver,
        ) {
            Ok(Overlap::Unique(0xA0)) => (),
            _ => panic!("Unexpected result from check_concrete_overlap"),
        }
    }
}

impl<B> Memory<B> {
    pub(crate) fn estimated_bytes(&self, seen: &mut std::collections::HashSet<usize>) -> usize {
        let mut bytes = std::mem::size_of_val(self) + self.regions.capacity() * std::mem::size_of::<Region<B>>();
        for region in &self.regions {
            if let Region::Concrete(_, table) = region {
                if seen.insert(Arc::as_ptr(table) as usize) {
                    bytes += crate::executor::stats::memory_stats::map_bytes::<Address, u8>(table.capacity());
                }
            }
        }
        bytes
    }
}
