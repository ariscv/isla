//! 在选择见证之前，把安装入口、测试桩和路径访问绑定到同一份内存。
use super::*;
use crate::isarch::samples::{ReplayContext, ReplayPlan, ReplayVector};
use isla_lib::{
    error::ExecError,
    executor::samples::{MemoryAccess, SamplePath},
    ir::{SharedState, Val},
    primop_util::{length_bits, smt_value},
    smt::{
        check_interruptible_query,
        smtlib::{bits64, Exp, Ty},
        Solver, Sym,
    },
    source_loc::SourceLoc,
};
mod layout;
pub(crate) use layout::{HarnessLayout, Mailbox};
#[cfg(test)]
mod tests;

const MPRV: u64 = 1 << 17;
const PPN: u64 = (1 << 44) - 1;

impl RiscvReplayConfig {
    fn satp_mask(&self) -> u64 {
        self.paging
            .as_ref()
            .map_or(0, |p| ((1u64 << self.harness.leaf_ppn_bits()) - 1) | (((1u64 << p.asid_bits) - 1) << 44))
    }
}

pub(crate) fn satp_installable(config: &RiscvReplayConfig, satp: u64) -> bool {
    let mode = satp >> 60;
    (mode == 0 || config.paging.as_ref().is_some_and(|p| mode == 8 || mode == 9 && p.sv48))
        && satp & ((1 << 60) - 1) & !config.satp_mask() == 0
}

fn satp_valid(config: &RiscvReplayConfig, satp: &Expr) -> Expr {
    let mode = shr(satp, 60);
    let mut modes = eq(mode.clone(), word(0));
    if let Some(p) = &config.paging {
        modes = or(modes, eq(mode.clone(), word(8)));
        if p.sv48 {
            modes = or(modes, eq(mode, word(9)));
        }
    }
    and(modes, field(satp, ((1 << 60) - 1) & !config.satp_mask(), 0))
}

pub(crate) fn validate_state(
    config: &RiscvReplayConfig,
    satp: u64,
    status: u64,
    entries: &[PmpEntry],
) -> Result<(), String> {
    if !satp_installable(config, satp) {
        return Err(format!("satp {satp:#x} 的 MODE、ASID 或 PPN 无法原值安装"));
    }
    if status & config.mstatus_clear_mask != 0 {
        return Err(format!("mstatus {status:#x} 含入口必须清零的位，无法原值安装"));
    }
    if (status >> 11) & 3 == 2 {
        return Err("mstatus.MPP 为保留值".into());
    }
    if let Some(pmp) = &config.pmp {
        for (index, &PmpEntry { address, cfg }) in entries.iter().enumerate() {
            if address >> pmp.address_bits != 0 {
                return Err(format!("pmpaddr{index} 超出 {} 位", pmp.address_bits));
            }
            if index >= pmp.usable_entries && cfg != 0 {
                return Err(format!("模型未使用的 PMP 条目 {index} 必须关闭"));
            }
            if pmp.grain != 0 && cfg & 0x18 == 0x10 {
                return Err(format!("PMP 条目 {index} 在当前粒度下不支持 NA4"));
            }
            if cfg & 0x60 != 0 || cfg & 3 == 2 {
                return Err(format!("PMP 条目 {index} 含保留配置 {cfg:#x}"));
            }
        }
    }
    Ok(())
}

pub(crate) fn entry_status(sys: &RiscvSystemState, source: Privilege) -> Result<u64, CaseGenerationError> {
    let error = || CaseGenerationError::UnobservableState("入口改变 mstatus.MPRV/MPP 有效数据特权级".into());
    let status = sys.status;
    let installed = if source != Privilege::Machine {
        (status & !((3 << 11) | (1 << 7))) | ((source as u64) << 11) | ((status & 8) << 4)
    } else if sys.privilege != Privilege::Machine {
        (status & !(3 << 11)) | ((sys.privilege as u64) << 11) | MPRV
    } else {
        status
    };
    if (installed | status) & sys.replay.mstatus_clear_mask != 0 {
        return Err(CaseGenerationError::UnobservableState("入口不能原值安装 mstatus".into()));
    }
    // MRET 恢复 MIE、置 MPIE，返回低特权级时清除 MPRV 和 MPP。
    let active = if source != Privilege::Machine {
        (installed & !((3 << 11) | 8 | MPRV)) | ((installed >> 4) & 8) | 128
    } else {
        installed
    };
    if sample::effective_data_privilege(sys.privilege, status) != sample::effective_data_privilege(source, active)
        || (active ^ status) & ((1 << 18) | (1 << 19) | (1 << 36) | (1 << 37) | (1 << 6)) != 0
    {
        return Err(error());
    }
    Ok(installed)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FetchStage {
    Payload,
    Exit,
    Landing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FetchOutcome {
    Executable(u64),
    Fault(u64),
}

/// 先按实际时刻走表，再检查物理取指。只有跳转落点允许用异常取证。
pub(crate) fn validate_fetch(
    config: &RiscvReplayConfig,
    entries: &[PmpEntry],
    satp: u64,
    menvcfg: u64,
    privilege: Privilege,
    pc: u64,
    bytes: u64,
    writes: &[MemoryWrite],
    stage: FetchStage,
) -> Result<(FetchOutcome, Vec<u64>), CaseGenerationError> {
    use sample::{
        is_canonical, leaf_physical_address, pmp_allows_m_instruction_fetch, pmp_allows_s_access,
        pmp_allows_s_instruction_fetch, pte_address,
    };
    let landing = stage == FetchStage::Landing;
    let end = pc.checked_add(bytes).ok_or("取指地址回绕")?;
    let mut visited = Vec::new();
    let error = || {
        CaseGenerationError::UnobservableState(
            if privilege == Privilege::User { "U 态测试桩取指映射" } else { "S 态测试桩取指映射" }.into(),
        )
    };
    let page_fault = |visited| if landing { Ok((FetchOutcome::Fault(12), visited)) } else { Err(error()) };
    let allowed = |physical, n| {
        config.pmp.as_ref().filter(|p| p.entries != 0).is_none_or(|p| {
            if privilege == Privilege::Machine {
                pmp_allows_m_instruction_fetch(entries, p.address_bits, p.grain, physical, physical + n)
            } else {
                pmp_allows_s_instruction_fetch(entries, p.address_bits, p.grain, physical, physical + n)
            }
        })
    };
    let denied = || CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into());
    if !landing && !allowed(pc, bytes) {
        return Err(denied());
    }
    let mut physical = pc;
    if privilege != Privilege::Machine && satp >> 60 != 0 {
        if landing && pc >> 12 != (end - 1) >> 12 {
            return Err(error());
        }
        let paging = config.paging.as_ref().ok_or_else(error)?;
        let levels = if satp >> 60 == 8 { 3 } else { 4 };
        for page in (pc & !4095..end).step_by(4096) {
            let va = page.max(pc);
            if !is_canonical(va, 12 + 9 * levels) {
                return page_fault(visited);
            }
            let mut table = (satp & PPN) << 12;
            for level in (0..levels).rev() {
                let a = pte_address(table, va, level);
                let out_of_pa = a >> (12 + config.harness.leaf_ppn_bits()) != 0;
                let pmp_denied = config
                    .pmp
                    .as_ref()
                    .filter(|p| p.entries != 0)
                    .is_some_and(|p| !pmp_allows_s_access(entries, p.address_bits, p.grain, a, 8, 1));
                let region = config.region(a, 8);
                let forbidden = region.is_some_and(|r| r.forbidden);
                if landing
                    && (out_of_pa
                        || (!forbidden
                            && ((config.ram(a) && pmp_denied) || region.is_none_or(|r| !r.attributes.readable))))
                {
                    return Ok((FetchOutcome::Fault(1), visited));
                }
                if out_of_pa || !config.ram(a) || pmp_denied {
                    return Err(error());
                }
                let slot = writes.iter().find(|w| w.address == a).ok_or_else(error)?;
                visited.push(a);
                let pte =
                    RiscvPte { bits: if stage == FetchStage::Payload { slot.value } else { slot.expected_value } };
                let (invalid, nonleaf) = paging.pte_kind(&pte, level, menvcfg);
                if invalid || nonleaf && level == 0 {
                    return page_fault(visited);
                }
                if nonleaf {
                    table = pte.ppn() << 12;
                    continue;
                }
                if !pte.has_execute() || (pte.bits & 16 != 0) != (privilege == Privilege::User) {
                    return page_fault(visited);
                }
                if pte.bits & 64 == 0 {
                    if paging.svadu && menvcfg & (1 << 61) != 0 {
                        return Err(error());
                    }
                    return page_fault(visited);
                }
                let Some(translated) = leaf_physical_address(&pte, va, level) else { return page_fault(visited) };
                if landing {
                    physical = translated;
                } else if translated != va || translated >> (12 + config.harness.leaf_ppn_bits()) != 0 {
                    return Err(error());
                }
                break;
            }
        }
    }
    if landing {
        let first_half = config.region(physical, 2);
        let second_half = (bytes > 2).then(|| physical.checked_add(2).and_then(|a| config.region(a, 2))).flatten();
        if first_half.is_some_and(|r| r.forbidden) || second_half.is_some_and(|r| r.forbidden) {
            return Err(error());
        }
        let pa_width = 12 + config.harness.leaf_ppn_bits();
        if physical >> pa_width != 0 || first_half.is_none_or(|r| !r.attributes.executable) || !allowed(physical, 2) {
            return Ok((FetchOutcome::Fault(1), visited));
        }
        let last_byte = physical.checked_add(bytes - 1).ok_or_else(error)?;
        if last_byte >> pa_width != 0 || config.region(physical, bytes).is_none_or(|r| !r.attributes.executable) {
            return Err(error());
        }
        if !allowed(physical, bytes) {
            return Err(denied());
        }
    }
    Ok((FetchOutcome::Executable(physical), visited))
}

/// 每条指令先取指，再提交本步写入。只有末态的旧链无法证明页表别名写的先后关系。
pub(crate) fn validate_payload(case: &GeneratedCase, source: Privilege) -> Result<u64, CaseGenerationError> {
    let sys = case.riscv();
    let mut pc = sys.pc.checked_sub(case.prelude_bytes().len() as u64).ok_or("测试桩前导地址回绕")?;
    let mut memory = std::borrow::Cow::Borrowed(case.memory_writes.as_slice());
    let chained = !case.chained_suffix.is_empty();
    let trace = &sys.step_writes;
    if chained && !trace.is_empty() && trace.len() != case.chained_suffix.len() + 1 {
        return Err("链式提交记录长度错误".into());
    }
    let mprv_proxy = sys.privilege != Privilege::Machine && source == Privilege::Machine;
    let has_u = sys.csrs.get("misa").is_none_or(|misa| misa & fuzz_support::misa_extension(b'U') != 0);
    let mut step_state = sample::ChainPrivState::new(source, sys.status, has_u, sys.replay.xlen);
    for bytes in &case.prelude {
        let len = bytes.len() as u64;
        validate_fetch(
            &sys.replay,
            &sys.pmp_entries,
            sys.satp,
            sys.menvcfg,
            source,
            pc,
            len,
            &memory,
            FetchStage::Payload,
        )?;
        pc += len;
    }
    let total_payload = 1 + case.chained_suffix.len();
    for (index, bytes) in case.all_instructions().enumerate() {
        if !mprv_proxy {
            step_state.check_step(bytes)?;
        }
        let len = bytes.len() as u64;
        let (_, slots) = validate_fetch(
            &sys.replay,
            &sys.pmp_entries,
            sys.satp,
            sys.menvcfg,
            step_state.privilege,
            pc,
            len,
            &memory,
            FetchStage::Payload,
        )?;
        pc += len;
        if chained && !mprv_proxy && sys.satp >> 60 != 0 {
            if trace.is_empty() {
                if step_state.privilege != Privilege::Machine
                    && case
                        .expected
                        .checks()
                        .is_some_and(|checks| checks.written_memory.iter().any(|a| slots.contains(&(a & !7))))
                {
                    return Err(CaseGenerationError::UnobservableState("链式取指页表别名写缺少逐步认证记录".into()));
                }
            } else {
                for (&address, &byte) in &trace[index] {
                    let slot =
                        memory.to_mut().iter_mut().find(|w| w.address == address & !7).expect("提交写缺少安装槽");
                    let shift = (address & 7) * 8;
                    slot.value = (slot.value & !(255 << shift)) | (u64::from(byte) << shift);
                }
            }
        }
        if !mprv_proxy {
            step_state.advance(bytes, index + 1 < total_payload)?;
        }
    }
    Ok(pc)
}

/// 复认证沿实际入口和落点重新走表，只取原输入中的完整槽，不接受无关的额外字节。
pub(super) fn restore_inputs(config: &RiscvReplayConfig, input: &Sample, judged: &mut Sample) {
    let pre = &input.pre_registers;
    let Ok(entries) = sample::pmp_entries(pre, config.pmp.as_ref(), config.xlen) else { return };
    if !entries.is_empty() {
        for name in ["pmpaddr_n", "pmpcfg_n"] {
            judged.pre_registers.entry(name.into()).or_insert_with(|| pre[name].clone());
        }
    }
    let read = |name: &str| pre.get(name).and_then(|v| sample::csr_value(v).ok());
    let (Some(satp), Some(pc)) = (read("satp"), read("PC")) else { return };
    if satp >> 60 == 0 || input.pre_memory.is_empty() {
        return;
    }
    let (Ok(bytes), Ok(before), Ok(after)) =
        (sample::instruction_encoding(input), sample::memory(&input.pre_memory), sample::memory(&judged.post_memory))
    else {
        return;
    };
    let mut output = before.clone();
    output.extend(after);
    let writes = before
        .keys()
        .filter(|a| **a & 7 == 0)
        .filter_map(|&address| {
            Some(MemoryWrite {
                address,
                value: sample::read_word(&before, address).ok()?,
                expected_value: sample::read_word(&output, address).ok()?,
            })
        })
        .collect::<Vec<_>>();
    let mut slots = std::collections::BTreeSet::new();
    let mut collect = |reg: &BTreeMap<String, Value>, pc, len, post| {
        let Some(privilege) = reg.get("cur_privilege").and_then(|v| sample::privilege(v).ok()) else { return };
        if let Ok((_, walk)) =
            validate_fetch(config, &entries, satp, read("menvcfg").unwrap_or(0), privilege, pc, len, &writes, post)
        {
            slots.extend(walk);
        }
    };
    collect(pre, pc, bytes.len() as u64, FetchStage::Payload);
    if judged.result["ctor"] == "Retire_Success" {
        if let Some(next) = judged.post_registers.get("nextPC").and_then(|v| sample::csr_value(v).ok()) {
            let stage =
                if pc.checked_add(bytes.len() as u64) == Some(next) { FetchStage::Exit } else { FetchStage::Landing };
            collect(&judged.post_registers, next, 4, stage);
        }
    }
    for cell in input.pre_memory.iter().filter(|c| slots.contains(&(c.address & !7))) {
        // 首次访问为写会留下空初值，真实后态和提交写集合由判定路径独立给出。
        match judged.pre_memory.iter_mut().find(|c| c.address == cell.address) {
            Some(existing) if existing.value.is_none() => existing.value = cell.value,
            Some(_) => (),
            None => judged.pre_memory.push(cell.clone()),
        }
        if !judged.post_memory.iter().any(|c| c.address == cell.address) {
            judged.post_memory.push(cell.clone());
        }
    }
    judged.pre_memory.sort_by_key(|c| c.address);
    judged.post_memory.sort_by_key(|c| c.address);
}

type Expr = Exp<Sym>;
fn word(v: u64) -> Expr {
    bits64(v, 64)
}
fn eq(a: Expr, b: Expr) -> Expr {
    Exp::Eq(a.into(), b.into()).eval()
}
fn not(a: Expr) -> Expr {
    Exp::Not(a.into()).eval()
}
fn and(a: Expr, b: Expr) -> Expr {
    Exp::And(a.into(), b.into()).eval()
}
fn or(a: Expr, b: Expr) -> Expr {
    Exp::Or(a.into(), b.into()).eval()
}
fn ite(c: Expr, a: Expr, b: Expr) -> Expr {
    Exp::Ite(c.into(), a.into(), b.into()).eval()
}
fn mask(e: &Expr, m: u64) -> Expr {
    Exp::Bvand(e.clone().into(), word(m).into()).eval()
}
fn field(e: &Expr, m: u64, v: u64) -> Expr {
    eq(mask(e, m), word(v))
}
fn plus(a: &Expr, b: u64) -> Expr {
    Exp::Bvadd(a.clone().into(), word(b).into()).eval()
}
fn shr(a: &Expr, n: u64) -> Expr {
    Exp::Bvlshr(a.clone().into(), word(n).into()).eval()
}
fn shl(a: &Expr, n: u64) -> Expr {
    Exp::Bvshl(a.clone().into(), word(n).into()).eval()
}
fn lt(a: Expr, b: Expr) -> Expr {
    Exp::Bvult(a.into(), b.into()).eval()
}
fn define_into<B: BV>(solver: &mut Solver<B>, assertions: &mut Vec<Expr>, ty: Ty, e: Expr) -> Expr {
    match e.eval() {
        simple @ (Exp::Var(_) | Exp::Bool(_) | Exp::Bits64(_)) => simple,
        complex => {
            let sym = match ty {
                Ty::BitVec(w) => solver.declare_bitvector(w, SourceLoc::unknown()),
                other => solver.declare_const(other, SourceLoc::unknown()),
            };
            assertions.push(eq(Exp::Var(sym), complex));
            Exp::Var(sym)
        }
    }
}
fn define<B: BV>(solver: &mut Solver<B>, ty: Ty, e: Expr) -> Expr {
    match e.eval() {
        simple @ (Exp::Var(_) | Exp::Bool(_) | Exp::Bits64(_)) => simple,
        complex => {
            let sym = match ty {
                Ty::BitVec(w) => solver.declare_bitvector(w, SourceLoc::unknown()),
                other => solver.declare_const(other, SourceLoc::unknown()),
            };
            solver.assert_eq(Exp::Var(sym), complex);
            Exp::Var(sym)
        }
    }
}
struct State {
    privilege: Expr,
    status: Expr,
    satp: Expr,
    menvcfg: Expr,
    misa_reads: [Expr; 2],
    hardware_only: Expr,
    pmp: Vec<(Expr, Expr)>,
}

struct Range {
    cfg: Expr,
    start: Expr,
    end: Expr,
}

/// 按最低编号相交项判定，部分覆盖必须失败。清除未锁定项后再次按优先级判断取证读。
fn allows(ranges: &[Range], a: &Expr, n: u64, perm: u64, machine: Expr, cleared: bool) -> Expr {
    let mut allowed = machine.clone();
    for r in ranges.iter().rev() {
        let locked = field(&r.cfg, 128, 128);
        let hit = and(lt(a.clone(), r.end.clone()), lt(r.start.clone(), plus(a, n)));
        let hit = if cleared { and(locked.clone(), hit) } else { hit };
        let full = and(not(lt(a.clone(), r.start.clone())), not(lt(r.end.clone(), plus(a, n))));
        let access = or(and(machine.clone(), not(locked)), field(&r.cfg, perm, perm));
        allowed = ite(hit, and(full, access), allowed);
    }
    allowed
}

impl State {
    fn ranges<B: BV>(
        &self,
        config: &RiscvReplayConfig,
        solver: &mut Solver<B>,
        assertions: &mut Vec<Expr>,
    ) -> Result<Vec<Range>, ExecError> {
        let mut ranges = Vec::new();
        let Some(p) = &config.pmp else { return Ok(ranges) };
        let mut previous = word(0);
        for (i, (cfg, addr)) in self.pmp.iter().enumerate() {
            check_interruptible_query()?;
            solver.assert(field(addr, u64::MAX << p.address_bits, 0));
            if i >= p.usable_entries {
                solver.assert_eq(cfg.clone(), bits64(0, 8));
                if p.strict || i >= p.entries {
                    solver.assert_eq(addr.clone(), word(0));
                }
                continue;
            }
            let cfg = define_into(solver, assertions, Ty::BitVec(64), Exp::ZeroExtend(56, cfg.clone().into()));
            solver.assert(and(field(&cfg, 0x60, 0), not(field(&cfg, 3, 2))));
            if p.grain != 0 {
                solver.assert(not(field(&cfg, 24, 16)));
            }
            let napot = field(&cfg, 24, 24);
            let tor = field(&cfg, 24, 8);
            let base = if p.grain == 0 {
                addr.clone()
            } else {
                ite(
                    napot.clone(),
                    Exp::Bvor(addr.clone().into(), word((1 << (p.grain - 1)) - 1).into()),
                    mask(addr, u64::MAX << p.grain),
                )
            };
            let base = define_into(solver, assertions, Ty::BitVec(64), base);
            let bits = Exp::Bvxor(base.clone().into(), plus(&base, 1).into());
            let lower = Exp::Bvand(base.clone().into(), Exp::Bvnot(bits.clone().into()).into());
            let upper = Exp::Bvor(base.clone().into(), bits.into());
            let start = ite(tor.clone(), previous, shl(&ite(napot.clone(), lower, base.clone()), 2));
            let end = ite(tor, shl(&base, 2), shl(&plus(&ite(napot, upper, base.clone()), 1), 2));
            let start = define_into(solver, assertions, Ty::BitVec(64), start);
            let end = define_into(
                solver,
                assertions,
                Ty::BitVec(64),
                ite(and(not(field(&cfg, 24, 0)), lt(start.clone(), end.clone())), end, word(0)),
            );
            ranges.push(Range { cfg, start, end });
            previous = shl(&base, 2);
        }
        Ok(ranges)
    }

    fn constrain<B: BV>(
        &self,
        config: &RiscvReplayConfig,
        solver: &mut Solver<B>,
        accesses: &[MemoryAccess],
        proxy: Expr,
        fetches: &[(Expr, u64, usize, Expr)],
        post: Expr,
        retired: Expr,
        next: Expr,
    ) -> Result<ReplayPlan, ExecError> {
        check_interruptible_query()?;
        let mut plan = ReplayPlan::default();
        let mode = shr(&self.satp, 60);
        let mut modes = eq(mode.clone(), word(0));
        if let Some(p) = &config.paging {
            modes = or(modes, eq(mode.clone(), word(8)));
            if p.sv48 {
                modes = or(modes, eq(mode, word(9)));
            }
        }
        solver.assert(modes);
        solver.assert(field(&self.satp, ((1 << 60) - 1) & !config.satp_mask(), 0));
        let machine = bits64(3, 2);
        let mpp = Exp::Extract(12, 11, self.status.clone().into());
        solver.assert(not(eq(mpp.clone(), bits64(2, 2))));
        let native = eq(self.privilege.clone(), machine.clone());
        // 代理设置 MPP 为原特权级。MRET 则清 MPRV，不能据此丢掉原有的权限依赖。
        solver.assert(or(or(native.clone(), field(&self.status, MPRV, 0)), eq(mpp, self.privilege.clone())));
        solver.assert(field(&self.status, config.mstatus_clear_mask, 0));
        // 此后只声明新符号，不重绑已有值。按原顺序一起提交共享访存守卫、Tseitin 等式和页表子图的断言。
        let mut assertions = Vec::new();
        let ranges = self.ranges(config, solver, &mut assertions)?;
        let entry = define_into(
            solver,
            &mut assertions,
            Ty::BitVec(2),
            ite(proxy.clone(), machine.clone(), self.privilege.clone()),
        );
        let exit = define_into(solver, &mut assertions, Ty::BitVec(2), ite(proxy.clone(), machine.clone(), post));
        let [start, end] = config.harness.reserved;
        let mut seen = Vec::new();
        for (a, _, guard, _) in accesses {
            check_interruptible_query()?;
            let slot = mask(a, !7);
            if seen.contains(&(slot.clone(), guard.clone())) {
                continue;
            }
            seen.push((slot.clone(), guard.clone()));
            let allowed = installation_range(config, &slot, 8, sample::Region::is_ram);
            assertions.push(or(not(guard.clone()), allowed));
            if !ranges.is_empty() {
                assertions.push(or(not(guard.clone()), allows(&ranges, &slot, 8, 1, Exp::Bool(true), true)));
            }
        }
        let layout = config.harness_layout(fetches.iter().map(|(_, len, _, _)| len).sum());
        let mut pages = Vec::new();
        for (pc, len, at, step_priv) in fetches {
            let fetch_priv = if *step_priv == self.privilege {
                entry.clone()
            } else {
                define_into(
                    solver,
                    &mut assertions,
                    Ty::BitVec(2),
                    ite(proxy.clone(), machine.clone(), step_priv.clone()),
                )
            };
            assertions.push(not(lt(pc.clone(), word(start))));
            assertions.push(lt(pc.clone(), word(end - len - 3)));
            self.fetch(
                &mut assertions,
                config,
                solver,
                &ranges,
                accesses,
                &mut plan,
                &mut pages,
                Exp::Bool(true),
                &fetch_priv,
                pc,
                *len,
                *at,
                false,
            )?;
        }
        let (last, len, _, _) = fetches.last().unwrap();
        let sequential = eq(next.clone(), plus(last, *len));
        // 非顺序退休在目标处安装取证指令。已固定的拒绝由跳转落点检查保留。
        let sequential_exit = and(retired.clone(), sequential.clone());
        self.fetch(
            &mut assertions,
            config,
            solver,
            &ranges,
            accesses,
            &mut plan,
            &mut pages,
            sequential_exit,
            &exit,
            &plus(last, *len),
            4,
            accesses.len(),
            false,
        )?;
        let jump = define_into(solver, &mut assertions, Ty::Bool, and(retired, not(sequential)));
        if jump != Exp::Bool(false) {
            let (first_pc, _, _, _) = fetches.first().unwrap();
            let last_end = plus(last, *len);
            let outside_payload = or(lt(next.clone(), first_pc.clone()), not(lt(next.clone(), last_end)));
            let no_wrap = not(lt(plus(&next, 4), next.clone()));
            let paged = if config.paging.is_some() {
                define_into(
                    solver,
                    &mut assertions,
                    Ty::Bool,
                    and(not(eq(exit.clone(), machine)), not(field(&self.satp, 15 << 60, 0))),
                )
            } else {
                Exp::Bool(false)
            };
            assertions.push(or(not(jump.clone()), and(field(&next, 1, 0), and(no_wrap, outside_payload))));
            assertions.push(or(not(and(jump.clone(), paged)), lt(mask(&next, 4095), word(4093))));
            let (install_ecall, landing_pa) = self
                .fetch(
                    &mut assertions,
                    config,
                    solver,
                    &ranges,
                    accesses,
                    &mut plan,
                    &mut pages,
                    jump.clone(),
                    &exit,
                    &next,
                    4,
                    accesses.len(),
                    true,
                )?
                .expect("落点取指必须返回安装守卫与目标物理地址");
            for (slot, active) in &seen {
                check_interruptible_query()?;
                assertions.push(not(and(
                    and(install_ecall.clone(), active.clone()),
                    and(lt(landing_pa.clone(), plus(slot, 8)), lt(slot.clone(), plus(&landing_pa, 4))),
                )));
            }
            for (active, slot, _) in &plan.slots {
                check_interruptible_query()?;
                assertions.push(not(and(
                    and(install_ecall.clone(), active.clone()),
                    and(lt(landing_pa.clone(), plus(slot, 8)), lt(slot.clone(), plus(&landing_pa, 4))),
                )));
            }
        }
        if let Some(layout) = layout {
            if !ranges.is_empty() {
                let max_words = seen.len() + plan.slots.len();
                layout.constrain(&mut assertions, &ranges, self, max_words)?;
            }
        }
        solver.assert_batch(assertions)?;
        Ok(plan)
    }

    fn fetch<B: BV>(
        &self,
        assertions: &mut Vec<Expr>,
        config: &RiscvReplayConfig,
        solver: &mut Solver<B>,
        ranges: &[Range],
        accesses: &[MemoryAccess],
        plan: &mut ReplayPlan,
        pages: &mut Vec<(Expr, Expr, usize, Expr)>,
        guard: Expr,
        privilege: &Expr,
        pc: &Expr,
        len: u64,
        at: usize,
        landing: bool,
    ) -> Result<Option<(Expr, Expr)>, ExecError> {
        check_interruptible_query()?;
        if guard == Exp::Bool(false) {
            return Ok(landing.then(|| (Exp::Bool(false), pc.clone())));
        }
        let machine = eq(privilege.clone(), bits64(3, 2));
        let has_pmp = config.pmp.as_ref().is_some_and(|p| p.entries != 0);
        let paged_mode = if config.paging.is_some() {
            and(not(machine.clone()), not(field(&self.satp, 15 << 60, 0)))
        } else {
            Exp::Bool(false)
        };
        let pa_overflow_mask = u64::MAX << (12 + config.harness.leaf_ppn_bits());
        let landing_pa_exec = |assertions: &mut Vec<Expr>,
                               solver: &mut Solver<B>,
                               active: Expr,
                               pa: &Expr,
                               bytes: u64|
         -> Expr {
            let pa_first_out_of_width = not(field(pa, pa_overflow_mask, 0));
            let pa_last = plus(pa, bytes - 1);
            let pa_no_wrap = not(lt(pa_last.clone(), pa.clone()));
            let pa_last_in_width = and(pa_no_wrap, field(&pa_last, pa_overflow_mask, 0));
            let first_forbidden = region_matches(config, pa, 2, |r| r.forbidden);
            let second_forbidden = if bytes > 2 {
                let pa2 = plus(pa, 2);
                and(not(lt(pa2.clone(), pa.clone())), region_matches(config, &pa2, 2, |r| r.forbidden))
            } else {
                Exp::Bool(false)
            };
            let pa_forbidden = or(first_forbidden, second_forbidden);
            let first_exec_region = region_matches(config, pa, 2, |r| r.attributes.executable);
            let pa_pmp_2 = if has_pmp { allows(ranges, pa, 2, 4, machine.clone(), false) } else { Exp::Bool(true) };
            let pa_pmp_full =
                if has_pmp { allows(ranges, pa, bytes, 4, machine.clone(), false) } else { Exp::Bool(true) };
            let pa_fault = and(not(pa_forbidden), or(pa_first_out_of_width, or(not(first_exec_region), not(pa_pmp_2))));
            let pa_exec = define_into(
                solver,
                assertions,
                Ty::Bool,
                and(
                    pa_last_in_width,
                    and(installation_range(config, pa, bytes, |r| r.is_ram() && r.attributes.executable), pa_pmp_full),
                ),
            );
            assertions.push(or(not(active), or(pa_fault, pa_exec.clone())));
            pa_exec
        };
        let unpaged_exec = if landing {
            // 未分页落点与分页落点统一：允许越界 PA、空洞、不可执行区或 PMP 拒绝自然产出 FetchFault(1)，仅可执行 RAM 安装 ecall。
            let unpaged = define_into(solver, assertions, Ty::Bool, and(guard.clone(), not(paged_mode.clone())));
            if unpaged == Exp::Bool(false) {
                Exp::Bool(false)
            } else {
                landing_pa_exec(assertions, solver, unpaged, pc, len)
            }
        } else {
            if has_pmp {
                assertions.push(or(not(guard.clone()), allows(ranges, pc, len, 4, machine.clone(), false)));
            }
            Exp::Bool(true)
        };
        let Some(paging) = &config.paging else {
            return Ok(landing.then(|| {
                let install_ecall = define_into(solver, assertions, Ty::Bool, and(guard, unpaged_exec));
                (install_ecall, pc.clone())
            }));
        };
        let paged = define_into(solver, assertions, Ty::Bool, and(guard.clone(), paged_mode));
        if paged == Exp::Bool(false) {
            return Ok(landing.then(|| {
                let install_ecall = define_into(solver, assertions, Ty::Bool, and(guard, unpaged_exec));
                (install_ecall, pc.clone())
            }));
        }
        let writes = accesses[..at].iter().filter(|e| !e.3).count();
        let mut paged_ecall = Exp::Bool(false);
        let mut translated_pa = word(0);
        let walks = if landing {
            vec![(pc.clone(), paged.clone())]
        } else {
            let first = mask(pc, !4095);
            let last = mask(&plus(pc, len - 1), !4095);
            vec![(first.clone(), paged.clone()), (last.clone(), and(paged.clone(), not(eq(first, last))))]
        };
        for (va, enabled) in walks {
            if enabled == Exp::Bool(false) {
                continue;
            }
            if !landing {
                if pages.iter().any(|(a, p, after, g)| {
                    *a == va && p == privilege && *after == writes && (*g == enabled || *g == Exp::Bool(true))
                }) {
                    continue;
                }
                pages.push((va.clone(), privilege.clone(), writes, enabled.clone()));
            }
            let va = define_into(solver, assertions, Ty::BitVec(64), va);
            let sv48 = field(&self.satp, 15 << 60, 9 << 60);
            let canonical = |bits: u32| {
                eq(va.clone(), Exp::SignExtend(64 - bits, Exp::Extract(bits - 1, 0, va.clone().into()).into()))
            };
            let is_canon = ite(sv48.clone(), canonical(48), canonical(39));
            let mut active = if landing {
                let is_canon = define_into(solver, assertions, Ty::Bool, is_canon);
                define_into(solver, assertions, Ty::Bool, and(enabled, is_canon))
            } else {
                assertions.push(or(not(enabled.clone()), is_canon));
                enabled
            };
            let mut table = shl(&mask(&self.satp, PPN), 12);
            let mut ancestors: Vec<Expr> = Vec::new();
            let mut parent_new_page = Exp::Bool(false);
            for level in (0..=if paging.sv48 { 3 } else { 2 }).rev() {
                check_interruptible_query()?;
                let shift = 12 + level * 9;
                let visit = define_into(
                    solver,
                    assertions,
                    Ty::Bool,
                    if level == 3 { and(active.clone(), sv48.clone()) } else { active.clone() },
                );
                if visit == Exp::Bool(false) {
                    continue;
                }
                let offset = mask(&shr(&va, shift - 3), 0xff8);
                let address =
                    define_into(solver, assertions, Ty::BitVec(64), Exp::Bvor(table.clone().into(), offset.into()));
                let visit_slot = if landing {
                    let out_of_pa = not(field(&address, pa_overflow_mask, 0));
                    let in_ram = installation_range(config, &address, 8, sample::Region::is_ram);
                    let pmp_read_ok =
                        if has_pmp { allows(ranges, &address, 8, 1, Exp::Bool(false), false) } else { Exp::Bool(true) };
                    let forbidden = region_matches(config, &address, 8, |r| r.forbidden);
                    let non_readable =
                        and(not(forbidden), not(region_matches(config, &address, 8, |r| r.attributes.readable)));
                    let pte_access_fault = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        or(out_of_pa.clone(), or(and(in_ram.clone(), not(pmp_read_ok.clone())), non_readable)),
                    );
                    let pte_readable_ram = and(not(out_of_pa), and(in_ram, pmp_read_ok));
                    assertions.push(or(not(visit.clone()), or(pte_access_fault.clone(), pte_readable_ram)));
                    let slot_guard =
                        define_into(solver, assertions, Ty::Bool, and(visit.clone(), not(pte_access_fault)));
                    if has_pmp {
                        assertions
                            .push(or(not(slot_guard.clone()), allows(ranges, &address, 8, 1, Exp::Bool(true), true)));
                    }
                    if parent_new_page != Exp::Bool(false) {
                        let alloc_page =
                            define_into(solver, assertions, Ty::Bool, and(parent_new_page.clone(), slot_guard.clone()));
                        assertions.push(or(
                            not(alloc_page.clone()),
                            installation_range(config, &table, 4096, sample::Region::is_ram),
                        ));
                        for page in &ancestors {
                            assertions.push(not(and(alloc_page.clone(), eq(table.clone(), page.clone()))));
                        }
                        for (a, _, guard, _) in accesses {
                            check_interruptible_query()?;
                            assertions.push(not(and(
                                and(alloc_page.clone(), guard.clone()),
                                eq(mask(a, !4095), table.clone()),
                            )));
                        }
                    }
                    slot_guard
                } else {
                    assertions
                        .push(or(not(visit.clone()), installation_range(config, &address, 8, sample::Region::is_ram)));
                    if has_pmp {
                        assertions
                            .push(or(not(visit.clone()), allows(ranges, &address, 8, 1, Exp::Bool(false), false)));
                        assertions.push(or(not(visit.clone()), allows(ranges, &address, 8, 1, Exp::Bool(true), true)));
                    }
                    visit.clone()
                };
                let initial = Exp::Var(solver.declare_bitvector(64, SourceLoc::unknown()));
                for (other, a, v) in &plan.slots {
                    check_interruptible_query()?;
                    let same = and(and(visit_slot.clone(), other.clone()), eq(a.clone(), address.clone()));
                    assertions.push(or(not(same), eq(initial.clone(), v.clone())));
                }
                // 每个字节按路径顺序与最近一次写绑定。未触及的字节由联合模型决定。
                let mut current = initial.clone();
                let mut observed = word(0);
                let mut written = word(0);
                let mut pte = initial.clone();
                for (index, (a, v, commit, read)) in accesses.iter().enumerate() {
                    check_interruptible_query()?;
                    let hit = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        and(commit.clone(), eq(mask(a, !7), address.clone())),
                    );
                    let pos = shl(&mask(a, 7), 3);
                    // 只有首次写入之前的读才能确定安装初值。后续读看到的是写后值。
                    let byte_mask = ite(hit.clone(), Exp::Bvshl(word(255).into(), pos.clone().into()), word(0));
                    if *read {
                        let original = Exp::Bvand(byte_mask.into(), Exp::Bvnot(written.clone().into()).into());
                        observed = define_into(
                            solver,
                            assertions,
                            Ty::BitVec(64),
                            Exp::Bvor(observed.into(), original.into()),
                        );
                    } else {
                        written = define_into(
                            solver,
                            assertions,
                            Ty::BitVec(64),
                            Exp::Bvor(written.into(), byte_mask.into()),
                        );
                    }
                    if *read {
                        let byte = Exp::Extract(7, 0, Exp::Bvlshr(current.clone().into(), pos.into()).into());
                        assertions.push(or(not(and(visit_slot.clone(), hit)), eq(byte, v.clone())));
                    } else {
                        let clear = Exp::Bvnot(Exp::Bvshl(word(255).into(), pos.clone().into()).into());
                        let data = Exp::Bvshl(Exp::ZeroExtend(56, v.clone().into()).into(), pos.into());
                        let updated = Exp::Bvor(Exp::Bvand(current.clone().into(), clear.into()).into(), data.into());
                        current = define_into(solver, assertions, Ty::BitVec(64), ite(hit, updated, current));
                        if index < at {
                            pte = current.clone();
                        }
                    }
                }
                let nonleaf = field(&pte, 14, 0);
                let next = define_into(solver, assertions, Ty::BitVec(64), shl(&mask(&shr(&pte, 10), PPN), 12));
                let valid_flags = if paging.nonleaf_reserved.unwrap_or(paging.standard_paging) { 0xd0 } else { 0 };
                let directory = and(Exp::Bool(level != 0), field(&pte, (7 << 61) | valid_flags, 0));
                let user = eq(privilege.clone(), bits64(0, 2));
                let napot = level == 0
                    && paging.standard_paging
                    && paging.svnapot.as_ref().is_none_or(|e| e.platform && e.model);
                let pbmt = paging.svpbmt.as_ref().is_some_and(|e| e.model && e.platform);
                let pbmt_ok = or(
                    field(&pte, 3 << 61, 0),
                    and(
                        Exp::Bool(pbmt),
                        and(field(&self.menvcfg, 1 << 62, 1 << 62), not(field(&pte, 3 << 61, 3 << 61))),
                    ),
                );
                let reserved =
                    (0x1f << 54) | (if paging.svrsw60t59b.platform && paging.svrsw60t59b.model { 0 } else { 3 << 59 });
                let legal = and(field(&pte, reserved | 1, 1), not(field(&pte, 6, 4)));
                let pointer = (PPN << 10) | 15;
                let existing =
                    and(field(&observed, pointer, pointer), eq(mask(&initial, pointer), mask(&pte, pointer)));
                if landing {
                    let valid_nonleaf =
                        define_into(solver, assertions, Ty::Bool, and(legal.clone(), and(nonleaf.clone(), directory)));
                    let napot_ok = or(field(&pte, 1 << 63, 0), and(Exp::Bool(napot), field(&next, 0xf000, 0x8000)));
                    let perm_ok = and(field(&pte, 8, 8), eq(field(&pte, 16, 16), user));
                    let leaf_reach_a = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        and(visit_slot.clone(), and(not(nonleaf), and(legal, and(pbmt_ok, and(napot_ok, perm_ok))))),
                    );
                    let a_set = field(&pte, 64, 64);
                    if paging.svadu {
                        assertions.push(or(
                            not(and(leaf_reach_a.clone(), not(a_set.clone()))),
                            not(field(&self.menvcfg, 1 << 61, 1 << 61)),
                        ));
                    }
                    let offset_mask = (1u64 << shift) - 1;
                    let aligned = field(&next, offset_mask, 0);
                    let leaf_translated =
                        define_into(solver, assertions, Ty::Bool, and(leaf_reach_a, and(a_set, aligned)));
                    let normal_pa = Exp::Bvor(next.clone().into(), mask(&va, offset_mask).into()).eval();
                    let pa = if napot {
                        let napot_pa = Exp::Bvor(mask(&next, !0xffff).into(), mask(&va, 0xffff).into()).eval();
                        ite(field(&pte, 1 << 63, 0), normal_pa, napot_pa)
                    } else {
                        normal_pa
                    };
                    let pa = define_into(solver, assertions, Ty::BitVec(64), pa);
                    let pa_exec = landing_pa_exec(assertions, solver, leaf_translated.clone(), &pa, len);
                    let level_ecall = define_into(solver, assertions, Ty::Bool, and(leaf_translated, pa_exec));
                    paged_ecall = or(paged_ecall, level_ecall.clone());
                    translated_pa = ite(level_ecall, pa, translated_pa);
                    parent_new_page = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        and(and(visit_slot.clone(), valid_nonleaf.clone()), not(existing)),
                    );
                    ancestors.push(table.clone());
                    plan.slots.push((visit_slot.clone(), address, initial));
                    table = define_into(solver, assertions, Ty::BitVec(64), ite(visit_slot.clone(), next, table));
                    active = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        and(active, or(not(visit), and(visit_slot, valid_nonleaf))),
                    );
                } else {
                    let flags = and(field(&pte, 0x48, 0x48), eq(field(&pte, 16, 16), user));
                    let aligned = eq(next.clone(), mask(&va, u64::MAX << shift));
                    let identity = ite(
                        field(&pte, 1 << 63, 0),
                        aligned,
                        and(
                            Exp::Bool(napot),
                            and(field(&next, 0xf000, 0x8000), eq(mask(&next, !65535), mask(&va, !65535))),
                        ),
                    );
                    let leaf = and(flags, and(identity, pbmt_ok));
                    assertions.push(or(not(visit.clone()), and(legal, ite(nonleaf.clone(), directory, leaf))));
                    // 空槽可直接建立超级页，也可下钻到独占的 RAM 页。已存在的目录可与数据翻译共享。
                    let new_page = define_into(
                        solver,
                        assertions,
                        Ty::Bool,
                        and(and(visit.clone(), nonleaf.clone()), not(existing)),
                    );
                    ancestors.push(table.clone());
                    assertions.push(or(
                        not(new_page.clone()),
                        installation_range(config, &next, 4096, sample::Region::is_ram),
                    ));
                    for page in &ancestors {
                        assertions.push(not(and(new_page.clone(), eq(next.clone(), page.clone()))));
                    }
                    for (a, _, guard, _) in accesses {
                        check_interruptible_query()?;
                        assertions
                            .push(not(and(and(new_page.clone(), guard.clone()), eq(mask(a, !4095), next.clone()))));
                    }
                    plan.slots.push((visit.clone(), address, initial));
                    table = define_into(solver, assertions, Ty::BitVec(64), ite(visit.clone(), next, table));
                    active = define_into(solver, assertions, Ty::Bool, and(active, or(not(visit), nonleaf)));
                }
            }
        }
        if landing {
            let unpaged_ecall = and(guard, unpaged_exec);
            let install_ecall =
                define_into(solver, assertions, Ty::Bool, ite(paged.clone(), paged_ecall, unpaged_ecall));
            let landing_pa = define_into(solver, assertions, Ty::BitVec(64), ite(paged, translated_pa, pc.clone()));
            Ok(Some((install_ecall, landing_pa)))
        } else {
            Ok(None)
        }
    }
}

fn region_valid(config: &RiscvReplayConfig, a: &Expr, n: u64, allowed: impl Fn(&sample::Region) -> bool) -> Expr {
    // 与具体化的 region() 一致，重叠区域以第一项为准。
    let mut valid = Exp::Bool(false);
    for r in config.regions.iter().rev().filter(|r| r.size >= n) {
        let inside = and(not(lt(a.clone(), word(r.base))), not(lt(word(r.base.saturating_add(r.size - n)), a.clone())));
        valid = ite(inside, Exp::Bool(allowed(r)), valid);
    }
    valid
}

fn region_matches(config: &RiscvReplayConfig, a: &Expr, n: u64, allowed: impl Fn(&sample::Region) -> bool) -> Expr {
    and(not(lt(plus(a, n), a.clone())), region_valid(config, a, n, allowed))
}

fn installation_range(config: &RiscvReplayConfig, a: &Expr, n: u64, allowed: impl Fn(&sample::Region) -> bool) -> Expr {
    let [start, end] = config.harness.reserved;
    let outside = or(not(lt(word(start), plus(a, n))), not(lt(a.clone(), word(end))));
    and(not(lt(plus(a, n), a.clone())), and(outside, region_valid(config, a, n, allowed)))
}

// 代理只接受整数访存及无特权副作用的整数运算。编码表同时用于 SMT 和实际入口。
fn proxy_patterns(bytes: u64) -> (&'static [(u64, u64)], &'static [(u64, u64)]) {
    if bytes == 4 {
        (
            &[(0x407f, 3), (0x607f, 0x4003), (0x707f, 0x6003), (0x407f, 0x23)],
            &[(0x7f, 0x13), (0x7f, 0x1b), (0x7f, 0x33), (0x7f, 0x3b), (0x7f, 0x37), (0x7f, 0x17)],
        )
    } else {
        (
            &[(0x4001, 0x4000)],
            &[
                (0xe003, 1),
                (0xe003, 0x2001),
                (0xe003, 0x4001),
                (0xe003, 0x6001),
                (0xe003, 0x8001),
                (0xe003, 2),
                (0xe003, 0),
            ],
        )
    }
}
pub(crate) fn proxy_allowed(case: &GeneratedCase) -> bool {
    case.riscv().any_scalar_access
        && case.all_instructions().all(|bytes| {
            let (memory, integer) = proxy_patterns(bytes.len() as u64);
            let value = bytes.iter().rev().fold(0, |v, b| (v << 8) | u64::from(*b));
            memory.iter().chain(integer).any(|(m, v)| value & m == *v)
        })
}

fn smt_csr_write(insn: &Expr, len: u64, csr: u64) -> Expr {
    if len != 4 {
        return Exp::Bool(false);
    }
    and(
        field(insn, 0xfff0_007f, (csr << 20) | 0x73),
        or(field(insn, 0x3000, 0x1000), and(not(field(insn, 0x3000, 0)), not(field(insn, 0xf_8000, 0)))),
    )
}

fn smt_scalar_access(insn: &Expr, len: u64) -> Expr {
    if len == 2 {
        return and(field(insn, 1, 0), not(field(insn, 0x6000, 0)));
    }
    let int_load = and(field(insn, 0x7f, 0x03), not(field(insn, 0x7000, 0x7000)));
    let fp_load = and(field(insn, 0x407f, 0x07), not(field(insn, 0x3000, 0)));
    let int_store = field(insn, 0x407f, 0x23);
    let fp_store = and(field(insn, 0x407f, 0x27), not(field(insn, 0x3000, 0)));
    let amo = or(field(insn, 0x607f, 0x202f), field(insn, 0x707f, 0x402f));
    or(or(or(int_load, fp_load), or(int_store, fp_store)), amo)
}

fn scalar<B: BV>(value: &Val<B>) -> Result<Expr, ExecError> {
    match value {
        Val::Struct(fields) if fields.len() == 1 => scalar(fields.values().next().unwrap()),
        Val::Guarded(g, arms) => Ok(ite(Exp::Var(*g), scalar(&arms.0)?, scalar(&arms.1)?)),
        _ => smt_value(value, SourceLoc::unknown()),
    }
}

fn priv_bits<B: BV>(val: &Val<B>, shared: &SharedState<B>, solver: &mut Solver<B>) -> Result<Expr, ExecError> {
    let mut result = bits64(2, 2);
    for (name, bits) in [("Machine", 3), ("Supervisor", 1), ("User", 0)] {
        let test = isla_lib::executor::samples::equal(val, &serde_json::json!({"enum":name}), shared, solver)?;
        result = ite(test, bits64(bits, 2), result);
    }
    solver.assert(not(eq(result.clone(), bits64(2, 2))));
    Ok(define(solver, Ty::BitVec(2), result))
}

impl<const XLEN: usize> RiscvIsa<XLEN> {
    pub(crate) fn bind_replay<B: BV>(
        &self,
        paths: &[&SamplePath<B>],
        context: ReplayContext,
        mode: EntryMode,
        shared: &SharedState<B>,
        solver: &mut Solver<B>,
    ) -> Result<ReplayPlan, ExecError> {
        let Some(config) = self.replay.as_deref() else { return Ok(Default::default()) };
        check_interruptible_query()?;
        let info = SourceLoc::unknown();
        let first = paths[0];
        let last = paths.last().unwrap();
        let wide = |e: Expr| if XLEN == 64 { e } else { Exp::ZeroExtend(32, e.into()) };
        let reg = |name: &str| paths.iter().find_map(|path| path.pre.get(name));
        let get = |name: &str| -> Result<Expr, ExecError> {
            if let Some(value) = context
                .prefix
                .or_else(|| context.suffix.filter(|_| reg(name).is_none()))
                .and_then(|s| s.pre_registers.get(name))
            {
                return Ok(word(sample::csr_value(value).map_err(|e| ExecError::Type(e, info))?));
            }
            Ok(reg(name).map(scalar).transpose()?.map(wide).unwrap_or_else(|| word(0)))
        };
        let fixed_priv = |v: &Value| -> Result<Expr, ExecError> {
            Ok(bits64(
                match sample::privilege(v).map_err(|e| ExecError::Type(e, info))? {
                    Privilege::User => 0,
                    Privilege::Supervisor => 1,
                    Privilege::Machine => 3,
                },
                2,
            ))
        };
        let privilege = if let Some(s) = context.prefix {
            fixed_priv(&s.pre_registers["cur_privilege"])?
        } else {
            priv_bits(&first.pre["cur_privilege"], shared, solver)?
        };
        if mode == EntryMode::S {
            solver.assert_eq(privilege.clone(), bits64(1, 2));
        }
        let mut pmp = Vec::new();
        let mut vectors = BTreeMap::new();
        if let Some(p) = &config.pmp {
            let fixed = context.prefix.or(context.suffix).filter(|s| s.pre_registers.contains_key("pmpcfg_n"));
            if let Some(anchor) = fixed {
                let entries =
                    sample::pmp_entries(&anchor.pre_registers, Some(p), XLEN).map_err(|e| ExecError::Type(e, info))?;
                for name in ["pmpcfg_n", "pmpaddr_n"] {
                    if let Some(val) = reg(name) {
                        let same =
                            isla_lib::executor::samples::equal(val, &anchor.pre_registers[name], shared, solver)?;
                        solver.assert(same);
                    }
                }
                pmp.extend(entries.iter().map(|e| (bits64(u64::from(e.cfg), 8), word(e.address))));
            } else if let Some(Val::Vector(cfg)) = reg("pmpcfg_n") {
                let addrs = match reg("pmpaddr_n") {
                    Some(Val::Vector(values)) => values.iter().map(scalar).collect::<Result<Vec<_>, _>>()?,
                    None => {
                        // 未读取地址数组的路径仍需要为硬件槽选择可安装的地址。
                        let values = (0..cfg.len())
                            .map(|_| Exp::Var(solver.declare_bitvector(XLEN as u32, info)))
                            .collect::<Vec<_>>();
                        vectors.insert(
                            "pmpaddr_n".to_owned(),
                            ReplayVector { struct_field: None, values: values.clone() },
                        );
                        values
                    }
                    _ => panic!("PMP 地址数组类型错误"),
                };
                assert!(cfg.len() >= p.entries && cfg.len() == addrs.len());
                for (c, a) in cfg.iter().zip(addrs) {
                    pmp.push((scalar(c)?, wide(a)));
                }
            } else if p.entries != 0 {
                // 未读取 PMP 数组的路径仍需由 SMT 求解完整硬件 PMP 配置，使 U/S 取指与 M→U 跳转语义与硬件复位一致。
                let addrs = match reg("pmpaddr_n") {
                    Some(Val::Vector(values)) => values.iter().map(scalar).collect::<Result<Vec<_>, _>>()?,
                    None => {
                        let values = (0..64)
                            .map(|i| {
                                if i < p.usable_entries {
                                    Exp::Var(solver.declare_bitvector(XLEN as u32, info))
                                } else {
                                    bits64(0, XLEN as u32)
                                }
                            })
                            .collect::<Vec<_>>();
                        vectors.insert(
                            "pmpaddr_n".to_owned(),
                            ReplayVector { struct_field: None, values: values.clone() },
                        );
                        values
                    }
                    _ => panic!("PMP 地址数组类型错误"),
                };
                assert!(addrs.len() >= p.entries);
                let cfgs =
                    (0..addrs.len())
                        .map(|i| {
                            if i < p.usable_entries {
                                Exp::Var(solver.declare_bitvector(8, info))
                            } else {
                                bits64(0, 8)
                            }
                        })
                        .collect::<Vec<_>>();
                vectors
                    .insert("pmpcfg_n".to_owned(), ReplayVector { struct_field: Some("bits"), values: cfgs.clone() });
                for (c, a) in cfgs.into_iter().zip(addrs) {
                    pmp.push((c, wide(a)));
                }
            }
        }
        let anchors = [context.prefix, context.suffix];
        let has_misa = reg("misa").is_some() || anchors.iter().flatten().any(|s| s.pre_registers.contains_key("misa"));
        let misa_reads = if has_misa && config.pmp.is_some() && XLEN == 64 {
            let mut preserved =
                Exp::Bool(anchors.iter().flatten().any(|s| s.checks.preserved_registers.contains("misa")));
            for path in paths {
                if let Some(write) = path.register_write_guards.get("misa") {
                    preserved = or(preserved, not(write.clone()));
                }
            }
            config.misa_reads(&get("misa")?, preserved)
        } else {
            [Exp::Bool(false), Exp::Bool(false)]
        };
        fn hardware_only<B: BV>(result: &Val<B>, shared: &SharedState<B>) -> Expr {
            match result {
                Val::Ctor(name, _) => {
                    Exp::Bool(sample::hardware_exception(&isla_lib::zencode::decode(shared.symtab.to_str(*name))))
                }
                Val::Guarded(guard, arms) => {
                    ite(Exp::Var(*guard), hardware_only(&arms.0, shared), hardware_only(&arms.1, shared))
                }
                _ => Exp::Bool(false),
            }
        }
        let state = State {
            hardware_only: if let Some(suffix) = context.suffix {
                Exp::Bool(matches!(
                    sample::expected_outcome(suffix, XLEN),
                    Ok(ExpectedOutcome::UnmodeledSailException { .. })
                ))
            } else if matches!(last.terminal, isla_lib::executor::samples::Terminal::SailException { .. }) {
                Exp::Bool(true)
            } else {
                hardware_only(&last.result, shared)
            },
            misa_reads,
            privilege: privilege.clone(),
            status: get("mstatus")?,
            satp: get("satp")?,
            menvcfg: get("menvcfg")?,
            pmp,
        };
        if mode == EntryMode::Mret {
            // 真实 mret 进入 S/U 态时硬件会清除 MPRV，联合求解直接排除 S/U 载荷携带 MPRV=1。
            solver.assert(or(eq(privilege.clone(), bits64(3, 2)), field(&state.status, MPRV, 0)));
        }
        let mut accesses = Vec::new();
        let mut instructions = Vec::new();
        let mut reject_fixed = false;
        let mut fixed = |sample: &Sample,
                         insns: &mut Vec<(Expr, u64, usize, Expr)>,
                         memory: &mut Vec<MemoryAccess>|
         -> Result<(), ExecError> {
            let bytes = sample::instruction_encoding(sample).map_err(|e| ExecError::Type(format!("{e:?}"), info))?;
            for cell in &sample.pre_memory {
                check_interruptible_query()?;
                if let Some(v) = cell.value {
                    memory.push((word(cell.address), bits64(v as u64, 8), Exp::Bool(true), true));
                }
            }
            let cur_priv =
                sample::privilege(&sample.pre_registers["cur_privilege"]).map_err(|e| ExecError::Type(e, info))?;
            let cur_status = sample
                .pre_registers
                .get("mstatus")
                .map(sample::csr_value)
                .transpose()
                .map_err(|e| ExecError::Type(e, info))?
                .unwrap_or(0);
            let has_u = sample
                .pre_registers
                .get("misa")
                .map(sample::csr_value)
                .transpose()
                .map_err(|e| ExecError::Type(e, info))?
                .is_none_or(|misa| misa & fuzz_support::misa_extension(b'U') != 0);
            let mut step_state = sample::ChainPrivState::new(cur_priv, cur_status, has_u, XLEN);
            let shadow = sample.shadow.as_ref();
            let steps = shadow.map_or(1, |s| s.chain_len());
            let trace = shadow.map_or(&[][..], |s| s.step_writes.as_slice());
            assert!(trace.is_empty() || trace.len() == steps, "链式提交记录长度错误");
            let final_bytes = sample.committed_bytes();
            for (index, b) in
                std::iter::once(&bytes).chain(shadow.into_iter().flat_map(|s| &s.chained_suffix)).enumerate()
            {
                if step_state.check_step(b).is_err() {
                    reject_fixed = true;
                }
                let priv_expr = bits64(
                    match step_state.privilege {
                        Privilege::User => 0,
                        Privilege::Supervisor => 1,
                        Privilege::Machine => 3,
                    },
                    2,
                );
                let n = b.iter().rev().fold(0, |v, b| (v << 8) | u64::from(*b));
                insns.push((word(n), b.len() as u64, memory.len(), priv_expr));
                let changes = if !trace.is_empty() {
                    &trace[index]
                } else if index + 1 == steps {
                    &final_bytes
                } else {
                    if step_state.advance(b, index + 1 < steps).is_err() {
                        reject_fixed = true;
                    }
                    continue;
                };
                for (&address, &byte) in changes {
                    check_interruptible_query()?;
                    memory.push((word(address), bits64(byte.into(), 8), Exp::Bool(true), false));
                }
                if step_state.advance(b, index + 1 < steps).is_err() {
                    reject_fixed = true;
                }
            }
            Ok(())
        };
        if let Some(prefix) = context.prefix {
            fixed(prefix, &mut instructions, &mut accesses)?;
        }
        let path_priv = match context.prefix {
            Some(s) if s.checks.written_registers.contains("cur_privilege") => {
                fixed_priv(&s.post_registers["cur_privilege"])?
            }
            _ => privilege.clone(),
        };
        for (index, path) in paths.iter().enumerate() {
            check_interruptible_query()?;
            // 桩只安装一次地址空间。链内改变翻译或权限控制的路径无法用该布局证明；
            // 末步写 satp 在下方按退出特权级与平台 WARL 约束精确放行（仅 M 态退出允许）。
            let is_last = index + 1 == paths.len() && context.suffix.is_none();
            for name in ["satp", "pmpcfg_n", "pmpaddr_n", "menvcfg", "cur_privilege"] {
                if is_last && matches!(name, "cur_privilege" | "satp") {
                    continue;
                }
                if let Some(guard) = path.register_write_guards.get(name) {
                    solver.assert(not(guard.clone()));
                }
            }
            let enc = &path.pre["$encoding"];
            let width = length_bits(enc, solver, info)?;
            let bits = scalar(enc)?;
            instructions.push((
                Exp::ZeroExtend(64 - width, bits.into()),
                u64::from(width / 8),
                accesses.len(),
                path_priv.clone(),
            ));
            accesses.extend(path.defined_accesses(solver)?);
        }
        if let Some(suffix) = context.suffix {
            fixed(suffix, &mut instructions, &mut accesses)?;
        }
        let mut pc = get("PC")?;
        if let Some(address) = config.harness.payload_addr {
            solver.assert_eq(pc, word(address));
            pc = word(address);
        }
        let mut fetches = Vec::new();
        let mut proxy = Exp::Bool(XLEN == 64 && mode == EntryMode::Mprv);
        let mut scalar_access = Exp::Bool(false);
        let total_insns = instructions.len();
        if reject_fixed || context.prefix.is_some_and(|p| p.checks.written_registers.contains("satp")) {
            solver.assert(Exp::Bool(false));
        }
        let mut tainted_mstatus = Exp::Bool(false);
        let mut tainted_sstatus = Exp::Bool(false);
        for (index, (insn, len, at, step_priv)) in instructions.into_iter().enumerate() {
            if tainted_mstatus != Exp::Bool(false) || tainted_sstatus != Exp::Bool(false) {
                let is_mret = if len == 4 { eq(insn.clone(), word(0x3020_0073)) } else { Exp::Bool(false) };
                let is_sret = if len == 4 { eq(insn.clone(), word(0x1020_0073)) } else { Exp::Bool(false) };
                let is_m_scalar = and(eq(step_priv.clone(), bits64(3, 2)), smt_scalar_access(&insn, len));
                solver.assert(not(or(
                    and(tainted_mstatus.clone(), or(or(is_mret, is_sret.clone()), is_m_scalar)),
                    and(tainted_sstatus.clone(), is_sret),
                )));
            }
            if index + 1 < total_insns {
                tainted_mstatus = define(solver, Ty::Bool, or(tainted_mstatus, smt_csr_write(&insn, len, 0x300)));
                tainted_sstatus = define(solver, Ty::Bool, or(tainted_sstatus, smt_csr_write(&insn, len, 0x100)));
            }
            let (memory, integer) = proxy_patterns(len);
            let matches = |(m, v): &(u64, u64)| field(&insn, *m, *v);
            let access = memory.iter().map(matches).fold(Exp::Bool(false), or);
            scalar_access = or(scalar_access, access.clone());
            proxy = and(proxy, integer.iter().map(matches).fold(access, or));
            fetches.push((pc.clone(), len, at, step_priv));
            pc = plus(&pc, len);
        }
        let (retired, post, next): (Expr, Expr, Expr) = if let Some(suffix) = context.suffix {
            let retired = suffix.result["ctor"] == "Retire_Success";
            if retired {
                (
                    Exp::Bool(true),
                    fixed_priv(&suffix.post_registers["cur_privilege"])?,
                    word(sample::bits(&suffix.post_registers["nextPC"], XLEN).map_err(|e| ExecError::Type(e, info))?),
                )
            } else {
                let trap_priv = if suffix.checks.written_registers.contains("cur_privilege") {
                    fixed_priv(&suffix.post_registers["cur_privilege"])?
                } else {
                    fixed_priv(&suffix.pre_registers["cur_privilege"])?
                };
                (Exp::Bool(false), trap_priv, pc)
            }
        } else {
            let retired = crate::isarch::samples::retirement(&last.result, shared, self, solver)?;
            let after = |name: &str, e: Expr, before: Expr| match last.register_write_guards.get(name) {
                Some(g) => ite(g.clone(), e, before),
                None => e,
            };
            let post = match last.post.get("cur_privilege") {
                Some(v) => after("cur_privilege", priv_bits(v, shared, solver)?, path_priv.clone()),
                None => path_priv.clone(),
            };
            let next = match last.post.get("nextPC") {
                Some(v)
                    if !(context.prefix.is_some()
                        && matches!(last.pre.get("PC"), Some(Val::Bits(_)))
                        && last.pre.get("nextPC") == Some(v)) =>
                {
                    after("nextPC", wide(scalar(v)?), pc)
                }
                _ => pc,
            };
            (retired, post, next)
        };
        proxy = define(
            solver,
            Ty::Bool,
            and(and(proxy, scalar_access), or(not(retired.clone()), eq(post.clone(), privilege))),
        );
        if let Some(suffix) = context.suffix {
            if suffix.checks.written_registers.contains("satp") {
                let exit_is_machine = or(proxy.clone(), eq(post.clone(), bits64(3, 2)));
                solver.assert(exit_is_machine);
                let installable = suffix
                    .post_registers
                    .get("satp")
                    .and_then(|v| sample::csr_value(v).ok())
                    .is_some_and(|post_satp| satp_installable(config, post_satp));
                if !installable {
                    solver.assert(Exp::Bool(false));
                }
            }
        } else if let Some(satp_guard) = last.register_write_guards.get("satp") {
            if *satp_guard != Exp::Bool(false) {
                let exit_is_machine = or(proxy.clone(), eq(post.clone(), bits64(3, 2)));
                solver.assert(or(not(satp_guard.clone()), exit_is_machine));
                match last.post.get("satp") {
                    Some(post_satp) => {
                        let post_satp = wide(scalar(post_satp)?);
                        solver.assert(or(not(satp_guard.clone()), satp_valid(config, &post_satp)));
                    }
                    None => solver.assert(not(satp_guard.clone())),
                }
            }
        }
        let mut plan = state.constrain(config, solver, &accesses, proxy, &fetches, post, retired, next)?;
        for fixed in [context.prefix, context.suffix].into_iter().flatten() {
            if fixed.shadow.as_ref().is_some_and(|s| s.is_chained() && s.step_writes.is_empty()) {
                for (active, slot, _) in &plan.slots {
                    for a in &fixed.checks.written_memory {
                        check_interruptible_query()?;
                        solver.assert(not(and(active.clone(), eq(slot.clone(), word(a & !7)))));
                    }
                }
            }
        }
        if let Some(prefix) = context.prefix {
            // 本步与前缀的连接点使用前缀写后的值，链的初值仍由前缀保留。
            for (_, address, value) in &mut plan.slots {
                for cell in prefix.post_memory.iter().filter(|c| prefix.checks.written_memory.contains(&c.address)) {
                    check_interruptible_query()?;
                    let shift = (cell.address & 7) * 8;
                    let data = word(u64::from(cell.value.unwrap()) << shift);
                    let updated = Exp::Bvor(mask(value, !(255 << shift)).into(), data.into());
                    *value = define(
                        solver,
                        Ty::BitVec(64),
                        ite(eq(address.clone(), word(cell.address & !7)), updated, value.clone()),
                    );
                }
            }
        }
        check_interruptible_query()?;
        plan.vectors = vectors;
        Ok(plan)
    }
}
