//! RISC-V 各平台共用的寄存器装载、现场保存和载荷取证。
pub(super) use crate::isarch::isa::riscv::sample::instruction_csr;
use crate::isarch::isa::{
    riscv::{
        fuzz_support::{misa_extension, uses_float},
        replay,
        sample::{
            bits, check_harness_controls, csr_value, integer, is_canonical, leaf_physical_address,
            pmp_allows_m_harness_read, pmp_allows_m_instruction_fetch, pmp_allows_s_access,
            pmp_allows_s_instruction_fetch, pte_address, pte_ppn, register_index, CSR_REGISTERS,
        },
        vector::{poststate_elements, uses_vector, vector_bytes, VectorCheck},
        EntryMode, Pmp, RiscvPte,
    },
    CaseGenerationError, ExpectedOutcome, GeneratedCase, MemoryWrite, Privilege,
};
use std::fmt::Write;

pub(super) const RETIRED: u64 = 64;
pub(super) const TRAP_BASE: u64 = 128;
pub(super) const INTERRUPT_BASE: u64 = 192;
pub(super) const FAILURES: &[(&str, u64)] = &[
    ("init", 65),
    ("observation", 66),
    ("unknown", 67),
    ("rd", 68),
    ("memory", 69),
    ("floating", 70),
    ("vector", 71),
    ("csr", 72),
    ("tval", 73),
    ("next_pc", 74),
    ("cause", 75),
    ("witness", 76),
    ("privilege", 77),
];
// x0..x31、mstatus 与检查标记各占一个 XLEN 槽。
pub(super) const RV32_SNAPSHOT_BYTES: u64 = 34 * 4;
pub(super) const MPRV: u64 = 1 << 17;

pub(in crate::isarch::fuzz) struct Harness {
    pub init: String,
    pub payload: String,
    pub fallthrough: String,
    pub capture: String,
    pub checks: String,
    pub data: String,
    pub snapshot: String,
}

fn payload(case: &GeneratedCase) -> String {
    let comment = case.display_comment.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut out = match case.instruction_bytes.as_slice() {
        [a, b] => format!("    .2byte {:#06x} # {comment}\n", u16::from_le_bytes([*a, *b])),
        [a, b, c, d] => format!("    .4byte {:#010x} # {comment}\n", u32::from_le_bytes([*a, *b, *c, *d])),
        _ => unreachable!("机器码宽度必须已通过认证"),
    };
    for insn in &case.chained_suffix {
        match insn.as_slice() {
            [a, b] => writeln!(out, "    .2byte {:#06x} # chained", u16::from_le_bytes([*a, *b])).unwrap(),
            [a, b, c, d] => {
                writeln!(out, "    .4byte {:#010x} # chained", u32::from_le_bytes([*a, *b, *c, *d])).unwrap()
            }
            _ => unreachable!("链式指令宽度必须已通过认证"),
        }
    }
    out
}

pub(in crate::isarch) fn branch_target(case: &GeneratedCase) -> Option<u64> {
    let sys = case.riscv();
    let payload_len = case.payload_len();
    let width = case.instruction_bytes.len();
    let next_pc = match case.expected {
        ExpectedOutcome::Retired { next_pc, .. } => next_pc,
        ExpectedOutcome::UnmodeledSailException { .. } => {
            // 双侧都可能走顺序或跳转出口。只布置落点，分支条件交给硬件。
            let mut word = match case.instruction_bytes.as_slice() {
                [a, b] => u32::from(u16::from_le_bytes([*a, *b])),
                [a, b, c, d] => u32::from_le_bytes([*a, *b, *c, *d]),
                _ => unreachable!("指令宽度已校验"),
            };
            let register = |rs| if rs == 0 { 0 } else { sys.registers[&format!("x{rs}")] };
            let target = if width == 4 && word & 127 == 0x67 {
                register((word >> 15) & 31).wrapping_add_signed(i64::from((word as i32) >> 20)) & !1
            } else if width == 2 && word & 0xe07f == 0x8002 && word & 0xf80 != 0 {
                register((word >> 7) & 31) & !1
            } else {
                if width == 2 && sys.replay.xlen == 32 && word & 0xe003 == 0x2001 {
                    word |= 0x8000; // C.JAL 与 C.J 的立即数布局相同。
                }
                super::elf::direct_target(sys.pc, word, width).expect("间接跳转已处理")?
            };
            target & (u64::MAX >> (64 - sys.replay.xlen))
        }
        _ => return None,
    };
    (next_pc != sys.pc.wrapping_add(payload_len)).then_some(next_pc)
}

/// 识别顺序退休的条件分支（B-type / C.BEQZ / C.BNEZ）的未成立跳转目标虚拟地址。
pub(in crate::isarch) fn untaken_branch_target(case: &GeneratedCase) -> Option<u64> {
    let sys = case.riscv();
    let last_bytes = case.last_instruction_bytes();
    let last_pc = case.last_instruction_pc(sys.pc);
    let width = last_bytes.len();
    let seq_next = sys.pc.wrapping_add(case.payload_len());
    let ExpectedOutcome::Retired { next_pc, .. } = case.expected else {
        return None;
    };
    if next_pc != seq_next {
        return None;
    }
    let word = match last_bytes {
        [a, b] => {
            let w = u32::from(u16::from_le_bytes([*a, *b]));
            if !matches!((w & 3, w >> 13), (1, 6 | 7)) {
                return None;
            }
            w
        }
        [a, b, c, d] => {
            let w = u32::from_le_bytes([*a, *b, *c, *d]);
            if w & 0x7f != 0x63 {
                return None;
            }
            w
        }
        _ => return None,
    };
    let target = super::elf::direct_target(last_pc, word, width).ok().flatten()?;
    let masked = target & (u64::MAX >> (64 - sys.replay.xlen));
    let misa = sys.csrs.get("misa").copied().unwrap_or_else(|| {
        let init = sys.replay.csr_init.get("misa").expect("回放平台必须提供 misa 初值");
        if init.is_object() {
            ["dut", "reference"]
                .into_iter()
                .fold(u64::MAX, |bits, side| bits & integer(&init[side]).expect("misa 初值必须可具体化"))
        } else {
            integer(init).expect("misa 初值必须可具体化")
        }
    });
    let alignment = if misa & misa_extension(b'C') != 0 { 2 } else { 4 };
    (masked != seq_next && masked % alignment == 0).then_some(masked)
}

pub(super) fn hardware_float(case: &GeneratedCase) -> bool {
    let sys = case.riscv();
    sys.replay.xlen == 64
        && sys.status & 0x6000 != 0
        && matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. })
}

fn trap_source(privilege: Privilege) -> u64 {
    match privilege {
        Privilege::Machine => 3,
        Privilege::Supervisor => 1,
        Privilege::User => 0,
    }
}

pub(super) fn mstatus_after_mret(status: u64) -> u64 {
    // 入口 mret 恢复 MIE、置 MPIE，进入 S/U 态时清除 MPP 和 MPRV。
    (status & !((3 << 11) | (1 << 3) | MPRV)) | ((status >> 4) & 8) | (1 << 7)
}

pub(super) fn mstatus_after_ecall(status: u64, source: Privilege, set_mask: u64) -> u64 {
    // 取证 ecall 将原 MIE 压入 MPIE，清 MIE，记录来源特权级，并置平台要求的位。
    let mie = status & (1 << 3);
    (status & !((3 << 11) | (1 << 7) | (1 << 3))) | (trap_source(source) << 11) | (mie << 4) | set_mask
}

#[derive(Clone, Copy)]
enum Landing {
    Ecall(u64),
    FetchFault(u64),
}

// MPRV 只改变数据访问权限，代理执行载荷的仍是 M 态。
pub(in crate::isarch::fuzz::platform) fn payload_privilege(case: &GeneratedCase, mode: EntryMode) -> Privilege {
    let sys = case.riscv();
    if sys.privilege == Privilege::Machine {
        return Privilege::Machine;
    }
    let end_privilege = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        ExpectedOutcome::SyncTrap { source_privilege, .. } => source_privilege,
        _ => sys.privilege,
    };
    let mprv_proxy = sys.replay.xlen == 64
        && mode == EntryMode::Mprv
        && replay::proxy_allowed(case)
        && end_privilege == sys.privilege;
    if mprv_proxy {
        Privilege::Machine
    } else {
        sys.privilege
    }
}

/// 载荷同步陷入时硬件写入 `mstatus.MPP` 的实际来源特权级：
/// - `MPRV` 代理下硬件始终在 M 态执行载荷，`MPP = Machine`；
/// - 其余情况下（含链式序列中途经 `mret`/`sret` 切换特权级后在末步陷入），取末步真实执行特权级。
pub(in crate::isarch::fuzz::platform) fn trap_source_privilege(case: &GeneratedCase, mode: EntryMode) -> Privilege {
    let sys = case.riscv();
    let entry_priv = payload_privilege(case, mode);
    if sys.privilege != Privilege::Machine && entry_priv == Privilege::Machine {
        return Privilege::Machine;
    }
    match case.expected {
        ExpectedOutcome::SyncTrap { source_privilege, .. } => source_privilege,
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        _ => entry_priv,
    }
}

pub(in crate::isarch::fuzz::platform) fn entry_mode_label(case: &GeneratedCase, mode: EntryMode) -> &'static str {
    let sys = case.riscv();
    if payload_privilege(case, mode) != Privilege::Machine {
        "mret"
    } else if sys.privilege != Privilege::Machine {
        "mprv"
    } else {
        "direct"
    }
}

fn prepare_memory(
    case: &GeneratedCase,
    mode: EntryMode,
) -> Result<(&[MemoryWrite], Option<Landing>, Option<(u64, Vec<u8>)>), CaseGenerationError> {
    let sys = case.riscv();
    let writes = &case.memory_writes;
    let pmp = sys.replay.pmp.as_ref();
    let source = payload_privilege(case, mode);
    replay::validate_state(&sys.replay, sys.satp, sys.status, &sys.pmp_entries)?;
    if mode == EntryMode::Mret && sys.privilege != Privilege::Machine && sys.status & MPRV != 0 {
        return Err(CaseGenerationError::UnobservableState("入口改变 mstatus.MPRV/MPP 有效数据特权级".into()));
    }
    replay::entry_status(sys, source)?;
    let pc = replay::validate_payload(case, source)?;
    if let ExpectedOutcome::Retired { post_privilege, next_pc, .. } = case.expected {
        let exit = if source != sys.privilege { source } else { post_privilege };
        if next_pc == pc {
            replay::validate_fetch(
                &sys.replay,
                &sys.pmp_entries,
                sys.satp,
                sys.menvcfg,
                exit,
                pc,
                4,
                writes,
                replay::FetchStage::Exit,
            )?;
        }
    }
    let landing = branch_landing(case, writes)?;
    let untaken_shadow = if landing.is_none() { untaken_shadow_landing(case, writes, pmp) } else { None };
    Ok((writes, landing, untaken_shadow))
}

pub(super) fn landing_write(case: &GeneratedCase, mode: EntryMode) -> Result<Option<u64>, CaseGenerationError> {
    Ok(match prepare_memory(case, mode)?.1 {
        Some(Landing::Ecall(address)) => Some(address),
        _ => None,
    })
}

pub(in crate::isarch) fn untaken_shadow_write(
    case: &GeneratedCase,
    mode: EntryMode,
) -> Result<Option<(u64, Vec<u8>)>, CaseGenerationError> {
    Ok(prepare_memory(case, mode)?.2)
}

fn untaken_shadow_landing(case: &GeneratedCase, writes: &[MemoryWrite], pmp: Option<&Pmp>) -> Option<(u64, Vec<u8>)> {
    if case.target_shadow.is_empty() {
        return None;
    }
    let target = untaken_branch_target(case)?;
    let sys = case.riscv();
    let ExpectedOutcome::Retired { post_privilege, .. } = case.expected else {
        return None;
    };
    let mut bytes: Vec<u8> = case.target_shadow.iter().flat_map(|insn| insn.iter().copied()).collect();
    if bytes.is_empty() || bytes.len() % 2 != 0 {
        return None;
    }
    // 末尾追加 ebreak：若硬件分支误跳转未撤回而真实进入预测目标，trap_handler 因 mepc != payload_ins 立即判 fail_observation。
    bytes.extend_from_slice(&0x0010_0073u32.to_le_bytes());
    let total_len = bytes.len() as u64;
    let mut physical_address = target;
    if post_privilege != Privilege::Machine && sys.satp >> 60 != 0 {
        if (target & !0xfff) != (target.checked_add(total_len - 1)? & !0xfff) {
            return None;
        }
        let levels = match sys.satp >> 60 {
            8 => 3,
            9 => 4,
            _ => return None,
        };
        let paging = sys.replay.paging.as_ref()?;
        if !is_canonical(target, 12 + 9 * levels) {
            return None;
        }
        let mut table = (sys.satp & ((1 << 44) - 1)) << 12;
        let mut translated_leaf = None;
        for level in (0..levels).rev() {
            let pte_pa = pte_address(table, target, level);
            if !sys.replay.region(pte_pa, 8).is_some_and(|region| region.is_ram())
                || pmp.is_some_and(|pmp| {
                    !pmp_allows_s_access(&sys.pmp_entries, pmp.address_bits, pmp.grain, pte_pa, 8, 1)
                })
            {
                return None;
            }
            let pte = RiscvPte { bits: writes.iter().find(|word| word.address == pte_pa)?.expected_value };
            let (invalid, nonleaf) = paging.pte_kind(&pte, level, sys.menvcfg);
            if invalid || (nonleaf && level == 0) {
                return None;
            }
            if nonleaf {
                table = pte_ppn(&pte) << 12;
                continue;
            }
            let user = pte.bits & (1 << 4) != 0;
            if !pte.has_execute() || user != (post_privilege == Privilege::User) || pte.bits & (1 << 6) == 0 {
                return None;
            }
            translated_leaf = leaf_physical_address(&pte, target, level);
            break;
        }
        physical_address = translated_leaf?;
    }
    let end = physical_address.checked_add(total_len)?;
    let region = sys.replay.region(physical_address, total_len)?;
    if !region.is_ram() || !region.attributes.executable {
        return None;
    }
    let pmp_ok = sys.pmp_entries.is_empty()
        || pmp.is_none_or(|pmp| {
            if post_privilege == Privilege::Machine {
                pmp_allows_m_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
            } else {
                pmp_allows_s_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
            }
        });
    if !pmp_ok {
        return None;
    }
    let reserved = sys.replay.harness.reserved;
    let outside_reserved = end <= reserved[0] || physical_address >= reserved[1];
    // 未分页近分支目标若落在 .text.init 之后、payload_ins 之前的固定空洞内亦可装载，随后由 elf::verify 严格排除与任何 ELF 节重叠。
    let prelude_bytes = case.prelude.iter().map(|insn| insn.len() as u64).sum();
    let in_pre_payload_gap =
        physical_address >= reserved[0].saturating_add(0x700) && end <= sys.pc.saturating_sub(prelude_bytes);
    if (!outside_reserved && !in_pre_payload_gap)
        || writes.iter().any(|word| physical_address < word.address + 8 && end > word.address)
    {
        return None;
    }
    Some((physical_address, bytes))
}

fn branch_landing(case: &GeneratedCase, writes: &[MemoryWrite]) -> Result<Option<Landing>, CaseGenerationError> {
    let Some(target) = branch_target(case) else { return Ok(None) };
    let sys = case.riscv();
    let post_privilege = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        ExpectedOutcome::UnmodeledSailException { .. } => sys.privilege,
        _ => unreachable!(),
    };
    let error = || CaseGenerationError::UnplaceableBranchTarget(target);
    let reserved = sys.replay.harness.reserved;
    if target & 1 != 0 || (sys.pc..sys.pc + case.payload_len()).contains(&target) {
        return Err(error());
    }
    let (outcome, _) = replay::validate_fetch(
        &sys.replay,
        &sys.pmp_entries,
        sys.satp,
        sys.menvcfg,
        post_privilege,
        target,
        4,
        writes,
        replay::FetchStage::Landing,
    )
    .map_err(|_| error())?;
    let physical_address = match outcome {
        replay::FetchOutcome::Executable(address) => address,
        replay::FetchOutcome::Fault(cause) => return Ok(Some(Landing::FetchFault(cause))),
    };
    let end = physical_address.checked_add(4).ok_or_else(error)?;
    let region = sys.replay.region(physical_address, 4).ok_or_else(error)?;
    let shadow_len = case.fallthrough_shadow.iter().map(|i| i.len() as u64).sum::<u64>();
    if !region.is_ram()
        || (physical_address < sys.pc + case.payload_len() + shadow_len + 4 && end > sys.pc)
        // 双侧回放的近跳转可落在 ELF 节间空隙，链接后由 elf::verify 排除与任何节重叠。
        || (physical_address < reserved[1]
            && end > reserved[0]
            && !matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }))
        || writes.iter().any(|word| physical_address < word.address + 8 && end > word.address)
    {
        return Err(error());
    }
    Ok(Some(Landing::Ecall(physical_address)))
}

pub(in crate::isarch::fuzz) fn prepare(
    case: &GeneratedCase,
    mode: EntryMode,
    vlen: Option<u32>,
    atomics: bool,
) -> Result<Harness, CaseGenerationError> {
    let sys = case.riscv();
    let unobservable = |name: &str| CaseGenerationError::UnobservableState(name.into());
    if let Some(checks) = case.expected.checks() {
        check_harness_controls(&checks.nondeterministic_registers)?;
    }
    let xlen = sys.replay.xlen;
    let rv32 = xlen == 32;
    let (load, store, directive, slot) = match xlen {
        32 => ("lw", "sw", ".word", 4u32),
        64 => ("ld", "sd", ".dword", 8),
        _ => unreachable!("非法 XLEN"),
    };
    let status_offset = 32 * slot;
    let witness_offset = 33 * slot;
    let mask = u64::MAX >> (64 - xlen);
    let snapshot_gprs = format!(
        r"
    csrrw t0, mscratch, t0
    .irp reg,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    {store} x\reg, ({slot} * \reg)(t0)
    .endr
    csrr t1, mscratch
    {store} t1, {}(t0)
    csrr t1, mstatus
    {store} t1, {status_offset}(t0)
",
        5 * slot
    );
    let any_vector = case.all_instructions().any(uses_vector);
    let any_float = case
        .all_instructions()
        .chain(case.prelude.iter().map(Vec::as_slice))
        .any(|b| uses_float(b, instruction_csr(b), xlen));
    let csrs: Vec<(u16, bool)> = case.all_instructions().filter_map(instruction_csr).collect();
    if rv32 && (sys.vector.is_some() || any_float) {
        return Err(unobservable("RV32IMC 测试桩无法装载该扩展"));
    }
    for &(address, write) in &csrs {
        let min_priv = (address >> 8) & 3;
        if matches!(case.expected, ExpectedOutcome::Retired { .. })
            && (u64::from(min_priv) > trap_source(sys.privilege) || write && address >> 10 == 3)
        {
            return Err(unobservable("CSR 的特权级或只读属性"));
        }
        let resource = match address {
            0x340 => Some("mscratch"),
            0x140 => Some("sscratch"),
            0x105 if write && sys.csrs.get("medeleg").copied().unwrap_or(0) != 0 => Some("stvec"),
            0x305 if write => Some("mtvec"),
            0x3a0..=0x3ef if write => Some("PMP"),
            0x300 | 0x100
                if write
                    && sys
                        .post_values
                        .get("mstatus")
                        .map(csr_value)
                        .transpose()?
                        .is_some_and(|value| (value ^ sys.status) & (MPRV | (3 << 11)) != 0) =>
            {
                Some("mstatus.MPRV/MPP")
            }
            _ => None,
        };
        if let Some(resource) = resource {
            return Err(unobservable(resource));
        }
    }
    let atomic_words: Vec<u32> = case
        .all_instructions()
        .filter_map(|b| match b {
            [a, b, c, d] if a & 127 == 0x2f => Some(u32::from_le_bytes([*a, *b, *c, *d])),
            _ => None,
        })
        .collect();
    let mut has_lr = false;
    let expects_standalone_sc_write =
        case.chained_suffix.is_empty() && case.memory_writes.iter().any(|w| w.value != w.expected_value);
    for &word in &atomic_words {
        if !atomics {
            return Err(unobservable("原子扩展"));
        }
        match word >> 27 {
            2 => has_lr = true,
            3 if sys.reservation_valid != Some(false) || has_lr || expects_standalone_sc_write => {
                return Err(CaseGenerationError::UnloadableReservation);
            }
            _ => (),
        }
    }
    if any_vector && sys.vector.is_none() {
        return Err(unobservable("向量前态"));
    }
    if let Some(vector) = &sys.vector {
        if Some(vector.vlen_bits) != vlen {
            return Err(unobservable("向量 VLEN"));
        }
    }
    if matches!(case.expected, ExpectedOutcome::WaitForEvent) {
        return Err(unobservable("等待事件"));
    }
    let post_privilege = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        ExpectedOutcome::SyncTrap { source_privilege, .. } => source_privilege,
        _ => sys.privilege,
    };
    let source_priv = payload_privilege(case, mode);
    let trap_priv = trap_source_privilege(case, mode);
    let uses_mret = source_priv != Privilege::Machine;
    let mprv_proxy = sys.privilege != Privilege::Machine && !uses_mret;
    if mode == EntryMode::S && sys.privilege != Privilege::Supervisor {
        return Err(unobservable("S 态入口的特权级"));
    }
    let [start, end] = sys.replay.harness.reserved;
    if sys.pc < start || sys.pc >= end || sys.pc - start > 0xffffe {
        return Err(unobservable("测试桩入口跳转距离"));
    }
    if let Some(pmp) = &sys.replay.pmp {
        for word in &case.memory_writes {
            if !sys.pmp_entries.is_empty()
                && !pmp_allows_m_harness_read(
                    &sys.pmp_entries,
                    pmp.address_bits,
                    pmp.grain,
                    word.address,
                    word.address + 8,
                )
            {
                return Err(unobservable("锁定 PMP 阻止内存后态取证"));
            }
        }
    }

    let exit_privilege = if mprv_proxy { Privilege::Machine } else { post_privilege };
    let writes_register =
        |name: &str| case.expected.checks().is_some_and(|checks| checks.written_registers.contains(name));
    if writes_register("satp") {
        if exit_privilege != Privilege::Machine {
            return Err(unobservable("satp"));
        }
        let post_satp = csr_value(sys.post_values.get("satp").ok_or_else(|| unobservable("satp"))?)? & mask;
        if !replay::satp_installable(&sys.replay, post_satp) {
            return Err(unobservable("satp"));
        }
    }

    let (writes, landing, untaken_shadow) = prepare_memory(case, mode)?;
    let supervisor = sys.privilege != Privilege::Machine || post_privilege != Privilege::Machine;
    let exit_ecall_cause = 8 + trap_source(exit_privilege);
    let hardware_only = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
    let trap_mask = if hardware_only {
        u64::MAX
    } else {
        case.expected.trap_cause().map_or(0, |cause| 1u64 << cause)
            | (1u64 << exit_ecall_cause)
            | match landing {
                Some(Landing::FetchFault(cause)) => 1 << cause,
                _ => 0,
            }
    };
    let checked_csr = |number| csrs.iter().any(|&(address, _)| number == address);
    let writes_csr = |number| csrs.iter().any(|&(address, write)| address == number && write);
    let mret = case.all_instructions().any(|b| b == [0x73, 0, 0x20, 0x30]);
    let xret = mret || case.all_instructions().any(|b| b == [0x73, 0, 0x20, 0x10]);
    if rv32 && mret {
        // 用 mret 进入 U 态会覆盖载荷自身依赖的 mepc。
        let mepc = *sys.csrs.get("mepc").ok_or_else(|| unobservable("mepc"))?;
        if uses_mret
            || mepc > mask
            || mepc & 1 != 0
            || matches!(case.expected, ExpectedOutcome::Retired { next_pc, .. } if next_pc != mepc)
        {
            return Err(unobservable("MRET 的 mepc 前态"));
        }
    }
    let mut misa_mask = (3 << (xlen - 2)) | misa_extension(b'I') | misa_extension(b'E');
    if supervisor || xret || sys.status & MPRV != 0 {
        misa_mask |= misa_extension(b'S') | misa_extension(b'U');
    }
    if any_vector {
        misa_mask |= misa_extension(b'V');
    }
    if any_float {
        misa_mask |= misa_extension(b'F');
    }
    if !atomic_words.is_empty() {
        misa_mask |= misa_extension(b'A');
    }
    for insn in case.all_instructions().chain(case.prelude.iter().map(Vec::as_slice)) {
        match insn {
            [_, _] => misa_mask |= misa_extension(b'C'),
            [a, b, _, d] => match a & 127 {
                0x33 | 0x3b if d >> 1 == 1 => misa_mask |= misa_extension(b'M'),
                0x63 | 0x67 | 0x6f => misa_mask |= misa_extension(b'C'),
                0x07 | 0x27 if (b >> 4) & 7 == 3 => misa_mask |= misa_extension(b'D'),
                0x53 => {
                    misa_mask |= misa_extension(b'F');
                    if (d >> 1) & 3 == 1 {
                        misa_mask |= misa_extension(b'D');
                    }
                }
                _ => (),
            },
            _ => unreachable!("机器码宽度必须已通过认证"),
        }
    }
    if xret || checked_csr(0x341) || checked_csr(0x141) {
        misa_mask |= misa_extension(b'C');
    }
    const MIDELEG_VS_HARDWIRED_ONE: u64 = 0x1444;
    let h_bit = misa_extension(b'H');
    let derive_mideleg_hardwired = |hw_h: [bool; 2], sample_h: bool| match (hw_h[0], hw_h[1], sample_h) {
        (a, b, s) if a == b && a == s => Some(0u64),
        (true, true, false) => Some(MIDELEG_VS_HARDWIRED_ONE),
        _ => None,
    };
    let writable_misa = sys.replay.writable_misa_mask;
    let mut misa_switch = None;
    let mut misa_fixed_difference = false;
    let (mideleg_init_hardwired_one, mideleg_check_hardwired_one) = if let Some(&sample_misa) = sys.csrs.get("misa") {
        // 可写 misa 在 F=0 时会清零 D，即使载荷不使用浮点也无法装载该前态。
        if writable_misa != 0 && sample_misa & (misa_extension(b'D') | misa_extension(b'F')) == misa_extension(b'D') {
            return Err(unobservable("misa"));
        }
        let capability = sys.replay.csr_init.get("misa").ok_or_else(|| unobservable("misa"))?;
        let mask = if checked_csr(0x301) || writes_register("misa") { u64::MAX } else { misa_mask };
        let values = if let Some(sides) = capability.as_object() {
            [sides.get("dut"), sides.get("reference")]
        } else {
            [Some(capability); 2]
        };
        let sample_has_h = sample_misa & h_bit != 0;
        let mut reset_h_sides = [false; 2];
        let mut exec_h_sides = [false; 2];
        for (side_idx, value) in values.into_iter().enumerate() {
            let actual = integer(value.ok_or_else(|| unobservable("misa"))?)?;
            let difference = actual ^ sample_misa;
            if difference & mask & !writable_misa != 0 {
                return Err(unobservable("misa"));
            }
            misa_fixed_difference |= difference & !writable_misa != 0;
            if difference & writable_misa != 0 {
                misa_switch = Some(sample_misa & writable_misa);
            }
            let effective_actual = (actual & !writable_misa) | (sample_misa & writable_misa);
            reset_h_sides[side_idx] = actual & h_bit != 0;
            exec_h_sides[side_idx] = effective_actual & h_bit != 0;
        }
        let init_hw = derive_mideleg_hardwired(exec_h_sides, sample_has_h);
        // check_result 在读取 0x303 前已将 misa 恢复为 reset_misa。
        let check_hw =
            derive_mideleg_hardwired(if misa_switch.is_some() { reset_h_sides } else { exec_h_sides }, sample_has_h);
        (init_hw, check_hw)
    } else {
        // 样本缺省 misa 时不走 misa_switch，直接从平台 csr_init.misa 推导双侧硬件 H 位（按无 H 样本口径）。
        let hw = sys.replay.csr_init.get("misa").and_then(|capability| {
            let values = if let Some(sides) = capability.as_object() {
                [sides.get("dut"), sides.get("reference")]
            } else {
                [Some(capability); 2]
            };
            let side0 = integer(values[0]?).ok()?;
            let side1 = integer(values[1]?).ok()?;
            derive_mideleg_hardwired([side0 & h_bit != 0, side1 & h_bit != 0], false)
        });
        (hw, hw)
    };
    if (mideleg_init_hardwired_one != Some(0) || mideleg_check_hardwired_one != Some(0))
        && (checked_csr(0x303) || writes_register("mideleg"))
    {
        return Err(unobservable("mideleg"));
    }
    let post_status = if writes_csr(0x300) || writes_csr(0x100) {
        sys.post_values.get("mstatus").map(csr_value).transpose()?.unwrap_or(sys.status)
    } else {
        sys.status
    };
    let interrupt_enabled = (sys.status | post_status) & (1 << 3) != 0 || supervisor || xret;
    let mut csr_setup = String::new();
    let mut loaded_csrs = std::collections::BTreeSet::from(["mstatus", "misa"]);
    let has_s = !rv32 || sys.csrs.get("misa").is_some_and(|value| value & misa_extension(b'S') != 0);
    if has_s {
        loaded_csrs.extend(["satp", "sstatus"]);
    }
    let preserved = |name: &str| {
        case.expected.checks().is_some_and(|checks| {
            checks.preserved_registers.contains(name) && !checks.nondeterministic_registers.contains(name)
        })
    };
    for (name, number, csr_mask) in [
        ("medeleg", 0x302, sys.replay.harness.medeleg_mask()),
        ("mideleg", 0x303, sys.replay.harness.mideleg_mask()),
        ("mie", 0x304, sys.replay.harness.mie_mask()),
        ("misa", 0x301, u64::MAX),
    ] {
        let expected_value = sys.csrs.get(name).copied();
        let value = expected_value.unwrap_or(0);
        let writes = writes_csr(number) || name == "mie" && writes_csr(0x104);
        let post = if writes { sys.post_values.get(name).map(csr_value).transpose()? } else { expected_value };
        let reads_alias = ((checked_csr(0x104) || writes_register("sie")) && matches!(name, "mideleg" | "mie"))
            || ((checked_csr(0x144) || writes_register("sip")) && name == "mideleg");
        // _start 已无条件清零 mie/medeleg/mideleg；当 !csrs.is_empty() 时，与下方通用 CSR 循环对齐，
        // 仅在直接访问、模型写入或别名依赖时才装载，跳过合并路径残留的无关委托寄存器。
        let load_preserved = csrs.is_empty()
            && preserved(name)
            && expected_value.is_some()
            && (name == "mie" || has_s && matches!(name, "medeleg" | "mideleg"));
        if csrs.is_empty() || checked_csr(number) || reads_alias || writes_register(name) {
            if name == "medeleg" && supervisor && (value | post.unwrap_or(0)) & trap_mask != 0 {
                return Err(unobservable("medeleg"));
            }
            if name == "mie" && interrupt_enabled && (value | post.unwrap_or(0)) != 0 {
                return Err(unobservable("mie"));
            }
        }
        if !checked_csr(number) && !reads_alias && !writes_register(name) && !load_preserved {
            continue;
        }
        let value = expected_value.ok_or_else(|| unobservable(name))?;
        if value & !csr_mask != 0 || (writes && post.is_none()) {
            return Err(unobservable(name));
        }
        if name == "misa" {
            if post != Some(value) {
                return Err(unobservable(name));
            }
            writeln!(csr_setup, "    li t0, {value:#x}").unwrap();
            writeln!(csr_setup, "    csrr t1, {number:#x}\n    bne t1, t0, fail_init").unwrap();
        } else {
            let expected_readback = if name == "mideleg" {
                value | (mideleg_init_hardwired_one.ok_or_else(|| unobservable("mideleg"))? & mask)
            } else {
                value
            };
            writeln!(csr_setup, "    li t0, {value:#x}\n    csrw {number:#x}, t0").unwrap();
            if expected_readback != value {
                writeln!(csr_setup, "    li t0, {expected_readback:#x}").unwrap();
            }
            writeln!(csr_setup, "    csrr t1, {number:#x}\n    bne t1, t0, fail_init").unwrap();
        }
        loaded_csrs.insert(name);
    }
    // 入口清零不算装载样本前态。sie 只反映 mie 中由 mideleg 委托的位。
    if has_s && loaded_csrs.contains("mie") && loaded_csrs.contains("mideleg") {
        loaded_csrs.insert("sie");
    }
    let mut init = String::from("\n    la t0, init_trap\n    csrw mtvec, t0\n    csrw mie, zero\n");
    if has_s {
        init.push_str("    csrw satp, zero\n    csrw medeleg, zero\n    csrw mideleg, zero\n");
    }
    let cbo_flush = sys.replay.harness.cbo_flush_initial_memory;
    let cbo_flush_insn = if cbo_flush {
        // M 态始终可执行 Zicbom cbo.flush；用机器码避免工具链 -march 未启用 _zicbom 时汇编报错。
        "    fence iorw, iorw\n    .4byte 0x0023200f # cbo.flush 0(t1)\n"
    } else {
        ""
    };
    writeln!(
        init,
        "    li t0, 0x20008
    csrc mstatus, t0
    la t0, initial_memory
    la t3, initial_memory_end
1:  beq t0, t3, 2f
    {load} t1, 0(t0)
    {load} t2, {slot}(t0)
    {store} t2, 0(t1)
{cbo_flush_insn}    addi t0, t0, {}
    j 1b
2:",
        2 * slot
    )
    .unwrap();
    if matches!(landing, Some(Landing::Ecall(_))) {
        // 半字对齐的落点用两次写入。地址及指令来自链接后可核验的同一描述。
        writeln!(init, "install_landing:\n    lla t0, landing_ecall\n    {load} t1, 0(t0)\n    lhu t2, {slot}(t0)\n    sh t2, 0(t1)\n    lhu t2, {}(t0)\n    sh t2, 2(t1)",slot+2).unwrap();
    }
    if untaken_shadow.is_some() {
        writeln!(
            init,
            "install_target_shadow:\n    lla t0, target_shadow_data\n    {load} t1, 0(t0)\n    addi t0, t0, {slot}\n    lla t3, target_shadow_data_end\n3:  beq t0, t3, 4f\n    lhu t2, 0(t0)\n    sh t2, 0(t1)\n    addi t0, t0, 2\n    addi t1, t1, 2\n    j 3b\n4:"
        )
        .unwrap();
    }
    if cbo_flush {
        init.push_str("    fence iorw, iorw\n    fence.i\n");
    } else {
        init.push_str("    fence rw, rw\n    fence.i\n");
    }

    for (index, entry) in sys.pmp_entries.iter().enumerate() {
        writeln!(init, "    li t0, {:#x}\n    csrw pmpaddr{index}, t0", entry.address).unwrap();
    }
    let has_sdtrig_slots = (0..4).any(|slot| {
        sys.csrs.contains_key(&format!("tdata1_{slot}")) || sys.csrs.contains_key(&format!("tdata2_{slot}"))
    });
    for &(name, number) in CSR_REGISTERS {
        match name {
            "satp" | "mtvec" | "mstatus" | "sstatus" | "misa" | "mie" | "sie" | "medeleg" | "mideleg" | "tselect" => {
                continue;
            }
            "miselect" | "siselect" if !checked_csr(number) && !writes_register(name) => continue,
            "menvcfg" if sys.replay.menvcfg_reset_zero => {
                if sys.menvcfg != 0
                    || writes_register(name)
                    || writes_csr(number) && matches!(case.expected, ExpectedOutcome::Retired { .. })
                {
                    return Err(unobservable(name));
                }
                continue;
            }
            _ => (),
        }
        if !has_s && number >> 8 == 1
            || rv32 && csrs.is_empty() && !(mret && name == "mepc") && !preserved(name) && !writes_register(name)
        {
            continue;
        }
        if !csrs.is_empty() {
            // 合并路径的前态包含其他 CSR 分支读到的寄存器。写入无关的可选 CSR
            // 可能在载荷前陷入。保留直接访问、模型写入及计数器的间接依赖。
            let user_counter = csrs.iter().any(|&(address, _)| matches!(address, 0xc00..=0xc1f | 0xc80..=0xc9f));
            let indirect = match name {
                "scounteren" => (source_priv == Privilege::User || trap_priv == Privilege::User) && user_counter,
                "mcounteren" => {
                    (source_priv != Privilege::Machine || trap_priv != Privilege::Machine)
                        && (user_counter || csrs.iter().any(|&(address, _)| matches!(address, 0x14d | 0x15d)))
                } // stimecmp、stimecmph
                "mcountinhibit" => {
                    user_counter || csrs.iter().any(|&(address, _)| matches!(address, 0xb00..=0xb1f | 0xb80..=0xb9f))
                }
                "menvcfg" => true, // 取指翻译及下级 CSR 的访问权限
                _ => false,
            };
            if !checked_csr(number) && !writes_register(name) && !indirect {
                continue;
            }
        }
        if let Some(value) = sys.csrs.get(name) {
            loaded_csrs.insert(name);
            writeln!(init, "    li t0, {value:#x}\n    csrw {number:#x}, t0").unwrap();
            if preserved(name) || rv32 && name == "mepc" {
                writeln!(init, "    csrr t1, {number:#x}\n    bne t1, t0, fail_init").unwrap();
            }
        }
    }
    if has_sdtrig_slots {
        for slot in 0..4 {
            let t1 = sys.csrs.get(&format!("tdata1_{slot}")).copied().unwrap_or(0) & mask;
            let t2 = sys.csrs.get(&format!("tdata2_{slot}")).copied().unwrap_or(0) & mask;
            writeln!(
                init,
                "    li t0, {slot}\n    csrw 0x7a0, t0\n    li t0, {t2:#x}\n    csrw 0x7a2, t0\n    li t0, {t1:#x}\n    csrw 0x7a1, t0"
            )
            .unwrap();
        }
        if let Some(&tsel) = sys.csrs.get("tselect") {
            writeln!(init, "    li t0, {:#x}\n    csrw 0x7a0, t0", tsel & mask).unwrap();
        }
    }
    if has_s {
        writeln!(
            init,
            "    li t0, {:#x}\n    csrw satp, t0\n    csrr t1, satp\n    bne t1, t0, fail_init\n    sfence.vma x0, x0",
            sys.satp
        )
        .unwrap();
    }
    // 样本按 8 字节保存内存，在 RV32 上拆成两个小端字逐一装载、校验。
    let write_memory = |data: &mut String, address: u64, value: u64| {
        for offset in (0..8).step_by(slot as usize) {
            writeln!(data, "    {directive} {:#x}, {:#x}", address + offset, (value >> (offset * 8)) & mask).unwrap();
        }
    };
    let mut data = String::new();
    let evidence_table = hardware_only && case.harness_layout().is_some_and(|l| l.observe.is_some());
    if evidence_table {
        data.push_str(".pushsection .rodata.expected, \"a\", @progbits\n");
    }
    data.push_str("initial_memory:\n");
    for word in writes {
        write_memory(&mut data, word.address, word.value);
    }
    let float = hardware_float(case)
        || any_float
        || case.expected.checks().is_some_and(|checks| {
            checks.written_registers.iter().any(|name| name == "fcsr" || register_index(name, "f").is_some())
        });
    if rv32 && float {
        return Err(unobservable("浮点后态"));
    }
    writeln!(data, "initial_memory_end:\n.balign {slot}").unwrap();
    if evidence_table {
        data.push_str(".popsection\n");
    }
    if let Some(Landing::Ecall(target)) = landing {
        writeln!(data, "landing_ecall:\n    {directive} {target:#x}\n    .4byte 0x00000073\n    .balign {slot}")
            .unwrap();
    }
    if let Some((target_pa, ref shadow_bytes)) = untaken_shadow {
        writeln!(data, "target_shadow_data:\n    {directive} {target_pa:#x}").unwrap();
        for chunk in shadow_bytes.chunks_exact(2) {
            writeln!(data, "    .2byte {:#06x}", u16::from_le_bytes([chunk[0], chunk[1]])).unwrap();
        }
        writeln!(data, "target_shadow_data_end:\n    .balign {slot}").unwrap();
    }
    if float {
        init.push_str("    li t0, 0x6000\n    csrs mstatus, t0\n");
        data.push_str("initial_float:\n");
        init.push_str("    la t0, initial_float\n");
        for index in 0..32 {
            let value = sys.floating.get(&format!("f{index}")).copied().unwrap_or(0);
            writeln!(data, "    .dword {value:#x}").unwrap();
            writeln!(init, "    fld f{index}, {}(t0)", index * 8).unwrap();
        }
        let fcsr = sys.floating.get("fcsr").copied().unwrap_or(0);
        writeln!(init, "    li t0, {fcsr:#x}\n    csrw fcsr, t0").unwrap();
    }
    if let Some(vector) = &sys.vector {
        let bytes = vector.vlen_bits / 8;
        writeln!(data, ".balign {bytes}").unwrap();
        writeln!(init, "    li t0, 0x600\n    csrs mstatus, t0\n    csrr t1, vlenb\n    li t0, {bytes}\n    bne t1, t0, fail_init\n    csrw vstart, zero\n    .4byte 0x0002f057").unwrap();
        for (&index, value) in &vector.vregs {
            writeln!(data, "initial_v{index}:").unwrap();
            write_bytes(&mut data, value);
            writeln!(init, "    la t0, initial_v{index}\n    .4byte {:#010x}", 0x02028007 | (u32::from(index) << 7))
                .unwrap();
        }
        writeln!(init, "    li t0, {:#x}\n    li t1, {:#x}\n    .4byte 0x8062f057\n    csrr t2, vl\n    bne t2, t0, fail_init\n    csrr t2, vtype\n    bne t2, t1, fail_init\n    li t0, {:#x}\n    csrw vcsr, t0\n    li t0, {:#x}\n    csrw vstart, t0",
            vector.vl, vector.vtype, vector.vcsr, vector.vstart).unwrap();
    }
    let status = replay::entry_status(sys, source_priv)?;
    if let Some(extensions) = misa_switch {
        // fld 和向量装载用复位扩展。两个后端各自保存复位值，保留 X 等固定位。
        writeln!(
            init,
            "    csrr t1, misa
    la t2, reset_misa
    {store} t1, 0(t2)
    li t0, {:#x}
    and t0, t1, t0
    li t1, {extensions:#x}
    or t0, t0, t1
    csrw misa, t0
    csrr t1, misa
    bne t1, t0, fail_init",
            mask & !writable_misa
        )
        .unwrap();
    }
    init.push_str(&csr_setup);
    // 两侧的 misa 固定位可能不同。比较每侧实际装载的整字，避免屏蔽固定位被篡改。
    let save_misa = misa_fixed_difference && preserved("misa");
    if let Some(layout) = case.harness_layout() {
        layout
            .validate(case, misa_switch.is_some(), save_misa)
            .map_err(|_| unobservable("PMP 阻止测试桩取指或写入快照"))?;
    }
    if save_misa {
        writeln!(init, "    csrr t1, misa\n    la t2, initial_misa\n    {store} t1, 0(t2)").unwrap();
    }
    init.push_str("    la t0, snapshot\n    csrw mscratch, t0\n    la t0, trap_handler\n    csrw mtvec, t0\n");
    let has_prelude = !case.prelude.is_empty();
    let entry_label = if has_prelude { "payload_prelude" } else { "payload_ins" };
    if uses_mret {
        writeln!(init, "    la t0, {entry_label}\n    csrw mepc, t0").unwrap();
    }
    if rv32 {
        // RV32IMC 不依赖 S 态 sscratch。MPRV 已由入口条件排除。
        writeln!(
            init,
            "    li t0, {:#x}\n    csrw mstatus, t0\n    csrr t1, mstatus\n    bne t1, t0, fail_init",
            status & mask
        )
        .unwrap();
    } else {
        writeln!(init, "    li t0, {status:#x}\n    csrw sscratch, t0").unwrap();
    }
    for index in 1..32 {
        if index != 5 {
            let value = sys.registers.get(&format!("x{index}")).copied().unwrap_or(0) & mask;
            writeln!(init, "    li x{index}, {value:#x}").unwrap();
        }
    }
    // 初始数据与寄存器装载完成后才启用权限，生效后的入口尾部单独定位。
    if case.harness_layout().is_some() {
        init.push_str("    j install_permissions\n.section .text.enter, \"ax\", @progbits\ninstall_permissions:\n");
    }
    for (group, entries) in sys.pmp_entries.chunks(slot as usize).enumerate() {
        let value = entries
            .iter()
            .enumerate()
            .fold(0u64, |value, (index, entry)| value | (u64::from(entry.cfg) << (index * 8)));
        writeln!(init, "    li t0, {value:#x}\n    csrw pmpcfg{}, t0", group * slot as usize / 4).unwrap();
    }
    if !sys.pmp_entries.is_empty() && sys.replay.paging.is_some() {
        init.push_str("    sfence.vma x0, x0\n");
    }
    let t0_value = sys.registers.get("x5").copied().unwrap_or(0) & mask;
    writeln!(init, "    li t0, {t0_value:#x}").unwrap();
    if !rv32 {
        init.push_str("    csrrw t0, sscratch, t0\n    csrw mstatus, t0\n    csrrw t0, sscratch, t0\n");
    }
    if has_prelude {
        if uses_mret {
            init.push_str("    mret\n");
        } else {
            init.push_str("    j payload_prelude\n");
        }
        init.push_str(".section .text.payload_prep, \"ax\", @progbits\npayload_prelude:\n");
        for insn in &case.prelude {
            match insn.as_slice() {
                [a, b] => writeln!(init, "    .2byte {:#06x} # prelude", u16::from_le_bytes([*a, *b])).unwrap(),
                [a, b, c, d] => {
                    writeln!(init, "    .4byte {:#010x} # prelude", u32::from_le_bytes([*a, *b, *c, *d])).unwrap()
                }
                _ => unreachable!("前导指令长度已校验"),
            }
        }
    } else {
        init.push_str(if uses_mret { "    mret\n" } else { "    j payload_ins\n" });
    }

    let uses_ecall = uses_mret || status & MPRV != 0 || post_privilege != Privilege::Machine;
    let exit_traps = uses_ecall || landing.is_some();
    let mut fallthrough = String::new();
    for insn in &case.fallthrough_shadow {
        match insn.as_slice() {
            [a, b] => writeln!(fallthrough, "    .2byte {:#06x} # shadow", u16::from_le_bytes([*a, *b])).unwrap(),
            [a, b, c, d] => {
                writeln!(fallthrough, "    .4byte {:#010x} # shadow", u32::from_le_bytes([*a, *b, *c, *d])).unwrap()
            }
            _ => unreachable!("阴影指令长度已校验"),
        }
    }
    fallthrough.push_str(if uses_ecall { "s_return:\n    ecall\n" } else { "    j capture_retired\n" });
    let mut capture = String::from("capture_retired:\n");
    capture.push_str(&snapshot_gprs);
    if hardware_only {
        capture.push_str("    la s2, after_test\n");
    }
    writeln!(capture, "    li a0, {RETIRED}\n    mv a1, a0\n    li a2, 0").unwrap();
    capture.push_str(if landing.is_some() && !hardware_only {
        "    j fail_next_pc\n"
    } else {
        "retired_witness_jump:\n    j witnessed\n"
    });
    capture.push_str(if rv32 { ".balign 256\ntrap_handler:\n" } else { ".balign 4\ntrap_handler:\n" });
    capture.push_str(&snapshot_gprs);
    capture.push_str("    csrr s0, mcause\n    csrr s1, mtval\n    csrr s2, mepc\n    li t1, 0x20000\n    csrc mstatus, t1\n    la t1, init_trap\n    csrw mtvec, t1\n");
    if case.chained_suffix.is_empty() {
        capture.push_str("    la t1, payload_ins\n    beq s2, t1, payload_trap\n");
    } else if matches!(case.expected, ExpectedOutcome::SyncTrap { .. }) {
        let trap_pc = case.last_instruction_pc(sys.pc);
        writeln!(capture, "    li t1, {trap_pc:#x}\n    beq s2, t1, payload_trap").unwrap();
    } else {
        capture.push_str(
            "    la t1, payload_ins\n    bltu s2, t1, 3f\n    la t1, after_test\n    bltu s2, t1, payload_trap\n3:\n",
        );
    }
    if let Some(target) = branch_target(case) {
        if hardware_only && uses_ecall {
            capture.push_str("    la t1, s_return\n    beq s2, t1, 1f\n");
        }
        writeln!(capture, "    li t1, {target:#x}\n    bne s2, t1, fail_observation").unwrap();
    } else if uses_ecall {
        capture.push_str("    la t1, s_return\n    bne s2, t1, fail_observation\n");
    } else {
        capture.push_str("    j fail_observation\n");
    }
    if hardware_only && uses_ecall && landing.is_some() {
        writeln!(
            capture,
            "    j 2f\n1:  li a0, {RETIRED}\n    li t1, {exit_ecall_cause}\n    bne s0, t1, fail_observation\n    j exit_verified\n2:"
        )
        .unwrap();
    }
    let check_mpp = |code: u64| {
        format!("    {load} t1, {status_offset}(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {code}\n    bne t1, t2, fail_privilege\n")
    };
    if exit_traps {
        let code = trap_source(exit_privilege);
        let cause = match landing {
            Some(Landing::FetchFault(cause)) => cause,
            _ => exit_ecall_cause,
        };
        writeln!(capture, "    li a0, {RETIRED}\n    li t1, {cause}\n    bne s0, t1, fail_observation\nexit_verified:\n    mv a1, a0\n{}    li a2, 0\nexit_trap_witness_jump:\n    j witnessed", check_mpp(code)).unwrap();
    }
    capture.push_str("payload_trap:\n    bltz s0, payload_interrupt\n    li t1, 64\n    bgeu s0, t1, fail_unknown\n");
    let separate_observation = case.harness_layout().is_some_and(|layout| layout.observe.is_some());
    writeln!(capture, "    addi a0, s0, {TRAP_BASE}").unwrap();
    if !separate_observation {
        capture.push_str("    mv a1, a0\n");
    }
    capture.push_str("    li a2, 0\n");
    // MPRV 只改变数据访问权限，载荷仍在 M 态执行；非代理路径（含链中途 mret/sret 降权）校验陷入步真实特权级。
    capture.push_str(&check_mpp(trap_source(trap_priv)));
    if let ExpectedOutcome::SyncTrap { cause, tval, .. } = &case.expected {
        // 将原因差异留到后态检查之后，避免规则掩盖同时发生的写回失败。
        writeln!(capture, "    li t1, {cause}\n    xor a2, s0, t1").unwrap();
        if let Some(tval) = tval {
            // mtval 的含义取决于已观测的异常原因。
            writeln!(capture, "    li t1, {tval:#x}\n    xor t1, t1, s1\n    seqz t2, a2\n    neg t2, t2\n    and t1, t1, t2\n    bnez t1, fail_tval").unwrap();
        }
    }
    if separate_observation {
        // 跨节条件分支可展开成反向分支和长跳转。成功分支先保存检查码，不能直接落到见证跳转。
        capture.push_str("    mv a1, a0\n");
    }
    capture.push_str(
        if matches!(case.expected, ExpectedOutcome::SyncTrap { .. } | ExpectedOutcome::UnmodeledSailException { .. }) {
            "payload_trap_witness_jump:\n    j witnessed\n"
        } else {
            "    j fail_cause\n"
        },
    );
    let interrupt_exit = if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
        "witnessed"
    } else {
        "fail_cause"
    };
    writeln!(capture, "payload_interrupt:\n    slli t1, s0, 1\n    srli t1, t1, 1\n    li t2, 64\n    bgeu t1, t2, fail_unknown\n    addi a0, t1, {INTERRUPT_BASE}\n    mv a1, a0\n    li a2, 0\ninterrupt_exit_jump:\n    j {interrupt_exit}").unwrap();
    writeln!(capture,"witnessed:\n    li t1, 0x367\n    {store} t1, {witness_offset}(t0)\n    la t1, init_trap\n    csrw mtvec, t1\n    j check_result").unwrap();

    let mut checks = String::from("check_result:\n");
    if misa_switch.is_some() {
        // 正常退休与载荷陷入都经过这里。先恢复扩展，再访问向量 CSR 和浮点寄存器。
        writeln!(checks, "    la t1, reset_misa\n    {load} t2, 0(t1)").unwrap();
        if writes_register("misa") || preserved("misa") {
            // 在恢复时取出真实后态，供下方 CSR 检查使用。
            checks.push_str("    csrrw t3, misa, t2\n");
        } else {
            checks.push_str("    csrw misa, t2\n");
        }
        checks.push_str("    csrr t1, misa\n    bne t1, t2, fail_csr\n");
    }
    if matches!(case.expected, ExpectedOutcome::SyncTrap { .. }) {
        writeln!(checks, "    li t1, {RETIRED}\n    beq a0, t1, fail_cause").unwrap();
    }
    if let Some(expected) = case.expected.checks() {
        // M 态取证陷入不覆盖 sstatus。在测试桩启用向量之前保存该别名。
        if has_s && sys.csrs.contains_key("sstatus") && (preserved("sstatus") || writes_register("sstatus")) {
            checks.push_str("    csrr s4, sstatus\n");
        }
        if sys.vector.is_some() {
            // 先读取所有控制 CSR，再改 vl/vtype/vstart 以按字节导出寄存器。
            checks.push_str("    li t1, 0x600\n    csrs mstatus, t1\n");
            for (index, name) in ["vtype", "vl", "vstart", "vcsr"].iter().enumerate() {
                writeln!(checks, "    csrr t1, {name}\n    sd t1, {}(t0)", 272 + index * 8).unwrap();
            }
        }
        if sys.vector.is_some() && case.harness_layout().is_some() {
            data.push_str(".section .rodata.vectors, \"a\", @progbits\n");
        }
        let mut float_checks = String::new();
        let mut vector_checks = String::new();
        let mut vector_dump = false;
        let mut checked_vregs = std::collections::BTreeSet::new();
        for name in expected.written_registers.union(&expected.preserved_registers) {
            // 向量只有部分元素可能未定，活动元素和保持元素仍由 poststate_elements 约束。
            let vector_index = register_index(name, "vr").or_else(|| register_index(name, "v"));
            if (vector_index.is_none() && expected.nondeterministic_registers.contains(name))
                || matches!(
                    name.as_str(),
                    "PC" | "nextPC" | "cur_privilege" | "x0" | "reservation_valid" | "reservation_addr"
                )
            {
                continue;
            }
            let written = expected.written_registers.contains(name);
            if let Some((_, number)) = CSR_REGISTERS.iter().find(|(reg, _)| *reg == name) {
                // 陷入会改写 mepc、mcause、mtval。只比较仍可观测的已装载前态。
                if !written
                    && (!loaded_csrs.contains(name.as_str())
                        || !sys.csrs.contains_key(name)
                        || exit_traps && matches!(name.as_str(), "mepc" | "mcause" | "mtval"))
                {
                    continue;
                }
                if name == "mtvec" || exit_traps && matches!(name.as_str(), "mepc" | "mcause" | "mtval") {
                    return Err(unobservable(name));
                }
                let mut value = if written {
                    csr_value(sys.post_values.get(name).ok_or_else(|| unobservable(name))?)?
                } else if name == "sie" {
                    sys.csrs["mie"] & sys.csrs["mideleg"]
                } else {
                    sys.csrs[name]
                } & mask;
                if name == "mideleg" {
                    value |= mideleg_check_hardwired_one.ok_or_else(|| unobservable("mideleg"))? & mask;
                }
                if name == "mstatus" {
                    if !written {
                        value = status;
                        if uses_mret {
                            value = mstatus_after_mret(value);
                        }
                    } else if uses_mret {
                        // 入口 mret 进入 S/U 态会清除 MPRV，而 Sail 后态仍保留前态中的 MPRV。
                        value &= !MPRV;
                    }
                    if exit_traps {
                        if !matches!(case.expected, ExpectedOutcome::Retired { .. })
                            || written && exit_privilege == Privilege::Machine
                        {
                            return Err(unobservable(name));
                        }
                        value = mstatus_after_ecall(value, exit_privilege, sys.replay.m_trap_mstatus_set_mask);
                    }
                    writeln!(checks, "    {load} t1, {status_offset}(t0)").unwrap();
                } else if name == "sstatus" {
                    checks.push_str("    mv t1, s4\n");
                } else if name == "misa" && misa_switch.is_some() {
                    checks.push_str("    mv t1, t3\n");
                } else {
                    writeln!(checks, "    csrr t1, {number:#x}").unwrap();
                }
                if name == "misa" && save_misa && !written {
                    writeln!(checks, "    la t2, initial_misa\n    {load} t2, 0(t2)\n    bne t1, t2, fail_csr")
                        .unwrap();
                } else {
                    writeln!(checks, "    li t2, {value:#x}\n    bne t1, t2, fail_csr").unwrap();
                }
                continue;
            }
            let value = match sys.post_values.get(name) {
                Some(value) => value,
                None if !written => continue,
                None => return Err(unobservable(name)),
            };
            if let Some(index) = register_index(name, "x") {
                let value = if rv32 { bits(value, xlen)? } else { csr_value(value)? };
                writeln!(checks, "    {load} t1, {}(t0)\n    li t2, {value:#x}\n    bne t1, t2, fail_rd", index * slot)
                    .unwrap();
            } else if let Some(index) = register_index(name, "f") {
                if !written && !float {
                    continue;
                }
                writeln!(
                    float_checks,
                    "    fmv.x.d t1, f{index}\n    li t2, {:#x}\n    bne t1, t2, fail_floating",
                    csr_value(value)?
                )
                .unwrap();
            } else if name == "fcsr" {
                if !written && !float {
                    continue;
                }
                writeln!(
                    float_checks,
                    "    csrr t1, fcsr\n    li t2, {:#x}\n    bne t1, t2, fail_floating",
                    csr_value(value)? & 0xff
                )
                .unwrap();
            } else if let Some(index) = vector_index {
                let Some(vector) = sys.vector.as_ref() else {
                    if !written {
                        continue;
                    }
                    return Err(unobservable(name));
                };
                let bytes = vector_bytes(value, vector.vlen_bits as usize)?;
                let VectorCheck { width, bytes, agnostic, packed_mask } = poststate_elements(
                    &case.instruction_bytes,
                    vector,
                    index,
                    bytes,
                    written,
                    &sys.registers,
                    sys.post_values.get("vl").map(csr_value).transpose()?,
                )
                .map_err(CaseGenerationError::UnobservableState)?;
                writeln!(data, ".balign 8\nexpected_v{index}:").unwrap();
                write_bytes(&mut data, &bytes);
                let store = 0x02030027 | (index << 7);
                let elements = bytes.len() / width;
                let load = match width {
                    1 => "lb",
                    2 => "lh",
                    4 => "lw",
                    8 => "ld",
                    _ => unreachable!("向量元素的宽度已检查"),
                };
                writeln!(vector_checks, "    la t1, vector_snapshot\n    la t2, expected_v{index}\n    .4byte {store:#010x}\n    li t3, {elements}").unwrap();
                if !agnostic.is_empty() {
                    writeln!(data, "agnostic_v{index}:").unwrap();
                    write_bytes(&mut data, &agnostic);
                    writeln!(vector_checks, "    la t6, agnostic_v{index}").unwrap();
                }
                writeln!(vector_checks, "1:  {load} t4, 0(t1)\n    {load} t5, 0(t2)").unwrap();
                if agnostic.is_empty() {
                    vector_checks.push_str("    bne t4, t5, fail_vector\n");
                } else if packed_mask {
                    vector_checks.push_str("    lbu s3, 0(t6)\n    addi t6, t6, 1\n    xor t4, t4, t5\n    not s3, s3\n    and t4, t4, s3\n    andi t4, t4, 255\n    bnez t4, fail_vector\n");
                } else {
                    vector_checks.push_str("    lbu s3, 0(t6)\n    addi t6, t6, 1\n");
                    if agnostic.contains(&2) {
                        vector_checks.push_str("    li s4, 2\n    beq s3, s4, 2f\n");
                    }
                    vector_checks.push_str("    beq t4, t5, 2f\n    beqz s3, fail_vector\n    li t5, -1\n    bne t4, t5, fail_vector\n2:\n");
                }
                writeln!(
                    vector_checks,
                    "    addi t1, t1, {width}\n    addi t2, t2, {width}\n    addi t3, t3, -1\n    bnez t3, 1b"
                )
                .unwrap();
                checked_vregs.insert(index);
                vector_dump = true;
            } else if let Some(index) = ["vtype", "vl", "vstart", "vcsr"].iter().position(|reg| *reg == name) {
                if sys.vector.is_none() {
                    if !written {
                        continue;
                    }
                    return Err(unobservable(name));
                }
                writeln!(
                    checks,
                    "    ld t1, {}(t0)\n    li t2, {:#x}\n    bne t1, t2, fail_vector",
                    272 + index * 8,
                    csr_value(value)?
                )
                .unwrap();
            } else if written {
                return Err(unobservable(name));
            }
        }
        if let Some(vector) = sys.vector.as_ref() {
            if matches!(case.expected, ExpectedOutcome::Retired { .. }) {
                for (&vreg, original) in &vector.vregs {
                    let index = u32::from(vreg);
                    if checked_vregs.contains(&index)
                        || expected.nondeterministic_registers.contains(&format!("vr{index}"))
                        || expected.nondeterministic_registers.contains(&format!("v{index}"))
                    {
                        continue;
                    }
                    writeln!(data, ".balign 8\nexpected_v{index}:").unwrap();
                    write_bytes(&mut data, original);
                    let store = 0x02030027 | (index << 7);
                    let elements = original.len();
                    writeln!(
                        vector_checks,
                        "    la t1, vector_snapshot\n    la t2, expected_v{index}\n    .4byte {store:#010x}\n    li t3, {elements}\n1:  lb t4, 0(t1)\n    lb t5, 0(t2)\n    bne t4, t5, fail_vector\n    addi t1, t1, 1\n    addi t2, t2, 1\n    addi t3, t3, -1\n    bnez t3, 1b"
                    )
                    .unwrap();
                    vector_dump = true;
                }
            }
        }
        if !float_checks.is_empty() {
            checks.push_str("    li t1, 0x6000\n    csrs mstatus, t1\n");
            checks.push_str(&float_checks);
        }
        if vector_dump {
            writeln!(
                checks,
                "    li t1, {}\n    .4byte 0x00037057\n    csrw vstart, zero",
                sys.vector.as_ref().unwrap().vlen_bits / 8
            )
            .unwrap();
            checks.push_str(&vector_checks);
        }
    }
    if separate_observation {
        assert!(sys.pmp_entries.len() <= 8);
        checks.push_str("    j observe_memory\n.section .text.observe, \"ax\", @progbits\nobserve_memory:\n");
    }
    for group in 0..sys.pmp_entries.len().div_ceil(slot as usize) {
        writeln!(checks, "    csrw pmpcfg{}, zero", group * slot as usize / 4).unwrap();
    }
    if case.expected.checks().is_some() {
        if has_sdtrig_slots {
            for idx in 0..4 {
                writeln!(checks, "    li t1, {idx}\n    csrw 0x7a0, t1\n    csrw 0x7a1, zero").unwrap();
            }
        }
        if case.harness_layout().is_some() {
            data.push_str(".section .rodata.expected, \"a\", @progbits\n");
        }
        writeln!(data, ".balign {slot}\nexpected_memory:").unwrap();
        for word in &case.memory_writes {
            write_memory(&mut data, word.address, word.expected_value);
        }
        data.push_str("expected_memory_end:\n");
        let expected_cbo_flush = if cbo_flush {
            "    fence iorw, iorw\n    .4byte 0x002e200f # cbo.flush 0(t3)\n    fence iorw, iorw\n"
        } else {
            ""
        };
        writeln!(
            checks,
            r"
    la t1, expected_memory
    la t2, expected_memory_end
1:  beq t1, t2, 2f
    {load} t3, 0(t1)
    {load} t4, {slot}(t1)
{expected_cbo_flush}    {load} t3, 0(t3)
    bne t3, t4, fail_memory
    addi t1, t1, {}
    j 1b
2:",
            2 * slot
        )
        .unwrap();
    }
    writeln!(checks, "    la t0, snapshot\n    {load} t1, {witness_offset}(t0)\n    li t2, 0x367\n    bne t1, t2, fail_witness\n    bnez a2, fail_cause\nverified_exit_jump:\n    j checked_exit").unwrap();
    let mut snapshot = if rv32 {
        format!("snapshot: .zero {}\n", RV32_SNAPSHOT_BYTES)
    } else {
        format!(
            "snapshot: .zero 304\n.balign 16\nvector_snapshot: .zero {}\n",
            sys.vector.as_ref().map_or(0, |v| v.vlen_bits / 8)
        )
    };
    if misa_switch.is_some() {
        if case.harness_layout().is_some() {
            writeln!(snapshot, ".org {}", replay::HarnessLayout::RESET_MISA).unwrap();
        }
        writeln!(snapshot, ".balign {slot}\nreset_misa: .zero {slot}").unwrap();
    }
    if save_misa {
        if case.harness_layout().is_some() {
            writeln!(snapshot, ".org {}", replay::HarnessLayout::INITIAL_MISA).unwrap();
        }
        writeln!(snapshot, ".balign {slot}\ninitial_misa: .zero {slot}").unwrap();
    }
    Ok(Harness { init, payload: payload(case), fallthrough, capture, checks, data, snapshot })
}

fn write_bytes(assembly: &mut String, bytes: &[u8]) {
    let values = bytes.iter().map(|byte| format!("{byte:#04x}")).collect::<Vec<_>>().join(", ");
    writeln!(assembly, "    .byte {values}").unwrap();
}

impl Harness {
    pub(super) fn render(self, template: &str, exits: &str) -> String {
        let mut assembly = template.to_owned();
        for (key, value) in [
            ("init", self.init.as_str()),
            ("payload", &self.payload),
            ("fallthrough", &self.fallthrough),
            ("capture", &self.capture),
            ("checks", &self.checks),
            ("data", &self.data),
            ("snapshot", &self.snapshot),
            ("exits", exits),
        ] {
            let placeholder = format!("{{{{{key}}}}}\n");
            assert_eq!(assembly.matches(&placeholder).count(), 1);
            assembly = assembly.replace(&placeholder, value);
        }
        assert!(!assembly.contains("{{"));
        assembly
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isarch::fuzz::platform::{Platform, PlatformConfig};
    use isla_lib::executor::samples::{Sample, Terminal};
    use serde_json::json;
    use std::collections::BTreeMap;
    use std::path::Path;

    #[test]
    fn 未跳目标含末尾断点必须止于前导起点() {
        // bne x0, x0, -12 的未跳落点，阴影和 ebreak 各占 4 字节。
        let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0xfe00_1ae3u32.to_le_bytes());
        case.target_shadow = vec![0x13u32.to_le_bytes().to_vec()];
        case.prelude = vec![0x0330_000fu32.to_le_bytes().to_vec()];
        assert_eq!(
            untaken_shadow_write(&case, EntryMode::Mprv).unwrap(),
            Some((0x8000_0ff4, vec![0x13, 0, 0, 0, 0x73, 0, 0x10, 0]))
        );
        case.prelude.push(0x0000_100fu32.to_le_bytes().to_vec());
        assert_eq!(untaken_shadow_write(&case, EntryMode::Mprv).unwrap(), None);
    }

    #[test]
    fn 未跳目标按生效压缩扩展要求取指对齐() {
        let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0xfe00_1be3u32.to_le_bytes());
        case.expected = ExpectedOutcome::Retired {
            next_pc: 0x8000_1004,
            post_privilege: Privilege::Machine,
            checks: Default::default(),
        };
        case.riscv_mut().csrs.insert("misa".into(), misa_extension(b'C'));
        assert_eq!(untaken_branch_target(&case), Some(0x8000_0ff6));
        case.riscv_mut().csrs.insert("misa".into(), 0);
        assert_eq!(untaken_branch_target(&case), None);
    }

    #[test]
    fn 用户态算术只按样本授权取指并保留合成寄存器检查() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let config = PlatformConfig::load(&path, None).unwrap().unwrap();
        let platform = Platform::from_config(config, &Default::default()).unwrap();
        let mut pre = BTreeMap::new();
        pre.insert("$encoding".into(), json!({"bits": format!("{:016b}", 0x0085u16)})); // c.addi x1, 1
        pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1002u64)}));
        pre.insert("cur_privilege".into(), json!({"enum": "User"}));
        pre.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0000u64)}}}),
        );
        pre.insert("misa".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0034_112fu64)}}}));
        pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
        pre.insert("pmpaddr_n".into(), json!({"vector":vec![json!({"bits":"0".repeat(64)});64]}));
        pre.insert("pmpcfg_n".into(), json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}));
        pre.insert("x1".into(), json!({"bits": format!("{:064b}", 41u64)}));
        pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));
        let mut post = pre.clone();
        post.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1002u64)}));
        post.insert("x1".into(), json!({"bits": format!("{:064b}", 42u64)}));
        let mut sample = Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: 0,
            mode: "fast".into(),
            path_signature: 0,
            clause_id: "zC_ADDI".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks: Default::default(),
            isa_state: BTreeMap::from([("$instruction".into(), "c.addi x1, 1".into())]),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success(())".into(),
            shadow: None,
        };
        sample.checks.written_registers.insert("x1".into());
        for preserved in ["PC", "cur_privilege", "misa", "mstatus", "satp", "__isla_use_extra_ops", "vr0", "vtype"] {
            sample.checks.preserved_registers.insert(preserved.into());
        }
        let case = platform.isa().generate_case(&sample).unwrap();
        assert_eq!(
            prepare(&case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into()))
        );
        sample.pre_registers.get_mut("pmpaddr_n").unwrap()["vector"][0]["bits"] = json!(format!("{:064b}", 0x200005ff));
        sample.pre_registers.get_mut("pmpcfg_n").unwrap()["vector"][0]["struct"]["bits"]["bits"] = json!("00011100");
        let case = platform.isa().generate_case(&sample).unwrap();
        let harness = prepare(&case, EntryMode::Mprv, None, true).unwrap();
        assert!(harness.init.contains("li t0, 0x200005ff\n    csrw pmpaddr0, t0"));
        assert!(harness.init.contains("li t0, 0x1c\n    csrw pmpcfg0, t0"));
        assert!(harness.init.contains("    li x1, 0x29\n"));
        assert!(!harness.init.contains("initial_registers"));
        assert!(!harness.data.contains("initial_registers"));
        assert!(harness.init.contains("    mret\n"));
        assert!(harness.fallthrough.contains("ecall"));
        assert!(harness.payload.contains(".2byte 0x0085"));
    }

    #[test]
    fn stvec_write_is_observable_when_medeleg_is_zero() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let config = PlatformConfig::load(&path, None).unwrap().unwrap();
        let platform = Platform::from_config(config, &Default::default()).unwrap();
        let mut pre = BTreeMap::new();
        // csrrw x2, stvec, x1 -> 0x10509173
        pre.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x1050_9173u32)}));
        pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        pre.insert("cur_privilege".into(), json!({"enum": "Machine"}));
        pre.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0000u64)}}}),
        );
        pre.insert("misa".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0034_112fu64)}}}));
        pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
        pre.insert("medeleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        pre.insert("stvec".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        pre.insert("pmpaddr_n".into(), json!({"vector":vec![json!({"bits":"0".repeat(64)});64]}));
        pre.insert("pmpcfg_n".into(), json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}));
        pre.insert("x1".into(), json!({"bits": format!("{:064b}", 0x8000_100cu64)}));
        pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));
        let mut post = pre.clone();
        post.insert("stvec".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_100cu64)}}}));
        post.insert("x2".into(), json!({"bits": format!("{:064b}", 0u64)}));
        let mut sample = Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: 3,
            mode: "fast".into(),
            path_signature: 0,
            clause_id: "zCSRReg".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks: Default::default(),
            isa_state: BTreeMap::from([("$instruction".into(), "csrrw x2, stvec, x1".into())]),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success(())".into(),
            shadow: None,
        };
        sample.checks.written_registers.insert("stvec".into());
        sample.checks.written_registers.insert("x2".into());
        let case = platform.isa().generate_case(&sample).unwrap();
        let harness = prepare(&case, EntryMode::Mprv, None, true).unwrap();
        assert!(harness.checks.contains("csrr t1, 0x105\n    li t2, 0x8000100c\n    bne t1, t2, fail_csr"));
    }

    #[test]
    fn locked_pmp_read_or_rw_allows_post_memory_read_and_no_read_rejects() {
        use crate::isarch::isa::riscv::PmpEntry;

        // NAPOT 编码：base 对齐 1MiB (size = 0x10_0000) -> addr = (base >> 2) | ((size >> 3) - 1)
        let napot_1m = |base: u64| (base >> 2) | ((0x10_0000u64 >> 3) - 1);
        let harness_entry = PmpEntry { address: napot_1m(0x8000_0000), cfg: 0x9f }; // L=1, NAPOT, R|W|X

        for (data_cfg, should_pass) in [
            (0x99u8, true),  // L=1, NAPOT, R=1, W=0, X=0（只读锁定）
            (0x9bu8, true),  // L=1, NAPOT, R=1, W=1, X=0（读写锁定）
            (0x98u8, false), // L=1, NAPOT, R=0, W=0, X=0（无读权限）
        ] {
            let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000_0013u32.to_le_bytes());
            case.memory_writes.push(MemoryWrite {
                address: 0x8010_0000,
                value: 0x1122_3344_5566_7788,
                expected_value: 0x1122_3344_5566_7788,
            });
            case.riscv_mut().pmp_entries =
                vec![harness_entry, PmpEntry { address: napot_1m(0x8010_0000), cfg: data_cfg }];
            let result = prepare(&case, EntryMode::Mprv, None, true);
            if should_pass {
                assert!(result.is_ok(), "data_cfg={data_cfg:#x} 应允许 M 态后态取证读");
            } else {
                assert_eq!(
                    result.err(),
                    Some(CaseGenerationError::UnobservableState("锁定 PMP 阻止内存后态取证".into()))
                );
            }
        }
    }

    #[test]
    fn s_mode_paging_drills_down_past_solver_l2_and_l1_ptes() {
        let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000_0013u32.to_le_bytes());
        let root_table = 0x8020_0000u64;
        let l1_table = 0x8020_1000u64;
        let l0_table = 0x8020_2000u64;
        let [start, _] = case.riscv().replay.harness.reserved;

        // 构造 Sv39 页表：L2[2] -> l1_table，L1[0] -> l0_table，L0[256]（0x8010_0000 数据页，位于 reserved 之外但在同一 2MiB 块内）由求解器占用。
        let l2_slot = pte_address(root_table, start, 2);
        let l1_slot = pte_address(l1_table, start, 1);
        let solver_data_l0_slot = pte_address(l0_table, 0x8010_0000, 0);
        let l2_pte = RiscvPte::new(l1_table >> 12, 0x01).bits;
        let l1_pte = RiscvPte::new(l0_table >> 12, 0x01).bits;
        let solver_data_pte = RiscvPte::new(0x8010_0000 >> 12, 0xc7).bits; // V|R|W|A|D

        case.riscv_mut().privilege = Privilege::Supervisor;
        case.riscv_mut().satp = (8u64 << 60) | (root_table >> 12);
        case.expected = ExpectedOutcome::Retired {
            next_pc: case.riscv().pc + 4,
            post_privilege: Privilege::Supervisor,
            checks: Default::default(),
        };
        case.memory_writes = vec![
            MemoryWrite { address: l2_slot, value: l2_pte, expected_value: l2_pte },
            MemoryWrite { address: l1_slot, value: l1_pte, expected_value: l1_pte },
            MemoryWrite { address: solver_data_l0_slot, value: solver_data_pte, expected_value: solver_data_pte },
        ];

        case.riscv_mut().pmp_entries = vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2fffffff, cfg: 0x1d }];
        assert!(prepare_memory(&case, EntryMode::Mprv).is_err());
        let address = pte_address(l0_table, case.riscv().pc, 0);
        let value = RiscvPte::new(case.riscv().pc >> 12, 0xcb).bits;
        case.memory_writes.push(MemoryWrite { address, value, expected_value: value });
        let (writes, _, _) = prepare_memory(&case, EntryMode::Mprv).unwrap();
        // 求解器原有 3 条 PTE 必须原封不动保留。
        assert_eq!(writes.iter().find(|w| w.address == l2_slot).unwrap().value, l2_pte);
        assert_eq!(writes.iter().find(|w| w.address == l1_slot).unwrap().value, l1_pte);
        assert_eq!(writes.iter().find(|w| w.address == solver_data_l0_slot).unwrap().value, solver_data_pte);
        assert_eq!(writes.len(), 4);
        assert_eq!(writes[3].value, 0x200004cb);
        assert!(prepare(&case, EntryMode::Mprv, None, true).is_ok());
    }

    #[test]
    fn u_mode_paging_maps_harness_with_u_bit_and_preserves_solver_ptes() {
        let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000_0013u32.to_le_bytes());
        let root_table = 0x8010_0000u64;
        let l1_table = 0x8010_1000u64;
        let [start, _end] = case.riscv().replay.harness.reserved;

        // 构造 Sv39 页表：L2[2] -> l1_table，L1[1]（0x8020_0000）被求解器数据叶 PTE 占用。
        let l2_slot = pte_address(root_table, start, 2);
        let solver_l1_slot = pte_address(l1_table, 0x8020_0000, 1);
        let l2_pte = RiscvPte::new(l1_table >> 12, 0x01).bits;
        let solver_l1_pte = RiscvPte::new(0x8020_0000 >> 12, 0xd7).bits; // V|R|W|U|A|D

        case.riscv_mut().privilege = Privilege::User;
        case.riscv_mut().satp = (8u64 << 60) | (root_table >> 12);
        case.expected = ExpectedOutcome::Retired {
            next_pc: case.riscv().pc + 4,
            post_privilege: Privilege::User,
            checks: Default::default(),
        };
        case.memory_writes = vec![
            MemoryWrite { address: l2_slot, value: l2_pte, expected_value: l2_pte },
            MemoryWrite { address: solver_l1_slot, value: solver_l1_pte, expected_value: solver_l1_pte },
        ];

        case.riscv_mut().pmp_entries = vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2fffffff, cfg: 0x1d }];
        assert!(prepare_memory(&case, EntryMode::Mprv).is_err());
        case.memory_writes.push(MemoryWrite { address: l1_table, value: 0x200000db, expected_value: 0x200000db });
        let (writes, _, _) = prepare_memory(&case, EntryMode::Mprv).unwrap();
        let harness_l1_slot = pte_address(l1_table, start, 1);
        let expected_u_leaf = RiscvPte::new((start & !((1 << 21) - 1)) >> 12, 0xdb).bits;
        assert_eq!(writes.iter().find(|w| w.address == harness_l1_slot).unwrap().value, expected_u_leaf);
        assert_eq!(writes.iter().find(|w| w.address == solver_l1_slot).unwrap().value, solver_l1_pte);
        assert!(prepare(&case, EntryMode::Mprv, None, true).is_ok());

        // 若同一条样本同时需要 S 态和 U 态取指（如 S 态入口退休到 U 态），必须清晰拒绝。
        case.riscv_mut().privilege = Privilege::Supervisor;
        assert_eq!(
            prepare(&case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnobservableState("S 态测试桩取指映射".into()))
        );
    }

    #[test]
    fn written_mstatus_after_mret_entry_clears_stale_mprv_and_preserves_dirty_bits() {
        // 复现 VexiiRiscv 7m 跑（entry_mode = "mprv"）中非代理指令走 mret 入口且写入 mstatus（如 FS=Dirty）时的期望构造：
        // 入口 mret 进入 U/S 态已清零 MPRV，因此即便 Sail 后态仍保留前态 MPRV=1，回放检查也必须清零 MPRV。
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv.toml");
        let config = PlatformConfig::load(&path, None).unwrap().unwrap();
        let platform = Platform::from_config(config, &Default::default()).unwrap();

        let mut pre = BTreeMap::new();
        // fcvt / fsgnj 类 RV64D 指令（非代理），在 User 态执行并使 FS: Initial(01) -> Dirty(11), SD: 0 -> 1。
        pre.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x4012_1053u32)}));
        pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        pre.insert("cur_privilege".into(), json!({"enum": "User"}));
        pre.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0002_2000u64)}}}),
        );
        pre.insert("misa".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0014_112du64)}}}));
        pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0xffu64)}));
        pre.insert("f0".into(), json!({"bits": format!("{:064b}", 0u64)}));
        pre.insert("f4".into(), json!({"bits": format!("{:064b}", 0u64)}));
        pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));
        let mut post = pre.clone();
        post.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_000a_0002_6000u64)}}}),
        );
        let mut sample = Sample {
            terminal: Terminal::Normal,
            schema_version: 1,
            sample_id: 70,
            mode: "fast".into(),
            path_signature: 0,
            clause_id: "zF_UN_RM_FF_TYPE_D".into(),
            class_id: Some(0),
            truncated: false,
            pre_registers: pre,
            post_registers: post,
            checks: Default::default(),
            isa_state: BTreeMap::from([("$instruction".into(), "fsgnjn.d f0, f4, f4".into())]),
            pre_tags: Default::default(),
            post_tags: Default::default(),
            pre_memory: Vec::new(),
            post_memory: Vec::new(),
            result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
            ret_val: "Retire_Success(())".into(),
            shadow: None,
        };
        sample.checks.written_registers.insert("mstatus".into());
        sample.checks.written_registers.insert("f0".into());

        let case = platform.isa().generate_case(&sample).unwrap();
        let harness = prepare(&case, EntryMode::Mprv, None, true).unwrap();
        // 入口安装保留前态 MPRV=1 供 mret 前检查，但 mret 进入 User 态后清除 MPRV，
        // 随后 s_return: ecall（User->Machine）写入 MPP=0、MPIE=0、MIE=0，最终快照期望必须为 0x8000000a00006000。
        assert!(harness.init.contains("li t0, 0xa00022000\n    csrw sscratch, t0"));
        assert!(harness.init.contains("    mret\n"));
        assert!(harness.fallthrough.contains("s_return:\n    ecall\n"));
        assert!(harness.checks.contains("ld t1, 256(t0)\n    li t2, 0x8000000a00006000\n    bne t1, t2, fail_csr"));
        assert!(!harness.checks.contains("0x8000000a00026000"));

        // M 态载荷执行 mret 返回 U 态时，Sail 自身已清零 MPRV，加上 s_return: ecall 后也必须保持 MPRV=0。
        let mut mret_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x3020_0073u32.to_le_bytes());
        mret_case.riscv_mut().privilege = Privilege::Machine;
        mret_case.riscv_mut().status = 0x0000_000a_0002_0080; // MPP=User, MPIE=1, MPRV=1
        mret_case.riscv_mut().pmp_entries =
            vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2003_ffff, cfg: 0x1f }];
        mret_case.riscv_mut().post_values.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0088u64)}}}), // Sail mret 清 MPRV, MIE=1, MPIE=1
        );
        let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
        checks.written_registers.insert("mstatus".into());
        mret_case.expected = ExpectedOutcome::Retired { next_pc: 0x8000_1004, post_privilege: Privilege::User, checks };
        let xs_harness = prepare(&mret_case, EntryMode::Mprv, None, true).unwrap();
        assert!(xs_harness.init.contains("    j payload_ins\n"));
        assert!(xs_harness.fallthrough.contains("s_return:\n    ecall\n"));
        // ecall 从 User 陷入 M 态：MPP=0, MPIE=1(原 MIE=1), MIE=0, MDT=1(0x400_0000_0000), MPRV=0 -> 0x0000_040a_0000_0080
        assert!(xs_harness.checks.contains("ld t1, 256(t0)\n    li t2, 0x40a00000080\n    bne t1, t2, fail_csr"));

        // S 态入口走 mret 且 csrrw sstatus 改写 mstatus（Sail 保留 MPRV=1）时，同样必须清零 MPRV 并保留写后 sstatus 位。
        let mut s_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x1000_9173u32.to_le_bytes()); // csrrw x2, sstatus, x1
        s_case.riscv_mut().privilege = Privilege::Supervisor;
        s_case.riscv_mut().status = 0x0000_000a_0002_0808; // MPP=S(1), MPRV=1, MIE=1
        s_case.riscv_mut().pmp_entries = vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2003_ffff, cfg: 0x1f }];
        s_case.riscv_mut().post_values.insert(
            "mstatus".into(),
            json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0006_080au64)}}}), // Sail 置 SUM(bit 18)|SIE(bit 1) 并保留 MPRV=1
        );
        s_case.riscv_mut().post_values.insert("x2".into(), json!({"bits": format!("{:064b}", 0u64)}));
        let mut s_checks = isla_lib::executor::samples::ExpectedStateChecks::default();
        s_checks.written_registers.insert("mstatus".into());
        s_checks.written_registers.insert("x2".into());
        s_case.expected =
            ExpectedOutcome::Retired { next_pc: 0x8000_1004, post_privilege: Privilege::Supervisor, checks: s_checks };
        let s_harness = prepare(&s_case, EntryMode::Mprv, None, true).unwrap();
        assert!(s_harness.init.contains("    mret\n"));
        assert!(s_harness.fallthrough.contains("s_return:\n    ecall\n"));
        // 期望值：SUM=1(0x40000), SIE=1(0x2), MPP=S(0x800), MPIE=1(0x80), MIE=0, MDT=1(0x400_0000_0000), MPRV=0 -> 0x40a00040882
        assert!(s_harness.checks.contains("ld t1, 256(t0)\n    li t2, 0x40a00040882\n    bne t1, t2, fail_csr"));
    }

    #[test]
    fn custom_csr_masks_from_platform_harness_override_defaults() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let load_config = || {
            let mut config = PlatformConfig::load(&path, None).unwrap().unwrap();
            // 保持平台 misa 与样本 misa（无 H 位）一致以独立验证 medeleg_mask/mideleg_mask/mie_mask。
            config.harness["csr_init"]["misa"] = toml::Value::String("0x800000000034112f".into());
            config
        };

        let make_csr_case = |config: PlatformConfig, csr_name: &str, csr_num: u32, csr_val: u64| {
            let platform = Platform::from_config(config, &Default::default()).unwrap();
            let encoding = (csr_num << 20) | (0b010 << 12) | (1 << 7) | 0x73; // csrrs x1, csr, x0
            let mut pre = BTreeMap::new();
            pre.insert("$encoding".into(), json!({"bits": format!("{encoding:032b}")}));
            pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
            pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("cur_privilege".into(), json!({"enum": "Machine"}));
            pre.insert(
                "mstatus".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0000u64)}}}),
            );
            pre.insert(
                "misa".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0034_112fu64)}}}),
            );
            pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
            pre.insert(csr_name.into(), json!({"struct": {"bits": {"bits": format!("{csr_val:064b}")}}}));
            pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));
            let mut post = pre.clone();
            post.insert("x1".into(), json!({"bits": format!("{csr_val:064b}")}));
            let mut sample = Sample {
                terminal: Terminal::Normal,
                schema_version: 1,
                sample_id: 1,
                mode: "fast".into(),
                path_signature: 0,
                clause_id: "zCSRReg".into(),
                class_id: Some(0),
                truncated: false,
                pre_registers: pre,
                post_registers: post,
                checks: Default::default(),
                isa_state: BTreeMap::from([("$instruction".into(), format!("csrrs x1, {csr_name}, x0"))]),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
                ret_val: "Retire_Success(())".into(),
                shadow: None,
            };
            sample.checks.written_registers.insert("x1".into());
            platform.isa().generate_case(&sample).unwrap()
        };

        // 默认掩码 (0xb1ff / 0x222 / 0xaaa) 应拦截超出掩码的位。
        for (name, num, val) in
            [("medeleg", 0x302u32, 1u64 << 14), ("mideleg", 0x303, 1u64 << 10), ("mie", 0x304, 1u64 << 12)]
        {
            let case = make_csr_case(load_config(), name, num, val);
            assert_eq!(
                prepare(&case, EntryMode::Mprv, None, true).err(),
                Some(CaseGenerationError::UnobservableState(name.into()))
            );
        }

        // 在 [platform.harness] 中配置自定义掩码后应放行并按该掩码装载。
        for (name, num, val) in
            [("medeleg", 0x302u32, 1u64 << 14), ("mideleg", 0x303, 1u64 << 10), ("mie", 0x304, 1u64 << 12)]
        {
            let mut custom_config = load_config();
            let harness_tbl = custom_config.harness.as_table_mut().unwrap();
            harness_tbl.insert("medeleg_mask".into(), toml::Value::String("0xf1ff".into()));
            harness_tbl.insert("mideleg_mask".into(), toml::Value::Integer(0x622));
            harness_tbl.insert("mie_mask".into(), toml::Value::String("0x1aaa".into()));
            let case = make_csr_case(custom_config, name, num, val);
            let harness = prepare(&case, EntryMode::Mprv, None, true).unwrap();
            assert!(harness.init.contains(&format!("    li t0, {val:#x}\n    csrw {num:#x}, t0")));
        }

        // 收紧 medeleg_mask 时，原本在默认 0xb1ff 范围内的位也应被拦截。
        let mut narrow_config = load_config();
        narrow_config.harness.as_table_mut().unwrap().insert("medeleg_mask".into(), toml::Value::Integer(0x100));
        let narrow_case = make_csr_case(narrow_config, "medeleg", 0x302, 0x200);
        assert_eq!(
            prepare(&narrow_case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnobservableState("medeleg".into()))
        );

        // RV32 上超出 32 位 XLEN 的掩码应在解析配置时报错。
        let rv32_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv32_ibex.toml");
        let mut rv32_config = PlatformConfig::load(&rv32_path, None).unwrap().unwrap();
        rv32_config
            .harness
            .as_table_mut()
            .unwrap()
            .insert("medeleg_mask".into(), toml::Value::String("0x100000000".into()));
        assert!(crate::isarch::isa::riscv::Riscv32Isa::replay_config(&rv32_config.architecture, &rv32_config.harness)
            .is_err());
    }

    #[test]
    fn h_extension_mideleg_hardwired_bits_and_unrelated_csr_delegation_pruning() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let config = PlatformConfig::load(&path, None).unwrap().unwrap();
        assert_eq!(config.harness["csr_init"]["misa"].as_str(), Some("0x80000000003411af"));
        let platform = Platform::from_config(config, &Default::default()).unwrap();

        let base_sample = |encoding: u32, instruction: &str| {
            let mut pre = BTreeMap::new();
            pre.insert("$encoding".into(), json!({"bits": format!("{encoding:032b}")}));
            pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
            pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("cur_privilege".into(), json!({"enum": "Machine"}));
            pre.insert(
                "mstatus".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0000u64)}}}),
            );
            // Sail 样本不含 H 位（bit 7 == 0），平台 csr_init.misa 含 H 位（0x...af）。
            pre.insert(
                "misa".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0034_112fu64)}}}),
            );
            pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
            pre.insert("pmpaddr_n".into(), json!({"vector": vec![json!({"bits": "0".repeat(64)}); 64]}));
            pre.insert(
                "pmpcfg_n".into(),
                json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}),
            );
            pre.insert("x1".into(), json!({"bits": format!("{:064b}", 41u64)}));
            pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));
            let mut post = pre.clone();
            post.insert("x3".into(), json!({"bits": format!("{:064b}", 42u64)}));
            let mut sample = Sample {
                terminal: Terminal::Normal,
                schema_version: 1,
                sample_id: 10,
                mode: "fast".into(),
                path_signature: 0,
                clause_id: "zITYPE".into(),
                class_id: Some(0),
                truncated: false,
                pre_registers: pre,
                post_registers: post,
                checks: Default::default(),
                isa_state: BTreeMap::from([("$instruction".into(), instruction.into())]),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result: json!({"ctor": "Retire_Success", "value": {"unit": true}}),
                ret_val: "Retire_Success(())".into(),
                shadow: None,
            };
            sample.checks.written_registers.insert("x3".into());
            sample
        };

        // 1. 非 CSR 样本保持 mideleg=0x202、mie=0xa2、sie：
        //    init 写入 0x202 后按 0x202 | 0x1444 = 0x1646 回读校验；checks 中 mideleg 期望 0x1646，sie 保持 0xa2 & 0x202 = 0x2。
        let mut non_csr = base_sample(0x0010_8193, "addi x3, x1, 1");
        non_csr
            .pre_registers
            .insert("mideleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x202u64)}}}));
        non_csr.pre_registers.insert("mie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa2u64)}}}));
        non_csr.pre_registers.insert("sie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x2u64)}}}));
        for reg in ["mideleg", "mie", "sie"] {
            non_csr.checks.preserved_registers.insert(reg.into());
        }
        let non_csr_case = platform.isa().generate_case(&non_csr).unwrap();
        let non_csr_harness = prepare(&non_csr_case, EntryMode::Mret, None, true).unwrap();
        assert!(non_csr_harness.init.contains(
            "    li t0, 0x202\n    csrw 0x303, t0\n    li t0, 0x1646\n    csrr t1, 0x303\n    bne t1, t0, fail_init\n"
        ));
        assert!(non_csr_harness.checks.contains("    csrr t1, 0x303\n    li t2, 0x1646\n    bne t1, t2, fail_csr\n"));
        assert!(non_csr_harness.checks.contains("    csrr t1, 0x104\n    li t2, 0x2\n    bne t1, t2, fail_csr\n"));

        // 2. 读取别名 sie (0x104) 时装载 mideleg=0x0、mie=0x0，mideleg 回读与后态校验均为 0x1444，sie 为 0x0。
        let mut read_sie = base_sample(0x1040_21f3, "csrrs x3, sie, x0");
        read_sie.post_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 0u64)}));
        read_sie
            .pre_registers
            .insert("mideleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        read_sie.pre_registers.insert("mie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        read_sie.pre_registers.insert("sie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        read_sie.checks.preserved_registers.insert("mideleg".into());
        read_sie.checks.preserved_registers.insert("sie".into());
        let read_sie_case = platform.isa().generate_case(&read_sie).unwrap();
        let read_sie_harness = prepare(&read_sie_case, EntryMode::Mret, None, true).unwrap();
        assert!(read_sie_harness.init.contains(
            "    li t0, 0x0\n    csrw 0x303, t0\n    li t0, 0x1444\n    csrr t1, 0x303\n    bne t1, t0, fail_init\n"
        ));
        assert!(read_sie_harness.checks.contains("    csrr t1, 0x303\n    li t2, 0x1444\n    bne t1, t2, fail_csr\n"));
        assert!(read_sie_harness.checks.contains("    csrr t1, 0x104\n    li t2, 0x0\n    bne t1, t2, fail_csr\n"));

        // 3. 载荷直接访问 0x303 (mideleg) 必须像直接访问 0x301 (misa) 一样返回 unobservable("mideleg")。
        let mut direct_mideleg = base_sample(0x3030_21f3, "csrrs x3, mideleg, x0");
        direct_mideleg
            .pre_registers
            .insert("mideleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
        direct_mideleg.post_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 0u64)}));
        let direct_case = platform.isa().generate_case(&direct_mideleg).unwrap();
        assert_eq!(
            prepare(&direct_case, EntryMode::Mret, None, true).err(),
            Some(CaseGenerationError::UnobservableState("mideleg".into()))
        );

        // 4. 双侧 csr_init.misa 对 H 位不一致时，任何需装载校验 mideleg 的样本均返回 unobservable("mideleg")。
        let mut asym_config = PlatformConfig::load(&path, None).unwrap().unwrap();
        asym_config.harness["csr_init"]["misa"] = toml::Value::Table(toml::map::Map::from_iter([
            ("dut".into(), toml::Value::String("0x80000000003411af".into())),
            ("reference".into(), toml::Value::String("0x800000000034112f".into())),
        ]));
        let asym_platform = Platform::from_config(asym_config, &Default::default()).unwrap();
        let asym_case = asym_platform.isa().generate_case(&non_csr).unwrap();
        assert_eq!(
            prepare(&asym_case, EntryMode::Mret, None, true).err(),
            Some(CaseGenerationError::UnobservableState("mideleg".into()))
        );

        // 5. 执行无关 CSR 指令（如 csrrs x3, fflags, x0）时，不装载也不校验合并残留的 preserved medeleg/mideleg/mie。
        let mut unrelated_csr = base_sample(0x0010_21f3, "csrrs x3, fflags, x0");
        unrelated_csr.pre_registers.insert("fcsr".into(), json!({"bits": "00010101"}));
        unrelated_csr.post_registers.insert("x3".into(), json!({"bits": format!("{:064b}", 0x15u64)}));
        unrelated_csr
            .pre_registers
            .insert("medeleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x100u64)}}}));
        unrelated_csr
            .pre_registers
            .insert("mideleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0x202u64)}}}));
        unrelated_csr
            .pre_registers
            .insert("mie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0xa2u64)}}}));
        for reg in ["medeleg", "mideleg", "mie"] {
            unrelated_csr.checks.preserved_registers.insert(reg.into());
        }
        let unrelated_case = platform.isa().generate_case(&unrelated_csr).unwrap();
        let unrelated_harness = prepare(&unrelated_case, EntryMode::Mret, None, true).unwrap();
        for csr_num in ["0x302", "0x303", "0x304"] {
            assert!(!unrelated_harness.init.contains(&format!("csrw {csr_num}, t0")), "不应装载残留 {csr_num}");
            assert!(!unrelated_harness.checks.contains(&format!("csrr t1, {csr_num}")), "不应校验残留 {csr_num}");
        }

        // 6. 样本缺省 misa（sys.csrs.get("misa") == None）时，仍从平台 csr_init.misa 推导 H 扩展只读 1 位：
        //    非直接访问 mideleg 期望 0x1646，直接访问 0x303 报 unobservable("mideleg")。
        let mut no_misa_non_csr = non_csr.clone();
        no_misa_non_csr.pre_registers.remove("misa");
        no_misa_non_csr.post_registers.remove("misa");
        let no_misa_case = platform.isa().generate_case(&no_misa_non_csr).unwrap();
        let no_misa_harness = prepare(&no_misa_case, EntryMode::Mret, None, true).unwrap();
        assert!(no_misa_harness.init.contains(
            "    li t0, 0x202\n    csrw 0x303, t0\n    li t0, 0x1646\n    csrr t1, 0x303\n    bne t1, t0, fail_init\n"
        ));
        assert!(no_misa_harness.checks.contains("    csrr t1, 0x303\n    li t2, 0x1646\n    bne t1, t2, fail_csr\n"));

        let mut no_misa_direct = direct_mideleg.clone();
        no_misa_direct.pre_registers.remove("misa");
        no_misa_direct.post_registers.remove("misa");
        let no_misa_direct_case = platform.isa().generate_case(&no_misa_direct).unwrap();
        assert_eq!(
            prepare(&no_misa_direct_case, EntryMode::Mret, None, true).err(),
            Some(CaseGenerationError::UnobservableState("mideleg".into()))
        );

        // 7. writable_misa 包含 H 位触发 misa_switch（运行期 H=0，check_result 恢复 reset_misa 后 H=1）：
        //    init 按运行期 H=0 期望 0x202 回读，check_result 恢复 reset_misa 后按 H=1 期望 0x1646。
        let mut writable_h_case = platform.isa().generate_case(&non_csr).unwrap();
        let mut writable_replay = (*writable_h_case.riscv().replay).clone();
        writable_replay.writable_misa_mask = misa_extension(b'H');
        writable_h_case.riscv_mut().replay = std::sync::Arc::new(writable_replay);
        let writable_h_harness = prepare(&writable_h_case, EntryMode::Mret, None, true).unwrap();
        assert!(writable_h_harness
            .init
            .contains("    li t0, 0x202\n    csrw 0x303, t0\n    csrr t1, 0x303\n    bne t1, t0, fail_init\n"));
        assert!(writable_h_harness
            .checks
            .contains("    csrr t1, 0x303\n    li t2, 0x1646\n    bne t1, t2, fail_csr\n"));
    }

    #[test]
    fn standalone_sc_with_reservation_valid_false_is_accepted_and_true_is_rejected() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_xiangshan.toml");
        let config = PlatformConfig::load(&path, None).unwrap().unwrap();
        let platform = Platform::from_config(config, &Default::default()).unwrap();

        let make_sc_sample = |encoding: u32, addr: u64, reservation_valid: bool, retired: bool| {
            let mut pre = BTreeMap::new();
            pre.insert("$encoding".into(), json!({"bits": format!("{encoding:032b}")}));
            pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
            pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("cur_privilege".into(), json!({"enum": "Machine"}));
            pre.insert(
                "mstatus".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x0000_000a_0000_0000u64)}}}),
            );
            pre.insert(
                "misa".into(),
                json!({"struct": {"bits": {"bits": format!("{:064b}", 0x8000_0000_0034_112fu64)}}}),
            );
            pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
            pre.insert("pmpaddr_n".into(), json!({"vector": vec![json!({"bits": "0".repeat(64)}); 64]}));
            pre.insert(
                "pmpcfg_n".into(),
                json!({"vector": vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64]}),
            );
            pre.insert("x5".into(), json!({"bits": format!("{addr:064b}")}));
            pre.insert("x6".into(), json!({"bits": format!("{:064b}", 0x1234_5678u64)}));
            pre.insert("x7".into(), json!({"bits": format!("{:064b}", 0u64)}));
            pre.insert("reservation_valid".into(), json!({"bool": reservation_valid}));
            pre.insert("reservation_addr".into(), json!({"bits": format!("{:048b}", 0u64)}));
            pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));

            let mut post = pre.clone();
            let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
            let (result, ret_val) = if retired {
                post.insert("x7".into(), json!({"bits": format!("{:064b}", 1u64)}));
                post.insert("reservation_valid".into(), json!({"bool": false}));
                checks.written_registers.insert("x7".into());
                checks.written_registers.insert("reservation_valid".into());
                (json!({"ctor": "Retire_Success", "value": {"unit": true}}), "Retire_Success(())".into())
            } else {
                checks.preserved_registers.insert("x7".into());
                checks.preserved_registers.insert("reservation_valid".into());
                (
                    json!({"ctor": "Memory_Exception", "value": {"struct": {
                        "tuple#%bv64_%union zExceptionType0": {"bits": format!("{addr:064b}")},
                        "tuple#%bv64_%union zExceptionType1": {"ctor": "E_SAMO_Addr_Align", "value": {"unit": true}}
                    }}}),
                    "Memory_Exception(...)".into(),
                )
            };

            Sample {
                terminal: Terminal::Normal,
                schema_version: 1,
                sample_id: 2,
                mode: "fast".into(),
                path_signature: 0,
                clause_id: "zSTORECON".into(),
                class_id: Some(0),
                truncated: false,
                pre_registers: pre,
                post_registers: post,
                checks,
                isa_state: BTreeMap::from([("$instruction".into(), "sc.d x7, x6, (x5)".into())]),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result,
                ret_val,
                shadow: None,
            }
        };

        // 1. 独立 SC.D（reservation_valid = false）预期 rd = 1 退休：必须放行并生成校验代码。
        let sc_d = 0x1862_b3afu32; // sc.d x7, x6, (x5)
        let retired_case = platform.isa().generate_case(&make_sc_sample(sc_d, 0x8020_0000, false, true)).unwrap();
        let harness = prepare(&retired_case, EntryMode::Mprv, None, true).unwrap();
        assert!(harness.payload.contains(".4byte 0x1862b3af"));
        assert!(harness.checks.contains("ld t1, 56(t0)\n    li t2, 0x1\n    bne t1, t2, fail_rd"));

        // 2. 独立 SC.W（reservation_valid = false）触发非对齐同步陷入：必须放行并校验 cause=6 与 mtval。
        let sc_w = 0x1862_a3afu32; // sc.w x7, x6, (x5)
        let trap_case = platform.isa().generate_case(&make_sc_sample(sc_w, 0x8020_0002, false, false)).unwrap();
        let trap_harness = prepare(&trap_case, EntryMode::Mprv, None, true).unwrap();
        assert!(trap_harness.payload.contains(".4byte 0x1862a3af"));
        assert!(trap_harness.capture.contains("li t1, 6\n    xor a2, s0, t1"));
        assert!(trap_harness.capture.contains("li t1, 0x80200002"));

        // 3. reservation_valid = true 仍必须返回 UnloadableReservation。
        let active_case = platform.isa().generate_case(&make_sc_sample(sc_d, 0x8020_0002, true, false)).unwrap();
        assert_eq!(
            prepare(&active_case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnloadableReservation)
        );

        // 4. reservation_valid = false 但声称有内存写入的独立 SC 必须返回 UnloadableReservation。
        let mut fake_write_case =
            platform.isa().generate_case(&make_sc_sample(sc_d, 0x8020_0000, false, true)).unwrap();
        fake_write_case.memory_writes.push(MemoryWrite { address: 0x8020_0000, value: 0, expected_value: 1 });
        assert_eq!(
            prepare(&fake_write_case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnloadableReservation)
        );

        // 5. LR -> SC 链即便前态 reservation_valid = false 也必须返回 UnloadableReservation。
        let mut lr_sc_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x1002_b3afu32.to_le_bytes());
        lr_sc_case.riscv_mut().reservation_valid = Some(false);
        lr_sc_case.chained_suffix = vec![sc_d.to_le_bytes().to_vec()];
        assert_eq!(
            prepare(&lr_sc_case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnloadableReservation)
        );
    }

    #[test]
    fn cbo_flush_initial_memory_controls_cache_flush_in_program_init() {
        let mut case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x0000_0013u32.to_le_bytes());
        let mut replay_false = (*case.riscv().replay).clone();
        replay_false.harness.cbo_flush_initial_memory = false;
        case.riscv_mut().replay = std::sync::Arc::new(replay_false);
        let without_flush = prepare(&case, EntryMode::Mret, None, true).unwrap();
        assert!(!without_flush.init.contains("0x0023200f"));
        assert!(!without_flush.init.contains("fence iorw, iorw"));
        assert!(!without_flush.checks.contains("0x002e200f"));
        assert!(!without_flush.checks.contains("cbo.flush"));
        assert!(!without_flush.checks.contains("fence iorw, iorw"));
        assert!(without_flush.init.contains(
            "1:  beq t0, t3, 2f\n    ld t1, 0(t0)\n    ld t2, 8(t0)\n    sd t2, 0(t1)\n    addi t0, t0, 16\n    j 1b\n2:\n    fence rw, rw\n    fence.i\n"
        ));
        assert!(without_flush.checks.contains(
            "    la t1, expected_memory\n    la t2, expected_memory_end\n1:  beq t1, t2, 2f\n    ld t3, 0(t1)\n    ld t4, 8(t1)\n    ld t3, 0(t3)\n    bne t3, t4, fail_memory\n    addi t1, t1, 16\n    j 1b\n2:\n"
        ));

        let mut replay_true = (*case.riscv().replay).clone();
        replay_true.harness.cbo_flush_initial_memory = true;
        case.riscv_mut().replay = std::sync::Arc::new(replay_true);
        let with_flush = prepare(&case, EntryMode::Mret, None, true).unwrap();
        assert!(with_flush.init.contains(
            "1:  beq t0, t3, 2f\n    ld t1, 0(t0)\n    ld t2, 8(t0)\n    sd t2, 0(t1)\n    fence iorw, iorw\n    .4byte 0x0023200f # cbo.flush 0(t1)\n    addi t0, t0, 16\n    j 1b\n2:\n    fence iorw, iorw\n    fence.i\n"
        ));
        assert!(with_flush.checks.contains(
            "    la t1, expected_memory\n    la t2, expected_memory_end\n1:  beq t1, t2, 2f\n    ld t3, 0(t1)\n    ld t4, 8(t1)\n    fence iorw, iorw\n    .4byte 0x002e200f # cbo.flush 0(t3)\n    fence iorw, iorw\n    ld t3, 0(t3)\n    bne t3, t4, fail_memory\n    addi t1, t1, 16\n    j 1b\n2:\n"
        ));
    }

    #[cfg(feature = "fuzz-shadow")]
    #[test]
    fn chained_xret_sync_trap_uses_trapping_step_source_privilege_across_platforms() {
        use crate::isarch::fuzz::platform::observation::{compare, ComparisonScope, ObservedSideOutcome, SideStatus};
        use crate::isarch::fuzz::platform::runners::spike::{decode_exit, Backend};
        use crate::isarch::fuzz::platform::runners::testbench_server;
        use isla_lib::executor::samples::ShadowSpec;

        let make_chained_xret_trap_sample = |first_insn: u32,
                                             clause_id: &str,
                                             pre_mstatus: u64,
                                             post_mstatus: u64,
                                             post_priv: &str,
                                             medeleg: u64,
                                             grant_pmp: bool| {
            let mut pre = BTreeMap::new();
            pre.insert("$encoding".into(), json!({"bits": format!("{first_insn:032b}")}));
            pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
            pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("cur_privilege".into(), json!({"enum": "Machine"}));
            pre.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{pre_mstatus:064b}")}}}));
            pre.insert("medeleg".into(), json!({"struct": {"bits": {"bits": format!("{medeleg:064b}")}}}));
            pre.insert("mideleg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
            pre.insert("mie".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
            pre.insert("satp".into(), json!({"bits": format!("{:064b}", 0u64)}));
            pre.insert("sepc".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("mepc".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
            pre.insert("stvec".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
            pre.insert("menvcfg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
            pre.insert("senvcfg".into(), json!({"struct": {"bits": {"bits": format!("{:064b}", 0u64)}}}));
            let mut pmpaddr = vec![json!({"bits": "0".repeat(64)}); 64];
            let mut pmpcfg = vec![json!({"struct": {"bits": {"bits": "00000000"}}}); 64];
            if grant_pmp {
                pmpaddr[0]["bits"] = json!(format!("{:064b}", 0x2000_3fffu64));
                pmpcfg[0]["struct"]["bits"]["bits"] = json!("00011111");
            }
            pre.insert("pmpaddr_n".into(), json!({"vector": pmpaddr}));
            pre.insert("pmpcfg_n".into(), json!({"vector": pmpcfg}));
            pre.insert("__isla_use_extra_ops".into(), json!({"bool": false}));

            let mut post = pre.clone();
            post.insert("cur_privilege".into(), json!({"enum": post_priv}));
            post.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{post_mstatus:064b}")}}}));
            post.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1008u64)}));

            let mut checks = isla_lib::executor::samples::ExpectedStateChecks::default();
            checks.written_registers.extend(["cur_privilege".into(), "mstatus".into(), "nextPC".into()]);
            checks.preserved_registers.extend(["medeleg".into(), "mideleg".into(), "mie".into(), "satp".into()]);

            Sample {
                terminal: Terminal::Normal,
                schema_version: 1,
                sample_id: 297,
                mode: "merge".into(),
                path_signature: 0,
                clause_id: clause_id.into(),
                class_id: Some(0),
                truncated: false,
                pre_registers: pre,
                post_registers: post,
                checks,
                isa_state: BTreeMap::new(),
                pre_tags: Default::default(),
                post_tags: Default::default(),
                pre_memory: Vec::new(),
                post_memory: Vec::new(),
                result: json!({"ctor": "Illegal_Instruction", "value": {"unit": true}}),
                ret_val: "Illegal_Instruction(())".into(),
                shadow: Some(ShadowSpec {
                    topology: "chained_sequence".into(),
                    // 0x00005263 (bge x0, x0, +4) -> 0x30200073 (mret)
                    chained_suffix: vec![0x0000_5263u32.to_le_bytes().to_vec(), 0x3020_0073u32.to_le_bytes().to_vec()],
                    main_certified: true,
                    chain_certified: true,
                    actual_certified: true,
                    installed: true,
                    ..Default::default()
                }),
            }
        };

        // 1. 复现 sample_id=297：M 态 sret(SPP=0) -> bge x0,x0,+4 -> U 态 mret 触发 Illegal_Instruction(cause=2)。
        // 即使前态 mstatus.MPP = 3 (Machine)，sret 不会清零 MPP，post_registers["mstatus"] 仍带 MPP=3，
        // 真实陷入来源特权级必须从末步活跃特权级精确推导为 User (MPP=0)，绝不能误取 Machine (MPP=3)。
        let sret_u_sample = make_chained_xret_trap_sample(
            0x1020_0073,
            "zSRET",
            0x0000_000a_0000_1800,
            0x0000_000a_0000_1820,
            "User",
            0,
            true,
        );
        // 2. M 态 mret(MPP=Supervisor) -> bge x0,x0,+4 -> S 态 mret 触发 Illegal_Instruction(cause=2)。
        // mret 执行后 post_registers["mstatus"] 的 MPP=0、SPP=0 均已被清零，真实陷入来源特权级仍必须精确为 Supervisor (MPP=1)。
        let mret_s_sample = make_chained_xret_trap_sample(
            0x3020_0073,
            "zMRET",
            0x0000_000a_0000_0800,
            0x0000_000a_0000_0080,
            "Supervisor",
            0,
            true,
        );

        for (config_rel, dummy_root) in [
            ("configs/riscv64_vexiiriscv_testbench.toml", Some(Path::new("/platforms"))),
            ("configs/riscv64_xiangshan.toml", None),
            ("configs/riscv64_boom.toml", Some(Path::new("/platforms"))),
        ] {
            let cfg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join(config_rel);
            let cfg = PlatformConfig::load(&cfg_path, dummy_root).unwrap().unwrap();
            let platform = Platform::from_config(cfg, &Default::default()).unwrap();

            for (sample, expected_priv, expected_mpp) in
                [(&sret_u_sample, Privilege::User, 0u64), (&mret_s_sample, Privilege::Supervisor, 1u64)]
            {
                let case = platform.isa().generate_case(sample).unwrap();
                assert_eq!(case.riscv().privilege, Privilege::Machine);
                assert!(matches!(
                    case.expected,
                    ExpectedOutcome::SyncTrap { cause: 2, tval: None, source_privilege, .. }
                        if source_privilege == expected_priv
                ));
                for mode in [EntryMode::Mprv, EntryMode::Mret] {
                    assert_eq!(payload_privilege(&case, mode), Privilege::Machine);
                    assert_eq!(trap_source_privilege(&case, mode), expected_priv);
                    let harness = prepare(&case, mode, None, true).unwrap();
                    assert!(harness.init.contains("    j payload_ins\n"));
                    assert!(!harness.init.contains("    mret\n"));
                    assert!(harness.capture.contains("    li t1, 0x80001008\n    beq s2, t1, payload_trap\n"));
                    let trap_block = harness
                        .capture
                        .split_once("payload_trap:\n")
                        .unwrap()
                        .1
                        .split_once("payload_trap_witness_jump:")
                        .unwrap()
                        .0;
                    assert!(trap_block.contains(&format!(
                        "    ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {expected_mpp}\n    bne t1, t2, fail_privilege\n"
                    )));
                }

                // 验证观测层（testbench_server 与 spike）双方 source_priv 一致为陷入步真实特权级且 agree == true。
                let trap_priv = trap_source_privilege(&case, EntryMode::Mprv);
                let dut_tb =
                    testbench_server::decode_response("I=0000000000000082\n[Done] Simulation done in 10 ms\n", 100_000)
                        .observation("VexiiRiscv", &case.expected, trap_priv, json!({}), None);
                let ref_tb = testbench_server::expected_side("Isla", &case.expected, trap_priv);
                assert_eq!(
                    dut_tb.outcome,
                    ObservedSideOutcome::SyncTrap {
                        cause: 2,
                        tval: None,
                        trap_priv: Some(Privilege::Machine),
                        source_priv: Some(expected_priv),
                    }
                );
                assert_eq!(
                    compare(&case.expected, &dut_tb, &ref_tb),
                    (ComparisonScope::ThreeWay, SideStatus::Both, true)
                );

                let spike_side = decode_exit("*** FAILED *** (tohost = 130)", "", 130, Backend::Spike, None)
                    .observation("Spike", &case.expected, trap_priv, json!({}), None);
                assert_eq!(spike_side.outcome, dut_tb.outcome);
                assert_eq!(
                    compare(&case.expected, &dut_tb, &spike_side),
                    (ComparisonScope::ThreeWay, SideStatus::Both, true)
                );
            }

            // S 态异常委托校验：链中途降权至 U/S 后若 medeleg 委托了 cause=2，测试桩必须拒绝（否则会陷入 stvec 而非 mtvec）。
            let delegated_sample = make_chained_xret_trap_sample(
                0x1020_0073,
                "zSRET",
                0x0000_000a_0000_0000,
                0x0000_000a_0000_0020,
                "User",
                1 << 2,
                true,
            );
            let delegated_case = platform.isa().generate_case(&delegated_sample).unwrap();
            assert_eq!(
                prepare(&delegated_case, EntryMode::Mprv, None, true).err(),
                Some(CaseGenerationError::UnobservableState("medeleg".into()))
            );

            // 启用 PMP 的平台（XiangShan / Chipyard）：链中途降权至 U 态后若 PMP 全零阻止 0x80001004 取指，必须拒绝回放。
            if !config_rel.ends_with("riscv64_vexiiriscv_testbench.toml") {
                let zero_pmp_sample = make_chained_xret_trap_sample(
                    0x1020_0073,
                    "zSRET",
                    0x0000_000a_0000_0000,
                    0x0000_000a_0000_0020,
                    "User",
                    0,
                    false,
                );
                assert_eq!(
                    platform.isa().generate_case(&zero_pmp_sample).err(),
                    Some(CaseGenerationError::UnobservableState("PMP 阻止测试桩取指或写入快照".into()))
                );
            }
        }
    }
}

#[cfg(test)]
#[test]
fn compressed_float_dispatch_uses_xlen_and_quadrant() {
    for word in [0x6000u16, 0xe000, 0x6002, 0xe002] {
        assert!(uses_float(&word.to_le_bytes(), None, 32));
        assert!(!uses_float(&word.to_le_bytes(), None, 64));
    }
    assert!(!uses_float(&[1, 0x60], None, 32));
    assert!(uses_float(&[2, 0x20], None, 64));
}

#[cfg(test)]
#[test]
fn satp_write_allows_machine_and_traps_but_rejects_non_machine_retire() {
    use crate::isarch::fuzz::platform::{Platform, PlatformConfig};
    use crate::isarch::isa::riscv::EntryMode;
    use isla_lib::executor::samples::Sample;
    use serde_json::json;
    use std::collections::BTreeMap;
    use std::path::Path;

    let cfg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_cva6.toml");
    let cfg = PlatformConfig::load(&cfg_path, None).unwrap().unwrap();
    let platform = Platform::from_config(cfg, &Default::default()).unwrap();

    // csrrw x0, satp, x1 (0x1800_9073)
    let make_satp_sample = |priv_name: &str, mstatus: u64, retired: bool, post_satp: u64| -> Sample {
        let mut pre: BTreeMap<String, serde_json::Value> = BTreeMap::new();
        pre.insert("$encoding".into(), json!({"bits": format!("{:032b}", 0x1800_9073u32)}));
        pre.insert("PC".into(), json!({"bits": format!("{:064b}", 0x8000_1000u64)}));
        pre.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        pre.insert("cur_privilege".into(), json!({"enum": priv_name}));
        pre.insert("misa".into(), json!({"bits": format!("{:064b}", 0x8000_0000_0014_112fu64)}));
        pre.insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{mstatus:064b}")}}}));
        pre.insert("menvcfg".into(), json!({"struct": {"bits": {"bits": "0".repeat(64)}}}));
        pre.insert("satp".into(), json!({"bits": "0".repeat(64)}));
        pre.insert("medeleg".into(), json!({"bits": "0".repeat(64)}));
        pre.insert("x1".into(), json!({"bits": format!("{post_satp:064b}")}));
        let mut pmpcfg = vec![json!({"struct": {"bits": {"bits": "0".repeat(8)}}}); 64];
        let mut pmpaddr = vec![json!({"bits": "0".repeat(64)}); 64];
        pmpcfg[0] = json!({"struct": {"bits": {"bits": format!("{:08b}", 0x1fu8)}}});
        pmpaddr[0] = json!({"bits": format!("{:064b}", (1u64 << 54) - 1)});
        pre.insert("pmpcfg_n".into(), json!({"vector": pmpcfg}));
        pre.insert("pmpaddr_n".into(), json!({"vector": pmpaddr}));

        let mut post: BTreeMap<String, serde_json::Value> = BTreeMap::new();
        post.insert("nextPC".into(), json!({"bits": format!("{:064b}", 0x8000_1004u64)}));
        post.insert("cur_privilege".into(), json!({"enum": priv_name}));
        let (checks, result) = if retired {
            post.insert("satp".into(), json!({"bits": format!("{post_satp:064b}")}));
            (json!({"written_registers": ["satp"]}), json!({"ctor": "Retire_Success", "value": {"unit": true}}))
        } else {
            (
                json!({"written_registers": [], "preserved_registers": ["satp"]}),
                json!({"ctor": "Illegal_Instruction", "value": {"unit": true}}),
            )
        };

        serde_json::from_value(json!({
            "schema_version": 1,
            "sample_id": 1,
            "mode": "test",
            "path_signature": 0,
            "class_id": null,
            "truncated": false,
            "pre_registers": pre,
            "post_registers": post,
            "checks": checks,
            "isa_state": {"$instruction": "csrw satp, x1"},
            "pre_memory": [],
            "post_memory": [],
            "result": result,
            "ret_val": ""
        }))
        .unwrap()
    };

    let mstatus_base = 0x0000_000a_0000_0000u64;
    let new_satp = (8u64 << 60) | (0x1234u64 << 44) | 0x80200u64;

    // 1. M 态退休写 satp：正常放行并在 check_result 中精确校验 satp 后态。
    let m_case = platform.isa().generate_case(&make_satp_sample("Machine", mstatus_base, true, new_satp)).unwrap();
    let m_harness = prepare(&m_case, EntryMode::Mprv, None, true).unwrap();
    assert_eq!(
        m_harness.checks.split_once("    j observe_memory\n").unwrap().0,
        format!("check_result:\n    csrr t1, 0x180\n    li t2, {new_satp:#x}\n    bne t1, t2, fail_csr\n")
    );

    // 2. M 态写不可实现的 satp（如 Sv39-only 平台写 Sv48，或 0-bit ASID / 20-bit PPN 平台越界）：被 WARL 拦截。
    let bad_sv48 = (9u64 << 60) | 0x80200u64;
    let m_bad_sv48 = platform.isa().generate_case(&make_satp_sample("Machine", mstatus_base, true, bad_sv48)).unwrap();
    assert_eq!(
        prepare(&m_bad_sv48, EntryMode::Mprv, None, true).err(),
        Some(CaseGenerationError::UnobservableState("satp".into()))
    );
    let vexii_cfg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/riscv64_vexiiriscv_testbench.toml");
    let vexii_cfg = PlatformConfig::load(&vexii_cfg_path, Some(Path::new("/platforms"))).unwrap().unwrap();
    let vexii_platform = Platform::from_config(vexii_cfg, &Default::default()).unwrap();
    for bad_satp in [(8u64 << 60) | (1u64 << 44) | 0x80200u64, (8u64 << 60) | (1u64 << 20)] {
        let mut vexii_sample = make_satp_sample("Machine", mstatus_base, true, bad_satp);
        vexii_sample.pre_registers.remove("misa");
        vexii_sample.pre_registers.insert("pmpcfg_n".into(), json!({"vector": []}));
        vexii_sample.pre_registers.insert("pmpaddr_n".into(), json!({"vector": []}));
        let bad_case = vexii_platform.isa().generate_case(&vexii_sample).unwrap();
        assert_eq!(
            prepare(&bad_case, EntryMode::Mprv, None, true).err(),
            Some(CaseGenerationError::UnobservableState("satp".into()))
        );
    }

    // 3. U 态写 satp 触发 Illegal_Instruction：正常放行观测，精确核对陷入原因 2 与来源特权级 MPP=0。
    let u_trap_case = platform.isa().generate_case(&make_satp_sample("User", mstatus_base, false, new_satp)).unwrap();
    let u_harness = prepare(&u_trap_case, EntryMode::Mret, None, true).unwrap();
    assert_eq!(
        u_harness.checks.split_once("    j observe_memory\n").unwrap().0,
        "check_result:\n    li t1, 64\n    beq a0, t1, fail_cause\n    csrr t1, 0x180\n    li t2, 0x0\n    bne t1, t2, fail_csr\n"
    );
    let u_trap_block =
        u_harness.capture.split_once("payload_trap:\n").unwrap().1.split_once("payload_trap_witness_jump:").unwrap().0;
    assert_eq!(
        u_trap_block,
        "    bltz s0, payload_interrupt\n    li t1, 64\n    bgeu s0, t1, fail_unknown\n    addi a0, s0, 128\n    li a2, 0\n    ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, 0\n    bne t1, t2, fail_privilege\n    li t1, 2\n    xor a2, s0, t1\n    mv a1, a0\n"
    );

    // 4. S 态 mstatus.TVM=1 写 satp 触发 Illegal_Instruction：正常放行观测，精确核对陷入原因 2 与来源特权级 MPP=1。
    let s_tvm_case = platform
        .isa()
        .generate_case(&make_satp_sample("Supervisor", mstatus_base | (1 << 20), false, new_satp))
        .unwrap();
    let s_tvm_harness = prepare(&s_tvm_case, EntryMode::Mret, None, true).unwrap();
    assert_eq!(
        s_tvm_harness.checks.split_once("    j observe_memory\n").unwrap().0,
        "check_result:\n    li t1, 64\n    beq a0, t1, fail_cause\n    csrr t1, 0x180\n    li t2, 0x0\n    bne t1, t2, fail_csr\n"
    );
    let s_trap_block = s_tvm_harness
        .capture
        .split_once("payload_trap:\n")
        .unwrap()
        .1
        .split_once("payload_trap_witness_jump:")
        .unwrap()
        .0;
    assert_eq!(
        s_trap_block,
        "    bltz s0, payload_interrupt\n    li t1, 64\n    bgeu s0, t1, fail_unknown\n    addi a0, s0, 128\n    li a2, 0\n    ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, 1\n    bne t1, t2, fail_privilege\n    li t1, 2\n    xor a2, s0, t1\n    mv a1, a0\n"
    );

    // 5. S 态退休提交写 satp：因退出仍需 S 态取指，继续拦截为 UnobservableState("satp")。
    let s_retire_case =
        platform.isa().generate_case(&make_satp_sample("Supervisor", mstatus_base, true, new_satp)).unwrap();
    assert_eq!(
        prepare(&s_retire_case, EntryMode::Mret, None, true).err(),
        Some(CaseGenerationError::UnobservableState("satp".into()))
    );
}

#[cfg(test)]
#[test]
fn mret_and_sret_landing_fetch_fault_12_observes_mstatus() {
    use serde_json::json;
    // MRET / SRET 返回到 Sv39 未映射页触发 Landing::FetchFault(12)，且 medeleg 未委托 bit 12：
    // 陷入直接进入 M 态 trap_handler，对 mstatus 的压栈更新与 Landing::Ecall 完全同构，必须放行观测。
    let root_pt = 0x8020_0000u64;
    let satp_sv39 = (8u64 << 60) | (root_pt >> 12);
    let m_trap_mask = 1u64 << 42; // xiangshan 缺省 m_trap_mstatus_set_mask (MDT)
                                  // vpn2=1 (0x4000_0000..0x8000_0000) 放无效 PTE (V=0) -> 落点取指触发 Instruction Page Fault (12)。
    let invalid_l2_slot = root_pt + 8;
    // vpn2=2 (0x8000_0000..0xc000_0000) 放 1GB 恒等可执行巨页（D|A|X|W|R|V）供 S 态载荷正常取指。
    let exec_l2_slot = root_pt + 2 * 8;
    let exec_l2_pte = RiscvPte::new(0x8000_0000u64 >> 12, 0xcf).bits;

    // 1. M 态 MRET 返回 S 态，落点 0x4000_5000 命中无效 PTE -> Landing::FetchFault(12)。
    let mut mret_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x3020_0073u32.to_le_bytes());
    mret_case.riscv_mut().privilege = Privilege::Machine;
    mret_case.riscv_mut().status = 0x0000_000a_0000_0880; // MPP=S(1), MPIE=1
    mret_case.riscv_mut().satp = satp_sv39;
    mret_case.riscv_mut().csrs.insert("satp".into(), satp_sv39);
    mret_case.riscv_mut().csrs.insert("medeleg".into(), 0);
    mret_case.riscv_mut().pmp_entries = vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2fff_ffff, cfg: 0x1f }];
    mret_case.memory_writes.push(MemoryWrite { address: invalid_l2_slot, value: 0, expected_value: 0 });
    let mret_post_mstatus = 0x0000_000a_0000_0088u64; // MRET 后 MPP=0, MPIE=1, MIE=1
    mret_case
        .riscv_mut()
        .post_values
        .insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{mret_post_mstatus:064b}")}}}));
    let mut mret_checks = isla_lib::executor::samples::ExpectedStateChecks::default();
    mret_checks.written_registers.insert("mstatus".into());
    mret_case.expected =
        ExpectedOutcome::Retired { next_pc: 0x4000_5000, post_privilege: Privilege::Supervisor, checks: mret_checks };
    let mret_harness = prepare(&mret_case, EntryMode::Mprv, None, true).unwrap();
    let expected_mret_mstatus = mstatus_after_ecall(mret_post_mstatus, Privilege::Supervisor, m_trap_mask);
    assert!(
        mret_harness
            .checks
            .contains(&format!("ld t1, 256(t0)\n    li t2, {expected_mret_mstatus:#x}\n    bne t1, t2, fail_csr")),
        "MRET Landing::FetchFault(12) 应观测压栈后 mstatus={expected_mret_mstatus:#x}，实际:\n{}",
        mret_harness.checks
    );

    // 2. S 态 SRET 返回 U 态，落点 0x4000_6000 命中无效 PTE -> Landing::FetchFault(12)，同样放行观测 mstatus。
    let mut sret_case = crate::isarch::fuzz::testcase::tests::case("xiangshan", &0x1020_0073u32.to_le_bytes());
    sret_case.riscv_mut().privilege = Privilege::Supervisor;
    sret_case.riscv_mut().status = 0x0000_000a_0000_0020; // SPP=U(0), SPIE=1
    sret_case.riscv_mut().satp = satp_sv39;
    sret_case.riscv_mut().csrs.insert("satp".into(), satp_sv39);
    sret_case.riscv_mut().csrs.insert("medeleg".into(), 0);
    sret_case.riscv_mut().pmp_entries = vec![crate::isarch::isa::riscv::PmpEntry { address: 0x2fff_ffff, cfg: 0x1f }];
    sret_case.memory_writes.push(MemoryWrite {
        address: exec_l2_slot,
        value: exec_l2_pte,
        expected_value: exec_l2_pte,
    });
    sret_case.memory_writes.push(MemoryWrite { address: invalid_l2_slot, value: 0, expected_value: 0 });
    let sret_post_mstatus = 0x0000_000a_0000_0022u64; // SRET 后 SPP=0, SPIE=1, SIE=1
    sret_case
        .riscv_mut()
        .post_values
        .insert("mstatus".into(), json!({"struct": {"bits": {"bits": format!("{sret_post_mstatus:064b}")}}}));
    let mut sret_checks = isla_lib::executor::samples::ExpectedStateChecks::default();
    sret_checks.written_registers.insert("mstatus".into());
    sret_case.expected =
        ExpectedOutcome::Retired { next_pc: 0x4000_6000, post_privilege: Privilege::User, checks: sret_checks };
    let sret_harness = prepare(&sret_case, EntryMode::Mprv, None, true).unwrap();
    let expected_sret_mstatus = mstatus_after_ecall(sret_post_mstatus, Privilege::User, m_trap_mask);
    assert!(
        sret_harness
            .checks
            .contains(&format!("ld t1, 256(t0)\n    li t2, {expected_sret_mstatus:#x}\n    bne t1, t2, fail_csr")),
        "SRET Landing::FetchFault(12) 应观测压栈后 mstatus={expected_sret_mstatus:#x}，实际:\n{}",
        sret_harness.checks
    );
}
