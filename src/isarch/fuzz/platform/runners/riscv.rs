//! 香山与 Ara 共用的寄存器装载、现场保存和载荷取证。
use crate::isarch::isa::{
    riscv::{
        pma::{PmaAtomicSupport, PmaMisalignedFault, PmaReservability},
        sample::{
            csr_value, is_canonical, pmp_allows_m_harness_fetch, pmp_allows_s_access, pmp_allows_s_instruction_fetch,
            pte_address, pte_ppn, CSR_REGISTERS,
        },
        vector::{uses_vector, vector_bytes},
        EntryMode, RiscvPte,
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
const MPRV: u64 = 1 << 17;
const SNAPSHOT_GPRS: &str = r"
    csrrw t0, mscratch, t0
    .irp reg,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    sd x\reg, (8 * \reg)(t0)
    .endr
    csrr t1, mscratch
    sd t1, 40(t0)
    csrr t1, mstatus
    sd t1, 256(t0)
";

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
    match case.instruction_bytes.as_slice() {
        [a, b] => format!("    .2byte {:#06x} # {comment}\n", u16::from_le_bytes([*a, *b])),
        [a, b, c, d] => format!("    .4byte {:#010x} # {comment}\n", u32::from_le_bytes([*a, *b, *c, *d])),
        _ => unreachable!("机器码宽度必须已通过认证"),
    }
}

pub(super) fn branch_target(case: &GeneratedCase) -> Option<u64> {
    let ExpectedOutcome::Retired { next_pc, .. } = case.expected else { return None };
    (next_pc != case.riscv().pc.wrapping_add(case.instruction_bytes.len() as u64)).then_some(next_pc)
}

fn instruction_csr(bytes: &[u8]) -> Option<(u16, bool)> {
    let [a, b, c, d] = *bytes else { return None };
    let word = u32::from_le_bytes([a, b, c, d]);
    let op = (word >> 12) & 7;
    if word & 127 != 0x73 || op == 0 || op == 4 {
        return None;
    }
    Some(((word >> 20) as u16, op & 3 == 1 || (word >> 15) & 31 != 0))
}

fn uses_float(bytes: &[u8], csr: Option<(u16, bool)>) -> bool {
    match bytes {
        [_, b] => matches!(b >> 5, 1 | 5) && bytes[0] & 3 != 1,
        [a, b, ..] => {
            matches!(a & 127, 0x43 | 0x47 | 0x4b | 0x4f | 0x53)
                || (matches!(a & 127, 0x07 | 0x27) && matches!((b >> 4) & 7, 1..=3))
                || csr.is_some_and(|(csr, _)| matches!(csr, 1..=3))
        }
        _ => unreachable!("机器码宽度必须已通过认证"),
    }
}

fn trap_source(privilege: Privilege) -> u64 {
    match privilege {
        Privilege::Machine => 3,
        Privilege::Supervisor => 1,
        Privilege::User => 0,
    }
}

// S 态的取指窗口使用恒等映射，保留样本已有的高层指针。
fn map_instruction_window(case: &GeneratedCase, writes: &mut Vec<MemoryWrite>) -> Result<(), CaseGenerationError> {
    let sys = case.riscv();
    let [start, end] = sys.replay.harness.reserved;
    let page = start & !((1 << 30) - 1);
    let levels = if sys.satp >> 60 == 8 { 3 } else { 4 };
    let paging = sys.replay.paging.as_ref().expect("分页能力已检查");
    let error = || CaseGenerationError::UnobservableState("S 态测试桩取指映射".into());
    if end - 1 - page >= 1 << 30 || !is_canonical(start, 12 + 9 * levels) {
        return Err(error());
    }
    let mut table = (sys.satp & ((1 << 44) - 1)) << 12;
    for level in (2..levels).rev() {
        let address = pte_address(table, start, level);
        if !sys.replay.ram(address)
            || sys
                .replay
                .pmp
                .as_ref()
                .is_some_and(|pmp| !pmp_allows_s_access(&sys.pmp_entries, pmp.address_bits, pmp.grain, address, 8, 1))
        {
            return Err(error());
        }
        if let Some(word) = writes.iter().find(|word| word.address == address) {
            let pte = RiscvPte { bits: word.value };
            if level == 2 || paging.pte_kind(&pte, level, sys.menvcfg) != (false, true) {
                return Err(error());
            }
            table = pte_ppn(&pte) << 12;
            continue;
        }
        let value = if level == 2 {
            RiscvPte::new(page >> 12, 0xcb).bits
        } else {
            let next = sys
                .replay
                .regions
                .iter()
                .filter(|region| region.is_ram())
                .flat_map(|region| {
                    let start = region.base.max(end).saturating_add(4095) & !0xfff;
                    (start..region.base.saturating_add(region.size)).step_by(4096)
                })
                .find(|&page| {
                    page != table
                        && sys.replay.ram_range(page, 4096)
                        && !writes.iter().any(|word| word.address & !0xfff == page)
                })
                .ok_or_else(error)?;
            table = next;
            RiscvPte::new(next >> 12, 1).bits
        };
        writes.push(MemoryWrite { address, value, expected_value: value });
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Landing {
    Ecall(u64),
    FetchFault(u64),
}

fn prepare_memory(
    case: &GeneratedCase,
    mode: EntryMode,
) -> Result<(Vec<MemoryWrite>, Option<Landing>), CaseGenerationError> {
    let sys = case.riscv();
    let mut writes = case.memory_writes.clone();
    if sys.satp >> 60 != 0
        && (mode == EntryMode::S
            || sys.privilege == Privilege::Machine
                && matches!(case.expected, ExpectedOutcome::Retired { post_privilege: Privilege::Supervisor, .. }))
    {
        map_instruction_window(case, &mut writes)?;
    }
    let landing = branch_landing(case, &writes)?;
    Ok((writes, landing))
}

pub(super) fn landing_write(case: &GeneratedCase, mode: EntryMode) -> Result<Option<u64>, CaseGenerationError> {
    Ok(match prepare_memory(case, mode)?.1 {
        Some(Landing::Ecall(address)) => Some(address),
        _ => None,
    })
}

fn branch_landing(case: &GeneratedCase, writes: &[MemoryWrite]) -> Result<Option<Landing>, CaseGenerationError> {
    let Some(target) = branch_target(case) else { return Ok(None) };
    let ExpectedOutcome::Retired { post_privilege, .. } = case.expected else { unreachable!() };
    let sys = case.riscv();
    let error = || CaseGenerationError::UnplaceableBranchTarget(target);
    let reserved = sys.replay.harness.reserved;
    if target & 1 != 0 || (sys.pc..sys.pc + case.instruction_bytes.len() as u64).contains(&target) {
        return Err(error());
    }
    let mut physical_address = target;
    if post_privilege != Privilege::Machine && sys.satp >> 60 != 0 {
        let levels = match sys.satp >> 60 {
            8 => 3,
            9 => 4,
            _ => return Err(error()),
        };
        let paging = sys.replay.paging.as_ref().ok_or_else(error)?;
        let mut table = (sys.satp & ((1 << 44) - 1)) << 12;
        if !is_canonical(target, 12 + 9 * levels) {
            return Ok(Some(Landing::FetchFault(12)));
        }
        if target & 0xfff > 0xffc {
            return Err(error());
        }
        for level in (0..levels).rev() {
            let pte_pa = pte_address(table, target, level);
            if !sys.replay.region(pte_pa, 8).is_some_and(|region| region.is_ram())
                || sys.replay.pmp.as_ref().is_some_and(|pmp| {
                    !pmp_allows_s_access(&sys.pmp_entries, pmp.address_bits, pmp.grain, pte_pa, 8, 1)
                })
            {
                return Err(error());
            }
            let pte =
                RiscvPte { bits: writes.iter().find(|word| word.address == pte_pa).ok_or_else(error)?.expected_value };
            let (invalid, nonleaf) = paging.pte_kind(&pte, level, sys.menvcfg);
            let ppn = pte_ppn(&pte);
            if invalid || (nonleaf && level == 0) {
                return Ok(Some(Landing::FetchFault(12)));
            }
            if nonleaf {
                table = ppn << 12;
                continue;
            }
            let user = pte.bits & (1 << 4) != 0;
            if !pte.has_execute() || user != (post_privilege == Privilege::User) || ppn & ((1 << (9 * level)) - 1) != 0
            {
                return Ok(Some(Landing::FetchFault(12)));
            }
            if pte.bits & (1 << 6) == 0 {
                if paging.svadu && sys.menvcfg & (1 << 61) != 0 {
                    return Err(error());
                }
                return Ok(Some(Landing::FetchFault(12)));
            }
            physical_address = if pte.bits >> 63 != 0 {
                ((ppn & !0xf) << 12) | (target & 0xffff)
            } else {
                (ppn << 12) | (target & ((1 << (12 + 9 * level)) - 1))
            };
            break;
        }
    }
    let end = physical_address.checked_add(4).ok_or_else(error)?;
    let region = sys.replay.region(physical_address, 4).ok_or_else(error)?;
    let pmp_allows_fetch = |end| {
        sys.replay.pmp.as_ref().is_none_or(|pmp| {
            if post_privilege == Privilege::Machine {
                pmp_allows_m_harness_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
            } else {
                pmp_allows_s_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
            }
        })
    };
    if !region.attributes.executable || !pmp_allows_fetch(physical_address + 2) {
        return Ok(Some(Landing::FetchFault(1)));
    }
    if !region.is_ram()
        || !pmp_allows_fetch(end)
        || (physical_address < sys.pc + case.instruction_bytes.len() as u64 + 4 && end > sys.pc)
        || (physical_address < reserved[1] && end > reserved[0])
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
    let csr = instruction_csr(&case.instruction_bytes);
    if let Some((address, write)) = csr {
        let resource = match address {
            0x340 => Some("mscratch"),
            0x140 => Some("sscratch"),
            0x105 if write => Some("stvec"),
            0x305 if write => Some("mtvec"),
            0x180 if write => Some("satp"),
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
    let atomic = match case.instruction_bytes.as_slice() {
        [a, b, c, d] if a & 127 == 0x2f => Some(u32::from_le_bytes([*a, *b, *c, *d])),
        _ => None,
    };
    if let Some(word) = atomic {
        if !atomics {
            return Err(unobservable("原子扩展"));
        }
        if word >> 27 == 3 {
            return Err(CaseGenerationError::UnloadableReservation);
        }
        let lr = word >> 27 == 2;
        for write in &case.memory_writes {
            let region = sys.replay.region(write.address, 8).expect("内存已通过 PMA 检查");
            if if lr {
                region.attributes.reservability == PmaReservability::None
            } else {
                region.attributes.atomic_support == PmaAtomicSupport::None
            } {
                return Err(unobservable("PMA 原子能力"));
            }
        }
    }
    if uses_vector(&case.instruction_bytes) && sys.vector.is_none() {
        return Err(unobservable("向量前态"));
    }
    if let Some(vector) = &sys.vector {
        if Some(vector.vlen_bits) != vlen {
            return Err(unobservable("向量 VLEN"));
        }
    }
    if let Some(access) = sys.scalar_access {
        if access.va % access.width != 0
            && matches!(case.expected, ExpectedOutcome::Retired { .. })
            && sys
                .replay
                .region(access.va, access.width)
                .is_some_and(|r| r.attributes.misaligned_fault != PmaMisalignedFault::NoFault)
        {
            return Err(unobservable("PMA 非对齐访存能力"));
        }
    }
    if matches!(case.expected, ExpectedOutcome::WaitForEvent) {
        return Err(unobservable("等待事件"));
    }
    let post_privilege = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        _ => sys.privilege,
    };
    if mode == EntryMode::Mprv
        && sys.privilege != Privilege::Machine
        && (sys.scalar_access.is_none()
            || atomic.is_some()
            || csr.is_some()
            || sys.vector.is_some()
            || uses_float(&case.instruction_bytes, csr)
            || post_privilege != sys.privilege)
    {
        return Err(unobservable("MPRV 入口的真实 S/U 特权级"));
    }
    if mode == EntryMode::S && (sys.privilege != Privilege::Supervisor || sys.status & MPRV != 0) {
        return Err(unobservable("S 态入口的特权级或 MPRV"));
    }
    if post_privilege == Privilege::User && (mode == EntryMode::S || sys.privilege == Privilege::Machine) {
        return Err(unobservable("真 U 态退出"));
    }
    if sys.satp >> 60 != 0 && (sys.replay.paging.is_none() || !matches!(sys.satp >> 60, 8 | 9)) {
        return Err(unobservable("分页模式"));
    }
    let [start, end] = sys.replay.harness.reserved;
    if sys.pc < start || sys.pc >= end || sys.pc - start > 0xffffe {
        return Err(unobservable("测试桩入口跳转距离"));
    }
    let pmp = sys.replay.pmp.as_ref();
    if let Some(pmp) = pmp {
        if !pmp_allows_m_harness_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, start, end)
            || (mode == EntryMode::S
                && !pmp_allows_s_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, start, end))
        {
            return Err(unobservable("PMP 阻止测试桩取指或写入快照"));
        }
        for word in &case.memory_writes {
            if !pmp_allows_m_harness_fetch(
                &sys.pmp_entries,
                pmp.address_bits,
                pmp.grain,
                word.address,
                word.address + 8,
            ) {
                return Err(unobservable("锁定 PMP 阻止内存后态取证"));
            }
        }
    }

    let (writes, landing) = prepare_memory(case, mode)?;
    let trap_mask = case.expected.trap_cause().map_or(0, |cause| 1u64 << cause)
        | (1 << 9)
        | match landing {
            Some(Landing::FetchFault(cause)) => 1 << cause,
            _ => 0,
        };
    if (mode == EntryMode::S || post_privilege == Privilege::Supervisor)
        && sys.csrs.get("medeleg").is_some_and(|value| value & trap_mask != 0)
    {
        return Err(unobservable("委托到 S 态的陷入"));
    }
    let mut init = String::from(
        r"
    la t0, init_trap
    csrw mtvec, t0
    csrw mie, zero
    csrw satp, zero
    csrw medeleg, zero
    csrw mideleg, zero
    li t0, 0x20008
    csrc mstatus, t0
    la t0, initial_memory
    la t3, initial_memory_end
1:  beq t0, t3, 2f
    ld t1, 0(t0)
    ld t2, 8(t0)
    sd t2, 0(t1)
    addi t0, t0, 16
    j 1b
2:
",
    );
    if let Some(Landing::Ecall(target)) = landing {
        // 允许半字对齐落点。逐半字写入同一条 32 位 ecall。
        writeln!(init, "    li t0, {target:#x}\n    li t1, 0x73\n    sh t1, 0(t0)\n    sh zero, 2(t0)").unwrap();
    }
    init.push_str("    fence rw, rw\n    fence.i\n");

    for (index, entry) in sys.pmp_entries.iter().enumerate() {
        writeln!(init, "    li t0, {:#x}\n    csrw pmpaddr{index}, t0", entry.address).unwrap();
    }
    for (group, entries) in sys.pmp_entries.chunks(8).enumerate() {
        let value = entries
            .iter()
            .enumerate()
            .fold(0u64, |value, (index, entry)| value | (u64::from(entry.cfg) << (index * 8)));
        writeln!(init, "    li t0, {value:#x}\n    csrw pmpcfg{}, t0", group * 2).unwrap();
    }
    for &(name, number) in CSR_REGISTERS {
        match name {
            "satp" | "mtvec" | "mstatus" | "sstatus" | "misa" | "mie" | "sie" | "medeleg" | "mideleg" => continue,
            _ => (),
        }
        if let Some(value) = sys.csrs.get(name) {
            // Ara 没有实现 menvcfg 的可写位。零值由复位状态提供。
            if name != "menvcfg" || *value != 0 {
                writeln!(init, "    li t0, {value:#x}\n    csrw {number:#x}, t0").unwrap();
            }
        }
    }
    writeln!(init, "    li t0, {:#x}\n    csrw satp, t0\n    sfence.vma x0, x0", sys.satp).unwrap();
    let mut data = String::from("initial_memory:\n");
    for word in &writes {
        writeln!(data, "    .dword {:#x}, {:#x}", word.address, word.value).unwrap();
    }
    let float = uses_float(&case.instruction_bytes, csr)
        || case.expected.checks().is_some_and(|checks| {
            checks
                .written_registers
                .iter()
                .chain(&checks.preserved_registers)
                .any(|name| name == "fcsr" || register_index(name, 'f').is_some())
        });
    data.push_str("initial_memory_end:\n.balign 8\n");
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
    // MPRV 用于复现 S/U 的数据访问。真实 S 态由 mret 进入。
    let status = match mode {
        EntryMode::Mprv if sys.privilege != Privilege::Machine => {
            (sys.status & !(3 << 11)) | (trap_source(sys.privilege) << 11) | MPRV
        }
        EntryMode::S => (sys.status & !((3 << 11) | (1 << 7))) | (1 << 11) | ((sys.status & (1 << 3)) << 4),
        EntryMode::Mprv => sys.status,
    };
    let status = status & !((1 << 42) | (1 << 24)); // 冻结模型没有 Smdbltrp/Ssdbltrp。
    init.push_str("    la t0, snapshot\n    csrw mscratch, t0\n    la t0, trap_handler\n    csrw mtvec, t0\n");
    if mode == EntryMode::S {
        init.push_str("    la t0, payload_ins\n    csrw mepc, t0\n");
    }
    writeln!(init, "    li t0, {status:#x}\n    csrw sscratch, t0\n    la t0, initial_registers").unwrap();
    data.push_str(".balign 8\ninitial_registers:\n");
    for index in 1..32 {
        writeln!(data, "    .dword {:#x}", sys.registers.get(&format!("x{index}")).copied().unwrap_or(0)).unwrap();
        if index != 5 {
            writeln!(init, "    ld x{index}, {}(t0)", (index - 1) * 8).unwrap();
        }
    }
    init.push_str("    ld t0, 32(t0)\n    csrrw t0, sscratch, t0\n    csrw mstatus, t0\n    csrrw t0, sscratch, t0\n");
    init.push_str(if mode == EntryMode::S { "    mret\n" } else { "    j payload_ins\n" });

    let uses_ecall = mode == EntryMode::S || status & MPRV != 0 || post_privilege != Privilege::Machine;
    let fallthrough = if uses_ecall { "s_return:\n    ecall\n".into() } else { "    j capture_retired\n".into() };
    let mut capture = String::from("capture_retired:\n");
    capture.push_str(SNAPSHOT_GPRS);
    writeln!(capture, "    li a0, {RETIRED}\n    mv a1, a0").unwrap();
    capture.push_str(if landing.is_some() { "    j fail_next_pc\n" } else { "    j witnessed\n" });
    capture.push_str(".balign 4\ntrap_handler:\n");
    capture.push_str(SNAPSHOT_GPRS);
    capture.push_str("    csrr s0, mcause\n    csrr s1, mtval\n    csrr s2, mepc\n    li t1, 0x20000\n    csrc mstatus, t1\n    la t1, init_trap\n    csrw mtvec, t1\n    la t1, payload_ins\n    beq s2, t1, payload_trap\n");
    if let Some(target) = branch_target(case) {
        writeln!(capture, "    li t1, {target:#x}\n    bne s2, t1, fail_observation").unwrap();
    } else if uses_ecall {
        capture.push_str("    la t1, s_return\n    bne s2, t1, fail_observation\n");
    } else {
        capture.push_str("    j fail_observation\n");
    }
    if uses_ecall || landing.is_some() {
        let actual_priv = if mode == EntryMode::Mprv && sys.privilege != Privilege::Machine {
            Privilege::Machine
        } else {
            post_privilege
        };
        let code = trap_source(actual_priv);
        let cause = match landing {
            Some(Landing::FetchFault(cause)) => cause,
            _ => 8 + code,
        };
        writeln!(capture, "    li a0, {RETIRED}\n    li t1, {}\n    bne s0, t1, fail_observation\n    mv a1, a0\n    ld t1, 256(t0)\n    srli t1, t1, 11\n    andi t1, t1, 3\n    li t2, {code}\n    bne t1, t2, fail_privilege\n    j witnessed", cause).unwrap();
    }
    capture.push_str("payload_trap:\n    bltz s0, payload_interrupt\n    li t1, 64\n    bgeu s0, t1, fail_unknown\n");
    writeln!(capture, "    addi a0, s0, {TRAP_BASE}\n    mv a1, a0").unwrap();
    match &case.expected {
        ExpectedOutcome::SyncTrap { cause, tval, .. } => {
            writeln!(capture, "    li t1, {cause}\n    bne s0, t1, fail_cause").unwrap();
            if let Some(tval) = tval {
                writeln!(capture, "    li t1, {tval:#x}\n    bne s1, t1, fail_tval").unwrap();
            }
            capture.push_str("    j witnessed\n");
        }
        ExpectedOutcome::UnmodeledSailException { .. } => capture.push_str("    j witnessed\n"),
        _ => capture.push_str("    j fail_cause\n"),
    }
    let interrupt_exit = if matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. }) {
        "witnessed"
    } else {
        "fail_cause"
    };
    writeln!(capture, "payload_interrupt:\n    slli t1, s0, 1\n    srli t1, t1, 1\n    li t2, 64\n    bgeu t1, t2, fail_unknown\n    addi a0, t1, {INTERRUPT_BASE}\n    mv a1, a0\n    j {interrupt_exit}").unwrap();
    capture.push_str("witnessed:\n    li t1, 0x367\n    sd t1, 264(t0)\n    la t1, init_trap\n    csrw mtvec, t1\n    j check_result\n");

    let mut checks = String::from("check_result:\n");
    if matches!(case.expected, ExpectedOutcome::SyncTrap { .. }) {
        writeln!(checks, "    li t1, {RETIRED}\n    beq a0, t1, fail_cause").unwrap();
    }
    if let Some(expected) = case.expected.checks() {
        let mut float_checks = String::new();
        let mut vector_checks = String::new();
        let mut vector_dump = false;
        for name in expected.written_registers.union(&expected.preserved_registers) {
            if matches!(name.as_str(), "PC" | "nextPC" | "cur_privilege" | "x0") {
                continue;
            }
            let value = sys.post_values.get(name).ok_or_else(|| unobservable(name))?;
            if let Some(index) = register_index(name, 'x') {
                let value = csr_value(value)?;
                writeln!(checks, "    ld t1, {}(t0)\n    li t2, {value:#x}\n    bne t1, t2, fail_rd", index * 8)
                    .unwrap();
            } else if let Some(index) = register_index(name, 'f') {
                writeln!(
                    float_checks,
                    "    fmv.x.d t1, f{index}\n    li t2, {:#x}\n    bne t1, t2, fail_floating",
                    csr_value(value)?
                )
                .unwrap();
            } else if name == "fcsr" {
                writeln!(
                    float_checks,
                    "    csrr t1, fcsr\n    li t2, {:#x}\n    bne t1, t2, fail_floating",
                    csr_value(value)? & 0xff
                )
                .unwrap();
            } else if let Some(index) =
                name.strip_prefix("vr").and_then(|index| index.parse::<u32>().ok()).filter(|index| *index < 32)
            {
                let vector = sys.vector.as_ref().ok_or_else(|| unobservable(name))?;
                let bytes = vector_bytes(value, vector.vlen_bits as usize)?;
                writeln!(data, "expected_v{index}:").unwrap();
                write_bytes(&mut data, &bytes);
                writeln!(vector_checks, "    la t1, vector_snapshot\n    la t2, expected_v{index}\n    .4byte {:#010x}\n    li t3, {}\n1:  lbu t4, 0(t1)\n    lbu t5, 0(t2)\n    bne t4, t5, fail_vector\n    addi t1, t1, 1\n    addi t2, t2, 1\n    addi t3, t3, -1\n    bnez t3, 1b", 0x02030027 | (index << 7), bytes.len()).unwrap();
                vector_dump = true;
            } else if let Some(index) = ["vtype", "vl", "vstart", "vcsr"].iter().position(|reg| *reg == name) {
                sys.vector.as_ref().ok_or_else(|| unobservable(name))?;
                writeln!(
                    checks,
                    "    ld t1, {}(t0)\n    li t2, {:#x}\n    bne t1, t2, fail_vector",
                    272 + index * 8,
                    csr_value(value)?
                )
                .unwrap();
            } else if let Some((_, number)) = CSR_REGISTERS.iter().find(|(reg, _)| *reg == name) {
                if (uses_ecall || landing.is_some())
                    && matches!(name.as_str(), "mstatus" | "sstatus" | "mepc" | "mcause" | "mtval")
                    || matches!(name.as_str(), "mtvec" | "mie" | "sie" | "medeleg" | "mideleg")
                {
                    return Err(unobservable(name));
                }
                let value = csr_value(value)?;
                if name == "mstatus" {
                    checks.push_str("    ld t1, 256(t0)\n");
                } else {
                    writeln!(checks, "    csrr t1, {number:#x}").unwrap();
                }
                writeln!(checks, "    li t2, {value:#x}\n    bne t1, t2, fail_csr").unwrap();
            } else {
                return Err(unobservable(name));
            }
        }
        if sys.vector.is_some() {
            // 先读取所有控制 CSR，再改 vl/vtype/vstart 以按字节导出寄存器。
            let mut save = String::from("    li t1, 0x600\n    csrs mstatus, t1\n");
            for (index, name) in ["vtype", "vl", "vstart", "vcsr"].iter().enumerate() {
                writeln!(save, "    csrr t1, {name}\n    sd t1, {}(t0)", 272 + index * 8).unwrap();
            }
            checks.insert_str("check_result:\n".len(), &save);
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
        for group in 0..sys.pmp_entries.len().div_ceil(8) {
            writeln!(checks, "    csrw pmpcfg{}, zero", group * 2).unwrap();
        }
        data.push_str(".balign 8\nexpected_memory:\n");
        for word in &case.memory_writes {
            writeln!(data, "    .dword {:#x}, {:#x}", word.address, word.expected_value).unwrap();
        }
        data.push_str("expected_memory_end:\n");
        checks.push_str(
            r"
    la t1, expected_memory
    la t2, expected_memory_end
1:  beq t1, t2, 2f
    ld t3, 0(t1)
    ld t4, 8(t1)
    ld t3, 0(t3)
    bne t3, t4, fail_memory
    addi t1, t1, 16
    j 1b
2:
",
        );
    }
    checks.push_str("    la t0, snapshot\n    ld t1, 264(t0)\n    li t2, 0x367\n    bne t1, t2, fail_witness\nverified_exit_jump:\n    j checked_exit\n");
    let snapshot = format!(
        "snapshot: .zero 304\n.balign 16\nvector_snapshot: .zero {}\n",
        sys.vector.as_ref().map_or(0, |v| v.vlen_bits / 8)
    );
    Ok(Harness { init, payload: payload(case), fallthrough, capture, checks, data, snapshot })
}

fn register_index(name: &str, prefix: char) -> Option<u32> {
    name.strip_prefix(prefix)?.parse().ok().filter(|index| *index < 32)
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
