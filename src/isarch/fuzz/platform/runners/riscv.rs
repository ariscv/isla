//! RISC-V 各平台共用的寄存器装载、现场保存和载荷取证。
pub(super) use crate::isarch::isa::riscv::sample::instruction_csr;
use crate::isarch::isa::{
    riscv::{
        fuzz_support::{misa_extension, uses_float},
        sample::{
            bits, check_harness_controls, csr_value, effective_data_privilege, integer, is_canonical,
            leaf_physical_address, pmp_allows_m_harness_fetch, pmp_allows_m_harness_read,
            pmp_allows_m_instruction_fetch, pmp_allows_s_access, pmp_allows_s_instruction_fetch, pte_address, pte_ppn,
            register_index, CSR_REGISTERS,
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
const MPRV: u64 = 1 << 17;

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

fn mstatus_after_ecall(status: u64, source: Privilege, set_mask: u64) -> u64 {
    // 取证 ecall 将原 MIE 压入 MPIE，清 MIE，记录来源特权级，并置平台要求的位。
    let mie = status & (1 << 3);
    (status & !((3 << 11) | (1 << 7) | (1 << 3))) | (trap_source(source) << 11) | (mie << 4) | set_mask
}

// 初态约束会为未访问 PMP 的指令补齐全零条目。显式访存前态、PMP CSR 和
// 取指、加载、存储访问异常都可能依赖原权限，不能用测试桩的 RWX 配置替换。
// 仅当已证明模型本身零 PMP 槽（sys_pmp_count == 0）且需要复现数据访问异常
// （cause 5/7）时，允许为具备 PMP 的回放硬件安装放行 PMP，以暴露 PMA/总线异常。
fn can_install_permissive_pmp(case: &GeneratedCase) -> bool {
    let sys = case.riscv();
    let model_has_zero_pmp = sys.replay.pmp.as_ref().is_some_and(|pmp| pmp.entries == 0);
    let blank_pmp =
        sys.pmp_entries.is_empty() || sys.pmp_entries.iter().all(|entry| entry.cfg == 0 && entry.address == 0);
    let allows_access_fault = match case.expected.trap_cause() {
        Some(1) => false,
        Some(5 | 7) => model_has_zero_pmp,
        _ => true,
    };
    blank_pmp
        && (!sys.any_scalar_access || sys.pmp_entries.is_empty())
        && case.all_instructions().all(|bytes| !matches!(instruction_csr(bytes), Some((0x3a0..=0x3ef, _))))
        && allows_access_fault
}

/// 当启用分页（`satp.MODE != 0`）时，确定测试桩取指窗口需要服务于哪一非 M 特权级。
/// RISC-V 规范禁止 S 态取指 `U=1` 页、禁止 U 态取指 `U=0` 页，若同一条样本同时需要 S 态和 U 态
/// 从测试桩窗口取指则清晰拒绝。
fn paged_fetch_privilege(case: &GeneratedCase, mode: EntryMode) -> Result<Option<Privilege>, CaseGenerationError> {
    let sys = case.riscv();
    if sys.satp >> 60 == 0 {
        return Ok(None);
    }
    let source_priv = payload_privilege(case, mode);
    let uses_mret = source_priv != Privilege::Machine;
    let mprv_proxy = sys.privilege != Privilege::Machine && !uses_mret;
    let entry_priv = (source_priv != Privilege::Machine).then_some(source_priv);
    let exit_priv = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } if !mprv_proxy && post_privilege != Privilege::Machine => {
            Some(post_privilege)
        }
        _ => None,
    };
    match (entry_priv, exit_priv) {
        (None, None) => Ok(None),
        (Some(p), None) | (None, Some(p)) => Ok(Some(p)),
        (Some(a), Some(b)) if a == b => Ok(Some(a)),
        (Some(_), Some(_)) => Err(CaseGenerationError::UnobservableState("分页下跨 S/U 态测试桩取指映射".into())),
    }
}

// S/U 态的取指窗口使用恒等映射：沿样本已有的非叶 PTE 逐级下钻（Sv48: L3->L2->L1->L0；
// Sv39: L2->L1->L0），在空闲槽位按 1GiB / 2MiB / 4KiB 粒度填入叶 PTE（S 态 U=0 即 0xcb，
// U 态 U=1 即 0xdb），精准避让求解器求出的页表项与样本内存。
fn map_instruction_window(
    case: &GeneratedCase,
    writes: &mut Vec<MemoryWrite>,
    pmp: Option<&Pmp>,
    fetch_privilege: Privilege,
) -> Result<(), CaseGenerationError> {
    let sys = case.riscv();
    let [start, end] = sys.replay.harness.reserved;
    let levels = if sys.satp >> 60 == 8 { 3 } else { 4 };
    let paging = sys.replay.paging.as_ref().expect("分页能力已检查");
    let leaf_flags = match fetch_privilege {
        Privilege::Supervisor => 0xcb,
        Privilege::User => 0xdb,
        Privilege::Machine => unreachable!("M 态取指无需分页映射"),
    };
    let error = || {
        let label = match fetch_privilege {
            Privilege::Supervisor => "S 态测试桩取指映射",
            Privilege::User => "U 态测试桩取指映射",
            Privilege::Machine => unreachable!(),
        };
        CaseGenerationError::UnobservableState(label.into())
    };
    if start >= end || !is_canonical(start, 12 + 9 * levels) || !is_canonical(end - 1, 12 + 9 * levels) {
        return Err(error());
    }
    let root_table = (sys.satp & ((1 << 44) - 1)) << 12;
    let mut used_tables = vec![root_table];
    let first_page = start & !0xfff;
    for va in (first_page..end).step_by(4096) {
        let mut table = root_table;
        for level in (0..levels).rev() {
            let address = pte_address(table, va, level);
            if !sys.replay.ram(address)
                || pmp.is_some_and(|pmp| {
                    !pmp_allows_s_access(&sys.pmp_entries, pmp.address_bits, pmp.grain, address, 8, 1)
                })
            {
                return Err(error());
            }
            if let Some(word) = writes.iter().find(|word| word.address == address) {
                let pte = RiscvPte { bits: word.value };
                let (invalid, nonleaf) = paging.pte_kind(&pte, level, sys.menvcfg);
                if invalid {
                    return Err(error());
                }
                if nonleaf {
                    if level == 0 {
                        return Err(error());
                    }
                    table = pte_ppn(&pte) << 12;
                    if !used_tables.contains(&table) {
                        used_tables.push(table);
                    }
                    continue;
                }
                let user = pte.bits & (1 << 4) != 0;
                let accessed = pte.bits & (1 << 6) != 0;
                if pte.has_execute()
                    && user == (fetch_privilege == Privilege::User)
                    && accessed
                    && leaf_physical_address(&pte, va, level) == Some(va)
                {
                    break;
                }
                return Err(error());
            }
            if level <= 2 {
                let shift = 12 + 9 * level;
                let page_base = va & !((1u64 << shift) - 1);
                let value = RiscvPte::new(page_base >> 12, leaf_flags).bits;
                writes.push(MemoryWrite { address, value, expected_value: value });
                break;
            }
            let next = sys
                .replay
                .regions
                .iter()
                .filter(|region| region.is_ram())
                .flat_map(|region| {
                    let first = region.base.saturating_add(4095) & !0xfff;
                    (first..region.base.saturating_add(region.size)).step_by(4096)
                })
                .find(|&page| {
                    !used_tables.contains(&page)
                        && sys.replay.ram_range(page, 4096)
                        && pmp.is_none_or(|pmp| {
                            pmp_allows_s_access(&sys.pmp_entries, pmp.address_bits, pmp.grain, page, 4096, 1)
                        })
                        && !writes.iter().any(|word| word.address & !0xfff == page)
                })
                .ok_or_else(error)?;
            used_tables.push(next);
            let value = RiscvPte::new(next >> 12, 1).bits;
            writes.push(MemoryWrite { address, value, expected_value: value });
            table = next;
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Landing {
    Ecall(u64),
    FetchFault(u64),
}

fn is_branch_or_jump(bytes: &[u8], xlen: usize) -> bool {
    match bytes {
        [lo, hi] => {
            let word = u16::from_le_bytes([*lo, *hi]);
            let quad = word & 3;
            let f = word >> 13;
            // RV32 C.JAL (quad==1, f==1)、C.J / C.BEQZ / C.BNEZ (quad==1, f=5/6/7) 与 C.JR / C.JALR (quad==2, f==4)
            (quad == 1 && (matches!(f, 5 | 6 | 7) || (xlen == 32 && f == 1)))
                || (quad == 2 && f == 4 && (word & 0x007c == 0) && ((word >> 7) & 31 != 0))
        }
        [a, _, _, _] => matches!(a & 127, 0x63 | 0x67 | 0x6f),
        _ => false,
    }
}

// MPRV 只改变数据访问权限，代理执行载荷的仍是 M 态。
pub(in crate::isarch::fuzz::platform) fn payload_privilege(case: &GeneratedCase, mode: EntryMode) -> Privilege {
    let sys = case.riscv();
    if sys.privilege == Privilege::Machine {
        return Privilege::Machine;
    }
    let system = case.all_instructions().any(|b| matches!(b, [a, _, _, _] if a & 127 == 0x73) || b == [0x02, 0x90]);
    let atomic = case.all_instructions().any(|b| matches!(b, [a, _, _, _] if a & 127 == 0x2f));
    let has_branch_or_jump =
        branch_target(case).is_some() || case.chained_suffix.iter().any(|b| is_branch_or_jump(b, sys.replay.xlen));
    let post_privilege = match case.expected {
        ExpectedOutcome::Retired { post_privilege, .. } => post_privilege,
        _ => sys.privilege,
    };
    let any_float = case.all_instructions().any(|b| uses_float(b, instruction_csr(b), sys.replay.xlen));
    let mprv_proxy = sys.replay.xlen == 64
        && mode == EntryMode::Mprv
        && sys.any_scalar_access
        && !atomic
        && !system
        && !has_branch_or_jump
        && sys.vector.is_none()
        && !any_float
        && post_privilege == sys.privilege;
    if mprv_proxy {
        Privilege::Machine
    } else {
        sys.privilege
    }
}

fn prepare_memory(
    case: &GeneratedCase,
    mode: EntryMode,
) -> Result<(Vec<MemoryWrite>, Option<Landing>, Option<(u64, Vec<u8>)>), CaseGenerationError> {
    let sys = case.riscv();
    let mut writes = case.memory_writes.clone();
    // 页表遍历和跳转落点必须按测试桩实际安装的权限检查，ELF 校验也走此路径。
    let pmp = sys.replay.pmp.as_ref().filter(|_| !can_install_permissive_pmp(case));
    if let Some(fetch_privilege) = paged_fetch_privilege(case, mode)? {
        map_instruction_window(case, &mut writes, pmp, fetch_privilege)?;
    }
    let landing = branch_landing(case, &writes, pmp)?;
    let untaken_shadow = if landing.is_none() { untaken_shadow_landing(case, &writes, pmp) } else { None };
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

fn branch_landing(
    case: &GeneratedCase,
    writes: &[MemoryWrite],
    pmp: Option<&Pmp>,
) -> Result<Option<Landing>, CaseGenerationError> {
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
                || pmp.is_some_and(|pmp| {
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
            if !pte.has_execute() || user != (post_privilege == Privilege::User) {
                return Ok(Some(Landing::FetchFault(12)));
            }
            if pte.bits & (1 << 6) == 0 {
                if paging.svadu && sys.menvcfg & (1 << 61) != 0 {
                    return Err(error());
                }
                return Ok(Some(Landing::FetchFault(12)));
            }
            let Some(translated) = leaf_physical_address(&pte, target, level) else {
                return Ok(Some(Landing::FetchFault(12)));
            };
            physical_address = translated;
            break;
        }
    }
    let end = physical_address.checked_add(4).ok_or_else(error)?;
    let region = sys.replay.region(physical_address, 4).ok_or_else(error)?;
    let pmp_allows_fetch = |end| {
        sys.pmp_entries.is_empty()
            || pmp.is_none_or(|pmp| {
                if post_privilege == Privilege::Machine {
                    pmp_allows_m_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
                } else {
                    pmp_allows_s_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, physical_address, end)
                }
            })
    };
    if !region.attributes.executable || !pmp_allows_fetch(physical_address + 2) {
        return Ok(Some(Landing::FetchFault(1)));
    }
    let shadow_len = case.fallthrough_shadow.iter().map(|i| i.len() as u64).sum::<u64>();
    if !region.is_ram()
        || !pmp_allows_fetch(end)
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
    let any_float = case.all_instructions().any(|b| uses_float(b, instruction_csr(b), xlen));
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
    let atomic_words: Vec<u32> = case
        .all_instructions()
        .filter_map(|b| match b {
            [a, b, c, d] if a & 127 == 0x2f => Some(u32::from_le_bytes([*a, *b, *c, *d])),
            _ => None,
        })
        .collect();
    for &word in &atomic_words {
        if !atomics {
            return Err(unobservable("原子扩展"));
        }
        if word >> 27 == 3 {
            return Err(CaseGenerationError::UnloadableReservation);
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
        _ => sys.privilege,
    };
    let source_priv = payload_privilege(case, mode);
    let uses_mret = source_priv != Privilege::Machine;
    let mprv_proxy = sys.privilege != Privilege::Machine && !uses_mret;
    if mode == EntryMode::S && sys.privilege != Privilege::Supervisor {
        return Err(unobservable("S 态入口的特权级"));
    }
    if uses_mret && sys.status & MPRV != 0 {
        return Err(unobservable("S/U 入口的 MPRV"));
    }
    if sys.satp >> 60 != 0 && (sys.replay.paging.is_none() || !matches!(sys.satp >> 60, 8 | 9)) {
        return Err(unobservable("分页模式"));
    }
    let [start, end] = sys.replay.harness.reserved;
    if sys.pc < start || sys.pc >= end || sys.pc - start > 0xffffe {
        return Err(unobservable("测试桩入口跳转距离"));
    }
    let pmp = sys.replay.pmp.as_ref();
    let needs_non_m_fetch = uses_mret || (!mprv_proxy && post_privilege != Privilege::Machine);
    let needs_non_m_data = (sys.any_scalar_access || sys.vector.is_some())
        && effective_data_privilege(sys.privilege, sys.status) != Privilege::Machine;
    let install_permissive_pmp =
        pmp.is_some() && (needs_non_m_fetch || needs_non_m_data) && can_install_permissive_pmp(case);
    if let Some(pmp) = pmp.filter(|_| !install_permissive_pmp) {
        if !pmp_allows_m_harness_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, start, end)
            || (needs_non_m_fetch
                && (sys.pmp_entries.is_empty()
                    || !pmp_allows_s_instruction_fetch(&sys.pmp_entries, pmp.address_bits, pmp.grain, start, end)))
        {
            return Err(unobservable("PMP 阻止测试桩取指或写入快照"));
        }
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

    let (writes, landing, untaken_shadow) = prepare_memory(case, mode)?;
    let supervisor = sys.privilege != Privilege::Machine || post_privilege != Privilege::Machine;
    let exit_privilege = if mprv_proxy { Privilege::Machine } else { post_privilege };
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
    let writes_register =
        |name: &str| case.expected.checks().is_some_and(|checks| checks.written_registers.contains(name));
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
    for insn in case.all_instructions() {
        match insn {
            [_, _] => misa_mask |= misa_extension(b'C'),
            [a, b, _, d] => match a & 127 {
                0x33 | 0x3b if d >> 1 == 1 => misa_mask |= misa_extension(b'M'),
                0x63 | 0x67 | 0x6f => misa_mask |= misa_extension(b'C'),
                0x07 | 0x27 if (b >> 4) & 7 == 3 => misa_mask |= misa_extension(b'D'),
                _ => (),
            },
            _ => unreachable!("机器码宽度必须已通过认证"),
        }
    }
    if xret || checked_csr(0x341) || checked_csr(0x141) {
        misa_mask |= misa_extension(b'C');
    }
    let writable_misa = sys.replay.writable_misa_mask;
    let mut misa_switch = None;
    let mut misa_fixed_difference = false;
    if let Some(&sample_misa) = sys.csrs.get("misa") {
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
        for value in values {
            let actual = integer(value.ok_or_else(|| unobservable("misa"))?)?;
            let difference = actual ^ sample_misa;
            if difference & mask & !writable_misa != 0 {
                return Err(unobservable("misa"));
            }
            misa_fixed_difference |= difference & !writable_misa != 0;
            if difference & writable_misa != 0 {
                misa_switch = Some(sample_misa & writable_misa);
            }
        }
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
    for (name, number, mask) in
        [("medeleg", 0x302, 0xb1ff), ("mideleg", 0x303, 0x222), ("mie", 0x304, 0xaaa), ("misa", 0x301, u64::MAX)]
    {
        let expected_value = sys.csrs.get(name).copied();
        let value = expected_value.unwrap_or(0);
        let writes = writes_csr(number) || name == "mie" && writes_csr(0x104);
        let post = if writes { sys.post_values.get(name).map(csr_value).transpose()? } else { expected_value };
        let reads_alias = (checked_csr(0x104) || writes_register("sie")) && matches!(name, "mideleg" | "mie");
        if name == "medeleg" && supervisor && (value | post.unwrap_or(0)) & trap_mask != 0 {
            return Err(unobservable("medeleg"));
        }
        if name == "mie" && interrupt_enabled && (value | post.unwrap_or(0)) != 0 {
            return Err(unobservable("mie"));
        }
        let load_preserved = preserved(name)
            && expected_value.is_some()
            && (name == "mie" || has_s && matches!(name, "medeleg" | "mideleg"));
        if !checked_csr(number) && !reads_alias && !writes_register(name) && !load_preserved {
            continue;
        }
        let value = expected_value.ok_or_else(|| unobservable(name))?;
        if value & !mask != 0 || (writes && post.is_none()) {
            return Err(unobservable(name));
        }
        if name == "misa" {
            if post != Some(value) {
                return Err(unobservable(name));
            }
            writeln!(csr_setup, "    li t0, {value:#x}").unwrap();
        } else {
            writeln!(csr_setup, "    li t0, {value:#x}\n    csrw {number:#x}, t0").unwrap();
        }
        writeln!(csr_setup, "    csrr t1, {number:#x}\n    bne t1, t0, fail_init").unwrap();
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
    addi t0, t0, {}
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
    init.push_str("    fence rw, rw\n    fence.i\n");

    if install_permissive_pmp {
        let pmp = pmp.expect("permissive PMP 仅在平台支持 PMP 时安装");
        // address_bits 已是 pmpaddr 的位宽，不含物理地址最低两位。
        let all_napot = (1u64 << pmp.address_bits) - 1;
        writeln!(init, "    li t0, {all_napot:#x}\n    csrw pmpaddr0, t0\n    li t0, 0x1f\n    csrw pmpcfg0, t0")
            .unwrap();
    } else {
        for (index, entry) in sys.pmp_entries.iter().enumerate() {
            writeln!(init, "    li t0, {:#x}\n    csrw pmpaddr{index}, t0", entry.address).unwrap();
        }
        for (group, entries) in sys.pmp_entries.chunks(slot as usize).enumerate() {
            let value = entries
                .iter()
                .enumerate()
                .fold(0u64, |value, (index, entry)| value | (u64::from(entry.cfg) << (index * 8)));
            writeln!(init, "    li t0, {value:#x}\n    csrw pmpcfg{}, t0", group * slot as usize / 4).unwrap();
        }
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
                "scounteren" => source_priv == Privilege::User && user_counter,
                "mcounteren" => {
                    source_priv != Privilege::Machine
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
    let mut data = String::from("initial_memory:\n");
    for word in &writes {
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
    // MPRV 仅用于复现 S/U 的标量数据访问；非访存 S/U 态指令由 mret 进入真实特权级。
    let status = if mprv_proxy {
        (sys.status & !(3 << 11)) | (trap_source(sys.privilege) << 11) | MPRV
    } else if uses_mret {
        (sys.status & !((3 << 11) | (1 << 7))) | (trap_source(sys.privilege) << 11) | ((sys.status & (1 << 3)) << 4)
    } else {
        sys.status
    };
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
    if save_misa {
        writeln!(init, "    csrr t1, misa\n    la t2, initial_misa\n    {store} t1, 0(t2)").unwrap();
    }
    let status = status & !sys.replay.mstatus_clear_mask;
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
    writeln!(capture, "    addi a0, s0, {TRAP_BASE}\n    mv a1, a0\n    li a2, 0").unwrap();
    // MPRV 只改变数据访问权限，载荷仍在 M 态执行。
    capture.push_str(&check_mpp(trap_source(source_priv)));
    if let ExpectedOutcome::SyncTrap { cause, tval, .. } = &case.expected {
        // 将原因差异留到后态检查之后，避免规则掩盖同时发生的写回失败。
        writeln!(capture, "    li t1, {cause}\n    xor a2, s0, t1").unwrap();
        if let Some(tval) = tval {
            // mtval 的含义取决于已观测的异常原因。
            writeln!(capture, "    li t1, {tval:#x}\n    xor t1, t1, s1\n    seqz t2, a2\n    neg t2, t2\n    and t1, t1, t2\n    bnez t1, fail_tval").unwrap();
        }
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
        let mut float_checks = String::new();
        let mut vector_checks = String::new();
        let mut vector_dump = false;
        let mut checked_vregs = std::collections::BTreeSet::new();
        for name in expected.written_registers.union(&expected.preserved_registers) {
            // 向量只有部分元素可能未定，活动元素和保持元素仍由 poststate_elements 约束。
            let vector_index = register_index(name, "vr").or_else(|| register_index(name, "v"));
            if (vector_index.is_none() && expected.nondeterministic_registers.contains(name))
                || matches!(name.as_str(), "PC" | "nextPC" | "cur_privilege" | "x0")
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
                } else if name == "sstatus" {
                    sys.csrs[name] & !sys.replay.mstatus_clear_mask
                } else {
                    sys.csrs[name]
                } & mask;
                if name == "mstatus" {
                    if !written {
                        value = status;
                        if uses_mret {
                            value = (value & !((3 << 11) | (1 << 3) | MPRV)) | ((value >> 4) & 8) | (1 << 7);
                        }
                    }
                    if exit_traps {
                        if !matches!(case.expected, ExpectedOutcome::Retired { .. })
                            || written
                                && (exit_privilege == Privilege::Machine
                                    || matches!(landing, Some(Landing::FetchFault(_))))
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
        for group in 0..sys.pmp_entries.len().div_ceil(slot as usize) {
            writeln!(checks, "    csrw pmpcfg{}, zero", group * slot as usize / 4).unwrap();
        }
        if has_sdtrig_slots {
            for idx in 0..4 {
                writeln!(checks, "    li t1, {idx}\n    csrw 0x7a0, t1\n    csrw 0x7a1, zero").unwrap();
            }
        }
        writeln!(data, ".balign {slot}\nexpected_memory:").unwrap();
        for word in &case.memory_writes {
            write_memory(&mut data, word.address, word.expected_value);
        }
        data.push_str("expected_memory_end:\n");
        writeln!(
            checks,
            r"
    la t1, expected_memory
    la t2, expected_memory_end
1:  beq t1, t2, 2f
    {load} t3, 0(t1)
    {load} t4, {slot}(t1)
    {load} t3, 0(t3)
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
        writeln!(snapshot, ".balign {slot}\nreset_misa: .zero {slot}").unwrap();
    }
    if save_misa {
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
    fn non_memory_user_mode_uses_mret_permissive_pmp_and_skips_synthetic_preserved_regs() {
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
        assert_eq!(case.riscv().pmp_entries.len(), 0);
        let harness = prepare(&case, EntryMode::Mprv, None, true).unwrap();
        assert!(harness
            .init
            .contains("    li t0, 0x3fffffffffff\n    csrw pmpaddr0, t0\n    li t0, 0x1f\n    csrw pmpcfg0, t0"));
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
        let [start, end] = case.riscv().replay.harness.reserved;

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

        let (writes, _, _) = prepare_memory(&case, EntryMode::Mprv).unwrap();
        // 求解器原有 3 条 PTE 必须原封不动保留。
        assert_eq!(writes.iter().find(|w| w.address == l2_slot).unwrap().value, l2_pte);
        assert_eq!(writes.iter().find(|w| w.address == l1_slot).unwrap().value, l1_pte);
        assert_eq!(writes.iter().find(|w| w.address == solver_data_l0_slot).unwrap().value, solver_data_pte);
        // reserved 的每个 4KiB 页都在 l0_table 中填入 S 态叶 PTE（U=0 -> 0xcb）。
        for va in ((start & !0xfff)..end).step_by(4096) {
            let slot = pte_address(l0_table, va, 0);
            let expected = RiscvPte::new(va >> 12, 0xcb).bits;
            assert_eq!(writes.iter().find(|w| w.address == slot).unwrap().value, expected);
        }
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
            Some(CaseGenerationError::UnobservableState("分页下跨 S/U 态测试桩取指映射".into()))
        );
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
