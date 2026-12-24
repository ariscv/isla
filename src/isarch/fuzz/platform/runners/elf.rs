//! 从 ELF 可执行装载段读取载荷，并检查测试桩控制流。
use super::BuiltArtifact;
use crate::isarch::isa::GeneratedCase;
use goblin::elf::{header, program_header as ph, section_header as sh, Elf};
use std::collections::BTreeMap;

pub(super) fn verify(
    artifact: &BuiltArtifact,
    case: &GeneratedCase,
    target: Option<u64>,
    untaken_shadow: Option<(u64, &[u8])>,
    protected_exit_end: &str,
    entry: u64,
) -> Result<BTreeMap<u64, (u32, usize)>, String> {
    let bytes = std::fs::read(&artifact.elf).map_err(|error| error.to_string())?;
    let elf = Elf::parse(&bytes).map_err(|error| error.to_string())?;
    let symbol = |name: &str| artifact.symbols.get(name).copied().ok_or_else(|| format!("ELF 缺少符号 {name}"));
    let payload = symbol("payload_ins")?;
    let after = symbol("after_test")?;
    let [start, end] = case.riscv().replay.harness.reserved;
    let rv32 = case.riscv().replay.xlen == 32;
    if elf.is_64 == rv32
        || !elf.little_endian
        || elf.header.e_machine != header::EM_RISCV
        || elf.header.e_type != header::ET_EXEC
        || elf.entry != entry
        || symbol("_start")? != entry
        || elf.program_headers.iter().any(|header| matches!(header.p_type, ph::PT_DYNAMIC | ph::PT_INTERP))
    {
        return Err(format!("要求入口位于测试窗口的静态小端 RV{} ELF", case.riscv().replay.xlen));
    }
    let mut loads: Vec<_> =
        elf.program_headers.iter().filter(|header| header.p_type == ph::PT_LOAD && header.p_memsz != 0).collect();
    loads.sort_by_key(|header| header.p_paddr);
    let mut previous_end = start;
    for segment in &loads {
        let limit = segment.p_paddr.checked_add(segment.p_memsz).ok_or("ELF 装载地址溢出")?;
        if segment.p_paddr < previous_end
            || limit > end
            || segment.p_vaddr != segment.p_paddr
            || segment.p_filesz > segment.p_memsz
            || segment.p_offset.checked_add(segment.p_filesz).is_none_or(|limit| limit > bytes.len() as u64)
        {
            return Err("ELF 装载段超出窗口、重叠或损坏".into());
        }
        previous_end = limit;
    }
    let load = |address: u64, length: u64, flags: u32| {
        let limit = address.checked_add(length)?;
        loads.iter().find_map(|segment| {
            (segment.p_flags & flags == flags
                && address >= segment.p_vaddr
                && limit <= segment.p_vaddr + segment.p_filesz)
                .then(|| {
                    let offset = (segment.p_offset + address - segment.p_vaddr) as usize;
                    &bytes[offset..offset + length as usize]
                })
        })
    };
    let payload_bytes = case.payload_bytes();
    let shadow_bytes = case.fallthrough_shadow_bytes();
    let shadow_end = after.checked_add(shadow_bytes.len() as u64).ok_or("ELF 阴影区地址溢出")?;
    if payload != case.riscv().pc
        || payload.checked_add(payload_bytes.len() as u64) != Some(after)
        || load(payload, after.saturating_sub(payload), ph::PF_X) != Some(payload_bytes.as_slice())
        || (!shadow_bytes.is_empty()
            && load(after, shadow_bytes.len() as u64, ph::PF_X) != Some(shadow_bytes.as_slice()))
    {
        return Err("ELF 载荷机器码、地址或顺序落点与认证 case 不一致".into());
    }
    let trap = symbol("trap_handler")?;
    if rv32 && (trap % 256 != 0 || symbol("init_trap")? % 256 != 0) {
        return Err("RV32 陷入向量必须按 256 字节对齐".into());
    }
    if trap % 4 != 0 || symbol("init_trap")? % 4 != 0 {
        return Err("陷入入口必须按 4 字节对齐".into());
    }
    let snapshot = symbol("snapshot")?;
    if let Some(mut layout) = case.harness_layout() {
        let code_len = |name: &str, address: u64, limit: u64| {
            elf.section_headers
                .iter()
                .find(|s| {
                    elf.shdr_strtab.get_at(s.sh_name) == Some(name)
                        && s.sh_addr == address
                        && s.sh_flags & u64::from(sh::SHF_EXECINSTR) != 0
                        && s.sh_size >= 4
                        && s.sh_size % 4 == 0
                        && s.sh_size <= limit
                })
                .map(|s| s.sh_size)
                .ok_or_else(|| format!("ELF 的 {name} 与测试桩取指范围不一致"))
        };
        layout.enter_bytes = code_len(".text.enter", layout.enter, layout.enter_bytes)?;
        layout.check_bytes = code_len(".text.check", layout.check, layout.check_bytes)?;
        if snapshot != layout.snapshot
            || symbol("capture_retired")? != layout.check
            || symbol("install_permissions")? != layout.enter
        {
            return Err("ELF 入口、检查代码或快照与回放约束不一致".into());
        }
        if let Some(observe) = layout.observe {
            layout.observe_bytes = code_len(".text.observe", observe, layout.observe_bytes)?;
            if symbol("_stack_top")? != layout.stack() + 4096 || symbol("observe_memory")? != observe {
                return Err("ELF 取证代码或邮箱与回放约束不一致".into());
            }
        }
        if artifact.symbols.contains_key("hardware_evidence") && symbol("hardware_evidence")? != layout.evidence() {
            return Err("ELF 取证数据与回放约束不一致".into());
        }
        if !case.memory_writes.is_empty()
            && case.expected.checks().is_some()
            && (symbol("expected_memory")? != layout.expected
                || symbol("expected_memory_end")? != layout.expected + case.memory_writes.len() as u64 * 16)
        {
            return Err("ELF 后态检查表与回放约束不一致".into());
        }
        if layout.observe.is_some()
            && case.expected.checks().is_none()
            && !case.memory_writes.is_empty()
            && (symbol("initial_memory")? != layout.expected
                || symbol("initial_memory_end")? != layout.expected + case.memory_writes.len() as u64 * 16)
        {
            return Err("ELF 硬件取证地址表与回放约束不一致".into());
        }
        use crate::isarch::isa::riscv::replay::HarnessLayout;
        for (name, offset) in [("reset_misa", HarnessLayout::RESET_MISA), ("initial_misa", HarnessLayout::INITIAL_MISA)]
        {
            if artifact.symbols.get(name).is_some_and(|address| *address != snapshot + offset) {
                return Err(format!("ELF 的 {name} 备份地址与回放约束不一致"));
            }
        }
        layout.validate(
            case,
            artifact.symbols.contains_key("reset_misa"),
            artifact.symbols.contains_key("initial_misa"),
        )?;
    }
    let snapshot_bytes = if rv32 { super::riscv::RV32_SNAPSHOT_BYTES } else { 304 };
    if rv32 && snapshot % 4 != 0 {
        return Err("RV32 快照区必须按 4 字节对齐".into());
    }
    if !loads.iter().any(|segment| {
        segment.p_flags & ph::PF_W != 0
            && snapshot >= segment.p_vaddr
            && snapshot.checked_add(snapshot_bytes).is_some_and(|limit| limit <= segment.p_vaddr + segment.p_memsz)
    }) {
        return Err("ELF 快照区必须位于可写装载段".into());
    }

    if artifact.symbols.contains_key("tohost") || artifact.symbols.contains_key("fromhost") {
        let tohost = symbol("tohost")?;
        if tohost % 16 != 0
            || tohost.checked_add(8) != Some(symbol("fromhost")?)
            || load(tohost, 16, ph::PF_W) != Some(&[0; 16])
            || tohost < snapshot + snapshot_bytes
            || tohost != symbol("_stack_top")?
        {
            return Err("ELF 的 tohost/fromhost 位置、间距或初值错误".into());
        }
    }

    let mut instructions = BTreeMap::new();
    for section in elf
        .section_headers
        .iter()
        .filter(|section| section.sh_flags & u64::from(sh::SHF_ALLOC) != 0 && section.sh_size > 0)
    {
        let start = section.sh_addr;
        let end = start.checked_add(section.sh_size).ok_or("ELF 节地址溢出")?;
        if target.is_some_and(|target| start < target.saturating_add(4) && end > target) {
            return Err(format!("跳转目标取证指令与 ELF 节重叠：{:#x}", target.unwrap()));
        }
        if let Some((ut_addr, ut_bytes)) = untaken_shadow {
            if start < ut_addr.saturating_add(ut_bytes.len() as u64) && end > ut_addr {
                return Err(format!("未跳分支阴影区与 ELF 节重叠：{ut_addr:#x}"));
            }
        }
        if section.sh_flags & u64::from(sh::SHF_EXECINSTR) == 0 {
            continue;
        }
        let data = load(start, section.sh_size, ph::PF_X).ok_or("可执行节未完整映射到 PT_LOAD")?;
        let mut offset = 0;
        while offset < data.len() {
            let pc = start + offset as u64;
            let first = *data.get(offset).ok_or("测试桩指令截断")?;
            let width = if first & 3 == 3 { 4 } else { 2 };
            let raw = data.get(offset..offset + width).ok_or("测试桩指令截断")?;
            let word = if width == 2 {
                u32::from(u16::from_le_bytes(raw.try_into().unwrap()))
            } else {
                u32::from_le_bytes(raw.try_into().unwrap())
            };
            if (!(payload..after).contains(&pc) && word == 0) || first & 31 == 31 {
                return Err("测试桩包含零填充或非法长度".into());
            }
            if instructions.insert(pc, (word, width)).is_some() {
                return Err("ELF 可执行节重叠".into());
            }
            offset += width;
        }
    }
    let checked_exit = symbol("checked_exit")?;
    let checked_end = symbol(protected_exit_end)?;
    let check_result = symbol("check_result")?;
    let witnessed = symbol("witnessed")?;
    let witness_jump = symbol("verified_exit_jump")?;
    let capture = symbol("capture_retired")?;
    let interrupt_exit = symbol("interrupt_exit_jump")?;
    let witness_predecessors =
        ["retired_witness_jump", "exit_trap_witness_jump", "payload_trap_witness_jump", "interrupt_exit_jump"]
            .into_iter()
            .filter_map(|name| artifact.symbols.get(name).copied())
            .collect::<Vec<_>>();
    if let Some(target) = target {
        let data = symbol("landing_ecall")?;
        let install = symbol("install_landing")?;
        let slot = case.riscv().replay.xlen / 8;
        let contents = load(data, (slot + 4) as u64, ph::PF_R).ok_or("ELF 跳转目标取证数据未装载")?;
        let upper = instructions.get(&install).map(|&(word, _)| word).ok_or("ELF 缺少取证安装指令")?;
        let lower = instructions.get(&(install + 4)).map(|&(word, _)| word).ok_or("ELF 缺少取证安装指令")?;
        let data_address = install
            .wrapping_add_signed(i64::from((upper & 0xffff_f000) as i32))
            .wrapping_add_signed(signed(lower >> 20, 12));
        let stores = if rv32 {
            [0x0002a303, 0x0042d383, 0x00731023, 0x0062d383, 0x00731123]
        } else {
            [0x0002b303, 0x0082d383, 0x00731023, 0x00a2d383, 0x00731123]
        };
        if !(start..payload).contains(&install)
            || upper & 0xfff != 0x297
            || lower & 0xfffff != 0x28293
            || data_address != data
            || contents[..slot] != target.to_le_bytes()[..slot]
            || contents[slot..] != 0x00000073u32.to_le_bytes()
            || stores
                .iter()
                .enumerate()
                .any(|(index, word)| instructions.get(&(install + 8 + index as u64 * 4)) != Some(&(*word, 4)))
        {
            return Err("ELF 跳转目标地址或 ecall 指令不一致".into());
        }
    } else if artifact.symbols.contains_key("install_landing") || artifact.symbols.contains_key("landing_ecall") {
        return Err("ELF 包含未登记的跳转取证数据".into());
    }
    if let Some((ut_addr, ut_bytes)) = untaken_shadow {
        let data = symbol("target_shadow_data")?;
        let data_end = symbol("target_shadow_data_end")?;
        let _install = symbol("install_target_shadow")?;
        let slot = case.riscv().replay.xlen / 8;
        let expected_len = (slot + ut_bytes.len()) as u64;
        if data.checked_add(expected_len) != Some(data_end) {
            return Err("ELF 未跳分支阴影数据长度不一致".into());
        }
        let contents = load(data, expected_len, ph::PF_R).ok_or("ELF 未跳分支阴影数据未装载")?;
        if contents[..slot] != ut_addr.to_le_bytes()[..slot] || &contents[slot..] != ut_bytes {
            return Err("ELF 未跳分支阴影目标或机器码不一致".into());
        }
    } else if artifact.symbols.contains_key("install_target_shadow")
        || artifact.symbols.contains_key("target_shadow_data")
    {
        return Err("ELF 包含未登记的未跳分支阴影数据".into());
    }
    let prelude_bytes = case.prelude_bytes();
    if !prelude_bytes.is_empty() {
        let prep = symbol("payload_prelude")?;
        if payload.checked_sub(prelude_bytes.len() as u64) != Some(prep)
            || load(prep, prelude_bytes.len() as u64, ph::PF_X) != Some(prelude_bytes.as_slice())
        {
            return Err("ELF 前导位置或机器码不一致".into());
        }
    } else if artifact.symbols.contains_key("payload_prelude") {
        return Err("ELF 包含未登记的前导".into());
    }
    let exit_jump_pc = shadow_end;
    for (&pc, &(word, width)) in &instructions {
        if (payload..after).contains(&pc) || (after..shadow_end).contains(&pc) {
            continue;
        }
        if let Some(destination) = direct_target(pc, word, width)? {
            if !instructions.contains_key(&destination) {
                return Err("跳转目标不是测试桩指令边界".into());
            }
            if (destination == witnessed && (!witness_predecessors.contains(&pc) || word & 0xfff != 0x06f))
                || witness_predecessors.contains(&destination)
                || (witnessed + 1..check_result).contains(&destination)
                || (destination == capture && pc != exit_jump_pc)
                || (capture + 1..=trap).contains(&destination)
                || ((trap + 1..witnessed).contains(&destination) && !(trap..witnessed).contains(&pc))
                || (destination == checked_exit && pc != witness_jump)
                || ((checked_exit + 1..checked_end).contains(&destination)
                    && !(checked_exit..checked_end).contains(&pc))
                || ((check_result + 1..checked_exit).contains(&destination)
                    && !(check_result..checked_exit).contains(&pc))
                || (destination == check_result && !(witnessed..check_result).contains(&pc))
            {
                return Err("跳转绕过出口检查".into());
            }
        }
    }
    if let Some(&ecall) = artifact.symbols.get("s_return") {
        if ecall != shadow_end || instructions.get(&ecall) != Some(&(0x00000073, 4)) {
            return Err("ELF 顺序出口缺少 ecall 指令".into());
        }
    } else if let Some(&(word, width)) = instructions.get(&exit_jump_pc) {
        if word & 0xfff != 0x06f || direct_target(exit_jump_pc, word, width)? != Some(capture) {
            return Err("跳转绕过出口检查".into());
        }
    }
    if !instructions.contains_key(&entry)
        || instructions.get(&payload).is_none_or(|(_, width)| *width != case.instruction_bytes.len())
        || ![after, exit_jump_pc, trap, checked_exit, check_result, witnessed, witness_jump]
            .iter()
            .all(|address| instructions.contains_key(address))
        || !(exit_jump_pc < capture && capture < trap && trap < interrupt_exit)
        || interrupt_exit.checked_add(4) != Some(witnessed)
        || instructions.get(&interrupt_exit).is_none_or(|&(word, width)| width != 4 || word & 0xfff != 0x06f)
        || !(witnessed < check_result
            && check_result < witness_jump
            && witness_jump < checked_exit
            && checked_exit < checked_end)
        || instructions[&witness_jump].0 & 0xfff != 0x06f
        || direct_target(witness_jump, instructions[&witness_jump].0, instructions[&witness_jump].1)?
            != Some(checked_exit)
    {
        return Err("ELF 顺序或陷入入口未映射到指令边界".into());
    }
    Ok(instructions)
}

fn signed(value: u32, bits: u32) -> i64 {
    i64::from(((value << (32 - bits)) as i32) >> (32 - bits))
}

pub(super) fn direct_target(pc: u64, ins: u32, width: usize) -> Result<Option<u64>, String> {
    let offset = if width == 4 {
        match ins & 0x7f {
            0x67 => return Err("测试桩包含间接跳转".into()),
            0x6f => signed(((ins >> 31) << 20) | (ins & 0xff000) | ((ins >> 9) & 0x800) | ((ins >> 20) & 0x7fe), 21),
            0x63 => {
                signed(((ins >> 31) << 12) | ((ins << 4) & 0x800) | ((ins >> 20) & 0x7e0) | ((ins >> 7) & 0x1e), 13)
            }
            _ => return Ok(None),
        }
    } else {
        match (ins & 3, ins >> 13) {
            (2, 4) if ins & 0x7c == 0 && ins & 0xf80 != 0 => return Err("测试桩包含间接跳转".into()),
            (1, 5) => signed(
                ((ins >> 1) & 0x800)
                    | ((ins >> 7) & 0x10)
                    | ((ins >> 1) & 0x300)
                    | ((ins << 2) & 0x400)
                    | ((ins >> 1) & 0x40)
                    | ((ins << 1) & 0x80)
                    | ((ins >> 2) & 0xe)
                    | ((ins << 3) & 0x20),
                12,
            ),
            (1, 6 | 7) => signed(
                ((ins >> 4) & 0x100)
                    | ((ins >> 7) & 0x18)
                    | ((ins << 1) & 0xc0)
                    | ((ins >> 2) & 0x6)
                    | ((ins << 3) & 0x20),
                9,
            ),
            _ => return Ok(None),
        }
    };
    Ok(Some(pc.wrapping_add_signed(offset)))
}
