//! 链接器、联合求解和固定样本共用的测试桩布局。
use super::*;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Mailbox {
    Htif,
    Tsi { putchar: bool },
}

pub(crate) struct HarnessLayout {
    pub enter: u64,
    pub check: u64,
    pub observe: Option<u64>,
    pub enter_bytes: u64,
    pub check_bytes: u64,
    pub observe_bytes: u64,
    pub expected: u64,
    pub snapshot: u64,
    mailbox: Option<Mailbox>,
    grain: u8,
}

impl GeneratedCase {
    pub(crate) fn harness_layout(&self) -> Option<HarnessLayout> {
        let payload = self.payload_len() + self.fallthrough_shadow.iter().map(|b| b.len() as u64).sum::<u64>();
        self.riscv().replay.harness_layout(payload)
    }
}

impl RiscvReplayConfig {
    // 两侧各保存自己的复位值和硬连线位。只有发生切换或要求保持时才读取备份。
    pub(super) fn misa_reads(&self, misa: &Expr, preserved: Expr) -> [Expr; 2] {
        let init = &self.csr_init["misa"];
        let sides = if init.is_object() { [&init["dut"], &init["reference"]] } else { [init, init] };
        let differs = |bits: u64| {
            sides
                .iter()
                .map(|value| {
                    let reset = sample::integer(value).expect("平台应声明两侧的扩展初值");
                    not(field(misa, bits, reset & bits))
                })
                .fold(Exp::Bool(false), or)
        };
        [differs(self.writable_misa_mask), and(preserved, differs(!self.writable_misa_mask))]
    }

    pub(crate) fn harness_layout(&self, payload: u64) -> Option<HarnessLayout> {
        let p = self.pmp.as_ref().filter(|_| self.xlen == 64)?;
        let pc = self.harness.payload_addr?;
        // 载荷、顺序阴影和四字节退出指令之后，按平台链接要求对齐。
        let alignment = if p.mailbox.is_some() { 4096 } else { 4 };
        let check = (pc + payload + 4).next_multiple_of(alignment);
        Some(HarnessLayout {
            enter: pc - 0x200,
            check,
            // 联合求解时覆盖链接器允许的代码范围，链接后按实际长度缩小。
            enter_bytes: if p.mailbox.is_some() { 0x60 } else { 0x180 },
            check_bytes: 4096 - (check & 4095),
            observe_bytes: 0x400,
            observe: p.mailbox.map(|_| check + 0x1000),
            expected: (check + 0x4000) & !4095,
            snapshot: self.harness.reserved[1] - 0x4000,
            mailbox: p.mailbox,
            grain: p.grain,
        })
    }
}

impl HarnessLayout {
    pub(crate) fn stack(&self) -> u64 {
        self.snapshot + 0x800
    }
    pub(crate) fn evidence(&self) -> u64 {
        self.snapshot - 0x4000
    }

    pub(crate) const RESET_MISA: u64 = 0x180;
    pub(crate) const INITIAL_MISA: u64 = 0x188;

    // 快照从 x1 开始。清除未锁定项后读取见证、后态检查表，最后通过平台邮箱退出。
    fn accesses(&self, mut check: impl FnMut(u64, u64, u64, u8, bool)) {
        check(self.enter, self.enter_bytes, 4, 4, false);
        check(self.check, self.check_bytes, 4, 4, false);
        if let Some(observe) = self.observe {
            // 此处先执行清除指令，随后才读取见证。两种邮箱平台均只有一组有效配置。
            check(observe, 4, 4, 4, false);
            check(observe + 4, self.observe_bytes - 4, 4, 4, true);
        } else {
            check(self.check, self.check_bytes, 4, 4, true);
        }
        check(self.snapshot + 8, 264, 8, 2, false);
        check(self.snapshot + 264, 8, 8, 1, true);
        if let Some(mailbox) = self.mailbox {
            let tohost = self.stack() + 4096;
            check(tohost, 8, 8, 2, true);
            if let Mailbox::Tsi { putchar } = mailbox {
                if putchar {
                    check(tohost, 8, 8, 1, true);
                } else {
                    check(tohost + 8, 8, 8, 3, true);
                }
            }
        }
    }

    // PC、整数寄存器、可用的浮点寄存器和 fcsr，最后是每个安装字的实际值。
    pub(crate) fn retired_words(float: bool, memory: usize) -> usize {
        33 + if float { 33 } else { 0 } + memory
    }

    fn evidence_accesses(&self, hardware: Option<(bool, usize)>, mut check: impl FnMut(u64, u64, u64, u8, bool)) {
        let Some(Mailbox::Tsi { putchar }) = self.mailbox else { return };
        let words = hardware.map_or(2, |(float, memory)| Self::retired_words(float, memory) as u64 + 2);
        let evidence = self.evidence();
        if hardware.is_some() {
            check(self.snapshot, 256, 8, 1, true);
        }
        check(evidence, words * 8, 8, 1, true);
        check(evidence + 8, (words - 1) * 8, 8, 2, true);
        if !putchar {
            let request = evidence + words * 8;
            check(request, 8, 8, 3, true);
            check(request + 16, 16, 8, 2, true);
            // 稀疏编码的上界包括两个换行、固定头部及每个非零字的索引和值。
            let bytes = if hardware.is_some() { 27 + (words - 1) * 20 } else { 34 };
            check(request + 64, bytes, 1, 2, true);
        }
    }

    pub(super) fn constrain(
        &self,
        assertions: &mut Vec<Expr>,
        ranges: &[Range],
        state: &State,
        max_words: usize,
    ) -> Result<(), ExecError> {
        let limit = if matches!(self.mailbox, Some(Mailbox::Tsi { .. })) { self.evidence() } else { self.snapshot };
        let Some(table_bytes) = (max_words as u64).checked_mul(16) else {
            assertions.push(Exp::Bool(false));
            return Ok(());
        };
        if self.expected.checked_add(table_bytes).is_none_or(|end| end > limit) {
            assertions.push(Exp::Bool(false));
            return Ok(());
        }
        let misa_reads = &state.misa_reads;
        for (offset, guard) in [Self::RESET_MISA, Self::INITIAL_MISA].into_iter().zip(misa_reads) {
            if *guard != Exp::Bool(false) {
                assertions.push(or(
                    not(guard.clone()),
                    allows(ranges, &word(self.snapshot + offset), 8, 1, Exp::Bool(true), false),
                ));
            }
        }
        let mut require = |guard: &Expr, start: u64, len: u64, width: u64, perm: u8, cleared: bool| {
            if *guard == Exp::Bool(false) {
                return;
            }
            let permitted =
                |a: &Expr| or(not(guard.clone()), allows(ranges, a, width, perm.into(), Exp::Bool(true), cleared));
            let end = start + len;
            let grain = 1u64 << (self.grain + 2);
            // 权限只在 PMP 边界处变化。不能把多次对齐访问合并成一次跨条目访问。
            if width <= grain && len / grain > 2 * ranges.len() as u64 {
                assertions.push(permitted(&word(start)));
                for edge in ranges.iter().flat_map(|r| [&r.start, &r.end]) {
                    let inside = and(lt(word(start), edge.clone()), lt(edge.clone(), word(end)));
                    assertions.push(or(not(inside), permitted(edge)));
                }
            } else {
                let step = grain.max(width);
                let mut a = start;
                while a < end {
                    assertions.push(permitted(&word(a)));
                    a = (a & !(step - 1)) + step;
                }
            }
        };
        self.accesses(|a, n, w, p, c| require(&Exp::Bool(true), a, n, w, p, c));
        // 检查表最多占用 max_words * 16 字节，直接按常量区间约束 PMP 读权限。
        if table_bytes > 0 {
            require(&Exp::Bool(true), self.expected, table_bytes, 8, 1, true);
        }
        if matches!(self.mailbox, Some(Mailbox::Tsi { .. })) {
            let normal = not(state.hardware_only.clone());
            self.evidence_accesses(None, |a, n, w, p, c| require(&normal, a, n, w, p, c));
            if state.hardware_only != Exp::Bool(false) {
                let no_float = field(&state.status, 0x6000, 0);
                for (float, enabled) in [(false, no_float.clone()), (true, not(no_float))] {
                    let guard = and(state.hardware_only.clone(), enabled);
                    self.evidence_accesses(Some((float, max_words)), |a, n, w, p, c| require(&guard, a, n, w, p, c));
                    if max_words > 0 && matches!(self.mailbox, Some(Mailbox::Tsi { putchar: false })) {
                        let max_request = self.evidence() + (Self::retired_words(float, max_words) as u64 + 2) * 8;
                        require(&guard, max_request + 8, 8, 8, 2, true);
                        require(&guard, max_request + 32, 32, 1, 2, true);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn validate(&self, case: &GeneratedCase, reset_misa: bool, initial_misa: bool) -> Result<(), String> {
        let sys = case.riscv();
        let p = sys.replay.pmp.as_ref().unwrap();
        let mut blocked = None;
        let mut check = |start, len, width, perm, cleared| {
            let allowed = if cleared { sample::pmp_allows_m_harness_access } else { sample::pmp_allows_machine };
            for a in (start..start + len).step_by(width as usize) {
                if !allowed(&sys.pmp_entries, p.address_bits, p.grain, a, a + width, perm) {
                    blocked.get_or_insert(a);
                    break;
                }
            }
        };
        self.accesses(&mut check);
        let hardware = matches!(case.expected, ExpectedOutcome::UnmodeledSailException { .. });
        self.evidence_accesses(hardware.then_some((sys.status & 0x6000 != 0, case.memory_writes.len())), &mut check);
        if hardware && matches!(self.mailbox, Some(Mailbox::Tsi { .. })) {
            for i in 0..case.memory_writes.len() as u64 {
                check(self.expected + i * 16, 8, 8, 1, true);
            }
        }
        if reset_misa {
            check(self.snapshot + Self::RESET_MISA, 8, 8, 1, false);
        }
        if initial_misa {
            check(self.snapshot + Self::INITIAL_MISA, 8, 8, 1, false);
        }
        if case.expected.checks().is_some() {
            check(self.expected, case.memory_writes.len() as u64 * 16, 8, 1, true);
        }
        if let Some(address) = blocked {
            return Err(format!("PMP 阻止测试桩访问 {address:#x}"));
        }
        Ok(())
    }

    pub(crate) fn entry_section(&self) -> String {
        format!(
            r#"  .text.enter {:#x} : {{ *(.text.enter) }} :text
  ASSERT(SIZEOF(.text.enter) <= {:#x}, "权限安装入口超出回放范围")"#,
            self.enter, self.enter_bytes
        )
    }
    pub(crate) fn check_sections(&self) -> String {
        let mut sections = format!(
            r#"  .text.check {:#x} : {{ *(.text.check) }} :text
  ASSERT(SIZEOF(.text.check) <= {:#x}, "检查代码超出回放范围")
"#,
            self.check, self.check_bytes
        );
        if let Some(observe) = self.observe {
            sections += &format!(
                r#"  .text.observe {observe:#x} : {{ *(.text.observe) }} :text
  ASSERT(SIZEOF(.text.observe) <= {:#x}, "取证代码超出回放范围")
"#,
                self.observe_bytes
            );
        }
        sections + &format!("  .rodata.expected {:#x} : {{ *(.rodata.expected) }} :text", self.expected)
    }
}
