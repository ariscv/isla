.section .text.init
.globl _start
.option norvc
.option norelax
_start:
    li t0, 0x20008
    csrc mstatus, t0
    csrw satp, zero
    csrw medeleg, zero
    csrw mideleg, zero
    csrw mie, zero
    csrw mcause, zero
    csrw mtval, zero
    csrw mepc, zero
    csrw 0x30a, zero
    la t0, trap_handler
    csrw mtvec, t0
    li t0, -1
    .4byte 0x3b029073 # csrw pmpaddr0, t0
    li t0, 0x1f
    .4byte 0x3a029073 # csrw pmpcfg0, t0
    li t0, 0x80100000
    li t1, 0x20040001
    sd t1, 0(t0)
    li t0, 0x80100800
    li t1, 0x20040421
    sd t1, 0(t0)
    li t0, 0x80100808
    li t1, 0xa55aa55aa55aa55a
    sd t1, 0(t0)
    li t0, 0x80101000
    li t1, 0x80000000200420c9
    sd t1, 0(t0)
    li t0, 0x80101008
    li t1, 0xa55aa55aa55aa55a
    sd t1, 0(t0)
    li t0, 0x80200000
    li t1, 0x20408801
    sd t1, 0(t0)
    li t0, 0x80200008
    li t1, 0xa55aa55aa55aa55a
    sd t1, 0(t0)
    li t0, 0x81022000
    li t1, 0x20040001
    sd t1, 0(t0)
    li t0, 0x81022008
    li t1, 0xa55aa55aa55aa55a
    sd t1, 0(t0)
    fence rw, rw
    li t0, 0x9000000000080200
    csrw satp, t0
    sfence.vma x0, x0
    li t0, 0xa000a0800
    csrw mstatus, t0
    li x1, 0x20000000
    li x2, 0x0
    li x3, 0x0
    li x4, 0x0
    li x5, 0x0
    li x6, 0x0
    li x7, 0x0
    li x8, 0x0
    li x9, 0x0
    li x10, 0x0
    li x11, 0x0
    li x12, 0x0
    li x13, 0x0
    li x14, 0x0
    li x15, 0x0
    li x16, 0x0
    li x17, 0x0
    li x18, 0x0
    li x19, 0x0
    li x20, 0x0
    li x21, 0x0
    li x22, 0x0
    li x23, 0x0
    li x24, 0x0
    li x25, 0x0
    li x26, 0x0
    li x27, 0x0
    li x28, 0x0
    li x29, 0x0
    li x30, 0x0
    li x31, 0x0
payload_ins:
    ld x2, 0(x1)
    mv x31, x2
    li t0, 0x20000
    csrc mstatus, t0
    csrr s0, mcause
    csrr s1, mtval
    csrr s2, mepc
    j check_result
.balign 4
trap_handler:
    mv x31, x2
    li t0, 0x20000
    csrc mstatus, t0
    csrr s0, mcause
    csrr s1, mtval
    csrr s2, mepc
    j fail_unexpected_trap
check_result:
    li t0, 0x20040001
    bne x31, t0, fail_rd
check_memory:
    li t0, 0x80100000
    ld t2, 0(t0)
    li t1, 0x20040001
    bne t2, t1, fail_memory
    li t0, 0x80100800
    ld t2, 0(t0)
    li t1, 0x20040421
    bne t2, t1, fail_memory
    li t0, 0x80100808
    ld t2, 0(t0)
    li t1, 0xa55aa55aa55aa55a
    bne t2, t1, fail_memory
    li t0, 0x80101000
    ld t2, 0(t0)
    li t1, 0x80000000200420c9
    bne t2, t1, fail_memory
    li t0, 0x80101008
    ld t2, 0(t0)
    li t1, 0xa55aa55aa55aa55a
    bne t2, t1, fail_memory
    li t0, 0x80200000
    ld t2, 0(t0)
    li t1, 0x20408801
    bne t2, t1, fail_memory
    li t0, 0x80200008
    ld t2, 0(t0)
    li t1, 0xa55aa55aa55aa55a
    bne t2, t1, fail_memory
    li t0, 0x81022000
    ld t2, 0(t0)
    li t1, 0x20040001
    bne t2, t1, fail_memory
    li t0, 0x81022008
    ld t2, 0(t0)
    li t1, 0xa55aa55aa55aa55a
    bne t2, t1, fail_memory
good_trap:
    li a0, 0
good_trap_ins:
    .4byte 0x0005006b
fail_unexpected_trap:
    li a0, 1
fail_unexpected_trap_trap:
    .4byte 0x0005006b
    j fail_unexpected_trap
fail_missing_trap:
    li a0, 1
fail_missing_trap_trap:
    .4byte 0x0005006b
    j fail_missing_trap
fail_rd:
    li a0, 1
fail_rd_trap:
    .4byte 0x0005006b
    j fail_rd
fail_mepc:
    li a0, 1
fail_mepc_trap:
    .4byte 0x0005006b
    j fail_mepc
fail_cause:
    li a0, 1
fail_cause_trap:
    .4byte 0x0005006b
    j fail_cause
fail_tval:
    li a0, 1
fail_tval_trap:
    .4byte 0x0005006b
    j fail_tval
fail_memory:
    li a0, 1
fail_memory_trap:
    .4byte 0x0005006b
    j fail_memory
