.section .text.init
.globl _start
.option norvc
.option norelax
_start:
    li t0, 0x20008
    csrc mstatus, t0
    csrw satp, zero
    la t0, bad
    csrw mtvec, t0
    fence rw, rw
    li t0, 0x80200000
    ld t2, 0(t0)
    li t1, 0x123456789abcdef0
    bne t2, t1, bad
    li t0, 0x501e4000000
    ld t2, 0(t0)
    li t1, 0xfedcba9876543210
    bne t2, t1, bad
good:
    li a0, 0
    .4byte 0x0005006b
    j good
.balign 4
bad:
    li a0, 1
    .4byte 0x0005006b
    j bad
.section .sample0, "aw", @progbits
    .dword 0x123456789abcdef0
.section .sample1, "aw", @progbits
    .dword 0xfedcba9876543210
