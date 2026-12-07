.option norvc
.option norelax
.section .text.init, "ax", @progbits
.globl _start
_start:
.irp reg,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    li x\reg, 0
.endr
    la t0, init_trap
    csrw mtvec, t0
    la t0, after_test
    csrw mepc, t0
    csrw satp, zero
    li t0, {status}
    csrw mstatus, t0
    li t0, 0x6600
    csrs mstatus, t0

    la t0, initial_memory
    la t1, initial_memory_end
1:  beq t0, t1, 2f
    ld t2, 0(t0)
    ld t3, 8(t0)
    sd t3, 0(t2)
    addi t0, t0, 16
    j 1b
2:  la t0, test_trap
    csrw mtvec, t0
    li t0, 0
    li t1, 0
    li t2, 0
    li t3, 0
{vector_setup}{registers}{payload_entry}payload_ins:
    .4byte {instruction}
after_test:
{post_checks}    li a0, {retired}
    j _exit

.balign 4
test_trap:
    csrr t0, mepc
    la t1, payload_ins
    bne t0, t1, observation_trap
    csrr a0, mcause
    li t0, 64
    bgeu a0, t0, unknown_trap
    addi a0, a0, {trap_base}
    j _exit
observation_trap:
    li a0, {observation_trap}
    j _exit
unknown_trap:
    li a0, {unknown_trap}
    j _exit
rd_mismatch:
    li a0, {rd_mismatch}
    j _exit
memory_mismatch:
    li a0, {memory_mismatch}
    j _exit

.balign 4
init_trap:
    li a0, {init_trap}

.balign 4
_exit:
    la t0, exit_target
    lbu t0, 0(t0)
    bnez t0, spike_exit
    li t0, {exit_address}
    sd a0, 0(t0)
1:  j 1b
spike_exit:
    la t0, tohost
    slli a1, a0, 1
    ori a1, a1, 1
    sd a1, 0(t0)
1:  j 1b

.section .data, "aw", @progbits
exit_target: .byte 0
.balign 8
initial_memory:
{memory}initial_memory_end:
.balign 8
expected_memory:
{expected_memory}expected_memory_end:
.balign 16
{vector_data}

.section .stack, "aw", @nobits
.balign 16
_stack_bottom:
.space 4096
_stack_top:

.section .tohost, "aw", @progbits
.balign 16
.globl tohost, fromhost
tohost: .dword 0
fromhost: .dword 0
