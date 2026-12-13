.option norvc
.option norelax
.section .text.init, "ax", @progbits
.globl _start
_start:
{{init}}
.section .text.payload, "ax", @progbits
.globl payload_ins
payload_ins:
{{payload}}
after_test:
{{fallthrough}}
.section .text.check, "ax", @progbits
{{capture}}
{{checks}}
{{exits}}
.section .rodata, "a", @progbits
.balign 8
{{data}}
.section .data.snapshot, "aw", @progbits
.balign 16
exit_target: .byte 0
.balign 8
{{snapshot}}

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
