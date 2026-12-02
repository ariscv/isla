OUTPUT_ARCH("riscv")
ENTRY(_start)
SECTIONS {
  .text.init 0x80000000 : { *(.text.init) }
  /DISCARD/ : { *(.comment) *(.note*) *(.riscv.attributes) }
}
