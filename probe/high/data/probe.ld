OUTPUT_ARCH("riscv")
ENTRY(_start)
SECTIONS {
  .text.init 0x80000000 : { *(.text.init) }
  .sample0 0x80200000 : { *(.sample0) }
  .sample1 0x501e4000000 : { *(.sample1) }
  /DISCARD/ : { *(.comment) *(.note*) *(.riscv.attributes) }
}
