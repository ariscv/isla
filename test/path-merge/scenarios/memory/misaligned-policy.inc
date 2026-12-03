default Order dec
$include <prelude.sail>

// NoFault = 00，AlignmentFault = 01，AccessFault = 10。
function misaligned_policy(paddr : bits(64), pbmt : bits(2)) -> bits(2) = {
  let page = paddr & 0xFFFFFFFFFFFFF000;
  let dram = page == 0x0000000080000000 | page == 0x0000000080001000;
  let device = page == 0x0000000010000000 | page == 0x000000007FFFF000 | page == 0x0000000080002000;
  let alignment_fault = page == 0x0000000010001000;
  // 对照 mem.sail 的 misaligned_pma_check。先查区域，NC 和 IO 才能覆盖其静态策略。
  if not_bool(dram | device | alignment_fault) then 0b10
  else if pbmt == 0b01 then 0b01
  else if pbmt == 0b10 then 0b10
  else if device then 0b10
  else if alignment_fault then 0b01
  else 0b00
}
