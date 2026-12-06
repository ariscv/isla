// --- TOML
// title = "并行两臂真实内存写后读与寄存器写汇合"
// intent = "开启 sequential_ram，两臂并行写同址内存并读回，汇合后再次读回内存；验证带守卫 WriteMem/ReadMem/WriteReg 跨线程导入与 -T 1 完全一致。"
// inputs = { in_a = 1 }
// observe = "out_r"
// registers = ["out_post"]
// sequential_ram = true
// must_merge = "带真实内存写后读与寄存器写的两臂并行合并为 1 条路径。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_r = "#xa1", out_post = "#xa1" }, accesses = [
//     { operation = "write", address = "0x0000000000001000", bytes = 1, data = "0xa1" },
//     { operation = "read",  address = "0x0000000000001000", bytes = 1, data = "0xa1" },
//     { operation = "read",  address = "0x0000000000001000", bytes = 1, data = "0xa1" },
//   ] },
//   { input = [1], values = { out_r = "#xb2", out_post = "#xb2" }, accesses = [
//     { operation = "write", address = "0x0000000000001000", bytes = 1, data = "0xb2" },
//     { operation = "read",  address = "0x0000000000001000", bytes = 1, data = "0xb2" },
//     { operation = "read",  address = "0x0000000000001000", bytes = 1, data = "0xb2" },
//   ] },
// ]
// join_probes = [
//   { probe = "probe_post_read", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int, bits(8)) -> bool
val load  = {c: "platform_read_mem"}  : (unit, int, bits(64), int) -> bits(8)

register in_a : bits(1)
register out_r : bits(8)
register out_post : bits(8)

function mem_arm(v : bits(8)) -> unit = {
  let _ = store((), 64, 0x0000000000001000, 1, v);
  out_r = load((), 64, 0x0000000000001000, 1)
}

function probe_post_read() -> unit = {
  out_post = load((), 64, 0x0000000000001000, 1)
}

function prop(a : bits(1)) -> bool = {
  in_a = a;
  if a == 0b0 then mem_arm(0xa1) else mem_arm(0xb2); // @fork choose-a-b0
  probe_post_read(); // @join resume-probe-post-read
  true
}
