// --- TOML
// title = "保留符号访存读值"
// intent = "分支之前从 0x1000 读一字节，高七位为零，最低位是 path_mem。x 只选择输出高位，保持一笔读。"
// inputs = { path_x = 1, path_mem = 1 }
// must_merge = "一次读取发生在分支之前，两臂共用读值，汇合后写出返回位。"
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x00" }] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x01" }] },
//   { input = [1, 0], values = { out_value = "#b10" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x00" }] },
//   { input = [1, 1], values = { out_value = "#b11" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x01" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int) -> bits(8)
val "assume" : bool -> unit

register path_x : bits(1)
register path_mem : bits(1)
register out_value : bits(2)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  let byte = load((), 64, 0x0000000000001000, 1);
  assume(byte[7 .. 1] == 0b0000000);
  path_x = x;
  path_mem = byte[0 .. 0];
  let high = if x == 0b0 then 0b0 else 0b1; // @fork choose-high-x
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = high @ byte[0 .. 0];
  out_value == (x @ path_mem)
}
