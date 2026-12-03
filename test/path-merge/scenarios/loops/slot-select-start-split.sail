// --- TOML
// title = "按具体起点拆片的循环寄存器选槽"
// intent = "从输入给出的槽号起逐槽加一，各片以具体槽号读写，到循环出口汇合。"
// inputs = { path_vstart = 2 }
// observe = "V0"
// registers = ["V1", "V2", "V3"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "四个起点在循环出口汇合。"
// expected_outcomes = [
//   { input = [0], values = { V0 = "#x11", V1 = "#x21", V2 = "#x31", V3 = "#x41" }, accesses = [] },
//   { input = [1], values = { V0 = "#x10", V1 = "#x21", V2 = "#x31", V3 = "#x41" }, accesses = [] },
//   { input = [2], values = { V0 = "#x10", V1 = "#x20", V2 = "#x31", V3 = "#x41" }, accesses = [] },
//   { input = [3], values = { V0 = "#x10", V1 = "#x20", V2 = "#x30", V3 = "#x41" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_vstart : bits(2)
register V0 : bits(8)
register V1 : bits(8)
register V2 : bits(8)
register V3 : bits(8)

let bank : vector(4, dec, register(bits(8))) = [ref V3, ref V2, ref V1, ref V0]
val bank_read = monadic "read_register_from_vector" : (int, vector(4, dec, register(bits(8)))) -> bits(8)
val bank_write = monadic "write_register_from_vector" : (int, bits(8), vector(4, dec, register(bits(8)))) -> unit

function bump(vstart : bits(2)) -> unit = {
  foreach (i from unsigned(vstart) to 3) { // @fork choose-foreach-i @fork choose-foreach-i-2 @join resume-foreach-i
    bank_write(i, bank_read(i, bank) + 0x01, bank)
  }
}

function finish() -> unit = ()

function prop(vstart : bits(2)) -> bool = {
  path_vstart = vstart;
  V0 = 0x10;
  V1 = 0x20;
  V2 = 0x30;
  V3 = 0x40;
  bump(vstart);
  finish();
  true
}
