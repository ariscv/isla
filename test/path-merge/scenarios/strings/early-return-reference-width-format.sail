// --- TOML
// title = "提前返回与按输入位宽格式化引用读值"
// intent = "x=3 提前返回。其余输入选 R 或 S 写入 0xAB，读回后的低四位或八位参与格式化。调用方共用一次写回。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x04", R = "#xab", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#xab" }, { register = "R", data = "#xab" }] },
//   { input = [1], values = { out_value = "#x04", R = "#x00", S = "#xab" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#xab" }, { register = "S", data = "#xab" }] },
//   { input = [2], values = { out_value = "#x08", R = "#xab", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#xab" }, { register = "R", data = "#xab" }] },
//   { input = [3], values = { out_value = "#xee", R = "#x00", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }] },
// ]
// join_probes = [
//   { probe = "probe_after_format", off = [[[0]], [[1]], [[2]]], merged = [[[0], [1], [2]]] },
//   { probe = "finish", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register R : bits(8)
register S : bits(8)
register path_x : bits(2)
register out_value : bits(8)

function probe_after_format() -> unit = ()
function finish(value : bits(8)) -> bool = { out_value = value; true }

function choose(x : bits(2)) -> bits(8) = {
  if x == 0b11 then return 0xEE; // @fork choose-x-b11
  let target = if x[0] == bitzero then ref R else ref S; // @fork choose-target-x
  (*target) = 0xAB;
  let data = *target;
  let 'width = if x[1] == bitzero then 4 else 8; // @fork choose-width-x @join resume-width-x @join resume-width-x-2 @join resume-width-x-3
  let text = bits_str(data[width - 1 .. 0]); // @fork choose-text-bits-str @join resume-text-bits-str
  probe_after_format();
  if text == bits_str(0xB) then 0x04 else if text == bits_str(0xAB) then 0x08 else 0xFF // @fork choose-text-bits-str-2 @fork choose-text-bits-str-3
}

function prop(x : bits(2)) -> bool = {
  path_x = x;
  R = 0x00;
  S = 0x00;
  finish(choose(x))
}
