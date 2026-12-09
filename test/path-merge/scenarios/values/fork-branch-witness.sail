// --- TOML
// title = "普通分叉与汇合续接的布尔见证"
// intent = "分叉条件来自符号位向量。普通分叉的恢复任务与汇合续接必须保留输入和输出的对应关系。"
// inputs = { path_x = 1 }
// must_merge = "两个等宽结果只在同一处续接。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x12" }, accesses = [] },
//   { input = [1], values = { out_value = "#x25" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish_value(value : bits(8)) -> unit = {
  out_value = value
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let value : bits(8) = if x == 0b1 then 0x25 else 0x12; // @fork choose-value
  finish_value(value); // @join resume-finish-value
  out_value[0 .. 0] == x
}
