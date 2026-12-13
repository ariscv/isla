// --- TOML
// title = "父分支臂内的纯枚举叶函数延后认证"
// intent = "高位选择是否调用叶函数，叶函数按低位返回标签。父臂汇合后投影三个枚举值。"
// inputs = { path_x = 2 }
// path_merge = { defer_exit_check = true }
// report_native_checks = { line = 27, count = 0 }
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_tag", off = [[[0], [1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

enum Tag = { Skip, Even, Odd }
register path_x : bits(2)
register out_value : bits(2)

function probe_join_tag() -> unit = ()

function classify(x : bits(2)) -> Tag =
  if and_vec(x, 0b01) == 0b00 then Even else Odd // @fork choose-and-vec-x

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let tag = if x[1] == bitone then classify(x) else Skip; // @fork choose-tag-x
  let code : bits(2) = match tag { Skip => 0b00, Even => 0b01, Odd => 0b10 }; // @fork choose-code-tag @fork choose-code-tag-2 @join resume-code-tag @join resume-code-tag-2
  probe_join_tag();
  out_value = code;
  true
}
