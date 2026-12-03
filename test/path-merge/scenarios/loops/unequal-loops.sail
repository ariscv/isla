// --- TOML
// title = "两臂执行不同次数的有界循环"
// intent = "从 0 开始，左臂用 0 翻转一次，右臂依次用 0、1 翻转两次。两臂结果为 1、0，退出循环后共用一次写回。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "循环结束后只保留最终一位，且没有外部效应。"
// loop_entries = [{ function = "left_step", arg = 0, values = [0] }, { function = "right_step", arg = 0, values = [0, 1] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1], values = { out_value = "#b0" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "left_step", off = [[[0]]], merged = [[[0]]] },
//   { probe = "right_step", off = [[[1]], [[1]]], merged = [[[1]], [[1]]] },
//   { probe = "write_result_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function left_step(b : bits(1)) -> bits(1) = not_vec(b)

function right_step(b : bits(1)) -> bits(1) = not_vec(b)

function prop(x : bits(1)) -> bool = {
  path_x = x;
  var b = 0b0;
  if x == 0b0 then { // @fork choose-x-b0
    foreach (i from 0 to 0) { b = left_step(b) }
  } else {
    foreach (i from 0 to 1) { b = right_step(b) }
  };
  write_result_value(b); // @join resume-write-result-value-b
  out_value == not_vec(x)
}
