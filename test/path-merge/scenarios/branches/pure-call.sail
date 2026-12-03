// --- TOML
// title = "单臂调用纯函数"
// intent = "x=0 直接取 y，只有 x=1 的臂调用一次 flip(y)，结果是 x xor y。两个分支共享一次写回。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "调用没有额外效应且返回位宽相同。"
// status = "ready"
// loop_entries = [{ function = "flip", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b0" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "flip", off = [[[1, 0], [1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "write_result_value", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

function flip(b : bits(1)) -> bits(1) = not_vec(b)

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let result_value = if x == 0b0 then y else flip(y); // @fork choose-result-value-x
  write_result_value(result_value); // @join resume-write-result-value-result-value
  out_value == xor_vec(x, y)
}
