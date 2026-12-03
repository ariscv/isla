// --- TOML
// title = "分支内同名 let"
// intent = "x=0 的局部 b 为 1−y，x=1 的同名 b 为 y。两个作用域的结果共用一次写回。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两臂的局部绑定离开作用域后只留返回位。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let result_value = if x == 0b0 then { let b = not_vec(y); b } else { let b = y; b }; // @fork choose-result-value-x
  write_result_value(result_value); // @join resume-write-result-value-result-value
  out_value == xor_vec(not_vec(x), y)
}
