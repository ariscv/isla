// --- TOML
// title = "区分两个符号表达式"
// intent = "只有 x 决定分叉。x=0 选 y，x=1 选 y 的按位取反。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两个等宽表达式可用分支守卫选取。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b1" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b0" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function write_and_check(v : bits(1), x : bits(1), y : bits(1)) -> bool = {
  out_value = v;
  out_value == xor_vec(x, y)
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let v : bits(1) = if x == 0b0 then y else not_vec(y); // @fork choose-v-x
  write_and_check(v, x, y) // @join resume-write-and-check-v
}
