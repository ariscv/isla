// --- TOML
// title = "合并两个不同的等宽位向量"
// intent = "两臂保留高位 1，低位为 x。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// must_merge = "两个值的位宽相同，一条路径可按守卫选择值。"
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(2)

function write_and_check(value : bits(2), x : bits(1)) -> bool = {
  out_value = value;
  out_value == (0b1 @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let value : bits(2) = if x == 0b0 then 0b10 else 0b11; // @fork choose-value-x
  write_and_check(value, x) // @join resume-write-and-check-value
}
