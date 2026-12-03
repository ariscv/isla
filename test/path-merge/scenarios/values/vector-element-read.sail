// --- TOML
// title = "读取定长向量的元素"
// intent = "降序向量的第 1 位恒为 1，第 0 位等于 x，按此顺序拼接。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "同长向量各位置可独立选择。"
// status = "ready"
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

function write_and_check(v : vector(2, bits(1)), x : bits(1)) -> bool = {
  out_value = v[1] @ v[0];
  out_value == (0b1 @ x)
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : vector(2, bits(1)) = if x == 0b0 then [0b1, 0b0] else [0b1, 0b1]; // @fork choose-v-vector
  write_and_check(v, x) // @join resume-write-and-check-v
}
