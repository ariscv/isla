// --- TOML
// title = "读回具体与符号整数"
// intent = "只有 x 决定分叉。x=0 的三位结果是 3，x=1 把 y 按无符号数扩为三位。关闭合并时两臂各进入一次续接，汇合后只进入一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "符号整数与单个具体值可用相同整数位宽按守卫选择。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b011" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b011" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b001" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_and_check", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(3)

function write_and_check(v : range(0, 7), x : bits(1), y : bits(1)) -> bool = {
  out_value = get_slice_int(3, v, 0);
  out_value == (0b0 @ not_vec(x) @ or_vec(not_vec(x), y))
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let v : range(0, 7) = if x == 0b0 then 3 else unsigned(y); // @fork choose-v-range
  write_and_check(v, x, y) // @join resume-write-and-check-v
}
