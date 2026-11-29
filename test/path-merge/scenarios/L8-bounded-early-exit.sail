// --- TOML
// title = "三级上界、按数据提前退出（pt_walk 形状）：不拆、出口合并"
// intent = "R8：次数上界写死为 3，第 level 级按输入位决定是否为叶子提前返回；这是有限次循环，不做入口拆分，也不报告为第二类循环。三个提前返回和走满三级之后共用写回。"
// tail_function = "finish_value"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// loop_entries = [{ function = "walk", arg = 0, values = ["symbolic"] }]
// must_merge = "三次提前返回与走满三级四种出口汇合。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, writes = [] },
//   { input = [1], values = { out_value = "#b00" }, writes = [] },
//   { input = [2], values = { out_value = "#b01" }, writes = [] },
//   { input = [3], values = { out_value = "#b00" }, writes = [] },
//   { input = [4], values = { out_value = "#b10" }, writes = [] },
//   { input = [5], values = { out_value = "#b00" }, writes = [] },
//   { input = [6], values = { out_value = "#b01" }, writes = [] },
//   { input = [7], values = { out_value = "#b00" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(2)

function walk(x : bits(3)) -> bits(2) = {
  foreach (level from 0 to 2) {
    if x[level] == bitone then return get_slice_int(2, level, 0)
  };
  0b11
}

function finish_value(value : bits(2)) -> bits(2) = value

function prop(x : bits(3)) -> bool = {
  path_x = x;
  out_value = finish_value(walk(x));
  true
}
