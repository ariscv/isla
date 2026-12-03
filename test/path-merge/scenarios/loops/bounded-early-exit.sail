// --- TOML
// title = "三级上界、按数据提前退出（pt_walk 形状）：不拆、出口合并"
// intent = "次数上界写死为 3，第 level 级按输入位决定是否为叶子提前返回；这是有限次循环，不做入口拆分，也不报告为第二类循环。三个提前返回和走满三级之后共用写回。"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// loop_entries = [{ function = "walk", arg = 0, values = ["symbolic"] }]
// must_merge = "三次提前返回与走满三级四种出口汇合。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3], values = { out_value = "#b00" }, accesses = [] },
//   { input = [4], values = { out_value = "#b10" }, accesses = [] },
//   { input = [5], values = { out_value = "#b00" }, accesses = [] },
//   { input = [6], values = { out_value = "#b01" }, accesses = [] },
//   { input = [7], values = { out_value = "#b00" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[1], [3], [5], [7]], [[2], [6]], [[4]], [[0]]], merged = [["*"]] },
//   { probe = "probe_join_loop_fallthrough", off = [[[0]]], merged = [[[0]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(2)

function probe_join_loop_fallthrough() -> unit = ()

function walk(x : bits(3)) -> bits(2) = {
  foreach (level from 0 to 2) {
    if x[level] == bitone then return get_slice_int(2, level, 0) // @fork choose-x-level
  };
  probe_join_loop_fallthrough();
  0b11
}

function finish_value(value : bits(2)) -> bits(2) = value

function prop(x : bits(3)) -> bool = {
  path_x = x;
  out_value = finish_value(walk(x));
  true
}
