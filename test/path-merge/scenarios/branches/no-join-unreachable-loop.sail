// --- TOML
// title = "不可达的无出口循环挡住静态汇合"
// intent = "外层分支的一臂在结构上能进入无出口循环。求解器排除该循环后，y 的两种取值在臂内重新汇合。"
// inputs = { path_x = 1, path_y = 1 }
// path_merge = { prune_constant_branches = false }
// expect_paths_unmerged = 3
// expect_paths_merged = 2
// expect_rejections = [{ reason = "NoJoin", count = 1, function = "prop", pc = 45, stage = "admission", handling = "rejected" }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#xa1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let never = (unsigned(y) + unsigned(not_vec(y))) != 1;
  let value = if x == 0b0 then 0xC3 else { // @fork choose-value-x
    if never then while true do ();
    if y == 0b0 then 0xB2 else 0xA1 // @fork choose-y-b0
  };
  finish(value) // @join resume-finish-value
}
