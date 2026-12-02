// --- TOML
// title = "互斥假设使区域出口不可满足"
// intent = "x=1 的两臂各加入与本臂守卫矛盾的假设。出口认证撤销候选，只有 x=0 的两种输入到达写回。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 1
// excluded_inputs = [[1, 0], [1, 1]]
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xc3" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xc3" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]]], merged = [["*"]] },
// ]
// expect_rejections = [{ reason = "ExitUnsat", count = 1, function = "prop", pc = 63, stage = "exit_certification", handling = "rejected" }]
// path_merge = { defer_exit_check = true, prune_constant_branches = false }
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

val constrain = {c: "assume"} : bool -> unit

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let never = (unsigned(y) + unsigned(not_vec(y))) != 1;
  let value = if x == 0b0 then 0xC3 else {
    if never then while true do ();
    if y == 0b0 then { constrain(y == 0b1); 0xB2 } else { constrain(y == 0b0); 0xA1 }
  };
  finish(value)
}
