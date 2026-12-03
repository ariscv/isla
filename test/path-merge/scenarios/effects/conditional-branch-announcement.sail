// --- TOML
// title = "单臂公告分支目标后汇合"
// intent = "只有 x=1 调用分支公告原语，另一臂直接继续；核对公告的位宽与完整目标，以及两臂的返回值和续接次数。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x04" }, accesses = [] },
//   { input = [1], values = { out_value = "#x80" }, accesses = [{ primitive = "branch_announce", args = ["#x00000000000000000000000000000040", "#x0000000000001080"] }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

val announce = {c: "branch_announce"} : (int(64), bits(64)) -> unit

function announced_target(target : bits(64)) -> bits(64) = {
  announce(64, target);
  target
}

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let target : bits(64) = if x == 0b1 then announced_target(0x0000000000001080) else 0x0000000000001004; // @fork choose-target-x
  finish(target[7 .. 0]) // @join resume-finish-target
}
