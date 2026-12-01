// --- TOML
// title = "单臂公告分支目标后汇合"
// intent = "只有 x=1 调用分支公告原语，另一臂直接继续；两臂的目标低字节和后续执行次数分别核对。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x04" }, accesses = [] },
//   { input = [1], values = { out_value = "#x80" }, accesses = [] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "分支公告原语仍被当作静态效应拒绝" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "分支公告原语仍被当作静态效应拒绝" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

val announce = {c: "branch_announce"} : (int, bits(64)) -> unit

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
  let target : bits(64) = if x == 0b1 then announced_target(0x0000000000001080) else 0x0000000000001004;
  finish(target[7 .. 0])
}
