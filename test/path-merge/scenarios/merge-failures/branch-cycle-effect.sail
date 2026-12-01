// --- TOML
// title = "分支内推进外部周期"
// intent = "原先周期原语被分类为静态效应；合并后按 x 保留推进，尾段依周期数返回 0 或 1。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1], values = { out_value = "#x01" }, accesses = [] },
// ]
//
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "周期原语仍被当作静态效应拒绝" }
//
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "尾段仍收到两条路径", shape = "路径仍按 x 分成两组", tail_function = "尾段仍推演两次", "expect_rejections.1" = "周期原语仍被当作静态效应拒绝" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

val tick = {c: "cycle_count"} : unit -> unit
val ticks = {c: "get_cycle_count"} : unit -> int

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then () else tick(());
  finish(if ticks(()) == 0 then 0x00 else 0x01)
}
