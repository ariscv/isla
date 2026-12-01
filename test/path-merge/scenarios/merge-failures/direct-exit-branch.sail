// --- TOML
// title = "一臂直接退出"
// # x=1 在虚拟出口触发 Exit 拒绝。合并区域应交付退出叶，x=0 正常续接。
// intent = "x=1 作为独立退出叶交付，只有 x=0 正常写回 0xA1。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "Exit", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], terminal = "exit" },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { "expect_rejections.2" = "退出叶仍触发 Exit", expect_root_rejections = "根区域拒绝后退回普通执行" }
// [[capability_xfails]]
// mode = "flat"
// checks = { "expect_rejections.2" = "退出叶仍触发 Exit", expect_root_rejections = "根区域拒绝后退回普通执行" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then exit();
  finish(if x == 0b0 then 0xA1 else 0xB2)
}
