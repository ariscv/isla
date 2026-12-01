// --- TOML
// title = "两臂在汇合点保留不同的寄存器引用"
// # 活跃槽记录不同引用时以 IncompatibleState 拆分。汇合状态应保留带守卫的引用。
// intent = "x=0 续接读 R，x=1 续接读 S。合并后仅当前输入选中的寄存器读事件生效。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// expect_rejections = [{ reason = "IncompatibleState", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "R", data = "#xa1" }] },
//   { input = [1], values = { out_value = "#xb2" }, accesses = [{ register = "R", data = "#xa1", operation = "write" }, { register = "S", data = "#xb2", operation = "write" }, { register = "S", data = "#xb2" }] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "不同引用仍分开交付", shape = "引用选择的两侧仍由不同路径覆盖", tail_function = "按引用分别进入尾段", "expect_rejections.1" = "不同寄存器引用仍触发 IncompatibleState" }
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "不同引用仍分开交付", shape = "引用选择的两侧仍由不同路径覆盖", tail_function = "按引用分别进入尾段", "expect_rejections.1" = "不同寄存器引用仍触发 IncompatibleState" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)
function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}


function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0xA1;
  S = 0xB2;
  let chosen = if x == 0b0 then ref R else ref S;
  finish(*chosen)
}
