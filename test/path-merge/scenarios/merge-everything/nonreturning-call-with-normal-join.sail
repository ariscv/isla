// --- TOML
// title = "不返回的调用与三个正常臂共享分支"
// intent = "x=3 保留退出前写入，另外三个输入各返回一个值并汇合到同一次尾段。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// expect_root_rejections = 0
// registers = ["A"]
// must_not_merge = "显式退出的守卫只覆盖 x=3，且不能执行公共尾段。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [1], values = { out_value = "#xb2", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [2], values = { out_value = "#xc3", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [3], values = { out_value = "#x00", A = "#xd4" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#xd4" }], terminal = "exit" },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "三个正常臂仍分别交付", shape = "正常输入各保留独立守卫", tail_function = "被拒区域试探及普通分叉重复进入尾段", "expect_rejections.2" = "无正常返回的调用仍触发 RegionEscaped", expect_root_rejections = "根区域拒绝后退回普通执行" }
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "三个正常臂仍分别交付", shape = "正常输入各保留独立守卫", tail_function = "被拒区域试探及普通分叉重复进入尾段", "expect_rejections.2" = "无正常返回的调用仍触发 RegionEscaped", expect_root_rejections = "根区域拒绝后退回普通执行" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)
register A : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function halt() -> bits(8) = exit()


function prop(x : bits(2)) -> bool = {
  path_x = x;
  A = 0x55;
  out_value = 0x00;
  let value : bits(8) = if x == 0b00 then 0xA1 else if x == 0b01 then 0xB2 else if x == 0b10 then 0xC3 else {
    A = 0xD4;
    halt()
  };
  finish(value)
}
