// --- TOML
// title = "内层汇合后格式化符号位"
// intent = "x=0 臂先合并 y，之后格式化该臂已经约束为零的 x。两套配置均只进入一次公共续接。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "UnknownDeferredMode", count = 0 }, { reason = "RetryOperand", subreason = "Scalar", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x11" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x22" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x33" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x33" }, accesses = [] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// profile = "long"
// checks = { expect_paths = "格式化后仍保留两个外臂。", shape = "内层汇合后的路径仍与另一外臂分开。", tail_function = "两个外臂分别进入公共尾段。", "expect_rejections.1" = "延后认证在已约束为零的 x 上触发部分提交。" }
// [[capability_xfails]]
// mode = "flat"
// profile = "long"
// checks = { expect_paths = "格式化后仍保留两个外臂。", shape = "内层汇合后的路径仍与另一外臂分开。", tail_function = "两个外臂分别进入公共尾段。", "expect_rejections.1" = "延后认证在已约束为零的 x 上触发部分提交。" }
// ---
// 此前延后认证在格式化处部分提交前缀。此处可利用活臂的 x=0，格式化后继续汇合。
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
  let value = if x == 0b0 then {
    let r = if y == 0b0 then 0x11 else 0x22;
    let text = bits_str(x);
    if text == bits_str(0b0) then r else 0xFF
  } else 0x33;
  finish(value)
}
