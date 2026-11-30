// --- TOML
// title = "内层汇合后格式化符号位"
// intent = "x=0 臂先合并 y，再将已约束为零的 x 转字符串。非缺省形状由长跑配置自带的 defer_exit_check 触发，通用配置可直接汇合。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "UnknownDeferredMode", profile = "default", count = 0 }, { reason = "UnknownDeferredMode", function = "prop", pc = 30, handling = "partial_commit_prefix", profile = "long", count = 1 }]
// long_merged = { paths = 2, tail_calls = 2 }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x11" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x22" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x33" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x33" }, accesses = [] },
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
  let value = if x == 0b0 then {
    let r = if y == 0b0 then 0x11 else 0x22;
    let text = bits_str(x);
    if text == bits_str(0b0) then r else 0xFF
  } else 0x33;
  finish(value)
}
