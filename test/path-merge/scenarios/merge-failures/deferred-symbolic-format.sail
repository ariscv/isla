// --- TOML
// title = "内层汇合后格式化符号位"
// intent = "原先在延后模式取格式化实参的模型，导致提交前缀。符号字符串保留源位向量，比较后两臂共享 finish。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 3, merged = 1 }
// expect_rejections = [{ reason = "UnknownDeferredMode", count = 0 }]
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
