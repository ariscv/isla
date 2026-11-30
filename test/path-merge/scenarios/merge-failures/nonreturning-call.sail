// --- TOML
// title = "分支调用无正常返回的函数"
// intent = "x=1 调用 halt 后退出，x=0 正常到达公共尾段。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "RegionEscaped", function = "prop", pc = 16, handling = "rejected", count = 1 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], terminal = "exit" },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function halt() -> unit = exit()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then halt();
  finish(if x == 0b0 then 0xA1 else 0xB2)
}
