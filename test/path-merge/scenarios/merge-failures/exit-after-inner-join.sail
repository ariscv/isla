// --- TOML
// title = "汇合内层分支后退出"
// intent = "x=1 臂由 y 决定退出前的寄存器值，x=0 进入公共尾段。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// expect_rejections = [{ reason = "Exit", function = "prop", pc = 31, handling = "partial_commit_prefix", count = 1 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [], terminal = "exit" },
//   { input = [1, 1], values = { out_value = "#xc3" }, accesses = [], terminal = "exit" },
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
  out_value = 0x00;
  let value = if x == 0b0 then 0xA1 else {
    let selected = if y == 0b0 then 0xB2 else 0xC3;
    out_value = selected;
    exit()
  };
  finish(value)
}
