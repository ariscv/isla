// --- TOML
// title = "内层汇合后格式化符号位的合并对照"
// intent = "用常量零代替格式化原语的符号实参。所有逐输入结果与原场景相同，长跑配置也只进入一次 finish。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x11" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x22" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x33" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x33" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0]], [[0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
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
  let value = if x == 0b0 then { // @fork choose-value-x
    let r = if y == 0b0 then 0x11 else 0x22; // @fork choose-r-y
    let text = bits_str(0b0); // @join resume-text-bits-str
    if text == bits_str(0b0) then r else 0xFF
  } else 0x33;
  finish(value) // @join resume-finish-value
}
