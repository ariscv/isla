// --- TOML
// title = "分支调用无正常返回的函数的合并对照"
// intent = "令 halt 正常返回 unit。两个输入到达同一个 finish。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "RegionEscaped", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#xb2" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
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

function halt() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then halt(); // @fork choose-x-b1
  finish(if x == 0b0 then 0xA1 else 0xB2) // @fork choose-finish-x @join resume-finish-x @join resume-finish-x-2
}
