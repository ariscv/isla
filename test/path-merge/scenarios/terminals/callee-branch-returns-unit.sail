// --- TOML
// title = "调用后的异常检查的合并对照"
// intent = "让 maybe 的抛出臂返回 unit。x=1 现在正常写回 0xB2，两个输入共享 finish。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "ExceptionCheck", count = 0 }, { reason = "Arbitrary", count = 0 }]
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

union exception = { E : bits(8) }

function maybe(x : bits(1)) -> unit =
  if x == 0b1 then () // @fork choose-x-b1

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  maybe(x);
  finish(if x == 0b0 then 0xA1 else 0xB2) // @fork choose-finish-x @join resume-finish-x
}
