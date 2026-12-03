// --- TOML
// title = "调用方捕获臂内异常"
// intent = "x=1 的 Stop 被捕获并给出 1，x=0 正常给出 0。try/catch 的两个出口在写回前汇合。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "异常被捕获后有共同的正常后继。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "write_result_value", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union exception = { Stop : unit }
function maybe(x : bits(1)) -> bits(1) = if x == 0b1 then throw(Stop()) else 0b0 // @fork choose-maybe-x @throw raise-maybe-x

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let result_value : bits(1) = try { maybe(x) } catch { Stop() => 0b1 }; // @join resume-result-value-try
  write_result_value(result_value);
  out_value == x
}
