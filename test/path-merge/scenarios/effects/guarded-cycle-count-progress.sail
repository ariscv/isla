// --- TOML
// title = "跨分支累加并读回完整周期数"
// intent = "分支前后各推进一次，只有 x=1 在臂内再推进两次。公共尾段读回累积的 2 或 4 个周期。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x02" }, accesses = [{ primitive = "cycle_count", args = [] }, { primitive = "cycle_count", args = [] }] },
//   { input = [1], values = { out_value = "#x04" }, accesses = [{ primitive = "cycle_count", args = [] }, { primitive = "cycle_count", args = [] }, { primitive = "cycle_count", args = [] }, { primitive = "cycle_count", args = [] }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

val tick = {c: "cycle_count"} : unit -> unit
val ticks = {c: "get_cycle_count"} : unit -> int

function prop(x : bits(1)) -> bool = {
  path_x = x;
  tick(());
  if x == 0b1 then { tick(()); tick(()) }; // @fork choose-x-b1
  tick(()); // @join resume-tick
  finish(get_slice_int(8, ticks(()), 0))
}
