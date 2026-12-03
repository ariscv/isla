// --- TOML
// title = "分支内推进外部周期的合并对照"
// intent = "分支的周期原语换成纯操作，周期保持为 0。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "StateEffect", count = 0 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [] },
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

val tick = {c: "cycle_count"} : unit -> unit
val ticks = {c: "get_cycle_count"} : unit -> int

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then () else (); // @fork choose-x-b0
  finish(if ticks(()) == 0 then 0x00 else 0x01) // @join resume-finish-ticks
}
