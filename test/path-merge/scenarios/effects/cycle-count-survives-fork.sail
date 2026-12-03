// --- TOML
// title = "普通分叉保留入口周期数"
// intent = "分叉前推进一次周期；两条恢复后的分支都应读到周期数 1。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x11" }, accesses = [{ primitive = "cycle_count", args = [] }] },
//   { input = [1], values = { out_value = "#x21" }, accesses = [{ primitive = "cycle_count", args = [] }] },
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
  tick(());
  let prefix : bits(8) = if x == 0b0 then 0x10 else 0x20; // @fork choose-prefix-x
  finish(prefix | get_slice_int(8, ticks(()), 0)) // @join resume-finish-prefix
}
