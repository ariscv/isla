// --- TOML
// title = "分支内推进外部周期"
// intent = "只有 x=1 调用周期原语，尾段观测周期是否从 0 增为 1。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 2 }
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", function = "prop", pc = 11, handling = "rejected", count = 1 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1], values = { out_value = "#x01" }, accesses = [] },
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
  if x == 0b0 then () else tick(());
  finish(if ticks(()) == 0 then 0x00 else 0x01)
}
