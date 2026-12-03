// --- TOML
// title = "实际到达打印效应的分支"
// intent = "x=1 执行 Sail 保留的宿主打印。该效应使区域拒绝，两个输入分别到达共同尾段，写回各自的值。"
// inputs = { path_x = 1 }
// path_merge = { partial_commit_prefix = false }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// expect_rejections = [{ reason = "StateEffect", subreason = "static_primitive", function = "prop", pc = 12, count = 1 }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10" }, accesses = [] },
//   { input = [1], values = { out_value = "#x20" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [[[0]], [[1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val emit_line = impure "print_endline" : string -> unit

register path_x : bits(1)
register out_value : bits(8)

function finish(v : bits(8)) -> bool = {
  out_value = v;
  true
}

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let value = if x == 0b0 then 0x10 else { // @fork choose-value-x
    emit_line("reach-io");
    0x20
  };
  finish(value)
}
