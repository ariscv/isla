// --- TOML
// assertion_failures = [[0]]
// title = "失败断言是独立错误出口"
// intent = "x=0 在写回前断言失败，只有 x=1 正常写回 1，所以三种模式均只进入一次公共后继。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// assertion_inputs = [[0]]
// must_merge = "所有到达正常后继的输入共用一条完成路径；本例的正常域只有 x=1。"
// must_not_merge = "x=0 的失败断言保留为独立错误终态，正常路径数只计 x=1。"
// tail_function = "write_result_value"
// tail_function_calls = { off = 1, merged = 1 }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then assert(false);
  write_result_value(x);
  out_value == 0b1
}
