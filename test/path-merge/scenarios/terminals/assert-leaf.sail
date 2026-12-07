// --- TOML
// excluded_inputs = [[0]]
// title = "失败断言删除当前路径"
// intent = "x=0 在写回前判死，三种模式下都只有 x=1 进入公共后继并写回 1。"
// inputs = { path_x = 1 }
// assertion_inputs = []
// must_merge = "所有到达正常后继的输入共用一条完成路径；本例的正常域只有 x=1。"
// must_not_merge = "断言排除的输入不进入任何终态。"
// join_probes = [
//   { probe = "write_result_value", off = [[[1]]], merged = [[[1]]] },
// ]
// expected_outcomes = [
//   { input = [1], values = { out_value = "#b1" }, accesses = [], initialized = { out_value = true } },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(1)

function write_result_value(value : bits(1)) -> unit = { out_value = value }

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then assert(false); // @fork choose-x-b0
  write_result_value(x);
  out_value == 0b1
}
