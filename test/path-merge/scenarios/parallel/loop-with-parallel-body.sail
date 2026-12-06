// --- TOML
// title = "常量循环体内嵌套可合并分支与逐轮汇合"
// intent = "验证外层回边不阻断循环体内无回边区域的并行派发，轮内探针精确两次全域合并调用，循环后收敛为单路径。"
// inputs = { in_mask = 2 }
// observe = "out_sum"
// must_merge = "循环体内每轮分支合并，整体收敛为单路径。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_sum = "#x00" }, accesses = [] },
//   { input = [1], values = { out_sum = "#x01" }, accesses = [] },
//   { input = [2], values = { out_sum = "#x02" }, accesses = [] },
//   { input = [3], values = { out_sum = "#x03" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "round_join", off = [[[0], [2]], [[1], [3]], [[0]], [[1]], [[2]], [[3]]], merged = [["*"], ["*"]] },
//   { probe = "probe_after_loop", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_mask : bits(2)
register out_sum : bits(8)

function round_join(v : bits(8)) -> unit = ()
function probe_after_loop(v : bits(8)) -> unit = { out_sum = v }

function prop(m : bits(2)) -> bool = {
  in_mask = m;
  var acc : bits(8) = 0x00;
  foreach (i from 0 to 1) {
    let delta : bits(8) = if m[i] == bitone then (if i == 0 then 0x01 else 0x02) else 0x00; // @fork choose-delta-m
    acc = acc + delta; // @join resume-acc-acc
    round_join(acc)
  };
  probe_after_loop(acc);
  out_sum == sail_zero_extend(m, 8)
}
