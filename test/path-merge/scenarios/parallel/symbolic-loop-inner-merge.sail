// --- TOML
// title = "符号边界循环体内部嵌套可合并分支"
// intent = "foreach 上界由符号输入 n 决定，循环体内包含独立可合并 if/else，验证符号循环组织者与体内并行臂合并的协同正确性。"
// inputs = { in_n = 2, in_b = 1 }
// observe = "out_sum"
// must_merge = "体内分支在各轮次内合并，各输入终值在 -T 1 与 -T 4 下完全一致。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_sum = "#x01" }, accesses = [] },
//   { input = [0, 1], values = { out_sum = "#x02" }, accesses = [] },
//   { input = [1, 0], values = { out_sum = "#x02" }, accesses = [] },
//   { input = [1, 1], values = { out_sum = "#x04" }, accesses = [] },
//   { input = [2, 0], values = { out_sum = "#x03" }, accesses = [] },
//   { input = [2, 1], values = { out_sum = "#x06" }, accesses = [] },
//   { input = [3, 0], values = { out_sum = "#x04" }, accesses = [] },
//   { input = [3, 1], values = { out_sum = "#x08" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_after_loop", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]], [[2, 0]], [[2, 1]], [[3, 0]], [[3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_n : bits(2)
register in_b : bits(1)
register out_sum : bits(8)

function probe_after_loop(v : bits(8)) -> unit = { out_sum = v }

function prop(n : bits(2), b : bits(1)) -> bool = {
  in_n = n;
  in_b = b;
  var acc : bits(8) = 0x00;
  let limit = unsigned(n);
  foreach (i from 0 to limit) { // @fork choose-foreach-i @join resume-foreach-i
    let step : bits(8) = if b == 0b0 then 0x01 else 0x02; // @fork choose-step-b
    acc = acc + step // @join resume-acc-acc
  };
  probe_after_loop(acc);
  true
}
