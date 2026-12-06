// --- TOML
// title = "并行区域内一臂提前 return 逃逸"
// intent = "模拟对齐检查失败提前返回 vs 正常路径继续执行；验证逃逸臂不阻断兄弟臂，且汇合与逃逸终态与串行一致。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// must_merge = "正常到达汇合点的两子臂合并，提前 return 的逃逸臂独立结束。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#xff" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x10" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x20" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_normal_tail", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_normal_tail(v : bits(8)) -> unit = { out_r = v }

function helper(a : bits(1), b : bits(1)) -> bits(8) = {
  if a == 0b0 then { // @fork choose-a-b0
    out_r = 0xff;
    return 0xff
  };
  let v : bits(8) = if b == 0b0 then 0x10 else 0x20; // @fork choose-v-b
  probe_normal_tail(v); // @join resume-probe-normal-tail-v
  v
}

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  let r = helper(a, b);
  r == out_r
}
