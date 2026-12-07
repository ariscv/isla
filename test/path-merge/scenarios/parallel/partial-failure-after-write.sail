// --- TOML
// title = "并行区域一臂写入后用断言缩小输入域"
// intent = "a=1 的臂先写 out_r=0xa1，再用 assert(b==0) 保留 (1,0)。其余正常输入共用尾部并写 0x55。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// excluded_inputs = [[1, 1]]
// must_merge = "三组正常输入合并至尾部。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#x55" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#x55" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x55" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_tail", off = [[[0, 0], [0, 1]], [[1, 0]]], merged = [[[0, 0], [0, 1], [1, 0]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_tail() -> unit = { out_r = 0x55 }

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  out_r = 0x00;
  if a == 0b1 then { // @fork choose-a-b1
    out_r = 0xa1;
    assert(b == 0b0, "partial-arm-failure")
  };
  probe_tail(); // @join resume-probe-tail
  true
}
