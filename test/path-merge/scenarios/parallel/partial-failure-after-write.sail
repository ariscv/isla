// --- TOML
// title = "并行区域一臂写入寄存器后触发断言部分失败"
// intent = "a==1 写 out_r=0xa1 后执行 assert(b==0)；验证 (1,1) 恰有一个断言失败叶保留 0xa1，其余三组正常合并写 0x55。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// assertion_failures = [[1, 1]]
// must_merge = "非失败路径合并至尾部，断言失败叶独立保留写入后态。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#x55" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#x55" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x55" }, accesses = [] },
//   { input = [1, 1], terminal = "assertion_failure", values = { out_r = "#xa1" }, accesses = [] },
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
    assert(b == 0b0, "partial-arm-failure") // @fork choose-b-b0 @leaf finish-b-b0
  };
  probe_tail(); // @join resume-probe-tail
  true
}
