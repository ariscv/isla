// --- TOML
// title = "基础单菱形并行合并"
// intent = "验证两臂进入全局调度并行执行后在共同后继合并为单路径，-T 1 与 -T 4 语义和形状完全一致。"
// inputs = { in_x = 1 }
// observe = "out_r"
// must_merge = "两臂并行执行后必须在共同后继合并为一条路径。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_r = "#x0000000000000011" }, accesses = [] },
//   { input = [1], values = { out_r = "#x0000000000000022" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_arm_a", off = [[[0]]], merged = [[[0]]] },
//   { probe = "probe_arm_b", off = [[[1]]], merged = [[[1]]] },
//   { probe = "probe_after_join", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_x : bits(1)
register out_r : bits(64)

function probe_arm_a() -> unit = ()
function probe_arm_b() -> unit = ()
function probe_after_join(v : bits(64)) -> unit = { out_r = v }

function prop(x : bits(1)) -> bool = {
  in_x = x;
  let v : bits(64) = if x == 0b0 then { // @fork choose-v-x
    probe_arm_a();
    0x0000000000000010
  } else {
    probe_arm_b();
    0x0000000000000021
  }; // @fork parallel-diamond
  probe_after_join(v + 1); // @join parallel-diamond
  true
}
