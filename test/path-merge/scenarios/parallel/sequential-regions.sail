// --- TOML
// title = "连续两个并行合并区域的条件依赖衔接"
// intent = "第一个并行区域合并出符号结果 v1，第二个并行区域的分叉条件直接依赖 v1 与 b，验证连续两次并行导入的符号重映射与事务清理。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// must_merge = "两个串行区域各自合并，最终 1 条路径。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#x05" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#x07" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x0b" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x0b" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_mid", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
//   { probe = "probe_end", off = [[[0, 0]], [[0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_mid(v : bits(8)) -> unit = ()
function probe_end(v : bits(8)) -> unit = { out_r = v }

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  let v1 : bits(8) = if a == 0b0 then 0x04 else 0x08; // @fork choose-v1-a
  probe_mid(v1); // @join resume-probe-mid-v1
  let v2 : bits(8) = if (v1 == 0x04) & (b == 0b0) then v1 + 0x01 else v1 + 0x03; // @fork choose-v2-v1 @fork choose-v2-v1-2 @join resume-v2-v1
  probe_end(v2); // @join resume-probe-end-v2
  unsigned(out_r) >= 5
}
