// --- TOML
// id = "I8-sequential-top-level-product"
// group = "I"
// title = "两个顺序区域汇合时复用相同的 s2 取值"
// intent = "对照 I3 的共同外层。第一个区域产生两种 s1，第二个区域按 b 选择保持或翻转 s1。末尾按四组逐输入检查 out_value。"
// inputs = { path_a = 1, path_b = 1 }
// merge_concrete_values = false
// expect_paths_unmerged = 4
// expect_paths_merged = 2
// reverse_region_ready = true
// status = "xfail"
// reason = "第二个分支汇合后、比较 s2 前的续点，s1 已死而 s2 仍活跃，应按 a=b 与 a≠b 交付两组。当前第一个区域已将 s1 两组发布成普通任务，第二个区域无法跨任务汇合，最终导出 4 叶。形状记录这一发布策略的要求。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, writes = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, writes = [] },
//   { input = [1, 0], values = { out_value = "#b11" }, writes = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_b : bits(1)
register out_value : bits(2)

function prop(a : bits(1), b : bits(1)) -> bool = {
  path_a = a;
  path_b = b;
  var s1 : string = "init";
  var s2 : string = "init";
  if a == 0b0 then { s1 = "p" } else { s1 = "q" };
  if b == 0b0 then { s2 = s1 } else { s2 = if s1 == "p" then "q" else "p" };
  // 续点在比较 s2 之前，此时 s1 已死，s2 仍活跃。
  out_value = a @ (if s2 == "p" then 0b0 else 0b1);
  let expected : bits(2) = a @ xor_vec(a, b);
  out_value == expected
}
