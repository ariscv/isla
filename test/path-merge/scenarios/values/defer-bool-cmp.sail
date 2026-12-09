// --- TOML
// title = "延后纯布尔比较与组合守卫汇合"
// intent = "符号位向量与具体值相等、无符号大小比较组成或守卫，在汇合点合并结果。"
// inputs = { path_x = 3 }
// must_merge = "两臂返回等宽位向量，汇合后单次进入续接。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3], values = { out_value = "#b01" }, accesses = [] },
//   { input = [4], values = { out_value = "#b10" }, accesses = [] },
//   { input = [5], values = { out_value = "#b10" }, accesses = [] },
//   { input = [6], values = { out_value = "#b10" }, accesses = [] },
//   { input = [7], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[0], [1], [2], [3]], [[4], [5], [6], [7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(2)

// c1 和 c2 均已求值，使用普通原语调用保留一个组合守卫。
val guard_or = pure {_: "or_bool"} : (bool, bool) -> bool

function finish_value(value : bits(2)) -> bits(2) = {
  out_value = value;
  value
}

function prop(x : bits(3)) -> bool = {
  path_x = x;
  let c2 : bool = unsigned(x) >= 4;
  let c1 : bool = x == 0b101;
  let guard = guard_or(c1, c2);
  let res : bits(2) = if guard then 0b10 else 0b01; // @fork choose-res-guard
  let _ = finish_value(res); // @join resume-finish-value-res
  let high = x[2 .. 2];
  out_value == (high @ not_vec(high))
}
