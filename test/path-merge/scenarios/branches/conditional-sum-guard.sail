// --- TOML
// title = "条件操作数与符号偏移组成区域守卫"
// intent = "按输入选择相加的操作数，以和的高位选择区域臂，两臂均可达并共享续接。"
// inputs = { path_mode = 1, path_offset = 1 }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_sum", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_mode : bits(1)
register path_offset : bits(1)
register out_value : bits(2)

function finish_sum(value : bits(2)) -> unit = { out_value = value }

function prop(mode : bits(1), offset : bits(1)) -> bool = {
  path_mode = mode;
  path_offset = offset;
  let base = if mode == 0b1 then 0b01 else 0b00; // @fork choose-base-mode
  let sum = base + (0b0 @ offset); // @join resume-sum-base
  let out = if sum[1 .. 1] == 0b1 then 0b10 else 0b01; // @fork choose-out-sum
  finish_sum(out); // @join resume-finish-sum-out
  true
}
