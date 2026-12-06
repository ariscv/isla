// --- TOML
// title = "深层三层嵌套在受限线程数下零死锁"
// intent = "3 层嵌套产生 8 条子臂，在 -T 1 和 -T 2（线程数小于并发度）下强制触发本地回收与协作推进，验证零死锁且结果完全一致。"
// inputs = { in_bits = 3 }
// observe = "out_r"
// must_merge = "三层嵌套在 -T 1/-T 2/-T 4 下均合并为 1 条路径且结果相同。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_r = "#x00" }, accesses = [] },
//   { input = [1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [2], values = { out_r = "#x02" }, accesses = [] },
//   { input = [3], values = { out_r = "#x03" }, accesses = [] },
//   { input = [4], values = { out_r = "#x04" }, accesses = [] },
//   { input = [5], values = { out_r = "#x05" }, accesses = [] },
//   { input = [6], values = { out_r = "#x06" }, accesses = [] },
//   { input = [7], values = { out_r = "#x07" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_done", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_bits : bits(3)
register out_r : bits(8)

function probe_done(v : bits(8)) -> unit = { out_r = v }

function prop(x : bits(3)) -> bool = {
  in_bits = x;
  let v : bits(8) = if x[2] == bitzero then { // @fork choose-v-x
    if x[1] == bitzero then { // @fork choose-x
      if x[0] == bitzero then 0x00 else 0x01 // @fork choose-x-x00
    } else {
      if x[0] == bitzero then 0x02 else 0x03 // @fork choose-x-x02
    }
  } else {
    if x[1] == bitzero then { // @fork choose-x-2
      if x[0] == bitzero then 0x04 else 0x05 // @fork choose-x-x04
    } else {
      if x[0] == bitzero then 0x06 else 0x07 // @fork choose-x-x06
    }
  };
  probe_done(v); // @join resume-probe-done-v
  out_r == sail_zero_extend(x, 8)
}
