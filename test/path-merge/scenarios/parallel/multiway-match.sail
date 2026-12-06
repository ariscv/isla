// --- TOML
// title = "四路 match 并行分叉与共同后继合并"
// intent = "模拟 4 种宽度/模式分发的 4 路 match，验证 4 臂在公共尾段合并为 1 条路径且跨线程完全等价。"
// inputs = { in_sel = 2 }
// observe = "out_r"
// must_merge = "4 路 match 在共同后继合并为 1 条路径。"
// status = "ready"
// expected_outcomes = [
//   { input = [0], values = { out_r = "#x11" }, accesses = [] },
//   { input = [1], values = { out_r = "#x22" }, accesses = [] },
//   { input = [2], values = { out_r = "#x44" }, accesses = [] },
//   { input = [3], values = { out_r = "#x88" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_finish", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_sel : bits(2)
register out_r : bits(8)

function probe_finish(v : bits(8)) -> unit = { out_r = v }

function prop(sel : bits(2)) -> bool = {
  in_sel = sel;
  let v : bits(8) = match sel { // @fork choose-v-sel @fork choose-v-sel-2 @fork choose-v-sel-3 @join resume-v-sel
    0b00 => 0x10,
    0b01 => 0x21,
    0b10 => 0x43,
    0b11 => 0x87,
  };
  probe_finish(v + 0x01);
  true
}
