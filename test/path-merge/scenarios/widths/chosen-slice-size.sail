// --- TOML
// title = "独立选择层号与每级位数"
// intent = "高位选择每层 4 位或 5 位，低两位只决定偏移。每种宽度各取一次，扩展成五位后共用一次结果核对。"
// inputs = { path_mode = 3 }
// expect_paths_unmerged = 8
// expect_paths_merged = 1
// must_merge = "切片宽度 4／5 带守卫，切片只执行一次（不按 size 或 8 个模式拆），扩展后共用一条路径。"
// loop_entries = [{ function = "slice_level", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b01110" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01101" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01100" }, accesses = [] },
//   { input = [3], values = { out_value = "#b01011" }, accesses = [] },
//   { input = [4], values = { out_value = "#b11110" }, accesses = [] },
//   { input = [5], values = { out_value = "#b00110" }, accesses = [] },
//   { input = [6], values = { out_value = "#b01111" }, accesses = [] },
//   { input = [7], values = { out_value = "#b10101" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_level", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
//   { probe = "check_index", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping levels : bits(2) <-> {0, 1, 2, 3} = {
  0b00 <-> 0, 0b01 <-> 1, 0b10 <-> 2, 0b11 <-> 3,
}
register path_mode : bits(3)
register out_value : bits(5)
val slice_level : forall 's, 's in {4, 5}. (int('s), range(0, 3), bits(20)) -> bits('s)
function slice_level(size, level, vpn) = vpn[(level + 1) * size - 1 .. level * size] // @fork choose-slice-level-size @fork choose-slice-level-size-2 @fork choose-slice-level-size-3 @fork choose-slice-level-size-4 @fork choose-slice-level-size-5 @fork choose-slice-level-size-6 @join resume-slice-level-size @join resume-slice-level-size-2 @join resume-slice-level-size-3 @join resume-slice-level-size-4 @join resume-slice-level-size-5 @join resume-slice-level-size-6

function check_index(vpn : bits(20), m : bits(3)) -> bool = {
  let r4 = sail_shiftright(vpn, unsigned(m[1 .. 0]) * 4);
  let r5 = sail_shiftright(vpn, unsigned(m[1 .. 0]) * 5);
  let expected = if m[2 .. 2] == 0b0 then 0b0 @ r4[3 .. 0] else r5[4 .. 0]; // @fork choose-expected-m
  out_value == expected // @join resume-out-value-expected
}

function prop(m : bits(3)) -> bool = {
  path_mode = m;
  let 'level = levels(m[1 .. 0]); // @fork choose-level-levels @join resume-level-levels
  let 'size = if m[2 .. 2] == 0b0 then 4 else 5; // @fork choose-size-m @join resume-size-m
  let vpn = 0xabcde;
  out_value = sail_zero_extend(slice_level(size, level, vpn), 5);
  check_index(vpn, m)
}
