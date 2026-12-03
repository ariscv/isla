// --- TOML
// title = "层号乘加得到同宽切片"
// intent = "两端点之差恒为 3，四个层号共用一次四位切片。从最低半字节起依次读到 D、C、B、A。"
// inputs = { path_level = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "高低端点共用一个层号，四个结果位宽相同。"
// loop_entries = [{ function = "slice_level", arg = 0, values = [0xabcd] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xd" }, accesses = [] },
//   { input = [1], values = { out_value = "#xc" }, accesses = [] },
//   { input = [2], values = { out_value = "#xb" }, accesses = [] },
//   { input = [3], values = { out_value = "#xa" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_level", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "check_nibble", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping levels : bits(2) <-> {0, 1, 2, 3} = {
  0b00 <-> 0, 0b01 <-> 1, 0b10 <-> 2, 0b11 <-> 3,
}
register path_level : bits(2)
register out_value : bits(4)
function slice_level(vpn : bits(16), level : range(0, 3)) -> bits(4) =
  vpn[(level + 1) * 4 - 1 .. level * 4] // @fork choose-vpn-level @fork choose-vpn-level-2 @join resume-vpn-level @join resume-vpn-level-2

function check_nibble(vpn : bits(16), x : bits(2)) -> bool = {
  let shifted = sail_shiftright(vpn, unsigned(x) * 4);
  out_value == shifted[3 .. 0]
}

function prop(x : bits(2)) -> bool = {
  path_level = x;
  let 'level = levels(x); // @fork choose-level-levels @join resume-level-levels
  let vpn = 0xabcd;
  out_value = slice_level(vpn, level);
  check_nibble(vpn, x)
}
