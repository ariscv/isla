// --- TOML
// title = "直接返回 mapping 正向映射的整数"
// intent = "四个正向 mapping 项依次取 32、39、48、57。映射后共用六位切片及结果核对。"
// inputs = { path_mode = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "正向映射是全函数，四个整数可共用一个带守卫的返回槽。"
// status = "ready"
// loop_entries = [{ function = "slice_width", arg = 0, values = [6] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b100000" }, accesses = [] },
//   { input = [1], values = { out_value = "#b100111" }, accesses = [] },
//   { input = [2], values = { out_value = "#b110000" }, accesses = [] },
//   { input = [3], values = { out_value = "#b111001" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_width", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "check_result", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping mode_width : bits(2) <-> {32, 39, 48, 57} = {
  0b00 <-> 32, 0b01 <-> 39, 0b10 <-> 48, 0b11 <-> 57,
}
register path_mode : bits(2)
register out_value : bits(6)
function slice_width(count : int(6), w : {32, 39, 48, 57}) -> bits(6) =
  get_slice_int(count, w, 0) // @fork choose-get-slice-int-count @fork choose-get-slice-int-count-2 @join resume-get-slice-int-count @join resume-get-slice-int-count-2

function check_result(m : bits(2)) -> bool = {
  let table = sail_shiftright(0x39302720, 8 * unsigned(m));
  out_value == table[5 .. 0]
}

function prop(m : bits(2)) -> bool = {
  path_mode = m;
  let w = mode_width(m);
  out_value = slice_width(6, w); // @fork choose-out-value-slice-width @join resume-out-value-slice-width
  check_result(m)
}
