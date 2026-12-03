// --- TOML
// title = "以符号位宽切片有符号整数"
// intent = "将 -39 算术右移两位，按输入取 4 或 8 位，再零扩展至 8 位。"
// inputs = { path_wide = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00000110" }, accesses = [] },
//   { input = [1], values = { out_value = "#b11110110" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_slice_input", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "probe_slice_result", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// must_merge = "切片及后续零扩展均沿同一续接处理两种宽度。"
// ---
default Order dec
$include <prelude.sail>

register path_wide : bits(1)
register out_value : bits(8)

function probe_slice_input() -> unit = ()
function probe_slice_result() -> unit = ()

function prop(wide : bits(1)) -> bool = {
  path_wide = wide;
  let 'w = if wide == 0b0 then 4 else 8; // @fork choose-w-wide @join resume-w-wide
  probe_slice_input();
  out_value = sail_zero_extend(get_slice_int(w, -39, 2), 8); // @fork choose-out-value-sail-zero-extend @join resume-out-value-sail-zero-extend
  probe_slice_result();
  out_value == sail_shiftright(0xf606, 8 * unsigned(wide))[7 .. 0]
}
