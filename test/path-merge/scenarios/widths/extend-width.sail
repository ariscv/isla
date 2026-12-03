// --- TOML
// title = "按映射位宽切片并比较两种扩展"
// intent = "地址仅第 47 位为 1。四种宽度分别切片，零扩展仅在 48、57 位匹配，符号扩展仅在 57 位匹配。两项扩展结果共用一次后续比较。"
// inputs = { path_mode = 2 }
// registers = ["zero_match"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "切片按带守卫的位宽只执行一次（不必按四个位宽拆开），扩展后两个比较都产生固定位宽的结果。"
// status = "ready"
// loop_entries = [{ function = "slice_address", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "false", zero_match = "false" }, accesses = [] },
//   { input = [1], values = { out_value = "false", zero_match = "false" }, accesses = [] },
//   { input = [2], values = { out_value = "false", zero_match = "true" }, accesses = [] },
//   { input = [3], values = { out_value = "true", zero_match = "true" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_address", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "compare_extensions", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping mode_width : bits(2) <-> {32, 39, 48, 57} = {
  0b00 <-> 32, 0b01 <-> 39, 0b10 <-> 48, 0b11 <-> 57,
}
register path_mode : bits(2)
register zero_match : bool
register out_value : bool
val slice_address : forall 'w, 'w in {32, 39, 48, 57}. (int('w), bits(64)) -> bits('w)
function slice_address(w, addr) = addr[w - 1 .. 0] // @fork choose-slice-address-w @fork choose-slice-address-w-2 @join resume-slice-address-w @join resume-slice-address-w-2

function compare_extensions(z : bits(64), s : bits(64), addr : bits(64)) -> (bool, bool) =
  (z == addr, s == addr)

function prop(m : bits(2)) -> bool = {
  path_mode = m;
  let 'w = mode_width(m); // @fork choose-w-mode-width @join resume-w-mode-width
  let addr = 0x0000800000000000;
  let low = slice_address(w, addr);
  let z : bits(64) = sail_zero_extend(low, 64);
  let s : bits(64) = sail_sign_extend(low, 64);
  let (z_match, s_match) = compare_extensions(z, s, addr);
  zero_match = z_match;
  out_value = s_match;
  (zero_match == (m[1 .. 1] == 0b1)) & (out_value == (m == 0b11))
}
