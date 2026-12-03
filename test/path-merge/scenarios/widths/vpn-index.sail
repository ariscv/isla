// --- TOML
// title = "按模式选择 VPN 每级位数后切片"
// intent = "模式 0 取 VPN 的 [19..10]，其余取 [17..9]。按 10、9 两个宽度取值，扩至十位后共用一次结果核对。"
// inputs = { path_mode = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "每级位数是带守卫的 9／10，取下标的切片只执行一次（不必按位数拆两组），扩展到 10 位后共用一条路径。"
// loop_entries = [{ function = "slice_vpn", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b1010101111" }, accesses = [] },
//   { input = [1], values = { out_value = "#b0101011110" }, accesses = [] },
//   { input = [2], values = { out_value = "#b0101011110" }, accesses = [] },
//   { input = [3], values = { out_value = "#b0101011110" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_vpn", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "check_result", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping mode_width : bits(2) <-> {32, 39, 48, 57} = {
  0b00 <-> 32, 0b01 <-> 39, 0b10 <-> 48, 0b11 <-> 57,
}
register path_mode : bits(2)
register out_value : bits(10)
val slice_vpn : forall 'n, 'n in {9, 10}. (int('n), bits(32)) -> bits('n)
function slice_vpn(n, vpn) = vpn[2 * n - 1 .. n] // @fork choose-slice-vpn-n @fork choose-slice-vpn-n-2 @fork choose-slice-vpn-n-3 @fork choose-slice-vpn-n-4 @join resume-slice-vpn-n @join resume-slice-vpn-n-2 @join resume-slice-vpn-n-3 @join resume-slice-vpn-n-4

function check_result(m : bits(2)) -> bool = {
  let table = sail_shiftright(0x015e015e015e02af, 16 * unsigned(m));
  out_value == table[9 .. 0]
}

function prop(m : bits(2)) -> bool = {
  path_mode = m;
  let w = mode_width(m);
  let 'n = if w == 32 then 10 else 9; // @fork choose-n-w @fork choose-n-w-2 @fork choose-n-w-3 @join resume-n-w @join resume-n-w-2 @join resume-n-w-3
  let vpn = 0x000abc00;
  out_value = sail_zero_extend(slice_vpn(n, vpn), 10);
  check_result(m)
}
