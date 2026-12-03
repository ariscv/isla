// --- TOML
// title = "同一个宽度同时用于切片和整数比较"
// intent = "四个切片的符号位依次为 1、0、1、0，宽度至少 48 的是后两种。扩展后的符号位投影只执行一次。"
// inputs = { path_mode = 2 }
// registers = ["wide"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "两个消费者共享一个模式，切片按带守卫的位宽只执行一次，四个互斥输入共用一条路径。"
// status = "ready"
// loop_entries = [{ function = "slice_address", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b1", wide = "false" }, accesses = [] },
//   { input = [1], values = { out_value = "#b0", wide = "false" }, accesses = [] },
//   { input = [2], values = { out_value = "#b1", wide = "true" }, accesses = [] },
//   { input = [3], values = { out_value = "#b0", wide = "true" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "slice_address", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
//   { probe = "sign_bit", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
mapping mode_width : bits(2) <-> {32, 39, 48, 57} = {
  0b00 <-> 32, 0b01 <-> 39, 0b10 <-> 48, 0b11 <-> 57,
}
register path_mode : bits(2)
register wide : bool
register out_value : bits(1)
val slice_address : forall 'w, 'w in {32, 39, 48, 57}. (int('w), bits(64)) -> bits('w)
function slice_address(w, addr) = addr[w - 1 .. 0] // @fork choose-slice-address-w @fork choose-slice-address-w-2 @join resume-slice-address-w @join resume-slice-address-w-2

function sign_bit(s : bits(64)) -> bits(1) =
  s[63 .. 63]

function prop(m : bits(2)) -> bool = {
  path_mode = m;
  let 'w = mode_width(m); // @fork choose-w-mode-width @join resume-w-mode-width
  let addr = 0x0000800080000000;
  let s : bits(64) = sail_sign_extend(slice_address(w, addr), 64);
  out_value = sign_bit(s);
  wide = w >= 48; // @fork choose-wide-w @join resume-wide-w
  (out_value == not_vec(m[0 .. 0])) & (wide == (m[1 .. 1] == 0b1))
}
