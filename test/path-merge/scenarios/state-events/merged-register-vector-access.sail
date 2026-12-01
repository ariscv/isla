// --- TOML
// title = "汇合后交叉读写符号下标选择的寄存器"
// intent = "两次写入覆盖同址与异址。逐输入核对写入槽、读取时的槽值，以及四个寄存器终值。"
// inputs = { path_x = 1, path_y = 1 }
// registers = ["R0", "R1", "R2", "R3"]
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// ordered_primitives = ["read_register_from_vector", "write_register_from_vector"]
// join_probes = [{ probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] }]
// [[expected_outcomes]]
// input = [0, 0]
// values = { out_value = "#xbe", R0 = "#xbe", R1 = "#x44", R2 = "#x55", R3 = "#x66" }
// accesses = [
//   { register = "R1", operation = "write", data = "#x44" },
//   { register = "R2", operation = "write", data = "#x55" },
//   { register = "R3", operation = "write", data = "#x66" },
//   { register = "R0", operation = "write", data = "#x31" },
//   { primitive = "read_register_from_vector", args = ["#b00", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b00", "#x3e", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x55", "#x66"]] },
//   { register = "R0", operation = "write", data = "#x3e" },
//   { primitive = "read_register_from_vector", args = ["#b00", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x3e", "#x44", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b00", "#xbe", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x3e", "#x44", "#x55", "#x66"]] },
//   { register = "R0", operation = "write", data = "#xbe" },
//   { primitive = "read_register_from_vector", args = ["#b00", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#xbe", "#x44", "#x55", "#x66"]] },
// ]
// [[expected_outcomes]]
// input = [0, 1]
// values = { out_value = "#x4b", R0 = "#x31", R1 = "#xcb", R2 = "#x4b", R3 = "#x66" }
// accesses = [
//   { register = "R1", operation = "write", data = "#x44" },
//   { register = "R2", operation = "write", data = "#x55" },
//   { register = "R3", operation = "write", data = "#x66" },
//   { register = "R0", operation = "write", data = "#x31" },
//   { primitive = "read_register_from_vector", args = ["#b01", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b10", "#x4b", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x55", "#x66"]] },
//   { register = "R2", operation = "write", data = "#x4b" },
//   { primitive = "read_register_from_vector", args = ["#b10", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x4b", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b01", "#xcb", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#x44", "#x4b", "#x66"]] },
//   { register = "R1", operation = "write", data = "#xcb" },
//   { primitive = "read_register_from_vector", args = ["#b10", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x31", "#xcb", "#x4b", "#x66"]] },
// ]
// [[expected_outcomes]]
// input = [1, 0]
// values = { out_value = "#x5a", R0 = "#x72", R1 = "#x5a", R2 = "#xda", R3 = "#x66" }
// accesses = [
//   { register = "R1", operation = "write", data = "#x44" },
//   { register = "R2", operation = "write", data = "#x55" },
//   { register = "R3", operation = "write", data = "#x66" },
//   { register = "R0", operation = "write", data = "#x72" },
//   { primitive = "read_register_from_vector", args = ["#b10", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b01", "#x5a", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x66"]] },
//   { register = "R1", operation = "write", data = "#x5a" },
//   { primitive = "read_register_from_vector", args = ["#b01", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x5a", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b10", "#xda", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x5a", "#x55", "#x66"]] },
//   { register = "R2", operation = "write", data = "#xda" },
//   { primitive = "read_register_from_vector", args = ["#b01", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x5a", "#xda", "#x66"]] },
// ]
// [[expected_outcomes]]
// input = [1, 1]
// values = { out_value = "#xe9", R0 = "#x72", R1 = "#x44", R2 = "#x55", R3 = "#xe9" }
// accesses = [
//   { register = "R1", operation = "write", data = "#x44" },
//   { register = "R2", operation = "write", data = "#x55" },
//   { register = "R3", operation = "write", data = "#x66" },
//   { register = "R0", operation = "write", data = "#x72" },
//   { primitive = "read_register_from_vector", args = ["#b11", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x66"]] },
//   { primitive = "write_register_from_vector", args = ["#b11", "#x69", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x66"]] },
//   { register = "R3", operation = "write", data = "#x69" },
//   { primitive = "read_register_from_vector", args = ["#b11", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x69"]] },
//   { primitive = "write_register_from_vector", args = ["#b11", "#xe9", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#x69"]] },
//   { register = "R3", operation = "write", data = "#xe9" },
//   { primitive = "read_register_from_vector", args = ["#b11", [{ ref = "R0" }, { ref = "R1" }, { ref = "R2" }, { ref = "R3" }], ["#x72", "#x44", "#x55", "#xe9"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)
register R0 : bits(8)
register R1 : bits(8)
register R2 : bits(8)
register R3 : bits(8)

let refs : vector(4, dec, register(bits(8))) = [ref R3, ref R2, ref R1, ref R0]
val get_slot = monadic "read_register_from_vector" : (bits(2), vector(4, dec, register(bits(8)))) -> bits(8)
val set_slot = monadic "write_register_from_vector" : (bits(2), bits(8), vector(4, dec, register(bits(8)))) -> unit

function finish(a : bits(2), b : bits(2)) -> bool = {
  let original = get_slot(a, refs);
  set_slot(b, xor_vec(original, 0x0f), refs);
  set_slot(a, xor_vec(get_slot(b, refs), 0x80), refs);
  out_value = get_slot(b, refs);
  true
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R1 = 0x44;
  R2 = 0x55;
  R3 = 0x66;
  if x == 0b0 then { R0 = 0x31 } else { R0 = 0x72 };
  finish(x @ y, y @ x)
}
