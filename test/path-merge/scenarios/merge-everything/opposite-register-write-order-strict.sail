// --- TOML
// title = "交换独立寄存器写序（严格顺序）"
// intent = "严格顺序下保留两臂的寄存器写入先后，按各输入检查实际顺序。"
// inputs = { path_x = 1, path_a = 1, path_b = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// registers = ["R", "S"]
// ordered_events = true
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#b00", R = "#b0", S = "#b0" }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b0" }] },
//   { input = [0, 0, 1], values = { out_value = "#b01", R = "#b0", S = "#b1" }, accesses = [{ register = "R", operation = "write", data = "#b0" }, { register = "S", operation = "write", data = "#b1" }] },
//   { input = [0, 1, 0], values = { out_value = "#b10", R = "#b1", S = "#b0" }, accesses = [{ register = "R", operation = "write", data = "#b1" }, { register = "S", operation = "write", data = "#b0" }] },
//   { input = [0, 1, 1], values = { out_value = "#b11", R = "#b1", S = "#b1" }, accesses = [{ register = "R", operation = "write", data = "#b1" }, { register = "S", operation = "write", data = "#b1" }] },
//   { input = [1, 0, 0], values = { out_value = "#b00", R = "#b0", S = "#b0" }, accesses = [{ register = "S", operation = "write", data = "#b0" }, { register = "R", operation = "write", data = "#b0" }] },
//   { input = [1, 0, 1], values = { out_value = "#b01", R = "#b0", S = "#b1" }, accesses = [{ register = "S", operation = "write", data = "#b1" }, { register = "R", operation = "write", data = "#b0" }] },
//   { input = [1, 1, 0], values = { out_value = "#b10", R = "#b1", S = "#b0" }, accesses = [{ register = "S", operation = "write", data = "#b0" }, { register = "R", operation = "write", data = "#b1" }] },
//   { input = [1, 1, 1], values = { out_value = "#b11", R = "#b1", S = "#b1" }, accesses = [{ register = "S", operation = "write", data = "#b1" }, { register = "R", operation = "write", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]], merged = [[[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]], [[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]] },
// ]
// must_not_merge = "显式启用 ordered_events，两个输入的同组寄存器写入次序不同。"
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_a : bits(1)
register path_b : bits(1)
register out_value : bits(2)
register R : bits(1)
register S : bits(1)

function finish(value : bits(2)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1), a : bits(1), b : bits(1)) -> bool = {
  path_x = x;
  path_a = a;
  path_b = b;
  if x == 0b0 then { R = a; S = b } else { S = b; R = a };
  finish(R @ S)
}
