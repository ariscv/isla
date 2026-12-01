// --- TOML
// title = "活跃寄存器引用汇合后写入"
// intent = "先合并所持的引用，再按守卫更新选中寄存器。R 与 S 的后态及实际写入对象都应正确。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 2, merged = 1 }
// expect_rejections = [{ reason = "IncompatibleState", count = 0 }, { reason = "StateEffect", subreason = "IndirectWriteDepth", count = 0 }]
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#x00" }, { register = "R", data = "#x00" }, { register = "S", data = "#x00" }] },
//   { input = [0, 1], values = { out_value = "#x01", R = "#x01", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#x01" }, { register = "R", data = "#x01" }, { register = "S", data = "#x00" }] },
//   { input = [1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", data = "#x00" }, { register = "S", data = "#x00" }] },
//   { input = [1, 1], values = { out_value = "#x01", R = "#x00", S = "#x01" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x01" }, { register = "R", data = "#x00" }, { register = "S", data = "#x01" }] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// checks = { expect_paths = "不同引用仍分开交付", shape = "引用选择的两侧仍由不同路径覆盖", tail_function = "按引用分别进入尾段", "expect_rejections.1" = "不同寄存器引用仍触发 IncompatibleState" }
// [[capability_xfails]]
// mode = "flat"
// checks = { expect_paths = "不同引用仍分开交付", shape = "引用选择的两侧仍由不同路径覆盖", tail_function = "按引用分别进入尾段", "expect_rejections.1" = "不同寄存器引用仍触发 IncompatibleState" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = 0x00;
  S = 0x00;
  let chosen = if x == 0b0 then ref R else ref S;
  (*chosen) = sail_zero_extend(y, 8);
  finish(xor_vec(R, S))
}
