// --- TOML
// title = "提前返回、寄存器引用和符号字符串组合"
// intent = "x=3 直接返回。其余输入选择寄存器写入，用读回值格式化并决定结果的最高位，下标 y 决定其余位。"
// inputs = { path_x = 2, path_y = 1, path_v = 1 }
// expect_paths_unmerged = 9
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 9, merged = 1 }
// registers = ["R", "S"]
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "IncompatibleState", count = 0 }, { reason = "StateEffect", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }, { reason = "UnknownFiniteDomain", count = 0 }, { reason = "RetryOperand", count = 0 }, { reason = "Exit", count = 0 }, { reason = "UnionPayload", count = 0 }, { reason = "CalleeStateWrite", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00" }, { register = "R", data = "#x00" }] },
//   { input = [0, 0, 1], values = { out_value = "#x80", R = "#x00", S = "#x01" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x01", operation = "write" }, { register = "S", data = "#x01" }, { register = "R", data = "#x00" }] },
//   { input = [0, 1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00" }, { register = "S", data = "#x00" }] },
//   { input = [0, 1, 1], values = { out_value = "#x81", R = "#x00", S = "#x01" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x01", operation = "write" }, { register = "S", data = "#x01" }, { register = "S", data = "#x01" }] },
//   { input = [1, 0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#x00" }, { register = "R", data = "#x00" }] },
//   { input = [1, 0, 1], values = { out_value = "#x81", R = "#x01", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "R", data = "#x01", operation = "write" }, { register = "R", data = "#x01" }, { register = "R", data = "#x01" }] },
//   { input = [1, 1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "R", data = "#x00", operation = "write" }, { register = "R", data = "#x00" }, { register = "S", data = "#x00" }] },
//   { input = [1, 1, 1], values = { out_value = "#x80", R = "#x01", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "R", data = "#x01", operation = "write" }, { register = "R", data = "#x01" }, { register = "S", data = "#x00" }] },
//   { input = [2, 0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00" }, { register = "R", data = "#x00" }] },
//   { input = [2, 0, 1], values = { out_value = "#x80", R = "#x00", S = "#x01" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x01", operation = "write" }, { register = "S", data = "#x01" }, { register = "R", data = "#x00" }] },
//   { input = [2, 1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x00" }, { register = "S", data = "#x00" }] },
//   { input = [2, 1, 1], values = { out_value = "#x81", R = "#x00", S = "#x01" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }, { register = "S", data = "#x01", operation = "write" }, { register = "S", data = "#x01" }, { register = "S", data = "#x01" }] },
//   { input = [3, 0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }] },
//   { input = [3, 0, 1], values = { out_value = "#x01", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }] },
//   { input = [3, 1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }] },
//   { input = [3, 1, 1], values = { out_value = "#x01", R = "#x00", S = "#x00" }, accesses = [{ register = "R", data = "#x00", operation = "write" }, { register = "S", data = "#x00", operation = "write" }] },
// ]
// [[capability_xfails]]
// mode = "recursive"
// profile = "long"
// checks = { expect_paths = "提前返回与八条正常臂保持分开。", shape = "正常臂仍按引用、下标与格式化输入分组。", tail_function = "九组各自进入调用方尾段。", "expect_rejections.3" = "不同引用触发两次状态不兼容。", "expect_rejections.5" = "延后认证在格式化位置拒绝一次。" }
// [[capability_xfails]]
// mode = "flat"
// profile = "long"
// checks = { expect_paths = "提前返回与八条正常臂保持分开。", shape = "正常臂仍按引用、下标与格式化输入分组。", tail_function = "九组各自进入调用方尾段。", "expect_rejections.3" = "不同引用触发两次状态不兼容。", "expect_rejections.5" = "延后认证在格式化位置拒绝一次。" }
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register path_y : bits(1)
register path_v : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function step(x : bits(2), y : bits(1), value : bits(8)) -> bits(8) = {
  if x == 0b11 then return value;
  let chosen = if x[0] == bitone then ref R else ref S;
  (*chosen) = value;
  let text = bits_str(*chosen);
  let refs : vector(2, register(bits(8))) = [ref S, ref R];
  let indexed = *(refs[unsigned(y)]);
  if text == bits_str(0x01) then xor_vec(indexed, 0x80) else indexed
}

function prop(x : bits(2), y : bits(1), v : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  path_v = v;
  R = 0x00;
  S = 0x00;
  finish(step(x, y, sail_zero_extend(v, 8)))
}
