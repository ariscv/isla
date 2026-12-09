// --- TOML
// title = "只读调用复用符号值和寄存器读取"
// intent = "相同实参连续调用两次，再写入所读寄存器并调用第三次。"
// threads = 1 # 本场景固定验证未派发远端臂时的缓存命中。
// inputs = { path_x = 2 }
// register_reads = { R = 3 }
// report_native_checks = { line = 27, count = 1 }
// must_merge = "辅助函数的首次符号分支汇合，重复调用复用其位向量值，寄存器写入后读取新值。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b010101" }, accesses = [{ register = "R", operation = "write", data = "#b00" }, { register = "R", data = "#b00" }, { register = "R", data = "#b00" }, { register = "R", operation = "write", data = "#b10" }, { register = "R", data = "#b10" }] },
//   { input = [1], values = { out_value = "#b101001" }, accesses = [{ register = "R", operation = "write", data = "#b01" }, { register = "R", data = "#b01" }, { register = "R", data = "#b01" }, { register = "R", operation = "write", data = "#b10" }, { register = "R", data = "#b10" }] },
//   { input = [2], values = { out_value = "#b010101" }, accesses = [{ register = "R", operation = "write", data = "#b10" }, { register = "R", data = "#b10" }, { register = "R", data = "#b10" }, { register = "R", operation = "write", data = "#b10" }, { register = "R", data = "#b10" }] },
//   { input = [3], values = { out_value = "#b000001" }, accesses = [{ register = "R", operation = "write", data = "#b11" }, { register = "R", data = "#b11" }, { register = "R", data = "#b11" }, { register = "R", operation = "write", data = "#b10" }, { register = "R", data = "#b10" }] },
// ]
// join_probes = [
//   { probe = "probe_after_calls", off = [[[0]], [[1], [2], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register R : bits(2)
register path_x : bits(2)
register out_value : bits(6)
function readonly_pick(mask : bits(2)) -> bits(2) = {
  let value = R;
  let result = if value == 0b00 then xor_vec(value, mask) else xor_vec(value, 0b11); // @fork select-result
  result // @join read-result
}

function probe_after_calls() -> unit = ()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  R = x;
  let first = readonly_pick(0b01);
  let second = readonly_pick(0b01);
  probe_after_calls();
  R = 0b10;
  let third = readonly_pick(0b01);
  out_value = first @ second @ third;
  true
}
