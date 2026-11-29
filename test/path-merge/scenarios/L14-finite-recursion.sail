// --- TOML
// sequential_ram = true
// title = "有限深度的递归展开与出口汇合"
// intent = "R15：二位参数每层减 1，遇零停止。每层先写入再调用下一层，回程累计层数。深度 0 至 3 的递归全部返回 prop 后共用写回。"
// tail_function = "finish_value"
// inputs = { path_n = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "零至三层的调用树返回后共享同一后续，保留递归进入顺序上的写事件。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, writes = [] },
//   { input = [1], values = { out_value = "#b01" }, writes = [{ address = "0x9901", bytes = 1, data = "0x65" }] },
//   { input = [2], values = { out_value = "#b10" }, writes = [{ address = "0x9902", bytes = 1, data = "0x65" }, { address = "0x9901", bytes = 1, data = "0x65" }] },
//   { input = [3], values = { out_value = "#b11" }, writes = [{ address = "0x9903", bytes = 1, data = "0x65" }, { address = "0x9902", bytes = 1, data = "0x65" }, { address = "0x9901", bytes = 1, data = "0x65" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_n : bits(2)
register out_value : bits(2)

val descend : bits(2) -> bits(2)
function descend(n) =
  if n == 0b00 then 0b00 else {
    let _ = store((), 64, 0x0000000000009900 + sail_zero_extend(n, 64), 1, 0x65);
    0b01 + descend(sub_bits(n, 0b01))
  }

function finish_value(value : bits(2)) -> bits(2) = value

function prop(n : bits(2)) -> bool = {
  path_n = n;
  out_value = finish_value(descend(n));
  true
}
