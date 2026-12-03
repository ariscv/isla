// --- TOML
// sequential_ram = true
// title = "区域内按符号写宽写 RAM，另一臂写寄存器"
// intent = "写宽取自有限域 {1,2,4}；RAM 臂发带守卫的写事件，设备臂只写寄存器，两臂之后的继续相同。三种写宽各遇到 RAM 或设备臂，六个出口在核对结果前汇合。"
// inputs = { path_mode = 2, path_dev = 1 }
// registers = ["dev_reg"]
// expect_paths_unmerged = 6
// expect_paths_merged = 1
// must_merge = "写宽是有限域符号值，不得因 RetryOperand 或 StateEffect 拆开区域；写事件由守卫区分宽度和是否发生。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { operation = "write", address = "0x1000", bytes = 1, data = "0x78" }, { register = "out_value", operation = "write", data = "#b0" }] },
//   { input = [0, 1], values = { out_value = "#b1", dev_reg = "#x78" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { register = "dev_reg", operation = "write", data = "#x78" }, { register = "out_value", operation = "write", data = "#b1" }] },
//   { input = [1, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { operation = "write", address = "0x1000", bytes = 2, data = "0x5678" }, { register = "out_value", operation = "write", data = "#b0" }] },
//   { input = [1, 1], values = { out_value = "#b1", dev_reg = "#x78" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { register = "dev_reg", operation = "write", data = "#x78" }, { register = "out_value", operation = "write", data = "#b1" }] },
//   { input = [2, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { operation = "write", address = "0x1000", bytes = 4, data = "0x12345678" }, { register = "out_value", operation = "write", data = "#b0" }] },
//   { input = [2, 1], values = { out_value = "#b1", dev_reg = "#x78" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { register = "dev_reg", operation = "write", data = "#x78" }, { register = "out_value", operation = "write", data = "#b1" }] },
//   { input = [3, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { operation = "write", address = "0x1000", bytes = 4, data = "0x12345678" }, { register = "out_value", operation = "write", data = "#b0" }] },
//   { input = [3, 1], values = { out_value = "#b1", dev_reg = "#x78" }, accesses = [{ register = "dev_reg", operation = "write", data = "#xa5" }, { register = "dev_reg", operation = "write", data = "#x78" }, { register = "out_value", operation = "write", data = "#b1" }] },
// ]
// join_probes = [
//   { probe = "check_result", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]], [[2, 0], [3, 0]], [[2, 1], [3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
register path_mode : bits(2)
register path_dev : bits(1)
register dev_reg : bits(8)
register out_value : bits(1)

function width_of(m : bits(2)) -> {1, 2, 4} =
  if m == 0b00 then 1 else if m == 0b01 then 2 else 4 // @fork choose-m-b00 @fork choose-m-b00-2

function check_result(d : bits(1)) -> bool =
  out_value == d & (dev_reg == (if d == 0b1 then 0x78 else 0xA5)) // @fork choose-out-value-d @join resume-out-value-d

function prop(m : bits(2), d : bits(1)) -> bool = {
  path_mode = m;
  path_dev = d;
  dev_reg = 0xA5;
  let 'w = width_of(m); // @fork choose-w-width-of @join resume-w-width-of
  let data = 0x12345678[8 * w - 1 .. 0]; // @fork choose-data-x12345678 @join resume-data-x12345678
  if d == 0b1 then { // @fork choose-d-b1
    dev_reg = data[7 .. 0];
    out_value = 0b1
  } else {
    let _ = store((), 64, 0x0000000000001000, w, data); // @fork choose-store-x0000000000001000 @join resume-store-x0000000000001000
    out_value = 0b0
  };
  check_result(d) // @join resume-check-result-d
}
