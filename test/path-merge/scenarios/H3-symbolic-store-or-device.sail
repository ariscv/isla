// --- TOML
// sequential_ram = true
// title = "区域内按符号写宽写 RAM，另一臂写寄存器"
// intent = "写宽取自有限域 {1,2,4}；RAM 臂发带守卫的写事件，设备臂只写寄存器，两臂之后的继续相同。"
// inputs = { path_mode = 2, path_dev = 1 }
// registers = ["dev_reg"]
// expect_paths_unmerged = 6
// expect_paths_merged = 1
// must_merge = "写宽是有限域符号值，不得因 RetryOperand 或 StateEffect 拆开区域；写事件由守卫区分宽度和是否发生。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, writes = [{ address = "0x1000", bytes = 1, data = "0x78" }] },
//   { input = [0, 1], values = { out_value = "#b1", dev_reg = "#x78" }, writes = [] },
//   { input = [1, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, writes = [{ address = "0x1000", bytes = 2, data = "0x5678" }] },
//   { input = [1, 1], values = { out_value = "#b1", dev_reg = "#x78" }, writes = [] },
//   { input = [2, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, writes = [{ address = "0x1000", bytes = 4, data = "0x12345678" }] },
//   { input = [2, 1], values = { out_value = "#b1", dev_reg = "#x78" }, writes = [] },
//   { input = [3, 0], values = { out_value = "#b0", dev_reg = "#xa5" }, writes = [{ address = "0x1000", bytes = 4, data = "0x12345678" }] },
//   { input = [3, 1], values = { out_value = "#b1", dev_reg = "#x78" }, writes = [] },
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
  if m == 0b00 then 1 else if m == 0b01 then 2 else 4

function prop(m : bits(2), d : bits(1)) -> bool = {
  path_mode = m;
  path_dev = d;
  dev_reg = 0xA5;
  let 'w = width_of(m);
  let data = 0x12345678[8 * w - 1 .. 0];
  if d == 0b1 then {
    dev_reg = data[7 .. 0];
    out_value = 0b1
  } else {
    let _ = store((), 64, 0x0000000000001000, w, data);
    out_value = 0b0
  };
  out_value == d & (dev_reg == (if d == 0b1 then 0x78 else 0xA5))
}
