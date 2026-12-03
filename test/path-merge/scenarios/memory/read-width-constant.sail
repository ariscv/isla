// --- TOML
// title = "活臂读取一或两字节的合并对照"
// intent = "将读宽实参改为 1，留下宽度选择分支供对照。x=1 恰读一字节 0xA1，x=0 只初始化 RAM。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "RetryOperand", subreason = "ReadWidth", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }] },
//   { input = [1, 0], values = { out_value = "#xa1" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }, { address = "0x1000", bytes = 1, data = "0xa1", operation = "read" }] },
//   { input = [1, 1], values = { out_value = "#xa1" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }, { address = "0x1000", bytes = 1, data = "0xa1", operation = "read" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

val store = {c: "platform_write_mem"} : forall 'n, 'n in {0, 1, 2}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
val load = {c: "platform_read_mem"} : forall 'n, 'n in {1, 2}. (unit, int, bits(64), int('n)) -> bits(8 * 'n)

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let _ = store((), 64, 0x0000000000001000, 2, 0xB2A1);
  let value = if x == 0b0 then 0x00 else { // @fork choose-value-x
    let 'width = if y == 0b0 then 1 else 2; // @fork choose-width-y @join resume-width-y
    let raw = load((), 64, 0x0000000000001000, 1);
    sail_zero_extend(raw, 16)[7 .. 0]
  };
  finish(value) // @join resume-finish-value
}
