// --- TOML
// title = "活臂写入一或两字节的合并对照"
// intent = "将写宽改为 1，同时令原切片表达式取低八位。x=1 写入 0xA1，x=0 无写。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "RetryOperand", subreason = "WriteWidth", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x01" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
//   { input = [1, 1], values = { out_value = "#x01" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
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

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  if x == 0b1 then { // @fork choose-x-b1
    let 'width = 1;
    let data = 0xB2A1[8 * width - 1 .. 0];
    let _ = store((), 64, 0x0000000000001000, width, data);
    ()
  };
  finish(sail_zero_extend(x, 8)) // @join resume-finish-sail-zero-extend
}
