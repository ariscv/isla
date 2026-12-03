// --- TOML
// title = "活臂写入一或两字节"
// intent = "按 y 写入 0xA1 或 0xB2A1，x=0 无访存。两套配置均在写入后汇合。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// sequential_ram = true
// expect_rejections = [{ reason = "RetryOperand", subreason = "WriteWidth", count = 0 }, { reason = "UnknownDeferredMode", count = 0 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x01" }, accesses = [{ address = "0x1000", bytes = 1, data = "0xa1", operation = "write" }] },
//   { input = [1, 1], values = { out_value = "#x01" }, accesses = [{ address = "0x1000", bytes = 2, data = "0xb2a1", operation = "write" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
// 此前记录宽度消费点的拒绝。先在活臂按写宽处理，再与不写的一臂汇合。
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
    let 'width = if y == 0b0 then 1 else 2; // @fork choose-width-y @join resume-width-y
    let data = 0xB2A1[8 * width - 1 .. 0]; // @fork choose-data-xb2a1 @join resume-data-xb2a1
    let _ = store((), 64, 0x0000000000001000, width, data); // @fork choose-store-x0000000000001000 @join resume-store-x0000000000001000
    ()
  };
  finish(sail_zero_extend(x, 8)) // @join resume-finish-sail-zero-extend
}
