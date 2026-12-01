// --- TOML
// sequential_ram = true
// ordered_events = true
// title = "寄存器读与 RAM 读写交错"
// intent = "先写 RAM 初值 35。x=0 读 R 后读 RAM 并写 0x1001，x=1 先读 RAM 并写 0x1002 才读 R，均返回 a735。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_merge_records = { off = [{ inputs = [[0]], count = 0 }, { inputs = [[1]], count = 0 }], merged = [{ inputs = [[0], [1]], count = 1 }] }
// register_reads = { R = 1 }
// must_merge = "保留每个输入的跨种类事件顺序、访存地址、字节数和数据。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa735" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0x35" }, { register = "R", data = "#xa7" }, { operation = "read", address = "0x1000", bytes = 1, data = "0x35" }, { operation = "write", address = "0x1001", bytes = 1, data = "0x35" }] },
//   { input = [1], values = { out_value = "#xa735" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0x35" }, { operation = "read", address = "0x1000", bytes = 1, data = "0x35" }, { operation = "write", address = "0x1002", bytes = 1, data = "0x35" }, { register = "R", data = "#xa7" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val load = {c: "platform_read_mem"} : (unit, int, bits(64), int) -> bits(8)
val store = {c: "platform_write_mem"} : (unit, int, bits(64), int, bits(8)) -> bool

register R : bits(8)
register path_x : bits(1)
register out_value : bits(16)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  R = 0xA7;
  let _ = store((), 64, 0x0000000000001000, 1, 0x35);
  out_value = if x == 0b0 then {
    let r = R;
    let b = load((), 64, 0x0000000000001000, 1);
    let _ = store((), 64, 0x0000000000001001, 1, b);
    r @ b
  } else {
    let b = load((), 64, 0x0000000000001000, 1);
    let _ = store((), 64, 0x0000000000001002, 1, b);
    let r = R;
    r @ b
  };
  let scenario_result = out_value == 0xA735;
  probe_join_caller();
  scenario_result
}
