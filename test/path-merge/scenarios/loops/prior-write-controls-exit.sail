// --- TOML
// sequential_ram = true
// title = "下一轮读上轮写入的数据，据此提前退出"
// intent = "三轮固定上界内，每轮先读上轮写入的字节，读到 1 即退出。输入只影响写入数据，直到数据被读回才影响是否继续。首个读回的 1 决定提前返回，两个提前出口和走满三轮的出口共用写回。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// loop_entries = [{ function = "walk_memory", arg = 0, values = ["symbolic"] }]
// must_merge = "带守卫地保留提前退出前的写入，并汇合三种出口。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b11" }, accesses = [{ operation = "write", address = "0x9200", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9200", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9201", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9201", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9202", bytes = 1, data = "0x00" }] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [{ operation = "write", address = "0x9200", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9200", bytes = 1, data = "0x01" }] },
//   { input = [2], values = { out_value = "#b10" }, accesses = [{ operation = "write", address = "0x9200", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9200", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9201", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9201", bytes = 1, data = "0x01" }] },
//   { input = [3], values = { out_value = "#b01" }, accesses = [{ operation = "write", address = "0x9200", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9200", bytes = 1, data = "0x01" }] },
// ]
// join_probes = [
//   { probe = "probe_join_loop_exit", off = [[[0]]], merged = [[[0]]] },
//   { probe = "finish_value", off = [[[1], [3]], [[2]], [[0]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_x : bits(2)
register out_value : bits(2)

function probe_join_loop_exit() -> unit = ()

function walk_memory(x : bits(2)) -> bits(2) = {
  let base = 0x0000000000009200;
  foreach (i from 0 to 2) {
    if i > 0 then {
      let previous = load((), 64, base + get_slice_int(64, i - 1, 0), 1);
      if previous == 0x01 then return get_slice_int(2, i, 0) // @fork choose-previous-x01
    };
    let value = if i == 0 then x[0] else if i == 1 then x[1] else bitzero;
    let byte : bits(8) = if value == bitone then 0x01 else 0x00; // @fork choose-byte-value
    let _ = store((), 64, base + get_slice_int(64, i, 0), 1, byte); // @join resume-store-base
    ()
  };
  probe_join_loop_exit();
  0b11
}

function finish_value(value : bits(2)) -> bits(2) = value

function prop(x : bits(2)) -> bool = {
  path_x = x;
  out_value = finish_value(walk_memory(x));
  true
}
