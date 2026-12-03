// --- TOML
// sequential_ram = true
// title = "保留不同数量的访存事件"
// intent = "x=0 向 0x1000 写 A1。x=1 向 0x1000 写 B2，再向 0x1001 写 C3。各写一字节，输出 x。"
// inputs = { path_x = 1 }
// expect_paths_merged = 1
// must_merge = "两臂在写后共用续接，分别保留一笔或两笔写的地址与数据。"
// expect_paths_unmerged = 2
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xb2" }, { operation = "write", address = "0x1001", bytes = 1, data = "0xc3" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
val store = {c: "platform_write_mem"} : (unit, int, bits(64), int, bits(8)) -> bool

register path_x : bits(1)
register out_value : bits(1)

function probe_join_caller() -> unit = ()

function prop(x : bits(1)) -> bool = {
  path_x = x;
  if x == 0b0 then { // @fork choose-x-b0
    let _ = store((), 64, 0x0000000000001000, 1, 0xA1);
    ()
  } else {
    let _ = store((), 64, 0x0000000000001000, 1, 0xB2);
    let _ = store((), 64, 0x0000000000001001, 1, 0xC3);
    ()
  };
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = x;
  true
}
