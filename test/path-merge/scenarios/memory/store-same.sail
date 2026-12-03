// --- TOML
// sequential_ram = true
// title = "同地址写不同字节"
// intent = "两臂都向 0x1000 写一字节，x=0 写 A1，x=1 写 B2，返回 x。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "按输入选择写请求的数据，每个输入恰好产生原地址、原字节的一笔写。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b0" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xa1" }] },
//   { input = [1], values = { out_value = "#b1" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xb2" }] },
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
    ()
  };
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = x;
  true
}
