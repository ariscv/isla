// --- TOML
// title = "两臂从不同地址读取"
// intent = "x 选择读地址 0x1000 或 0x1001，每个输入读一次。读字节高七位为零，最低位和返回值为 y。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "每臂恰好一次读；相同种类和宽度允许按守卫选择地址与数据。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x00" }] },
//   { input = [0, 1], values = { out_value = "#b1" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x01" }] },
//   { input = [1, 0], values = { out_value = "#b0" }, accesses = [{ operation = "read", address = "0x1001", bytes = 1, data = "0x00" }] },
//   { input = [1, 1], values = { out_value = "#b1" }, accesses = [{ operation = "read", address = "0x1001", bytes = 1, data = "0x01" }] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val load = {c: "platform_read_mem"} : (unit, int, bits(64), int) -> bits(8)
val "assume" : bool -> unit

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(1)

function probe_join_caller() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  let v = if x == 0b0 then { // @fork choose-v-x
    let b = load((), 64, 0x0000000000001000, 1);
    assume(b == (0b0000000 @ y));
    b
  } else {
    let b = load((), 64, 0x0000000000001001, 1);
    assume(b == (0b0000000 @ y));
    b
  };
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = v[0 .. 0];
  out_value == y
}
