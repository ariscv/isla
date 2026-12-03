// --- TOML
// title = "只在一个分支读取"
// intent = "仅 x=1 从 0x1000 读零扩展的 y 并返回其最低位；x=0 没有访问且返回 0。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "使用读守卫保留 x=1 的单笔读和 x=0 的空序列。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b0" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b0" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x00" }] },
//   { input = [1, 1], values = { out_value = "#b1" }, accesses = [{ operation = "read", address = "0x1000", bytes = 1, data = "0x01" }] },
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
  let v = if x == 0b1 then { // @fork choose-v-x
    let b = load((), 64, 0x0000000000001000, 1);
    assume(b == (0b0000000 @ y));
    b
  } else {
    0x00
  };
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = v[0 .. 0];
  out_value == and_vec(x, y)
}
