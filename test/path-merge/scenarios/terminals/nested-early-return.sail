// --- TOML
// title = "嵌套分支从内层提前返回"
// intent = "x=3 提前返回并保留 A 初值，另外两种控制流各写 A，三个出口共享调用方续接。"
// inputs = { path_x = 2, path_y = 1 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// registers = ["A"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x11" }] },
//   { input = [0, 1], values = { out_value = "#x01", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x11" }] },
//   { input = [1, 0], values = { out_value = "#x00", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x11" }] },
//   { input = [1, 1], values = { out_value = "#x01", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x11" }] },
//   { input = [2, 0], values = { out_value = "#x00", A = "#x22" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x22" }] },
//   { input = [2, 1], values = { out_value = "#x01", A = "#x22" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x22" }] },
//   { input = [3, 0], values = { out_value = "#x33", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [3, 1], values = { out_value = "#x33", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1], [1, 0], [1, 1]], [[2, 0], [2, 1]], [[3, 0], [3, 1]]], merged = [["*"]] },
//   { probe = "probe_join_fallthrough", off = [[[0, 1], [1, 0], [1, 1], [0, 0]], [[2, 0], [2, 1]]], merged = [[[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1]]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register path_y : bits(1)
register out_value : bits(8)
register A : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function probe_join_fallthrough() -> unit = ()

function pick(x : bits(2), y : bits(1)) -> bits(8) = {
  if x[1] == bitone then { // @fork choose-x
    if x[0] == bitone then return 0x33; // @fork choose-x-x33
    A = 0x22
  } else {
    A = 0x11
  };
  probe_join_fallthrough(); // @join resume-probe-join-fallthrough
  sail_zero_extend(y, 8)
}

function prop(x : bits(2), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  A = 0x55;
  finish(pick(x, y))
}
