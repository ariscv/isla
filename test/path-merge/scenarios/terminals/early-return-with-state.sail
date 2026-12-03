// --- TOML
// title = "显式分支中提前返回并写寄存器"
// intent = "提前返回臂和另一臂分别写 A，调用方将两个返回值带守卫写回一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// registers = ["A"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x11" }] },
//   { input = [0, 1], values = { out_value = "#xa1", A = "#x11" }, accesses = [{ register = "A", operation = "write", data = "#x11" }] },
//   { input = [1, 0], values = { out_value = "#x01", A = "#x00" }, accesses = [{ register = "A", operation = "write", data = "#x00" }] },
//   { input = [1, 1], values = { out_value = "#x02", A = "#x01" }, accesses = [{ register = "A", operation = "write", data = "#x01" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
//   { probe = "probe_join_fallthrough", off = [[[1, 0], [1, 1]]], merged = [[[1, 0], [1, 1]]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)
register A : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function probe_join_fallthrough() -> unit = ()

function pick(x : bits(1), y : bits(1)) -> bits(8) = {
  let value : bits(8) = sail_zero_extend(y, 8);
  if x == 0b0 then { // @fork choose-x-b0
    A = 0x11;
    return 0xA1
  } else {
    A = value
  };
  probe_join_fallthrough();
  value + 0x01
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  finish(pick(x, y))
}
