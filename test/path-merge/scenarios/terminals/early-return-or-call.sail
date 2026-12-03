// --- TOML
// title = "提前返回与调用后返回"
// intent = "x=0 提前返回并保留 A 初值，x=1 调用 helper 写 A 并返回其反码，调用方续接只执行一次。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// registers = ["A"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [0, 1], values = { out_value = "#x00", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [1, 0], values = { out_value = "#xff", A = "#x00" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x00" }] },
//   { input = [1, 1], values = { out_value = "#xfe", A = "#x01" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#x01" }] },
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

function helper(value : bits(8)) -> bits(8) = {
  A = value;
  not_vec(value)
}

function probe_join_fallthrough() -> unit = ()

function pick(x : bits(1), y : bits(1)) -> bits(8) = {
  if x == 0b0 then return 0x00; // @fork choose-x-b0
  probe_join_fallthrough();
  helper(sail_zero_extend(y, 8))
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  A = 0x55;
  finish(pick(x, y))
}
