// --- TOML
// title = "分支将断言失败输入隔离成叶子"
// intent = "x=0 且 y=0 时断言失败。失败叶保留断言前的 A 写入，另外两种正常控制流共用一次写回。"
// inputs = { path_x = 2, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "SymbolicAssertion", count = 0 }, { reason = "Assert", count = 0 }]
// expect_root_rejections = 0
// registers = ["A"]
// assertion_failures = [[0, 0]]
// must_not_merge = "失败叶保留 x=0 且 y=0 的断言和此前写入。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", A = "#xa1" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#xa1" }], terminal = "assertion_failure" },
//   { input = [0, 1], values = { out_value = "#x01", A = "#xa1" }, accesses = [{ register = "A", operation = "write", data = "#x55" }, { register = "A", operation = "write", data = "#xa1" }] },
//   { input = [1, 0], values = { out_value = "#x11", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [1, 1], values = { out_value = "#x11", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [2, 0], values = { out_value = "#x12", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [2, 1], values = { out_value = "#x12", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [3, 0], values = { out_value = "#x13", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
//   { input = [3, 1], values = { out_value = "#x13", A = "#x55" }, accesses = [{ register = "A", operation = "write", data = "#x55" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 1]], [[1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [3, 1]]], merged = [[[0, 1], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [3, 1]]] }, ]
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

function prop(x : bits(2), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  A = 0x55;
  out_value = 0x00;
  let value : bits(8) = if x == 0b00 then { // @fork choose-value-x
    A = 0xA1;
    if y == 0b0 then assert(false); // @fork choose-y-b0 @leaf finish-y-b0
    sail_zero_extend(y, 8)
  } else {
    0x10 + sail_zero_extend(x, 8)
  };
  finish(value) // @join resume-finish-value
}
