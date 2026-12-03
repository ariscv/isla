// --- TOML
// title = "循环内未捕获异常到达占位返回"
// intent = "x=1 且 y=1 时抛出 E(0xe1)。有回边的区域不能直接发布这个占位返回。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// expect_rejections = [{ reason = "Arbitrary", count = 2, function = "prop", pc = 58, stage = "arm_execution", handling = "rejected" }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x00" }, accesses = [], exception = { constructor = "E", payload = "#xe1" } },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0]]], merged = [[[0, 0], [0, 1]], [[1, 0]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

union exception = { E : bits(8) }

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  out_value = 0x00;
  var i : int = 0;
  while i < unsigned(x) do { // @fork choose-while-i
    if y == 0b1 then throw(E(0xE1)); // @fork choose-y-b1 @leaf finish-y-b1
    i = i + 1
  };
  finish(get_slice_int(8, i, 0))
}
