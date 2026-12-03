// --- TOML
// title = "循环内调用无正常返回的函数"
// intent = "x=1 且 y=1 时调用 halt。循环区域在进入无正常返回的调用前拒绝，普通路径交付 exit。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 2
// expect_rejections = [{ reason = "RegionEscaped", count = 2, function = "prop", pc = 35, stage = "arm_execution", handling = "rejected" }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x00" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x01" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x00" }, accesses = [], terminal = "exit" },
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

function halt() -> unit = exit() // @leaf finish-halt-exit

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  out_value = 0x00;
  var i : int = 0;
  while i < unsigned(x) do { // @fork choose-while-i
    if y == 0b1 then halt(); // @fork choose-y-b1
    i = i + 1
  };
  finish(get_slice_int(8, i, 0))
}
