// --- TOML
// title = "分支内引用失活后汇合"
// intent = "两臂各在局部使用寄存器引用，引用离开作用域后只需保留每个输入实际发生的间接写。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// expect_rejections = [{ reason = "IncompatibleState", count = 0 }, { reason = "StateEffect", subreason = "IndirectWriteDepth", count = 0 }]
// registers = ["R", "S"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#x00" }] },
//   { input = [0, 1], values = { out_value = "#x01", R = "#x01", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "R", operation = "write", data = "#x01" }] },
//   { input = [1, 0], values = { out_value = "#x00", R = "#x00", S = "#x00" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }] },
//   { input = [1, 1], values = { out_value = "#x01", R = "#x00", S = "#x01" }, accesses = [{ register = "R", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x00" }, { register = "S", operation = "write", data = "#x01" }] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_y : bits(1)
register out_value : bits(8)
register R : bits(8)
register S : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  R = 0x00;
  S = 0x00;
  let value : bits(8) = sail_zero_extend(y, 8);
  if x == 0b0 then { // @fork choose-x-b0
    let reference = ref R;
    (*reference) = value
  } else {
    let reference = ref S;
    (*reference) = value
  };
  finish(value) // @join resume-finish-value
}
