// --- TOML
// title = "符号名字作为反向映射输入"
// intent = "先从四种位向量取得名字，再经反向映射取位向量。必要的局部拆分须在公共续接前合回。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10" }, accesses = [] },
//   { input = [1], values = { out_value = "#x20" }, accesses = [] },
//   { input = [2], values = { out_value = "#x30" }, accesses = [] },
//   { input = [3], values = { out_value = "#x40" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)

mapping name_of : bits(2) <-> string = {
  0b00 <-> "a",
  0b01 <-> "b",
  0b10 <-> "c",
  0b11 <-> "d"
}

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let name : string = name_of(x);
  let code : bits(2) = name_of(name);
  let value : bits(8) = match code { // @fork choose-value-code @fork choose-value-code-2 @fork choose-value-code-3 @join resume-value-code
    0b00 => 0x10,
    0b01 => 0x20,
    0b10 => 0x30,
    0b11 => 0x40
  };
  finish(value)
}
