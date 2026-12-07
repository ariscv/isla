// --- TOML
// title = "分支内的符号断言恒假"
// intent = "x=1 臂的断言对所有 y 恒为假，整臂判死。x=0 正常写回。"
// inputs = { path_x = 1, path_y = 1 }
// excluded_inputs = [[1, 0], [1, 1]]
// expect_rejections = [{ reason = "SymbolicAssertion", count = 0 }, { reason = "Assert", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]]], merged = [[[0, 0], [0, 1]]] },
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


function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  out_value = 0x00;
  let value = if x == 0b0 then 0xA1 else { // @fork choose-value-x
    assert((unsigned(y) + unsigned(not_vec(y))) != 1);
    0xB2
  };
  finish(value) // @join resume-finish-value
}
