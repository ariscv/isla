// --- TOML
// title = "通过检查的寄存器向量写入保持读取断言"
// intent = "只把通过有效性检查的值写入寄存器向量，用符号下标读回后，所有输入都满足断言。"
// inputs = { path_index = 1, path_value = 2, path_check = 1 }
// expect_paths_unmerged = 8
// expect_paths_merged = 1
// assertion_inputs = []
// report_native_checks = { line = 55, count = 0 }
// path_merge = { arm_error_leaf = true, defer_exit_check = true }
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 0, 1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 1, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [0, 1, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [0, 2, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 2, 1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [0, 3, 0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [0, 3, 1], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 0, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 0, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [1, 1, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1, 1, 1], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1, 2, 0], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 2, 1], values = { out_value = "#b11" }, accesses = [] },
//   { input = [1, 3, 0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1, 3, 1], values = { out_value = "#b00" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]], [[0, 0, 1], [0, 1, 1], [1, 0, 1], [1, 1, 1]], [[0, 2, 0], [1, 2, 0]], [[0, 3, 0], [1, 3, 0]], [[0, 2, 1]], [[1, 2, 1]], [[0, 3, 1]], [[1, 3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_index : bits(1)
register path_value : bits(2)
register path_check : bits(1)
register slots : vector(2, bits(2))
register out_value : bits(2)

function probe_join_caller() -> unit = ()

function prop(index : bits(1), value : bits(2), check : bits(1)) -> bool = {
  path_index = index;
  path_value = value;
  path_check = check;
  slots = [0b00, 0b00];
  if value != 0b10 then { slots[0] = value } else { () }; // @fork choose-value-b10
  let other = xor_vec(value, 0b01); // @join resume-other-xor-vec
  if other != 0b10 then { slots[1] = other } else { () }; // @fork choose-other-b10
  let chosen = slots[unsigned(index)]; // @join resume-chosen-slots
  out_value = chosen;
  if check == 0b1 then { // @fork choose-check-b1
    let invalid = (chosen[1] == bitone) & (chosen[0] == bitzero); // @fork choose-invalid-chosen @join resume-invalid-chosen
    if invalid then assert(false) else ()
  } else { () };
  probe_join_caller(); // @join resume-probe-join-caller
  true
}
