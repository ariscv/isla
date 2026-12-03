// --- TOML
// title = "多轮标志值共享上一轮结果"
// intent = "每轮的两种更新各自可以保留同一个旧值。后续比较保留全部输入的标志值和真值。"
// inputs = { path_control = 3 }
// observe = "out_flags"
// registers = ["out_test"]
// expect_paths_unmerged = 8
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_flags = "#b10", out_test = "#b1" }, accesses = [] },
//   { input = [1], values = { out_flags = "#b10", out_test = "#b1" }, accesses = [] },
//   { input = [2], values = { out_flags = "#b00", out_test = "#b0" }, accesses = [] },
//   { input = [3], values = { out_flags = "#b00", out_test = "#b0" }, accesses = [] },
//   { input = [4], values = { out_flags = "#b01", out_test = "#b1" }, accesses = [] },
//   { input = [5], values = { out_flags = "#b00", out_test = "#b0" }, accesses = [] },
//   { input = [6], values = { out_flags = "#b01", out_test = "#b1" }, accesses = [] },
//   { input = [7], values = { out_flags = "#b00", out_test = "#b0" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_control : bits(3)
register out_flags : bits(2)
register out_test : bits(1)

function update(previous : bits(2), ctrl : bits(3)) -> bits(2) = {
  let left = if ctrl[0] == bitone then previous else 0b01; // @fork choose-left-ctrl
  let right = if ctrl[1] == bitone then previous else 0b10; // @fork choose-right-ctrl @join resume-right-ctrl
  if ctrl[2] == bitone then left else right // @fork choose-ctrl-left @join resume-ctrl-left
}

function probe_join_caller() -> unit = ()

function prop(ctrl : bits(3)) -> bool = {
  path_control = ctrl;
  var flags : bits(2) = 0b00;
  foreach (i from 0 to 5) { flags = update(flags, ctrl) };
  probe_join_caller();
  out_flags = flags;
  out_test = if flags == 0b00 then 0b0 else 0b1; // @fork choose-out-test-flags @join resume-out-test-flags
  true
}
