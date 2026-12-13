// --- TOML
// title = "三轮纯位向量计数在出口认证"
// intent = "零输入直接返回，非零输入逐轮测试三位掩码并累加置位数。循环退出后共享一次写回。"
// inputs = { path_x = 3 }
// path_merge = { defer_exit_check = true }
// report_native_checks = { line = 33, count = 0 }
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3], values = { out_value = "#b10" }, accesses = [] },
//   { input = [4], values = { out_value = "#b01" }, accesses = [] },
//   { input = [5], values = { out_value = "#b10" }, accesses = [] },
//   { input = [6], values = { out_value = "#b10" }, accesses = [] },
//   { input = [7], values = { out_value = "#b11" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_count", off = [[[0]], [[1]], [[2]], [[3]], [[4]], [[5]], [[6]], [[7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(3)
register out_value : bits(2)

function probe_join_count() -> unit = ()

function count_set(x : bits(3)) -> bits(2) = {
  var mask = 0b001;
  var acc = 0b00;
  foreach (i from 0 to 2) {
    if and_vec(x, mask) != 0b000 then acc = add_bits(acc, 0b01); // @fork choose-and-vec-x
    mask = add_bits(mask, mask) // @join resume-mask-add-bits
  };
  acc
}

function prop(x : bits(3)) -> bool = {
  path_x = x;
  let count = if x == 0b000 then 0b00 else count_set(x); // @fork choose-count-x
  probe_join_count(); // @join resume-probe-join-count
  out_value = count;
  true
}
