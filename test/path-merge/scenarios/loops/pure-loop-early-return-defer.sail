// --- TOML
// title = "纯提前返回保留循环出口的寄存器读守卫"
// intent = "从高位开始扫描，首次命中时按低位提前返回。全零才读 Miss，调用方始终读一次 Bias。"
// inputs = { path_x = 2 }
// path_merge = { defer_exit_check = true }
// report_native_checks = { line = 32, count = 0 }
// register_reads = { Bias = 1 }
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x14" }, accesses = [{ register = "Miss", data = "#x04" }, { register = "Bias", data = "#x10" }] },
//   { input = [1], values = { out_value = "#x13" }, accesses = [{ register = "Bias", data = "#x10" }] },
//   { input = [2], values = { out_value = "#x11" }, accesses = [{ register = "Bias", data = "#x10" }] },
//   { input = [3], values = { out_value = "#x12" }, accesses = [{ register = "Bias", data = "#x10" }] },
// ]
// join_probes = [
//   { probe = "probe_join_return", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)
register Miss : bits(8)
register Bias : bits(8)

function probe_join_return() -> unit = ()

function search(x : bits(2)) -> bits(8) = {
  var mask = 0b10;
  foreach (i from 0 to 1) {
    if and_vec(x, mask) != 0b00 then { // @fork choose-and-vec-x
      if x[0] == bitzero then return 0x01 else return add_bits(0x02, get_slice_int(8, i, 0)) // @fork choose-x-x01
    };
    mask = 0b01
  };
  Miss
}

function prop(x : bits(2)) -> bool = {
  path_x = x;
  Miss = 0x04;
  Bias = 0x10;
  let result = search(x);
  probe_join_return();
  out_value = add_bits(result, Bias);
  true
}
