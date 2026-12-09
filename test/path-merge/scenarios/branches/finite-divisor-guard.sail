// --- TOML
// title = "有限除数域下的零余数守卫"
// intent = "用前缀约束限定除数，逐输入核对负被除数的整除分支与共同续接。"
// inputs = { path_divisor = 2, path_low = 1 }
// excluded_inputs = [[0, 0], [0, 1], [3, 0], [3, 1]]
// expected_outcomes = [
//   { input = [1, 0], values = { out_value = "#x24" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x24" }, accesses = [] },
//   { input = [2, 0], values = { out_value = "#x24" }, accesses = [] },
//   { input = [2, 1], values = { out_value = "#x39" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_division", off = [[[1, 0], [1, 1]], [[2, 0]], [[2, 1]]], merged = [[[1, 0], [1, 1], [2, 0], [2, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_divisor : bits(2)
register path_low : bits(1)
register out_value : bits(8)

val require_domain = {c: "assume"} : bool -> unit

function finish_division(value : bits(8)) -> unit = { out_value = value }

function prop(divisor : bits(2), low : bits(1)) -> bool = {
  path_divisor = divisor;
  path_low = low;
  require_domain(divisor == 0b01 | divisor == 0b10); // @fork choose-require-domain-divisor @join resume-require-domain-divisor
  let rem = tmod_int(signed(0b11 @ low), unsigned(divisor));
  let value : bits(8) = if rem != 0 then 0x39 else 0x24; // @fork test-remainder
  finish_division(value); // @join resume-division
  true
}
