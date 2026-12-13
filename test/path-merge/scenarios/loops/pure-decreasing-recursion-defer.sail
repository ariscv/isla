// --- TOML
// title = "纯递减递归在返回时认证"
// intent = "二位参数逐层减一至零，奇数层加一，偶数层加二。不同深度返回后只执行一次续接。"
// inputs = { path_n = 2 }
// path_merge = { defer_exit_check = true }
// report_native_checks = { line = 28, count = 0 }
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [1], values = { out_value = "#b001" }, accesses = [] },
//   { input = [2], values = { out_value = "#b011" }, accesses = [] },
//   { input = [3], values = { out_value = "#b100" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_scan", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_n : bits(2)
register out_value : bits(3)

function probe_join_scan() -> unit = ()

val scan : bits(2) -> bits(3)
function scan(n) =
  if n == 0b00 then 0b000 else { // @fork choose-n-b00
    let step = if and_vec(n, 0b01) == 0b01 then 0b001 else 0b010; // @fork choose-step-and-vec
    add_bits(step, scan(sub_bits(n, 0b01))) // @fork choose-add-bits-step @join resume-add-bits-step @join resume-add-bits-step-2
  }

function prop(n : bits(2)) -> bool = {
  path_n = n;
  let result = scan(n);
  probe_join_scan();
  out_value = result;
  true
}
