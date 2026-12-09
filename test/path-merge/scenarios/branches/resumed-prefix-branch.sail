// --- TOML
// title = "续接处检查已知前缀条件"
// report_native_checks = { line = 31, count = 0 }
// intent = "前缀排除零输入，两条区域臂汇合后再次检查前缀条件。"
// inputs = { path_x = 2 }
// excluded_inputs = [[0]]
// expected_outcomes = [
//   { input = [1], values = { out_value = "#x25" }, accesses = [] },
//   { input = [2], values = { out_value = "#x35" }, accesses = [] },
//   { input = [3], values = { out_value = "#x35" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "resume_prefix", off = [[[1]], [[2], [3]]], merged = [[[1], [2], [3]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)

val require_prefix = {c: "assume"} : bool -> unit

function resume_prefix() -> unit = ()

function prop(x : bits(2)) -> bool = {
  path_x = x;
  require_prefix(x != 0b00);
  let value : bits(8) = if x == 0b01 then 0x25 else 0x35; // @fork choose-value
  resume_prefix(); // @join resume-value
  out_value = if x != 0b00 then value else 0xff;
  true
}
