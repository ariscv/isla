// --- TOML
// title = "三类错误终态与两个正常分支共用入口"
// intent = "退出、断言和未捕获异常分别只接受一个输入。两种正常结果在写回处汇合，所有输入都经历分流前的公共调用。"
// inputs = { path_x = 3 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// assertion_failures = [[3]]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [2], values = { out_value = "#x55" }, accesses = [], terminal = "exit" },
//   { input = [3], values = { out_value = "#x55" }, accesses = [], terminal = "assertion_failure" },
//   { input = [4], values = { out_value = "#x55" }, accesses = [], exception = { constructor = "E", payload = "#xe4" } },
//   { input = [5], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [6], values = { out_value = "#xb2" }, accesses = [] },
//   { input = [7], values = { out_value = "#xb2" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "enter_dispatch", off = [["*"]], merged = [["*"]] },
//   { probe = "finish", off = [[[0]], [[1], [5], [6], [7]]], merged = [[[0], [1], [5], [6], [7]]] }, ]
// finite_merge = true
// ---
default Order dec
$include <prelude.sail>

union exception = { E : bits(8) }
register path_x : bits(3)
register out_value : bits(8)

function enter_dispatch() -> unit = ()
function finish(value : bits(8)) -> bool = { out_value = value; true }

function prop(x : bits(3)) -> bool = {
  path_x = x;
  out_value = 0x55;
  enter_dispatch();
  if x == 0b010 then exit(); // @fork choose-x-b010 @leaf finish-x-b010
  if x == 0b011 then assert(false); // @fork choose-x-b011 @leaf finish-x-b011
  if x == 0b100 then throw(E(0xE4)); // @fork choose-x-b100 @leaf finish-x-b100
  let value = if x == 0b000 then 0xA1 else 0xB2; // @fork choose-value-x
  finish(value) // @join resume-finish-value
}
