// --- TOML
// title = "分支内断言仍依赖符号输入"
// intent = "x=1 臂的断言比较 y 和其反码之和，恒为假；x=0 正常写回。通用配置直接交付错误叶。长跑配置延后认证出口，在认证时拒绝。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// assertion_failures = [[1, 0], [1, 1]]
// expect_rejections = [{ reason = "SymbolicAssertion", profile = "default", count = 0 }, { reason = "SymbolicAssertion", function = "prop", pc = 16, stage = "exit_obligation", handling = "rejected", profile = "long", count = 1 }]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x00" }, accesses = [], terminal = "assertion_failure" },
//   { input = [1, 1], values = { out_value = "#x00" }, accesses = [], terminal = "assertion_failure" },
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
  let value = if x == 0b0 then 0xA1 else {
    assert((unsigned(y) + unsigned(not_vec(y))) != 1);
    0xB2
  };
  finish(value)
}
