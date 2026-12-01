// --- TOML
// title = "分支内断言仍依赖符号输入"
// # 长跑配置在出口认证时拒绝 SymbolicAssertion。应交付独立失败叶并保留正常续接。
// intent = "x=1 臂的断言对所有 y 恒为假，应单独交付失败叶。x=0 正常写回。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// tail_function = "finish"
// tail_function_calls = { off = 1, merged = 1 }
// assertion_failures = [[1, 0], [1, 1]]
// expect_rejections = [{ reason = "SymbolicAssertion", count = 0 }, { reason = "Assert", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x00" }, accesses = [], terminal = "assertion_failure" },
//   { input = [1, 1], values = { out_value = "#x00" }, accesses = [], terminal = "assertion_failure" },
// ]
// [[capability_xfails]]
// mode = "recursive"
// profile = "long"
// checks = { "expect_rejections.1" = "延后认证仍触发 SymbolicAssertion", expect_root_rejections = "根区域拒绝后退回普通执行" }
// [[capability_xfails]]
// mode = "flat"
// profile = "long"
// checks = { "expect_rejections.1" = "延后认证仍触发 SymbolicAssertion", expect_root_rejections = "根区域拒绝后退回普通执行" }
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
