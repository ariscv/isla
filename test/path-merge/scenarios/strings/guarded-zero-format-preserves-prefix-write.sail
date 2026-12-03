// --- TOML
// title = "内层汇合后格式化已约束的符号位，整体合并为一条路径"
// intent = "a=0 臂先汇合由 b 选择的值并写入 prefix_value，随后格式化已被守卫约束为 0 的 a。符号字符串让格式化不再要求具体值，四个输入在调用方续接前合为一条路径，check_result 只执行一次。"
// # 原期望要求格式化触发 UnknownDeferredMode 并保留两条路径；按“全部能合并”原则（2026-12-01 用户确认），格式化支持符号值后不再拒绝，期望改为一条路径。逐输入结果不变。
// inputs = { path_a = 1, path_b = 1 }
// registers = ["prefix_value"]
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "四个输入共用一条完成路径，prefix_value 与 out_value 按输入带守卫保留。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0", prefix_value = "#b0" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#b1", prefix_value = "#b1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#b1", prefix_value = "#b1" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#b1", prefix_value = "#b1" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "check_result", off = [[[0, 0]], [[0, 1]], [[1, 0], [1, 1]]], merged = [["*"]] },
//   { probe = "probe_join_inner", off = [[[0, 0]], [[0, 1]]], merged = [[[0, 0], [0, 1]]] },
// ]
// path_merge = { defer_exit_check = true, partial_commit_deferred_mode = true, partial_commit_prefix = true }
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_b : bits(1)
register prefix_value : bits(1)
register out_value : bits(1)

function check_result(a : bits(1), b : bits(1)) -> bool = out_value == or_vec(a, b)

function probe_join_inner() -> unit = ()

function prop(a : bits(1), b : bits(1)) -> bool = {
  path_a = a;
  path_b = b;
  var r : bits(1) = 0b0;
  if a == 0b0 then { // @fork choose-a-b0
    if b == 0b0 then { r = 0b0 } else { r = 0b1 }; // @fork choose-b-b0
    probe_join_inner(); // @join resume-probe-join-inner
    prefix_value = r;
    // 当前守卫已将 a 约束为 0；普通执行可证明格式化操作只有一个结果。
    let text = bits_str(a);
    out_value = if text == bits_str(0b0) then r else not_vec(r)
  } else {
    prefix_value = 0b1;
    out_value = 0b1
  };
  check_result(a, b) // @join resume-check-result-a
}
