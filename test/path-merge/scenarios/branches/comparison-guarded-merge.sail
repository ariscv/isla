// --- TOML
//
// title = "位向量比较作为区域入口守卫"
// intent = "比较的布尔结果只由一处分支读取。两臂都可达，分别写入预期值并汇合。"
// inputs = { path_x = 1, path_flags = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// report_native_checks = { line = 33, count = 0 }
// path_merge = { defer_exit_check = true }
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x12" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#x34" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#x12" }, accesses = [] },
//   { input = [1, 1], values = { out_value = "#x12" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_join_caller", off = [[[0, 1]], [[0, 0], [1, 0], [1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register path_flags : bits(1)
register out_value : bits(8)

function probe_join_caller() -> unit = ()

function prop(x : bits(1), flags : bits(1)) -> bool = {
  path_x = x;
  path_flags = flags;
  let updated = or_vec(x, flags);
  let changed = x != updated;
  let joined = if changed then 0x34 else 0x12; // @fork choose-joined-changed
  probe_join_caller(); // @join resume-probe-join-caller
  out_value = joined;
  true
}
