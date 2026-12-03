// --- TOML
// title = "分支调用无正常返回的函数"
// # 推演进入不返回的调用前触发 RegionEscaped。合并区域应将 halt 的退出单独交付。
// intent = "x=1 调用 halt 后退出，只有 x=0 正常到达公共尾段。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// expect_rejections = [{ reason = "NoJoin", count = 0 }, { reason = "RegionEscaped", count = 0 }, { reason = "Exit", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1], values = { out_value = "#x00" }, accesses = [], terminal = "exit" },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]]], merged = [[[0]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(1)
register out_value : bits(8)

function finish(value : bits(8)) -> bool = {
  out_value = value;
  true
}

function halt() -> unit = exit() // @leaf finish-halt-exit

function prop(x : bits(1)) -> bool = {
  path_x = x;
  out_value = 0x00;
  if x == 0b1 then halt(); // @fork choose-x-b1
  finish(if x == 0b0 then 0xA1 else 0xB2) // @fork choose-finish-x @join resume-finish-x
}
