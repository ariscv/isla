// --- TOML
// title = "汇合内层分支后退出"
// # 内层前缀已汇合，随后仍因 Exit 拒绝。合并区域应保留前缀并直接交付退出叶。
// intent = "x=1 保留内层按 y 选择的退出前写入。x=0 正常进入公共尾段。"
// inputs = { path_x = 1, path_y = 1 }
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// expect_rejections = [{ reason = "Exit", count = 0 }]
// expect_root_rejections = 0
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [0, 1], values = { out_value = "#xa1" }, accesses = [] },
//   { input = [1, 0], values = { out_value = "#xb2" }, accesses = [], terminal = "exit" },
//   { input = [1, 1], values = { out_value = "#xc3" }, accesses = [], terminal = "exit" },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0, 0], [0, 1]]], merged = [[[0, 0], [0, 1]]] },
//   { probe = "probe_join_inner", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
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


function probe_join_inner() -> unit = ()

function prop(x : bits(1), y : bits(1)) -> bool = {
  path_x = x;
  path_y = y;
  out_value = 0x00;
  let value = if x == 0b0 then 0xA1 else { // @fork choose-value-x
    let selected = if y == 0b0 then 0xB2 else 0xC3; // @fork choose-selected-y
    probe_join_inner(); // @join resume-probe-join-inner
    out_value = selected;
    exit() // @leaf finish-exit
  };
  finish(value)
}
