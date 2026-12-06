// --- TOML
// title = "外层并行区域嵌套带早退循环折叠与轮内子臂合并（PMP 扫描并发形态）"
// intent = "模拟 pmpCheck 的核心并发结构：外层可合并分支两臂各自进入带 early return 的 foreach 扫描循环（触发 loop_iteration_fold），每轮由辅助函数直接返回两条分类谓词，循环按匹配、部分匹配和未匹配三种结果推进，并在命中时检查权限，同时覆盖早退与循环落空后继。"
// inputs = { in_outer = 1, in_mode = 2, in_perm = 1 }
// observe = "out_r"
// must_merge = "外层两臂与带早退循环体全部合并，最终仅 1 条路径到达公共后继。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 0, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [0, 1, 0], values = { out_r = "#xf1" }, accesses = [] },
//   { input = [0, 1, 1], values = { out_r = "#x11" }, accesses = [] },
//   { input = [0, 2, 0], values = { out_r = "#xf2" }, accesses = [] },
//   { input = [0, 2, 1], values = { out_r = "#x12" }, accesses = [] },
//   { input = [0, 3, 0], values = { out_r = "#xe0" }, accesses = [] },
//   { input = [0, 3, 1], values = { out_r = "#xe0" }, accesses = [] },
//   { input = [1, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 0, 1], values = { out_r = "#x11" }, accesses = [] },
//   { input = [1, 1, 0], values = { out_r = "#xf1" }, accesses = [] },
//   { input = [1, 1, 1], values = { out_r = "#x12" }, accesses = [] },
//   { input = [1, 2, 0], values = { out_r = "#xf2" }, accesses = [] },
//   { input = [1, 2, 1], values = { out_r = "#x13" }, accesses = [] },
//   { input = [1, 3, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [1, 3, 1], values = { out_r = "#x01" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_after_scan", off = [[[0, 0, 0]], [[0, 0, 1]], [[0, 1, 0]], [[0, 1, 1]], [[0, 2, 0]], [[0, 2, 1]], [[0, 3, 0], [0, 3, 1]], [[1, 0, 0]], [[1, 0, 1]], [[1, 1, 0]], [[1, 1, 1]], [[1, 2, 0]], [[1, 2, 1]], [[1, 3, 0]], [[1, 3, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_outer : bits(1)
register in_mode : bits(2)
register in_perm : bits(1)
register out_r : bits(8)

function probe_after_scan(v : bits(8)) -> unit = { out_r = v }

function idx_bits(i : int) -> bits(8) =
  if i == 0 then 0x00 else if i == 1 then 0x01 else 0x02

function scan_entry(i : int, mode : bits(2), salt : bits(1)) -> (bool, bool) =
  (mode == (if i == 0 then 0b00 else if i == 1 then 0b01 else 0b10), (mode == 0b11) & (i == 1) & (salt == 0b0)) // @fork choose-mode-i @join resume-mode-i

function scan_loop(mode : bits(2), perm : bits(1), salt : bits(1)) -> bits(8) = {
  let salt8 : bits(8) = sail_zero_extend(salt, 8);
  foreach (i from 0 to 2) {
    let (matches, partial) = scan_entry(i, mode, salt);
    if matches then // @fork choose-matches
      return (if perm == 0b1 then (0x10 + idx_bits(i) + salt8) else (0xf0 + idx_bits(i))) // @fork choose-perm-b1
    else if partial then // @fork choose-partial
      return (0xe0 + salt8)
  };
  if perm == 0b1 then 0x01 else 0xff // @fork choose-perm-b1-2
}

function prop(outer : bits(1), mode : bits(2), perm : bits(1)) -> bool = {
  in_outer = outer;
  in_mode = mode;
  in_perm = perm;
  let v : bits(8) = if outer == 0b0 then scan_loop(mode, perm, 0b0) else scan_loop(mode, perm, 0b1); // @fork choose-v-outer
  probe_after_scan(v); // @join resume-probe-after-scan-v
  true
}
