// --- TOML
// title = "跨轮 TOR 前址依赖与逐条目早退"
// intent = "三轮分别选择条目模式。第一轮在 OFF 与 MATCH 间切换，后两轮在 OFF 与 TOR 间切换。第二轮即使关闭，其地址仍成为第三轮 TOR 的下界。请求跨过下界时部分匹配早退，完整命中经权限分支早退，扫描耗尽走公共后继。"
// inputs = { in_outer = 1, in_first = 1, in_second = 1, in_third = 1, in_perm = 1 }
// observe = "out_r"
// must_merge = "外层两臂各扫描一次，全部正常输入须由同一条路径到达 probe_after_scan。"
// expected_outcomes = [
//   { input = [0, 0, 0, 0, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [0, 0, 0, 0, 1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [0, 0, 0, 1, 0], values = { out_r = "#xe2" }, accesses = [] },
//   { input = [0, 0, 0, 1, 1], values = { out_r = "#xe2" }, accesses = [] },
//   { input = [0, 0, 1, 0, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [0, 0, 1, 0, 1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [0, 0, 1, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 0, 1, 1, 1], values = { out_r = "#x12" }, accesses = [] },
//   { input = [0, 1, 0, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 1, 0, 0, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [0, 1, 0, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 1, 0, 1, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [0, 1, 1, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 1, 1, 0, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [0, 1, 1, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [0, 1, 1, 1, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [1, 0, 0, 0, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [1, 0, 0, 0, 1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [1, 0, 0, 1, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [1, 0, 0, 1, 1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [1, 0, 1, 0, 0], values = { out_r = "#xff" }, accesses = [] },
//   { input = [1, 0, 1, 0, 1], values = { out_r = "#x01" }, accesses = [] },
//   { input = [1, 0, 1, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 0, 1, 1, 1], values = { out_r = "#x12" }, accesses = [] },
//   { input = [1, 1, 0, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 1, 0, 0, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [1, 1, 0, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 1, 0, 1, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [1, 1, 1, 0, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 1, 1, 0, 1], values = { out_r = "#x10" }, accesses = [] },
//   { input = [1, 1, 1, 1, 0], values = { out_r = "#xf0" }, accesses = [] },
//   { input = [1, 1, 1, 1, 1], values = { out_r = "#x10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_after_scan", off = [[[0, 0, 0, 0, 0]], [[0, 0, 0, 0, 1]], [[0, 0, 0, 1, 0], [0, 0, 0, 1, 1]], [[0, 0, 1, 0, 0]], [[0, 0, 1, 0, 1]], [[0, 0, 1, 1, 0]], [[0, 0, 1, 1, 1]], [[0, 1, 0, 0, 0], [0, 1, 0, 1, 0], [0, 1, 1, 0, 0], [0, 1, 1, 1, 0]], [[0, 1, 0, 0, 1], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 1]], [[1, 0, 0, 0, 0]], [[1, 0, 0, 0, 1]], [[1, 0, 0, 1, 0]], [[1, 0, 0, 1, 1]], [[1, 0, 1, 0, 0]], [[1, 0, 1, 0, 1]], [[1, 0, 1, 1, 0]], [[1, 0, 1, 1, 1]], [[1, 1, 0, 0, 0], [1, 1, 0, 1, 0], [1, 1, 1, 0, 0], [1, 1, 1, 1, 0]], [[1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

enum ScanResult = { ScanNoMatch, ScanPartial, ScanMatch }

register in_outer : bits(1)
register in_first : bits(1)
register in_second : bits(1)
register in_third : bits(1)
register in_perm : bits(1)
register out_r : bits(8)

function probe_after_scan(v : bits(8)) -> unit = { out_r = v }

function match_tor(prev_addr : int, addr : int) -> ScanResult =
  if (prev_addr >= addr) | (prev_addr >= 6) | (addr <= 4) then ScanNoMatch // @fork choose-prev-addr-addr @fork choose-prev-addr-addr-2 @join resume-prev-addr-addr
  else if (prev_addr <= 4) & (addr >= 6) then ScanMatch // @fork choose-prev-addr-addr-3 @fork choose-prev-addr-addr-4 @join resume-prev-addr-addr-2
  else ScanPartial

function scan_loop(first : bits(1), second : bits(1), third : bits(1), perm : bits(1), salt : bits(1)) -> bits(8) = {
  var prev_addr : int = 0;
  foreach (i from 0 to 2) {
    let addr = if i == 0 then 2 else if i == 1 then {
      if second == 0b1 then 4 else if salt == 0b0 then 5 else 6 // @fork choose-second-b1
    } else 6;
    let result = if i == 0 then { // @join resume-result-i
      if first == 0b1 then ScanMatch else ScanNoMatch // @fork choose-first-b1
    } else {
      let mode = if i == 1 then second else third;
      if mode == 0b1 then match_tor(prev_addr, addr) else ScanNoMatch // @fork choose-mode-b1
    };
    match result { // @join resume-result
      ScanNoMatch => { prev_addr = addr }, // @fork choose-scannomatch-prev-addr @fork choose-scannomatch-prev-addr-2 @join resume-scannomatch-prev-addr
      ScanPartial => return 0xe2, // @fork choose-scanpartial-xe2
      ScanMatch => return (if perm == 0b0 then 0xf0 // @fork choose-scanmatch-perm
                           else if i == 0 then 0x10 else 0x12),
    }
  };
  if perm == 0b1 then 0x01 else 0xff // @fork choose-perm-b1
}

function prop(outer : bits(1), first : bits(1), second : bits(1), third : bits(1), perm : bits(1)) -> bool = {
  in_outer = outer;
  in_first = first;
  in_second = second;
  in_third = third;
  in_perm = perm;
  let v : bits(8) = if outer == 0b0 then scan_loop(first, second, third, perm, 0b0) // @fork choose-v-outer
                    else scan_loop(first, second, third, perm, 0b1);
  probe_after_scan(v); // @join resume-probe-after-scan-v
  true
}
