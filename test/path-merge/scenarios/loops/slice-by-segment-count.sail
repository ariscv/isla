// --- TOML
// title = "按段数拆片的循环切片"
// intent = "按地址位选择一段或两段，每片的循环下标给出具体的写入切片端点。"
// inputs = { path_addr = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "两个段数在写回结果处汇合。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x0001" }, accesses = [] },
//   { input = [1], values = { out_value = "#x0201" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_addr : bits(1)
register out_value : bits(16)

function gather(addr : bits(1)) -> unit = {
  let n : range(1, 2) = if addr == 0b0 then 1 else 2; // @fork choose-n-range
  var r : bits(16) = 0x0000; // @join resume-r-x0000
  foreach (i from 0 to n - 1) { // @fork choose-foreach-i @fork choose-foreach-i-2 @join resume-foreach-i @join resume-foreach-i-2
    r[i*8+7 .. i*8] = get_slice_int(8, i + 1, 0)
  };
  out_value = r
}

function finish() -> unit = ()

function prop(addr : bits(1)) -> bool = {
  path_addr = addr;
  gather(addr);
  finish();
  true
}
