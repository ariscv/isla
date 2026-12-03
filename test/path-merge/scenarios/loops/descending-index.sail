// --- TOML
// title = "层号递减时的组合下标"
// intent = "循环轮号依次为 1、0。每轮按 (start+i-1)*stride+1 取一位，第一次取的位成为高位。两轮结束后只核对一次结果。"
// inputs = { path_mode = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "循环次数一致，按下标分别读取字符串并保留各自守卫。"
// loop_entries = [{ function = "round_level", arg = 0, values = [1, 0] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b01" }, accesses = [{ operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b01" }] },
//   { input = [1], values = { out_value = "#b00" }, accesses = [{ operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b00" }] },
//   { input = [2], values = { out_value = "#b11" }, accesses = [{ operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b01" }, { operation = "write", register = "out_value", data = "#b11" }] },
//   { input = [3], values = { out_value = "#b01" }, accesses = [{ operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b00" }, { operation = "write", register = "out_value", data = "#b01" }] },
// ]
// join_probes = [
//   { probe = "check_result", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>
register path_mode : bits(2)
register out_value : bits(2)
function check_result(m : bits(2)) -> bool = {
  let expected = sail_shiftright(0x71, unsigned(m) * 2);
  out_value == expected[1 .. 0]
}

function round_level(i : range(0, 1), start : range(1, 2)) -> range(0, 2) =
  start + i - 1 // @fork choose-start-i @join resume-start-i

function prop(m : bits(2)) -> bool = {
  path_mode = m;
  let 'start = if m[0 .. 0] == 0b0 then 1 else 2; // @fork choose-start-m @join resume-start-m
  let 'stride = if m[1 .. 1] == 0b0 then 2 else 3; // @fork choose-stride-m @join resume-stride-m
  let data : vector(8, string) = ["clear", "set", "clear", "set", "clear", "set", "set", "clear"];
  out_value = 0b00;
  foreach (i from 1 downto 0) {
    let 'level = round_level(i, start);
    let bit = if data[level * stride + 1] == "set" then 0b1 else 0b0; // @fork choose-bit-data @fork choose-bit-data-2 @fork choose-bit-data-3 @join resume-bit-data @join resume-bit-data-2
    out_value = out_value[0 .. 0] @ bit; // @join resume-out-value-out-value
  };
  check_result(m)
}
