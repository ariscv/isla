// --- TOML
// title = "逐轮写后读与循环寄存器后态"
// intent = "第 i 轮写 A=i、读 A 并写 B=A+1。最后读取 B，逐输入核对每轮读写的值和 A、B 的最终值。"
// inputs = { path_n = 2 }
// registers = ["A", "B"]
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "四种轮数在函数出口汇合，仍可逐输入读取实际执行各轮的结果。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x01", A = "#x00", B = "#x01" }, accesses = [{ register = "A", operation = "write", data = "#x00" }, { register = "A", data = "#x00" }, { register = "B", operation = "write", data = "#x01" }, { register = "B", data = "#x01" }] },
//   { input = [1], values = { out_value = "#x02", A = "#x01", B = "#x02" }, accesses = [{ register = "A", operation = "write", data = "#x00" }, { register = "A", data = "#x00" }, { register = "B", operation = "write", data = "#x01" }, { register = "A", operation = "write", data = "#x01" }, { register = "A", data = "#x01" }, { register = "B", operation = "write", data = "#x02" }, { register = "B", data = "#x02" }] },
//   { input = [2], values = { out_value = "#x03", A = "#x02", B = "#x03" }, accesses = [{ register = "A", operation = "write", data = "#x00" }, { register = "A", data = "#x00" }, { register = "B", operation = "write", data = "#x01" }, { register = "A", operation = "write", data = "#x01" }, { register = "A", data = "#x01" }, { register = "B", operation = "write", data = "#x02" }, { register = "A", operation = "write", data = "#x02" }, { register = "A", data = "#x02" }, { register = "B", operation = "write", data = "#x03" }, { register = "B", data = "#x03" }] },
//   { input = [3], values = { out_value = "#x04", A = "#x03", B = "#x04" }, accesses = [{ register = "A", operation = "write", data = "#x00" }, { register = "A", data = "#x00" }, { register = "B", operation = "write", data = "#x01" }, { register = "A", operation = "write", data = "#x01" }, { register = "A", data = "#x01" }, { register = "B", operation = "write", data = "#x02" }, { register = "A", operation = "write", data = "#x02" }, { register = "A", data = "#x02" }, { register = "B", operation = "write", data = "#x03" }, { register = "A", operation = "write", data = "#x03" }, { register = "A", data = "#x03" }, { register = "B", operation = "write", data = "#x04" }, { register = "B", data = "#x04" }] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register A : bits(8)
register B : bits(8)
register path_n : bits(2)
register out_value : bits(8)

function rounds(n : bits(2)) -> bits(8) = {
  foreach (i from 0 to unsigned(n)) { // @fork choose-foreach-i @join resume-foreach-i
    A = get_slice_int(8, i, 0);
    B = A + 0x01;
  };
  B
}

function finish_value(v : bits(8)) -> bits(8) = v

function prop(n : bits(2)) -> bool = {
  path_n = n;
  out_value = finish_value(rounds(n));
  true
}
