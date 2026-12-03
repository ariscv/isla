// --- TOML
// title = "观察仿射下标的寄存器写回"
// intent = "写回槽号为 4*n+i，逐输入检查两组寄存器后态，并记录交付符号项的 ITE 层数。"
// inputs = { path_n = 1 }
// observe = "C0"
// registers = ["C1", "C2", "C3", "C4", "C5", "C6", "C7"]
// expect_paths_unmerged = 1
// expect_paths_merged = 1
// must_merge = "两组槽号对应的执行路径在出口汇合。"
// expected_outcomes = [
//   { input = [0], values = { C0 = "#x00", C1 = "#x01", C2 = "#x02", C3 = "#x03", C4 = "#x14", C5 = "#x15", C6 = "#x16", C7 = "#x17" }, accesses = [] },
//   { input = [1], values = { C0 = "#x10", C1 = "#x11", C2 = "#x12", C3 = "#x13", C4 = "#x00", C5 = "#x01", C6 = "#x02", C7 = "#x03" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish", off = [["*"]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_n : bits(1)
register C0 : bits(8)
register C1 : bits(8)
register C2 : bits(8)
register C3 : bits(8)
register C4 : bits(8)
register C5 : bits(8)
register C6 : bits(8)
register C7 : bits(8)

let bank : vector(8, dec, register(bits(8))) = [ref C7, ref C6, ref C5, ref C4, ref C3, ref C2, ref C1, ref C0]
val bank_write = monadic "write_register_from_vector" : (int, bits(8), vector(8, dec, register(bits(8)))) -> unit

function write_cfg(n : bits(1)) -> unit = {
  foreach (i from 0 to 3) { // @fork choose-foreach-i @join resume-foreach-i
    bank_write(4*unsigned(n) + i, get_slice_int(8, i, 0), bank)
  }
}

function finish() -> unit = ()

function prop(n : bits(1)) -> bool = {
  path_n = n;
  C0 = 0x10;
  C1 = 0x11;
  C2 = 0x12;
  C3 = 0x13;
  C4 = 0x14;
  C5 = 0x15;
  C6 = 0x16;
  C7 = 0x17;
  write_cfg(n);
  finish();
  true
}
