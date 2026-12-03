// --- TOML
// title = "按寄存器组下标拆片，三轮读写共用一个选择"
// intent = "每轮只更新下标选中的槽。同一槽的两种增量在轮内汇合。"
// inputs = { path_index = 2, path_data = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// registers = ["R0", "R1", "R2", "R3"]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x13", R0 = "#x13", R1 = "#x20", R2 = "#x30", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R0", data = "#x10" }, { register = "R0", data = "#x11", operation = "write" },
//     { register = "R0", data = "#x11" }, { register = "R0", data = "#x12", operation = "write" },
//     { register = "R0", data = "#x12" }, { register = "R0", data = "#x13", operation = "write" },
//     { register = "R0", data = "#x13" },
//   ] },
//   { input = [0, 1], values = { out_value = "#x16", R0 = "#x16", R1 = "#x20", R2 = "#x30", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R0", data = "#x10" }, { register = "R0", data = "#x12", operation = "write" },
//     { register = "R0", data = "#x12" }, { register = "R0", data = "#x14", operation = "write" },
//     { register = "R0", data = "#x14" }, { register = "R0", data = "#x16", operation = "write" },
//     { register = "R0", data = "#x16" },
//   ] },
//   { input = [1, 0], values = { out_value = "#x23", R0 = "#x10", R1 = "#x23", R2 = "#x30", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R1", data = "#x20" }, { register = "R1", data = "#x21", operation = "write" },
//     { register = "R1", data = "#x21" }, { register = "R1", data = "#x22", operation = "write" },
//     { register = "R1", data = "#x22" }, { register = "R1", data = "#x23", operation = "write" },
//     { register = "R1", data = "#x23" },
//   ] },
//   { input = [1, 1], values = { out_value = "#x26", R0 = "#x10", R1 = "#x26", R2 = "#x30", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R1", data = "#x20" }, { register = "R1", data = "#x22", operation = "write" },
//     { register = "R1", data = "#x22" }, { register = "R1", data = "#x24", operation = "write" },
//     { register = "R1", data = "#x24" }, { register = "R1", data = "#x26", operation = "write" },
//     { register = "R1", data = "#x26" },
//   ] },
//   { input = [2, 0], values = { out_value = "#x33", R0 = "#x10", R1 = "#x20", R2 = "#x33", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R2", data = "#x30" }, { register = "R2", data = "#x31", operation = "write" },
//     { register = "R2", data = "#x31" }, { register = "R2", data = "#x32", operation = "write" },
//     { register = "R2", data = "#x32" }, { register = "R2", data = "#x33", operation = "write" },
//     { register = "R2", data = "#x33" },
//   ] },
//   { input = [2, 1], values = { out_value = "#x36", R0 = "#x10", R1 = "#x20", R2 = "#x36", R3 = "#x40" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R2", data = "#x30" }, { register = "R2", data = "#x32", operation = "write" },
//     { register = "R2", data = "#x32" }, { register = "R2", data = "#x34", operation = "write" },
//     { register = "R2", data = "#x34" }, { register = "R2", data = "#x36", operation = "write" },
//     { register = "R2", data = "#x36" },
//   ] },
//   { input = [3, 0], values = { out_value = "#x43", R0 = "#x10", R1 = "#x20", R2 = "#x30", R3 = "#x43" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R3", data = "#x40" }, { register = "R3", data = "#x41", operation = "write" },
//     { register = "R3", data = "#x41" }, { register = "R3", data = "#x42", operation = "write" },
//     { register = "R3", data = "#x42" }, { register = "R3", data = "#x43", operation = "write" },
//     { register = "R3", data = "#x43" },
//   ] },
//   { input = [3, 1], values = { out_value = "#x46", R0 = "#x10", R1 = "#x20", R2 = "#x30", R3 = "#x46" }, accesses = [
//     { register = "R0", data = "#x10", operation = "write" }, { register = "R1", data = "#x20", operation = "write" },
//     { register = "R2", data = "#x30", operation = "write" }, { register = "R3", data = "#x40", operation = "write" },
//     { register = "R3", data = "#x40" }, { register = "R3", data = "#x42", operation = "write" },
//     { register = "R3", data = "#x42" }, { register = "R3", data = "#x44", operation = "write" },
//     { register = "R3", data = "#x44" }, { register = "R3", data = "#x46", operation = "write" },
//     { register = "R3", data = "#x46" },
//   ] },
// ]
// join_probes = [
//   { probe = "round_written", off = [[[0,0],[1,0],[2,0],[3,0]], [[0,1],[1,1],[2,1],[3,1]], [[0,0],[1,0],[2,0],[3,0]], [[0,1],[1,1],[2,1],[3,1]], [[0,0],[1,0],[2,0],[3,0]], [[0,1],[1,1],[2,1],[3,1]]], merged = [[[0,0],[0,1]], [[1,0],[1,1]], [[2,0],[2,1]], [[3,0],[3,1]], [[0,0],[0,1]], [[1,0],[1,1]], [[2,0],[2,1]], [[3,0],[3,1]], [[0,0],[0,1]], [[1,0],[1,1]], [[2,0],[2,1]], [[3,0],[3,1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_index : bits(2)
register path_data : bits(1)
register out_value : bits(8)
register R0 : bits(8)
register R1 : bits(8)
register R2 : bits(8)
register R3 : bits(8)

let bank : vector(4, dec, register(bits(8))) = [ref R3, ref R2, ref R1, ref R0]
val bank_read = monadic "read_register_from_vector" : (int, vector(4, dec, register(bits(8)))) -> bits(8)
val bank_write = monadic "write_register_from_vector" : (int, bits(8), vector(4, dec, register(bits(8)))) -> unit

function round_written() -> unit = ()

function prop(idx : bits(2), data : bits(1)) -> bool = {
  path_index = idx;
  path_data = data;
  R0 = 0x10;
  R1 = 0x20;
  R2 = 0x30;
  R3 = 0x40;
  let slot = unsigned(idx);
  foreach (i from 0 to 2) { // @fork choose-foreach-i @fork choose-foreach-i-2 @join resume-foreach-i
    let value = bank_read(slot, bank);
    let updated = if data == 0b0 then value + 0x01 else value + 0x02; // @fork choose-updated-data
    bank_write(slot, updated, bank); // @join resume-bank-write-slot
    round_written()
  };
  out_value = bank_read(slot, bank); // @fork choose-out-value-bank-read @join resume-out-value-bank-read
  true
}
