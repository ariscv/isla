// --- TOML
// sequential_ram = true
// title = "译址 Err 提前返回，Ok 臂按符号写宽写内存"
// intent = "模仿 vmem_write_addr：match 译址结果，Err 直接返回错误码，Ok 写内存后返回成功。译址失败与成功的三种写宽共用 write 返回后的赋值。"
// inputs = { path_x = 2, path_mode = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "提前返回与写内存在函数出口汇合；写事件带守卫，错误码与成功值由守卫选择。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1000", bytes = 1, data = "0xef" }] },
//   { input = [0, 1], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1000", bytes = 2, data = "0xcdef" }] },
//   { input = [0, 2], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1000", bytes = 4, data = "0x89abcdef" }] },
//   { input = [0, 3], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1000", bytes = 4, data = "0x89abcdef" }] },
//   { input = [1, 0], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1001", bytes = 1, data = "0xef" }] },
//   { input = [1, 1], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1001", bytes = 2, data = "0xcdef" }] },
//   { input = [1, 2], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1001", bytes = 4, data = "0x89abcdef" }] },
//   { input = [1, 3], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1001", bytes = 4, data = "0x89abcdef" }] },
//   { input = [2, 0], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1002", bytes = 1, data = "0xef" }] },
//   { input = [2, 1], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1002", bytes = 2, data = "0xcdef" }] },
//   { input = [2, 2], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1002", bytes = 4, data = "0x89abcdef" }] },
//   { input = [2, 3], values = { out_value = "#b00" }, accesses = [{ operation = "write", address = "0x1002", bytes = 4, data = "0x89abcdef" }] },
//   { input = [3, 0], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3, 1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3, 2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3, 3], values = { out_value = "#b01" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "finish_value", off = [[[3, 0], [3, 1], [3, 2], [3, 3]], [[0, 0], [1, 0], [2, 0]], [[0, 1], [1, 1], [2, 1]], [[0, 2], [0, 3], [1, 2], [1, 3], [2, 2], [2, 3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4}. (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool
union translation = { TOk : bits(64), TErr : bits(2) }
register path_x : bits(2)
register path_mode : bits(2)
register out_value : bits(2)

function translate(x : bits(2)) -> translation =
  if x == 0b11 then TErr(0b01) else TOk(0x0000000000001000 + sail_zero_extend(x, 64)) // @fork choose-x-b11

function width_of(m : bits(2)) -> {1, 2, 4} =
  if m == 0b00 then 1 else if m == 0b01 then 2 else 4 // @fork choose-m-b00 @fork choose-m-b00-2

function write(x : bits(2), m : bits(2)) -> bits(2) = {
  match translate(x) {
    TErr(e) => return e, // @fork choose-terr-e
    TOk(pa) => {
      let 'w = width_of(m); // @fork choose-w-width-of @join resume-w-width-of
      let _ = store((), 64, pa, w, 0x89ABCDEF[8 * w - 1 .. 0]); // @fork choose-store-pa @fork choose-store-pa-2 @join resume-store-pa @join resume-store-pa-2
      0b00
    }
  }
}

function finish_value(value : bits(2)) -> bits(2) = value

function prop(x : bits(2), m : bits(2)) -> bool = {
  path_x = x;
  path_mode = m;
  out_value = finish_value(write(x, m));
  out_value == (if x == 0b11 then 0b01 else 0b00) // @fork choose-out-value-x @join resume-out-value-x
}
