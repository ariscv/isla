// --- TOML
// title = "死臂的负指数与同名局部变量不能污染寄存器"
// intent = "高位置位时跳过负指数运算，高位为零时只更新局部 R。两臂各读一次全局 R。"
// inputs = { path_x = 2 }
// registers = ["R"]
// register_reads = { R = 1 }
// assertion_inputs = []
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x23", R = "#x20" }, accesses = [{ register = "R", operation = "write", data = "#x20" }, { register = "R", data = "#x20" }] },
//   { input = [1], values = { out_value = "#x23", R = "#x20" }, accesses = [{ register = "R", operation = "write", data = "#x20" }, { register = "R", data = "#x20" }] },
//   { input = [2], values = { out_value = "#x20", R = "#x20" }, accesses = [{ register = "R", operation = "write", data = "#x20" }, { register = "R", data = "#x20" }] },
//   { input = [3], values = { out_value = "#x20", R = "#x20" }, accesses = [{ register = "R", operation = "write", data = "#x20" }, { register = "R", data = "#x20" }] },
// ]
// join_probes = [
//   { probe = "probe_join_safe", off = [[[0], [1]], [[2], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_x : bits(2)
register out_value : bits(8)

function probe_join_safe() -> unit = ()

function guarded(x : bits(2), exponent : int) -> bool =
  if x[1] == bitzero then pow2(exponent) == 1 else true

// Sail 禁止在寄存器声明后绑定同名局部变量。先声明读取接口，保留两种 R 的作用域。
// 局部变量在 IR 中会改名，形参 R 和全局寄存器则都保留为 zR。
val read_R : unit -> bits(8)
function increment(R : bits(8)) -> bits(8) = add_bits(R, 0x01)

function choose(x : bits(2)) -> bits(8) =
  if x[1] == bitone then { // @fork choose-x
    if guarded(x, -1) then read_R() else 0x00
  } else {
    var R : bits(8) = read_R();
    R = add_bits(R, 0x02);
    increment(R)
  }

register R : bits(8)
function read_R() = R

function prop(x : bits(2)) -> bool = {
  path_x = x;
  R = 0x20;
  let result = choose(x);
  probe_join_safe();
  out_value = result;
  true
}
