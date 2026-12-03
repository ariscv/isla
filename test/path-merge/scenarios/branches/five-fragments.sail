// --- TOML
// sequential_ram = true
// reverse_region_ready = true
// title = "五个深浅不一、效应各异的片段在同一汇合点合为一组"
// intent = "三位输入走一棵深度为 2–3 的树，得到五个叶片段 {0}、{1}、{2,3}、{4,5}、{6,7}。叶片段的返回值各不相同，其中两片写 RAM、一片写寄存器。五片在同一汇合点合并后只推演一次尾段。正序和逆序就绪的结果完全一致。"
// inputs = { path_x = 3 }
// registers = ["R"]
// expect_paths_unmerged = 5
// expect_paths_merged = 1
// must_merge = "五个片段到达同一续点，差异只有返回值和带守卫的效应，应在汇合点合成一条路径，尾段只执行一次。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x10", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x10" }] },
//   { input = [1], values = { out_value = "#x21", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x21" }] },
//   { input = [2], values = { out_value = "#x32", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2000", bytes = 1, data = "0x32" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x32" }] },
//   { input = [3], values = { out_value = "#x32", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2000", bytes = 1, data = "0x32" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x32" }] },
//   { input = [4], values = { out_value = "#x43", R = "#x43" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", register = "R", data = "#x43" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x43" }] },
//   { input = [5], values = { out_value = "#x43", R = "#x43" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", register = "R", data = "#x43" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x43" }] },
//   { input = [6], values = { out_value = "#x54", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2001", bytes = 1, data = "0x54" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x54" }] },
//   { input = [7], values = { out_value = "#x54", R = "#xa5" }, accesses = [{ operation = "write", register = "R", data = "#xa5" }, { operation = "write", address = "0x2001", bytes = 1, data = "0x54" }, { operation = "write", address = "0x2002", bytes = 1, data = "0x54" }] },
// ]
// join_probes = [
//   { probe = "join_tail", off = [[[0]], [[1]], [[2], [3]], [[4], [5]], [[6], [7]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
register path_x : bits(3)
register R : bits(8)
register out_value : bits(8)

// 汇合点之后的续接：写一笔公共 RAM 并返回，用于计数尾段推演次数。
function join_tail(v : bits(8)) -> bits(8) = {
  let _ = store((), 64, 0x0000000000002002, 1, v);
  v
}

function prop(x : bits(3)) -> bool = {
  path_x = x;
  R = 0xA5;
  let v : bits(8) =
    if x[2 .. 2] == 0b0 then { // @fork choose-x-b0
      if x[1 .. 1] == 0b0 then { // @fork choose-x-b0-2
        if x[0 .. 0] == 0b0 then 0x10 else 0x21 // @fork choose-x-b0-3
      } else {
        let _ = store((), 64, 0x0000000000002000, 1, 0x32);
        0x32
      }
    } else {
      if x[1 .. 1] == 0b0 then { // @fork choose-x-b0-4
        R = 0x43;
        0x43
      } else {
        let _ = store((), 64, 0x0000000000002001, 1, 0x54);
        0x54
      }
    };
  out_value = join_tail(v); // @join resume-out-value-join-tail
  out_value == (if x[2 .. 2] == 0b0 then (if x[1 .. 1] == 0b0 then (if x[0 .. 0] == 0b0 then 0x10 else 0x21) else 0x32) // @fork choose-out-value-x @fork choose-out-value-x-2 @fork choose-out-value-x-3 @join resume-out-value-x
                else (if x[1 .. 1] == 0b0 then 0x43 else 0x54)) // @fork choose-x-b0-5
}
