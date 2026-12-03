// --- TOML
// sequential_ram = true
// title = "四轮“检查→写→读表”，任一轮检查失败即退出：每轮守卫精确包含前轮检查"
// intent = "模仿 STORE 写根的逐段 PMP 检查、写入与后段页表读。每轮先在 step 中用四项符号配置检查地址，成功写一个字节，失败不写。调用方失败即返回，成功才读表，并用读值计算下一轮地址。每轮入口守卫只合取已经通过的 path_cfg 位检查。四次可能的失败和走满四轮的出口共用写回。"
// inputs = { path_cfg = 4 }
// expect_paths_unmerged = 5
// expect_paths_merged = 1
// symbolic_loop_decisions = 0
// decided_read_ite_refs = 0
// must_merge = "step 的成功和失败汇合。rounds 的四个失败出口与成功出口也汇合，写事件带守卫。"
// must_not_merge = "成功继续的一侧不携带“前轮失败”一侧的合并选择。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b000" }, accesses = [] },
//   { input = [1], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [2], values = { out_value = "#b000" }, accesses = [] },
//   { input = [3], values = { out_value = "#b010" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8001", bytes = 1, data = "0x02" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [4], values = { out_value = "#b000" }, accesses = [] },
//   { input = [5], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [6], values = { out_value = "#b000" }, accesses = [] },
//   { input = [7], values = { out_value = "#b011" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8001", bytes = 1, data = "0x02" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8002", bytes = 1, data = "0x03" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [8], values = { out_value = "#b000" }, accesses = [] },
//   { input = [9], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [10], values = { out_value = "#b000" }, accesses = [] },
//   { input = [11], values = { out_value = "#b010" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8001", bytes = 1, data = "0x02" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [12], values = { out_value = "#b000" }, accesses = [] },
//   { input = [13], values = { out_value = "#b001" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
//   { input = [14], values = { out_value = "#b000" }, accesses = [] },
//   { input = [15], values = { out_value = "#b100" }, accesses = [{ operation = "write", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8001", bytes = 1, data = "0x02" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8002", bytes = 1, data = "0x03" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }, { operation = "write", address = "0x8003", bytes = 1, data = "0x04" }, { operation = "read", address = "0x8000", bytes = 1, data = "0x01" }] },
// ]
//
// join_probes = [
//   { probe = "finish_value", off = [[[0], [2], [4], [6], [8], [10], [12], [14]], [[1], [5], [9], [13]], [[3], [11]], [[7]], [[15]]], merged = [["*"]] },
//   { probe = "step", off = [["*"], [[1], [3], [5], [7], [9], [11], [13], [15]], [[3], [7], [11], [15]], [[7], [15]]], merged = [["*"], [[1], [3], [5], [7], [9], [11], [13], [15]], [[3], [7], [11], [15]], [[7], [15]]] },
// ]
// [round_guard]
// function = "step"
// arg = 0
// input = "path_cfg"
// rounds = [{ value = 0, bits = [] }, { value = 1, bits = [0] },
//           { value = 2, bits = [0, 1] }, { value = 3, bits = [0, 1, 2], shared_bits = [0, 1] }]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_cfg : bits(4)
register out_value : bits(3)

function check(addr : bits(64)) -> bool = {
  foreach (j from 0 to 3) {
    if addr[1 .. 0] == get_slice_int(2, j, 0) & path_cfg[j] == bitone then return true // @fork choose-addr-get-slice-int
  };
  false
}

function step(i : range(0, 3), addr : bits(64)) -> bool =
  if check(addr) then { // @fork choose-check-addr
    let _ = store((), 64, addr, 1, get_slice_int(8, i + 1, 0));
    true
  } else false

function rounds() -> bits(3) = {
  var addr : bits(64) = 0x0000000000008000;
  foreach (i from 0 to 3) {
    if not_bool(step(i, addr)) then return get_slice_int(3, i, 0); // @fork choose-not-bool-step
    let entry = load((), 64, 0x0000000000008000, 1);
    addr = addr + sail_zero_extend(entry, 64)
  };
  0b100
}

function finish_value(value : bits(3)) -> bits(3) = value

function prop(cfg : bits(4)) -> bool = {
  path_cfg = cfg;
  out_value = finish_value(rounds());
  true
}
