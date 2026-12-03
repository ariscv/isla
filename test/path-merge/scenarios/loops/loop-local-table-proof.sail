// --- TOML
// title = "各轮独立的表读与有限比较"
// intent = "段数位选择 2／4 轮，四位表输入逐位初始化四个字节。每轮读自己对应的字节，累加 1 或 3。写回前应汇合两个段数的结果。"
// sequential_ram = true
// inputs = { path_t = 1, path_x = 4 }
// expect_paths_unmerged = 20
// expect_paths_merged = 1
// must_merge = "两个计数片的正常返回在相同的尾段写回。"
// must_not_merge = "循环体内分开保留 2 轮与 4 轮，按各轮读取对应字节。"
// path_merge = { defer_exit_check = true, partial_commit_deferred_mode = true }
// assertion_inputs = []
// join_probes = [
//   { probe = "probe_join_after_loop", off = [[[0, 0], [0, 4], [0, 8], [0, 12]], [[0, 1], [0, 5], [0, 9], [0, 13]], [[0, 2], [0, 6], [0, 10], [0, 14]], [[0, 3], [0, 7], [0, 11], [0, 15]], [[1, 0]], [[1, 1]], [[1, 2]], [[1, 3]], [[1, 4]], [[1, 5]], [[1, 6]], [[1, 7]], [[1, 8]], [[1, 9]], [[1, 10]], [[1, 11]], [[1, 12]], [[1, 13]], [[1, 14]], [[1, 15]]], merged = [["*"]] },
//   { probe = "probe_join_caller", off = [[[0, 0], [0, 4], [0, 8], [0, 12]], [[0, 1], [0, 5], [0, 9], [0, 13]], [[0, 2], [0, 6], [0, 10], [0, 14]], [[0, 3], [0, 7], [0, 11], [0, 15]], [[1, 0]], [[1, 1]], [[1, 2]], [[1, 3]], [[1, 4]], [[1, 5]], [[1, 6]], [[1, 7]], [[1, 8]], [[1, 9]], [[1, 10]], [[1, 11]], [[1, 12]], [[1, 13]], [[1, 14]], [[1, 15]]], merged = [["*"]] },
// ]
// long_merged = { paths = 1 }
// refutation_windows = [[1], [1], [1], [1]]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x2" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }] },
//   { input = [0, 1], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }] },
//   { input = [0, 2], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }] },
//   { input = [0, 3], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }] },
//   { input = [0, 4], values = { out_value = "#x2" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }] },
//   { input = [0, 5], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }] },
//   { input = [0, 6], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }] },
//   { input = [0, 7], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }] },
//   { input = [0, 8], values = { out_value = "#x2" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }] },
//   { input = [0, 9], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }] },
//   { input = [0, 10], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }] },
//   { input = [0, 11], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }] },
//   { input = [0, 12], values = { out_value = "#x2" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }] },
//   { input = [0, 13], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }] },
//   { input = [0, 14], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }] },
//   { input = [0, 15], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }] },
//   { input = [1, 0], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x00" }] },
//   { input = [1, 1], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x00" }] },
//   { input = [1, 2], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x00" }] },
//   { input = [1, 3], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x00" }] },
//   { input = [1, 4], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x00" }] },
//   { input = [1, 5], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x00" }] },
//   { input = [1, 6], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x00" }] },
//   { input = [1, 7], values = { out_value = "#xa" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x00" }] },
//   { input = [1, 8], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x01" }] },
//   { input = [1, 9], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x01" }] },
//   { input = [1, 10], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x01" }] },
//   { input = [1, 11], values = { out_value = "#xa" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x01" }] },
//   { input = [1, 12], values = { out_value = "#x8" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x01" }] },
//   { input = [1, 13], values = { out_value = "#xa" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x01" }] },
//   { input = [1, 14], values = { out_value = "#xa" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x01" }] },
//   { input = [1, 15], values = { out_value = "#xc" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x01" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_t : bits(1)
register path_x : bits(4)
register out_value : bits(4)

function finite_comparison(i : int, v : int) -> bool =
  9 * v <= 9 * v + 8

function address_comparison(i : int, addr : bits(64), base : bits(64)) -> bool =
  unsigned(base) <= unsigned(addr) & unsigned(addr) < unsigned(base) + 4 // @fork choose-unsigned-base @join resume-unsigned-base

function table_round(n : int, i : int, base : bits(64)) -> bits(4) = {
  let addr = base + get_slice_int(64, i, 0);
  let byte = load((), 64, addr, 1);
  let v : int = if byte[0] == bitzero then 1 else 3; // @fork choose-v-int
  if finite_comparison(i, v) then { // @join resume-finite-comparison-i
    if address_comparison(i, addr, base) then return get_slice_int(4, v, 0) // @fork choose-address-comparison-i
  };
  0x0
}

function probe_join_after_loop() -> unit = ()

struct iteration_order = { first : int, last : int, step : int }
function order_for(n : int) -> iteration_order = struct { first = 0, last = n - 1, step = 1 }
function count_for(t : bits(1)) -> int = if t == 0b0 then 2 else 4 // @fork choose-count-for-t
function walk_table(t : bits(1), base : bits(64)) -> bits(4) = {
  let n = count_for(t);
  let order = order_for(n); // @fork choose-order-order-for
  var i : int = order.first;
  var acc : bits(4) = 0x0;
  var done : bool = false;
  repeat { // @join resume-repeat
    acc = acc + table_round(n, i, base);
    if i == order.last then done = true else i = i + order.step
  } until done;
  probe_join_after_loop();
  acc
}

function probe_join_caller() -> unit = ()

function prop(t : bits(1), x : bits(4)) -> bool = {
  path_t = t;
  path_x = x;
  let base = 0x0000000000009000 + get_slice_int(64, 256 * unsigned(x[0..0]), 0);
  foreach (j from 0 to 3) {
    let _ = store((), 64, base + get_slice_int(64, j, 0), 1, sail_zero_extend(x[j..j], 8))
  };
  out_value = walk_table(t, base);
  probe_join_caller();
  true
}
