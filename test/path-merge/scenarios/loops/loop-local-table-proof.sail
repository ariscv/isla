// --- TOML
// title = "各轮独立的表读与有限比较"
// intent = "两个计数片使用同一张四字节表，每轮分别检查有限整数比较与当前地址范围。"
// sequential_ram = true
// inputs = { path_t = 1, path_x = 1 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// must_merge = "两个计数片的正常返回在相同的尾段写回。"
// must_not_merge = "段数在循环体内保持具体。"
// path_merge = { incremental_choice_dag = true, defer_exit_check = true, partial_commit_deferred_mode = true }
// refutation_windows = [[1], [1], [1], [1]]
// assertion_inputs = []
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x2" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }] },
//   { input = [0, 1], values = { out_value = "#x6" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }] },
//   { input = [1, 0], values = { out_value = "#x4" }, accesses = [{ operation = "write", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "write", address = "0x9003", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9000", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9001", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9002", bytes = 1, data = "0x00" }, { operation = "read", address = "0x9003", bytes = 1, data = "0x00" }] },
//   { input = [1, 1], values = { out_value = "#xc" }, accesses = [{ operation = "write", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "write", address = "0x9103", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9100", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9101", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9102", bytes = 1, data = "0x01" }, { operation = "read", address = "0x9103", bytes = 1, data = "0x01" }] },
// ]
// ---
default Order dec
$include <prelude.sail>

val store = {c: "platform_write_mem"} : (unit, int, bits(64), int(1), bits(8)) -> bool
val load = {c: "platform_read_mem"} : (unit, int, bits(64), int(1)) -> bits(8)
register path_t : bits(1)
register path_x : bits(1)
register out_value : bits(4)

function finite_comparison(i : int, v : int) -> bool =
  9 * v <= 9 * v + 8

function address_comparison(i : int, addr : bits(64), base : bits(64)) -> bool =
  unsigned(base) <= unsigned(addr) & unsigned(addr) < unsigned(base) + 4

function table_round(n : int, i : int, base : bits(64)) -> bits(4) = {
  let addr = base + get_slice_int(64, i, 0);
  let byte = load((), 64, addr, 1);
  let v : int = if byte[0] == bitzero then 1 else 3;
  if finite_comparison(i, v) then {
    if address_comparison(i, addr, base) then return get_slice_int(4, v, 0)
  };
  0x0
}

struct iteration_order = { first : int, last : int, step : int }
function order_for(n : int) -> iteration_order = struct { first = 0, last = n - 1, step = 1 }
function count_for(t : bits(1)) -> int = if t == 0b0 then 2 else 4
function walk_table(t : bits(1), base : bits(64)) -> bits(4) = {
  let n = count_for(t);
  let order = order_for(n);
  var i : int = order.first;
  var acc : bits(4) = 0x0;
  var done : bool = false;
  repeat {
    acc = acc + table_round(n, i, base);
    if i == order.last then done = true else i = i + order.step
  } until done;
  acc
}

function prop(t : bits(1), x : bits(1)) -> bool = {
  path_t = t;
  path_x = x;
  let base = 0x0000000000009000 + get_slice_int(64, 256 * unsigned(x[0..0]), 0);
  foreach (j from 0 to 3) {
    let _ = store((), 64, base + get_slice_int(64, j, 0), 1, sail_zero_extend(x[0..0], 8))
  };
  out_value = walk_table(t, base);
  true
}
