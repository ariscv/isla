// --- TOML
// title = "跨边界非对齐访存保留异常前的访问"
// intent = "两字节 LOAD 和 STORE 分别覆盖逆序先访高地址、正序立即报错以及后半段落在设备或 IO 时的部分访存。"
// sequential_ram = true
// inputs = { path_boundary_case = 2, path_store = 1 }
// expect_paths_unmerged = 0
// expect_paths_merged = 0
// observe = "last_data"
// registers = ["last_address"]
// expected_outcomes = [
//   { input = [0, 0], values = { last_address = "#x0000000080000000", last_data = "#x0000000000000020" }, accesses = [{ operation = "read", address = "0x80000000", bytes = 1, data = "0x20" }], exception = { constructor = "E_Load_Access_Fault", payload = "#x000000007fffffff" } },
//   { input = [0, 1], values = { last_address = "#x0000000080000000", last_data = "#x0000000000000022" }, accesses = [{ operation = "write", address = "0x80000000", bytes = 1, data = "0x22" }], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x000000007fffffff" } },
//   { input = [1, 0], values = { last_address = "#x0000000000000000", last_data = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x000000007fffffff" } },
//   { input = [1, 1], values = { last_address = "#x0000000000000000", last_data = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x000000007fffffff" } },
//   { input = [2, 0], values = { last_address = "#x0000000080001fff", last_data = "#x0000000000000010" }, accesses = [{ operation = "read", address = "0x80001fff", bytes = 1, data = "0x10" }], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000080002000" } },
//   { input = [2, 1], values = { last_address = "#x0000000080001fff", last_data = "#x0000000000000011" }, accesses = [{ operation = "write", address = "0x80001fff", bytes = 1, data = "0x11" }], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000080002000" } },
//   { input = [3, 0], values = { last_address = "#x0000000080000fff", last_data = "#x0000000000000010" }, accesses = [{ operation = "read", address = "0x80000fff", bytes = 1, data = "0x10" }], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000040001000" } },
//   { input = [3, 1], values = { last_address = "#x0000000080000fff", last_data = "#x0000000000000011" }, accesses = [{ operation = "write", address = "0x80000fff", bytes = 1, data = "0x11" }], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000040001000" } },
// ]
// join_probes = [
//   { probe = "probe_part_completed", off = [[[0, 0]], [[0, 1]], [[2, 0]], [[2, 1]], [[3, 0]], [[3, 1]]], merged = [[[0, 0]], [[0, 1]], [[2, 0]], [[2, 1]], [[3, 0]], [[3, 1]]] },
// ]
// ---
$include "misaligned-access.inc"

function raise_access_error(error) = throw(error) // @leaf finish-raise-access-error-error

register path_boundary_case : bits(2)
register path_store : bits(1)

function access_boundary(boundary_case : bits(2), is_store : bool) -> bits(64) =
  match boundary_case { // @fork choose-boundary-case @fork choose-boundary-case-2 @fork choose-boundary-case-3
    // 同一起点，以正序为对照。逆序时高地址 DRAM 上的访问必须先发生。
    0b00 => split_access(0x000000007FFFFFFF, 2, is_store, {bare with decreasing = true}),
    0b01 => split_access(0x000000007FFFFFFF, 2, is_store, bare),
    0b10 => split_access(0x0000000080001FFF, 2, is_store, bare),
    _    => split_access(0x0000000040000FFF, 2, is_store, {bare with paged = true, next_pbmt = 0b10}),
  }

function prop(boundary_case : bits(2), store : bits(1)) -> bool = {
  path_boundary_case = boundary_case;
  path_store = store;
  last_address = 0x0000000000000000;
  last_data = 0x0000000000000000;
  let _ = if store == 0b1 then access_boundary(boundary_case, true) else access_boundary(boundary_case, false); // @fork choose-store-b1
  true
}
