// --- TOML
// title = "DRAM 非对齐访存的字节与对齐块拆分"
// intent = "逐输入核对 2、4、8 字节 LOAD 和 STORE。另用地址低位为 10 的 8 字节访问区分逐字节和对齐块拆分。"
// sequential_ram = true
// must_merge = "读写及不同块宽的访存由各自的守卫观测，十个输入共用一处正常续接。"
// inputs = { path_split_case = 3, path_store = 1 }
// expect_paths_unmerged = 10
// expect_paths_merged = 1
// excluded_inputs = [[5, 0], [5, 1], [6, 0], [6, 1], [7, 0], [7, 1]]
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#x0000000000002010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }] },
//   { input = [0, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }] },
//   { input = [1, 0], values = { out_value = "#x0000000040302010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }, { operation = "read", address = "0x80000003", bytes = 1, data = "0x30" }, { operation = "read", address = "0x80000004", bytes = 1, data = "0x40" }] },
//   { input = [1, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }, { operation = "write", address = "0x80000003", bytes = 1, data = "0x33" }, { operation = "write", address = "0x80000004", bytes = 1, data = "0x44" }] },
//   { input = [2, 0], values = { out_value = "#x8070605040302010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }, { operation = "read", address = "0x80000003", bytes = 1, data = "0x30" }, { operation = "read", address = "0x80000004", bytes = 1, data = "0x40" }, { operation = "read", address = "0x80000005", bytes = 1, data = "0x50" }, { operation = "read", address = "0x80000006", bytes = 1, data = "0x60" }, { operation = "read", address = "0x80000007", bytes = 1, data = "0x70" }, { operation = "read", address = "0x80000008", bytes = 1, data = "0x80" }] },
//   { input = [2, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }, { operation = "write", address = "0x80000003", bytes = 1, data = "0x33" }, { operation = "write", address = "0x80000004", bytes = 1, data = "0x44" }, { operation = "write", address = "0x80000005", bytes = 1, data = "0x55" }, { operation = "write", address = "0x80000006", bytes = 1, data = "0x66" }, { operation = "write", address = "0x80000007", bytes = 1, data = "0x77" }, { operation = "write", address = "0x80000008", bytes = 1, data = "0x88" }] },
//   { input = [3, 0], values = { out_value = "#x8070605040302010" }, accesses = [{ operation = "read", address = "0x80000002", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000003", bytes = 1, data = "0x20" }, { operation = "read", address = "0x80000004", bytes = 1, data = "0x30" }, { operation = "read", address = "0x80000005", bytes = 1, data = "0x40" }, { operation = "read", address = "0x80000006", bytes = 1, data = "0x50" }, { operation = "read", address = "0x80000007", bytes = 1, data = "0x60" }, { operation = "read", address = "0x80000008", bytes = 1, data = "0x70" }, { operation = "read", address = "0x80000009", bytes = 1, data = "0x80" }] },
//   { input = [3, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000002", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000003", bytes = 1, data = "0x22" }, { operation = "write", address = "0x80000004", bytes = 1, data = "0x33" }, { operation = "write", address = "0x80000005", bytes = 1, data = "0x44" }, { operation = "write", address = "0x80000006", bytes = 1, data = "0x55" }, { operation = "write", address = "0x80000007", bytes = 1, data = "0x66" }, { operation = "write", address = "0x80000008", bytes = 1, data = "0x77" }, { operation = "write", address = "0x80000009", bytes = 1, data = "0x88" }] },
//   { input = [4, 0], values = { out_value = "#x8070605040302010" }, accesses = [{ operation = "read", address = "0x80000002", bytes = 2, data = "0x2010" }, { operation = "read", address = "0x80000004", bytes = 2, data = "0x4030" }, { operation = "read", address = "0x80000006", bytes = 2, data = "0x6050" }, { operation = "read", address = "0x80000008", bytes = 2, data = "0x8070" }] },
//   { input = [4, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000002", bytes = 2, data = "0x2211" }, { operation = "write", address = "0x80000004", bytes = 2, data = "0x4433" }, { operation = "write", address = "0x80000006", bytes = 2, data = "0x6655" }, { operation = "write", address = "0x80000008", bytes = 2, data = "0x8877" }] },
// ]
// join_probes = [
//   { probe = "probe_finish", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]], [[2, 0]], [[2, 1]], [[3, 0]], [[3, 1]], [[4, 0]], [[4, 1]]], merged = [["*"]] },
// ]
// ---
$include "misaligned-access.inc"

function raise_access_error(error) = throw(error)

register path_split_case : bits(3)
register path_store : bits(1)
register out_value : bits(64)

function probe_finish() -> unit = ()

function access_dram(split_case : bits(3), is_store : bool) -> bits(64) =
  match split_case { // @fork choose-split-case @fork choose-split-case-2 @fork choose-split-case-3 @fork choose-split-case-4 // @join resume-split-case
    0b000 => split_access(0x0000000080000001, 2, is_store, bare),
    0b001 => split_access(0x0000000080000001, 4, is_store, bare),
    0b010 => split_access(0x0000000080000001, 8, is_store, bare),
    0b011 => split_access(0x0000000080000002, 8, is_store, {bare with byte_by_byte = true}),
    _     => split_access(0x0000000080000002, 8, is_store, bare),
  }

function prop(split_case : bits(3), store : bits(1)) -> bool = {
  path_split_case = split_case;
  path_store = store;
  assume(unsigned(split_case) <= 4);
  out_value = if store == 0b1 then access_dram(split_case, true) else access_dram(split_case, false); // @fork choose-out-value-store // @join resume-out-value-store
  probe_finish();
  true
}
