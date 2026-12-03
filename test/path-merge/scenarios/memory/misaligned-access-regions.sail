// --- TOML
// title = "非对齐访存的 PMA 和 PBMT 策略"
// intent = "设备和 PBMT=IO 报访问错误，PBMT=NC 报对齐错误，分页 PBMT=00 沿用 DRAM 的拆分策略。"
// sequential_ram = true
// must_merge = "PBMT=00 的六个正常输入在访存后共用续接，异常叶保留各自的构造子与载荷。"
// inputs = { path_region = 2, path_width = 2, path_store = 1 }
// expect_paths_unmerged = 6
// expect_paths_merged = 1
// excluded_inputs = [[0, 3, 0], [0, 3, 1], [1, 3, 0], [1, 3, 1], [2, 3, 0], [2, 3, 1], [3, 3, 0], [3, 3, 1]]
// expected_outcomes = [
//   { input = [0, 0, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [0, 0, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [0, 1, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [0, 1, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [0, 2, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [0, 2, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000010000001" } },
//   { input = [1, 0, 0], values = { out_value = "#x0000000000002010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }] },
//   { input = [1, 0, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }] },
//   { input = [1, 1, 0], values = { out_value = "#x0000000040302010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }, { operation = "read", address = "0x80000003", bytes = 1, data = "0x30" }, { operation = "read", address = "0x80000004", bytes = 1, data = "0x40" }] },
//   { input = [1, 1, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }, { operation = "write", address = "0x80000003", bytes = 1, data = "0x33" }, { operation = "write", address = "0x80000004", bytes = 1, data = "0x44" }] },
//   { input = [1, 2, 0], values = { out_value = "#x8070605040302010" }, accesses = [{ operation = "read", address = "0x80000001", bytes = 1, data = "0x10" }, { operation = "read", address = "0x80000002", bytes = 1, data = "0x20" }, { operation = "read", address = "0x80000003", bytes = 1, data = "0x30" }, { operation = "read", address = "0x80000004", bytes = 1, data = "0x40" }, { operation = "read", address = "0x80000005", bytes = 1, data = "0x50" }, { operation = "read", address = "0x80000006", bytes = 1, data = "0x60" }, { operation = "read", address = "0x80000007", bytes = 1, data = "0x70" }, { operation = "read", address = "0x80000008", bytes = 1, data = "0x80" }] },
//   { input = [1, 2, 1], values = { out_value = "#x0000000000000001" }, accesses = [{ operation = "write", address = "0x80000001", bytes = 1, data = "0x11" }, { operation = "write", address = "0x80000002", bytes = 1, data = "0x22" }, { operation = "write", address = "0x80000003", bytes = 1, data = "0x33" }, { operation = "write", address = "0x80000004", bytes = 1, data = "0x44" }, { operation = "write", address = "0x80000005", bytes = 1, data = "0x55" }, { operation = "write", address = "0x80000006", bytes = 1, data = "0x66" }, { operation = "write", address = "0x80000007", bytes = 1, data = "0x77" }, { operation = "write", address = "0x80000008", bytes = 1, data = "0x88" }] },
//   { input = [2, 0, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [2, 0, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [2, 1, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [2, 1, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [2, 2, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [2, 2, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Addr_Align", payload = "#x0000000040000001" } },
//   { input = [3, 0, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000040000001" } },
//   { input = [3, 0, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000040000001" } },
//   { input = [3, 1, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000040000001" } },
//   { input = [3, 1, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000040000001" } },
//   { input = [3, 2, 0], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_Load_Access_Fault", payload = "#x0000000040000001" } },
//   { input = [3, 2, 1], values = { out_value = "#x0000000000000000" }, accesses = [], exception = { constructor = "E_SAMO_Access_Fault", payload = "#x0000000040000001" } },
// ]
// join_probes = [
//   { probe = "probe_finish", off = [[[1, 0, 0]], [[1, 0, 1]], [[1, 1, 0]], [[1, 1, 1]], [[1, 2, 0]], [[1, 2, 1]]], merged = [[[1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 2, 0], [1, 2, 1]]] },
// ]
// ---
$include "misaligned-access.inc"

function raise_access_error(error) = throw(error) // @leaf finish-raise-access-error-error

register path_region : bits(2)
register path_width : bits(2)
register path_store : bits(1)
register out_value : bits(64)

function probe_finish() -> unit = ()

// 页表遍历和 TLB 命中都交付同一个物理地址和 PBMT，故这里共用 NC 和 IO 输入。
val access_region : forall 'width, 'width in {2, 4, 8}. (bits(2), int('width), bool) -> bits(64)
function access_region(region, width, is_store) =
  match region { // @fork choose-region @fork choose-region-2 @fork choose-region-3
    0b00 => split_access(0x0000000010000001, width, is_store, bare),
    0b01 => split_access(0x0000000040000001, width, is_store, {bare with paged = true}),
    0b10 => split_access(0x0000000040000001, width, is_store, {bare with paged = true, first_pbmt = 0b01}),
    _    => split_access(0x0000000040000001, width, is_store, {bare with paged = true, first_pbmt = 0b10}),
  }

function access_by_width(region : bits(2), width : bits(2), is_store : bool) -> bits(64) =
  if width == 0b00 then access_region(region, 2, is_store) // @fork choose-width-b00
  else if width == 0b01 then access_region(region, 4, is_store) // @fork choose-width-b01
  else access_region(region, 8, is_store)

function prop(region : bits(2), width : bits(2), store : bits(1)) -> bool = {
  path_region = region;
  path_width = width;
  path_store = store;
  assume(width != 0b11);
  out_value = 0x0000000000000000;
  let value = if store == 0b1 then access_by_width(region, width, true) else access_by_width(region, width, false); // @fork choose-value-store
  out_value = value; // @join resume-out-value-value
  probe_finish();
  true
}
