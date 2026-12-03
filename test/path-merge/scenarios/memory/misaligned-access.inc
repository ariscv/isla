$include "misaligned-policy.inc"

val "assume" : bool -> unit
val load = {c: "platform_read_mem"} : forall 'n, 'n in {1, 2, 4, 8}.
  (unit, int, bits(64), int('n)) -> bits(8 * 'n)
val write_mem = {c: "platform_write_mem"} : forall 'n, 'n in {1, 2, 4, 8}.
  (unit, int, bits(64), int('n), bits(8 * 'n)) -> bool

union exception = {
  E_Load_Addr_Align : bits(64),
  E_SAMO_Addr_Align : bits(64),
  E_Load_Access_Fault : bits(64),
  E_SAMO_Access_Fault : bits(64)
}

// 记录最近一次已完成的物理访问，以便在异常叶上核对部分访存。
register last_address : bits(64)
register last_data : bits(64)

// 在调用场景的源文件中抛出异常，使形状可以引用对应的 Sail 行。
val raise_access_error : exception -> unit

function probe_part_completed() -> unit = ()

function check_part(paddr : bits(64), vaddr : bits(64), pbmt : bits(2), is_store : bool) -> unit = {
  let fault = misaligned_policy(paddr, pbmt);
  if fault == 0b01 then {
    if is_store then raise_access_error(E_SAMO_Addr_Align(vaddr)) else raise_access_error(E_Load_Addr_Align(vaddr))
  } else if fault == 0b10 then {
    if is_store then raise_access_error(E_SAMO_Access_Fault(vaddr)) else raise_access_error(E_Load_Access_Fault(vaddr))
  }
}

struct access_config = {
  byte_by_byte : bool,
  decreasing : bool,
  paged : bool,
  first_pbmt : bits(2),
  next_pbmt : bits(2)
}

let bare : access_config = struct {
  byte_by_byte = false, decreasing = false, paged = false, first_pbmt = 0b00, next_pbmt = 0b00
}

val split_access : forall 'width, 'width in {2, 4, 8}.
  (bits(64), int('width), bool, access_config) -> bits(64)
function split_access(start, width, is_store, options) = {
  let misaligned = (start[2 .. 0] & get_slice_int(3, width - 1, 0)) != 0b000;
  // 对照 vmem_utils.sail 的 split_misaligned。宽度最多 8，且配置禁止整笔非对齐原子访问。
  // 对于非对齐的起点，末尾零位数只能是 0、1 或 2，因此块宽为 1、2 或 4。
  let 'bytes = if not_bool(misaligned) then width
               else if options.byte_by_byte | start[0] == bitone then 1
               else if start[1] == bitone then 2 else 4;
  let count = tdiv_int(width, bytes);
  var data : bits(64) = 0x0000000000000000;
  foreach (i from 0 to count - 1) {
    let offset = (if options.decreasing then count - 1 - i else i) * bytes;
    let vaddr = start + get_slice_int(64, offset, 0);
    // 固定页映射保留页内偏移。每个片段单独取页属性，页表遍历和 TLB 命中共享该结果。
    let paddr = if options.paged then vaddr + 0x0000000040000000 else vaddr;
    let pbmt = if vaddr[63 .. 12] == start[63 .. 12] then options.first_pbmt else options.next_pbmt;
    // 保留整笔的非对齐标志。逐片检查，任何异常都跳过该片及剩余访问。
    if misaligned then check_part(paddr, vaddr, pbmt, is_store);
    let part : bits(8 * 'bytes) = if is_store then {
      let payload = get_slice_int(8 * bytes, unsigned(0x8877665544332211), 8 * offset);
      let _ = write_mem((), 64, paddr, bytes, payload);
      payload
    } else {
      let fetched = load((), 64, paddr, bytes);
      assume(fetched == get_slice_int(8 * bytes, unsigned(0x8070605040302010), 8 * offset));
      fetched
    };
    last_address = paddr;
    last_data = sail_zero_extend(part, 64);
    probe_part_completed();
    if not_bool(is_store) then {
      data = data | sail_shiftleft(sail_zero_extend(part, 64), 8 * offset)
    }
  };
  if is_store then 0x0000000000000001 else data
}
