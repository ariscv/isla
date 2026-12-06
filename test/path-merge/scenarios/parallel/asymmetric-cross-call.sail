// --- TOML
// title = "非对称负载与跨函数进入子区域再返回父臂"
// intent = "快臂直返 0xaa，重臂跨函数调用 heavy(b) 进入内层并行区域后返回外层汇合，验证调用帧恢复、父臂守卫与非对称协作推进。"
// inputs = { in_fast = 1, in_b = 1 }
// observe = "out_r"
// must_merge = "内层跨函数区域与外层非对称区域均合并。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#xaa" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#xaa" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x11" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x22" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_inner", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "probe_outer", off = [[[0, 0], [0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_fast : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_inner(v : bits(8)) -> unit = ()
function probe_outer(v : bits(8)) -> unit = { out_r = v }

function heavy(b : bits(1)) -> bits(8) = {
  let v : bits(8) = if b == 0b0 then 0x11 else 0x22; // @fork choose-v-b
  probe_inner(v); // @join resume-probe-inner-v
  v
}

function prop(fast : bits(1), b : bits(1)) -> bool = {
  in_fast = fast;
  in_b = b;
  let v : bits(8) = if fast == 0b0 then 0xaa else heavy(b); // @fork choose-v-fast
  probe_outer(v); // @join resume-probe-outer-v
  true
}
