// --- TOML
// title = "推演拒绝退回普通 fork 后与区域臂混跑共用 WorkerQueue"
// intent = "外层一臂调用 HostIo 拒绝合并并退回普通 fork 产生 2 个普通 Task，随后各 Task 调用含独立菱形的 inner(b) 派发区域 Arm，验证 Task 与 Arm 混跑一致性。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// path_merge = { partial_commit_prefix = false }
// must_merge = "外层普通 fork 后，两条路径各自的内层菱形均合并。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#x11" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#x12" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x21" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x22" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_inner_done", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]]], merged = [[[0, 0], [0, 1]], [[1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

val print_endline = impure "print_endline" : string -> unit

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_inner_done(v : bits(8)) -> unit = { out_r = v }

function inner(base : bits(8), b : bits(1)) -> unit = {
  let v : bits(8) = if b == 0b0 then base + 0x01 else base + 0x02; // @fork choose-v-b
  probe_inner_done(v) // @join resume-probe-inner-done-v
}

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  if a == 0b0 then { // @fork choose-a-b0
    print_endline("host-io");
    inner(0x10, b)
  } else {
    inner(0x20, b)
  };
  true
}
