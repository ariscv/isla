// --- TOML
// title = "并行区域内一臂抛 Sail 异常、另一臂正常到达汇合"
// intent = "正常臂内的菱形可并行执行，异常臂由调用方捕获。核对各线程档得到同一组终态。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// must_merge = "正常分支合并，异常分支精确被 catch 捕获。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#xee" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#xee" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x01" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x02" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_ok", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union exception = { ParallelFault : unit }

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_ok(v : bits(8)) -> unit = { out_r = v }

function run_body(a : bits(1), b : bits(1)) -> unit = {
  if a == 0b0 then throw(ParallelFault()); // @fork choose-a-b0 @throw raise-a-b0
  let v : bits(8) = if b == 0b0 then 0x01 else 0x02; // @fork choose-v-b
  probe_ok(v) // @join resume-probe-ok-v
}

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  try { // @join resume-try
    run_body(a, b)
  } catch {
    ParallelFault() => { out_r = 0xee }
  };
  true
}
