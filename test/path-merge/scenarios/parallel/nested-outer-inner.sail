// --- TOML
// title = "外层区域嵌套内层区域两级并行合并"
// intent = "外层 if 的两臂各自包含内层 if，验证外层区域不把内层锁死在单线程，4 路子臂均可并发调度并逐层汇合。"
// inputs = { in_a = 1, in_b = 1 }
// observe = "out_r"
// must_merge = "内外两层区域均合并，最终仅 1 条路径到达公共后继。"
// status = "ready"
// expected_outcomes = [
//   { input = [0, 0], values = { out_r = "#x01" }, accesses = [] },
//   { input = [0, 1], values = { out_r = "#x02" }, accesses = [] },
//   { input = [1, 0], values = { out_r = "#x03" }, accesses = [] },
//   { input = [1, 1], values = { out_r = "#x04" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_inner_left", off = [[[0, 0]], [[0, 1]]], merged = [[[0, 0], [0, 1]]] },
//   { probe = "probe_inner_right", off = [[[1, 0]], [[1, 1]]], merged = [[[1, 0], [1, 1]]] },
//   { probe = "probe_outer_join", off = [[[0, 0]], [[0, 1]], [[1, 0]], [[1, 1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

register in_a : bits(1)
register in_b : bits(1)
register out_r : bits(8)

function probe_inner_left(v : bits(8)) -> unit = ()
function probe_inner_right(v : bits(8)) -> unit = ()
function probe_outer_join(v : bits(8)) -> unit = { out_r = v }

function prop(a : bits(1), b : bits(1)) -> bool = {
  in_a = a;
  in_b = b;
  let v : bits(8) = if a == 0b0 then { // @fork choose-v-a
    let lv : bits(8) = if b == 0b0 then 0x01 else 0x02; // @fork inner-left
    probe_inner_left(lv); // @join inner-left
    lv
  } else {
    let rv : bits(8) = if b == 0b0 then 0x03 else 0x04; // @fork inner-right
    probe_inner_right(rv); // @join inner-right
    rv
  }; // @fork outer
  probe_outer_join(v); // @join outer
  true
}
