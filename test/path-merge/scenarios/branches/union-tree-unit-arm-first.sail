// --- TOML
// title = "P(\"a\")、Q(())、P(\"c\") 的分组"
// intent = "x=1 返回 Q，x=0 返回 P(a)，其余返回 P(c)。一次投影依次将 P(a)、Q、P(c) 编为 0、1、2。"
// inputs = { path_x = 2 }
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// must_merge = "标签按输入选择；P 域内按守卫取 a 或 c，Q 取单位负载。与另一种嵌套次序的路径数和输入划分完全相同，唯一守卫覆盖 x=0…3。"
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b00" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b10" }, accesses = [] },
//   { input = [3], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "project_union", off = [[[1]], [[0]], [[2], [3]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

union U = { P : string, Q : unit }

register path_x : bits(2)
register out_value : bits(2)

function project_union(v : U) -> bits(2) =
  match v { Q() => 0b01, P(s) => if s == "a" then 0b00 else 0b10 } // @fork choose-v-q @fork choose-v-q-2 @join resume-v-q

function prop(x : bits(2)) -> bool = {
  path_x = x;
  let v : U = if x == 0b01 then Q() else if x == 0b00 then P("a") else P("c"); // @fork choose-v-u @fork choose-v-u-2
  out_value = project_union(v); // @join resume-out-value-project-union
  out_value == (x[1 .. 1] @ and_vec(not_vec(x[1 .. 1]), x[0 .. 0]))
}
