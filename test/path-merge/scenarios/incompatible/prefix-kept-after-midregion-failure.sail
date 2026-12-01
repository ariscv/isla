// --- TOML
// title = "区域中途格式化仍保留合并前缀"
// intent = "原来内层汇合后取格式化操作数的求解模型，导致前缀提交。符号字符串允许外侧汇合，两次合并记录随结果一起交付。"
// tail_function = "check_result"
// inputs = { path_a = 1, path_b = 1 }
// registers = ["prefix_value"]
// expect_paths_unmerged = 3
// expect_paths_merged = 1
// expect_rejections = [{ reason = "UnknownDeferredMode", count = 0 }]
// expect_merge_records = { off = [{ inputs = [[0, 0]], count = 0 }, { inputs = [[0, 1]], count = 0 }, { inputs = [[1, 0], [1, 1]], count = 0 }], merged = [{ inputs = [[0, 0], [0, 1], [1, 0], [1, 1]], count = 2 }] }
// must_merge = "内层和外层各汇合一次，四个输入共享续接。"
// expected_outcomes = [
//   { input = [0, 0], values = { out_value = "#b0", prefix_value = "#b0" }, writes = [] },
//   { input = [0, 1], values = { out_value = "#b1", prefix_value = "#b1" }, writes = [] },
//   { input = [1, 0], values = { out_value = "#b1", prefix_value = "#b1" }, writes = [] },
//   { input = [1, 1], values = { out_value = "#b1", prefix_value = "#b1" }, writes = [] },
// ]
// ---
default Order dec
$include <prelude.sail>

register path_a : bits(1)
register path_b : bits(1)
register prefix_value : bits(1)
register out_value : bits(1)

function check_result(a : bits(1), b : bits(1)) -> bool = out_value == or_vec(a, b)

function prop(a : bits(1), b : bits(1)) -> bool = {
  path_a = a;
  path_b = b;
  var r : bits(1) = 0b0;
  if a == 0b0 then {
    if b == 0b0 then { r = 0b0 } else { r = 0b1 };
    prefix_value = r;
    // 当前守卫已将 a 约束为 0；普通执行可证明格式化操作只有一个结果。
    let text = bits_str(a);
    out_value = if text == bits_str(0b0) then r else not_vec(r)
  } else {
    prefix_value = 0b1;
    out_value = 0b1
  };
  check_result(a, b)
}
