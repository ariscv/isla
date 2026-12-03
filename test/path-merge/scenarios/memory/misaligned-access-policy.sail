// --- TOML
// title = "PBMT 覆盖静态非对齐策略的补充对照"
// intent = "检查设备 PMA、NC 覆盖设备、静态对齐错误和未映射地址。共同规则由区域场景检查。"
// must_merge = "四种策略结果都是两位宽，共用同一个检查续接。"
// inputs = { path_policy_case = 2 }
// expect_paths_unmerged = 4
// expect_paths_merged = 1
// expected_outcomes = [
//   { input = [0], values = { out_value = "#b10" }, accesses = [] },
//   { input = [1], values = { out_value = "#b01" }, accesses = [] },
//   { input = [2], values = { out_value = "#b01" }, accesses = [] },
//   { input = [3], values = { out_value = "#b10" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "probe_finish", off = [[[0]], [[1]], [[2]], [[3]]], merged = [["*"]] },
// ]
// ---
$include "misaligned-policy.inc"

register path_policy_case : bits(2)
register out_value : bits(2)

function probe_finish() -> unit = ()

function prop(policy_case : bits(2)) -> bool = {
  path_policy_case = policy_case;
  out_value = match policy_case { // @fork choose-out-value-policy-case @fork choose-out-value-policy-case-2 @fork choose-out-value-policy-case-3 @join resume-out-value-policy-case
    0b00 => misaligned_policy(0x0000000010000001, 0b00),
    0b01 => misaligned_policy(0x0000000010000001, 0b01),
    0b10 => misaligned_policy(0x0000000010001001, 0b00),
    _    => misaligned_policy(0x0000000020000001, 0b01),
  };
  probe_finish();
  true
}
