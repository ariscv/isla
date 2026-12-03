// --- TOML
// title = "检查负载长度，再拼接和扩展"
// intent = "4 位的 A 与 8 位的 3A 分别接上 5，扩至十二位得到 0A5、3A5。长度比较和拼接共用同一负载，扩展后核对一次。"
// inputs = { path_x = 1 }
// expect_paths_unmerged = 2
// expect_paths_merged = 1
// must_merge = "4 位与 8 位负载的拼接按符号长度只执行一次（不按宽度拆），最后扩展到共同的 12 位。"
// loop_entries = [{ function = "append_nibble", arg = 0, values = ["symbolic"] }]
// expected_outcomes = [
//   { input = [0], values = { out_value = "#x0a5" }, accesses = [] },
//   { input = [1], values = { out_value = "#x3a5" }, accesses = [] },
// ]
// join_probes = [
//   { probe = "append_nibble", off = [[[0]], [[1]]], merged = [["*"]] },
//   { probe = "check_payload", off = [[[0]], [[1]]], merged = [["*"]] },
// ]
// ---
default Order dec
$include <prelude.sail>

type packet = { 'n, 'n in {4, 8}. bits('n) }
union response = { Ok : packet }

register path_x : bits(1)
register out_value : bits(12)

val append_nibble : forall 'n, 'n in {4, 8}. (int('n), bits('n)) -> (bool, bits('n + 4))
function append_nibble(n, b) = (n == 4, b @ 0x5)

function check_payload(short : bool, x : bits(1)) -> bool =
  (short == (x == 0b0)) & (out_value == (if x == 0b0 then 0x0A5 else 0x3A5)) // @fork choose-short-x @join resume-short-x

function prop(x : bits(1)) -> bool = {
  path_x = x;
  let v : response = if x == 0b0 then Ok(0xA) else Ok(0x3A); // @fork choose-v-response
  match v { // @join resume-v
    Ok(b) => {
      let (short, joined) = append_nibble(length(b), b);
      out_value = sail_zero_extend(joined, 12);
      check_payload(short, x)
    }
  }
}
