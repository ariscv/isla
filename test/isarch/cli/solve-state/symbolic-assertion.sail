default Order dec
$include <prelude.sail>

let xlen : int = 64
union instruction = { CHECK : bits(1), DIRECT : bits(1) }
union ExecutionResult = { Retire_Success : unit }

val direct_assert = "pessimistic_assert" : (bool, string) -> unit

function execute(inst : instruction) -> ExecutionResult = {
  match inst {
    CHECK(y) => assert(y != 0b0),
    DIRECT(y) => direct_assert(y != 0b0, "y must be nonzero")
  };
  Retire_Success(())
}

function encdec_forwards(inst : instruction) -> bits(32) =
  match inst {
    CHECK(y) => 0x0000000 @ 0b0 @ y @ 0b11,
    DIRECT(y) => 0x0000001 @ 0b0 @ y @ 0b11
  }
function ext_decode(code : bits(32)) -> instruction =
  if code[4] == bitone then DIRECT(code[2..2]) else CHECK(code[2..2])
function assembly_forwards(inst : instruction) -> string =
  match inst { CHECK(_) => "check", DIRECT(_) => "direct" }
