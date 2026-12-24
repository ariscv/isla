"""用真实 RV64 Sail IR 和 isarch 求解固定编码，核对排除区间和相邻合法访存。"""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[4]
TARGET = Path(os.environ["CARGO_TARGET_DIR"])
IR = Path(os.environ.get("IR_FILE", ROOT / "rv64d.ir")).resolve()


class Forbidden(unittest.TestCase):
    def solve(self, address, *, store=False, supervisor=False, locked=False, satp=0):
        clause, bits = ("STORE", "0x0020b023") if store else ("LOAD", "0x0000b103")
        privilege = "Supervisor" if supervisor else "Machine"
        directory = TARGET / "forbidden" / Path(os.environ.get("ISARCH", "isarch")).name / IR.stem / f"{clause}-{address:x}-{privilege}-{locked}-{satp:x}"
        directory.mkdir(parents=True, exist_ok=True)
        result = directory / "output" / f"rv64_z{clause}.json"
        result.unlink(missing_ok=True)
        # mtimecmp 是 Sv39 的 1 GiB 叶 PTE，虚址 0 映射到 0xc0000000。
        config = f"""
includes = ["{ROOT}/test/isarch/fixtures/encdec_guard.toml"]
model_primops = ["riscv_vector"]
clint_enabled = false

[registers.defaults]
__isla_vector_gpr = true
__isla_use_extra_ops = true
misa = "{{ bits = 0x800000000034112f }}"
medeleg = "{{ bits = 0x0000000000000000 }}"
menvcfg = "{{ bits = 0x0000000000000000 }}"
mseccfg = "{{ bits = 0x0000000000000000 }}"
mtimecmp = "0x00000000300000cf"
satp = "0x{satp:016x}"
pmpcfg_n = "[ {{ bits = {'0x98' if locked else '0x1f'} }} ; 64 ]"
pmpaddr_n = "[ 0xffffffffffffffff ; 64 ]"

[const_primops]
sys_enable_experimental_extensions = false
sys_pmp_count = "16 : %i64"
sys_pmp_usable_count = "16 : %i64"
plat_enable_pmp = true
plat_enable_misaligned_access = true
plat_clint_base = "0x0000000038000000"
plat_clint_size = "0x0000000000010000"

[[memory_regions]]
name = "boot"
base = 0x1000
size = 0x1000
region_type = "excluded"

[[pma_regions]]
name = "clint"
base = 0x38000000
size = 0x10000
attr = "forbidden"

[[pma_regions]]
name = "boot_ram"
base = 0
size = 0x1000
attr = "ram"

[[pma_regions]]
name = "dram"
base = 0x80000000
size = 0x80000000
attr = "ram"
misaligned = "no_fault"

[platform.harness]
reserved = [0x80000000, 0x80100000]
"""
        (directory / "case.toml").write_text(config)
        command = [os.environ.get("ISARCH", str(TARGET / "release/isarch")), "-A", str(IR), "-C", "case.toml", "-T", "1",
                   "--path-merging", "solve-state", f"--clause={clause}", f"--instruction-bits={bits}",
                   f"--prestate=cur_privilege={privilege}", "--prestate=mstatus={bits=0x0000000a00000000}",
                   f"--prestate=x1=0x{address:016x}", "--prestate=x2=0x1122334455667788"]
        with (directory / "solve.log").open("w") as log:
            subprocess.run(command, cwd=directory, stdout=log, stderr=subprocess.STDOUT, check=True)
        data = json.loads(result.read_text())
        self.assertEqual(data["summary"]["status"], "finished")
        self.assertEqual(data["summary"]["applicable-batches"], 1)
        paths = data["gen"]
        self.assertEqual(data["summary"]["path-count"]["terminal-paths"], len(paths))
        return [(item["ret_val"], [(event["kind"], event["address"], event["bytes"])
                                  for event in item["memory-events"]]) for item in paths]

    def test_clint(self):
        self.assertEqual(self.solve(0x38004000), [])

    def test_misaligned(self):
        self.assertEqual(self.solve(0x38004004, supervisor=True), [])

    def test_ptw(self):
        self.assertEqual(self.solve(0, supervisor=True, satp=0x8000000000038004), [])

    def test_store(self):
        self.assertEqual(self.solve(0x38004000, store=True), [])

    def test_excluded_boundary(self):
        self.assertEqual(self.solve(0x0ffc), [])
        self.assertEqual(
            self.solve(0x0ff8),
            [("Retire_Success(())", [("read", "64'h0000_0000_0000_0ff8", 8)])],
        )

    def test_dram(self):
        for store in (False, True):
            kind = "write" if store else "read"
            for address, accesses in (
                (0xc0000000, [(0xc0000000, 8)]),
                (0xc0000004, [(0xc0000004, 4), (0xc0000008, 4)]),
                (0xc0000ffc, [(0xc0000ffc, 4), (0xc0001000, 4)]),
            ):
                with self.subTest(store=store, address=hex(address)):
                    events = [(kind, f"64'h0000_0000_{addr >> 16:04x}_{addr & 0xffff:04x}", size)
                              for addr, size in accesses]
                    self.assertEqual(self.solve(address, store=store), [("Retire_Success(())", events)])

    def test_fault(self):
        for store in (False, True):
            with self.subTest(store=store):
                cause = "E_SAMO_Access_Fault" if store else "E_Load_Access_Fault"
                fault = ("Memory_Exception({tuple#%bv64_%union ExceptionType0: #x00000000c0000000, "
                         f"tuple#%bv64_%union ExceptionType1: {cause}(())}})")
                self.assertEqual(self.solve(0xc0000000, store=store, locked=True), [(fault, [])])

    def test_locked(self):
        for store in (False, True):
            for address in (0x1000, 0x80001000, 0x38004000):
                with self.subTest(store=store, address=hex(address)):
                    self.assertEqual(self.solve(address, store=store, locked=True), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
