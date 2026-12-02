"""步骤 0：串行比较 ELF 数据段与逐字写入；产物全部留在本目录。"""
import json
import os
from pathlib import Path
import re
import signal
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parent
XS = Path('/data1/baiyifan/workplace/isla-runner/difftest-xiangshan/xiangshan')
EMU = XS / 'build/emu'
NEMU = XS / 'ready-to-run/riscv64-nemu-interpreter-so'
WORDS = [(0x80200000, 0x123456789abcdef0), (0x80300008, 0xfedcba9876543210)]
rows = []
for mode in ['data', 'stores']:
    directory = ROOT / mode
    directory.mkdir(parents=True, exist_ok=True)
    assembly = ['.section .text.init', '.globl _start', '.option norvc', '.option norelax', '_start:',
                '    li t0, 0x20008', '    csrc mstatus, t0', '    csrw satp, zero',
                '    la t0, bad', '    csrw mtvec, t0']
    if mode == 'stores':
        for address, value in WORDS:
            assembly += [f'    li t0, {address:#x}', f'    li t1, {value:#x}', '    sd t1, 0(t0)']
    assembly += ['    fence rw, rw']
    for address, value in WORDS:
        assembly += [f'    li t0, {address:#x}', '    ld t2, 0(t0)', f'    li t1, {value:#x}', '    bne t2, t1, bad']
    assembly += ['good:', '    li a0, 0', '    .4byte 0x0005006b', '    j good',
                 '.balign 4', 'bad:', '    li a0, 1', '    .4byte 0x0005006b', '    j bad']
    linker = ['OUTPUT_ARCH("riscv")', 'ENTRY(_start)', 'SECTIONS {',
              '  .text.init 0x80000000 : { *(.text.init) }']
    if mode == 'data':
        for index, (address, value) in enumerate(WORDS):
            assembly += [f'.section .sample{index}, "aw", @progbits', f'    .dword {value:#x}']
            linker += [f'  .sample{index} {address:#x} : {{ *(.sample{index}) }}']
    linker += ['  /DISCARD/ : { *(.comment) *(.note*) *(.riscv.attributes) }', '}']
    (directory / 'program.S').write_text('\n'.join(assembly) + '\n')
    (directory / 'probe.ld').write_text('\n'.join(linker) + '\n')
    build = ['riscv64-unknown-elf-gcc', '-nostdlib', '-nostartfiles', '-static', '-fno-pic',
             '-march=rv64gc', '-mabi=lp64d', '-Wl,-T,' + str(directory / 'probe.ld'),
             '-o', str(directory / 'program.elf'), str(directory / 'program.S')]
    subprocess.run(build, check=True, capture_output=True)
    for index in range(3):
        command = [str(EMU), '-i', str(directory / 'program.elf'), '--diff', str(NEMU), '-C', '100000']
        started = time.monotonic()
        with (directory / f'run-{index}.log').open('w') as log:
            process = subprocess.Popen(command, cwd=directory, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=120)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                code = None
        elapsed = time.monotonic() - started
        log = (directory / f'run-{index}.log').read_text(errors='replace')
        clean = re.sub(r'\x1b\[[0-9;]*m', '', log)
        row = dict(mode=mode, run=index, elapsed=elapsed, returncode=code, command=command,
                   trap=re.findall(r'HIT (?:GOOD|BAD) TRAP[^\n]*', clean),
                   counters=[line for line in clean.splitlines() if re.search(r'instrCnt|Guest cycle spent|Host time spent', line)])
        rows.append(row)
        (ROOT / 'runs.json').write_text(json.dumps(rows, indent=2) + '\n')
        print(json.dumps(row), flush=True)
print('中位耗时：', {mode: statistics.median(r['elapsed'] for r in rows if r['mode'] == mode) for mode in ['data', 'stores']})
