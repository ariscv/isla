"""步骤 0 补测：隔离验证真实样本的高地址；每种版本只补跑一次。"""
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
XS = Path('/data1/baiyifan/workplace/isla-runner/difftest-xiangshan/xiangshan')
rows = []
for mode in ['data', 'stores']:
    directory = ROOT / 'high' / mode
    directory.mkdir(parents=True, exist_ok=True)
    for name in ['program.S', 'probe.ld']:
        text = (ROOT / mode / name).read_text().replace('0x80300008', '0x501e4000000')
        (directory / name).write_text(text)
    build = ['riscv64-unknown-elf-gcc', '-nostdlib', '-nostartfiles', '-static', '-fno-pic',
             '-march=rv64gc', '-mabi=lp64d', '-Wl,-T,' + str(directory / 'probe.ld'),
             '-o', str(directory / 'program.elf'), str(directory / 'program.S')]
    subprocess.run(build, capture_output=True, check=True)
    command = ['stdbuf', '-oL', '-eL', str(XS / 'build/emu'), '-i', str(directory / 'program.elf'),
               '--diff', str(XS / 'ready-to-run/riscv64-nemu-interpreter-so'), '-C', '100000']
    started = time.monotonic()
    with (directory / 'run.log').open('w') as log:
        process = subprocess.Popen(command, cwd=directory, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            code = None
    log = re.sub(r'\x1b\[[0-9;]*m', '', (directory / 'run.log').read_text(errors='replace'))
    row = dict(mode=mode, returncode=code, elapsed=time.monotonic()-started, command=command,
               trap=re.findall(r'HIT (?:GOOD|BAD) TRAP[^\n]*', log),
               evidence=[line for line in log.splitlines() if re.search(r'Loading |instrCnt|ELF file detected|first instruction', line)])
    rows.append(row)
    (ROOT / 'high/runs.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(json.dumps(row), flush=True)
