"""在 scheduler 分配的工作目录内启动 emu，记录节点上的路径与退出状态。"""

import json
import os
from pathlib import Path
import subprocess
import sys


def main():
    launcher = Path(sys.argv[1]).expanduser()
    emu = launcher.resolve(strict=True)
    # 部署包通过 run-emu.sh 载入自带的 glibc，再运行同目录的 emu。
    with emu.open('rb') as executable:
        if executable.read(2) == b'#!' and emu.name == 'run-emu.sh':
            emu = (emu.parent / 'emu').resolve(strict=True)
    nemu = Path(os.environ['XIANGSHAN_DIFF_SO']).resolve(strict=True)
    environment = dict(os.environ, XIANGSHAN_DIFF_SO=str(nemu))
    elf = Path('program.elf').resolve(strict=True)
    observer = Path('observer.so').resolve(strict=True)
    evidence = {'emu_path': str(emu), 'nemu_path': str(nemu), 'status': None}
    record = Path('emu-execution.json')

    def publish():
        pending = record.with_suffix('.pending')
        pending.write_text(json.dumps(evidence) + '\n')
        pending.replace(record)

    publish()
    status = subprocess.run([str(launcher), '-i', str(elf), '--diff', str(observer), '-C', sys.argv[2]],
                            env=environment, check=False).returncode
    evidence['status'] = status
    publish()
    return status if status >= 0 else 128 - status


if __name__ == '__main__':
    sys.exit(main())
