"""L1 实机验收：旧 Python ELF 与新 Rust ELF 串行运行，分类仍用旧接口。"""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, '/data1/baiyifan/workplace/isla-runner/difftest-xiangshan')
import paging_replay as replay

decoder, provenance = replay.load_decoder(ROOT / 'agents/path_merge_call_support/pt_decode', standard_paging=True)
XS = Path('/data1/baiyifan/workplace/isla-runner/difftest-xiangshan/xiangshan')
fixtures = ROOT / 'tests/testcase_fixtures'
output = ROOT / 'output/testcase-l1'
selected = [('sv39-load-1', 'mprv'), ('sv39-load-3', 'mprv'), ('sv39-store-3', 'mprv'),
            ('sv48-load-0', 'mprv'), ('sv48-store-0', 'mprv'),
            ('sv39-load-0', 'mprv'),
            ('sv39-load-1', 's'), ('sv48-load-0', 's')]
results = []
for name, entry_mode in selected:
    sample = json.loads((fixtures / name / 'sample.json').read_text())
    profile_name = '-'.join(name.split('-')[:2]) + '-profile.json'
    profile = json.loads((fixtures / profile_name).read_text())
    case = replay.platform_case(sample, decoder, profile, replay.platform_hashes(profile)[0])
    assert replay.paging_assembly(case) == (fixtures / name / 'old.S').read_text()
    case['entry_mode'] = entry_mode
    if entry_mode == 's':
        table = (int(sample['pre_registers']['satp']['bits'], 2) & ((1 << 44) - 1)) << 12
        if name.startswith('sv48'):
            root = next(word for word in case['writes'] if word['address'] == table)
            table = ((root['value'] >> 10) & ((1 << 44) - 1)) << 12
        address = table + 16
        assert not any(word['address'] == address for word in case['writes'])
        value = ((0x80000000 >> 12) << 10) | 0xcb
        case['writes'].append(dict(address=address, value=value, expected_value=value, role='harness_fetch'))
        case['writes'].sort(key=lambda word: word['address'])
    old = replay.build_case(case, output / f'old-{entry_mode}-{name}')
    new_dir = output / name if entry_mode == 'mprv' else output / 's-entry' / name
    new = json.loads((new_dir / 'case.json').read_text())
    new['elf_sha256'] = replay.sha256(new['elf'])
    pair = dict(name=name, entry_mode=entry_mode)
    for label, built in [('old', old), ('new', new)]:
        result = replay.run_probe(built, XS / 'build/emu', XS / 'ready-to-run/riscv64-nemu-interpreter-so', timeout=120)
        pair[label] = result
        print(name, entry_mode, label, result['bucket'], result['elapsed'], flush=True)
    pair['same_bucket'] = pair['old']['bucket'] == pair['new']['bucket']
    results.append(pair)
    (ROOT / 'probe/compare.json').write_text(json.dumps(results, indent=2) + '\n')
assert all(pair['same_bucket'] for pair in results)
print(f'分类一致：{len(results)}/{len(results)}', flush=True)
