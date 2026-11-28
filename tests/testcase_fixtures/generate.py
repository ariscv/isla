"""一次性冻结真实样本与旧 Python 金标准，不参与 Rust 运行路径。"""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
BACKUP = Path('/data1/baiyifan/fuzz-baseline-samples/isla-fuzz')
sys.path[:0] = [str(ROOT / 'agents/path_merge_call_support/pt_decode'),
                '/data1/baiyifan/workplace/isla-runner/difftest-xiangshan']
import paging_replay as replay
decoder, provenance = replay.load_decoder(ROOT / "agents/path_merge_call_support/pt_decode", standard_paging=True)

destination = Path(__file__).resolve().parent
manifest = []
for mode in ['sv39', 'sv48']:
    for access in ['load', 'store']:
        category = f'{mode}-{access}-42-difftest'
        source = BACKUP / 'output/fuzz-step8/evaluation/off' / category
        profile = json.loads((source / 'profile.json').read_text())
        (destination / f'{mode}-{access}-profile.json').write_text(json.dumps(profile, indent=2) + '\n')
        selected = []
        seen = set()
        for path in sorted((source / 'fuzz/difftest').glob('*/certified.jsonl')):
            sample = json.loads(path.read_text().splitlines()[0])
            case = replay.platform_case(sample, decoder, profile, replay.platform_hashes(profile)[0])
            success = case['expected']['cause'] == 0
            key = (success, json.dumps(case['decoded']['sequence']), sample['pre_registers']['cur_privilege']['enum'], case['decoded']['failure_reason'])
            if key in seen:
                continue
            seen.add(key)
            selected.append((success, path, sample, case))
        chosen = [row for row in selected if row[0]][:2] + [row for row in selected if not row[0]][:3]
        assert len(chosen) == 5, category
        for index, (success, path, sample, case) in enumerate(chosen):
            name = f'{mode}-{access}-{index}'
            directory = destination / name
            directory.mkdir(exist_ok=True)
            assembly = replay.paging_assembly(case)
            (directory / 'old.S').write_text(assembly)
            (directory / 'sample.json').write_text(json.dumps(sample, separators=(',', ':')) + '\n')
            golden = dict(instruction=case['instruction'], expected=case['expected'], writes=case['writes'],
                          pte_addresses=[e['paddr'] for e in case['decoded']['entries'] if e['role'] != 'data'],
                          registers={f'x{i}': int(sample['pre_registers'][f'x{i}']['bits'], 2)
                                     for i in range(1, 32) if f'x{i}' in sample['pre_registers']},
                          satp=int(sample['pre_registers']['satp']['bits'], 2),
                          source=str(path.relative_to(BACKUP)))
            (directory / 'golden.json').write_text(json.dumps(golden, indent=2) + '\n')
            manifest.append(dict(name=name, profile=f'{mode}-{access}-profile.json', success=success,
                                 privilege=sample['pre_registers']['cur_privilege']['enum'],
                                 reason=case['decoded']['failure_reason']))
(destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest, indent=2))
