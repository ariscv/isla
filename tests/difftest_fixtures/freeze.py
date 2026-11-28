"""只读冻结历史差分证据；不调用 Python 分类器，不参与生产执行。"""
from pathlib import Path
import collections
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
BACKUP = Path('/data1/baiyifan/fuzz-baseline-samples/isla-fuzz')
DEST = Path(__file__).resolve().parent
# 直接读取已知的差分目录，避免递归进入求解器缓存。
paths = list((BACKUP / 'output/fuzz-step8/evaluation/off').glob('*-difftest/fuzz/difftest/input-*/result.json'))
paths.extend((BACKUP / 'output/fuzz-step7/initial-1').glob('*-difftest/fuzz/difftest/input-*/result.json'))
paths.extend((BACKUP / 'output/fuzz-step7/sv48-retry').glob('*-difftest/fuzz/difftest/input-*/result.json'))
paths = sorted(set(paths))
groups = collections.defaultdict(list)
counts = collections.Counter()
failures = []
for path in paths:
    result = json.loads(path.read_text())
    counts[result['bucket']] += 1
    directory = path.parent
    if result.get('phase') == 'worker' or not (directory / 'case.json').exists():
        failures.append(dict(source=str(directory.relative_to(BACKUP)), result=result))
        continue
    case = json.loads((directory / 'case.json').read_text())
    key = (result['bucket'], result.get('isla_consistent_side'),
           result.get('mismatch', {}).get('known_rule'), case.get('access'),
           case.get('decoded', {}).get('mode'), case.get('decoded', {}).get('failure_reason'),
           case.get('prestate_context', {}).get('privilege'))
    groups[key].append((directory, result, case))
selected = []
while len(selected) < 256 and groups:
    for key in list(groups):
        selected.append(groups[key].pop(0))
        if not groups[key]:
            del groups[key]
        if len(selected) == 256:
            break
manifest = []
for index, (directory, result, case) in enumerate(selected):
    original = directory / 'certified.jsonl'
    assert original.exists(), directory
    sample = json.loads(original.read_text().splitlines()[0])
    profile_path = next(parent / 'profile.json' for parent in directory.parents
                        if (parent / 'profile.json').exists())
    profile = json.loads(profile_path.read_text())
    log_path = directory / 'difftest.log.gz'
    log = gzip.decompress(log_path.read_bytes()).decode(errors='replace') if log_path.exists() else (directory / 'difftest.log').read_text(errors='replace')
    trace_path = directory / 'native-nemu-trace.jsonl'
    trace = [json.loads(line) for line in trace_path.read_text().splitlines()] if trace_path.exists() else []
    record = dict(source=str(directory.relative_to(BACKUP)), sample=sample, profile=profile,
                  symbols=case['symbols'], expected=case['expected'],
                  decoded=case['decoded'], result=result, trace=trace, log=log)
    name = f'{index:03}.json'
    log_name = f'{index:03}.log.gz'
    (DEST / log_name).write_bytes(gzip.compress(record.pop('log').encode(), mtime=0))
    record['log_file'] = log_name
    (DEST / name).write_text(json.dumps(record, ensure_ascii=False, separators=(',', ':')) + '\n')
    manifest.append(dict(name=name, source=record['source'], bucket=result['bucket'],
                         side=result.get('isla_consistent_side'), rule=result.get('mismatch', {}).get('known_rule')))
(DEST / 'manifest.json').write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')
summary = dict(total=len(paths), buckets=dict(counts), frozen=len(manifest),
               selected_buckets=dict(collections.Counter(r['bucket'] for r in manifest)),
               rules=dict(collections.Counter(r['rule'] for r in manifest if r['rule'])))
(DEST / 'failures.json').write_text(json.dumps(failures, ensure_ascii=False, indent=2) + '\n')
(DEST / 'inventory.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(summary, ensure_ascii=False), flush=True)
