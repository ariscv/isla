#!/usr/bin/env python3
"""把直接 isarch 命令交给原生调度器；默认只回传日志、快照及退出摘要。"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scheduler.native.common import ROOT, SCHEDULER, atomic_json, load_config
from scheduler.native.inputs import describe, options
from scheduler.native.resilience import shutdown_timeout, write_summary


def prepare_command(entry, cwd, timeout, supervisor, threads=None):
    argv = list(entry['argv'])
    if not argv or not Path(argv[0]).name.startswith('isarch'):
        raise ValueError('命令必须直接以 isarch 开头；外限由 --timeout 指定')
    clauses = [value for index, key, value, sep in options(argv, 1) if key == '--clause']
    if len(clauses) != 1:
        raise ValueError('必须指定唯一的 --clause')
    command = ['python3', str(supervisor), 'run', '--clause', clauses[0], '--',
               'timeout', '--signal=TERM', '--kill-after=30s', timeout, *argv]
    description = describe(command, cwd, direct=True)
    if threads is not None and description['cores'] != threads:
        raise ValueError('--threads 与 isarch 的 -T 不一致')
    return command


INCOMPLETE_COUNTS = ('errors', 'unfinished-paths', 'execution-timeouts', 'smt-timeouts',
                     'omitted-cases', 'model-query-timeouts', 'pending-batches')


def wall_timeout(result):
    """只放行监督器已确认的纯外部墙钟超时，不掩盖同时出现的错误。"""
    return (result.get('execution_confirmed') and result.get('outcome') == 'timeout'
            and result.get('return_code') == 124 and result.get('timed_out')
            and not result.get('cancelled') and not result.get('problem')
            and not result.get('error_count')
            and not any((result.get('summary') or {}).get(k, 0) for k in INCOMPLETE_COUNTS))


def stops_batch(result, continue_on_timeout=False):
    if (not result.get('execution_confirmed') or result.get('problem') or result.get('error_count')
            or any((result.get('summary') or {}).get(k, 0) for k in INCOMPLETE_COUNTS)):
        return True
    if result.get('outcome') in ('finished', 'not-applicable') and result['return_code'] == 0:
        return False
    if (result.get('outcome') == 'interrupted' and result['return_code'] == 143
            and result.get('cancelled')):
        return False
    return not (continue_on_timeout and wall_timeout(result))


def outcome(result):
    code = result['return_code']
    if not result.get('execution_confirmed'):
        return 'unknown'
    if result.get('problem') or result.get('error_count'):
        return 'error'
    summary = result.get('summary') or {}
    if any(summary.get(k, 0) for k in INCOMPLETE_COUNTS):
        return 'partial'
    if result.get('cancelled'):
        return 'interrupted'
    if code == 124:
        return 'timeout'
    if code != 0:
        return 'error'
    report = result.get('sample_report')
    if report is not None and (not report.get('completed') or report.get('unaccepted_sample_ids')
                               or report.get('inconsistent')):
        return 'sample-error'
    return summary.get('status') if summary.get('status') in ('finished', 'not-applicable') else 'partial'


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', default=str(SCHEDULER / 'nodes.conf'))
    parser.add_argument('--workspace', type=Path, default=ROOT)
    parser.add_argument('--cwd', type=Path, default=Path.cwd())
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--node', action='append', help='只允许指定节点，可重复')
    parser.add_argument('--threads', type=int, help='核对 argv 的线程声明，不改写 -T')
    parser.add_argument('--timeout', default='120m')
    parser.add_argument('--supervisor', type=Path, default=ROOT / 'isla/scripts/solve_process.py')
    parser.add_argument('--batch', type=Path, help='JSON 数组，每项为 {argv, cwd?, id?}')
    parser.add_argument('--cache-root', type=Path, action='append', default=[], help='额外统计的本地缓存目录，可重复')
    parser.add_argument('--queue-depth', type=int, default=16)
    parser.add_argument('--continue-on-timeout', action='store_true',
                        help='纯外部墙钟超时记录后继续派发；批次退出0只表示调度完成，逐项状态见results.jsonl')
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    config = load_config(args.config)
    if args.node and not set(args.node) <= {n['name'] for n in config['nodes']}:
        raise ValueError('选择了配置以外的节点')
    if args.queue_depth < 1:
        raise ValueError('queue-depth 必须为正整数')
    workspace, cwd = args.workspace.resolve(), args.cwd.resolve(strict=True)
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if bool(args.batch) == bool(command):
        raise ValueError('指定 --batch 或一条命令，二者择一')
    entries = json.loads(args.batch.read_text()) if args.batch else [dict(argv=command, cwd=str(cwd))]
    pending = []
    for index, entry in enumerate(entries):
        job_cwd = Path(entry.get('cwd', cwd)).resolve(strict=True)
        job_cwd.relative_to(workspace)
        wrapped = prepare_command(entry, job_cwd, args.timeout, args.supervisor.resolve(strict=True), args.threads)
        pending.append(dict(id=entry.get('id', str(index)), cwd=job_cwd, command=wrapped,
                            clause=wrapped[4], environment=entry.get('environment', {})))
    run = (args.run_dir or SCHEDULER / 'runtime/native/runs' / uuid.uuid4().hex).resolve()
    run.mkdir(parents=True, exist_ok=False)
    atomic_json(run / 'invocation.json', dict(workspace=str(workspace), config=config, node=args.node,
                                              timeout=args.timeout, entries=entries, started=time.time()))
    print('scheduler run: ' + str(run), file=sys.stderr, flush=True)
    received = []
    active = []
    controller = None
    def cancel(number, frame):
        received.append(number)
        (run / 'stop').touch()
    previous = {s: signal.signal(s, cancel) for s in (signal.SIGINT, signal.SIGTERM)}
    code = 0
    try:
        with (run / 'controller.log').open('wb') as log:
            controller = subprocess.Popen([sys.executable, str(SCHEDULER / 'native/controller.py'),
                '--run', str(run), '--direct-storage-guard',
                *(['--continue-on-timeout'] if args.continue_on_timeout else []),
                *[word for path in [run, *args.cache_root, *{entry['cwd'] for entry in pending}]
                  for word in ('--cache-root', str(path.resolve()))], '--config', str(Path(args.config).resolve()), '--workspace', str(workspace),
                *[word for name in args.node or [] for word in ('--node', name)]],
                stdout=log, stderr=log, start_new_session=True)
        deadline = time.monotonic() + 35
        while not (run / 'ready.json').exists():
            if received:
                return 128 + received[0]
            if controller.poll() is not None or time.monotonic() > deadline:
                raise RuntimeError('controller 启动失败，查看 ' + str(run / 'controller.log'))
            time.sleep(.05)
        ready = json.loads((run / 'ready.json').read_text())
        if 'error' in ready:
            raise RuntimeError(ready['error'] + '，查看 ' + str(run / 'preflight.json'))
        for name, report in json.loads((run / 'preflight.json').read_text()).items():
            if 'error' in report:
                print(f'{name} 未接单：{report["error"]}', file=sys.stderr, flush=True)
        next_report = 0
        while pending or active:
            stopping = received or (run / 'stop').exists() or controller.poll() is not None
            if stopping:
                pending.clear()
                (run / 'stop').touch()
            while pending and len(active) < args.queue_depth and not stopping:
                entry = pending.pop(0)
                directory = run / 'clients' / uuid.uuid4().hex
                directory.mkdir(parents=True)
                atomic_json(directory / 'entry.json', dict(entry, cwd=str(entry['cwd'])))
                log = (directory / 'console.log').open('wb')
                env = {k: v for k, v in os.environ.items() if not k.startswith('ISLA_')}
                env.update(ISLA_STATS='1', RUST_BACKTRACE='1', ISLA_SCHEDULER_RUN=str(run))
                for key, value in entry['environment'].items():
                    if key not in ('ISLA_EXPORT_SAMPLES',):
                        raise ValueError('不支持的逐任务环境参数：' + key)
                    if Path(value).is_absolute() or '..' in Path(value).parts:
                        raise ValueError('样本导出必须使用 cwd 内的相对路径')
                    env[key] = value
                child = subprocess.Popen([sys.executable, str(SCHEDULER / 'native/proxy.py'), '--direct',
                                          *entry['command']], cwd=entry['cwd'], env=env,
                                         stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                         start_new_session=True)
                active.append((child, log, entry, directory))
            for item in list(active):
                child, log, entry, directory = item
                if child.poll() is None:
                    continue
                log.close()
                active.remove(item)
                # 每个 proxy 独占 PID；按请求里的启动身份关联 job，不能混用并发结果。
                requests = [p for p in (run / 'requests').glob('*.json')
                            if json.loads(p.read_text()).get('proxy_pid') == child.pid]
                result_path = run / 'jobs' / requests[0].stem / 'result.json' if len(requests) == 1 else None
                result = json.loads(result_path.read_text()) if result_path and result_path.exists() else dict(
                    return_code=125, execution_confirmed=False, infrastructure_error='proxy 缺少最终证据')
                result.update(id=entry['id'], clause=entry['clause'], outcome=outcome(result),
                              timed_out=result['return_code'] == 124 and not result.get('cancelled', False),
                              client_log=str(directory / 'console.log'))
                with (run / 'results.jsonl').open('a') as stream:
                    stream.write(json.dumps(result, ensure_ascii=False) + '\n')
                print(json.dumps(result, ensure_ascii=False), flush=True)
                if stops_batch(result, args.continue_on_timeout):
                    code = result['return_code'] or 1
                    (run / 'stop').touch()
            if time.monotonic() >= next_report:
                reports = {p.parent.name: json.loads(p.read_text()) for p in (run / 'jobs').glob('*/progress.json')}
                atomic_json(run / 'progress.json', dict(updated=time.time(), pending=len(pending),
                    active=len(active), jobs=reports))
                print(json.dumps(dict(progress=str(run / 'progress.json'), active=len(active),
                                      pending=len(pending)), ensure_ascii=False), file=sys.stderr, flush=True)
                next_report = time.monotonic() + 10
            if controller.poll() is not None and active:
                code = 125
                for child, log, entry, directory in active:
                    if child.poll() is None:
                        child.terminate()
            time.sleep(.05)
        if (run / 'problem.json').exists():
            problem = json.loads((run / 'problem.json').read_text())
            if problem.get('infrastructure_error'):
                code = 125
            elif not code:
                code = 1
        if controller.poll() not in (None, 0) and not code:
            code = 125
        return 128 + received[0] if received else code
    except (ValueError, RuntimeError, OSError):
        code = 125
        raise
    finally:
        (run / 'stop').touch()
        for child, log, entry, directory in active:
            if child.poll() is None:
                child.terminate()
            try:
                child.wait(timeout=40)
            finally:
                log.close()
        if controller is not None:
            try:
                controller.wait(timeout=shutdown_timeout(config.get('native', {})))
            except subprocess.TimeoutExpired:
                controller.terminate()
                controller.wait(timeout=40)
        atomic_json(run / 'ended.json', dict(return_code=128 + received[0] if received else code,
                                            controller_return_code=controller.returncode if controller else None))
        write_summary(run, 128 + received[0] if received else code)
        for number, handler in previous.items():
            signal.signal(number, handler)


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (ValueError, RuntimeError, OSError) as error:
        print('scheduler: ' + str(error), file=sys.stderr)
        raise SystemExit(125)
