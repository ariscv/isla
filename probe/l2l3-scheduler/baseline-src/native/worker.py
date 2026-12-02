#!/usr/bin/env python3
"""通过 SSH 发送的独立标准库 worker；stdin/stdout 是结构化协议。"""
import base64
import fcntl
import errno
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import select
import time
import uuid


class LogSummary:
    """增量读取节点日志，只保存最后快照和有界错误；不传输产物。"""
    def __init__(self, path, started=None):
        self.path = Path(path)
        self.started = started
        self.last_activity = None
        self.offset = 0
        self.pending = b''
        self.snapshots = {}
        self.errors = []
        self.error_count = 0
        self.problem = None

    def update(self):
        if not self.path.exists():
            return
        with self.path.open('rb') as stream:
            stream.seek(self.offset)
            while True:
                chunk = stream.read(65536)
                if not chunk:
                    break
                self.offset += len(chunk)
                if self.started is not None:
                    self.last_activity = time.monotonic()
                lines = (self.pending + chunk).split(b'\n')
                self.pending = lines.pop()[-65536:]
                for raw in lines:
                    line = raw.decode(errors='replace')
                    if line.startswith(('错误', 'error:')) or any(word in line for word in (
                            'panicked', 'does not exist', 'Poison', '执行错误:')):
                        self.error_count += 1
                        self.errors = (self.errors + [line[:1000]])[-20:]
                        self.problem = line[:1000]
                    for name in ('MERGE_STATS_SNAPSHOT', 'FORK_STATS_SNAPSHOT', 'ARM_UNSUPPORTED_SNAPSHOT'):
                        if line.startswith('[' + name + ']'):
                            try:
                                stats = json.loads(line.split(']', 1)[1])
                            except ValueError:
                                continue
                            self.snapshots[name] = stats
                            reasons = stats.get('failure_reasons', stats.get('reason_counts', {}))
                            # 普通合并拒绝只记录，是否完成由外限及最终执行结果判断。
                            if reasons.get('unknown_extern', 0):
                                self.problem = '合并遇到 unknown_extern'

    def result(self):
        return dict(snapshots=self.snapshots, errors=self.errors, error_count=self.error_count,
                    problem=self.problem, log_bytes=self.offset)


def output_summary(cwd, clause):
    """summary 位于 isarch JSON 首部，不把可能很大的 gen 数组载入内存。"""
    path = Path(cwd) / 'output' / f'rv64_z{clause}.json'
    if not path.exists():
        return None
    with path.open('rb') as stream:
        header = stream.read(65536).decode(errors='replace')
    import re
    match = re.match(r'\s*\{\s*"summary"\s*:\s*', header)
    if not match:
        return None
    try:
        value, end = json.JSONDecoder().raw_decode(header[match.end():])
        return value
    except ValueError:
        return None


def direct_result(cwd, clause, log_summary, argv=()):
    log_summary.update()
    result = log_summary.result()
    result['summary'] = output_summary(cwd, clause)
    for index, token in enumerate(argv):
        if token == '--check-samples-report' or token.startswith('--check-samples-report='):
            name = token.split('=', 1)[1] if '=' in token else argv[index + 1]
            path = Path(cwd) / name
            if path.exists():
                report = json.loads(path.read_text())
                result['sample_report'] = {key: report[key] for key in
                    ('completed', 'sample_total', 'unaccepted_sample_ids', 'inconsistent') if key in report}
    path = Path(cwd) / 'output' / f'rv64_z{clause}.json'
    result['cases'] = None
    if path.exists():
        with path.open('rb') as stream:
            result['cases'] = sum(line.startswith(b'      "path-signature":') for line in stream)
    return result


def process_rss(pid):
    """只统计本任务的后代，不读取其他用户目录。"""
    pending, seen, total = [pid], set(), 0
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        try:
            for line in Path(f'/proc/{current}/status').read_text().splitlines():
                if line.startswith('VmRSS:'):
                    total += int(line.split()[1]) * 1024
            pending.extend(map(int, Path(f'/proc/{current}/task/{current}/children').read_text().split()))
        except (FileNotFoundError, ProcessLookupError):
            continue
    return total


def memory_state():
    """Linux节点的可用内存及全机OOM计数；不把空闲页误当可用内存。"""
    fields = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
    counters = dict(line.split() for line in Path('/proc/vmstat').read_text().splitlines())
    return int(fields['MemAvailable'].split()[0]) * 1024, int(counters['oom_kill'])


def progress(cwd, pid, summary, resource_limits=None):
    summary.update()
    now = time.monotonic()
    # 排队时已创建的空文件没有运行期写入；mtime只作诊断，不参与停写判定。
    running = None if summary.started is None else max(0, now - summary.started)
    idle = None if summary.last_activity is None else max(0, now - summary.last_activity)
    result = dict(summary.result(), running_seconds=running, log_idle_seconds=idle,
                  rss_bytes=process_rss(pid), updated=time.time(),
                  log_mtime=summary.path.stat().st_mtime if summary.path.exists() else None,
                  free_bytes=shutil.disk_usage(cwd).free)
    limits = resource_limits or {}
    rss_limit = limits.get('rss_limit_bytes', 32 * 1024**3)
    memory_floor = limits.get('min_available_memory_bytes', 0)
    if rss_limit and result['rss_bytes'] > rss_limit:
        result['problem'] = f'本任务 RSS 超过 {rss_limit / 1024**3:g}GiB'
    if memory_floor or limits.get('stop_on_oom'):
        available, oom_count = memory_state()
        result.update(memory_available_bytes=available, oom_kill_count=oom_count)
        if memory_floor and available < memory_floor:
            result['problem'] = f'节点可用内存低于 {memory_floor / 1024**3:g}GiB'
        if limits.get('stop_on_oom'):
            if not hasattr(summary, 'oom_kill_baseline'):
                summary.oom_kill_baseline = oom_count
            if oom_count > summary.oom_kill_baseline:
                result['problem'] = '检测到节点OOM计数增加'
    if result['free_bytes'] < 80 * 1024**3:
        result['problem'] = '节点可用空间低于 80GiB'
    stall = limits.get('log_stall_seconds', 1800)
    if stall and running is not None and idle is not None and idle > stall:
        result['problem'] = f'日志超过 {stall / 60:g} 分钟未更新'
    return result


DISCONNECTED = False
ACTIVE_CHILD = None
PENDING = b''


def read_line():
    global PENDING
    while b'\n' not in PENDING:
        chunk = os.read(0, 65536)
        if not chunk:
            if PENDING:
                raise EOFError('不完整的协议消息')
            return b''
        PENDING += chunk
    line, PENDING = PENDING.split(b'\n', 1)
    return line


def read_bytes(size):
    global PENDING
    if PENDING:
        chunk, PENDING = PENDING[:size], PENDING[size:]
        return chunk
    return os.read(0, size)


def emit(value):
    global DISCONNECTED
    if DISCONNECTED:
        return
    payload = memoryview((json.dumps(value, ensure_ascii=False) + '\n').encode())
    deadline = time.monotonic() + 2
    while payload:
        try:
            # 日志管道拥塞不得阻塞控制消息和租约清理。
            if not select.select([], [1], [], max(0, deadline - time.monotonic()))[1]:
                DISCONNECTED = True
                return
            written = os.write(1, payload)
            payload = payload[written:]
        except BlockingIOError:
            continue
        except BrokenPipeError:
            DISCONNECTED = True
            return


def save(path, value):
    temp = path.with_name(path.name + '.tmp-' + uuid.uuid4().hex)
    temp.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
    os.replace(temp, path)


def safe(root, name):
    path = root / name
    if (Path(name).is_absolute() or '..' in Path(name).parts
            or not path.resolve().is_relative_to(root.resolve())):
        raise ValueError('路径越界')
    return path


def object_path(cache, key):
    if len(key) != 66 or key[-2:] not in ('-x', '-r') or any(c not in '0123456789abcdef' for c in key[:64]):
        raise ValueError('非法对象标识')
    return cache / 'objects' / key


def stage(base, request):
    cache = safe(base / 'cache', request['workspace'])
    (cache / 'objects').mkdir(parents=True, exist_ok=True)
    with (cache / 'stage.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        unique = {entry['digest']: entry for entry in request['entries'].values()}
        missing = []
        for key, entry in unique.items():
            target = object_path(cache, key)
            if (type(entry['size']) is not int or entry['size'] < 0
                    or entry['mode'] != (0o555 if key.endswith('-x') else 0o444)
                    or target.is_symlink()):
                raise ValueError('非法缓存对象元数据')
            if target.is_file() and target.stat().st_size == entry['size']:
                continue
            if request.get('local') and entry.get('source'):
                source = Path(entry['source'])
                if source.is_file() and source.stat().st_size == entry['size']:
                    # source 是主控已冻结的只读对象，绝不链接原始工作文件。
                    if target.exists():
                        raise RuntimeError('缓存对象大小冲突')
                    try:
                        os.link(source, target)
                    except OSError as error:
                        if error.errno != errno.EXDEV:
                            raise
                        temporary = target.with_name('.partial-' + uuid.uuid4().hex)
                        try:
                            shutil.copy2(source, temporary)
                            os.replace(temporary, target)
                        finally:
                            temporary.unlink(missing_ok=True)
                    continue
            missing.append(key)
        emit({'missing': missing})
        for key in missing:
            entry = unique[key]
            fd, temporary = tempfile.mkstemp(dir=cache / 'objects', prefix='.partial-')
            digest = hashlib.sha256()
            try:
                remaining = entry['size']
                with os.fdopen(fd, 'wb') as stream:
                    while remaining:
                        chunk = read_bytes(min(1024 * 1024, remaining))
                        if not chunk:
                            raise EOFError('缓存传输中断')
                        remaining -= len(chunk)
                        digest.update(chunk)
                        stream.write(chunk)
                if digest.hexdigest() != key[:64]:
                    raise RuntimeError('缓存内容校验失败')
                os.chmod(temporary, entry['mode'])
                os.replace(temporary, object_path(cache, key))
            finally:
                Path(temporary).unlink(missing_ok=True)
        generation = safe(cache / 'generations', request['generation'])
        generation.mkdir(parents=True, exist_ok=True)
        save(generation / 'manifest.json', request['entries'])
        (generation / 'READY').touch()
        emit({'ready': True, 'transferred_bytes': sum(unique[k]['size'] for k in missing)})


def owner(base, request):
    with (base / 'owner.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        unfinished = [str(p.parent) for p in pending_attempts(base)]
        unfinished += [str(p) for p in (base / 'local-unknown').glob('*.json')]
        if unfinished:
            raise RuntimeError('存在未确认的旧 attempt，须先取回证据：' + ', '.join(unfinished[:5]))
        cpus = min(os.cpu_count() or 1, len(os.sched_getaffinity(0)))
        for tool in ('bash', 'timeout', 'python3'):
            if not shutil.which(tool):
                raise RuntimeError('缺少原生工具：' + tool)
        emit({'ready': True, 'cpus': cpus, 'machine': platform.machine(), 'python': sys.version,
              'kernel': platform.release(), 'base': str(base)})
        # run 结束前持续持锁；断线时等待 attempt 的租约清理完成。
        while True:
            line = read_line()
            if not line or json.loads(line).get('close'):
                break
        deadline = time.monotonic() + 75
        while time.monotonic() < deadline:
            pending = [p for p in (base / 'jobs').glob('*/attempt-*/task.json')
                       if not (p.parent / 'result.json').exists()]
            if not pending:
                return
            time.sleep(.2)



def detach(session_lock=None):
    """只分离本次 worker；任务仍由原监督器清理其后代。"""
    pid = os.fork()
    if pid:
        return pid
    if session_lock is not None:
        session_lock.close()
    os.setsid()
    signal.signal(signal.SIGHUP, signal.SIG_IGN)
    null = os.open(os.devnull, os.O_RDWR)
    for fd in (0, 1, 2):
        os.dup2(null, fd)
    if null > 2:
        os.close(null)
    return 0


def pending_attempts(base):
    paths = list((base / 'jobs').glob('*/attempt-*/task.json'))
    paths += list((base / 'jobs').glob('*/attempt-*/accepted.json'))
    return [p for p in paths if not (p.parent / 'result.json').is_file()
            or not json.loads((p.parent / 'result.json').read_text()).get('execution_confirmed', False)]



def session_action(function):
    def locked(base, request):
        with (base / 'owner-session.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return function(base, request, lock)
    return locked


@session_action
def resilient_owner(base, request, session_lock):
    session_path = base / 'owner-session.json'
    with (base / 'owner.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            session = json.loads(session_path.read_text()) if session_path.exists() else {}
            if session.get('session') != request['session']:
                raise RuntimeError('节点被其他 controller 占用')
            # 只有同一 controller 身份可延长已有 owner 的租约。
            session['last'] = time.monotonic()
            save(session_path, session)
        else:
            if pending_attempts(base) or list((base / 'local-unknown').glob('*.json')):
                raise RuntimeError('存在未确认的旧 attempt，须先取回证据')
            for tool in ('bash', 'timeout', 'python3'):
                if not shutil.which(tool):
                    raise RuntimeError('缺少原生工具：' + tool)
            session = dict(session=request['session'], last=time.monotonic(),
                           grace_seconds=request['grace_seconds'])
            save(session_path, session)
            pid = detach(session_lock)
            if not pid:
                try:
                    while True:
                        current = json.loads(session_path.read_text())
                        if time.monotonic() - current['last'] > current['grace_seconds']:
                            break
                        time.sleep(min(.2, current['grace_seconds'] / 3))
                finally:
                    os._exit(0)
        emit(dict(ready=True, cpus=min(os.cpu_count() or 1, len(os.sched_getaffinity(0))),
                  machine=platform.machine(), base=str(base)))


@session_action
def launch(base, request, session_lock):
    session = json.loads((base / 'owner-session.json').read_text())
    if (session['session'] != request['session'] or
            time.monotonic() - session['last'] > session['grace_seconds']):
        raise RuntimeError('owner 租约失效，拒绝启动')
    job = safe(base / 'jobs', request['job_id'])
    job.mkdir(parents=True, exist_ok=True)
    attempt = safe(job, 'attempt-' + request['attempt_id'])
    with (job / 'launch.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not attempt.exists():
            attempt.mkdir()
            save(attempt / 'accepted.json', request)
            save(attempt / 'control.json', dict(last=time.monotonic(), cancel=False))
            pid = detach(session_lock)
            if not pid:
                lock.close()
                try:
                    execute(base, dict(request, detached=True))
                except Exception as error:
                    # 不伪造监督器已结束；保留异常供主控隔离与重排。
                    save(attempt / 'worker-error.json', dict(error=str(error)))
                finally:
                    if ACTIVE_CHILD is not None and ACTIVE_CHILD.poll() is None:
                        ACTIVE_CHILD.terminate()
                        ACTIVE_CHILD.wait(timeout=35)
                    os._exit(0)
        emit(dict(accepted=True, attempt=str(attempt)))



@session_action
def release_owner(base, request, session_lock):
    path = base / 'owner-session.json'
    session = json.loads(path.read_text()) if path.exists() else {}
    if session.get('session') == request['session']:
        session['last'] = 0
        save(path, session)
        session_lock.close()
        with (base / 'owner.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
    emit(dict(released=True))


def observe(base, request):
    attempt = safe(safe(base / 'jobs', request['job_id']), 'attempt-' + request['attempt_id'])
    if not attempt.is_dir():
        return dict(unknown=True)
    control = attempt / 'control.json'
    old = json.loads(control.read_text()) if control.exists() else {}
    save(control, dict(last=time.monotonic(), cancel=old.get('cancel', False) or request.get('cancel', False)))
    if (attempt / 'result.json').is_file():
        return dict(result=json.loads((attempt / 'result.json').read_text()))
    reply = dict(pending=True)
    running = attempt / 'running.json'
    if running.exists():
        info = json.loads(running.read_text())
        try:
            stat = Path(f"/proc/{info['worker_pid']}/stat").read_text().rsplit(') ', 1)[1].split()
            alive = stat[0] not in ('Z', 'X') and stat[19] == info['worker_start']
        except (FileNotFoundError, ProcessLookupError):
            alive = False
        if alive:
            reply['attempt'] = str(attempt)
        else:
            reply['worker-error'] = dict(error='worker 已退出但最终证据缺失')
    log = attempt / 'work/stdout.log'
    if request.get('log_offset') is not None and log.exists():
        with log.open('rb') as stream:
            stream.seek(max(request['log_offset'], log.stat().st_size - 4096))
            chunk = stream.read(4096)
            if chunk:
                reply.update(log=base64.b64encode(chunk).decode(), log_offset=stream.tell())
    for name in ('progress', 'worker-error'):
        path = attempt / (name + '.json')
        if path.exists():
            reply[name] = json.loads(path.read_text())
    return reply

def execute(base, request):
    global ACTIVE_CHILD
    job = safe(base / 'jobs', request['job_id'])
    attempt = safe(job, 'attempt-' + request['attempt_id'])
    (base / 'jobs').mkdir(parents=True, exist_ok=True)
    with safe(base / 'jobs', request['job_id'] + '.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        job.mkdir(exist_ok=True)
        if attempt.exists() and not request.get('detached'):
            if (attempt / 'result.json').exists():
                emit({'result': json.loads((attempt / 'result.json').read_text())})
                return
            raise RuntimeError('相同 lease 已启动，拒绝重复运行')
        attempt.mkdir(exist_ok=request.get('detached', False))
    work = attempt / 'work'
    root = work / 'root'
    root.mkdir(parents=True)
    manifest = request['manifest']
    cache = safe(base / 'cache', request['workspace'])
    generation = safe(cache / 'generations', request['generation'])
    if not (generation / 'READY').is_file():
        raise RuntimeError('generation 尚未 READY')
    for logical, entry in manifest['entries'].items():
        destination = safe(root, logical)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.symlink_to(object_path(cache, entry['digest']))
    cwd = safe(root, manifest['cwd'])
    cwd.mkdir(parents=True, exist_ok=True)
    for name in ('output/log', 'output/trace', 'output/process', 'outputs'):
        (cwd / name).mkdir(parents=True, exist_ok=True)
    for name in manifest['outputs']:
        output = safe(cwd, name)
        if name in manifest.get('output_directories', ['output', 'outputs']) or name.endswith('/'):
            output.mkdir(parents=True, exist_ok=True)
        else:
            output.parent.mkdir(parents=True, exist_ok=True)
    command = list(manifest['effective_argv'])
    loader = manifest.get('loader')
    if loader:
        i = manifest['binary_index']
        library_dir = os.path.relpath(root / '_runtime', cwd)
        command[i:i] = [library_dir + '/' + loader, '--library-path', library_dir,
                         '--argv0', command[i]]
    # 使用远端已预检的 timeout/Python，保留全部业务参数。
    command[0] = sys.executable
    (work / 'tmp').mkdir()
    control = {'last': time.monotonic(), 'cancel': False}
    signal.signal(signal.SIGTERM, lambda number, frame: control.update(cancel=True))
    signal.signal(signal.SIGINT, lambda number, frame: control.update(cancel=True))
    save(attempt / 'task.json', request)
    try:
        with (work / 'stdout.log').open('wb') as log:
            child = subprocess.Popen(command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                     env=dict(os.environ, **manifest['environment'], TMPDIR=str(work / 'tmp')))
    except OSError as error:
        result = dict(job_id=request['job_id'], attempt_id=request['attempt_id'], node=request['node'],
                      attempt=str(attempt), return_code=125, execution_confirmed=True,
                      infrastructure_error=str(error), retrieval='complete')
        save(attempt / 'result.json', result)
        emit({'result': result})
        return
    ACTIVE_CHILD = child
    save(attempt / 'running.json', {'supervisor_pid': child.pid, 'worker_pid': os.getpid(),
                                   'worker_start': Path('/proc/self/stat').read_text().rsplit(') ', 1)[1].split()[19],
                                   'started': time.time(), 'effective_argv': command})
    emit({'state': 'RUNNING', 'attempt': str(attempt), 'pid': child.pid})
    # 同一事件循环读取控制通道，避免守护线程在 Python 退出时持有 stdin 锁。
    global PENDING
    controls, PENDING = PENDING, b''
    control_closed = False
    stopping = False
    lease_expired = False
    sent = 0
    offset = 0
    next_log = 0
    started = time.monotonic()
    summary = LogSummary(work / 'stdout.log', started=started) if manifest.get('direct') else None
    next_progress = 0
    last_problem = None
    while child.poll() is None:
        if request.get('detached'):
            renewal = json.loads((attempt / 'control.json').read_text())
            control['last'] = renewal['last']
            control['cancel'] = control['cancel'] or renewal.get('cancel', False)
        if not request.get('detached') and not control_closed and select.select([0], [], [], 0)[0]:
            chunk = os.read(0, 65536)
            if chunk:
                controls += chunk
            else:
                control_closed = True
                control['cancel'] = True
        while b'\n' in controls:
            line, controls = controls.split(b'\n', 1)
            message = json.loads(line)
            control['last'] = time.monotonic()
            if message.get('cancel'):
                control['cancel'] = True
        lease_expired = lease_expired or time.monotonic() - control['last'] > request.get('lease_seconds', 60)
        if (DISCONNECTED and not request.get('detached')) or control['cancel'] or lease_expired:
            try:
                supervisor_ready = bool(Path(f'/proc/{child.pid}/task/{child.pid}/children').read_text().strip())
            except FileNotFoundError:
                supervisor_ready = False
            if not stopping and (supervisor_ready or time.monotonic() - started > 2):
                try:
                    child.terminate()  # 原监督器负责其另建 session 的 timeout 与后代。
                except ProcessLookupError:
                    pass
                stopping = True
        if summary and time.monotonic() >= next_progress:
            report = progress(cwd, child.pid, summary, manifest.get('resource_limits'))
            if request.get('detached'):
                save(attempt / 'progress.json', report)
            emit({'progress': report})
            if report.get('problem'):
                last_problem = report['problem']
                control['cancel'] = True
            next_progress = time.monotonic() + 5
        if time.monotonic() >= next_log and (summary or sent < 1024 * 1024):
            with (work / 'stdout.log').open('rb') as stream:
                if summary:
                    stream.seek(max(offset, (work / 'stdout.log').stat().st_size - 4096))
                else:
                    stream.seek(offset)
                chunk = stream.read(4096 if summary else min(4096, 1024 * 1024 - sent))
                offset = stream.tell() - len(chunk)
            if chunk:
                emit({'log': base64.b64encode(chunk).decode(), 'offset': offset})
                offset += len(chunk)
                sent += len(chunk)
            next_log = time.monotonic() + 1
        time.sleep(.05)
    # 快任务可能在第一次定时 tail 前退出，仍回传首块实时日志。
    if sent == 0:
        with (work / 'stdout.log').open('rb') as stream:
            chunk = stream.read(4096)
        if chunk:
            emit({'log': base64.b64encode(chunk).decode(), 'offset': 0})
    code = child.wait()
    code = code if code >= 0 else 128 - code
    with (work / 'stdout.log').open('rb') as stream:
        stream.seek(max(0, (work / 'stdout.log').stat().st_size - 65536))
        tail = stream.read(65536)
    evidence = {}
    clause = manifest.get('clause') or command[command.index('--clause') + 1]
    for path in [(cwd / 'output/process' / f'{clause}-{child.pid}.json')]:
        if path.is_file() and path.stat().st_size <= 1024 * 1024:
            evidence[path.name] = json.loads(path.read_text())
    statuses = {p.name: p.read_text()[:65536] for p in (cwd / 'output').glob('status.*.log')}
    artifacts = []
    for path in (() if manifest.get('direct') else work.rglob('*')):
        if path.is_file() and not path.is_symlink():
            artifacts.append({'path': path.relative_to(attempt).as_posix(), 'size': path.stat().st_size,
                              'partial': code != 0})
    result = {'job_id': request['job_id'], 'attempt_id': request['attempt_id'],
              'node': request['node'], 'attempt': str(attempt), 'return_code': code,
              'cancelled': stopping, 'elapsed_seconds': time.monotonic() - started,
              'tail': base64.b64encode(tail).decode(), 'evidence': evidence, 'statuses': statuses,
              'artifacts': artifacts, 'effective_argv': command, 'retrieval': 'complete',
              'execution_confirmed': len(evidence) == 1
                  and next(iter(evidence.values())).get('return_code') == code
                  and next(iter(evidence.values())).get('supervisor_pid') == child.pid
                  and next(iter(evidence.values())).get('cwd') == str(cwd)}
    if not result['execution_confirmed']:
        result['infrastructure_error'] = '监督器退出证据缺失或不一致，不能确认后代结束'
        result['remote_state'] = 'unknown'
        result['return_code'] = 125
    if request.get('detached') and lease_expired:
        result['infrastructure_lost'] = True
    if summary:
        result.update(direct_result(cwd, clause, summary, command))
    if last_problem:
        result['problem'] = last_problem
    save(attempt / 'result.json', result)
    emit({'result': result})


def data(base, request):
    if request['action'] == 'list':
        emit([{'job_id': p.name, 'attempts': [a.name for a in sorted(p.glob('attempt-*'))]}
              for p in sorted((base / 'jobs').iterdir()) if p.is_dir()] if (base / 'jobs').exists() else [])
        return
    job_id = request['job_id']
    if len(job_id) != 32 or any(c not in '0123456789abcdef' for c in job_id):
        raise ValueError('非法 job-id')
    (base / 'jobs').mkdir(parents=True, exist_ok=True)
    with (base / 'jobs' / (job_id + '.lock')).open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        job = safe(base / 'jobs', job_id)
        attempts = sorted(job.glob('attempt-*'))
        if not attempts or any(not (p / 'result.json').is_file() for p in attempts):
            raise RuntimeError('任务不存在或 attempt 未确认结束')
        if request['action'] == 'summary':
            emit([json.loads((p / 'result.json').read_text()) for p in attempts])
        elif request['action'] == 'delete':
            if any(not json.loads((p / 'result.json').read_text()).get('execution_confirmed', False) for p in attempts):
                raise RuntimeError('执行退出证据未确认，拒绝删除')
            shutil.rmtree(job)
            emit({'deleted': job_id})
        elif request['action'] == 'fetch':
            os.set_blocking(1, True)
            with tarfile.open(fileobj=sys.stdout.buffer, mode='w|gz', dereference=False) as archive:
                archive.add(job, arcname=job_id)
        else:
            raise ValueError('未知数据操作')


def disk_usage(paths):
    """du 不跟随输入链接，按实际分配块计数，并消除父子路径重复。"""
    roots = []
    for path in sorted({Path(p).resolve() for p in paths}, key=lambda p: len(p.parts)):
        if path.exists() and not any(path.is_relative_to(parent) for parent in roots):
            roots.append(path)
    total = 0
    deadline = time.monotonic() + 45
    for path in roots:
        for attempt in range(3):
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError('du资源扫描在45秒内未完成')
            try:
                result = subprocess.run(['du', '-s', '-B1', '--', str(path)], capture_output=True, text=True,
                                        env=dict(os.environ, LC_ALL='C'), timeout=remaining)
            except subprocess.TimeoutExpired as error:
                raise TimeoutError('du资源扫描在45秒内未完成，扫描子进程已清理') from error
            if result.returncode == 0:
                total += int(result.stdout.split()[0])
                break
            # 原子写入会删除临时文件；部分扫描结果不能计入总量，须重新完整扫描。
            errors = result.stderr.strip().splitlines()
            vanished = result.returncode == 1 and errors and all(
                line.startswith('du: ') and line.endswith(': No such file or directory') for line in errors)
            if not vanished or attempt == 2:
                raise RuntimeError(f'du 资源扫描失败 {path} ({result.returncode})：{result.stderr.strip()}')
    return total


def usage(base, request):
    paths = [base, *request.get('extra_paths', [])]
    started = time.monotonic()
    if request.get('progress'):
        emit({'usage_phase': '读取可用空间'})
    free = shutil.disk_usage(base).free
    free_done = time.monotonic()
    if request.get('progress'):
        emit({'usage_phase': 'du完整缓存扫描'})
    cache = disk_usage(paths)
    return dict(free_bytes=free, cache_bytes=cache,
                timings=dict(free_seconds=free_done-started, du_seconds=time.monotonic()-free_done))


def prune_cache(base):
    """只有无主控且全部退出已确认时，回收没有 attempt 引用的缓存对象。"""
    with (base / 'owner.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if pending_attempts(base):
            raise RuntimeError('存在未确认 attempt，拒绝清理缓存')
        used = {}
        generations = {}
        for task in (base / 'jobs').glob('*/attempt-*/task.json'):
            result = task.parent / 'result.json'
            if not result.exists() or not json.loads(result.read_text()).get('execution_confirmed'):
                raise RuntimeError('存在未确认 attempt，拒绝清理缓存')
            record = json.loads(task.read_text())
            used.setdefault(record['workspace'], set()).update(
                entry['digest'] for entry in record['manifest']['entries'].values())
            generations.setdefault(record['workspace'], set()).add(record['generation'])
        freed = 0
        for cache in (base / 'cache').iterdir() if (base / 'cache').exists() else []:
            for path in (cache / 'objects').iterdir() if (cache / 'objects').exists() else []:
                if path.name not in used.get(cache.name, set()):
                    freed += path.stat().st_blocks * 512
                    path.unlink()
            for path in (cache / 'generations').iterdir() if (cache / 'generations').exists() else []:
                if path.name not in generations.get(cache.name, set()):
                    shutil.rmtree(path)
        return dict(freed_bytes=freed)


def main():
    os.set_blocking(1, False)
    request = json.loads(read_line())
    base = Path(request['work_dir']).expanduser().resolve() / 'native'
    base.mkdir(parents=True, exist_ok=True)
    action = request['action']
    if action == 'stage':
        stage(base, request)
    elif action == 'owner':
        owner(base, request)
    elif action == 'resilient-owner':
        resilient_owner(base, request)
    elif action == 'release-owner':
        release_owner(base, request)
    elif action == 'launch':
        launch(base, request)
    elif action == 'observe':
        emit(observe(base, request))
    elif action == 'execute':
        execute(base, request)
    elif action == 'usage':
        emit(usage(base, request))
    elif action == 'prune-cache':
        emit(prune_cache(base))
    elif action == 'inspect':
        path = safe(safe(base / 'jobs', request['job_id']), 'attempt-' + request['attempt_id'])
        if (path / 'result.json').is_file():
            emit({'result': json.loads((path / 'result.json').read_text())})
        else:
            emit({'unknown': True, 'exists': path.exists()})
    else:
        data(base, request)


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        print('native worker: ' + str(error), file=sys.stderr, flush=True)
        raise SystemExit(125)
    finally:
        if ACTIVE_CHILD is not None and ACTIVE_CHILD.poll() is None:
            try:
                ACTIVE_CHILD.terminate()
            except ProcessLookupError:
                pass
            ACTIVE_CHILD.wait(timeout=30)
