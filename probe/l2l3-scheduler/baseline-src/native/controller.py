#!/usr/bin/env python3
"""每次 Make 一个主控；文件队列供 proxy 通信，SQLite 保存任务状态。"""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import sqlite3
import subprocess
import sys
import threading
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scheduler.native.cache import Cache
from scheduler.native.common import ENVIRONMENT, atomic_json, load_config, process_identity
from scheduler.native.inputs import describe, runtime_files, sniff
from scheduler.native.qos import QoS
from scheduler.native import transport
from scheduler.native.local import recover
from scheduler.native.resilience import settings, resource_problem as infrastructure_resource_problem


def resource_problem(reports):
    for name, report in reports.items():
        if report.get('free_bytes', float('inf')) < 80 * 1024**3:
            return f'{name} 可用空间低于 80GiB'
    if sum(report.get('cache_bytes', 0) for report in reports.values()) > 150 * 1024**3:
        return '本实测三节点缓存与输出合计超过 150GiB'
    return None


class Controller:
    def __init__(self, run, config, workspace):
        self.run = Path(run)
        self.config = config
        self.workspace = Path(workspace).resolve()
        self.workspace_id = hashlib.sha256(str(self.workspace).encode()).hexdigest()[:24]
        self.resilience = settings(config.get('native', {}))
        self.session = uuid.uuid4().hex
        self.retired = []
        self.owned_nodes = set()
        self.node_stop = threading.Event()
        self.node_threads = []
        self.all_unavailable_since = None
        self.infrastructure_counts = {}
        self.cache = None
        self.qos = QoS(config['nodes'])
        self.lock = threading.RLock()
        self.freeze_lock = threading.Lock()
        self.changed = threading.Event()
        self.jobs = {}
        self.owners = []
        self.threads = []
        self.frozen = {}
        self.stopping = False
        self.storage_reports = {}
        self.resource_thread = None
        self.resource_stop = threading.Event()
        self.resource_checks = {}
        if config.get('native', {}).get('direct_storage_guard'):
            for node in self.qos.nodes.values():
                node['resource_paused'] = True
        self.extra_cache_paths = []
        self.db = sqlite3.connect(self.run / 'state.sqlite', check_same_thread=False)
        self.db.execute('CREATE TABLE IF NOT EXISTS jobs(id TEXT PRIMARY KEY, state TEXT, record TEXT)')
        self.db.execute('CREATE TABLE IF NOT EXISTS events(id TEXT, state TEXT, timestamp REAL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS attempts(attempt_id TEXT PRIMARY KEY, job_id TEXT, state TEXT, record TEXT)')
        self.db.commit()
        for name in ('requests', 'jobs', 'cancel'):
            (self.run / name).mkdir(exist_ok=True)

    def state(self, job, state, **fields):
        with self.lock:
            job.update(fields, state=state)
            self.db.execute('INSERT OR REPLACE INTO jobs VALUES(?,?,?)',
                            (job['job_id'], state, json.dumps(job)))
            if job.get('attempt_id'):
                self.db.execute('INSERT OR REPLACE INTO attempts VALUES(?,?,?,?)',
                                (job['attempt_id'], job['job_id'], state, json.dumps(job)))
            self.db.execute('INSERT INTO events VALUES(?,?,?)', (job['job_id'], state, time.time()))
            self.db.commit()
            atomic_json(self.run / 'jobs' / job['job_id'] / 'state.json', job)
            if job.get('attempt_id'):
                atomic_json(self.run / 'jobs' / job['job_id'] / 'attempts' / job['attempt_id'] / 'state.json', job)

    def infrastructure_event(self, event, **fields):
        with self.lock:
            record = dict(event=event, timestamp=time.time(), **fields)
            with (self.run / 'infrastructure-events.jsonl').open('a') as stream:
                stream.write(json.dumps(record, ensure_ascii=False) + '\n')
            self.infrastructure_counts[event] = self.infrastructure_counts.get(event, 0) + 1
            atomic_json(self.run / 'infrastructure-summary.json', dict(counts=self.infrastructure_counts,
                        total=sum(self.infrastructure_counts.values()), updated=time.time()))

    def unavailable(self, name, error):
        with self.lock:
            node = self.qos.nodes[name]
            was_online = node['online']
            node.update(online=False, infrastructure_error=str(error))
            if was_online:
                self.infrastructure_event('node_unavailable', node=name, error=str(error))
            self.changed.set()

    @staticmethod
    def execution_problem(result):
        counts = ('errors', 'unfinished-paths', 'execution-timeouts', 'smt-timeouts',
                  'omitted-cases', 'model-query-timeouts', 'pending-batches')
        return bool(result.get('problem') or result.get('error_count') or
                    any((result.get('summary') or {}).get(k, 0) for k in counts))

    def remote_event(self, job, message):
        directory = self.run / 'jobs' / job['job_id']
        if 'progress' in message:
            atomic_json(directory / 'progress.json', message['progress'])
            if message['progress'].get('problem'):
                atomic_json(self.run / 'problem.json', dict(job_id=job['job_id'], **message['progress']))
                (self.run / 'stop').touch()

    def requeue_lost(self, job, error):
        with self.lock:
            old = dict(job)
            self.state(old, 'LOST', infrastructure_error=str(error))
            self.retired.append(old)
            progress = self.run / 'jobs' / job['job_id'] / 'progress.json'
            if progress.exists():
                atomic_json(progress.parent / 'attempts' / old['attempt_id'] / 'progress.json',
                            json.loads(progress.read_text()))
                progress.unlink(missing_ok=True)
            self.qos.release(job['job_id'])
            self.unavailable(job['node'], error)
            self.infrastructure_event('attempt_requeued', job_id=job['job_id'], node=job['node'],
                                      attempt_id=job['attempt_id'], error=str(error))
            job['attempt_id'] = uuid.uuid4().hex
            for key in ('attempt', 'return_code', 'remote_manifest'):
                job.pop(key, None)
            self.qos.nodes[old['node']]['execution_paused'] = True
            self.state(job, 'WAITING')
            self.changed.set()

    def recover_remote(self, job, error):
        self.unavailable(job['node'], error)
        node = self.qos.nodes[job['node']]
        node['execution_paused'] = True
        self.state(job, 'DISCONNECTED', infrastructure_error=str(error))
        self.infrastructure_event('attempt_disconnected', node=job['node'], job_id=job['job_id'],
                                  attempt_id=job['attempt_id'], error=str(error))
        deadline = time.monotonic() + self.resilience['grace_seconds']
        failures = 0
        while time.monotonic() < deadline:
            try:
                reply = transport.observe(node, job['job_id'], job['attempt_id'], self.cancelled(job),
                                          timeout=self.resilience['rpc_timeout'])
                self.remote_event(job, reply)
                result = reply.get('result')
                if result is not None:
                    if not result.get('execution_confirmed') and not self.execution_problem(result):
                        # 远端退出证据缺失仍属于节点基础设施问题；宽限内继续取证。
                        if self.node_stop.wait(self.resilience['probe_interval']):
                            break
                        continue
                    self.infrastructure_event('attempt_recovered', node=job['node'], job_id=job['job_id'],
                                              attempt_id=job['attempt_id'])
                    if result.get('infrastructure_lost') and not self.execution_problem(result) and not self.cancelled(job):
                        self.requeue_lost(job, 'worker lease expired')
                    else:
                        self.collect_result(job, result)
                    return
                if reply.get('worker-error'):
                    raise RuntimeError(reply['worker-error']['error'])
                if reply.get('attempt'):
                    if job['state'] == 'DISCONNECTED':
                        self.infrastructure_event('attempt_reconnected', node=job['node'], job_id=job['job_id'],
                                                  attempt_id=job['attempt_id'])
                    failures = 0
                    node['execution_paused'] = False
                    # 已重连仍沿用原 attempt；恢复后继续有界轮询，不另起求解。
                    deadline = time.monotonic() + self.resilience['grace_seconds']
                    if job['state'] != 'RUNNING':
                        self.state(job, 'RUNNING', attempt=reply['attempt'])
            except Exception as retry_error:
                failures += 1
                self.unavailable(job['node'], retry_error)
                node['execution_paused'] = True
                if job['state'] != 'DISCONNECTED':
                    self.state(job, 'DISCONNECTED')
                self.infrastructure_event('attempt_retry', node=job['node'], job_id=job['job_id'],
                                          attempt_id=job['attempt_id'], error=str(retry_error))
            delay = min(self.resilience['probe_interval'],
                        self.resilience['retry_backoff'] * 2**min(failures, 8))
            if self.node_stop.wait(delay):
                break
        if self.cancelled(job) or (self.run / 'stop').exists():
            self.finish(job, dict(return_code=125, infrastructure_error=str(error),
                        node=job['node'], attempt_id=job['attempt_id']), release=False)
        else:
            self.requeue_lost(job, error)

    def reconcile_node(self, name):
        """旧 LOST attempt 清理证据未确认前，该节点保持隔离；迟到错误仍停止。"""
        if self.qos.nodes[name].get('execution_unknown'):
            return False
        with self.lock:
            retired = list(self.retired)
        for old in retired:
            if old['node'] != name:
                continue
            reply = transport.observe(self.qos.nodes[name], old['job_id'], old['attempt_id'], True,
                                      timeout=self.resilience['rpc_timeout'])
            result = reply.get('result')
            directory = self.run / 'jobs' / old['job_id'] / 'attempts' / old['attempt_id']
            if reply.get('progress'):
                atomic_json(directory / 'progress.json', reply['progress'])
                if reply['progress'].get('problem'):
                    atomic_json(self.run / 'problem.json', dict(job_id=old['job_id'],
                        attempt_id=old['attempt_id'], **reply['progress']))
                    (self.run / 'stop').touch()
            if result is None:
                return False
            atomic_json(directory / 'result.json', result)
            self.infrastructure_event('late_attempt_result', node=name, job_id=old['job_id'],
                                      attempt_id=old['attempt_id'], return_code=result['return_code'])
            code = result['return_code']
            uncertain_infrastructure = not result.get('execution_confirmed') and result.get('remote_state') == 'unknown'
            late_error = self.execution_problem(result) or (not uncertain_infrastructure and code != 0 and not (
                code == 143 and result.get('cancelled') or
                code == 124 and self.config.get('native', {}).get('direct_continue_on_timeout')))
            if late_error and not (result.get('infrastructure_lost') and not self.execution_problem(result)):
                atomic_json(self.run / 'problem.json', dict(job_id=old['job_id'],
                            attempt_id=old['attempt_id'], problem='迟到 attempt 存在执行错误', result=result))
                (self.run / 'stop').touch()
            if not result.get('execution_confirmed'):
                return False
            with self.lock:
                self.retired.remove(old)
        with self.lock:
            if not any(j.get('node') == name and j.get('state') == 'DISCONNECTED' for j in self.jobs.values()):
                self.qos.nodes[name]['execution_paused'] = False
        return True

    def check_availability(self):
        # 资源查询暂停仍沿用已有无限退避规则，不把它等同于执行节点失联。
        with self.lock:
            if any(n['online'] for n in self.qos.nodes.values()):
                self.all_unavailable_since = None
                return
            now = time.monotonic()
            if self.all_unavailable_since is None:
                self.all_unavailable_since = now
            if now - self.all_unavailable_since >= self.resilience['grace_seconds'] and not (self.run / 'stop').exists():
                self.infrastructure_event('all_nodes_unavailable', grace_seconds=self.resilience['grace_seconds'])
                atomic_json(self.run / 'problem.json', dict(infrastructure_error='所有节点不可用且已超过宽限期'))
                (self.run / 'stop').touch()

    def monitor_node(self, node):
        while not self.stopping and not (self.run / 'stop').exists():
            name, report = self.preflight(node)
            with self.lock:
                path = self.run / 'preflight.json'
                reports = json.loads(path.read_text()) if path.exists() else {}
                reports[name] = report
                atomic_json(path, reports)
            if self.node_stop.wait(self.resilience['probe_interval']):
                break

    def finish(self, job, result, release=True):
        # 能释放预约的前置失败／取消已确认没有执行；未知后代的分支显式传release=False。
        result.setdefault('execution_confirmed', release)
        if result.get('infrastructure_error'):
            self.infrastructure_event('infrastructure_result', job_id=job['job_id'],
                attempt_id=job.get('attempt_id'), node=job.get('node'), error=result['infrastructure_error'])
        if infrastructure_resource_problem(result.get('problem')):
            self.infrastructure_event('resource_stop', job_id=job['job_id'], node=job.get('node'),
                                      problem=result['problem'])
        with self.lock:
            if release:
                self.qos.release(job['job_id'])
            if not release:
                self.qos.nodes[job['node']]['execution_unknown'] = True
            if not release and result.get('local'):
                node = self.qos.nodes[job['node']]
                if node.get('work_dir'):
                    atomic_json(Path(node['work_dir']) / 'native/local-unknown' / (job['job_id'] + '.json'), result)
            state = 'UNKNOWN' if not release else 'CANCELLED' if result.get('cancelled') else (
                'SUCCEEDED' if result['return_code'] == 0 else 'FAILED')
            self.state(job, state, return_code=result['return_code'])
            atomic_json(self.run / 'jobs' / job['job_id'] / 'result.json', result)
            if job.get('attempt_id'):
                atomic_json(self.run / 'jobs' / job['job_id'] / 'attempts' / job['attempt_id'] / 'result.json', result)
            self.changed.set()

    def probe_resources(self, name):
        """失败只暂停该节点的新预约，成功完整采样后恢复；不释放运行任务。"""
        node = self.qos.nodes[name]
        try:
            report = transport.usage(node, self.extra_cache_paths if node.get('local') else [])
        except Exception as error:
            with self.lock:
                check = self.resource_checks.setdefault(name, {})
                failures = check.get('failures', 0) + 1
                delay = min(60, 5 * 2**min(failures - 1, 4))
                check.update(failures=failures, paused=True, last_error=str(error),
                             next_check=time.time() + delay, warning=failures >= 5)
                node['resource_paused'] = True
                self.infrastructure_event('resource_retry', node=name, attempt=failures, delay=delay, error=str(error))
                self.save_storage_status()
                self.changed.set()
            return delay
        with self.lock:
            self.storage_reports[name] = report
            if self.resource_checks.get(name, {}).get('paused'):
                self.infrastructure_event('resource_recovered', node=name)
            self.resource_checks[name] = dict(failures=0, paused=False, warning=False,
                                              last_success=time.time(), next_check=time.time() + 10)
            node['resource_paused'] = False
            reason = resource_problem(self.storage_reports)
            self.save_storage_status(reason)
            if reason:
                atomic_json(self.run / 'problem.json', dict(problem=reason))
                (self.run / 'stop').touch()
            self.changed.set()
        return 10

    def save_storage_status(self, reason=None):
        # 旧值只留作诊断；暂停节点不能凭上次磁盘值承接新任务。
        reason = reason or resource_problem(self.storage_reports)
        atomic_json(self.run / 'storage.json', dict(nodes=self.storage_reports,
                   checks=self.resource_checks, problem=reason, updated=time.time()))
        warnings = {name: check for name, check in self.resource_checks.items() if check['warning']}
        path = self.run / 'resource-warnings.json'
        if warnings or path.exists():
            atomic_json(path, dict(nodes=warnings, updated=time.time()))

    def check_node_resources(self, name):
        while not self.stopping and not (self.run / 'stop').exists():
            node = self.qos.nodes[name]
            delay = self.probe_resources(name) if node['online'] else .2
            if self.resource_stop.wait(delay):
                return

    def check_resources(self):
        # 各节点独立查询：满载节点的SSH／du不能阻塞健康节点采样及派发。
        with ThreadPoolExecutor(max_workers=len(self.qos.nodes)) as pool:
            list(pool.map(self.check_node_resources, self.qos.nodes))

    def preflight(self, node):
        if not self.resilience['enabled']:
            return self.preflight_legacy(node)
        name = node['name']
        if node.get('local'):
            if self.qos.nodes[name].get('execution_unknown'):
                return name, dict(error='本地执行身份未确认')
            if any(n == name and child.poll() is None for n, child in self.owners):
                self.qos.nodes[name]['online'] = True
                return name, dict(cpus=self.qos.nodes[name]['cpus'], machine=os.uname().machine)
            return self.preflight_legacy(node)
        error = None
        for retry in range(self.resilience['preflight_attempts']):
            if self.stopping or (self.run / 'stop').exists():
                break
            try:
                if not self.reconcile_node(name):
                    raise RuntimeError('旧 attempt 仍未确认清理完成')
                with self.lock:
                    self.owned_nodes.add(name)
                report = transport.owner(node, self.session, self.resilience['grace_seconds'] + 60,
                                         timeout=self.resilience['preflight_timeout'] * (retry + 1))
                if report['machine'] != os.uname().machine:
                    raise RuntimeError('节点 CPU 架构与主控不同')
                with self.lock:
                    current = self.qos.nodes[name]
                    was_online = current['online']
                    self.owned_nodes.add(name)
                    current.update(cpus=min(node['cpus'], report['cpus']),
                                   online=not current.get('execution_paused', False)
                                   and not current.get('execution_unknown', False)
                                   and not any(old['node'] == name for old in self.retired))
                    current.pop('infrastructure_error', None)
                    if not was_online and current['online']:
                        self.infrastructure_event('node_recovered', node=name)
                    self.changed.set()
                return name, report
            except Exception as failure:
                error = str(failure)
                self.unavailable(name, error)
                self.infrastructure_event('preflight_retry', node=name, attempt=retry + 1,
                    timeout=self.resilience['preflight_timeout'] * (retry + 1), error=error)
                if retry + 1 < self.resilience['preflight_attempts']:
                    if self.node_stop.wait(self.resilience['retry_backoff'] * 2**retry):
                        break
        return name, dict(error=error or '主控停止')

    def preflight_legacy(self, node):
        child = None
        try:
            child = transport.start(node, {'action': 'owner'})
            with selectors.DefaultSelector() as ready:
                ready.register(child.stdout, selectors.EVENT_READ)
                if not ready.select(20):
                    raise TimeoutError('节点预检超时')
            report = transport.response(child)
            if report['machine'] != os.uname().machine:
                raise RuntimeError('节点 CPU 架构与主控不同')
            with self.lock:
                self.qos.nodes[node['name']]['cpus'] = min(node['cpus'], report['cpus'])
                self.qos.nodes[node['name']]['online'] = True
                self.owners.append((node['name'], child))
            return node['name'], report
        except Exception as error:
            if child is not None:
                transport.close(child)
            self.qos.nodes[node['name']]['online'] = False
            return node['name'], {'error': str(error)}

    def cancelled(self, job):
        return self.stopping or (self.run / 'cancel' / job['job_id']).exists()

    def prepare(self, request):
        manifest = describe(request['argv'], request['cwd'], direct=request.get('direct', False))
        Path(manifest['cwd']).relative_to(self.workspace)
        manifest['environment'] = {k: v for k, v in request.get('environment', {}).items() if k in ENVIRONMENT}
        if manifest.get('direct') and 'direct_resource_limits' in self.config.get('native', {}):
            manifest['resource_limits'] = dict(self.config['native']['direct_resource_limits'])
        for key in ('log_path', 'proxy_pid', 'proxy_start'):
            if key in request:
                manifest[key] = request[key]
        return manifest

    def prepare_remote(self, description):
        request = dict(argv=description['original_argv'], cwd=description['cwd'],
                       environment=description['environment'], log_path=description.get('log_path'))
        manifest = sniff(request['argv'], request['cwd'], self.workspace, request.get('log_path'),
                         direct=description.get('direct', False))
        environment = {k: v for k, v in request.get('environment', {}).items()
                       if k in ENVIRONMENT}
        manifest['environment'] = environment
        if 'resource_limits' in description:
            manifest['resource_limits'] = dict(description['resource_limits'])
        binary = (Path(request['cwd']) / request['argv'][manifest['binary_index']]).resolve()
        with self.freeze_lock:
            if self.cache is None:
                self.cache = Cache(self.run.parent.parent / 'cache' / self.workspace_id)
            runtime_key = str(binary)
            if not hasattr(self, 'runtimes'):
                self.runtimes = {}
            if runtime_key not in self.runtimes:
                self.runtimes[runtime_key] = runtime_files(binary)
            libraries, loader = self.runtimes[runtime_key]
            files = dict(manifest.pop('files'))
            files.update({'_runtime/' + name: source for name, source in libraries.items()})
            entries = {}
            for logical, source in files.items():
                # 本轮第一次发现时冻结；已经排队的任务不受源文件后续编辑影响。
                if source not in self.frozen:
                    self.frozen[source] = self.cache.freeze(source)
                entries[logical] = self.frozen[source]
        manifest['entries'] = entries
        manifest['loader'] = loader
        manifest['generation'] = hashlib.sha256(json.dumps(
            {k: v['digest'] for k, v in sorted(entries.items())}, sort_keys=True).encode()).hexdigest()
        return manifest

    def perform_local(self, job):
        directory = self.run / 'jobs' / job['job_id']
        self.state(job, 'STARTING', local=True, transferred_bytes=0)
        # proxy 持有原 recipe 的 stdout/stderr 与完整环境；让它直接启动原命令。
        atomic_json(directory / 'local.json', dict(manifest=job['manifest'], node=job['node'],
                                                  job_id=job['job_id'], attempt_id=job['attempt_id']))
        running = False
        while not (directory / 'local-result.json').exists():
            if self.cancelled(job):
                (self.run / 'cancel' / job['job_id']).touch()
            if not running and (directory / 'local-running.json').exists():
                self.state(job, 'RUNNING', **json.loads((directory / 'local-running.json').read_text()))
                running = True
            manifest = job['manifest']
            try:
                pid = manifest['proxy_pid']
                alive = process_identity(pid) == manifest['proxy_start']
            except (KeyError, FileNotFoundError, ProcessLookupError):
                alive = False
            if not alive:
                self.qos.nodes[job['node']]['online'] = False
                result = recover(dict(job_id=job['job_id'], node=job['node'], manifest=manifest), directory)
                self.finish(job, result, release=result.get('execution_confirmed', False))
                if self.resilience['enabled'] and result.get('execution_confirmed'):
                    self.qos.nodes[job['node']]['online'] = True
                return
            time.sleep(.05)
        result = json.loads((directory / 'local-result.json').read_text())
        self.state(job, 'COLLECTING')
        confirmed = result.get('execution_confirmed', False)
        if not confirmed:
            self.qos.nodes[job['node']]['online'] = False
        self.finish(job, result, release=confirmed)

    def perform(self, job):
        node = self.qos.nodes[job['node']]
        if node.get('local'):
            try:
                self.perform_local(job)
            except Exception as error:
                directory = self.run / 'jobs' / job['job_id']
                node['online'] = False
                self.finish(job, dict(return_code=125, local=True, infrastructure_error=str(error)),
                            release=not (directory / 'local.json').exists())
            return
        try:
            manifest = self.prepare_remote(job['manifest'])
            self.state(job, 'RESERVED', remote_manifest=manifest)
        except Exception as error:
            self.finish(job, dict(return_code=125, job_id=job['job_id'], infrastructure_error=str(error)))
            return
        started = False
        try:
            self.state(job, 'STAGING')
            sync = transport.stage(node, self.workspace_id, manifest['generation'], manifest['entries'],
                                   cancelled=lambda: self.cancelled(job))
            self.state(job, 'STARTING', transferred_bytes=sync['transferred_bytes'])
            if self.cancelled(job):
                self.finish(job, {'return_code': 130, 'cancelled': True, 'job_id': job['job_id']})
                return
            directory = self.run / 'jobs' / job['job_id']
            # STARTING 起的传输失败不能证明远端未运行；保留预约并标 UNKNOWN。
            started = True
            def event(message):
                if message.get('state') == 'RUNNING' and job['state'] != 'RUNNING':
                    self.state(job, 'RUNNING', attempt=message['attempt'])
                if 'progress' in message:
                    atomic_json(directory / 'progress.json', message['progress'])
                    if message['progress'].get('problem'):
                        atomic_json(self.run / 'problem.json', dict(job_id=job['job_id'], **message['progress']))
                        (self.run / 'stop').touch()
                if 'log' in message:
                    with (directory / 'stream.log').open('ab') as stream:
                        stream.write(base64.b64decode(message['log']))
            request = dict(job_id=job['job_id'], attempt_id=job['attempt_id'],
                           workspace=self.workspace_id, generation=manifest['generation'], manifest=manifest,
                           node=node['name'], lease_seconds=self.config.get('native', {}).get('lease_seconds', 60))
            if self.resilience['enabled']:
                request.update(session=self.session, lease_seconds=self.resilience['grace_seconds'])
                result = transport.execute_resilient(node, request, lambda: self.cancelled(job), event,
                    timeout=self.resilience['rpc_timeout'], interval=min(2, self.resilience['probe_interval']))
                if not result.get('execution_confirmed') and not self.execution_problem(result):
                    self.recover_remote(job, result.get('infrastructure_error', '远端退出证据未确认'))
                    return
                if result.get('infrastructure_lost') and not self.execution_problem(result) and not self.cancelled(job):
                    self.requeue_lost(job, 'worker lease expired')
                    return
            else:
                result = transport.execute(node, request, lambda: self.cancelled(job), event)
            self.state(job, 'COLLECTING')
            self.collect_result(job, result)
            return
        except Exception as error:
            if not started and self.cancelled(job):
                self.finish(job, dict(return_code=130, cancelled=True, job_id=job['job_id']))
                return
            if self.resilience['enabled']:
                self.unavailable(node['name'], error)
            else:
                node['online'] = False
            if not started:
                # staging 尚未启动监督器，可安全溢出到其他健康节点。
                with self.lock:
                    self.qos.release(job['job_id'])
                    if self.resilience['enabled']:
                        self.state(dict(job), 'NOT_STARTED', staging_error=str(error))
                        self.infrastructure_event('staging_retry', node=node['name'], job_id=job['job_id'],
                                                  attempt_id=job['attempt_id'], error=str(error))
                        job['attempt_id'] = uuid.uuid4().hex
                    self.state(job, 'WAITING', staging_error=str(error))
                    self.changed.set()
                return
            if self.resilience['enabled']:
                self.recover_remote(job, error)
                return
            if started:
                for retry in range(3):
                    try:
                        result = transport.inspect(node, job['job_id'], job['attempt_id'])
                        if result is not None:
                            self.collect_result(job, result)
                            return
                    except Exception:
                        break
                    time.sleep(1)
            self.finish(job, {'return_code': 125, 'job_id': job['job_id'],
                              'infrastructure_error': str(error), 'remote_state': 'unknown' if started else 'not_started',
                              'node': node['name'], 'attempt_id': job['attempt_id']}, release=not started)

    def collect_result(self, job, result):
        confirmed = result.get('execution_confirmed', False)
        with self.lock:
            if confirmed:
                self.qos.release(job['job_id'])
            else:
                self.qos.nodes[job['node']]['online'] = False
        directory = self.run / 'jobs' / job['job_id']
        try:
            (directory / 'tail.log').write_bytes(base64.b64decode(result.pop('tail', '')))
        except (OSError, ValueError) as error:
            result.update(retrieval='pending', retrieval_error=str(error))
        self.finish(job, result, release=confirmed)

    def ingest(self):
        for path in sorted((self.run / 'requests').glob('*.json')):
            job_id = path.stem
            if job_id in self.jobs:
                continue
            job = {'job_id': job_id, 'attempt_id': uuid.uuid4().hex, 'submitted': time.time()}
            self.jobs[job_id] = job
            self.state(job, 'PREPARING')
            try:
                request = json.loads(path.read_text())
                manifest = self.prepare(request)
                job['manifest'] = manifest
                if not self.qos.possible(manifest['cores']):
                    raise ValueError(f"UNSCHEDULABLE：{manifest['cores']} 核超过所有节点容量")
                self.state(job, 'WAITING')
            except Exception as error:
                self.finish(job, {'return_code': 125, 'job_id': job_id, 'infrastructure_error': str(error)})

    def schedule(self):
        with self.lock:
            for name, owner in self.owners:
                if owner.poll() is not None:
                    self.qos.nodes[name]['online'] = False
            for job in self.jobs.values():
                if job['state'] != 'WAITING':
                    continue
                if self.cancelled(job):
                    self.finish(job, {'return_code': 130, 'cancelled': True, 'job_id': job['job_id']})
                    continue
                name = self.qos.reserve(job['job_id'], job['manifest']['cores'])
                if name is not None:
                    self.state(job, 'RESERVED', node=name)
                    thread = threading.Thread(target=self.perform, args=(job,), daemon=True)
                    self.threads.append(thread)
                    thread.start()
                elif not self.resilience['enabled'] and not any(n['online'] and n['cpus'] >= job['manifest']['cores'] for n in self.qos.nodes.values()):
                    self.finish(job, {'return_code': 125, 'infrastructure_error': '能承接该任务的节点均离线或状态未知'})
            atomic_json(self.run / 'status.json', {
                'counts': {state: sum(j['state'] == state for j in self.jobs.values())
                           for state in sorted({j['state'] for j in self.jobs.values()})},
                'nodes': list(self.qos.nodes.values())})

    def serve(self):
        if self.resilience['enabled']:
            reports = {n['name']: dict(pending=True) for n in self.config['nodes']}
            for node in self.qos.nodes.values():
                node['online'] = False
            atomic_json(self.run / 'preflight.json', reports)
            for node in self.config['nodes']:
                thread = threading.Thread(target=self.monitor_node, args=(node,), daemon=True)
                self.node_threads.append(thread)
                thread.start()
        else:
            with ThreadPoolExecutor(max_workers=len(self.config['nodes'])) as pool:
                reports = dict(pool.map(self.preflight, self.config['nodes']))
            atomic_json(self.run / 'preflight.json', reports)
            if not any(n['online'] for n in self.qos.nodes.values()):
                atomic_json(self.run / 'ready.json', {'error': '所有节点预检失败', 'reports': reports})
                return 125
        if self.config.get('native', {}).get('direct_storage_guard'):
            self.resource_thread = threading.Thread(target=self.check_resources, daemon=True)
            self.resource_thread.start()
            # 各节点在首次完整报告前保持resource_paused；无需让健康节点等待慢节点。
        atomic_json(self.run / 'ready.json', {'pid': os.getpid()})
        while True:
            self.ingest()
            if (self.run / 'stop').exists():
                self.stopping = True
            if self.resilience['enabled'] and not self.stopping:
                self.check_availability()
            self.schedule()
            active = any(t.is_alive() for t in self.threads)
            waiting = any(j['state'] in ('PREPARING', 'WAITING', 'RESERVED') for j in self.jobs.values())
            if self.stopping and not active and not waiting:
                break
            self.changed.wait(.05)
            self.changed.clear()
        problem = self.run / 'problem.json'
        return 125 if problem.exists() and json.loads(problem.read_text()).get('infrastructure_error') else 0

    def close(self):
        self.stopping = True
        self.resource_stop.set()
        self.node_stop.set()
        self.changed.set()
        (self.run / 'stop').touch()
        for thread in self.threads:
            thread.join(timeout=40)
        if self.resource_thread:
            self.resource_thread.join(timeout=20)
        for name, child in self.owners:
            try:
                child.stdin.write(b'{"close":true}\n')
                child.stdin.flush()
                child.stdin.close()
                child.wait(timeout=80)
            except (BrokenPipeError, subprocess.TimeoutExpired):
                child.kill()
                child.wait()
            finally:
                transport.close(child)
        for thread in self.node_threads:
            thread.join(timeout=self.resilience['preflight_timeout'] * self.resilience['preflight_attempts'] + self.resilience['rpc_timeout'] + 2)
        for name in self.owned_nodes:
            try:
                transport.rpc(self.qos.nodes[name], dict(action='release-owner', session=self.session),
                              timeout=self.resilience['rpc_timeout'])
            except Exception as error:
                self.infrastructure_event('owner_release_pending', node=name, error=str(error))
        self.db.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', required=True)
    parser.add_argument('--config', required=True)
    parser.add_argument('--workspace', required=True)
    parser.add_argument('--node', action='append')
    parser.add_argument('--direct-storage-guard', action='store_true')
    parser.add_argument('--continue-on-timeout', action='store_true')
    parser.add_argument('--cache-root', action='append', default=[])
    args = parser.parse_args()
    config = load_config(args.config)
    if args.node:
        config['nodes'] = [n for n in config['nodes'] if n['name'] in args.node]
        if {n['name'] for n in config['nodes']} != set(args.node):
            raise ValueError('选择了配置以外的节点')
    config.setdefault('native', {})['direct_storage_guard'] = args.direct_storage_guard
    config['native']['direct_continue_on_timeout'] = args.continue_on_timeout
    controller = Controller(args.run, config, args.workspace)
    controller.extra_cache_paths = args.cache_root
    def stop(number, frame):
        controller.stopping = True
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    try:
        return controller.serve()
    finally:
        controller.close()


if __name__ == '__main__':
    raise SystemExit(main())
