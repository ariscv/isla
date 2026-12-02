"""核对共享队列记录、访存 summary 和 manifest 的过滤统计。"""

import json
from pathlib import Path
import sys
import tarfile


root = Path(__file__).resolve().parent
repo = root.parents[3]
run = repo / "scheduler/runtime/shared-20261202/run"
fields = (
    "filtered-model-exception-arms",
    "filtered-model-exception-unproven-arms",
    "filtered-model-exception-paths",
    "filtered-model-exception-sites",
    "unfinished-paths",
    "stop_reason",
    "status",
)


def read_stdout(stream):
    checks = 0
    filter_checks = 0
    filter_verifications = []
    filter_query = False
    for line in stream:
        if line.startswith(b'{"kind":"probe_query_event"') and b'"type":"check"' in line:
            checks += 1
            if b'"purpose":"filtered_model_exception"' in line:
                filter_checks += 1
                filter_query = True
        elif filter_query and line.startswith(b'{"kind":"region_assert_obligation_check"'):
            record = json.loads(line)
            filter_verifications.append({key: record[key] for key in ("obligations", "result", "seconds")})
            filter_query = False
    return checks, filter_checks, filter_verifications


def read_captured(cwd, clause, client_log):
    summary_path = f"output/rv64_z{clause}.json"
    manifest_path = f"cache/{clause}/manifest.json"
    stages_path = "output/path-cache-stages.jsonl"
    archive_path = cwd / "node-evidence.tar.gz"
    if archive_path.exists():
        with tarfile.open(archive_path, "r:gz") as archive:
            def member(name):
                item, = (item for item in archive.getmembers() if item.name.endswith(f"/{name}"))
                return item

            manifest_info = member(manifest_path)
            summary_info = member(summary_path)
            written = max(manifest_info.mtime, summary_info.mtime)
            manifest = json.load(archive.extractfile(manifest_info))
            summary = json.load(archive.extractfile(summary_info))["summary"]
            stages = list(map(json.loads, archive.extractfile(member(stages_path))))
            checks, filter_checks, filter_verifications = read_stdout(archive.extractfile(member("work/stdout.log")))
    else:
        written = max((cwd / manifest_path).stat().st_mtime, (cwd / summary_path).stat().st_mtime)
        manifest = json.loads((cwd / manifest_path).read_text())
        summary = json.loads((cwd / summary_path).read_text())["summary"]
        stages = list(map(json.loads, (cwd / stages_path).read_text().splitlines()))
        with Path(client_log).open("rb") as log:
            checks, filter_checks, filter_verifications = read_stdout(log)
    return manifest, summary, stages, checks, filter_checks, filter_verifications, written


def audit(phase, tasks, results):
    for task in tasks:
        result_id = task["id"].rsplit("-", 1)[0] if phase == "pair" else task["id"]
        row = results[result_id]
        assert row["execution_confirmed"], row["id"]
        cwd = Path(task["cwd"])
        clause = next(value.split("=", 1)[1] for value in task["argv"] if value.startswith("--clause="))
        log = cwd / "solve.log" if phase == "pair" else row["client_log"]
        manifest, summary, stages, checks, filter_checks, filter_verifications, written = read_captured(cwd, clause, log)
        for key in fields:
            assert manifest["errors"].get(key) == summary.get(key), (task["id"], key)
            if "summary" in row:
                assert row["summary"].get(key) == summary.get(key), (task["id"], key)
        assert sum(summary["filtered-model-exception-sites"].values()) == (
            summary["filtered-model-exception-arms"] + summary["filtered-model-exception-paths"]
        ), task["id"]
        process, = row["evidence"].values()
        metrics = {}
        if phase == "pair":
            metrics = json.loads((cwd / "metrics.json").read_text())
            assert row["return_code"] == 0 and metrics["return_code"] in (0, 124), task["id"]
        yield {
            "id": task["id"], "node": row["node"], "job_id": row["job_id"],
            "return_code": row["return_code"], "process_seconds": process["elapsed_seconds"],
            "cache_schema": manifest["schema_version"], "manifest_completeness": manifest["completeness"],
            "normal_paths": manifest["normal_paths"],
            "manifest_and_summary_written": written,
            "exploration_seconds": next(stage["seconds"] for stage in stages if stage["stage"] == "exploration"),
            "cache_write_rss_bytes": next(stage["rss_bytes"] for stage in stages if stage["stage"] == "cache_capture_write_end"),
            "native_checks_logged": checks,
            "native_filter_checks_logged": filter_checks,
            "filter_verifications": filter_verifications,
            **metrics,
            **{key: summary.get(key) for key in fields},
        }


results = {
    row["id"]: row
    for row in map(json.loads, (run / "results.jsonl").read_text().splitlines())
    if row.get("id", "").startswith("filtered-certify85-")
}
evidence = [
    row
    for phase in sys.argv[1:]
    for row in audit(phase, json.loads((root / f"{phase}-batch.json").read_text()), results)
]
print(json.dumps(evidence, ensure_ascii=False, indent=2))
