"""核对冻结访存实验的 manifest、summary 与 scheduler 证据。"""

import json
from collections import Counter
from pathlib import Path
import tarfile


ROOT = Path(__file__).resolve().parent
FIELDS = (
    "filtered-model-exception-arms",
    "filtered-model-exception-paths",
    "filtered-model-exception-sites",
    "unfinished-paths",
    "stop_reason",
    "status",
)


def scan_log(stream):
    counts = Counter()
    native_checks = 0
    for line in stream:
        if b'"kind":"filtered_model_exception_' in line:
            message = json.loads(line)
            if message.get("kind") in {"filtered_model_exception_arm", "filtered_model_exception_path"}:
                counts[f'{message["constructor"]}: {message["payload"]}'] += 1
        elif line.startswith(b'{"kind":"probe_query_event"') and b'"type":"check"' in line:
            native_checks += 1
    return dict(sorted(counts.items())), native_checks


def read_evidence(cwd, clause, client_log):
    archive_path = cwd / "node-evidence.tar.gz"
    stage_file = "output/path-cache-stages.jsonl"
    summary_file = f"output/rv64_z{clause}.json"
    manifest_file = f"cache/{clause}/manifest.json"
    if archive_path.exists():
        with tarfile.open(archive_path, "r:gz") as archive:
            def get(suffix):
                name, = (x for x in archive.getnames() if x.endswith(f"/{suffix}"))
                return archive.extractfile(name)

            manifest = json.load(get(manifest_file))
            summary = json.load(get(summary_file))["summary"]
            stages = [json.loads(line) for line in get(stage_file)]
            log_counts, native_checks = scan_log(get("work/stdout.log"))
    else:
        manifest = json.loads((cwd / manifest_file).read_text())
        summary = json.loads((cwd / summary_file).read_text())["summary"]
        stages = [json.loads(line) for line in (cwd / stage_file).read_text().splitlines()]
        with Path(client_log).open("rb") as stream:
            log_counts, native_checks = scan_log(stream)
    return manifest, summary, stages, log_counts, native_checks


def audit(run, batch):
    results = {
        row["id"]: row
        for row in map(json.loads, (run / "results.jsonl").read_text().splitlines())
    }
    for task in json.loads(batch.read_text()):
        row = results[task["id"]]
        clause = next(value.split("=")[1] for value in task["argv"] if value.startswith("--clause="))
        manifest, summary, stages, counts, checks = read_evidence(Path(task["cwd"]), clause, row["client_log"])
        assert row["execution_confirmed"] and not row["cancelled"], task["id"]
        for field in FIELDS:
            assert manifest["errors"].get(field) == summary.get(field) == row["summary"].get(field), (task["id"], field)
        assert counts == summary["filtered-model-exception-sites"], task["id"]
        assert sum(counts.values()) == summary["filtered-model-exception-arms"] + summary["filtered-model-exception-paths"]
        process, = row["evidence"].values()
        started = None
        if row.get("local"):
            local_path = run / "jobs" / row["job_id"] / "local-running.json"
            started = json.loads(local_path.read_text())["started"]
        yield {
            "id": task["id"],
            "job_id": row["job_id"],
            "node": row["node"],
            "started": started,
            "process_seconds": process["elapsed_seconds"],
            "exploration_seconds": next(stage["seconds"] for stage in stages if stage["stage"] == "exploration"),
            "cache_write_rss_bytes": next(stage["rss_bytes"] for stage in stages if stage["stage"] == "cache_capture_write_end"),
            "native_checks_logged": checks,
            "return_code": row["return_code"],
            "normal_paths": manifest["normal_paths"],
            "manifest_completeness": manifest["completeness"],
            **{field: summary.get(field) for field in FIELDS},
        }


if __name__ == "__main__":
    import sys

    rows = []
    for name in sys.argv[1:]:
        rows.extend(audit(ROOT / f"scheduler-{name}", ROOT / f"{name}-batch.json"))
    print(json.dumps(rows, ensure_ascii=False, indent=2))
