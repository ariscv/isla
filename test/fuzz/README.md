# External Behavioral Test Suite (`test/fuzz/`)

Lightweight, zero-Verilator external behavioral test suite driven by minimal human-readable JSON virtual DAG scenarios. It invokes the real production `FeedbackScheduler`, `compute_vector_feedback_score`, `DagCatalog`, `TargetScope`, and `order_lazy_seed_paths_in_scope` APIs through `isla`'s public crate interface.

## Quick Run

```bash
# Run all virtual scenarios (prints trace + Expected vs Actual report; exits non-zero on any violation)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-unified-sched \
  cargo run --bin fuzz-behavioral -- --all

# Run a single scenario in counter-example mode (--simulate-broken) to verify FAIL diagnostics & exit code 1
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-unified-sched \
  cargo run --bin fuzz-behavioral -- \
  --scenario test/fuzz/scenarios/unified_antistarvation.json \
  --simulate-broken

# Run as a Cargo external integration test suite
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-unified-sched \
  cargo test --test fuzz_behavioral -- --nocapture
```

## Adding a New Scenario

Drop a new `.json` file into `test/fuzz/scenarios/` using `kind: "antistarvation"` or `kind: "target_scope"` (or add a new `ScenarioSpec` variant in `test/fuzz/driver.rs`). `fuzz-behavioral --all` automatically discovers and executes every `.json` file in `scenarios/`.
