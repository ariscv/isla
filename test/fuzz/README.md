# External Behavioral Test Suite (`test/fuzz/`)

Lightweight, zero-Verilator, pure-abstract external behavioral test suite driven by 12 minimal human-readable JSON scenarios. Every scenario invokes the real production `isla::isarch::fuzz` APIs through the public crate interface, prints a structured trace and Expected-vs-Actual report, and supports `--simulate-broken` counter-example verification (`[VIOLATION]` diagnostics + exit code 1).

## Scenarios (12)

| # | Scenario File | Core Production Mechanisms Tested |
|---|---|---|
| 1 | `unified_antistarvation.json` | `FeedbackScheduler` + `compute_vector_feedback_score` anti-starvation, bounded multiplier, anchored overdue window after `grow()` |
| 2 | `target_scope_vs_aux_pool.json` | `TargetScope` + `DagCatalog::from_paths_with_scope` payload isolation vs full auxiliary pool + fail-fast validation |
| 3 | `dag_path_jump_plan.json` | `DagCatalog::{plan_near_jump, plan_far_jump}` Near 5-tier & Far 4-tier priority (light `<=128` before heavy `>128`) + exhaustion filtering |
| 4 | `semantic_prior_sliding_window.json` | `SemanticPriorClass` 7-tier static order + `SemanticPriorTracker` Laplace FIFO sliding window (overtake, positive floor, rebound, disabled=1.0) |
| 5 | `data_diversity_feedback.json` | `classify_boundary_mask` (12 buckets + 64-bit NaN-boxed f32) + `DataObservation` + `DataDiversityTracker` (idempotence, routing, u128 round-trip) |
| 6 | `vector_feedback_and_cycle_delta.json` | `FeedbackState` + `FcovIsaTracker` + `PointCoverage` + `PerfMetrics` (HiFuzz `dim_weights`, uncore/noise filtering, 2D fcov, passive `Δcycle`, mode isolation) |
| 7 | `compact_journal_recovery.json` | `PointTable` + `Journal` + `recover_history` (sparse delta round-trip, crash tail truncation, fail-fast tamper rejection) |
| 8 | `corpus_dedup_and_reconfirm.json` | `input_key_on_path` + `Directory::reconfirm` + `recorded_max_sample_id`/`next_sample_id` (invariance, subset rank compaction, narrow-scope resume IDs) |
| 9 | `lazy_seed_fair_ordering.json` | `order_lazy_seed_paths_in_scope` (`ExecutionError` exclusion, ascending clause size, Normal-first round-robin, `class_limit` fairness) |
| 10 | `autobalance_and_gates.json` | `BalancerCore` + `DynamicConcurrencyGate` + `DutCpuParallelismGuard` + `AutoBalancer` hot reload (non-yielding budget, floor, smooth step, invalid TOML preservation) |
| 11 | `three_way_oracle_and_policy.json` | `platform::observation::compare` + `ThreeWayOracle::compare` + `KnownBugPolicy` (`source_priv`, `Hang`/`AssertionCrash`, `UnmodeledSailException`, `Filter`/`Guide`/`Seed`) |
| 12 | `round_and_stop_invariants.json` | `RoundProgress` + `StopProgress` + `ReplayScheduler` (inactive class non-blocking, 1024 invalid fuse, `feedback=none` stall suppression, batch/RR/grow) |

## Quick Run

```bash
# 1. Run all 12 scenarios as an external Cargo integration test (prod PASS + broken FAIL) with full features
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-fuzz-behavioral \
  cargo test --test fuzz_behavioral \
  --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-mab,fuzz-simfuzz

# 2. Run all 12 scenarios via the standalone CLI driver (prints full traces + Expected vs Actual)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-fuzz-behavioral \
  cargo run --quiet --bin fuzz-behavioral \
  --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-mab,fuzz-simfuzz -- --all

# 3. Run with default features (no extra feature flags required)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-fuzz-behavioral \
  cargo test --test fuzz_behavioral

# 4. Run a single scenario in counter-example mode (--simulate-broken -> exit code 1)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-fuzz-behavioral \
  cargo run --bin fuzz-behavioral -- \
  --scenario test/fuzz/scenarios/dag_path_jump_plan.json \
  --simulate-broken
```

## Adding a New Scenario

Drop a new `.json` file into `test/fuzz/scenarios/` with a matching `ScenarioSpec` variant in `test/fuzz/driver.rs` and runner implementation in `test/fuzz/scenarios_runner/`. `fuzz-behavioral --all` automatically discovers and executes every `.json` file in `scenarios/`.
