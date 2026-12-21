# External Behavioral Test Suite (`test/fuzz/`)

Independent external behavioral acceptance suite (`cargo test --test fuzz_behavioral`) exercising the real production `isla::isarch::fuzz` public entry points (`Session::new`, `fuzz::run`, `Platform::new`, `PlatformRunner`, `TargetScope`, `KnownBugPolicy`, `ThreeWayOracle`) with zero Verilator subprocess dependency and zero internal state-machine mutation.

## Design Boundaries

- **External tests (`test/fuzz/`)** verify end-to-end campaign behavior through real public entry points and real persisted artifacts (`corpus.jsonl`, `corpus-added.jsonl`, `ledger.jsonl`, `mutations.jsonl`, `feedback-observations.jsonl`, `feedback-summary.json`, `findings-summary.json`, `campaign-summary.json`, `statistics.json`, `difftest/input-*/result.json`). Expensive hardware simulators are replaced by a pure-Rust deterministic `MockPlatformRunner` implementing the public `PlatformRunner` trait.
- **Internal unit tests (`src/isarch/fuzz/**`)** cover pure algorithms, scoring formulas, `FeedbackScheduler` / `RoundProgress` / `StopProgress` / `ReplayScheduler` invariants, `DagCatalog` candidate ordering and `128/129` guard-distance boundaries, `SemanticPriorTracker` sliding window, `DataDiversityTracker` boundary masks, `BalancerCore` / `DynamicConcurrencyGate`, and `Journal` / `PointTable` internals.
- **No fake counter-examples**: synthetic `--simulate-broken` branches that overwrite or invert production outputs are removed. Negative tests mutate real inputs, files, or configurations (tampered committed journal, truncated crash tail, valid+nonexistent target scope, out-of-scope external corpus, invalid hot-reload TOML).
- **No default production binary pollution**: `test/fuzz/` is compiled strictly as the Cargo integration test `[[test]] name = "fuzz_behavioral"`, not as a `[[bin]]`.

## Directory Layout (6 Behavioral Domains)

```text
test/fuzz/
├── README.md
├── suite.rs
├── support/
│   ├── mod.rs
│   ├── campaign.rs       # Pure-Rust MockPlatformRunner + real fuzz::run() harness + RAII TempDirGuard
│   ├── fixtures.rs       # Minimal real ResidentPath<B64>, SharedState<B64>, and replayable RISC-V Sample builders
│   ├── observations.rs   # Structured readers for real campaign JSON / JSONL artifacts
│   └── registry.rs       # Unified fixture discovery (non-empty, error-propagating) & strict ScenarioResult
└── scenarios/
    ├── scheduling/       # Real campaign anti-starvation + probe lifecycle + 75/25 path-jump & guided throttle
    ├── target_scope/     # Target scope isolation + negative inputs + real ShadowCatalog aux-pool synthesis under fuzz-shadow
    ├── feedback_admission/ # Feedback mode isolation (VectorUarch / FcovData / DataDiversity) & corpus admission
    ├── recovery/         # Narrow-scope resume unique disk max sample_id + full journal recovery & tamper rejection
    ├── oracle_policy/    # Real MismatchRules + ThreeWayOracle end-to-end Filter / Guide / Seed policy verification
    └── lifecycle/        # Real campaign stop conditions (max-rounds, stall-samples, stop-on-bugs) & invalid TOML hot-reload
```

## Running the Suite

```bash
# Default features (validates target scope isolation without faking shadow aux synthesis)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-refactor-fuzz-tests \
  cargo test --test fuzz_behavioral

# Full features including fuzz-shadow (also validates real ShadowCatalog aux-pool synthesis)
CARGO_TARGET_DIR=/tmp_ssd/baiyifan/target-refactor-fuzz-tests \
  cargo test --test fuzz_behavioral \
  --features fuzz-ablation,fuzz-drvfuzz,fuzz-divefuzz,fuzz-mab,fuzz-simfuzz,fuzz-shadow
```
