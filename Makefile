.PHONY: all isla-sail isla-litmus isla web test fmt clean install uninstall update
include scripts/run.mk
run:
	cargo fmt && cp log log.1 \
		&&cargo build --release --bin isarch \
		&& bash -c "RUST_BACKTRACE=1 ./target/release/isarch \
		-A ./rv64d.ir -C ./configs/riscv64_difftest.toml --verbose --debug=fmlgcsra --probe-all --trace-all --itrace=output/itrace.txt solve-state --clause=zRTYPE >log 2> >(tee -a log >&2) "

all: isla

isla:
	cargo build --release

check:
	cargo check --release

isla-sail:
	$(MAKE) -C isla-sail isla-sail

.PHONY: build-path-merge-property test-path-merge
PATH_MERGE_OUTPUT_DIR ?= $(CURDIR)/output/path-merge-scenarios
PATH_MERGE_FILTER ?= .
PATH_MERGE_JOBS ?= 1
PATH_MERGE_TIMEOUT ?= 30
PATH_MERGE_PYTHON ?= python3
export PATH_MERGE_FILTER
PATH_MERGE_TARGET_DIR = $(abspath $(or $(CARGO_TARGET_DIR),target))

build-path-merge-property:
	cargo --config 'env.ISLA_Z3_PREFIX="$(abspath $(Z3_PREFIX))"' build --locked \
		--target-dir "$(PATH_MERGE_TARGET_DIR)" --bin isla-property --bin isla-property129

test-path-merge: isla-sail build-path-merge-property
	@ulimit -c 0 && PATH="$(abspath $(Z3_PREFIX))/bin:$$PATH" RUST_BACKTRACE=1 \
		"$(PATH_MERGE_PYTHON)" -u test/path-merge/run_scenarios.py --bitvector both \
		--path-merge-filter "$$PATH_MERGE_FILTER" \
		--jobs "$(PATH_MERGE_JOBS)" --timeout "$(PATH_MERGE_TIMEOUT)" \
		--property-bin-dir "$(PATH_MERGE_TARGET_DIR)/debug" \
		--output-dir "$(PATH_MERGE_OUTPUT_DIR)" --markdown "$(PATH_MERGE_OUTPUT_DIR)/scenarios.md"

.PHONY: test-isarch-path-count
PATH_COUNT_ARGS ?=
test-isarch-path-count: isla-sail build-isarch
	@PATH="$(abspath $(Z3_PREFIX))/bin:$$PATH" LD_LIBRARY_PATH="$(abspath $(Z3_PREFIX))/lib" \
		python3 -u test/isarch/path_count/run.py $(PATH_COUNT_ARGS)

isla-litmus:
	$(MAKE) -C isla-litmus isla-litmus

web:
	$(MAKE) -C web all

test:
# 	test/run_tests.rb --config configs/riscv64.toml --mode quick
	test/run_tests.rb --config configs/riscv64_difftest.toml
	$(MAKE) -C isla-lib test
	$(MAKE) -C isla-cat test
	$(MAKE) -C isla-elf test
	$(MAKE) -C isla-axiomatic test

test-github:
	test/run_tests.rb --config configs/riscv64_ubuntu.toml
	$(MAKE) -C isla-lib test
	$(MAKE) -C isla-cat test
	$(MAKE) -C isla-axiomatic test

fmt:
	$(MAKE) -C isla-lib fmt
	$(MAKE) -C isla-cat fmt
	$(MAKE) -C isla-axiomatic fmt
	$(MAKE) -C isla-mml fmt
	$(MAKE) -C isla-elf fmt
	$(MAKE) -C web fmt
	cargo fmt

clean:
	-$(MAKE) -C isla-sail clean
	-$(MAKE) -C isla-litmus clean
	-$(MAKE) -C isla-cat clean
	-$(MAKE) -C isla-elf clean
	-$(MAKE) -C web clean
	-cargo clean

install: all
	@cargo install --locked --path .

uninstall:
	@cargo uninstall isla

update: uninstall install
