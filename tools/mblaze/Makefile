# Strict ISO C99 Makefile for mblaze (Stage-0 Blaze -> C99 bootstrap compiler)
# Zero dependencies: builds cleanly with Clang, GCC, TinyCC, or CompCert.

CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion
# -no-pie: ASan PIE binaries intermittently segfault at startup in containers
# (shadow-memory interleave with the randomized load base; measured ~15-30% of
# execs in the Debian bookworm CI container, compounding to near-certain
# failure across a test harness's many child invocations).
SANFLAGS ?= -fsanitize=address,undefined -no-pie
MATH_LIB := $(if $(filter Windows_NT,$(OS)),,-lm)
SHIM_LIBS = -pthread $(MATH_LIB) $(if $(filter Linux,$(shell uname -s)),-ldl)

SRCS := \
	src/arena.c \
	src/diag.c \
	src/lexer.c \
	src/macro.c \
	src/clone.c \
	src/core_prelude.c \
	src/const_eval.c \
	src/trait_solver.c \
	src/workspace.c \
	src/process_pool.c \
	src/parser.c \
	src/resolve.c \
	src/emit_c99.c \
	src/main.c

OUT ?= /tmp/mblaze
TEST_TEMP_FLAG := '-DMB_TEST_TEMP_DIR="$(abspath $(dir $(OUT)))"'
PARALLEL_OBJ_DIR := $(OUT).obj
PARALLEL_OBJS := $(patsubst src/%.c,$(PARALLEL_OBJ_DIR)/%.o,$(SRCS))
PARALLEL_FLAGS := $(PARALLEL_OBJ_DIR)/flags.stamp
WORKSPACE_CRATES ?= blaze-memchr blaze-ids blaze-id blaze-code

.PHONY: all mblaze mblaze-parallel error-census test test-diag test-engines test-workspace-c99 verify-chain clean

all: mblaze

mblaze-parallel: $(OUT)

# All three entry points write the same binary. Choose one writer per make.
OBJECT_GOALS := mblaze-parallel test-diag test-ladder
ifneq ($(filter $(OBJECT_GOALS),$(MAKECMDGOALS)),)
mblaze: $(OUT)
# Publish the stamp only after linking. A failed or interrupted build must
# never leave a stamp certifying a mixture of old and new objects.
.PHONY: check-parallel-link
$(OUT): $(PARALLEL_OBJS) check-parallel-link
	$(if $(parallel_rebuilt)$(filter-out check-parallel-link,$?),\
	    set -eu; $(CC) $(CFLAGS) $(SANFLAGS) $(PARALLEL_OBJS) $(MATH_LIB) -o "$@"; \
	    tmp=$$(mktemp "$(PARALLEL_FLAGS).XXXXXX"); trap 'rm -f "$$tmp"' EXIT; \
	    $(parallel_flags) > "$$tmp"; mv "$$tmp" "$(PARALLEL_FLAGS)")
else
mblaze: $(SRCS)
	rm -f "$(PARALLEL_FLAGS)"
	$(CC) $(CFLAGS) $(SANFLAGS) $(SRCS) $(MATH_LIB) -o "$(OUT)"

# Fixture and bootstrap checks use an unsanitized Stage-0 executable.
$(OUT): $(SRCS) $(wildcard src/*.h) Makefile
	mkdir -p "$(@D)"
	rm -f "$(PARALLEL_FLAGS)"
	$(CC) $(CFLAGS) $(SRCS) $(MATH_LIB) -o "$@"
endif

$(PARALLEL_OBJ_DIR):
	mkdir -p "$@"

# macOS Make 3.81 can see equal timestamps after a fast rebuild. Force all
# objects on a flag mismatch, independent of the stamp's modification time.
parallel_quote = '$(subst ','"'"',$(1))'
parallel_flags = printf '%s\000' $(call parallel_quote,$(CC)) $(call parallel_quote,$(CFLAGS)) $(call parallel_quote,$(SANFLAGS)) $(call parallel_quote,$(MATH_LIB))
ifneq ($(filter $(OBJECT_GOALS) $(PARALLEL_OBJS),$(MAKECMDGOALS)),)
ifneq ($(shell $(parallel_flags) | cmp -s - "$(PARALLEL_FLAGS)" || echo changed),)
.PHONY: force-parallel-object
PARALLEL_FORCE := force-parallel-object
endif
endif
$(PARALLEL_OBJS): $(PARALLEL_OBJ_DIR)/%.o: src/%.c $(wildcard src/*.h) Makefile $(PARALLEL_FORCE) | $(PARALLEL_OBJ_DIR)
	$(eval parallel_rebuilt := yes)
	@rm -f "$(PARALLEL_FLAGS)"
	$(CC) $(CFLAGS) $(SANFLAGS) -c "$<" -o "$@"

error-census: src/diag.c src/diag.h src/error_census.c
	$(CC) $(CFLAGS) $(SANFLAGS) src/diag.c src/error_census.c -o /tmp/mblaze_error_census

test-diag: mblaze
	$(CC) $(CFLAGS) $(SANFLAGS) '-DMB_DIAG_TEMP_PREFIX="$(abspath $(OUT))"' src/diag.c tests/test_diag.c -o "$(OUT)_test_diag"
	"$(OUT)_test_diag" "$(OUT)"
	rm -f "$(OUT)_test_diag"

test-workspace-c99:
	@test -x "$(abspath $(OUT))" || { printf '%s\n' 'Build mblaze with the same OUT first.' >&2; exit 1; }
	@test -n "$(strip $(WORKSPACE_CRATES))" || { printf '%s\n' 'WORKSPACE_CRATES must name at least one crate.' >&2; exit 1; }
	@set -e; cd ../..; \
	for crate in $(WORKSPACE_CRATES); do \
	    prefix="$(abspath $(OUT))_$${crate}"; \
	    printf 'Checking %s resolution\n' "$$crate"; \
	    timeout 30 "$(abspath $(OUT))" --check --workspace "crates/$$crate"; \
	    printf 'Emitting %s as C99\n' "$$crate"; \
	    timeout 30 "$(abspath $(OUT))" --lib --workspace "crates/$$crate" -o "$$prefix.c"; \
	    printf 'Compiling %s to an object\n' "$$crate"; \
	    timeout 60 $(CC) -std=c99 -O2 -Wall -Wextra -Werror \
	        -Wno-unused-function -Wno-unused-parameter -Wno-unused-variable \
	        -c -I tools/mblaze/runtime "$$prefix.c" -o "$$prefix.o"; \
	done

test-engines:
	$(CC) $(CFLAGS) $(SANFLAGS) src/arena.c src/trait_solver.c tests/test_trait_solver.c -o "$(OUT)_test_ts" && "$(abspath $(OUT))_test_ts"
	$(CC) $(CFLAGS) $(SANFLAGS) src/arena.c src/const_eval.c tests/test_const_eval.c -o "$(OUT)_test_ce" && "$(abspath $(OUT))_test_ce"
	@set -eu; dir=$$(mktemp -d "$(abspath $(dir $(OUT)))/mblaze-engines.XXXXXX"); \
	    trap 'rm -r "$$dir"' EXIT; \
	    $(CC) $(CFLAGS) $(SANFLAGS) -I src src/mono.c tests/test_mono.c -o "$$dir/mono"; \
	    $(CC) $(CFLAGS) $(SANFLAGS) -I src src/drop_match.c tests/test_drop_match.c -o "$$dir/drop_match"; \
	    $(CC) $(CFLAGS) $(SANFLAGS) -I src src/core_prelude.c tests/test_core_prelude.c -o "$$dir/core_prelude"; \
	    $(CC) $(CFLAGS) $(SANFLAGS) -I runtime tests/test_runtime_core.c $(MATH_LIB) -o "$$dir/runtime_core"; \
	    (cd "$$dir"; ./mono; ./drop_match; ./core_prelude; ./runtime_core)
	$(CC) $(CFLAGS) $(SANFLAGS) $(TEST_TEMP_FLAG) -I runtime tests/test_runtime_shims.c -o "$(OUT)_test_rt" && "$(abspath $(OUT))_test_rt"
	$(CC) $(CFLAGS) $(SANFLAGS) -D_POSIX_C_SOURCE=200809L -DMBLAZE_PTHREADS -I runtime runtime/mblaze_std_shim.c tests/test_std_shim.c $(SHIM_LIBS) -o "$(OUT)_test_std_shim" && "$(abspath $(OUT))_test_std_shim"
	rm -f "$(OUT)_test_ts" "$(OUT)_test_ce" "$(OUT)_test_rt" "$(OUT)_test_std_shim"

.PHONY: test-process-pool
test-process-pool: tests/test_process_pool.c src/process_pool.c src/process_pool.h
	$(CC) $(CFLAGS) $(SANFLAGS) tests/test_process_pool.c src/process_pool.c -o "$(OUT)_test_pool"
	"$(abspath $(OUT))_test_pool"
	rm -f "$(OUT)_test_pool"

test: test-engines test-diag test-abi-contract test-ladder test-process-pool test-shards

.PHONY: test-ladder test-stage1-graph test-stage1-main test-shards
# The aggregate test already builds mblaze. Don't race a second writer to OUT.
test-stage1-graph test-stage1-main test-shards: $(if $(filter test mblaze all test-diag test-abi-contract test-ladder,$(MAKECMDGOALS)),mblaze,$(OUT))

test-stage1-main:
	@set -eu; cd ../..; \
	set -- "$(abspath $(OUT))" --workspace crates/blaze-bootstrap crates/blaze-bootstrap/src/main.rs; \
	"$$@" --check; \
	dir=$$(mktemp -d "$(abspath $(OUT)).shards.XXXXXX"); trap 'rm -rf "$$dir"' EXIT; \
	"$$@" --emit-shards "$$dir" --shards 4

test-stage1-graph:
	@set -eu; cd ../..; \
	graph=$$(mktemp "$(abspath $(OUT)).graph.XXXXXX"); trap 'rm -f "$$graph"' EXIT; \
	"$(abspath $(OUT))" --workspace crates/blaze-bootstrap --print-graph-deps > "$$graph"; \
	awk -f tools/mblaze/tests/stage1_graph.awk tools/mblaze/tests/stage1_graph.txt "$$graph"

test-ladder: test-stage1-graph
	$(CC) $(CFLAGS) $(SANFLAGS) -I src src/workspace.c tests/test_workspace.c -o "$(abspath $(OUT))_workspace"
	cd ../.. && "$(abspath $(OUT))_workspace" --stage1
	rm -f "$(abspath $(OUT))_workspace"
	$(CC) $(CFLAGS) $(SANFLAGS) $(TEST_TEMP_FLAG) tests/verify_stage0.c -o "$(abspath $(OUT))_verify_stage0"
	cd ../.. && "$(abspath $(OUT))_verify_stage0" --ladder "$(abspath $(OUT))" tools/mblaze "$(CC)" "$(SANFLAGS)"
	rm -f "$(abspath $(OUT))_verify_stage0"

# Match raw CASE against in-tree filenames before Make can build the compiler.
ifneq ($(filter test-stage0-case,$(MAKECMDGOALS)),)
ifeq ($(strip $(value CASE)),)
$(error test-stage0-case requires at least one CASE, e.g. CASE=31_emit_c99_slices)
endif
CASE_FILES := $(filter-out tests/15_rung2_extern_crates.rs tests/64_exit_code.rs tests/65_host.rs \
    tests/ext_fmt_core.rs $(wildcard tests/*_live_*.rs tests/m[0-9][0-9]_*.rs),$(wildcard tests/*.rs))
ifneq ($(filter-out $(basename $(notdir $(CASE_FILES))),$(value CASE)),)
$(error unknown standalone CASE '$(value CASE)' in tools/mblaze/tests)
endif
.SILENT: $(OUT)
.PHONY: test-stage0-case
test-stage0-case: $(OUT)
	@set -eu; cd ../..; \
	dir=$$(mktemp -d "$(abspath $(dir $(OUT)))/mblaze-case.XXXXXX"); \
	step=emit; trap 'rc=$$?; if test "$$rc" -ne 0; then printf "FAIL %s %s (exit %s)\n" "$$CASE" "$$step" "$$rc" >&2; fi; rm -r "$$dir"' EXIT; \
	compile_fixture() { \
	    step="compile $$*"; \
	    $(CC) $(filter-out -O%,$(CFLAGS)) "$$@" -I tools/mblaze/runtime "$$dir/test.c" \
	        tools/mblaze/runtime/mblaze_std_shim.c $(SHIM_LIBS) -o "$$dir/test"; \
	}; \
	for CASE in $$CASE; do \
	    step=emit; "$(abspath $(OUT))" "tools/mblaze/tests/$$CASE.rs" -o "$$dir/test.c"; \
	    for opt in -O0 -O1; do \
	        compile_fixture $(SANFLAGS) "$$opt"; \
	        step="run $$opt"; "$$dir/test" > "$$dir/$$opt.stdout"; \
	        if test "$${LEAKS:-0}" = 1 && test "$$opt" = -O0; then \
	            $(if $(strip $(SANFLAGS)),compile_fixture -O0;) \
	            step=leaks; leaks --atExit -- "$$dir/test"; \
	        fi; \
	    done; \
	    step="compare stdout"; cmp "$$dir/-O0.stdout" "$$dir/-O1.stdout"; \
	    printf 'PASS %s (-O0, -O1)\n' "$$CASE"; \
	done
endif

verify-chain:
	$(CC) $(CFLAGS) src/verify_chain.c -o /tmp/mblaze_verify_chain
	cd ../.. && /tmp/mblaze_verify_chain
	rm -f /tmp/mblaze_verify_chain

clean:
	rm -f "$(OUT)" "$(OUT)_test_diag" "$(abspath $(OUT))_verify_stage0" /tmp/mblaze_verify_chain "$(OUT)_test_ts" "$(OUT)_test_ce" "$(OUT)_test_rt" /tmp/mblaze_test_ts /tmp/mblaze_test_ce /tmp/mblaze_test_rt /tmp/mblaze_test_diag /tmp/mblaze_error_census
	rm -f $(PARALLEL_OBJS) "$(PARALLEL_FLAGS)"
	if test -d "$(PARALLEL_OBJ_DIR)"; then rmdir "$(PARALLEL_OBJ_DIR)"; fi
	@set -eu; root="$(abspath $(OUT)).stage1"; \
	if test -d "$$root" && ! test -L "$$root"; then \
	    for dir in "$$root"/shards-[0-9]*; do \
	        case $${dir##*/shards-} in *[!0-9]*) continue ;; esac; \
	        rm -rf "$$dir"; \
	    done; \
	fi

BOOTSTRAP_OUT ?= $(OUT)-bootstrap
STAGE0_OUT ?= $(OUT)-stage0
STAGE1_OUT ?= $(OUT)-stage1
STAGE1_TEST_OUT ?= $(OUT)-test-stage1-driver
STAGE1_CFLAGS := $(CFLAGS) $(SANFLAGS)

.PHONY: mblaze-stage0 bootstrap stage1-live test-stage1-driver

mblaze-stage0: $(SRCS)
	$(CC) $(CFLAGS) $(SRCS) $(MATH_LIB) -o "$(STAGE0_OUT)"

bootstrap: bootstrap.c bootstrap_cache.inc bootstrap_sources.inc src/hop_chain.h src/hop_chain.c src/process_pool.h src/process_pool.c
	$(CC) $(STAGE1_CFLAGS) bootstrap.c -o "$(BOOTSTRAP_OUT)"

test-shards:
	@sh tests/test_shards.sh "$(abspath $(OUT))" $(call parallel_quote,$(CC)) $(call parallel_quote,$(SHIM_LIBS))

.PHONY: test-cache test-stage1-cache
test-cache: $(OUT) bootstrap
	cd ../.. && sh tools/mblaze/tests/test_parallel.sh "$(abspath $(OUT))" "$(abspath $(BOOTSTRAP_OUT))"

test-stage1-cache:
	+@sh tests/test_stage1_cache.sh $(call parallel_quote,$(MAKE)) $(call parallel_quote,$(CC))

stage1-live: mblaze-stage0 bootstrap
	cd ../.. && "$(abspath $(BOOTSTRAP_OUT))" --stage1-live --sanitize --cc "$(CC)" --mblaze-bin "$(abspath $(STAGE0_OUT))" --out-dir "$(abspath $(STAGE1_OUT))"

test-stage1-driver: mblaze-stage0
	$(CC) $(STAGE1_CFLAGS) $(TEST_TEMP_FLAG) tests/test_stage1_driver.c -o "$(STAGE1_TEST_OUT)"
	cd ../.. && "$(abspath $(STAGE1_TEST_OUT))" "$(abspath $(STAGE0_OUT))" "$(CC)"

.PHONY: test-abi-contract
test-abi-contract: mblaze
	$(CC) $(STAGE1_CFLAGS) -I src src/abi_layout.c tests/test_abi_layout.c -o "$(OUT)_layout_test"
	"$(abspath $(OUT))_layout_test"
	rm -f "$(OUT)_layout_test"
	$(CC) $(STAGE1_CFLAGS) -I runtime tests/test_abi_contract.c -o "$(OUT)_contract_test"
	"$(abspath $(OUT))_contract_test" "$(abspath $(OUT))" "$(CC)"
	$(CC) $(STAGE1_CFLAGS) -I src src/hop_chain.c tests/test_hop_chain.c -o "$(OUT)_receipt_test"
	"$(abspath $(OUT))_receipt_test"
	rm -f "$(OUT)_contract_test" "$(OUT)_receipt_test"

.PHONY: test-host
test-host:
	@set -eu; cd ../..; \
	work=$$(mktemp -d "$(abspath $(OUT))_host.XXXXXX"); \
	trap 'rm -r "$$work"' EXIT; \
	mkdir "$$work/empty"; \
	for fixture in 64_exit_code 65_host; do \
	    prefix="$$work/$$fixture"; \
	    "$(abspath $(OUT))" "tools/mblaze/tests/$$fixture.rs" -o "$$prefix.c"; \
	    $(CC) $(CFLAGS) $(if $(filter 1,$(LEAKS)),,$(SANFLAGS)) -DMBLAZE_PTHREADS -I tools/mblaze/runtime "$$prefix.c" \
	        tools/mblaze/runtime/mblaze_std_shim.c $(SHIM_LIBS) -o "$$prefix"; \
	done; \
	mv "$$work/64_exit_code" "$$work/replacement"; \
	ln "$$work/65_host" "$$work/app"; \
	MB_HOST_TEST_DIR="$$work" $(if $(filter 1,$(LEAKS)),leaks --atExit --) "$$work/65_host"; \
	test -d "$$work/empty" && ! test "$$work/65_host" -ef "$$work/app" || exit 1; \
	cmp "$$work/fresh" "$$work/replacement"; \
	actual=0; "$$work/app" || actual=$$?; \
	test "$$actual" -eq 17 || { echo "replacement exited $$actual, expected 17" >&2; exit 1; }

# Reproduce a subset of the Stage-1 driver plan without rebuilding Stage 0.
# Keep the workspace root fixed so dependency features match the full link.
STAGE1_UNITS ?= parser blaze_flow blaze_lir blaze_typeck blaze_emit blaze_build main
.PHONY: test-stage1-units $(addprefix stage1-unit-,$(STAGE1_UNITS))
test-stage1-units: $(addprefix stage1-unit-,$(STAGE1_UNITS))
$(addprefix stage1-unit-,$(STAGE1_UNITS)): stage1-unit-%:
	@set -eu; cd ../..; \
	prefix="$(abspath $(OUT))_stage1_$*"; \
	case "$*" in \
	    main) set -- --workspace crates/blaze-bootstrap crates/blaze-bootstrap/src/main.rs ;; \
	    blaze_sys) set -- --lib --crate-name blaze_sys tools/mblaze/runtime/blaze_sys_c99.rs ;; \
	    *) set -- --lib --workspace crates/blaze-bootstrap --workspace-pkg "$*" ;; \
	esac; \
	printf 'Emitting %s\n' "$*"; \
	"$(abspath $(OUT))" --max-errors 20 "$$@" -o "$$prefix.c"; \
	$(CC) -std=c99 -O2 -Werror -Itools/mblaze/runtime -c "$$prefix.c" -o "$$prefix.o"; \
	printf 'PASS %s.o\n' "$$prefix"

# The main translation unit embeds its Rust dependencies. Use the two host
# shims for quick runtime probes, then verify the complete link separately.
STAGE1_MAIN_C ?= $(abspath $(OUT))_stage1_main.c
.PHONY: stage1-debug-link
stage1-debug-link:
	$(CC) -std=c99 -O0 -I runtime "$(STAGE1_MAIN_C)" \
		-DMBLAZE_PTHREADS runtime/mblaze_std_shim.c runtime/mblaze_sys_bridge.c $(SHIM_LIBS) -o "$(abspath $(OUT))_stage1_debug"

STAGE1_SMOKE_DIR ?= /tmp/blaze-stage-out
STAGE1_CACHE_DIR ?= $(if $(strip $(HOME)),$(HOME)/.cache/mblaze/stage1)
STAGE1_BIN ?= $(STAGE1_SMOKE_DIR)/stage1-blaze-bootstrap
SHARDS ?= 16
JOBS ?= $(shell sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
STAGE1_OPT_GOALS := stage1-blaze-bootstrap-O1 stage1-blaze-bootstrap-O2
STAGE1_OPT_GOAL := $(sort $(filter $(STAGE1_OPT_GOALS),$(MAKECMDGOALS)))
ifneq ($(STAGE1_OPT_GOAL),)
ifneq ($(words $(STAGE1_OPT_GOAL)),1)
$(error select one Stage-1 optimization level per invocation)
endif
STAGE1_OPT ?= $(patsubst stage1-blaze-bootstrap-O%,%,$(STAGE1_OPT_GOAL))
ifneq (stage1-blaze-bootstrap-O$(STAGE1_OPT),$(STAGE1_OPT_GOAL))
$(error $(STAGE1_OPT_GOAL) conflicts with STAGE1_OPT=$(STAGE1_OPT))
endif
.PHONY: $(STAGE1_OPT_GOAL)
$(STAGE1_OPT_GOAL): stage1-blaze-bootstrap
endif
STAGE1_OPT ?= 0
ifeq ($(STAGE1_OPT),0)
override STAGE1_SUFFIX :=
else ifeq ($(STAGE1_OPT),1)
override STAGE1_SUFFIX := -O1
else ifeq ($(STAGE1_OPT),2)
override STAGE1_SUFFIX := -O2
else
$(error STAGE1_OPT must be 0, 1 or 2)
endif
# Treat even an overridden STAGE1_BIN as a base path. Reserve the optimized
# suffix so a subsequent debug build cannot mistake that compiler for its own.
ifneq ($(filter %-O1 %-O2 %-o1 %-o2,$(STAGE1_BIN)),)
$(error use STAGE1_OPT and omit the -O1 or -O2 suffix from STAGE1_BIN)
endif
# Keep fixture manifests and offline records at the shared input root.
# Separate published binaries and logs without changing executable basenames.
override STAGE1_RESULTS := $(abspath $(STAGE1_SMOKE_DIR))$(if $(STAGE1_SUFFIX),/O$(STAGE1_OPT))
BODY_PROBES := stage1-check-item stage1-check-changes
ifeq ($(origin STAGE1_EXE),command line)
ifneq ($(filter-out $(BODY_PROBES),$(MAKECMDGOALS)),)
$(error STAGE1_EXE may only pin a compiler for $(BODY_PROBES))
endif
ifeq ($(filter /%,$(firstword $(STAGE1_EXE))),)
$(error STAGE1_EXE must be an absolute path to an executable)
endif
override PINNED_STAGE1 := yes
else
override PINNED_STAGE1 :=
override STAGE1_EXE := $(STAGE1_BIN)$(STAGE1_SUFFIX)
endif

# Check arguments before Make can rebuild the included workspace graph.
ifneq ($(filter stage1-check-item,$(MAKECMDGOALS)),)
ifeq ($(strip $(ITEM)),)
$(error stage1-check-item requires ITEM=crate::function or a 32-digit hex item key)
endif
endif
ifneq ($(filter $(BODY_PROBES),$(MAKECMDGOALS)),)
ITEM_CONTEXT ?= blaze-cli
ifeq ($(ITEM_CONTEXT),blaze-cli)
ITEM_ARGS := -p blaze-cli --bin blaze
else ifeq ($(ITEM_CONTEXT),front-smoke)
ITEM_ARGS := --manifest-path crates/blaze-bootstrap/tests/front/Cargo.toml -p front-smoke
else ifeq ($(ITEM_CONTEXT),blaze-bootstrap)
ITEM_ARGS := -p blaze-bootstrap --bin blaze-bootstrap
else
$(error ITEM_CONTEXT must be blaze-cli, front-smoke or blaze-bootstrap)
endif
endif

# Generate the manifest before loading graph.mk. Even reading that include
# can trigger a Stage-0 rebuild. The submake reuses the ordinary probe path.
PROBES := gate-d gate-e-launcher stage1-check-item
.PHONY: $(BODY_PROBES) gate-d gate-e-launcher
ifneq ($(filter stage1-check-changes,$(MAKECMDGOALS)),)
ifneq ($(origin _CHANGE_MANIFEST),command line)
export BASE ?= HEAD
export PATH_FILTER
stage1-check-changes:
	@set -eu; out="$(STAGE1_RESULTS)"; mkdir -p "$$out"; \
	manifest=$$(mktemp "$$out/changed-items.XXXXXX"); \
	trap 'rm -f "$$manifest"' EXIT; \
	set -- "$$BASE"; if test -n "$$PATH_FILTER"; then set -- "$$@" "$$PATH_FILTER"; fi; \
	(cd ../.. && sh tools/mblaze/changed-items.sh "$$@") > "$$manifest"; \
	test -s "$$manifest" || { echo "No changed Rust ranges for $$*" >&2; exit 1; }; \
	trap - EXIT; \
	$(MAKE) stage1-check-changes STAGE1_OPT=$(STAGE1_OPT) _CHANGE_MANIFEST="$$manifest"
else
PROBES += stage1-check-changes
stage1-check-changes: probe_args = $(ITEM_ARGS) --check-changes "$$_CHANGE_MANIFEST"
endif
endif

STAGE1_CHECKS := test-stage1-hello test-stage1-front test-stage1-shim test-stage1-cli stage1-front-smoke
ifeq ($(PINNED_STAGE1),)
STAGE1_OBJ_DIR := $(abspath $(OUT)).stage1
STAGE1_SHIMS := $(addprefix $(STAGE1_OBJ_DIR)/,$(addsuffix $(STAGE1_SUFFIX).o,mblaze_std_shim mblaze_sys_bridge))

$(STAGE1_OBJ_DIR):
	mkdir -p "$@"

# Check the key even when timestamps look fresh. CC can change in place,
# and another OUT may have installed a different executable at STAGE1_BIN.
.PHONY: check-stage1-key
STAGE1_CACHE_ARGS = "$@" "$(STAGE1_OPT)" $(call parallel_quote,$(STAGE1_CACHE_DIR)) $(call parallel_quote,$(CC))
STAGE1_CACHE_DEPS := stage1-cache.sh $(wildcard runtime/*.h) check-stage1-key
$(STAGE1_OBJ_DIR)/%$(STAGE1_SUFFIX).o: runtime/%.c $(STAGE1_CACHE_DEPS) | $(STAGE1_OBJ_DIR)
	@sh stage1-cache.sh obj $(STAGE1_CACHE_ARGS) "$<"

# Emit C without compiling it via make -C tools/mblaze /tmp/mblaze.stage1/shards-16/shards.list
# Direct runtime object builds need neither Stage-0 nor the workspace graph.
STAGE1_LIST_GOALS := $(filter $(STAGE1_OBJ_DIR)/shards-%/shards.list,$(MAKECMDGOALS))
ifneq ($(filter $(STAGE1_LIST_GOALS) stage1-blaze-bootstrap $(STAGE1_OPT_GOALS) stage1-front-smoke test-stage1-determinism $(PROBES),$(MAKECMDGOALS)),)
.DELETE_ON_ERROR:
.PHONY: stage1-blaze-bootstrap
stage1-blaze-bootstrap: $(STAGE1_EXE)

# Make remakes this include after building Stage-0, then rereads the graph.
STAGE1_GRAPH := $(STAGE1_OBJ_DIR)/graph.mk
include $(STAGE1_GRAPH)
STAGE1_MANIFESTS := $(addsuffix /Cargo.toml,$(STAGE1_CRATES))
# A removed dependency can disappear before the graph is refreshed.
$(STAGE1_MANIFESTS):
$(STAGE1_GRAPH): $(OUT) ../../Cargo.toml ../../Cargo.lock $(STAGE1_MANIFESTS) | $(STAGE1_OBJ_DIR)
	@set -eu; cd ../..; \
	raw=$$(mktemp "$@.raw.XXXXXX"); tmp=; \
	trap 'rm -f "$$raw" "$$tmp"' EXIT; \
	tmp=$$(mktemp "$@.XXXXXX"); \
	"$(abspath $(OUT))" --workspace crates/blaze-bootstrap --print-graph > "$$raw"; \
	awk 'BEGIN { expected = 63; printf "STAGE1_CRATES :=" } \
		{ if (NF != 3 || !sub(/^\(/, "", $$3) || !sub(/\/src\/lib\.rs\)$$/, "", $$3)) \
		    { print "Invalid Stage-1 graph row: " $$0 > "/dev/stderr"; exit 1 } \
		  printf " %s", $$3 } \
		END { print ""; if (NR != expected) { print "Expected " expected " Stage-1 crates, got " NR > "/dev/stderr"; exit 1 } }' "$$raw" > "$$tmp"; \
	mv "$$raw" "$@.raw"; \
	mv "$$tmp" "$@"

# Include directories so removing or renaming a module invalidates the C.
STAGE1_ROOTS := $(wildcard $(addsuffix /src,$(STAGE1_CRATES)))
ifneq ($(STAGE1_ROOTS),)
STAGE1_INPUTS := $(shell fd --threads 2 --type f --type d . $(STAGE1_ROOTS) || echo FAILED)
ifneq ($(filter FAILED,$(STAGE1_INPUTS)),)
$(error Could not list Stage-1 source files with fd)
endif
endif
# Normalize before using the count in a path. Switching counts must never
# reuse a manifest for a different partition, even with unchanged inputs.
STAGE1_SHARD_COUNT := $(shell printf '%s\n' $(call parallel_quote,$(SHARDS)) | LC_ALL=C awk 'END { if (NR == 1 && /^[0-9]+$$/) { n = $$0+0; print (n < 1 ? 1 : n > 256 ? 256 : n) } }')
ifeq ($(STAGE1_SHARD_COUNT),)
$(error SHARDS must be a decimal integer)
endif
STAGE1_SHARD_DIR := $(STAGE1_OBJ_DIR)/shards-$(STAGE1_SHARD_COUNT)
STAGE1_LIST := $(STAGE1_SHARD_DIR)/shards.list
ifneq ($(filter-out $(STAGE1_LIST),$(STAGE1_LIST_GOALS)),)
$(error SHARDS=$(SHARDS) requires the manifest goal $(STAGE1_LIST))
endif
# A surviving manifest alone does not imply all of its outputs still exist.
STAGE1_GENERATED := $(addprefix $(STAGE1_SHARD_DIR)/,shared.h shard_main.c $(shell awk 'BEGIN { for (i=0; i<$(STAGE1_SHARD_COUNT); i++) printf "shard_%02d.c ", i }'))
ifneq ($(filter-out $(wildcard $(STAGE1_GENERATED)),$(STAGE1_GENERATED)),)
.PHONY: force-stage1-emission
$(STAGE1_LIST): force-stage1-emission
endif
# blaze-toolchain embeds this file with include_bytes! outside its src tree.
$(STAGE1_LIST): ../../crates/blaze-toolchain/PINNED
$(STAGE1_LIST): $(STAGE1_GRAPH) $(OUT) runtime/blaze_sys_c99.rs $(addsuffix /src,$(STAGE1_CRATES)) $(STAGE1_INPUTS) | $(STAGE1_OBJ_DIR)
	@set -eu; cd ../..; \
	mkdir -p "$(@D)"; \
	tmp=$$(mktemp -d "$(@D)/emit.XXXXXX"); trap 'rm -rf "$$tmp"' EXIT; \
	"$(abspath $(OUT))" --workspace crates/blaze-bootstrap crates/blaze-bootstrap/src/main.rs \
	    --emit-shards "$$tmp" --shards $(STAGE1_SHARD_COUNT); \
	rm -f "$@"; \
	mv -f "$$tmp/shared.h" "$$tmp"/shard_*.c "$(@D)/"; \
	mv -f "$$tmp/shards.list" "$@"

$(STAGE1_EXE): $(STAGE1_LIST) $(STAGE1_SHIMS) $(STAGE1_CACHE_DEPS)
	@mkdir -p "$(@D)"
	@sh stage1-cache.sh shards $(STAGE1_CACHE_ARGS) "$<" $(STAGE1_SHARD_COUNT) $(call parallel_quote,$(JOBS)) $(foreach obj,$(STAGE1_SHIMS),$(call parallel_quote,$(obj)))

# Mixed parallel goals must all test the compiler built by this invocation.
$(STAGE1_CHECKS): stage1-blaze-bootstrap
$(PROBES): stage1-blaze-bootstrap
# With multiple explicit goals, finish the shared rebuild before a submake
# can ask for the same object files.
stage1-check-changes: stage1-blaze-bootstrap
endif
endif

gate-d: probe_args = -p blaze-cli --bin blaze -o "$$out/stage2-blaze"
gate-e-launcher: probe_args = -p blaze-launcher --bin blaze-launcher -o "$$out/blaze-launcher"
stage1-check-item: probe_args = $(ITEM_ARGS) --check-item "$$ITEM"

# fd 3 keeps live output on the terminal. fd 4 carries only the compiler's
# status out of the pipeline, independently of awk's status (POSIX sh).
$(PROBES):
	@set -eu; cd ../..; out="$(STAGE1_RESULTS)"; mkdir -p "$$out"; \
	exe="$(if $(PINNED_STAGE1),$$STAGE1_EXE,$(abspath $(STAGE1_EXE)))"; \
	if test -n "$(PINNED_STAGE1)"; then \
	    test -f "$$exe" && test -x "$$exe" || { echo "STAGE1_EXE is not executable: $$exe" >&2; exit 1; }; \
	    printf 'Using pinned Stage-1 compiler %s\n' "$$exe"; \
	fi; \
	set -- "$$exe" build $(probe_args); \
	stamp=$$(date -u +%Y%m%dT%H%M%SZ); start=$$(date +%s); \
	log=$$(mktemp "$$out/$@.$$stamp.XXXXXX"); \
	printf '%s log=%s\n' "$@" "$$log"; \
	exec 3>&1; logger=0; \
	status=$$({ \
	    { printf 'started=%s $(if $(PINNED_STAGE1),compiler=pinned )command=%s\n' "$$stamp" "$$*"; \
	      rc=0; "$$@" 2>&1 || rc=$$?; printf '%s\n' "$$rc" >&4; \
	    } | awk -v logpath="$$log" -v start="$$start" ' \
	        /^blaze-bootstrap: (phase=|[0-9]+\/[0-9]+ (reachable instances|compiled functions encoded))/ { \
	            clock = "date +%s"; if ((clock | getline now) != 1 || close(clock)) exit 1; \
	            $$0 = $$0 " elapsed_s=" (now - start) \
	        } \
	        { print; print >> logpath; fflush() }' >&3; \
	} 4>&1) || logger=$$?; \
	end=$$(date +%s); \
	printf 'elapsed_s=%s exit=%s\n' "$$((end - start))" "$$status" | tee -a "$$log" || logger=$$?; \
	test "$$status" = 0 || exit "$${status:-1}"; exit "$$logger"

# Exercise the real pipeline with a failing command and no compiler build.
.PHONY: test-stage1-log
test-stage1-log:
	@set -eu; dir=$$(mktemp -d "$(abspath $(dir $(OUT)))/stage1-log.XXXXXX"); \
	trap 'rm -r "$$dir"' EXIT; \
	mkdir "$$dir/out.stage1"; : > "$$dir/out.stage1/graph.mk"; \
	printf '%s\n' '#!/bin/sh' 'echo "blaze-bootstrap: phase=reachable" >&2' \
	    'echo "blaze-bootstrap: 1/2 reachable instances" >&2' \
	    'echo "blaze-bootstrap: 2/2 compiled functions encoded" >&2' \
	    'echo "probe failed"' 'exit 37' > "$$dir/probe"; chmod +x "$$dir/probe"; \
	rc=0; LC_ALL=C $(MAKE) stage1-check-item ITEM=probe::body OUT="$$dir/out" STAGE1_OPT=0 STAGE1_BIN="$$dir/probe" STAGE1_SMOKE_DIR="$$dir" \
	    -o "$$dir/out.stage1/graph.mk" -o "$$dir/probe" > "$$dir/console" 2>&1 || rc=$$?; \
	test "$$rc" -ne 0 && rg -q 'Error 37' "$$dir/console" || { cat "$$dir/console"; exit 1; }; \
	for stream in "$$dir/console" "$$dir"/stage1-check-item.*; do \
	    rg -q '^blaze-bootstrap: phase=reachable elapsed_s=[0-9]+$$' "$$stream"; \
	    rg -q '^blaze-bootstrap: 1/2 reachable instances elapsed_s=[0-9]+$$' "$$stream"; \
	    rg -q '^blaze-bootstrap: 2/2 compiled functions encoded elapsed_s=[0-9]+$$' "$$stream"; \
	    rg -q '^probe failed$$' "$$stream"; \
	    rg -q '^elapsed_s=[0-9]+ exit=37$$' "$$stream"; \
	done; \
	mkdir "$$dir/pinned-logs"; \
	rc=0; LC_ALL=C $(MAKE) stage1-check-item ITEM_CONTEXT=blaze-bootstrap ITEM=probe::body \
	    STAGE1_OPT=2 STAGE1_EXE="$$dir/probe" STAGE1_SMOKE_DIR="$$dir/pinned-logs" OUT="$$dir/unused" CC=false \
	    > "$$dir/pinned" 2>&1 || rc=$$?; \
	test "$$rc" -ne 0 && rg -q 'Error 37' "$$dir/pinned" || { cat "$$dir/pinned"; exit 1; }; \
	rg -q 'compiler=pinned command=.* build -p blaze-bootstrap --bin blaze-bootstrap --check-item probe::body$$' "$$dir"/pinned-logs/O2/stage1-check-item.*; \
	test ! -e "$$dir/unused.stage1"

.PHONY: test-stage1-println test-stage1-determinism $(STAGE1_CHECKS)
test-stage1-println: test-stage1-hello test-stage1-front

export STAGE1_DETERMINISM_JOBS ?= 1 4 8 12
test-stage1-determinism: stage1-blaze-bootstrap
	@set -efu; set -- $$STAGE1_DETERMINISM_JOBS; \
	test "$$#" -ge 2 && test "$$1" = 1 || { echo 'STAGE1_DETERMINISM_JOBS must start with 1 followed by parallel counts' >&2; exit 1; }; \
	shift; \
	for jobs do \
	    case "$$jobs" in *[!0-9]*|0*|1) echo "Invalid parallel worker count $$jobs" >&2; exit 1 ;; esac; \
	done; \
	cd ../..; out="$(STAGE1_RESULTS)"; mkdir -p "$$out"; \
	work=$$(mktemp -d "$$out/determinism.XXXXXX"); trap 'rm -r "$$work"' EXIT; \
	for jobs in 1 "$$@"; do \
	    run=$$(mktemp -d "$$work/$$jobs.XXXXXX"); bin="$$run/front-smoke"; \
	    BLAZE_BOOTSTRAP_JOBS=$$jobs "$(abspath $(STAGE1_EXE))" build \
	        --manifest-path crates/blaze-bootstrap/tests/front/Cargo.toml \
	        -p front-smoke --out-dir "$(abspath $(STAGE1_SMOKE_DIR))" -o "$$bin"; \
	    shasum -a 256 "$$bin"; \
	    if test "$$jobs" = 1; then reference=$$bin; else cmp "$$reference" "$$bin"; fi; \
	done

test-stage1-hello: pkg = hello_println
test-stage1-front stage1-front-smoke: pkg = front-smoke
test-stage1-shim: pkg = blaze-fact-shim
test-stage1-cli: pkg = blaze-cli

# Each probe builds and runs a fresh binary under its real basename. Only
# publish it after verification, even when a previous run left a valid file.
$(STAGE1_CHECKS):
	@set -eu; cd ../..; out="$(STAGE1_RESULTS)"; inputs="$(abspath $(STAGE1_SMOKE_DIR))"; \
	mkdir -p "$$out"; \
	work=$$(mktemp -d "$$out/$(pkg).XXXXXX"); \
	trap 'rm -r "$$work"' EXIT; \
	manifest=Cargo.toml; name=$(pkg); dest="$$out"; set --; \
	case $(pkg) in \
	    hello_println) \
	        if test -f "$$inputs/Cargo.toml"; then \
	            manifest="$$inputs/Cargo.toml"; \
	        else \
	            manifest="$$work/Cargo.toml"; \
	            printf '%s\n' 'fn main() {' '    println!("hello from blaze stage1: {}", 2 + 2);' '}' > "$$work/hello_println.rs"; \
	            printf '%s\n' '[workspace]' 'resolver = "3"' '' '[package]' 'name = "hello_println"' \
	                'version = "0.1.0"' 'edition = "2024"' '' '[[bin]]' 'name = "hello_println"' 'path = "hello_println.rs"' > "$$manifest"; \
	            printf '%s\n' 'version = 4' '' '[[package]]' 'name = "hello_println"' 'version = "0.1.0"' > "$$work/Cargo.lock"; \
	        fi ;; \
	    front-smoke) manifest=crates/blaze-bootstrap/tests/front/Cargo.toml ;; \
	    blaze-cli) name=blaze; dest="$$out/stage2"; set -- --bin blaze ;; \
	esac; \
	bin="$$work/$$name"; \
	"$(abspath $(STAGE1_EXE))" build --manifest-path "$$manifest" -p $(pkg) "$$@" --out-dir "$$inputs" -o "$$bin"; \
	kind=$$(file -b "$$bin"); \
	case "$$kind" in 'Mach-O 64-bit executable arm64'*) ;; *) echo "$(pkg): $$kind" >&2; exit 1 ;; esac; \
	unset BLAZE_FACT_SHIM_RUN; set --; expected=0; \
	case $(pkg) in blaze-fact-shim) expected=127 ;; blaze-cli) set -- --version ;; esac; \
	rc=0; $(if $(filter test-stage1-%,$@),timeout 10) "$$bin" "$$@" > "$$bin.stdout" 2> "$$bin.stderr" || rc=$$?; \
	echo "$(pkg) exit=$$rc"; cat "$$bin.stdout"; cat "$$bin.stderr" >&2; \
	test "$$rc" -eq "$$expected"; \
	case $(pkg) in \
	    hello_println) printf 'hello from blaze stage1: 4\n' | cmp - "$$bin.stdout" ;; \
	    front-smoke) printf 'hello\nsum = 4\n' | cmp - "$$bin.stdout" ;; \
	    blaze-fact-shim) test ! -s "$$bin.stdout"; rg -q 'no BLAZE_FACT_SHIM_RUN' "$$bin.stderr" ;; \
	    blaze-cli) rg -q '^blaze .+' "$$bin.stdout" ;; \
	esac; \
	mkdir -p "$$dest"; mv "$$bin" "$$bin.stdout" "$$bin.stderr" "$$dest/"; \
	wc -c "$$dest/$$name"; shasum -a 256 "$$dest/$$name"

.PHONY: check-front-imports
check-front-imports:
	@set -eu; bin="$(STAGE1_RESULTS)/front-smoke"; \
	fixups=$$(xcrun dyld_info -fixups "$$bin"); \
	check_bind() { \
	    printf '%s\n' "$$fixups" | rg "^\s*__DATA_CONST\s+$$1\s+\S+\s+bind\s+libSystem/$$2\s*$$" || { \
	        echo "$$bin missing $$1 bind for libSystem/$$2" >&2; exit 1; \
	    }; \
	}; \
	check_bind __got _mach_task_self_; \
	check_bind __const _mach_task_self_; \
	check_bind __const _getpid
