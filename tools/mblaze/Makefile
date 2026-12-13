# Strict ISO C99 Makefile for mblaze (Stage-0 Blaze -> C99 bootstrap compiler)
# Zero dependencies: builds cleanly with Clang, GCC, TinyCC, or CompCert.

CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion
SANFLAGS ?= -fsanitize=address,undefined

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
	src/parser.c \
	src/resolve.c \
	src/emit_c99.c \
	src/main.c

OUT ?= /tmp/mblaze
TEST_TEMP_FLAG := '-DMB_TEST_TEMP_DIR="$(abspath $(dir $(OUT)))"'
PARALLEL_OBJ_DIR := $(OUT).obj
PARALLEL_OBJS := $(patsubst src/%.c,$(PARALLEL_OBJ_DIR)/%.o,$(SRCS))
WORKSPACE_CRATES ?= blaze-memchr blaze-ids blaze-id blaze-code

.PHONY: all mblaze mblaze-parallel force-parallel-object error-census test test-diag test-engines test-workspace-c99 verify-chain clean

all: mblaze

mblaze: $(SRCS)
	$(CC) $(CFLAGS) $(SANFLAGS) $(SRCS) -o $(OUT)

mblaze-parallel: $(PARALLEL_OBJS)
	$(CC) $(CFLAGS) $(SANFLAGS) $(PARALLEL_OBJS) -o $(OUT)

$(PARALLEL_OBJ_DIR):
	mkdir -p "$@"

# Recompile each translation unit so CC, CFLAGS and SANFLAGS can change between runs.
$(PARALLEL_OBJS): $(PARALLEL_OBJ_DIR)/%.o: src/%.c force-parallel-object | $(PARALLEL_OBJ_DIR)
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
	$(CC) $(CFLAGS) $(SANFLAGS) $(TEST_TEMP_FLAG) -I runtime tests/test_runtime_shims.c -o "$(OUT)_test_rt" && "$(abspath $(OUT))_test_rt"
	rm -f "$(OUT)_test_ts" "$(OUT)_test_ce" "$(OUT)_test_rt"

test: test-engines test-diag test-abi-contract test-ladder

.PHONY: test-ladder
test-ladder: mblaze
	$(CC) $(CFLAGS) $(SANFLAGS) $(TEST_TEMP_FLAG) tests/verify_stage0.c -o $(abspath $(OUT))_verify_stage0
	cd ../.. && $(abspath $(OUT))_verify_stage0 --ladder "$(abspath $(OUT))" tools/mblaze $(CC) "$(SANFLAGS)"
	rm -f $(abspath $(OUT))_verify_stage0

verify-chain:
	$(CC) $(CFLAGS) src/verify_chain.c -o /tmp/mblaze_verify_chain
	cd ../.. && /tmp/mblaze_verify_chain
	rm -f /tmp/mblaze_verify_chain

clean:
	rm -f $(OUT) "$(OUT)_test_diag" $(abspath $(OUT))_verify_stage0 /tmp/mblaze_verify_chain "$(OUT)_test_ts" "$(OUT)_test_ce" "$(OUT)_test_rt" /tmp/mblaze_test_ts /tmp/mblaze_test_ce /tmp/mblaze_test_rt /tmp/mblaze_test_diag /tmp/mblaze_error_census
	rm -f $(PARALLEL_OBJS)
	if test -d "$(PARALLEL_OBJ_DIR)"; then rmdir "$(PARALLEL_OBJ_DIR)"; fi

BOOTSTRAP_OUT ?= $(OUT)-bootstrap
STAGE0_OUT ?= $(OUT)-stage0
STAGE1_OUT ?= $(OUT)-stage1
STAGE1_TEST_OUT ?= $(OUT)-test-stage1-driver
STAGE1_CFLAGS := $(CFLAGS) $(SANFLAGS)

.PHONY: mblaze-stage0 bootstrap stage1-live test-stage1-driver

mblaze-stage0: $(SRCS)
	$(CC) $(CFLAGS) $(SRCS) -o "$(STAGE0_OUT)"

bootstrap:
	$(CC) $(STAGE1_CFLAGS) bootstrap.c -o "$(BOOTSTRAP_OUT)"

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
	for fixture in 64_exit_code 65_host; do \
	    prefix="$(abspath $(OUT))_$$fixture"; \
	    timeout 30 "$(abspath $(OUT))" "tools/mblaze/tests/$$fixture.rs" -o "$$prefix.c"; \
	    timeout 30 $(CC) $(CFLAGS) $(SANFLAGS) -I tools/mblaze/runtime "$$prefix.c" \
	        tools/mblaze/runtime/mblaze_std_shim.c -o "$$prefix"; \
	    expected=0; if test "$$fixture" = 64_exit_code; then expected=17; fi; \
	    actual=0; timeout 30 "$$prefix" || actual=$$?; \
	    test "$$actual" -eq "$$expected" || { echo "$$fixture exited $$actual, expected $$expected" >&2; exit 1; }; \
	    rm -f "$$prefix.c" "$$prefix"; \
	done

# Reproduce a subset of the Stage-1 driver plan without rebuilding Stage 0.
# Keep the workspace root fixed so dependency features match the full link.
STAGE1_UNITS ?= parser blaze_air main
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
	timeout 240 "$(abspath $(OUT))" --max-errors 20 "$$@" -o "$$prefix.c"; \
	timeout 900 $(CC) -std=c99 -O2 -Werror -Itools/mblaze/runtime -c "$$prefix.c" -o "$$prefix.o"; \
	printf 'PASS %s.o\n' "$$prefix"

# The main translation unit embeds its Rust dependencies. Use the two host
# shims for quick runtime probes, then verify the complete link separately.
STAGE1_MAIN_C ?= $(abspath $(OUT))_stage1_main.c
.PHONY: stage1-debug-link
stage1-debug-link:
	timeout 300 $(CC) -std=c99 -O0 -I runtime "$(STAGE1_MAIN_C)" \
		runtime/mblaze_std_shim.c runtime/mblaze_sys_bridge.c -o "$(abspath $(OUT))_stage1_debug"

STAGE1_SMOKE_DIR ?= /tmp/blaze-stage-out
STAGE1_BIN ?= $(STAGE1_SMOKE_DIR)/stage1-blaze-bootstrap

# The executable translation unit embeds only the Stage-1 dependency graph.
ifneq ($(filter stage1-blaze-bootstrap stage1-front-smoke gate-d,$(MAKECMDGOALS)),)
STAGE1_OBJ_DIR := $(abspath $(OUT)).stage1
STAGE1_OBJS := $(addprefix $(STAGE1_OBJ_DIR)/,main.o mblaze_std_shim.o mblaze_sys_bridge.o)
.DELETE_ON_ERROR:
.PHONY: stage1-blaze-bootstrap gate-d
stage1-blaze-bootstrap: $(STAGE1_BIN)

$(OUT): $(SRCS) $(wildcard src/*.h) Makefile
	mkdir -p "$(@D)"
	$(CC) $(CFLAGS) $(SRCS) -o "$@"

$(STAGE1_OBJ_DIR):
	mkdir -p "$@"

# Make remakes this include after building Stage-0, then rereads the graph.
STAGE1_GRAPH := $(STAGE1_OBJ_DIR)/graph.mk
include $(STAGE1_GRAPH)
STAGE1_MANIFESTS := $(addsuffix /Cargo.toml,$(STAGE1_CRATES))
# A removed dependency can disappear before the graph is refreshed.
$(STAGE1_MANIFESTS):
$(STAGE1_GRAPH): $(OUT) ../../Cargo.toml ../../Cargo.lock $(STAGE1_MANIFESTS) | $(STAGE1_OBJ_DIR)
	cd ../.. && "$(abspath $(OUT))" --workspace crates/blaze-bootstrap --print-graph > "$@.raw"
	awk 'BEGIN { printf "STAGE1_CRATES :=" } \
		{ if (NF != 3 || !sub(/^\(/, "", $$3) || !sub(/\/src\/lib\.rs\)$$/, "", $$3)) \
		    { print "Invalid Stage-1 graph row: " $$0 > "/dev/stderr"; exit 1 } \
		  printf " %s", $$3 } \
		END { print ""; if (NR != 50) { print "Expected 50 Stage-1 crates, got " NR > "/dev/stderr"; exit 1 } }' "$@.raw" > "$@.tmp"
	mv "$@.tmp" "$@"

# Include directories so removing or renaming a module invalidates the C.
STAGE1_ROOTS := $(wildcard $(addsuffix /src,$(STAGE1_CRATES)))
ifneq ($(STAGE1_ROOTS),)
STAGE1_INPUTS := $(shell fd --threads 2 --type f --type d . $(STAGE1_ROOTS) || echo FAILED)
ifneq ($(filter FAILED,$(STAGE1_INPUTS)),)
$(error Could not list Stage-1 source files with fd)
endif
endif
$(STAGE1_OBJ_DIR)/main.c: $(STAGE1_GRAPH) runtime/blaze_sys_c99.rs $(addsuffix /src,$(STAGE1_CRATES)) $(STAGE1_INPUTS) | $(STAGE1_OBJ_DIR)
	cd ../.. && "$(abspath $(OUT))" --workspace crates/blaze-bootstrap crates/blaze-bootstrap/src/main.rs -o "$@"

$(STAGE1_OBJ_DIR)/main.o: $(STAGE1_OBJ_DIR)/main.c $(wildcard runtime/*.h)
	$(CC) -std=c99 -O0 -I runtime -c "$<" -o "$@"

$(STAGE1_OBJ_DIR)/%.o: runtime/%.c $(wildcard runtime/*.h) Makefile | $(STAGE1_OBJ_DIR)
	$(CC) -std=c99 -O0 -I runtime -c "$<" -o "$@"

$(STAGE1_BIN): $(STAGE1_OBJS)
	mkdir -p "$(@D)"
	$(CC) $(STAGE1_OBJS) -o "$@"

stage1-front-smoke: stage1-blaze-bootstrap
gate-d: stage1-blaze-bootstrap
	cd ../.. && "$(abspath $(STAGE1_BIN))" build -p blaze-cli --bin blaze -o "$(abspath $(STAGE1_SMOKE_DIR))/stage2-blaze"
endif

STAGE1_CHECKS := test-stage1-hello test-stage1-front test-stage1-extern-static test-stage1-shim test-stage1-cli stage1-front-smoke
.PHONY: test-stage1-println $(STAGE1_CHECKS)
test-stage1-println: test-stage1-hello test-stage1-front

test-stage1-hello: pkg = hello_println
test-stage1-front stage1-front-smoke: pkg = front-smoke
test-stage1-extern-static: pkg = extern-static
test-stage1-shim: pkg = blaze-fact-shim
test-stage1-cli: pkg = blaze-cli

# Each probe builds and runs a fresh binary under its real basename. Only
# publish it after verification, even when a previous run left a valid file.
$(STAGE1_CHECKS):
	@set -eu; cd ../..; out="$(abspath $(STAGE1_SMOKE_DIR))"; \
	mkdir -p "$$out"; \
	work=$$(mktemp -d "$$out/$(pkg).XXXXXX"); \
	trap 'rm -r "$$work"' EXIT; \
	manifest=Cargo.toml; name=$(pkg); dest="$$out"; set --; \
	case $(pkg) in \
	    hello_println) \
	        if test -f "$$out/Cargo.toml"; then \
	            manifest="$$out/Cargo.toml"; \
	        else \
	            manifest="$$work/Cargo.toml"; \
	            printf '%s\n' 'fn main() {' '    println!("hello from blaze stage1: {}", 2 + 2);' '}' > "$$work/hello_println.rs"; \
	            printf '%s\n' '[workspace]' 'resolver = "3"' '' '[package]' 'name = "hello_println"' \
	                'version = "0.1.0"' 'edition = "2024"' '' '[[bin]]' 'name = "hello_println"' 'path = "hello_println.rs"' > "$$manifest"; \
	            printf '%s\n' 'version = 4' '' '[[package]]' 'name = "hello_println"' 'version = "0.1.0"' > "$$work/Cargo.lock"; \
	        fi ;; \
	    front-smoke) manifest=crates/blaze-bootstrap/tests/front/Cargo.toml ;; \
	    extern-static) manifest=crates/blaze-bootstrap/tests/extern-static/Cargo.toml ;; \
	    blaze-cli) name=blaze; dest="$$out/stage2"; set -- --bin blaze ;; \
	esac; \
	bin="$$work/$$name"; \
	$(if $(filter test-stage1-%,$@),timeout 900) "$(abspath $(STAGE1_BIN))" build --manifest-path "$$manifest" -p $(pkg) "$$@" --out-dir "$$out" -o "$$bin"; \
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
