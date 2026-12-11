# Strict ISO C99 Makefile for mblaze (Stage-0 Blaze -> C99 bootstrap compiler)
# Zero dependencies: builds cleanly with Clang, GCC, TinyCC, or CompCert.

CC ?= cc
CFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion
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
PARALLEL_OBJ_DIR := $(OUT).obj
PARALLEL_OBJS := $(patsubst src/%.c,$(PARALLEL_OBJ_DIR)/%.o,$(SRCS))

.PHONY: all mblaze mblaze-parallel force-parallel-object error-census test test-diag test-engines verify-chain clean

all: mblaze

mblaze: $(SRCS)
	$(CC) $(CFLAGS) $(SANFLAGS) $(SRCS) -o $(OUT)

mblaze-parallel: $(PARALLEL_OBJS)
	$(CC) $(CFLAGS) -Wsign-conversion $(SANFLAGS) $(PARALLEL_OBJS) -o $(OUT)

$(PARALLEL_OBJ_DIR):
	mkdir -p "$@"

# Recompile each translation unit so CC, CFLAGS and SANFLAGS can change between runs.
$(PARALLEL_OBJS): $(PARALLEL_OBJ_DIR)/%.o: src/%.c force-parallel-object | $(PARALLEL_OBJ_DIR)
	$(CC) $(CFLAGS) -Wsign-conversion $(SANFLAGS) -c "$<" -o "$@"

error-census: src/diag.c src/diag.h src/error_census.c
	$(CC) $(CFLAGS) $(SANFLAGS) src/diag.c src/error_census.c -o /tmp/mblaze_error_census

test-diag: mblaze
	$(CC) $(CFLAGS) $(SANFLAGS) src/diag.c tests/test_diag.c -o /tmp/mblaze_test_diag
	/tmp/mblaze_test_diag $(OUT)
	rm -f /tmp/mblaze_test_diag

test-engines:
	$(CC) $(CFLAGS) $(SANFLAGS) src/arena.c src/trait_solver.c tests/test_trait_solver.c -o /tmp/mblaze_test_ts && /tmp/mblaze_test_ts
	$(CC) $(CFLAGS) $(SANFLAGS) src/arena.c src/const_eval.c tests/test_const_eval.c -o /tmp/mblaze_test_ce && /tmp/mblaze_test_ce
	$(CC) $(CFLAGS) $(SANFLAGS) -I runtime tests/test_runtime_shims.c -o /tmp/mblaze_test_rt && /tmp/mblaze_test_rt
	rm -f /tmp/mblaze_test_ts /tmp/mblaze_test_ce /tmp/mblaze_test_rt

test: test-engines test-diag
	$(CC) $(CFLAGS) tests/verify_stage0.c -o /tmp/mblaze_verify_stage0
	cd ../.. && /tmp/mblaze_verify_stage0 --ladder $(OUT) tools/mblaze $(CC) "$(SANFLAGS)"
	rm -f /tmp/mblaze_verify_stage0

verify-chain:
	$(CC) $(CFLAGS) src/verify_chain.c -o /tmp/mblaze_verify_chain
	cd ../.. && /tmp/mblaze_verify_chain
	rm -f /tmp/mblaze_verify_chain

clean:
	rm -f $(OUT) /tmp/mblaze_verify_stage0 /tmp/mblaze_verify_chain /tmp/mblaze_test_ts /tmp/mblaze_test_ce /tmp/mblaze_test_rt /tmp/mblaze_test_diag /tmp/mblaze_error_census
	rm -f $(PARALLEL_OBJS)
	if test -d "$(PARALLEL_OBJ_DIR)"; then rmdir "$(PARALLEL_OBJ_DIR)"; fi

BOOTSTRAP_OUT ?= $(OUT)-bootstrap
STAGE0_OUT ?= $(OUT)-stage0
STAGE1_OUT ?= $(OUT)-stage1
STAGE1_TEST_OUT ?= $(OUT)-test-stage1-driver
STAGE1_CFLAGS := $(CFLAGS) -Wsign-conversion $(SANFLAGS)

.PHONY: mblaze-stage0 bootstrap stage1-live test-stage1-driver

mblaze-stage0: $(SRCS)
	$(CC) $(CFLAGS) $(SRCS) -o "$(STAGE0_OUT)"

bootstrap:
	$(CC) $(STAGE1_CFLAGS) bootstrap.c -o "$(BOOTSTRAP_OUT)"

stage1-live: mblaze-stage0 bootstrap
	cd ../.. && "$(abspath $(BOOTSTRAP_OUT))" --stage1-live --sanitize --cc "$(CC)" --mblaze-bin "$(abspath $(STAGE0_OUT))" --out-dir "$(abspath $(STAGE1_OUT))"

test-stage1-driver: mblaze-stage0
	$(CC) $(STAGE1_CFLAGS) tests/test_stage1_driver.c -o "$(STAGE1_TEST_OUT)"
	cd ../.. && "$(abspath $(STAGE1_TEST_OUT))" "$(abspath $(STAGE0_OUT))" "$(CC)"
