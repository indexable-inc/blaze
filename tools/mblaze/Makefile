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

.PHONY: all mblaze error-census test test-diag test-engines verify-chain clean

all: mblaze

mblaze: $(SRCS)
	$(CC) $(CFLAGS) $(SANFLAGS) $(SRCS) -o $(OUT)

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
