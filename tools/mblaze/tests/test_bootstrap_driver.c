/*
 * test_bootstrap_driver.c — End-to-end strict ISO C99 + ASan/UBSan test for
 * `tools/mblaze/bootstrap.c` parallel multi-crate driver & `BZHC01` attestation.
 *
 * Build & run from repo root:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *      -fsanitize=address,undefined -fno-sanitize-recover=all \
 *      -Itools/mblaze/src tools/mblaze/src/hop_chain.c \
 *      tools/mblaze/tests/test_bootstrap_driver.c -o /tmp/test_bootstrap_driver
 *   /tmp/test_bootstrap_driver [mblaze_bin]
 */

#ifndef _WIN32
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#include "hop_chain.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_checks = UINT64_C(0);

static void fail_check(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "BOOTSTRAP-TEST FAIL at %s:%d: %s\n", file, line, expr);
    abort();
}

#define CHECK(cond)                                             \
    do {                                                        \
        g_checks += UINT64_C(1);                                \
        if (!(cond)) {                                          \
            fail_check(#cond, __FILE__, __LINE__);              \
        }                                                       \
    } while (0)

static bool read_file_exact(const char *path, uint8_t *buf, size_t cap, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    size_t n;
    if (f == NULL) {
        return false;
    }
    n = fread(buf, 1u, cap, f);
    if (ferror(f) != 0) {
        (void)fclose(f);
        return false;
    }
    (void)fclose(f);
    *out_len = n;
    return true;
}

static bool run_cmd(const char *cmd) {
    return system(cmd) == 0;
}

int main(int argc, char **argv) {
    const char *mblaze_bin = (argc >= 2 && argv[1][0] != '\0') ? argv[1] : NULL;
    char cmd[2048];
    uint8_t wire[1024];
    uint8_t tampered[1024];
    size_t wire_len = 0u;
    MbBootstrapHop parsed[4];
    uint8_t sig_counts[4];
    size_t parsed_count = 0u;
    uint8_t tip_dig[MB_HOP_HASH_LEN];
    uint32_t failed_hop = 99u;
    int n;

    CHECK(mb_blake3_self_test());

    /* 1. Compile tools/mblaze/bootstrap.c standalone under strict C99 + ASan/UBSan */
    CHECK(run_cmd(
        "cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion "
        "-fsanitize=address,undefined -fno-sanitize-recover=all -no-pie "
        "tools/mblaze/bootstrap.c -o /tmp/mblaze_test_bs_driver"
    ));

    /* 2. Verify --help exits 0 cleanly */
    CHECK(run_cmd("/tmp/mblaze_test_bs_driver --help >/dev/null"));

    /* 3. Verify --smoke (--subset-29) parallel 29-crate build + live run + BZHC01 emission */
    CHECK(run_cmd("rm -rf /tmp/mblaze_test_bs_out"));
    if (mblaze_bin != NULL) {
        n = snprintf(
            cmd,
            sizeof(cmd),
            "UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 "
            "/tmp/mblaze_test_bs_driver --smoke --sanitize --mblaze-bin %s "
            "--out-dir /tmp/mblaze_test_bs_out",
            mblaze_bin
        );
    } else {
        n = snprintf(
            cmd,
            sizeof(cmd),
            "UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 "
            "/tmp/mblaze_test_bs_driver --smoke --sanitize "
            "--out-dir /tmp/mblaze_test_bs_out"
        );
    }
    CHECK(n > 0 && (size_t)n < sizeof(cmd));
    CHECK(run_cmd(cmd));

    /* 4. Independently parse & verify the emitted BZHC01 BootstrapHop receipt */
    CHECK(read_file_exact(
        "/tmp/mblaze_test_bs_out/subset29/bootstrap_chain.bzhc01",
        wire,
        sizeof(wire),
        &wire_len
    ));
    CHECK(wire_len == MB_HOP_HEADER_LEN + MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN);
    CHECK(memcmp(wire, "BZHC01", 6u) == 0);
    CHECK(mb_parse_hop_chain(wire, wire_len, parsed, sig_counts, 4u, &parsed_count) == MB_HOP_OK);
    CHECK(parsed_count == 1u);
    CHECK(sig_counts[0] == 0u);
    CHECK(parsed[0].hop_index == 0u);
    CHECK(memcmp(parsed[0].version_tag, "mblaze-subset29-smoke", 21u) == 0);
    CHECK(mb_verify_hop_chain_wire(
        wire, wire_len, parsed[0].compiler_hash, tip_dig, &failed_hop
    ) == MB_HOP_OK);

    /* 5. Adversarial tamper test: flipping 1 bit in genesis prev_hop_hash MUST fail closed */
    memcpy(tampered, wire, wire_len);
    tampered[MB_HOP_HEADER_LEN + 8u] ^= 0x01u;
    CHECK(mb_verify_hop_chain_wire(
        tampered, wire_len, parsed[0].compiler_hash, tip_dig, &failed_hop
    ) == MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH);

    /* 6. Adversarial tamper test: wrong genesis compiler_hash MUST fail closed */
    {
        uint8_t wrong_genesis[MB_HOP_HASH_LEN];
        memcpy(wrong_genesis, parsed[0].compiler_hash, MB_HOP_HASH_LEN);
        wrong_genesis[0] ^= 0xffu;
        CHECK(mb_verify_hop_chain_wire(
            wire, wire_len, wrong_genesis, tip_dig, &failed_hop
        ) == MB_HOP_ERR_GENESIS_COMPILER_MISMATCH);
    }

    CHECK(run_cmd("rm -rf /tmp/mblaze_test_bs_out /tmp/mblaze_test_bs_driver"));

    (void)printf(
        "PASS [test_bootstrap_driver]: standalone strict-C99 bootstrap.c + parallel 29-crate "
        "--smoke + BZHC01 attestation & tamper rejection (%lu checks, 0 ASan/UBSan errors)\n",
        (unsigned long)g_checks
    );
    return 0;
}
