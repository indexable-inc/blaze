#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Stage0Case {
    const char *name;
    const char *rel_path;
    const char *expected_stdout;
} Stage0Case;

static const Stage0Case CASES[] = {
    {
        "01_hello",
        "tests/01_hello.rs",
        "hello from mblaze!\nanswer = 42, ok = true\n"
    },
    {
        "02_fib_loop",
        "tests/02_fib_loop.rs",
        "fib(10) = 55\nfib(20) = 6765\nsum(10) = 55\n"
    },
    {
        "03_enum_match",
        "tests/03_enum_match.rs",
        "empty = 0\ncircle = 48\nrect = 35\ncls = zero, one, many\n"
    },
    {
        "04_struct_methods",
        "tests/04_struct_methods.rs",
        "ticks = 16, final = 28, sum = 20\n"
    },
    {
        "05_using_alloc",
        "tests/05_using_alloc.rs",
        "s5 = 55, s6 = 91, used = 88\n"
    },
    {
        "06_modules_use",
        "tests/06_modules_use.rs",
        "add = 12, pair = 30, area = 36, root = 112\n"
    },
    {
        "07_generics_option_result",
        "tests/07_generics_option_result.rs",
        "swap = (7, 42), res = (5, -1), opt = (9, 0)\n"
    },
    {
        "08_traits_dispatch",
        "tests/08_traits_dispatch.rs",
        "c = 36, s = 76, n = 21, w = 48\n"
    },
    {
        "09_closures_for",
        "tests/09_closures_for.rs",
        "cl = (25, 2, 26), rng = (10, 12), seq = (100, 15, 15)\n"
    },
    {
        "10_tuples_ptrs_qmark",
        "tests/10_tuples_ptrs_qmark.rs",
        "tup = 140, ptr = (66, true, 1), q = (12, -1, 12, -99)\n"
    }
};

static bool read_file_bytes(const char *path, char *buf, size_t cap, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    size_t n;
    if (f == NULL) {
        return false;
    }
    n = fread(buf, 1u, cap - 1u, f);
    if (ferror(f) != 0) {
        (void)fclose(f);
        return false;
    }
    (void)fclose(f);
    buf[n] = '\0';
    *out_len = n;
    return true;
}

static bool files_equal(const char *path_a, const char *path_b) {
    FILE *fa = fopen(path_a, "rb");
    FILE *fb = fopen(path_b, "rb");
    uint8_t ba[4096];
    uint8_t bb[4096];
    bool eq = true;

    if (fa == NULL || fb == NULL) {
        if (fa != NULL) { (void)fclose(fa); }
        if (fb != NULL) { (void)fclose(fb); }
        return false;
    }

    for (;;) {
        size_t na = fread(ba, 1u, sizeof(ba), fa);
        size_t nb = fread(bb, 1u, sizeof(bb), fb);
        if (na != nb) {
            eq = false;
            break;
        }
        if (na == 0u) {
            break;
        }
        if (memcmp(ba, bb, na) != 0) {
            eq = false;
            break;
        }
    }

    (void)fclose(fa);
    (void)fclose(fb);
    return eq;
}

static bool run_cmd(const char *cmd) {
    int rc = system(cmd);
    return rc == 0;
}

static bool run_case(
    const char *mblaze_bin,
    const char *mblaze_dir,
    const char *cc_bin,
    const char *extra_cflags,
    size_t idx,
    const Stage0Case *tc
) {
    char cmd[1024];
    char c_path[256];
    char c_path_b[256];
    char bin_path[256];
    char out_path[256];
    char actual[4096];
    size_t actual_len = 0u;
    size_t exp_len = strlen(tc->expected_stdout);
    int n;

    n = snprintf(c_path, sizeof(c_path), "/tmp/mblaze_stage0_%lu.c", (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_path)) { return false; }

    n = snprintf(c_path_b, sizeof(c_path_b), "/tmp/mblaze_stage0_%lu_b.c", (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_path_b)) { return false; }

    n = snprintf(bin_path, sizeof(bin_path), "/tmp/mblaze_stage0_%lu.bin", (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(bin_path)) { return false; }

    n = snprintf(out_path, sizeof(out_path), "/tmp/mblaze_stage0_%lu.out", (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(out_path)) { return false; }

    /* 1. Verify --check mode */
    n = snprintf(cmd, sizeof(cmd), "%s --check %s/%s", mblaze_bin, mblaze_dir, tc->rel_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze --check failed\n", tc->name);
        return false;
    }

    /* 2. Transpile twice & verify byte-for-byte determinism (DDC precondition) */
    n = snprintf(cmd, sizeof(cmd), "%s %s/%s -o %s", mblaze_bin, mblaze_dir, tc->rel_path, c_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze transpile run 1 failed\n", tc->name);
        return false;
    }
    n = snprintf(cmd, sizeof(cmd), "%s %s/%s -o %s", mblaze_bin, mblaze_dir, tc->rel_path, c_path_b);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze transpile run 2 failed\n", tc->name);
        (void)remove(c_path);
        return false;
    }
    if (!files_equal(c_path, c_path_b)) {
        (void)fprintf(stderr, "FAIL [%s]: non-deterministic C99 output across repeated runs\n", tc->name);
        (void)remove(c_path);
        (void)remove(c_path_b);
        return false;
    }
    (void)remove(c_path_b);

    /* 3. Compile emitted C99 with strict ISO C99 warnings as errors */
    n = snprintf(
        cmd,
        sizeof(cmd),
        "%s -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion %s -I%s/runtime %s -o %s",
        cc_bin,
        extra_cflags,
        mblaze_dir,
        c_path,
        bin_path
    );
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: C99 compilation failed\n", tc->name);
        (void)remove(c_path);
        return false;
    }

    /* 4. Execute and capture stdout */
    n = snprintf(cmd, sizeof(cmd), "%s > %s", bin_path, out_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: execution failed\n", tc->name);
        (void)remove(c_path);
        (void)remove(bin_path);
        (void)remove(out_path);
        return false;
    }

    /* 5. Compare stdout byte-for-byte */
    if (!read_file_bytes(out_path, actual, sizeof(actual), &actual_len)) {
        (void)fprintf(stderr, "FAIL [%s]: unable to read captured stdout\n", tc->name);
        (void)remove(c_path);
        (void)remove(bin_path);
        (void)remove(out_path);
        return false;
    }

    (void)remove(c_path);
    (void)remove(bin_path);
    (void)remove(out_path);

    if (actual_len != exp_len || (exp_len > 0u && memcmp(actual, tc->expected_stdout, exp_len) != 0)) {
        (void)fprintf(stderr, "FAIL [%s]: stdout mismatch\nexpected:\n%sactual:\n%s",
                      tc->name, tc->expected_stdout, actual);
        return false;
    }

    (void)printf("PASS [%s] (deterministic C99)\n", tc->name);
    return true;
}

static void print_ladder_summary(size_t passed, size_t total) {
    (void)printf("\n--- mblaze 2-Stage Bootstrap Ladder ---\n");
    (void)printf("  Rung 0  mblaze Stage-0 + M2 (%lu/%lu tests, DDC-deterministic): %s\n",
                 (unsigned long)passed, (unsigned long)total,
                 (passed == total) ? "VERIFIED" : "FAILED");
    (void)printf("  Rung 1  blaze-own + blaze-mem (leaf crates)      : NEXT (see tools/mblaze/LADDER.md)\n");
    (void)printf("  Rung 2  blaze-format                             : PLANNED\n");
    (void)printf("  Rung 3  parser + blaze-zir                       : PLANNED\n");
    (void)printf("  Rung 4  blaze-ty                                 : PLANNED\n");
    (void)printf("  Rung 5  blaze-air + blaze-emit                   : PLANNED\n");
    (void)printf("  Rung 6  blaze-cas + lean blaze-cli (blaze-min)   : PLANNED (freeze mblaze here)\n");
    (void)printf("  Rung 7  Stage-2 == Stage-3 DDC + verify_chain    : PLANNED\n");
}

int main(int argc, char **argv) {
    const char *mblaze_bin = "/tmp/mblaze";
    const char *mblaze_dir = "tools/mblaze";
    const char *cc_bin = "cc";
    const char *extra_cflags = "";
    bool show_ladder = false;
    int pos_idx = 0;
    int ai;
    size_t count = sizeof(CASES) / sizeof(CASES[0]);
    size_t i;
    size_t passed = 0u;

    for (ai = 1; ai < argc; ai += 1) {
        if (strcmp(argv[ai], "--ladder") == 0) {
            show_ladder = true;
            continue;
        }
        if (pos_idx == 0) { mblaze_bin = argv[ai]; }
        else if (pos_idx == 1) { mblaze_dir = argv[ai]; }
        else if (pos_idx == 2) { cc_bin = argv[ai]; }
        else if (pos_idx == 3) { extra_cflags = argv[ai]; }
        pos_idx += 1;
    }

    for (i = 0u; i < count; i += 1u) {
        if (run_case(mblaze_bin, mblaze_dir, cc_bin, extra_cflags, i, &CASES[i])) {
            passed += 1u;
        }
    }

    (void)printf("Stage-0 mblaze verification: %lu/%lu passed\n",
                 (unsigned long)passed, (unsigned long)count);
    if (show_ladder) {
        print_ladder_summary(passed, count);
    }
    return (passed == count) ? 0 : 1;
}
