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
        "tests/01_hello.bz",
        "hello from mblaze!\nanswer = 42, ok = true\n"
    },
    {
        "02_fib_loop",
        "tests/02_fib_loop.bz",
        "fib(10) = 55\nfib(20) = 6765\nsum(10) = 55\n"
    },
    {
        "03_enum_match",
        "tests/03_enum_match.bz",
        "empty = 0\ncircle = 48\nrect = 35\ncls = zero, one, many\n"
    },
    {
        "04_struct_methods",
        "tests/04_struct_methods.bz",
        "ticks = 16, final = 28, sum = 20\n"
    },
    {
        "05_using_alloc",
        "tests/05_using_alloc.bz",
        "s5 = 55, s6 = 91, used = 88\n"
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
    char bin_path[256];
    char out_path[256];
    char actual[4096];
    size_t actual_len = 0u;
    size_t exp_len = strlen(tc->expected_stdout);
    int n;

    n = snprintf(c_path, sizeof(c_path), "/tmp/mblaze_stage0_%lu.c", (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_path)) { return false; }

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

    /* 2. Transpile Stage-0 Blaze -> ISO C99 */
    n = snprintf(cmd, sizeof(cmd), "%s %s/%s -o %s", mblaze_bin, mblaze_dir, tc->rel_path, c_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze transpile failed\n", tc->name);
        return false;
    }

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

    (void)printf("PASS [%s]\n", tc->name);
    return true;
}

int main(int argc, char **argv) {
    const char *mblaze_bin = (argc > 1) ? argv[1] : "/tmp/mblaze";
    const char *mblaze_dir = (argc > 2) ? argv[2] : "tools/mblaze";
    const char *cc_bin = (argc > 3) ? argv[3] : "cc";
    const char *extra_cflags = (argc > 4) ? argv[4] : "";
    size_t count = sizeof(CASES) / sizeof(CASES[0]);
    size_t i;
    size_t passed = 0u;

    for (i = 0u; i < count; i += 1u) {
        if (run_case(mblaze_bin, mblaze_dir, cc_bin, extra_cflags, i, &CASES[i])) {
            passed += 1u;
        }
    }

    (void)printf("Stage-0 mblaze verification: %lu/%lu passed\n",
                 (unsigned long)passed, (unsigned long)count);
    return (passed == count) ? 0 : 1;
}
