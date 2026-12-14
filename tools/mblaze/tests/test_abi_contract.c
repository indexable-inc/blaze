#define _POSIX_C_SOURCE 200809L
#include "mblaze_rt.h"

#include <errno.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

typedef struct { uint8_t tag; MbU128 val; } Unsigned;
typedef struct { uint8_t tag; MbI128 val; } Signed;
typedef struct {
    uint8_t head;
    uint16_t code;
    uint32_t count;
    Unsigned inner;
    MbU128 items[2];
    uint64_t tail;
    uint8_t end;
} Nested;

static unsigned checks;

#define CHECK(expr) do {                                                      \
    if (!(expr)) {                                                            \
        fprintf(stderr, "C ABI mismatch at line %d: %s\n", __LINE__, #expr);   \
        exit(EXIT_FAILURE);                                                   \
    }                                                                         \
    ++checks;                                                                 \
} while (0)

/* C99 has no alignof. The first byte forces padding up to T's alignment. */
#define LAYOUT(T, bytes, alignment) do {                                      \
    typedef struct { char first; T value; } Probe;                            \
    CHECK(sizeof(T) == (bytes));                                              \
    CHECK(offsetof(Probe, value) == (alignment));                             \
} while (0)

#define SLICE(T) do {                                                         \
    LAYOUT(T, 16u, 8u);                                                       \
    CHECK(offsetof(T, ptr) == 0u);                                            \
    CHECK(offsetof(T, len) == 8u);                                            \
} while (0)

static void check_runtime(void) {
    LAYOUT(MbU128, 16u, 8u);
    CHECK(offsetof(MbU128, lo) == 0u);
    CHECK(offsetof(MbU128, hi) == 8u);
    LAYOUT(MbI128, 16u, 8u);
    CHECK(offsetof(MbI128, lo) == 0u);
    CHECK(offsetof(MbI128, hi) == 8u);
    LAYOUT(Unsigned, 24u, 8u);
    CHECK(offsetof(Unsigned, val) == 8u);
    LAYOUT(Signed, 24u, 8u);
    CHECK(offsetof(Signed, val) == 8u);
    LAYOUT(Nested, 80u, 8u);
    CHECK(offsetof(Nested, code) == 2u);
    CHECK(offsetof(Nested, count) == 4u);
    CHECK(offsetof(Nested, inner) == 8u);
    CHECK(offsetof(Nested, items) == 32u);
    CHECK(offsetof(Nested, tail) == 64u);
    CHECK(offsetof(Nested, end) == 72u);
    SLICE(MbSlice);
    SLICE(MbSliceMut);
    SLICE(MbStr);
    SLICE(MbStrSlice);
    SLICE(MbSliceConst_u8); /* also *const [u8] */
    SLICE(MbSliceConst_u128);
}

static void run(char *const args[], FILE *panic_log, FILE *input) {
    int status;
    pid_t child = fork();
    if (child == 0) {
        if (input != NULL && dup2(fileno(input), STDIN_FILENO) < 0) { _exit(126); }
        if (panic_log != NULL && dup2(fileno(panic_log), STDERR_FILENO) < 0) { _exit(126); }
        execvp(args[0], args);
        perror(args[0]);
        _exit(127);
    }
    if (child < 0) {
        perror("fork");
        exit(EXIT_FAILURE);
    }
    while (waitpid(child, &status, 0) < 0) {
        if (errno == EINTR) { continue; }
        perror("waitpid");
        exit(EXIT_FAILURE);
    }
    if (panic_log != NULL) {
        char line[1024];
        rewind(panic_log);
        if (WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT &&
            fgets(line, sizeof(line), panic_log) != NULL &&
            strstr(line, "61_comptime_erased.rs:2: mblaze panic: reached erased "
                         "#[rustc_comptime] function 'erased_runtime_call'") != NULL) { return; }
        fprintf(stderr, "missing erased function diagnostic or SIGABRT (status %d)\n", status);
        exit(EXIT_FAILURE);
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "ABI contract failed running %s (wait status %d)\n", args[0], status);
        exit(EXIT_FAILURE);
    }
}

int main(int argc, char **argv) {
    char source[4096], binary[4096];
    if (argc != 3) {
        fprintf(stderr, "usage: %s /path/to/mblaze CC\n", argv[0]);
        return EXIT_FAILURE;
    }
    if (strlen(argv[1]) + sizeof("_contract.c") > sizeof(source)) {
        fprintf(stderr, "mblaze path too long\n");
        return EXIT_FAILURE;
    }
    (void)snprintf(source, sizeof(source), "%s_contract.c", argv[1]);
    (void)snprintf(binary, sizeof(binary), "%s_contract", argv[1]);
    check_runtime();
    static char *const cases[] = {
        "tests/60_abi_layout_contract.rs",
        "tests/62_partial_move.rs",
        "tests/63_trait_return_hint.rs",
        "tests/66_stage1_constants.rs",
        "tests/67_str_display.rs",
        "tests/68_imported_const_pattern.rs",
        "tests/69_explicit_rhs_equality.rs",
        "tests/70_write_args.rs",
        "tests/71_bit_counts.rs",
        "tests/72_option_move.rs",
        "tests/73_slice_marker.rs",
        "tests/74_repr_align.rs",
        "tests/75_tuple_order.rs",
        "tests/76_slice_contains.rs",
        "tests/77_capture_storage.rs",
        "tests/78_tuple_borrow.rs",
        "tests/79_empty_array_param.rs",
        "tests/80_windows_asm_identifier.rs",
        "tests/81_marker_enum_layout.rs",
        "tests/82_overaligned_arguments.rs",
        "tests/83_signed_try_from.rs",
        "tests/61_comptime_erased.rs"
    };
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        FILE *log = NULL;
        run((char *[]){argv[1], cases[i], "-o", source, NULL}, NULL, NULL);
        if (strstr(cases[i], "comptime_erased") != NULL) {
            /* Fail before executing a regression to the old infinite loop. */
            char line[1024];
            bool found = false;
            FILE *input = fopen(source, "r");
            if (input == NULL) { perror(source); return EXIT_FAILURE; }
            while (fgets(line, sizeof(line), input) != NULL) {
                if (strstr(line, "mb_panic_cstr(\"reached erased #[rustc_comptime] function 'erased_runtime_call'")) {
                    found = true;
                }
            }
            if (fclose(input) != 0 || !found) {
                fprintf(stderr, "missing erased function trap in %s\n", source);
                return EXIT_FAILURE;
            }
            log = tmpfile();
            if (log == NULL) { perror("tmpfile"); return EXIT_FAILURE; }
        }
        run((char *[]){argv[2], "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                       "-Wpedantic", "-Wconversion", "-Wsign-conversion",
                       "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                       "-I", "runtime", source, "-o", binary, NULL}, NULL, NULL);
        if (log == NULL) {
            run((char *[]){binary, NULL}, NULL, NULL);
        } else {
            /* Exercise both paths in the same generated executable. */
            for (int mode = 0; mode <= 1; ++mode) {
                FILE *input = tmpfile();
                if (input == NULL || fputc(mode, input) == EOF || fseek(input, 0, SEEK_SET) != 0) {
                    perror("comptime test input");
                    return EXIT_FAILURE;
                }
                run((char *[]){binary, NULL}, mode == 1 ? log : NULL, input);
                if (fclose(input) != 0) { perror("comptime test input"); return EXIT_FAILURE; }
            }
        }
        if (log != NULL && fclose(log) != 0) { perror("panic log"); return EXIT_FAILURE; }
        if (remove(source) != 0 || remove(binary) != 0) {
            perror("ABI contract cleanup");
            return EXIT_FAILURE;
        }
        printf("PASS [%s]\n", cases[i]);
    }
    printf("ABI contract passed (%u C layout checks and %zu generated programs)\n",
           checks, sizeof(cases) / sizeof(cases[0]));
    return 0;
}
