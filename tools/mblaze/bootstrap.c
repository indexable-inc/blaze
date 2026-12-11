/*
 * tools/mblaze/bootstrap.c — Universal Zero-Dependency ISO C99 Bootstrap Driver
 *
 * Compiles cleanly with any ISO C99 compiler on Linux, macOS, BSD, and Windows:
 *   cc -std=c99 -O2 tools/mblaze/bootstrap.c -o target/bootstrap/driver
 *
 * Pipeline:
 *   Stage 0 : C99 compiler -> tools/mblaze -> target/bootstrap/stage0/mblaze
 *   [DDC]   : Optional Diverse Double-Compiling proof (cc1 -O0 vs cc2 -O2)
 *   Stage 1 : mblaze -> crates/blaze-bootstrap -> target/bootstrap/stage1/blaze-bootstrap
 *   Stage 2 : stage1/blaze-bootstrap -> blaze-cli -> target/bootstrap/stage2/blaze
 *   Stage 3 : stage2/blaze -> blaze-cli -> target/bootstrap/stage3/blaze
 *             Fixpoint proof: built-in FIPS 180-4 sha256(stage2) == sha256(stage3)
 */

#ifndef _WIN32
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#  ifdef __APPLE__
#    ifndef _DARWIN_C_SOURCE
#      define _DARWIN_C_SOURCE
#    endif
#  endif
#endif

#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#  define WIN32_LEAN_AND_MEAN
#  include <direct.h>
#  include <windows.h>
#else
#  include <fcntl.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <sys/wait.h>
#  include <time.h>
#  include <unistd.h>
#endif

#include "src/hop_chain.h"
#ifndef MBLAZE_BOOTSTRAP_EXTERNAL_HOP_CHAIN
#  include "src/hop_chain.c"
#endif

#define BOOTSTRAP_PATH_CAP 1024u
#define BOOTSTRAP_MAX_ARGV 512u
#define BOOTSTRAP_MAX_CRATES 256u
#define BOOTSTRAP_MAX_EXTRA_FLAGS 16u
#define BOOTSTRAP_WIN32_CMDLINE_CAP 65536u

/* =========================================================================
 * Built-in FIPS 180-4 SHA-256 (pure ISO C99, zero external dependencies)
 * ========================================================================= */

typedef struct Sha256Ctx {
    uint32_t state[8];
    uint64_t bit_len;
    uint8_t buf[64];
    size_t buf_len;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t sha256_rotr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    size_t i;

    for (i = 0u; i < 16u; i += 1u) {
        w[i] = ((uint32_t)block[i * 4u] << 24u) |
               ((uint32_t)block[i * 4u + 1u] << 16u) |
               ((uint32_t)block[i * 4u + 2u] << 8u) |
               ((uint32_t)block[i * 4u + 3u]);
    }
    for (i = 16u; i < 64u; i += 1u) {
        uint32_t s0 = sha256_rotr(w[i - 15u], 7u) ^ sha256_rotr(w[i - 15u], 18u) ^ (w[i - 15u] >> 3u);
        uint32_t s1 = sha256_rotr(w[i - 2u], 17u) ^ sha256_rotr(w[i - 2u], 19u) ^ (w[i - 2u] >> 10u);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }

    a = ctx->state[0];
    b = ctx->state[1];
    c = ctx->state[2];
    d = ctx->state[3];
    e = ctx->state[4];
    f = ctx->state[5];
    g = ctx->state[6];
    h = ctx->state[7];

    for (i = 0u; i < 64u; i += 1u) {
        uint32_t s1 = sha256_rotr(e, 6u) ^ sha256_rotr(e, 11u) ^ sha256_rotr(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = sha256_rotr(a, 2u) ^ sha256_rotr(a, 13u) ^ sha256_rotr(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
    ctx->bit_len = 0ULL;
    ctx->buf_len = 0u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    size_t i = 0u;
    ctx->bit_len += (uint64_t)len * 8ULL;

    if (ctx->buf_len > 0u) {
        while (i < len && ctx->buf_len < 64u) {
            ctx->buf[ctx->buf_len] = data[i];
            ctx->buf_len += 1u;
            i += 1u;
        }
        if (ctx->buf_len == 64u) {
            sha256_compress(ctx, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (i + 64u <= len) {
        sha256_compress(ctx, data + i);
        i += 64u;
    }
    while (i < len) {
        ctx->buf[ctx->buf_len] = data[i];
        ctx->buf_len += 1u;
        i += 1u;
    }
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t bl = ctx->bit_len;
    size_t i;

    ctx->buf[ctx->buf_len] = 0x80u;
    ctx->buf_len += 1u;
    if (ctx->buf_len > 56u) {
        while (ctx->buf_len < 64u) {
            ctx->buf[ctx->buf_len] = 0u;
            ctx->buf_len += 1u;
        }
        sha256_compress(ctx, ctx->buf);
        ctx->buf_len = 0u;
    }
    while (ctx->buf_len < 56u) {
        ctx->buf[ctx->buf_len] = 0u;
        ctx->buf_len += 1u;
    }
    for (i = 0u; i < 8u; i += 1u) {
        ctx->buf[56u + i] = (uint8_t)((bl >> ((7u - i) * 8u)) & 0xFFu);
    }
    sha256_compress(ctx, ctx->buf);

    for (i = 0u; i < 8u; i += 1u) {
        out[i * 4u]      = (uint8_t)((ctx->state[i] >> 24u) & 0xFFu);
        out[i * 4u + 1u] = (uint8_t)((ctx->state[i] >> 16u) & 0xFFu);
        out[i * 4u + 2u] = (uint8_t)((ctx->state[i] >> 8u) & 0xFFu);
        out[i * 4u + 3u] = (uint8_t)(ctx->state[i] & 0xFFu);
    }
}

static void sha256_to_hex(const uint8_t digest[32], char hex_out[65]) {
    static const char HEX[] = "0123456789abcdef";
    size_t i;
    for (i = 0u; i < 32u; i += 1u) {
        hex_out[i * 2u]      = HEX[(digest[i] >> 4u) & 0x0Fu];
        hex_out[i * 2u + 1u] = HEX[digest[i] & 0x0Fu];
    }
    hex_out[64] = '\0';
}

static bool sha256_file(const char *path, uint8_t digest_out[32], char hex_out[65]) {
    FILE *f = fopen(path, "rb");
    Sha256Ctx ctx;
    uint8_t buf[16384];

    if (f == NULL) {
        (void)fprintf(stderr, "error[sha256]: cannot open '%s': %s\n", path, strerror(errno));
        return false;
    }
    sha256_init(&ctx);
    for (;;) {
        size_t n = fread(buf, 1u, sizeof(buf), f);
        if (n > 0u) {
            sha256_update(&ctx, buf, n);
        }
        if (n < sizeof(buf)) {
            if (ferror(f) != 0) {
                (void)fprintf(stderr, "error[sha256]: read failed on '%s'\n", path);
                (void)fclose(f);
                return false;
            }
            break;
        }
    }
    (void)fclose(f);
    sha256_final(&ctx, digest_out);
    if (hex_out != NULL) {
        sha256_to_hex(digest_out, hex_out);
    }
    return true;
}

static bool sha256_self_test(bool verbose) {
    static const struct {
        const char *label;
        const char *input;
        const char *expected_hex;
    } VECTORS[3] = {
        {
            "empty",
            "",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        {
            "abc",
            "abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        },
        {
            "448-bit-two-block",
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        }
    };
    size_t i;

    for (i = 0u; i < 3u; i += 1u) {
        Sha256Ctx ctx;
        uint8_t dig[32];
        char hex[65];
        size_t in_len = strlen(VECTORS[i].input);

        sha256_init(&ctx);
        sha256_update(&ctx, (const uint8_t *)VECTORS[i].input, in_len);
        sha256_final(&ctx, dig);
        sha256_to_hex(dig, hex);

        if (strcmp(hex, VECTORS[i].expected_hex) != 0) {
            (void)fprintf(stderr,
                          "FATAL[sha256]: NIST vector '%s' mismatch\n  expected: %s\n  actual  : %s\n",
                          VECTORS[i].label, VECTORS[i].expected_hex, hex);
            return false;
        }
        if (verbose) {
            (void)printf("  PASS [sha256:%s] %s\n", VECTORS[i].label, hex);
        }
    }

    /* Verify byte-by-byte streaming update on the 2-block NIST vector */
    {
        Sha256Ctx ctx;
        uint8_t dig[32];
        char hex[65];
        const char *msg = VECTORS[2].input;
        size_t len = strlen(msg);

        sha256_init(&ctx);
        for (i = 0u; i < len; i += 1u) {
            sha256_update(&ctx, (const uint8_t *)(msg + i), 1u);
        }
        sha256_final(&ctx, dig);
        sha256_to_hex(dig, hex);

        if (strcmp(hex, VECTORS[2].expected_hex) != 0) {
            (void)fprintf(stderr,
                          "FATAL[sha256]: streaming vector mismatch\n  expected: %s\n  actual  : %s\n",
                          VECTORS[2].expected_hex, hex);
            return false;
        }
        if (verbose) {
            (void)printf("  PASS [sha256:streaming-1B] %s\n", hex);
        }
    }

    /* Verify NIST 1,000,000 x 'a' multi-block streaming vector */
    {
        static const char EXPECTED_MILLION_A[] =
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";
        uint8_t chunk[1000];
        Sha256Ctx ctx;
        uint8_t dig[32];
        char hex[65];

        memset(chunk, 'a', sizeof(chunk));
        sha256_init(&ctx);
        for (i = 0u; i < 1000u; i += 1u) {
            sha256_update(&ctx, chunk, sizeof(chunk));
        }
        sha256_final(&ctx, dig);
        sha256_to_hex(dig, hex);

        if (strcmp(hex, EXPECTED_MILLION_A) != 0) {
            (void)fprintf(stderr,
                          "FATAL[sha256]: NIST 1M-'a' vector mismatch\n  expected: %s\n  actual  : %s\n",
                          EXPECTED_MILLION_A, hex);
            return false;
        }
        if (verbose) {
            (void)printf("  PASS [sha256:1M-a] %s\n", hex);
        }
    }

    return true;
}

/* =========================================================================
 * Minimal OS Seam (POSIX fork/execvp/waitpid/mkdir vs Win32 CreateProcessA)
 * ========================================================================= */

static bool path_join2(char *out, size_t cap, const char *a, const char *b) {
    int n = snprintf(out, cap, "%s/%s", a, b);
    return n >= 0 && (size_t)n < cap;
}

static bool path_join3(char *out, size_t cap, const char *a, const char *b, const char *c) {
    int n = snprintf(out, cap, "%s/%s/%s", a, b, c);
    return n >= 0 && (size_t)n < cap;
}

static bool path_join2_exe(char *out, size_t cap, const char *a, const char *b) {
#ifdef _WIN32
    int n = snprintf(out, cap, "%s/%s.exe", a, b);
#else
    int n = snprintf(out, cap, "%s/%s", a, b);
#endif
    return n >= 0 && (size_t)n < cap;
}

static bool os_is_file(const char *path) {
#ifdef _WIN32
    DWORD attrs = GetFileAttributesA(path);
    return attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0u;
#else
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
#endif
}

static bool os_is_dir(const char *path) {
#ifdef _WIN32
    DWORD attrs = GetFileAttributesA(path);
    return attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_DIRECTORY) != 0u;
#else
    struct stat st;
    return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
#endif
}

static bool os_mkdir_one(const char *path) {
    if (path[0] == '\0' || os_is_dir(path)) {
        return true;
    }
#ifdef _WIN32
    if (_mkdir(path) == 0 || errno == EEXIST) {
        return os_is_dir(path);
    }
    return false;
#else
    if (mkdir(path, 0755) == 0 || errno == EEXIST) {
        return os_is_dir(path);
    }
    return false;
#endif
}

static bool os_mkdir_p(const char *path) {
    char tmp[BOOTSTRAP_PATH_CAP];
    size_t len = strlen(path);
    size_t i;

    if (len == 0u || len >= sizeof(tmp)) {
        (void)fprintf(stderr, "error[fs]: invalid directory path '%s'\n", path);
        return false;
    }
    memcpy(tmp, path, len + 1u);

    for (i = 1u; i < len; i += 1u) {
        if (tmp[i] == '/' || tmp[i] == '\\') {
            char saved = tmp[i];
#ifdef _WIN32
            if (i == 2u && tmp[1] == ':') {
                continue;
            }
#endif
            tmp[i] = '\0';
            if (!os_mkdir_one(tmp)) {
                (void)fprintf(stderr, "error[fs]: failed creating directory '%s': %s\n",
                              tmp, strerror(errno));
                return false;
            }
            tmp[i] = saved;
        }
    }
    if (!os_mkdir_one(tmp)) {
        (void)fprintf(stderr, "error[fs]: failed creating directory '%s': %s\n",
                      tmp, strerror(errno));
        return false;
    }
    return true;
}

static void os_remove_if_exists(const char *path) {
    if (path != NULL && path[0] != '\0') {
        (void)remove(path);
    }
}

static uint64_t os_mono_ms(void) {
#ifdef _WIN32
    return (uint64_t)GetTickCount64();
#elif defined(CLOCK_MONOTONIC)
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
        return (uint64_t)ts.tv_sec * UINT64_C(1000) +
               (uint64_t)ts.tv_nsec / UINT64_C(1000000);
    }
    return UINT64_C(0);
#else
    return UINT64_C(0);
#endif
}

static unsigned int os_default_jobs(void) {
#ifdef _WIN32
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    if (info.dwNumberOfProcessors == 0u) {
        return 1u;
    }
    if (info.dwNumberOfProcessors > 256u) {
        return 256u;
    }
    return (unsigned int)info.dwNumberOfProcessors;
#elif defined(_SC_NPROCESSORS_ONLN)
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n <= 0L) {
        return 1u;
    }
    if (n > 256L) {
        return 256u;
    }
    return (unsigned int)n;
#else
    return 1u;
#endif
}

static bool file_contains_substr(const char *path, const char *needle) {
    FILE *f = fopen(path, "rb");
    long sz;
    size_t len;
    char *buf;
    size_t nread;
    bool found;

    if (f == NULL) {
        return false;
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        return false;
    }
    sz = ftell(f);
    if (sz < 0L || fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        return false;
    }
    len = (size_t)sz;
    if (len > (size_t)64u * 1024u * 1024u) {
        (void)fclose(f);
        return false;
    }
    buf = (char *)malloc(len + 1u);
    if (buf == NULL) {
        (void)fclose(f);
        return false;
    }
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    (void)fclose(f);
    buf[nread] = '\0';
    found = (strstr(buf, needle) != NULL);
    free(buf);
    return found;
}

#ifdef _WIN32

static bool win32_append_quoted(char *dst, size_t cap, size_t *pos, const char *arg) {
    size_t i;
    bool need_quotes = (arg[0] == '\0');

    for (i = 0u; arg[i] != '\0'; i += 1u) {
        if (arg[i] == ' ' || arg[i] == '\t' || arg[i] == '"') {
            need_quotes = true;
            break;
        }
    }
    if (*pos > 0u) {
        if (*pos + 1u >= cap) { return false; }
        dst[*pos] = ' ';
        *pos += 1u;
    }
    if (!need_quotes) {
        size_t alen = strlen(arg);
        if (*pos + alen >= cap) { return false; }
        memcpy(dst + *pos, arg, alen);
        *pos += alen;
        dst[*pos] = '\0';
        return true;
    }
    if (*pos + 1u >= cap) { return false; }
    dst[*pos] = '"';
    *pos += 1u;
    for (i = 0u; arg[i] != '\0'; i += 1u) {
        size_t backslashes = 0u;
        while (arg[i] == '\\') {
            backslashes += 1u;
            i += 1u;
        }
        if (arg[i] == '\0') {
            size_t k;
            for (k = 0u; k < backslashes * 2u; k += 1u) {
                if (*pos + 1u >= cap) { return false; }
                dst[*pos] = '\\';
                *pos += 1u;
            }
            break;
        } else if (arg[i] == '"') {
            size_t k;
            for (k = 0u; k < backslashes * 2u + 1u; k += 1u) {
                if (*pos + 1u >= cap) { return false; }
                dst[*pos] = '\\';
                *pos += 1u;
            }
            if (*pos + 1u >= cap) { return false; }
            dst[*pos] = '"';
            *pos += 1u;
        } else {
            size_t k;
            for (k = 0u; k < backslashes; k += 1u) {
                if (*pos + 1u >= cap) { return false; }
                dst[*pos] = '\\';
                *pos += 1u;
            }
            if (*pos + 1u >= cap) { return false; }
            dst[*pos] = arg[i];
            *pos += 1u;
        }
    }
    if (*pos + 1u >= cap) { return false; }
    dst[*pos] = '"';
    *pos += 1u;
    dst[*pos] = '\0';
    return true;
}

static bool os_spawn(
    const char *const *argv,
    bool quiet,
    char *capture_buf,
    size_t capture_cap,
    size_t *capture_len,
    int *out_exit_code
) {
    char *cmdline = (char *)malloc(BOOTSTRAP_WIN32_CMDLINE_CAP);
    size_t pos = 0u;
    size_t i;
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    HANDLE pipe_r = NULL;
    HANDLE pipe_w = NULL;
    HANDLE nul_h = INVALID_HANDLE_VALUE;
    DWORD exit_code = 1u;

    if (out_exit_code != NULL) { *out_exit_code = -1; }
    if (capture_len != NULL) { *capture_len = 0u; }
    if (capture_buf != NULL && capture_cap > 0u) { capture_buf[0] = '\0'; }
    if (cmdline == NULL) {
        (void)fprintf(stderr, "error[spawn]: out of memory for command line\n");
        return false;
    }

    cmdline[0] = '\0';
    for (i = 0u; argv[i] != NULL; i += 1u) {
        if (!win32_append_quoted(cmdline, BOOTSTRAP_WIN32_CMDLINE_CAP, &pos, argv[i])) {
            free(cmdline);
            (void)fprintf(stderr, "error[spawn]: command line too long\n");
            return false;
        }
    }

    (void)SetEnvironmentVariableA("SOURCE_DATE_EPOCH", "0");

    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = (DWORD)sizeof(si);

    if (capture_buf != NULL && capture_cap > 0u) {
        SECURITY_ATTRIBUTES sa;
        sa.nLength = (DWORD)sizeof(sa);
        sa.lpSecurityDescriptor = NULL;
        sa.bInheritHandle = TRUE;
        if (!CreatePipe(&pipe_r, &pipe_w, &sa, 0u)) {
            free(cmdline);
            return false;
        }
        (void)SetHandleInformation(pipe_r, HANDLE_FLAG_INHERIT, 0u);
        si.dwFlags |= STARTF_USESTDHANDLES;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = pipe_w;
        si.hStdError = pipe_w;
    } else if (quiet) {
        SECURITY_ATTRIBUTES sa;
        sa.nLength = (DWORD)sizeof(sa);
        sa.lpSecurityDescriptor = NULL;
        sa.bInheritHandle = TRUE;
        nul_h = CreateFileA("NUL", GENERIC_WRITE, FILE_SHARE_WRITE, &sa, OPEN_EXISTING,
                            FILE_ATTRIBUTE_NORMAL, NULL);
        if (nul_h != INVALID_HANDLE_VALUE) {
            si.dwFlags |= STARTF_USESTDHANDLES;
            si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
            si.hStdOutput = nul_h;
            si.hStdError = nul_h;
        }
    }

    if (!CreateProcessA(NULL, cmdline, NULL, NULL,
                        (si.dwFlags & STARTF_USESTDHANDLES) != 0u ? TRUE : FALSE,
                        0u, NULL, NULL, &si, &pi)) {
        free(cmdline);
        if (pipe_r != NULL) { (void)CloseHandle(pipe_r); }
        if (pipe_w != NULL) { (void)CloseHandle(pipe_w); }
        if (nul_h != INVALID_HANDLE_VALUE) { (void)CloseHandle(nul_h); }
        return false;
    }
    free(cmdline);

    if (pipe_w != NULL) {
        (void)CloseHandle(pipe_w);
        pipe_w = NULL;
    }
    if (nul_h != INVALID_HANDLE_VALUE) {
        (void)CloseHandle(nul_h);
        nul_h = INVALID_HANDLE_VALUE;
    }

    if (pipe_r != NULL) {
        size_t total = 0u;
        for (;;) {
            char tmp[512];
            DWORD got = 0u;
            if (!ReadFile(pipe_r, tmp, (DWORD)sizeof(tmp), &got, NULL) || got == 0u) {
                break;
            }
            if (total + 1u < capture_cap) {
                size_t avail = (capture_cap - 1u) - total;
                size_t copy = ((size_t)got < avail) ? (size_t)got : avail;
                memcpy(capture_buf + total, tmp, copy);
                total += copy;
            }
        }
        capture_buf[total] = '\0';
        if (capture_len != NULL) { *capture_len = total; }
        (void)CloseHandle(pipe_r);
    }

    (void)WaitForSingleObject(pi.hProcess, INFINITE);
    (void)GetExitCodeProcess(pi.hProcess, &exit_code);
    (void)CloseHandle(pi.hThread);
    (void)CloseHandle(pi.hProcess);

    if (out_exit_code != NULL) {
        *out_exit_code = (int)exit_code;
    }
    return exit_code == 0u;
}

#else

static bool os_spawn(
    const char *const *argv,
    bool quiet,
    char *capture_buf,
    size_t capture_cap,
    size_t *capture_len,
    int *out_exit_code
) {
    int pipefd[2];
    bool use_pipe = (capture_buf != NULL && capture_cap > 0u);
    pid_t pid;
    int status = 0;

    if (out_exit_code != NULL) { *out_exit_code = -1; }
    if (capture_len != NULL) { *capture_len = 0u; }
    if (capture_buf != NULL && capture_cap > 0u) { capture_buf[0] = '\0'; }

    {
        size_t argc_check = 0u;
        while (argv[argc_check] != NULL) {
            argc_check += 1u;
            if (argc_check >= BOOTSTRAP_MAX_ARGV) {
                (void)fprintf(stderr, "error[spawn]: argv exceeds limit (%u)\n",
                              (unsigned int)BOOTSTRAP_MAX_ARGV);
                return false;
            }
        }
    }

    if (use_pipe) {
        if (pipe(pipefd) != 0) {
            (void)fprintf(stderr, "error[spawn]: pipe() failed: %s\n", strerror(errno));
            return false;
        }
    }

    (void)fflush(stdout);
    (void)fflush(stderr);

    pid = fork();
    if (pid < 0) {
        if (use_pipe) {
            (void)close(pipefd[0]);
            (void)close(pipefd[1]);
        }
        (void)fprintf(stderr, "error[spawn]: fork() failed: %s\n", strerror(errno));
        return false;
    }

    if (pid == 0) {
        char *exec_argv[BOOTSTRAP_MAX_ARGV];
        size_t i = 0u;

        if (use_pipe) {
            (void)close(pipefd[0]);
            (void)dup2(pipefd[1], STDOUT_FILENO);
            (void)dup2(pipefd[1], STDERR_FILENO);
            (void)close(pipefd[1]);
        } else if (quiet) {
            int devnull = open("/dev/null", O_WRONLY);
            if (devnull >= 0) {
                (void)dup2(devnull, STDOUT_FILENO);
                (void)dup2(devnull, STDERR_FILENO);
                (void)close(devnull);
            }
        }

        (void)setenv("SOURCE_DATE_EPOCH", "0", 1);

        while (argv[i] != NULL && i + 1u < BOOTSTRAP_MAX_ARGV) {
            union {
                const char *c;
                char *m;
            } ptr;
            ptr.c = argv[i];
            exec_argv[i] = ptr.m;
            i += 1u;
        }
        exec_argv[i] = NULL;

        (void)execvp(exec_argv[0], exec_argv);
        _exit(127);
    }

    if (use_pipe) {
        size_t total = 0u;
        (void)close(pipefd[1]);
        for (;;) {
            char tmp[512];
            ssize_t r = read(pipefd[0], tmp, sizeof(tmp));
            if (r < 0) {
                if (errno == EINTR) {
                    continue;
                }
                break;
            }
            if (r == 0) {
                break;
            }
            if (total + 1u < capture_cap) {
                size_t avail = (capture_cap - 1u) - total;
                size_t got = (size_t)r;
                size_t copy = (got < avail) ? got : avail;
                memcpy(capture_buf + total, tmp, copy);
                total += copy;
            }
        }
        capture_buf[total] = '\0';
        if (capture_len != NULL) { *capture_len = total; }
        (void)close(pipefd[0]);
    }

    for (;;) {
        pid_t w = waitpid(pid, &status, 0);
        if (w < 0) {
            if (errno == EINTR) {
                continue;
            }
            (void)fprintf(stderr, "error[spawn]: waitpid() failed: %s\n", strerror(errno));
            return false;
        }
        break;
    }

    if (WIFEXITED(status)) {
        int code = WEXITSTATUS(status);
        if (out_exit_code != NULL) { *out_exit_code = code; }
        return code == 0;
    }
    if (WIFSIGNALED(status)) {
        if (out_exit_code != NULL) { *out_exit_code = 128 + WTERMSIG(status); }
        return false;
    }
    return false;
}

#endif

/* =========================================================================
 * C99 Compiler Detection & Invocation
 * ========================================================================= */

typedef enum CompilerFamily {
    CC_FAMILY_UNKNOWN = 0,
    CC_FAMILY_CLANG,
    CC_FAMILY_GCC,
    CC_FAMILY_TCC,
    CC_FAMILY_MSVC,
    CC_FAMILY_COMPCERT
} CompilerFamily;

typedef struct CompilerInfo {
    char bin[256];
    char version_line[256];
    CompilerFamily family;
    bool available;
} CompilerInfo;

static const char *compiler_family_name(CompilerFamily fam) {
    switch (fam) {
        case CC_FAMILY_CLANG:    return "clang";
        case CC_FAMILY_GCC:      return "gcc";
        case CC_FAMILY_TCC:      return "tcc";
        case CC_FAMILY_MSVC:     return "msvc";
        case CC_FAMILY_COMPCERT: return "compcert";
        case CC_FAMILY_UNKNOWN:
        default:                 return "other";
    }
}

static bool contains_ci(const char *hay, const char *needle) {
    size_t nlen = strlen(needle);
    size_t i;
    if (nlen == 0u) {
        return true;
    }
    for (i = 0u; hay[i] != '\0'; i += 1u) {
        size_t j = 0u;
        while (j < nlen && hay[i + j] != '\0') {
            char a = hay[i + j];
            char b = needle[j];
            if (a >= 'A' && a <= 'Z') { a = (char)(a - 'A' + 'a'); }
            if (b >= 'A' && b <= 'Z') { b = (char)(b - 'A' + 'a'); }
            if (a != b) { break; }
            j += 1u;
        }
        if (j == nlen) {
            return true;
        }
    }
    return false;
}

static void extract_first_line(const char *src, char *dst, size_t cap) {
    size_t i = 0u;
    size_t out = 0u;

    while (src[i] == '\r' || src[i] == '\n') {
        i += 1u;
    }
    while (src[i] != '\0' && src[i] != '\r' && src[i] != '\n' && out + 1u < cap) {
        dst[out] = src[i];
        out += 1u;
        i += 1u;
    }
    dst[out] = '\0';
}

static void probe_compiler(const char *bin, CompilerInfo *out) {
    char cap[1024];
    int rc = -1;
    bool ok = false;

    memset(out, 0, sizeof(*out));
    if (bin == NULL || bin[0] == '\0' || strlen(bin) >= sizeof(out->bin)) {
        return;
    }
    (void)snprintf(out->bin, sizeof(out->bin), "%s", bin);

#ifdef _WIN32
    if (strcmp(bin, "cl") == 0 || strcmp(bin, "cl.exe") == 0) {
        const char *argv_cl[2];
        argv_cl[0] = bin;
        argv_cl[1] = NULL;
        (void)os_spawn(argv_cl, false, cap, sizeof(cap), NULL, &rc);
        if (contains_ci(cap, "microsoft")) {
            ok = true;
        }
    }
#endif

    if (!ok) {
        const char *argv_ver[3];
        argv_ver[0] = bin;
        argv_ver[1] = "--version";
        argv_ver[2] = NULL;
        ok = os_spawn(argv_ver, false, cap, sizeof(cap), NULL, &rc);
    }
    if (!ok) {
        const char *argv_v[3];
        argv_v[0] = bin;
        argv_v[1] = "-v";
        argv_v[2] = NULL;
        ok = os_spawn(argv_v, false, cap, sizeof(cap), NULL, &rc);
    }
    if (!ok) {
        return;
    }

    extract_first_line(cap, out->version_line, sizeof(out->version_line));
    out->available = true;
    if (contains_ci(out->version_line, "clang")) {
        out->family = CC_FAMILY_CLANG;
    } else if (contains_ci(out->version_line, "tinycc") || contains_ci(out->version_line, "tcc")) {
        out->family = CC_FAMILY_TCC;
    } else if (contains_ci(out->version_line, "gcc") ||
               contains_ci(out->version_line, "free software foundation")) {
        out->family = CC_FAMILY_GCC;
    } else if (contains_ci(out->version_line, "compcert")) {
        out->family = CC_FAMILY_COMPCERT;
    } else if (contains_ci(out->version_line, "microsoft")) {
        out->family = CC_FAMILY_MSVC;
    } else {
        out->family = CC_FAMILY_UNKNOWN;
    }
}

static bool detect_primary_compiler(const char *override_cc, CompilerInfo *out) {
    if (override_cc != NULL && override_cc[0] != '\0') {
        probe_compiler(override_cc, out);
        if (!out->available) {
            (void)fprintf(stderr, "error[cc]: specified C99 compiler '%s' is not executable\n",
                          override_cc);
            return false;
        }
        return true;
    }

    {
        const char *env_cc = getenv("CC");
        if (env_cc != NULL && env_cc[0] != '\0') {
            probe_compiler(env_cc, out);
            if (out->available) {
                return true;
            }
        }
    }

    {
        static const char *const CANDS[] = {
            "cc", "clang", "gcc", "tcc"
#ifdef _WIN32
            , "cl"
#endif
        };
        size_t count = sizeof(CANDS) / sizeof(CANDS[0]);
        size_t i;
        for (i = 0u; i < count; i += 1u) {
            probe_compiler(CANDS[i], out);
            if (out->available) {
                return true;
            }
        }
    }

    (void)fprintf(stderr,
                  "error[cc]: no working C99 compiler found (tried CC, cc, clang, gcc, tcc)\n");
    return false;
}

static bool detect_ddc_compilers(
    const char *override_cc1,
    const char *override_cc2,
    const CompilerInfo *primary,
    CompilerInfo *out_cc1,
    CompilerInfo *out_cc2
) {
    if (override_cc1 != NULL && override_cc1[0] != '\0') {
        probe_compiler(override_cc1, out_cc1);
        if (!out_cc1->available) {
            (void)fprintf(stderr, "error[ddc]: --cc1 compiler '%s' is not executable\n",
                          override_cc1);
            return false;
        }
    } else {
        *out_cc1 = *primary;
    }

    if (override_cc2 != NULL && override_cc2[0] != '\0') {
        probe_compiler(override_cc2, out_cc2);
        if (!out_cc2->available) {
            (void)fprintf(stderr, "error[ddc]: --cc2 compiler '%s' is not executable\n",
                          override_cc2);
            return false;
        }
        return true;
    }

    {
        static const char *const CANDS[] = {
            "gcc", "gcc-14", "gcc-13", "gcc-12", "tcc", "clang", "cc"
        };
        size_t count = sizeof(CANDS) / sizeof(CANDS[0]);
        size_t i;

        memset(out_cc2, 0, sizeof(*out_cc2));
        for (i = 0u; i < count; i += 1u) {
            CompilerInfo probe;
            probe_compiler(CANDS[i], &probe);
            if (probe.available && probe.family != out_cc1->family) {
                *out_cc2 = probe;
                return true;
            }
        }
        *out_cc2 = *out_cc1;
        return true;
    }
}

static bool cc_compile_ext(
    const CompilerInfo *cc,
    const char *opt_flag,
    bool compile_only,
    const char *include_dir,
    const char *const *extra_flags,
    size_t extra_flag_count,
    const char *const *sources,
    size_t source_count,
    const char *out_path
) {
    const char *argv[BOOTSTRAP_MAX_ARGV];
    char inc_arg[BOOTSTRAP_PATH_CAP + 4u];
    char msvc_out[BOOTSTRAP_PATH_CAP + 8u];
    size_t argc = 0u;
    size_t i;
    int rc = -1;

    if (cc->family == CC_FAMILY_MSVC) {
        int n;
        argv[argc++] = cc->bin;
        argv[argc++] = "/nologo";
        argv[argc++] = "/TC";
        argv[argc++] = (strcmp(opt_flag, "-O0") == 0) ? "/Od" : "/O2";
        if (compile_only) {
            argv[argc++] = "/c";
            n = snprintf(msvc_out, sizeof(msvc_out), "/Fo:%s", out_path);
        } else {
            n = snprintf(msvc_out, sizeof(msvc_out), "/Fe:%s", out_path);
        }
        if (n < 0 || (size_t)n >= sizeof(msvc_out)) { return false; }
        argv[argc++] = msvc_out;
        if (include_dir != NULL && include_dir[0] != '\0') {
            n = snprintf(inc_arg, sizeof(inc_arg), "/I%s", include_dir);
            if (n < 0 || (size_t)n >= sizeof(inc_arg)) { return false; }
            argv[argc++] = inc_arg;
        }
        for (i = 0u; i < extra_flag_count; i += 1u) {
            if (argc + 2u >= BOOTSTRAP_MAX_ARGV) { return false; }
            argv[argc++] = extra_flags[i];
        }
        for (i = 0u; i < source_count; i += 1u) {
            if (argc + 2u >= BOOTSTRAP_MAX_ARGV) { return false; }
            argv[argc++] = sources[i];
        }
        argv[argc] = NULL;
    } else {
        argv[argc++] = cc->bin;
        if (cc->family != CC_FAMILY_TCC) {
            argv[argc++] = "-std=c99";
        }
        argv[argc++] = opt_flag;
        for (i = 0u; i < extra_flag_count; i += 1u) {
            if (argc + 4u >= BOOTSTRAP_MAX_ARGV) { return false; }
            argv[argc++] = extra_flags[i];
        }
        if (include_dir != NULL && include_dir[0] != '\0') {
            int n = snprintf(inc_arg, sizeof(inc_arg), "-I%s", include_dir);
            if (n < 0 || (size_t)n >= sizeof(inc_arg)) { return false; }
            argv[argc++] = inc_arg;
        }
        if (compile_only) {
            argv[argc++] = "-c";
        }
        for (i = 0u; i < source_count; i += 1u) {
            if (argc + 4u >= BOOTSTRAP_MAX_ARGV) { return false; }
            argv[argc++] = sources[i];
        }
        argv[argc++] = "-o";
        argv[argc++] = out_path;
        argv[argc] = NULL;
    }

    if (!os_spawn(argv, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[cc]: compiler '%s' failed (exit %d) building '%s'\n",
                      cc->bin, rc, out_path);
        return false;
    }
    return true;
}

static bool cc_compile(
    const CompilerInfo *cc,
    const char *opt_flag,
    bool compile_only,
    const char *include_dir,
    const char *const *sources,
    size_t source_count,
    const char *out_path
) {
    return cc_compile_ext(cc, opt_flag, compile_only, include_dir, NULL, 0u,
                          sources, source_count, out_path);
}

/* =========================================================================
 * Bootstrap Configuration & Stage-0 Source Resolution
 * ========================================================================= */

typedef struct BootstrapCfg {
    const char *mblaze_dir;
    const char *mblaze_bin_override;
    const char *out_dir;
    const char *cc_override;
    const char *cc1_override;
    const char *cc2_override;
    unsigned int jobs;
    bool self_test;
    bool stage0_only;
    bool verify_stage0;
    bool verify_ddc;
    bool subset_29;
    bool sanitize;
    bool keep_temp;
} BootstrapCfg;

static bool collect_mblaze_sources(
    const char *mblaze_dir,
    char paths[][BOOTSTRAP_PATH_CAP],
    size_t max_paths,
    size_t *out_count
) {
    static const char *const CORE_SRCS[] = {
        "arena.c",
        "diag.c",
        "lexer.c",
        "macro.c",
        "clone.c",
        "parser.c",
        "resolve.c",
        "emit_c99.c",
        "main.c"
    };
    static const struct {
        const char *header_inc;
        const char *src_file;
    } OPTIONAL_MODS[] = {
        { "\"core_prelude.h\"", "core_prelude.c" },
        { "\"const_eval.h\"",   "const_eval.c"   },
        { "\"trait_solver.h\"", "trait_solver.c" },
        { "\"workspace.h\"",    "workspace.c"    }
    };
    size_t core_count = sizeof(CORE_SRCS) / sizeof(CORE_SRCS[0]);
    size_t opt_count = sizeof(OPTIONAL_MODS) / sizeof(OPTIONAL_MODS[0]);
    size_t count = 0u;
    size_t i;

    for (i = 0u; i < core_count; i += 1u) {
        if (count >= max_paths) { return false; }
        if (!path_join3(paths[count], BOOTSTRAP_PATH_CAP, mblaze_dir, "src", CORE_SRCS[i])) {
            return false;
        }
        if (!os_is_file(paths[count])) {
            (void)fprintf(stderr, "error[stage0]: missing mblaze source file '%s'\n", paths[count]);
            return false;
        }
        count += 1u;
    }

    /* Include optional companion modules automatically once core sources #include them. */
    for (i = 0u; i < opt_count; i += 1u) {
        char cand[BOOTSTRAP_PATH_CAP];
        size_t ci;
        bool referenced = false;

        if (!path_join3(cand, sizeof(cand), mblaze_dir, "src", OPTIONAL_MODS[i].src_file)) {
            return false;
        }
        if (!os_is_file(cand)) {
            continue;
        }
        for (ci = 0u; ci < core_count; ci += 1u) {
            if (file_contains_substr(paths[ci], OPTIONAL_MODS[i].header_inc)) {
                referenced = true;
                break;
            }
        }
        if (referenced) {
            if (count >= max_paths) { return false; }
            (void)snprintf(paths[count], BOOTSTRAP_PATH_CAP, "%s", cand);
            count += 1u;
        }
    }

    *out_count = count;
    return true;
}

static bool build_stage0_mblaze(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *opt_flag,
    const char *out_bin,
    char out_sha_hex[65]
) {
    char src_storage[16][BOOTSTRAP_PATH_CAP];
    const char *src_ptrs[16];
    size_t src_count = 0u;
    size_t i;
    uint8_t digest[32];

    if (!collect_mblaze_sources(cfg->mblaze_dir, src_storage, 16u, &src_count)) {
        return false;
    }
    for (i = 0u; i < src_count; i += 1u) {
        src_ptrs[i] = src_storage[i];
    }

    if (!cc_compile(cc, opt_flag, false, NULL, src_ptrs, src_count, out_bin)) {
        return false;
    }
    if (!sha256_file(out_bin, digest, out_sha_hex)) {
        return false;
    }
    return true;
}

/* =========================================================================
 * Stage-0 Smoke & Full verify_stage0 Suite
 * ========================================================================= */

static bool run_stage0_smoke(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *mblaze_bin
) {
    static const char EXPECTED_HELLO[] = "hello from mblaze!\nanswer = 42, ok = true\n";
    char tmp_dir[BOOTSTRAP_PATH_CAP];
    char rt_dir[BOOTSTRAP_PATH_CAP];
    char hello_rs[BOOTSTRAP_PATH_CAP];
    char c_a[BOOTSTRAP_PATH_CAP];
    char c_b[BOOTSTRAP_PATH_CAP];
    char hello_bin[BOOTSTRAP_PATH_CAP];
    uint8_t dig_a[32];
    uint8_t dig_b[32];
    char hex_a[65];
    char hex_b[65];
    char stdout_buf[512];
    size_t stdout_len = 0u;
    int rc = -1;
    bool ok = false;

    if (!path_join2(tmp_dir, sizeof(tmp_dir), cfg->out_dir, "tmp") ||
        !path_join2(rt_dir, sizeof(rt_dir), cfg->mblaze_dir, "runtime") ||
        !path_join3(hello_rs, sizeof(hello_rs), cfg->mblaze_dir, "tests", "01_hello.rs") ||
        !path_join2(c_a, sizeof(c_a), tmp_dir, "smoke_hello_a.c") ||
        !path_join2(c_b, sizeof(c_b), tmp_dir, "smoke_hello_b.c") ||
        !path_join2_exe(hello_bin, sizeof(hello_bin), tmp_dir, "smoke_hello")) {
        return false;
    }
    if (!os_mkdir_p(tmp_dir)) {
        return false;
    }

    {
        const char *argv_a[5];
        const char *argv_b[5];
        argv_a[0] = mblaze_bin; argv_a[1] = hello_rs; argv_a[2] = "-o"; argv_a[3] = c_a; argv_a[4] = NULL;
        argv_b[0] = mblaze_bin; argv_b[1] = hello_rs; argv_b[2] = "-o"; argv_b[3] = c_b; argv_b[4] = NULL;

        if (!os_spawn(argv_a, false, NULL, 0u, NULL, &rc)) {
            (void)fprintf(stderr, "error[stage0-smoke]: mblaze run 1 failed (exit %d)\n", rc);
            goto cleanup;
        }
        if (!os_spawn(argv_b, false, NULL, 0u, NULL, &rc)) {
            (void)fprintf(stderr, "error[stage0-smoke]: mblaze run 2 failed (exit %d)\n", rc);
            goto cleanup;
        }
    }

    if (!sha256_file(c_a, dig_a, hex_a) || !sha256_file(c_b, dig_b, hex_b)) {
        goto cleanup;
    }
    if (memcmp(dig_a, dig_b, 32u) != 0) {
        (void)fprintf(stderr,
                      "FATAL[stage0-smoke]: non-deterministic mblaze C99 output!\n"
                      "  run 1: %s\n  run 2: %s\n",
                      hex_a, hex_b);
        goto cleanup;
    }

    {
        const char *srcs[1];
        srcs[0] = c_a;
        if (!cc_compile(cc, "-O2", false, rt_dir, srcs, 1u, hello_bin)) {
            goto cleanup;
        }
    }

    {
        const char *argv_run[2];
        argv_run[0] = hello_bin;
        argv_run[1] = NULL;
        if (!os_spawn(argv_run, false, stdout_buf, sizeof(stdout_buf), &stdout_len, &rc)) {
            (void)fprintf(stderr, "error[stage0-smoke]: hello binary failed (exit %d)\n", rc);
            goto cleanup;
        }
    }

    /* Normalize CRLF on Windows before comparing */
    {
        char norm[512];
        size_t ni = 0u;
        size_t si;
        for (si = 0u; si < stdout_len && ni + 1u < sizeof(norm); si += 1u) {
            if (stdout_buf[si] != '\r') {
                norm[ni++] = stdout_buf[si];
            }
        }
        norm[ni] = '\0';
        if (strcmp(norm, EXPECTED_HELLO) != 0) {
            (void)fprintf(stderr,
                          "FATAL[stage0-smoke]: unexpected output from 01_hello.rs\n"
                          "  expected: %s  actual  : %s",
                          EXPECTED_HELLO, norm);
            goto cleanup;
        }
    }

    (void)printf("  PASS [stage0:smoke] 01_hello.rs deterministic C99 (sha256: %s)\n", hex_a);
    ok = true;

cleanup:
    if (!cfg->keep_temp) {
        os_remove_if_exists(c_a);
        os_remove_if_exists(c_b);
        os_remove_if_exists(hello_bin);
    }
    return ok;
}

static bool run_verify_stage0_suite(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *mblaze_bin
) {
    char tmp_dir[BOOTSTRAP_PATH_CAP];
    char verify_src[BOOTSTRAP_PATH_CAP];
    char verify_bin[BOOTSTRAP_PATH_CAP];
    const char *srcs[1];
    const char *argv_run[6];
    int rc = -1;
    bool ok = false;

    if (!path_join2(tmp_dir, sizeof(tmp_dir), cfg->out_dir, "tmp") ||
        !path_join3(verify_src, sizeof(verify_src), cfg->mblaze_dir, "tests", "verify_stage0.c") ||
        !path_join2_exe(verify_bin, sizeof(verify_bin), tmp_dir, "verify_stage0")) {
        return false;
    }
    if (!os_is_file(verify_src)) {
        (void)fprintf(stderr, "error[verify-stage0]: missing '%s'\n", verify_src);
        return false;
    }
    if (!os_mkdir_p(tmp_dir)) {
        return false;
    }

    srcs[0] = verify_src;
    if (!cc_compile(cc, "-O2", false, NULL, srcs, 1u, verify_bin)) {
        return false;
    }

    argv_run[0] = verify_bin;
    argv_run[1] = "--ladder";
    argv_run[2] = mblaze_bin;
    argv_run[3] = cfg->mblaze_dir;
    argv_run[4] = cc->bin;
    argv_run[5] = NULL;

    if (!os_spawn(argv_run, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[verify-stage0]: verify_stage0 failed (exit %d)\n", rc);
        goto cleanup;
    }
    ok = true;

cleanup:
    if (!cfg->keep_temp) {
        os_remove_if_exists(verify_bin);
    }
    return ok;
}

/* =========================================================================
 * Diverse Double-Compiling (DDC) Verification
 * ========================================================================= */

typedef struct DdcTarget {
    const char *label;
    const char *path;
    bool relative_to_mblaze;
    bool is_lib;
    int extern_mode; /* 0=none, 1=wavee 5 real crates, 2=blaze_unicode */
} DdcTarget;

static const DdcTarget DDC_TARGETS[] = {
    { "01_hello",            "tests/01_hello.rs",                  true,  false, 0 },
    { "18_live_real_crates", "tests/18_wavee_live_real_crates.rs", true,  false, 1 },
    { "blaze-fixed",         "crates/blaze-fixed/src/lib.rs",      false, true,  0 },
    { "edition",             "crates/edition/src/lib.rs",          false, true,  0 },
    { "blaze-unicode",       "crates/blaze-unicode/src/lib.rs",    false, true,  0 },
    { "blaze-phf",           "crates/blaze-phf/src/lib.rs",        false, true,  0 },
    { "blaze-int",           "crates/blaze-int/src/lib.rs",        false, true,  0 },
    { "rustc_lexer",         "crates/rustc_lexer/src/lib.rs",      false, true,  2 }
};

static bool transpile_ddc_target(
    const char *mblaze_bin,
    const DdcTarget *t,
    const char *in_path,
    const char *out_c
) {
    const char *argv[BOOTSTRAP_MAX_ARGV];
    size_t argc = 0u;
    int rc = -1;

    argv[argc++] = mblaze_bin;
    if (t->is_lib) {
        argv[argc++] = "--lib";
    }
    if (t->extern_mode == 1) {
        argv[argc++] = "--extern"; argv[argc++] = "edition=crates/edition/src/lib.rs";
        argv[argc++] = "--extern"; argv[argc++] = "blaze_phf=crates/blaze-phf/src/lib.rs";
        argv[argc++] = "--extern"; argv[argc++] = "blaze_int=crates/blaze-int/src/lib.rs";
        argv[argc++] = "--extern"; argv[argc++] = "blaze_unicode=crates/blaze-unicode/src/lib.rs";
        argv[argc++] = "--extern"; argv[argc++] = "rustc_lexer=crates/rustc_lexer/src/lib.rs";
    } else if (t->extern_mode == 2) {
        argv[argc++] = "--extern"; argv[argc++] = "blaze_unicode=crates/blaze-unicode/src/lib.rs";
    }
    argv[argc++] = in_path;
    argv[argc++] = "-o";
    argv[argc++] = out_c;
    argv[argc] = NULL;

    if (!os_spawn(argv, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[ddc]: '%s' failed on '%s' (exit %d)\n",
                      mblaze_bin, in_path, rc);
        return false;
    }
    return true;
}

static bool run_ddc_verification(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc1,
    const CompilerInfo *cc2,
    char out_mblaze_cc1[BOOTSTRAP_PATH_CAP],
    char out_mblaze_cc2[BOOTSTRAP_PATH_CAP]
) {
    char ddc_dir[BOOTSTRAP_PATH_CAP];
    char ddc_cc1_dir[BOOTSTRAP_PATH_CAP];
    char ddc_cc2_dir[BOOTSTRAP_PATH_CAP];
    char rt_dir[BOOTSTRAP_PATH_CAP];
    char sha_bin1[65];
    char sha_bin2[65];
    Sha256Ctx manifest1;
    Sha256Ctx manifest2;
    uint8_t mdig1[32];
    uint8_t mdig2[32];
    char mhex1[65];
    char mhex2[65];
    size_t target_count = sizeof(DDC_TARGETS) / sizeof(DDC_TARGETS[0]);
    size_t i;
    bool independent = (cc1->family != cc2->family);

    if (!path_join2(ddc_dir, sizeof(ddc_dir), cfg->out_dir, "ddc") ||
        !path_join2(ddc_cc1_dir, sizeof(ddc_cc1_dir), ddc_dir, "cc1") ||
        !path_join2(ddc_cc2_dir, sizeof(ddc_cc2_dir), ddc_dir, "cc2") ||
        !path_join2(rt_dir, sizeof(rt_dir), cfg->mblaze_dir, "runtime") ||
        !path_join2_exe(out_mblaze_cc1, BOOTSTRAP_PATH_CAP, ddc_dir, "mblaze-cc1") ||
        !path_join2_exe(out_mblaze_cc2, BOOTSTRAP_PATH_CAP, ddc_dir, "mblaze-cc2")) {
        return false;
    }
    if (!os_mkdir_p(ddc_cc1_dir) || !os_mkdir_p(ddc_cc2_dir)) {
        return false;
    }

    (void)printf("\n=== Diverse Double-Compiling (DDC) Stage-0 Verification ===\n");
    (void)printf("  CC1 (%s): %s [%s]\n",
                 compiler_family_name(cc1->family), cc1->bin, cc1->version_line);
    (void)printf("  CC2 (%s): %s [%s]\n",
                 compiler_family_name(cc2->family), cc2->bin, cc2->version_line);
    if (independent) {
        (void)printf("  Mode: INDEPENDENT COMPILER FAMILIES (%s -O0 vs %s -O2)\n",
                     compiler_family_name(cc1->family), compiler_family_name(cc2->family));
    } else {
        (void)printf("  Mode: SINGLE-FAMILY CROSS-OPT (%s -O0 vs %s -O2)\n",
                     cc1->bin, cc2->bin);
        (void)printf("  Note: Install a second independent compiler family (e.g. gcc or tcc)\n"
                     "        and pass --cc1 clang --cc2 gcc for 2-family DDC.\n");
    }

    if (!build_stage0_mblaze(cfg, cc1, "-O0", out_mblaze_cc1, sha_bin1)) {
        return false;
    }
    if (!build_stage0_mblaze(cfg, cc2, "-O2", out_mblaze_cc2, sha_bin2)) {
        return false;
    }
    (void)printf("  mblaze-cc1: %s (sha256: %s)\n", out_mblaze_cc1, sha_bin1);
    (void)printf("  mblaze-cc2: %s (sha256: %s)\n", out_mblaze_cc2, sha_bin2);

    sha256_init(&manifest1);
    sha256_init(&manifest2);

    for (i = 0u; i < target_count; i += 1u) {
        char in_path[BOOTSTRAP_PATH_CAP];
        char c1_path[BOOTSTRAP_PATH_CAP];
        char c2_path[BOOTSTRAP_PATH_CAP];
        char o1_path[BOOTSTRAP_PATH_CAP];
        char o2_path[BOOTSTRAP_PATH_CAP];
        char fname[96];
        uint8_t d1[32];
        uint8_t d2[32];
        char h1[65];
        char h2[65];
        int n;

        if (DDC_TARGETS[i].relative_to_mblaze) {
            if (!path_join2(in_path, sizeof(in_path), cfg->mblaze_dir, DDC_TARGETS[i].path)) {
                return false;
            }
        } else {
            n = snprintf(in_path, sizeof(in_path), "%s", DDC_TARGETS[i].path);
            if (n < 0 || (size_t)n >= sizeof(in_path)) { return false; }
        }
        if (!os_is_file(in_path)) {
            (void)fprintf(stderr, "error[ddc]: missing target '%s'\n", in_path);
            return false;
        }

        /* Use identical basenames across cc1/ and cc2/ so ELF STT_FILE symbols match. */
        n = snprintf(fname, sizeof(fname), "target_%lu.c", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(fname) ||
            !path_join2(c1_path, sizeof(c1_path), ddc_cc1_dir, fname) ||
            !path_join2(c2_path, sizeof(c2_path), ddc_cc2_dir, fname)) {
            return false;
        }
        n = snprintf(fname, sizeof(fname), "target_%lu.o", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(fname) ||
            !path_join2(o1_path, sizeof(o1_path), ddc_cc1_dir, fname) ||
            !path_join2(o2_path, sizeof(o2_path), ddc_cc2_dir, fname)) {
            return false;
        }

        if (!transpile_ddc_target(out_mblaze_cc1, &DDC_TARGETS[i], in_path, c1_path) ||
            !transpile_ddc_target(out_mblaze_cc2, &DDC_TARGETS[i], in_path, c2_path)) {
            if (!cfg->keep_temp) {
                os_remove_if_exists(c1_path);
                os_remove_if_exists(c2_path);
            }
            return false;
        }

        if (!sha256_file(c1_path, d1, h1) || !sha256_file(c2_path, d2, h2)) {
            return false;
        }
        if (memcmp(d1, d2, 32u) != 0) {
            (void)fprintf(stderr,
                          "FATAL[ddc]: emitted C99 MISMATCH for '%s'!\n"
                          "  mblaze-cc1: %s\n  mblaze-cc2: %s\n",
                          in_path, h1, h2);
            return false;
        }

        /* Compile both emitted C files to object files with the same backend compiler
         * to confirm clean C99 compilation and identical object emission. */
        {
            const char *s1[1];
            const char *s2[1];
            uint8_t od1[32];
            uint8_t od2[32];
            char oh1[65];
            char oh2[65];
            s1[0] = c1_path;
            s2[0] = c2_path;
            if (!cc_compile(cc2, "-O2", true, rt_dir, s1, 1u, o1_path) ||
                !cc_compile(cc2, "-O2", true, rt_dir, s2, 1u, o2_path)) {
                return false;
            }
            if (!sha256_file(o1_path, od1, oh1) || !sha256_file(o2_path, od2, oh2)) {
                return false;
            }
            if (memcmp(od1, od2, 32u) != 0) {
                (void)fprintf(stderr,
                              "FATAL[ddc]: object file MISMATCH for '%s'!\n"
                              "  obj1: %s\n  obj2: %s\n",
                              in_path, oh1, oh2);
                return false;
            }
        }

        sha256_update(&manifest1, (const uint8_t *)in_path, strlen(in_path));
        sha256_update(&manifest1, d1, 32u);
        sha256_update(&manifest2, (const uint8_t *)in_path, strlen(in_path));
        sha256_update(&manifest2, d2, 32u);

        (void)printf("  PASS [ddc:%s] C99+obj bit-identical (sha256: %s)\n",
                     DDC_TARGETS[i].label, h1);

        if (!cfg->keep_temp) {
            os_remove_if_exists(c1_path);
            os_remove_if_exists(c2_path);
            os_remove_if_exists(o1_path);
            os_remove_if_exists(o2_path);
        }
    }

    sha256_final(&manifest1, mdig1);
    sha256_final(&manifest2, mdig2);
    sha256_to_hex(mdig1, mhex1);
    sha256_to_hex(mdig2, mhex2);

    if (memcmp(mdig1, mdig2, 32u) != 0) {
        (void)fprintf(stderr, "FATAL[ddc]: aggregate manifest SHA-256 mismatch!\n");
        return false;
    }

    (void)printf("  DDC VERIFIED (%lu targets, manifest sha256: %s)\n",
                 (unsigned long)target_count, mhex1);
    return true;
}

/* =========================================================================
 * Bounded Parallel Multi-Core Worker Pool + Workspace Discovery + BZHC01
 * ========================================================================= */

typedef struct ParallelCompileTask {
    char label[128];
    bool run_mblaze;
    const char *mblaze_argv[BOOTSTRAP_MAX_ARGV];
    char c_path[BOOTSTRAP_PATH_CAP];
    char o_path[BOOTSTRAP_PATH_CAP];
    const char *extra_cflags[BOOTSTRAP_MAX_EXTRA_FLAGS];
    size_t extra_cflag_count;
} ParallelCompileTask;

static bool run_single_compile_task(
    const CompilerInfo *cc,
    const char *opt_flag,
    const char *rt_dir,
    bool sanitize,
    bool strict_warnings,
    const ParallelCompileTask *task
) {
    const char *flags[BOOTSTRAP_MAX_EXTRA_FLAGS + 12u];
    const char *srcs[1];
    size_t fc = 0u;
    size_t i;
    int rc = -1;

    if (task->run_mblaze) {
        if (!os_spawn(task->mblaze_argv, false, NULL, 0u, NULL, &rc)) {
            (void)fprintf(stderr, "error[parallel]: mblaze failed on '%s' (exit %d)\n",
                          task->label, rc);
            return false;
        }
    }

    if (cc->family != CC_FAMILY_MSVC && cc->family != CC_FAMILY_TCC) {
        if (strict_warnings) {
            flags[fc++] = "-Wall";
            flags[fc++] = "-Wextra";
            flags[fc++] = "-Werror";
            flags[fc++] = "-Wpedantic";
            flags[fc++] = "-Wconversion";
        }
        if (sanitize) {
            flags[fc++] = "-fsanitize=address,undefined";
            flags[fc++] = "-fno-sanitize-recover=all";
        }
    }
    for (i = 0u; i < task->extra_cflag_count && fc < sizeof(flags) / sizeof(flags[0]); i += 1u) {
        flags[fc++] = task->extra_cflags[i];
    }

    srcs[0] = task->c_path;
    return cc_compile_ext(cc, opt_flag, true, rt_dir, flags, fc, srcs, 1u, task->o_path);
}

static bool run_parallel_compile_tasks(
    const CompilerInfo *cc,
    const char *opt_flag,
    const char *rt_dir,
    bool sanitize,
    bool strict_warnings,
    const ParallelCompileTask *tasks,
    size_t task_count,
    unsigned int max_jobs,
    uint64_t *out_elapsed_ms
) {
    uint64_t t0 = os_mono_ms();
    bool ok = true;

    if (out_elapsed_ms != NULL) {
        *out_elapsed_ms = UINT64_C(0);
    }
    if (task_count == 0u) {
        return true;
    }

#ifdef _WIN32
    /* Portable sequential fallback on Windows (no POSIX fork). */
    (void)max_jobs;
    {
        size_t i;
        for (i = 0u; i < task_count; i += 1u) {
            if (!run_single_compile_task(cc, opt_flag, rt_dir, sanitize, strict_warnings, &tasks[i])) {
                ok = false;
                break;
            }
        }
    }
#else
    {
        size_t limit = (max_jobs > 0u) ? (size_t)max_jobs : 1u;
        pid_t *active_pids;
        size_t *active_idx;
        size_t active_count = 0u;
        size_t next_idx = 0u;
        bool any_failed = false;

        if (limit > task_count) {
            limit = task_count;
        }
        active_pids = (pid_t *)calloc(limit, sizeof(pid_t));
        active_idx = (size_t *)calloc(limit, sizeof(size_t));
        if (active_pids == NULL || active_idx == NULL) {
            free(active_pids);
            free(active_idx);
            (void)fprintf(stderr, "error[parallel]: out of memory for worker pool\n");
            return false;
        }

        while ((!any_failed && next_idx < task_count) || active_count > 0u) {
            while (!any_failed && active_count < limit && next_idx < task_count) {
                pid_t pid;
                (void)fflush(stdout);
                (void)fflush(stderr);
                pid = fork();
                if (pid < 0) {
                    (void)fprintf(stderr, "error[parallel]: fork() failed for '%s': %s\n",
                                  tasks[next_idx].label, strerror(errno));
                    any_failed = true;
                    break;
                }
                if (pid == 0) {
                    bool child_ok = run_single_compile_task(
                        cc, opt_flag, rt_dir, sanitize, strict_warnings, &tasks[next_idx]
                    );
                    _exit(child_ok ? 0 : 1);
                }
                active_pids[active_count] = pid;
                active_idx[active_count] = next_idx;
                active_count += 1u;
                next_idx += 1u;
            }

            if (active_count > 0u) {
                int status = 0;
                pid_t done = waitpid(-1, &status, 0);
                size_t k;
                if (done < 0) {
                    if (errno == EINTR) {
                        continue;
                    }
                    (void)fprintf(stderr, "error[parallel]: waitpid() failed: %s\n", strerror(errno));
                    any_failed = true;
                    break;
                }
                for (k = 0u; k < active_count; k += 1u) {
                    if (active_pids[k] == done) {
                        size_t finished_idx = active_idx[k];
                        active_pids[k] = active_pids[active_count - 1u];
                        active_idx[k] = active_idx[active_count - 1u];
                        active_count -= 1u;
                        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
                            (void)fprintf(stderr, "error[parallel]: crate task '%s' failed\n",
                                          tasks[finished_idx].label);
                            any_failed = true;
                        }
                        break;
                    }
                }
            }
        }

        free(active_pids);
        free(active_idx);
        ok = !any_failed;
    }
#endif

    if (out_elapsed_ms != NULL) {
        uint64_t t1 = os_mono_ms();
        *out_elapsed_ms = (t1 >= t0) ? (t1 - t0) : UINT64_C(0);
    }
    return ok;
}

typedef struct Stage1Crate {
    char name[128];
    char crate_dir[BOOTSTRAP_PATH_CAP];
    char lib_path[BOOTSTRAP_PATH_CAP];
    bool is_blaze_sys;
} Stage1Crate;

static bool strip_lib_suffix(const char *lib_path, char *out_dir, size_t out_cap) {
    static const char *const SUFFIXES[2] = { "/src/lib.rs", "/src/lib.bl" };
    size_t len = strlen(lib_path);
    size_t si;

    for (si = 0u; si < 2u; si += 1u) {
        size_t slen = strlen(SUFFIXES[si]);
        if (len > slen && memcmp(lib_path + (len - slen), SUFFIXES[si], slen) == 0) {
            size_t dlen = len - slen;
            if (dlen + 1u > out_cap) {
                return false;
            }
            memcpy(out_dir, lib_path, dlen);
            out_dir[dlen] = '\0';
            return true;
        }
    }
    return false;
}

static bool discover_stage1_crates(
    const char *mblaze_bin,
    const char *ws_dir,
    Stage1Crate *out_crates,
    size_t max_crates,
    size_t *out_count
) {
    const char *argv_graph[5];
    size_t cap = 262144u;
    char *buf = (char *)malloc(cap);
    size_t len = 0u;
    int rc = -1;
    size_t pos = 0u;
    size_t count = 0u;

    *out_count = 0u;
    if (buf == NULL) {
        (void)fprintf(stderr, "error[stage1]: out of memory for graph capture\n");
        return false;
    }

    argv_graph[0] = mblaze_bin;
    argv_graph[1] = "--workspace";
    argv_graph[2] = ws_dir;
    argv_graph[3] = "--print-graph";
    argv_graph[4] = NULL;

    if (!os_spawn(argv_graph, false, buf, cap, &len, &rc)) {
        (void)fprintf(stderr, "error[stage1]: '%s --workspace %s --print-graph' failed (exit %d)\n",
                      mblaze_bin, ws_dir, rc);
        free(buf);
        return false;
    }

    while (pos < len) {
        size_t line_end = pos;
        const char *line;
        const char *colon;
        const char *lparen;
        const char *rparen;
        const char *name_start;
        const char *name_end;
        size_t name_len;
        size_t path_len;

        while (line_end < len && buf[line_end] != '\n' && buf[line_end] != '\r') {
            line_end += 1u;
        }
        buf[line_end] = '\0';
        line = buf + pos;
        pos = line_end + 1u;
        while (pos < len && (buf[pos] == '\n' || buf[pos] == '\r')) {
            pos += 1u;
        }
        if (line[0] == '\0') {
            continue;
        }

        colon = strchr(line, ':');
        if (colon == NULL) {
            continue;
        }
        name_start = colon + 1;
        while (*name_start == ' ') {
            name_start += 1;
        }
        lparen = strchr(name_start, '(');
        rparen = (lparen != NULL) ? strrchr(lparen + 1, ')') : NULL;
        if (lparen == NULL || rparen == NULL || rparen <= lparen + 1) {
            continue;
        }
        name_end = lparen;
        while (name_end > name_start && name_end[-1] == ' ') {
            name_end -= 1;
        }
        name_len = (size_t)(name_end - name_start);
        path_len = (size_t)(rparen - (lparen + 1));
        if (name_len == 0u || name_len >= sizeof(out_crates[0].name) ||
            path_len == 0u || path_len >= sizeof(out_crates[0].lib_path)) {
            continue;
        }
        if (path_len == 10u && memcmp(lparen + 1, "<bin-only>", 10u) == 0) {
            continue;
        }
        if (count >= max_crates) {
            (void)fprintf(stderr, "error[stage1]: workspace crate count exceeds %lu\n",
                          (unsigned long)max_crates);
            free(buf);
            return false;
        }

        memset(&out_crates[count], 0, sizeof(out_crates[count]));
        memcpy(out_crates[count].name, name_start, name_len);
        out_crates[count].name[name_len] = '\0';
        memcpy(out_crates[count].lib_path, lparen + 1, path_len);
        out_crates[count].lib_path[path_len] = '\0';
        out_crates[count].is_blaze_sys = (strcmp(out_crates[count].name, "blaze_sys") == 0);
        if (!strip_lib_suffix(out_crates[count].lib_path, out_crates[count].crate_dir,
                              sizeof(out_crates[count].crate_dir))) {
            (void)snprintf(out_crates[count].crate_dir, sizeof(out_crates[count].crate_dir),
                           "%s", out_crates[count].lib_path);
        }
        count += 1u;
    }

    free(buf);
    if (count == 0u) {
        (void)fprintf(stderr, "error[stage1]: discovered 0 crates from '%s'\n", ws_dir);
        return false;
    }
    *out_count = count;
    return true;
}

static bool hash_source_manifest(
    const char *const *paths,
    size_t path_count,
    uint8_t out_dig[32]
) {
    Sha256Ctx ctx;
    size_t i;

    sha256_init(&ctx);
    for (i = 0u; i < path_count; i += 1u) {
        uint8_t file_dig[32];
        size_t plen = strlen(paths[i]);
        if (!sha256_file(paths[i], file_dig, NULL)) {
            return false;
        }
        sha256_update(&ctx, (const uint8_t *)paths[i], plen);
        sha256_update(&ctx, (const uint8_t *)"\0", 1u);
        sha256_update(&ctx, file_dig, 32u);
    }
    sha256_final(&ctx, out_dig);
    return true;
}

static bool write_binary_file(const char *path, const uint8_t *data, size_t len) {
    FILE *f = fopen(path, "wb");
    size_t written;
    if (f == NULL) {
        (void)fprintf(stderr, "error[io]: cannot open '%s' for writing: %s\n",
                      path, strerror(errno));
        return false;
    }
    written = (len > 0u) ? fwrite(data, 1u, len, f) : 0u;
    if (fclose(f) != 0 || written != len) {
        (void)fprintf(stderr, "error[io]: short write on '%s'\n", path);
        return false;
    }
    return true;
}

static bool emit_and_verify_hop_chain(
    const char *out_path,
    const MbBootstrapHop *hops,
    size_t hop_count,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    char out_tip_hex[65]
) {
    uint8_t wire[MB_HOP_HEADER_LEN + 8u * (MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN)];
    uint8_t readback[sizeof(wire)];
    size_t wire_len = 0u;
    size_t read_len = 0u;
    uint8_t tip_dig[MB_HOP_HASH_LEN];
    uint32_t failed_hop = 0u;
    MbHopStatus st;
    FILE *f;

    if (!mb_blake3_self_test()) {
        (void)fprintf(stderr, "FATAL[hop-chain]: built-in BLAKE3 self-test failed\n");
        return false;
    }
    st = mb_encode_hop_chain(hops, hop_count, wire, sizeof(wire), &wire_len);
    if (st != MB_HOP_OK) {
        (void)fprintf(stderr, "error[hop-chain]: encode failed: %s\n", mb_hop_status_str(st));
        return false;
    }
    if (!write_binary_file(out_path, wire, wire_len)) {
        return false;
    }

    f = fopen(out_path, "rb");
    if (f == NULL) {
        (void)fprintf(stderr, "error[hop-chain]: failed reopening '%s'\n", out_path);
        return false;
    }
    read_len = fread(readback, 1u, sizeof(readback), f);
    (void)fclose(f);
    if (read_len != wire_len) {
        (void)fprintf(stderr, "error[hop-chain]: readback size mismatch on '%s'\n", out_path);
        return false;
    }

    st = mb_verify_hop_chain_wire(readback, read_len, expected_genesis_mblaze, tip_dig, &failed_hop);
    if (st != MB_HOP_OK) {
        (void)fprintf(stderr, "FATAL[hop-chain]: BZHC01 verification failed at hop %u: %s\n",
                      (unsigned int)failed_hop, mb_hop_status_str(st));
        return false;
    }

    sha256_to_hex(tip_dig, out_tip_hex);
    (void)printf("  PASS [hop-chain:BZHC01] emitted & verified %lu hop(s) (%lu bytes) -> %s\n"
                 "    BLAKE3 tip digest: %s\n",
                 (unsigned long)hop_count, (unsigned long)wire_len, out_path, out_tip_hex);
    return true;
}

/* =========================================================================
 * Stage 1 -> Stage 2 -> Stage 3 (Real Parallel Multi-Crate Pipeline)
 * ========================================================================= */

static bool run_stage1(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *mblaze_bin,
    const char *mblaze_ddc_cc2,
    char out_stage1_bin[BOOTSTRAP_PATH_CAP],
    uint8_t out_stage1_dig[32],
    uint8_t out_source_dig[32]
) {
    static const char STAGE1_WS[] = "crates/blaze-bootstrap";
    static const char STAGE1_ENTRY[] = "crates/blaze-bootstrap/src/main.rs";
    char stage1_dir[BOOTSTRAP_PATH_CAP];
    char obj_dir[BOOTSTRAP_PATH_CAP];
    char rt_dir[BOOTSTRAP_PATH_CAP];
    char pal_rs[BOOTSTRAP_PATH_CAP];
    char std_shim_c[BOOTSTRAP_PATH_CAP];
    char sys_bridge_c[BOOTSTRAP_PATH_CAP];
    Stage1Crate *crates = NULL;
    ParallelCompileTask *tasks = NULL;
    const char **link_objs = NULL;
    const char **manifest_paths = NULL;
    size_t crate_count = 0u;
    size_t task_count = 0u;
    size_t i;
    uint64_t elapsed_ms = UINT64_C(0);
    char bin_hex[65];
    bool ok = false;

    (void)printf("\n=== Stage 1: Parallel Multi-Crate mblaze -> crates/blaze-bootstrap ===\n");

    if (!os_is_file(STAGE1_ENTRY)) {
        (void)fflush(stdout);
        (void)fprintf(stderr,
                      "error[stage1]: '%s' does not exist in this repository.\n",
                      STAGE1_ENTRY);
        return false;
    }

    if (!path_join2(stage1_dir, sizeof(stage1_dir), cfg->out_dir, "stage1") ||
        !path_join2(obj_dir, sizeof(obj_dir), stage1_dir, "obj") ||
        !path_join2(rt_dir, sizeof(rt_dir), cfg->mblaze_dir, "runtime") ||
        !path_join2(pal_rs, sizeof(pal_rs), rt_dir, "blaze_sys_c99.rs") ||
        !path_join2(std_shim_c, sizeof(std_shim_c), rt_dir, "mblaze_std_shim.c") ||
        !path_join2(sys_bridge_c, sizeof(sys_bridge_c), rt_dir, "mblaze_sys_bridge.c") ||
        !path_join2_exe(out_stage1_bin, BOOTSTRAP_PATH_CAP, stage1_dir, "blaze-bootstrap")) {
        return false;
    }
    if (!os_mkdir_p(obj_dir)) {
        return false;
    }

    crates = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(Stage1Crate));
    if (crates == NULL) {
        (void)fprintf(stderr, "error[stage1]: out of memory for crate list\n");
        return false;
    }

    if (!discover_stage1_crates(mblaze_bin, STAGE1_WS, crates, BOOTSTRAP_MAX_CRATES, &crate_count)) {
        goto cleanup;
    }
    (void)printf("  discovered %lu workspace crates for Stage-1 blaze-bootstrap (jobs=%u)\n",
                 (unsigned long)crate_count, cfg->jobs);

    /* Tasks: crate_count libs + 1 main.rs bin + mblaze_std_shim.c + mblaze_sys_bridge.c */
    task_count = crate_count + 3u;
    tasks = (ParallelCompileTask *)calloc(task_count, sizeof(ParallelCompileTask));
    link_objs = (const char **)calloc(task_count, sizeof(const char *));
    manifest_paths = (const char **)calloc(crate_count + 3u, sizeof(const char *));
    if (tasks == NULL || link_objs == NULL || manifest_paths == NULL) {
        (void)fprintf(stderr, "error[stage1]: out of memory for parallel compile plan\n");
        goto cleanup;
    }

    for (i = 0u; i < crate_count; i += 1u) {
        ParallelCompileTask *t = &tasks[i];
        size_t a = 0u;
        int n;
        (void)snprintf(t->label, sizeof(t->label), "%s", crates[i].name);
        t->run_mblaze = true;
        n = snprintf(t->c_path, sizeof(t->c_path), "%s/%03lu_%s.c",
                     obj_dir, (unsigned long)i, crates[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->c_path)) { goto cleanup; }
        n = snprintf(t->o_path, sizeof(t->o_path), "%s/%03lu_%s.o",
                     obj_dir, (unsigned long)i, crates[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->o_path)) { goto cleanup; }

        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--lib";
        if (crates[i].is_blaze_sys && os_is_file(pal_rs)) {
            t->mblaze_argv[a++] = pal_rs;
            manifest_paths[i] = pal_rs;
        } else {
            t->mblaze_argv[a++] = "--workspace";
            t->mblaze_argv[a++] = crates[i].crate_dir;
            manifest_paths[i] = crates[i].lib_path;
        }
        t->mblaze_argv[a++] = "-o";
        t->mblaze_argv[a++] = t->c_path;
        t->mblaze_argv[a] = NULL;
        link_objs[i] = t->o_path;
    }

    /* Binary entry point: crates/blaze-bootstrap/src/main.rs */
    {
        ParallelCompileTask *t = &tasks[crate_count];
        size_t a = 0u;
        (void)snprintf(t->label, sizeof(t->label), "blaze_bootstrap_bin");
        t->run_mblaze = true;
        if (!path_join2(t->c_path, sizeof(t->c_path), obj_dir, "blaze_bootstrap_bin.c") ||
            !path_join2(t->o_path, sizeof(t->o_path), obj_dir, "blaze_bootstrap_bin.o")) {
            goto cleanup;
        }
        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--workspace";
        t->mblaze_argv[a++] = STAGE1_WS;
        t->mblaze_argv[a++] = STAGE1_ENTRY;
        t->mblaze_argv[a++] = "-o";
        t->mblaze_argv[a++] = t->c_path;
        t->mblaze_argv[a] = NULL;
        link_objs[crate_count] = t->o_path;
        manifest_paths[crate_count] = STAGE1_ENTRY;
    }

    /* Runtime shim 1: mblaze_std_shim.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 1u];
        (void)snprintf(t->label, sizeof(t->label), "mblaze_std_shim");
        t->run_mblaze = false;
        (void)snprintf(t->c_path, sizeof(t->c_path), "%s", std_shim_c);
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_std_shim.o")) {
            goto cleanup;
        }
        link_objs[crate_count + 1u] = t->o_path;
        manifest_paths[crate_count + 1u] = std_shim_c;
    }

    /* Runtime shim 2: mblaze_sys_bridge.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 2u];
        (void)snprintf(t->label, sizeof(t->label), "mblaze_sys_bridge");
        t->run_mblaze = false;
        (void)snprintf(t->c_path, sizeof(t->c_path), "%s", sys_bridge_c);
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_sys_bridge.o")) {
            goto cleanup;
        }
        link_objs[crate_count + 2u] = t->o_path;
        manifest_paths[crate_count + 2u] = sys_bridge_c;
    }

    if (!hash_source_manifest(manifest_paths, crate_count + 3u, out_source_dig)) {
        goto cleanup;
    }

    if (!run_parallel_compile_tasks(cc, "-O2", rt_dir, cfg->sanitize, false,
                                    tasks, task_count, cfg->jobs, &elapsed_ms)) {
        goto cleanup;
    }
    (void)printf("  compiled %lu crates + bin + 2 runtime shims in parallel (%lu ms, jobs=%u)\n",
                 (unsigned long)crate_count, (unsigned long)elapsed_ms, cfg->jobs);

    if (mblaze_ddc_cc2 != NULL && mblaze_ddc_cc2[0] != '\0') {
        char ddc_c2[BOOTSTRAP_PATH_CAP];
        const char *argv_mb2[7];
        uint8_t d1[32];
        uint8_t d2[32];
        char h1[65];
        char h2[65];
        int rc = -1;

        if (!path_join2(ddc_c2, sizeof(ddc_c2), obj_dir, "blaze_bootstrap_bin_cc2.c")) {
            goto cleanup;
        }
        argv_mb2[0] = mblaze_ddc_cc2;
        argv_mb2[1] = "--workspace";
        argv_mb2[2] = STAGE1_WS;
        argv_mb2[3] = STAGE1_ENTRY;
        argv_mb2[4] = "-o";
        argv_mb2[5] = ddc_c2;
        argv_mb2[6] = NULL;
        if (!os_spawn(argv_mb2, false, NULL, 0u, NULL, &rc)) {
            (void)fprintf(stderr, "error[stage1-ddc]: mblaze-cc2 failed on '%s' (exit %d)\n",
                          STAGE1_ENTRY, rc);
            goto cleanup;
        }
        if (!sha256_file(tasks[crate_count].c_path, d1, h1) || !sha256_file(ddc_c2, d2, h2)) {
            goto cleanup;
        }
        if (memcmp(d1, d2, 32u) != 0) {
            (void)fprintf(stderr,
                          "FATAL[stage1-ddc]: Stage-1 C99 mismatch between mblaze-cc1 and mblaze-cc2!\n"
                          "  mblaze-cc1: %s\n  mblaze-cc2: %s\n",
                          h1, h2);
            goto cleanup;
        }
        (void)printf("  PASS [stage1:ddc] blaze_bootstrap_bin.c bit-identical (sha256: %s)\n", h1);
        if (!cfg->keep_temp) {
            os_remove_if_exists(ddc_c2);
        }
    }

    {
        const char *link_flags[4];
        size_t lfc = 0u;
        if (cfg->sanitize && cc->family != CC_FAMILY_MSVC && cc->family != CC_FAMILY_TCC) {
            link_flags[lfc++] = "-fsanitize=address,undefined";
            link_flags[lfc++] = "-fno-sanitize-recover=all";
        }
        if (!cc_compile_ext(cc, "-O2", false, NULL, link_flags, lfc,
                            link_objs, task_count, out_stage1_bin)) {
            goto cleanup;
        }
    }

    if (!sha256_file(out_stage1_bin, out_stage1_dig, bin_hex)) {
        goto cleanup;
    }
    (void)printf("  linked %s (%lu object files, sha256: %s)\n",
                 out_stage1_bin, (unsigned long)task_count, bin_hex);
    ok = true;

cleanup:
    if (!cfg->keep_temp && tasks != NULL) {
        for (i = 0u; i < task_count; i += 1u) {
            if (tasks[i].run_mblaze) {
                os_remove_if_exists(tasks[i].c_path);
            }
            os_remove_if_exists(tasks[i].o_path);
        }
    }
    free(manifest_paths);
    free(link_objs);
    free(tasks);
    free(crates);
    return ok;
}

/* =========================================================================
 * Parallel --smoke / --subset-29 End-to-End Verification Mode
 * ========================================================================= */

static bool write_queue_mono_rs(const char *path) {
    static const char *const LINES[] = {
        "use blaze_own::AllocFailure;\n",
        "use blaze_queue::ArrayQueue;\n",
        "use core::alloc::{AllocError, Allocator, Layout};\n",
        "use core::cell::Cell;\n",
        "use core::ptr::NonNull;\n",
        "#[derive(Clone, Copy)]\n",
        "struct StackBump<'a> { buf: *mut u8, cap: usize, top: &'a Cell<usize> }\n",
        "unsafe impl<'a> Allocator for StackBump<'a> {\n",
        "    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {\n",
        "        let align = layout.align();\n",
        "        let size = layout.size();\n",
        "        let cur = self.top.get();\n",
        "        let aligned = (cur + align - 1usize) & !(align - 1usize);\n",
        "        let end = aligned + size;\n",
        "        if end > self.cap { return Err(AllocError); }\n",
        "        self.top.set(end);\n",
        "        let p = unsafe { self.buf.add(aligned) };\n",
        "        let nn = unsafe { NonNull::new_unchecked(p) };\n",
        "        Ok(NonNull::slice_from_raw_parts(nn, size))\n",
        "    }\n",
        "    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {\n",
        "        let p = self.allocate(layout)?;\n",
        "        let raw = p.as_ptr() as *mut u8;\n",
        "        let mut i: usize = 0;\n",
        "        while i < layout.size() { unsafe { *raw.add(i) = 0u8; } i += 1; }\n",
        "        Ok(p)\n",
        "    }\n",
        "    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}\n",
        "}\n",
        "pub fn c3_array_queue_fifo_test() -> u64 {\n",
        "    let mut backing = [0u8; 8192];\n",
        "    let top = Cell::new(0usize);\n",
        "    let zmem = StackBump { buf: backing.as_mut_ptr(), cap: 8192usize, top: &top };\n",
        "    let q_res: Result<ArrayQueue<u64, StackBump>, AllocFailure> = ArrayQueue::try_new_in(4usize, zmem);\n",
        "    let q = q_res.unwrap();\n",
        "    if q.push(10u64).is_err() { return 0u64; }\n",
        "    if q.push(20u64).is_err() { return 0u64; }\n",
        "    if q.push(30u64).is_err() { return 0u64; }\n",
        "    if q.push(40u64).is_err() { return 0u64; }\n",
        "    if q.push(50u64).is_ok() { return 0u64; }\n",
        "    if q.len() != 4usize { return 0u64; }\n",
        "    let v0 = q.pop().unwrap(); let v1 = q.pop().unwrap();\n",
        "    let v2 = q.pop().unwrap(); let v3 = q.pop().unwrap();\n",
        "    if v0 != 10u64 || v1 != 20u64 || v2 != 30u64 || v3 != 40u64 { return 0u64; }\n",
        "    if q.pop().is_some() { return 0u64; }\n",
        "    v0 + v1 + v2 + v3\n",
        "}\n"
    };
    FILE *f = fopen(path, "wb");
    size_t i;
    if (f == NULL) {
        (void)fprintf(stderr, "error[subset29]: cannot write '%s'\n", path);
        return false;
    }
    for (i = 0u; i < sizeof(LINES) / sizeof(LINES[0]); i += 1u) {
        size_t len = strlen(LINES[i]);
        if (fwrite(LINES[i], 1u, len, f) != len) {
            (void)fclose(f);
            return false;
        }
    }
    return fclose(f) == 0;
}

typedef struct Subset29CrateSpec {
    const char *name;
    const char *src_path;
    const char *ws_dir;
    const char *dflags[4];
    size_t dflag_count;
} Subset29CrateSpec;

static const Subset29CrateSpec SUBSET29_CRATES[29] = {
    { "blaze_blake3",     "crates/blaze-blake3/src/lib.rs",     "crates/blaze-blake3",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sha256",     "crates/blaze-sha256/src/lib.rs",     "crates/blaze-sha256",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sha1",       "crates/blaze-sha1/src/lib.rs",       "crates/blaze-sha1",
      { "-Dmb_fn_digest=blaze_sha1__mb_fn_digest", "-Dmb_fn_hmac=blaze_sha1__mb_fn_hmac", NULL, NULL }, 2u },
    { "blaze_sfi_verify", "crates/blaze-sfi-verify/src/lib.rs", "crates/blaze-sfi-verify", { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_unicode",    "crates/blaze-unicode/src/lib.rs",    "crates/blaze-unicode",    { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_memchr",     "crates/blaze-memchr/src/lib.rs",     "crates/blaze-memchr",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_leb128",     "crates/blaze-leb128/src/lib.rs",     "crates/blaze-leb128",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_bitflags",   "crates/blaze-bitflags/src/lib.rs",   "crates/blaze-bitflags",   { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_int",        "crates/blaze-int/src/lib.rs",        "crates/blaze-int",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_fixed",      "crates/blaze-fixed/src/lib.rs",      "crates/blaze-fixed",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_text_size",  "crates/blaze-text-size/src/lib.rs",  "crates/blaze-text-size",  { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_rng",        "crates/blaze-rng/src/lib.rs",        "crates/blaze-rng",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_phf",        "crates/blaze-phf/src/lib.rs",        "crates/blaze-phf",
      { "-Dmb_fn_hash=blaze_phf__mb_fn_hash", NULL, NULL, NULL }, 1u },
    { "blaze_sniff",      "crates/blaze-sniff/src/lib.rs",      "crates/blaze-sniff",      { NULL, NULL, NULL, NULL }, 0u },
    { "edition",          "crates/edition/src/lib.rs",          "crates/edition",          { NULL, NULL, NULL, NULL }, 0u },
    { "rustc_lexer",      "crates/rustc_lexer/src/lib.rs",      "crates/rustc_lexer",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_query",      "crates/blaze-query/src/lib.rs",      "crates/blaze-query",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_own",        "crates/blaze-own/src/lib.rs",        "crates/blaze-own",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_hex",        "crates/blaze-hex/src/lib.rs",        "crates/blaze-hex",
      { "-Dmb_fn_encode_u64=blaze_hex__mb_fn_encode_u64",
        "-Dmb_fn_decode_u64=blaze_hex__mb_fn_decode_u64",
        "-DDecodeError__fmt=blaze_hex__DecodeError__fmt",
        "-DOutputTooSmall__fmt=blaze_hex__OutputTooSmall__fmt" }, 4u },
    { "blaze_base64",     "crates/blaze-base64/src/lib.rs",     "crates/blaze-base64",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_zstd",       "crates/blaze-zstd/src/lib.rs",       "crates/blaze-zstd",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_deflate",    "crates/blaze-deflate/src/lib.rs",    "crates/blaze-deflate",    { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_glob",       "crates/blaze-glob/src/lib.rs",       "crates/blaze-glob",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_radix",      "crates/blaze-radix/src/lib.rs",      "crates/blaze-radix",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_paths",      "crates/blaze-paths/src/lib.rs",      "crates/blaze-paths",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_spin",       "crates/blaze-spin/src/lib.rs",       "crates/blaze-spin",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_data",       "crates/blaze-data/src/lib.rs",       "crates/blaze-data",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_semver",     "crates/blaze-semver/src/lib.rs",     "crates/blaze-semver",
      { "-DCursor__new=blaze_semver__Cursor__new", "-DCursor__number=blaze_semver__Cursor__number", NULL, NULL }, 2u },
    { "blaze_queue",      "crates/blaze-queue/src/lib.rs",      "crates/blaze-queue",      { NULL, NULL, NULL, NULL }, 0u }
};

static bool run_subset29_smoke(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *mblaze_bin,
    const uint8_t stage0_dig[32]
) {
    char sub_dir[BOOTSTRAP_PATH_CAP];
    char obj_dir[BOOTSTRAP_PATH_CAP];
    char rt_dir[BOOTSTRAP_PATH_CAP];
    char std_shim_c[BOOTSTRAP_PATH_CAP];
    char sys_bridge_c[BOOTSTRAP_PATH_CAP];
    char driver_c[BOOTSTRAP_PATH_CAP];
    char qmono_rs[BOOTSTRAP_PATH_CAP];
    char live_bin[BOOTSTRAP_PATH_CAP];
    char hop_path[BOOTSTRAP_PATH_CAP];
    Stage1Crate *discovered = NULL;
    size_t discovered_count = 0u;
    const size_t crate_count = sizeof(SUBSET29_CRATES) / sizeof(SUBSET29_CRATES[0]);
    const size_t task_count = crate_count + 4u; /* 29 crates + queue_mono + std_shim + sys_bridge + driver */
    ParallelCompileTask *tasks = NULL;
    const char *link_objs[33];
    const char *manifest_paths[31];
    uint8_t src_dig[32];
    uint8_t bin_dig[32];
    char bin_hex[65];
    char tip_hex[65];
    uint64_t compile_ms = UINT64_C(0);
    uint64_t link_t0;
    uint64_t link_ms;
    MbBootstrapHop hop0;
    size_t i;
    bool ok = false;

    (void)printf("\n=== Stage-1 Parallel Smoke (--subset-29): 29 Ready Real Crates + BZHC01 Attestation ===\n");

    if (!path_join2(sub_dir, sizeof(sub_dir), cfg->out_dir, "subset29") ||
        !path_join2(obj_dir, sizeof(obj_dir), sub_dir, "obj") ||
        !path_join2(rt_dir, sizeof(rt_dir), cfg->mblaze_dir, "runtime") ||
        !path_join2(std_shim_c, sizeof(std_shim_c), rt_dir, "mblaze_std_shim.c") ||
        !path_join2(sys_bridge_c, sizeof(sys_bridge_c), rt_dir, "mblaze_sys_bridge.c") ||
        !path_join3(driver_c, sizeof(driver_c), cfg->mblaze_dir, "tests", "link_real_crates_driver.c") ||
        !path_join2(qmono_rs, sizeof(qmono_rs), obj_dir, "queue_mono.rs") ||
        !path_join2_exe(live_bin, sizeof(live_bin), sub_dir, "subset29_live") ||
        !path_join2(hop_path, sizeof(hop_path), sub_dir, "bootstrap_chain.bzhc01")) {
        return false;
    }
    if (!os_mkdir_p(obj_dir)) {
        return false;
    }
    if (!os_is_file(driver_c)) {
        (void)fprintf(stderr, "error[subset29]: missing driver '%s'\n", driver_c);
        return false;
    }

    /* Prove full 86-crate Stage-1 blaze-bootstrap graph discovery live! */
    discovered = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(Stage1Crate));
    if (discovered == NULL) {
        return false;
    }
    if (os_is_file("crates/blaze-bootstrap/Cargo.toml")) {
        if (!discover_stage1_crates(mblaze_bin, "crates/blaze-bootstrap", discovered,
                                    BOOTSTRAP_MAX_CRATES, &discovered_count)) {
            goto cleanup;
        }
        (void)printf("  PASS [discover]: crates/blaze-bootstrap topological graph = %lu crates\n",
                     (unsigned long)discovered_count);
    }

    if (!write_queue_mono_rs(qmono_rs)) {
        goto cleanup;
    }

    tasks = (ParallelCompileTask *)calloc(task_count, sizeof(ParallelCompileTask));
    if (tasks == NULL) {
        goto cleanup;
    }

    for (i = 0u; i < crate_count; i += 1u) {
        ParallelCompileTask *t = &tasks[i];
        size_t a = 0u;
        size_t df;
        int n;

        (void)snprintf(t->label, sizeof(t->label), "%s", SUBSET29_CRATES[i].name);
        t->run_mblaze = true;
        n = snprintf(t->c_path, sizeof(t->c_path), "%s/%s.c", obj_dir, SUBSET29_CRATES[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->c_path)) { goto cleanup; }
        n = snprintf(t->o_path, sizeof(t->o_path), "%s/%s.o", obj_dir, SUBSET29_CRATES[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->o_path)) { goto cleanup; }

        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--lib";
        t->mblaze_argv[a++] = "--workspace";
        t->mblaze_argv[a++] = SUBSET29_CRATES[i].ws_dir;
        t->mblaze_argv[a++] = "-o";
        t->mblaze_argv[a++] = t->c_path;
        t->mblaze_argv[a] = NULL;

        for (df = 0u; df < SUBSET29_CRATES[i].dflag_count; df += 1u) {
            t->extra_cflags[t->extra_cflag_count++] = SUBSET29_CRATES[i].dflags[df];
        }
        link_objs[i] = t->o_path;
        manifest_paths[i] = SUBSET29_CRATES[i].src_path;
    }

    /* Task 29: monomorphized blaze-queue ArrayQueue<u64> live exercise */
    {
        ParallelCompileTask *t = &tasks[crate_count];
        size_t a = 0u;
        (void)snprintf(t->label, sizeof(t->label), "queue_mono");
        t->run_mblaze = true;
        if (!path_join2(t->c_path, sizeof(t->c_path), obj_dir, "queue_mono.c") ||
            !path_join2(t->o_path, sizeof(t->o_path), obj_dir, "queue_mono.o")) {
            goto cleanup;
        }
        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--lib";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_fixed=crates/blaze-fixed/src/lib.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_int=crates/blaze-int/src/lib.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_memchr=crates/blaze-memchr/src/lib.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_own=crates/blaze-own/src/lib.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_spin=crates/blaze-spin/src/lib.rs";
        t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_queue=crates/blaze-queue/src/lib.rs";
        t->mblaze_argv[a++] = qmono_rs;
        t->mblaze_argv[a++] = "-o";
        t->mblaze_argv[a++] = t->c_path;
        t->mblaze_argv[a] = NULL;
        link_objs[crate_count] = t->o_path;
    }

    /* Task 30: mblaze_std_shim.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 1u];
        (void)snprintf(t->label, sizeof(t->label), "mblaze_std_shim");
        t->run_mblaze = false;
        (void)snprintf(t->c_path, sizeof(t->c_path), "%s", std_shim_c);
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_std_shim.o")) { goto cleanup; }
        link_objs[crate_count + 1u] = t->o_path;
        manifest_paths[crate_count] = std_shim_c;
    }

    /* Task 31: mblaze_sys_bridge.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 2u];
        (void)snprintf(t->label, sizeof(t->label), "mblaze_sys_bridge");
        t->run_mblaze = false;
        (void)snprintf(t->c_path, sizeof(t->c_path), "%s", sys_bridge_c);
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_sys_bridge.o")) { goto cleanup; }
        link_objs[crate_count + 2u] = t->o_path;
        manifest_paths[crate_count + 1u] = sys_bridge_c;
    }

    /* Task 32: link_real_crates_driver.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 3u];
        (void)snprintf(t->label, sizeof(t->label), "link_real_crates_driver");
        t->run_mblaze = false;
        (void)snprintf(t->c_path, sizeof(t->c_path), "%s", driver_c);
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "driver.o")) { goto cleanup; }
        link_objs[crate_count + 3u] = t->o_path;
    }

    if (!hash_source_manifest(manifest_paths, crate_count + 2u, src_dig)) {
        goto cleanup;
    }

    if (!run_parallel_compile_tasks(cc, "-O2", rt_dir, cfg->sanitize, true,
                                    tasks, task_count, cfg->jobs, &compile_ms)) {
        goto cleanup;
    }

    link_t0 = os_mono_ms();
    {
        const char *link_flags[4];
        size_t lfc = 0u;
        if (cfg->sanitize && cc->family != CC_FAMILY_MSVC && cc->family != CC_FAMILY_TCC) {
            link_flags[lfc++] = "-fsanitize=address,undefined";
            link_flags[lfc++] = "-fno-sanitize-recover=all";
        }
        if (!cc_compile_ext(cc, "-O2", false, NULL, link_flags, lfc,
                            link_objs, task_count, live_bin)) {
            goto cleanup;
        }
    }
    link_ms = os_mono_ms() - link_t0;

    if (!sha256_file(live_bin, bin_dig, bin_hex)) {
        goto cleanup;
    }
    (void)printf("  PASS [parallel-29]: compiled 29/29 crates + 4 units in %lu ms (jobs=%u), linked in %lu ms\n"
                 "    binary: %s (sha256: %s)\n",
                 (unsigned long)compile_ms, cfg->jobs, (unsigned long)link_ms, live_bin, bin_hex);

    {
        const char *argv_run[2];
        int rc = -1;
        argv_run[0] = live_bin;
        argv_run[1] = NULL;
        if (!os_spawn(argv_run, false, NULL, 0u, NULL, &rc)) {
            (void)fprintf(stderr, "error[subset29]: live 29-crate executable failed (exit %d)\n", rc);
            goto cleanup;
        }
    }

    /* Emit & cryptographically verify canonical BZHC01 BootstrapHop Merkle attestation */
    memset(&hop0, 0, sizeof(hop0));
    hop0.hop_index = 0u;
    memset(hop0.prev_hop_hash, 0, MB_HOP_HASH_LEN);
    memcpy(hop0.compiler_hash, stage0_dig, MB_HOP_HASH_LEN);
    memcpy(hop0.source_tree_hash, src_dig, MB_HOP_HASH_LEN);
    memcpy(hop0.output_seed_hash, bin_dig, MB_HOP_HASH_LEN);
    memcpy(hop0.stage2_eq_3_hash, bin_dig, MB_HOP_HASH_LEN);
    if (!mb_hop_version_tag_from_cstr("mblaze-subset29-smoke", hop0.version_tag)) {
        goto cleanup;
    }
    if (!emit_and_verify_hop_chain(hop_path, &hop0, 1u, stage0_dig, tip_hex)) {
        goto cleanup;
    }

    ok = true;

cleanup:
    if (!cfg->keep_temp && tasks != NULL) {
        for (i = 0u; i < task_count; i += 1u) {
            if (tasks[i].run_mblaze) {
                os_remove_if_exists(tasks[i].c_path);
            }
            os_remove_if_exists(tasks[i].o_path);
        }
        os_remove_if_exists(qmono_rs);
    }
    free(tasks);
    free(discovered);
    return ok;
}

static bool run_stage_blaze_build(
    const BootstrapCfg *cfg,
    const char *stage_label,
    const char *driver_bin,
    const char *stage_subdir,
    char out_blaze_bin[BOOTSTRAP_PATH_CAP],
    uint8_t out_digest[32],
    char out_hex[65]
) {
    char dir[BOOTSTRAP_PATH_CAP];
    char jobs_str[32];
    const char *argv_build[10];
    int n;
    int rc = -1;

    (void)printf("\n=== %s: %s -> blaze-cli ===\n", stage_label, driver_bin);

    if (!path_join2(dir, sizeof(dir), cfg->out_dir, stage_subdir) ||
        !path_join2_exe(out_blaze_bin, BOOTSTRAP_PATH_CAP, dir, "blaze")) {
        return false;
    }
    if (!os_mkdir_p(dir)) {
        return false;
    }

    n = snprintf(jobs_str, sizeof(jobs_str), "%u", cfg->jobs);
    if (n < 0 || (size_t)n >= sizeof(jobs_str)) {
        return false;
    }

    argv_build[0] = driver_bin;
    argv_build[1] = "build";
    argv_build[2] = "--release";
    argv_build[3] = "-p";
    argv_build[4] = "blaze-cli";
    argv_build[5] = "--jobs";
    argv_build[6] = jobs_str;
    argv_build[7] = "-o";
    argv_build[8] = out_blaze_bin;
    argv_build[9] = NULL;

    if (!os_spawn(argv_build, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[%s]: '%s' failed building blaze-cli (exit %d)\n",
                      stage_label, driver_bin, rc);
        return false;
    }
    if (!os_is_file(out_blaze_bin)) {
        (void)fprintf(stderr, "error[%s]: expected output binary '%s' was not produced\n",
                      stage_label, out_blaze_bin);
        return false;
    }
    if (!sha256_file(out_blaze_bin, out_digest, out_hex)) {
        return false;
    }
    (void)printf("  built %s (sha256: %s)\n", out_blaze_bin, out_hex);
    return true;
}

/* =========================================================================
 * CLI Parsing & Entry Point
 * ========================================================================= */

static void print_usage(FILE *out) {
    (void)fprintf(out,
                  "blaze-bootstrap - Universal zero-dependency ISO C99 bootstrap driver\n"
                  "\n"
                  "Usage:\n"
                  "  bootstrap [options]\n"
                  "\n"
                  "Options:\n"
                  "  --help, -h         Show this help message\n"
                  "  --self-test        Verify built-in FIPS 180-4 SHA-256 + BLAKE3 vectors, build\n"
                  "                     Stage-0 mblaze, and run the full verify_stage0 smoke suite\n"
                  "  --smoke            Alias for --subset-29 (parallel 29-crate build + BZHC01)\n"
                  "  --subset-29        Discover 86-crate Stage-1 graph, compile & link all 29 ready\n"
                  "                     real Blaze crates in parallel, run live, and emit a verified\n"
                  "                     BZHC01 BootstrapHop Merkle attestation receipt\n"
                  "  --sanitize         Compile & link Stage-1 / --subset-29 with ASan + UBSan\n"
                  "  --stage0-only      Build and verify Stage-0 mblaze cleanly and stop\n"
                  "  --verify-stage0    Run the full tools/mblaze/tests/verify_stage0.c suite\n"
                  "  --verify-ddc       Build two independent Stage-0 mblaze binaries (cc1 -O0 vs\n"
                  "                     cc2 -O2) and prove bit-for-bit identical C99/obj outputs\n"
                  "  --mblaze-bin <p>   Reuse an existing Stage-0 mblaze binary instead of rebuilding\n"
                  "  --cc <compiler>    Override primary C99 compiler (default: $CC or auto)\n"
                  "  --cc1 <compiler>   Override DDC compiler 1 (default: primary --cc)\n"
                  "  --cc2 <compiler>   Override DDC compiler 2 (default: auto independent family)\n"
                  "  --out-dir <dir>    Bootstrap output directory (default: target/bootstrap)\n"
                  "  --jobs <N>         Parallelism for Stage 1/2/3 & --subset-29 (default: host CPUs)\n"
                  "  --keep-temp        Keep intermediate C/object/verifier temporary files\n");
}

static bool parse_positive_uint(const char *s, unsigned int *out) {
    unsigned long val = 0UL;
    size_t i;
    if (s == NULL || s[0] == '\0') {
        return false;
    }
    for (i = 0u; s[i] != '\0'; i += 1u) {
        if (s[i] < '0' || s[i] > '9') {
            return false;
        }
        val = val * 10UL + (unsigned long)(s[i] - '0');
        if (val > 1024UL) {
            return false;
        }
    }
    if (val == 0UL) {
        return false;
    }
    *out = (unsigned int)val;
    return true;
}

int main(int argc, char **argv) {
    BootstrapCfg cfg;
    CompilerInfo cc;
    CompilerInfo ddc_cc1;
    CompilerInfo ddc_cc2;
    char stage0_dir[BOOTSTRAP_PATH_CAP];
    char stage0_bin[BOOTSTRAP_PATH_CAP];
    uint8_t stage0_dig[32];
    char stage0_sha[65];
    char ddc_bin1[BOOTSTRAP_PATH_CAP];
    char ddc_bin2[BOOTSTRAP_PATH_CAP];
    char stage1_bin[BOOTSTRAP_PATH_CAP];
    uint8_t stage1_dig[32];
    uint8_t stage1_src_dig[32];
    char stage2_bin[BOOTSTRAP_PATH_CAP];
    char stage3_bin[BOOTSTRAP_PATH_CAP];
    uint8_t stage2_dig[32];
    uint8_t stage3_dig[32];
    char stage2_hex[65];
    char stage3_hex[65];
    char hop_chain_path[BOOTSTRAP_PATH_CAP];
    char tip_hex[65];
    int i;

    memset(&cfg, 0, sizeof(cfg));
    cfg.mblaze_dir = "tools/mblaze";
    cfg.out_dir = "target/bootstrap";
    cfg.jobs = os_default_jobs();
    ddc_bin1[0] = '\0';
    ddc_bin2[0] = '\0';

    for (i = 1; i < argc; i += 1) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return 0;
        }
        if (strcmp(arg, "--self-test") == 0) {
            cfg.self_test = true;
            continue;
        }
        if (strcmp(arg, "--smoke") == 0 || strcmp(arg, "--subset-29") == 0) {
            cfg.subset_29 = true;
            continue;
        }
        if (strcmp(arg, "--sanitize") == 0) {
            cfg.sanitize = true;
            continue;
        }
        if (strcmp(arg, "--stage0-only") == 0) {
            cfg.stage0_only = true;
            continue;
        }
        if (strcmp(arg, "--verify-stage0") == 0) {
            cfg.verify_stage0 = true;
            continue;
        }
        if (strcmp(arg, "--verify-ddc") == 0) {
            cfg.verify_ddc = true;
            continue;
        }
        if (strcmp(arg, "--keep-temp") == 0) {
            cfg.keep_temp = true;
            continue;
        }
        if (strcmp(arg, "--mblaze-bin") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "error[cli]: '--mblaze-bin' requires a binary path\n");
                return 2;
            }
            i += 1;
            cfg.mblaze_bin_override = argv[i];
            continue;
        }
        if (strcmp(arg, "--cc") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "error[cli]: '--cc' requires a compiler path or name\n");
                return 2;
            }
            i += 1;
            cfg.cc_override = argv[i];
            continue;
        }
        if (strcmp(arg, "--cc1") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "error[cli]: '--cc1' requires a compiler path or name\n");
                return 2;
            }
            i += 1;
            cfg.cc1_override = argv[i];
            continue;
        }
        if (strcmp(arg, "--cc2") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "error[cli]: '--cc2' requires a compiler path or name\n");
                return 2;
            }
            i += 1;
            cfg.cc2_override = argv[i];
            continue;
        }
        if (strcmp(arg, "--out-dir") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "error[cli]: '--out-dir' requires a directory path\n");
                return 2;
            }
            i += 1;
            cfg.out_dir = argv[i];
            continue;
        }
        if (strcmp(arg, "--jobs") == 0) {
            if (i + 1 >= argc || !parse_positive_uint(argv[i + 1], &cfg.jobs)) {
                (void)fprintf(stderr, "error[cli]: '--jobs' requires a positive integer (1..1024)\n");
                return 2;
            }
            i += 1;
            continue;
        }
        (void)fprintf(stderr, "error[cli]: unknown option '%s'\n", arg);
        print_usage(stderr);
        return 2;
    }

    (void)printf("=== Blaze Universal ISO C99 Bootstrap Driver ===\n");
    if (cfg.self_test) {
        (void)printf("\n=== Built-in FIPS 180-4 SHA-256 + BLAKE3 Self-Test ===\n");
    }
    if (!sha256_self_test(cfg.self_test)) {
        return 1;
    }
    if (!mb_blake3_self_test()) {
        (void)fprintf(stderr, "FATAL[blake3]: built-in BLAKE3 self-test failed\n");
        return 1;
    }

    if (!detect_primary_compiler(cfg.cc_override, &cc)) {
        return 1;
    }
    (void)printf("  C99 compiler : %s (%s) [%s]\n",
                 cc.bin, compiler_family_name(cc.family), cc.version_line);
    (void)printf("  Output dir   : %s\n", cfg.out_dir);
    (void)printf("  Jobs         : %u\n", cfg.jobs);

    if (!path_join2(stage0_dir, sizeof(stage0_dir), cfg.out_dir, "stage0") ||
        !path_join2_exe(stage0_bin, sizeof(stage0_bin), stage0_dir, "mblaze")) {
        (void)fprintf(stderr, "error[stage0]: output path too long\n");
        return 1;
    }
    if (!os_mkdir_p(stage0_dir)) {
        return 1;
    }

    (void)printf("\n=== Stage 0: C99 -> tools/mblaze ===\n");
    if (cfg.mblaze_bin_override != NULL && cfg.mblaze_bin_override[0] != '\0') {
        int n = snprintf(stage0_bin, sizeof(stage0_bin), "%s", cfg.mblaze_bin_override);
        if (n < 0 || (size_t)n >= sizeof(stage0_bin) || !os_is_file(stage0_bin)) {
            (void)fprintf(stderr, "error[stage0]: --mblaze-bin '%s' not found\n",
                          cfg.mblaze_bin_override);
            return 1;
        }
        if (!sha256_file(stage0_bin, stage0_dig, stage0_sha)) {
            return 1;
        }
        (void)printf("  using prebuilt %s (sha256: %s)\n", stage0_bin, stage0_sha);
    } else {
        if (!build_stage0_mblaze(&cfg, &cc, "-O2", stage0_bin, stage0_sha)) {
            return 1;
        }
        if (!sha256_file(stage0_bin, stage0_dig, NULL)) {
            return 1;
        }
        (void)printf("  built %s (sha256: %s)\n", stage0_bin, stage0_sha);
    }

    if (!run_stage0_smoke(&cfg, &cc, stage0_bin)) {
        return 1;
    }

    if (cfg.self_test || cfg.verify_stage0) {
        (void)printf("\n=== Stage-0 Verification Suite (verify_stage0) ===\n");
        if (!run_verify_stage0_suite(&cfg, &cc, stage0_bin)) {
            return 1;
        }
    }

    if (cfg.verify_ddc) {
        if (!detect_ddc_compilers(cfg.cc1_override, cfg.cc2_override, &cc, &ddc_cc1, &ddc_cc2)) {
            return 1;
        }
        if (!run_ddc_verification(&cfg, &ddc_cc1, &ddc_cc2, ddc_bin1, ddc_bin2)) {
            return 1;
        }
    }

    if (cfg.subset_29) {
        if (!run_subset29_smoke(&cfg, &cc, stage0_bin, stage0_dig)) {
            return 1;
        }
        (void)printf("\nSUBSET-29 SMOKE PASSED: 29/29 crates compiled in parallel, linked, executed live, and BZHC01 attested\n");
        return 0;
    }

    if (cfg.self_test) {
        (void)printf("\nSELF-TEST PASSED: SHA-256 + BLAKE3 NIST vectors + Stage-0 mblaze + verify_stage0 OK\n");
        return 0;
    }
    if (cfg.stage0_only) {
        (void)printf("\nSTAGE-0 COMPLETE: %s (sha256: %s)\n", stage0_bin, stage0_sha);
        return 0;
    }

    if (!run_stage1(&cfg, &cc, stage0_bin, cfg.verify_ddc ? ddc_bin2 : NULL,
                    stage1_bin, stage1_dig, stage1_src_dig)) {
        return 1;
    }
    if (!run_stage_blaze_build(&cfg, "Stage 2", stage1_bin, "stage2",
                               stage2_bin, stage2_dig, stage2_hex)) {
        return 1;
    }
    if (!run_stage_blaze_build(&cfg, "Stage 3", stage2_bin, "stage3",
                               stage3_bin, stage3_dig, stage3_hex)) {
        return 1;
    }

    (void)printf("\n=== Stage 3: Fixpoint Proof (sha256(stage2) == sha256(stage3)) ===\n");
    (void)printf("  stage2 (%s): %s\n", stage2_bin, stage2_hex);
    (void)printf("  stage3 (%s): %s\n", stage3_bin, stage3_hex);
    if (memcmp(stage2_dig, stage3_dig, 32u) != 0) {
        (void)fflush(stdout);
        (void)fprintf(stderr,
                      "FATAL[fixpoint]: Stage 2 and Stage 3 blaze binaries differ!\n"
                      "  stage2: %s\n"
                      "  stage3: %s\n",
                      stage2_hex, stage3_hex);
        return 1;
    }

    /* Emit & cryptographically verify full 2-hop BZHC01 BootstrapHop Merkle attestation:
     *   Hop 0: Stage 0 (mblaze) -> Stage 1 (blaze-bootstrap)
     *   Hop 1: Stage 1 (blaze-bootstrap) -> Stage 2 == Stage 3 (blaze-cli fixpoint) */
    if (!path_join2(hop_chain_path, sizeof(hop_chain_path), cfg.out_dir, "bootstrap_chain.bzhc01")) {
        return 1;
    }
    {
        MbBootstrapHop hops[2];
        uint8_t hop0_dig[MB_HOP_HASH_LEN];

        memset(hops, 0, sizeof(hops));
        hops[0].hop_index = 0u;
        memset(hops[0].prev_hop_hash, 0, MB_HOP_HASH_LEN);
        memcpy(hops[0].compiler_hash, stage0_dig, MB_HOP_HASH_LEN);
        memcpy(hops[0].source_tree_hash, stage1_src_dig, MB_HOP_HASH_LEN);
        memcpy(hops[0].output_seed_hash, stage1_dig, MB_HOP_HASH_LEN);
        memcpy(hops[0].stage2_eq_3_hash, stage2_dig, MB_HOP_HASH_LEN);
        if (!mb_hop_version_tag_from_cstr("stage0-to-stage1-mblaze", hops[0].version_tag) ||
            !mb_hop_digest(&hops[0], hop0_dig)) {
            return 1;
        }

        hops[1].hop_index = 1u;
        memcpy(hops[1].prev_hop_hash, hop0_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].compiler_hash, stage1_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].source_tree_hash, stage1_src_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].output_seed_hash, stage2_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].stage2_eq_3_hash, stage3_dig, MB_HOP_HASH_LEN);
        if (!mb_hop_version_tag_from_cstr("stage1-to-stage2eq3-fixpoint", hops[1].version_tag)) {
            return 1;
        }

        if (!emit_and_verify_hop_chain(hop_chain_path, hops, 2u, stage0_dig, tip_hex)) {
            return 1;
        }
    }

    (void)printf("FIXPOINT VERIFIED: sha256(stage2) == sha256(stage3) = %s\n", stage2_hex);
    return 0;
}
