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
#  if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#    undef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#  ifdef __APPLE__
#    ifndef _DARWIN_C_SOURCE
#      define _DARWIN_C_SOURCE
#    endif
#  endif
#endif

#if defined(_WIN32) && !defined(_WIN32_WINNT)
#  define _WIN32_WINNT 0x0600
#endif
#include <errno.h>
#include <stdarg.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <direct.h>
#  include <fcntl.h>
#  include <io.h>
#  include <sys/stat.h>
#  include <windows.h>
#  include <winioctl.h>
#else
#  include <dirent.h>
#  include <fcntl.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <sys/wait.h>
#  include <time.h>
#  include <unistd.h>
#endif

#include "src/process_pool.h"
#ifndef MBLAZE_BOOTSTRAP_EXTERNAL_PROCESS_POOL
#  include "src/process_pool.c"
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
/* The deepest Stage 1 crates need more than the default PE stack reserve. */
#define BOOTSTRAP_WINDOWS_STACK_RESERVE "67108864"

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
    while (len - i >= 64u) {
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

typedef enum PathKind {
    PATH_ERROR, PATH_MISSING, PATH_SPECIAL, PATH_REGULAR, PATH_LINK, PATH_DIRECTORY
} PathKind;

static PathKind path_kind(const char *path) {
#ifdef _WIN32
    DWORD attrs = GetFileAttributesA(path);
    if (attrs == INVALID_FILE_ATTRIBUTES) {
        DWORD err = GetLastError();
        return err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND
            ? PATH_MISSING : PATH_ERROR;
    }
    if ((attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0u) { return PATH_LINK; }
    if ((attrs & FILE_ATTRIBUTE_DEVICE) != 0u) { return PATH_SPECIAL; }
    return (attrs & FILE_ATTRIBUTE_DIRECTORY) != 0u ? PATH_DIRECTORY : PATH_REGULAR;
#else
    struct stat st;
    if (lstat(path, &st) != 0) { return errno == ENOENT ? PATH_MISSING : PATH_ERROR; }
    if (S_ISLNK(st.st_mode)) { return PATH_LINK; }
    if (S_ISDIR(st.st_mode)) { return PATH_DIRECTORY; }
    return S_ISREG(st.st_mode) ? PATH_REGULAR : PATH_SPECIAL;
#endif
}

#ifdef _WIN32
static bool regular_handle(HANDLE h) {
    BY_HANDLE_FILE_INFORMATION info;
    return GetFileType(h) == FILE_TYPE_DISK && GetFileInformationByHandle(h, &info) &&
           (info.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT |
                                     FILE_ATTRIBUTE_DEVICE)) == 0u;
}
#endif

/* Compiler aliases and resolved source links may follow the final component.
 * Check the opened object, even if a name changed after enumeration. */
static FILE *open_disk_file(const char *path, bool follow) {
    FILE *stream;
    int fd;
#ifdef _WIN32
    HANDLE h = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE |
                           FILE_SHARE_DELETE, NULL, OPEN_EXISTING,
                           follow ? 0u : FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        DWORD err = GetLastError();
        errno = err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND ? ENOENT : EACCES;
        return NULL;
    }
    if (!regular_handle(h)) {
        (void)CloseHandle(h);
        errno = EINVAL;
        return NULL;
    }
    fd = _open_osfhandle((intptr_t)h, _O_RDONLY | _O_BINARY | _O_NOINHERIT);
    if (fd < 0) { (void)CloseHandle(h); return NULL; }
    stream = _fdopen(fd, "rb");
    if (stream == NULL) { (void)_close(fd); }
#else
    struct stat st;
    if ((follow ? stat(path, &st) : lstat(path, &st)) != 0) { return NULL; }
    if (!S_ISREG(st.st_mode)) { errno = EINVAL; return NULL; }
    fd = open(path, O_RDONLY | O_NONBLOCK | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW));
    if (fd < 0) { return NULL; }
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        (void)close(fd);
        errno = EINVAL;
        return NULL;
    }
    stream = fdopen(fd, "rb");
    if (stream == NULL) { (void)close(fd); }
#endif
    return stream;
}

static FILE *open_regular(const char *path) {
    return open_disk_file(path, false);
}

static bool sha256_stream(FILE *f, const char *path, uint8_t digest_out[32], char hex_out[65]) {
    Sha256Ctx ctx;
    uint8_t buf[16384];

    if (f == NULL) {
        (void)fprintf(stderr, "error[sha256]: cannot open '%s': %s\n", path, strerror(errno));
        return false;
    }
    sha256_init(&ctx);
    for (;;) {
        size_t n = fread(buf, 1u, sizeof(buf), f);
        if (n > (UINT64_MAX - ctx.bit_len) / 8u) {
            (void)fprintf(stderr, "error[sha256]: file too large '%s'\n", path);
            (void)fclose(f);
            return false;
        }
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
    if (fclose(f) != 0) {
        (void)fprintf(stderr, "error[sha256]: close failed on '%s'\n", path);
        return false;
    }
    sha256_final(&ctx, digest_out);
    if (hex_out != NULL) {
        sha256_to_hex(digest_out, hex_out);
    }
    return true;
}

/* Binary receipts and DDC require the unmodified SHA-256 of file bytes. */
static bool sha256_file(const char *path, uint8_t digest_out[32], char hex_out[65]) {
    return sha256_stream(open_regular(path), path, digest_out, hex_out);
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

static bool format_text(char *buf, size_t cap, const char *fmt, ...) {
    va_list args;
    int n;
    va_start(args, fmt);
    n = vsnprintf(buf, cap, fmt, args);
    va_end(args);
    return n >= 0 && (size_t)n < cap;
}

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
    return path_kind(path) == PATH_REGULAR;
}

static bool os_is_dir(const char *path) {
    return path_kind(path) == PATH_DIRECTORY;
}

/* Resolve user-specified binaries locally, so PATH cannot select a different
 * program from the one whose bytes went into the receipt. */
static bool local_binary(char *out, size_t cap, const char *input) {
    bool bare = strchr(input, '/') == NULL;
#ifdef _WIN32
    bare = bare && strchr(input, '\\') == NULL && strchr(input, ':') == NULL;
#endif
    return format_text(out, cap, "%s%s", bare ? "./" : "", input) && os_is_file(out);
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

static bool path_separator(char c) {
#ifdef _WIN32
    return c == '/' || c == '\\';
#else
    return c == '/';
#endif
}

/* Both a trailing separator and a final dot force directory resolution. */
static size_t directory_name_length(const char *path) {
    size_t len = strlen(path);
    while (len > 1u) {
        if (path[len - 1u] == '.' && path_separator(path[len - 2u])) {
            --len;
            continue;
        }
        if (!path_separator(path[len - 1u])) { break; }
#ifdef _WIN32
        if (len == 3u && path[1] == ':') { break; }
#endif
        --len;
    }
    return len;
}

/* All directories created by the driver are rooted at --out-dir. */
static size_t output_root_length;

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
        if (path_separator(tmp[i])) {
            char saved = tmp[i];
#ifdef _WIN32
            if (i == 2u && tmp[1] == ':') {
                continue;
            }
#endif
            tmp[i] = '\0';
#ifndef _WIN32
            /* macOS /tmp and /var are aliases. Permit existing parent
             * directories, but validate the output root itself separately. */
            if (i < output_root_length && path_kind(tmp) == PATH_LINK) {
                struct stat parent;
                if (stat(tmp, &parent) == 0 && S_ISDIR(parent.st_mode)) {
                    tmp[i] = saved;
                    continue;
                }
            }
#endif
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

/* The stage files, compiler logs and receipts share the cache's output
 * directory. Serialize whole invocations, including --no-cache and DDC.
 * Never unlink this file: waiters must keep locking the same inode. */
#ifdef _WIN32
static HANDLE output_lock_handle = INVALID_HANDLE_VALUE;

static void release_output_lock(void) {
    (void)CloseHandle(output_lock_handle);
    output_lock_handle = INVALID_HANDLE_VALUE;
}

static bool lock_output_dir(const char *dir) {
    char path[BOOTSTRAP_PATH_CAP];
    OVERLAPPED offset;
    if (!path_join2(path, sizeof(path), dir, ".bootstrap.lock")) { return false; }
    output_lock_handle = CreateFileA(path, GENERIC_READ | GENERIC_WRITE,
                                     FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_ALWAYS,
                                     FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    memset(&offset, 0, sizeof(offset));
    if (output_lock_handle == INVALID_HANDLE_VALUE || !regular_handle(output_lock_handle) ||
        !LockFileEx(output_lock_handle, LOCKFILE_EXCLUSIVE_LOCK, 0u, 1u, 0u, &offset) ||
        atexit(release_output_lock) != 0) {
        if (output_lock_handle != INVALID_HANDLE_VALUE) { release_output_lock(); }
        return false;
    }
    return true;
}
#else
static int output_lock_fd = -1;

static void release_output_lock(void) {
    (void)close(output_lock_fd);
    output_lock_fd = -1;
}

static bool lock_output_dir(const char *dir) {
    char path[BOOTSTRAP_PATH_CAP];
    struct flock lock;
    struct stat st;
    int rc;
    if (!path_join2(path, sizeof(path), dir, ".bootstrap.lock")) { return false; }
    output_lock_fd = open(path, O_CREAT | O_RDWR | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600);
    if (output_lock_fd < 0) { return false; }
    if (fstat(output_lock_fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        release_output_lock();
        return false;
    }
    memset(&lock, 0, sizeof(lock));
    lock.l_type = F_WRLCK;
    lock.l_whence = SEEK_SET;
    do { rc = fcntl(output_lock_fd, F_SETLKW, &lock); } while (rc < 0 && errno == EINTR);
    if (rc < 0 || atexit(release_output_lock) != 0) {
        release_output_lock();
        return false;
    }
    return true;
}
#endif

/* File cleanup must never remove a directory, even if the name changed
 * between inspection and unlink. */
static bool clear_stage_output(const char *path) {
#ifdef _WIN32
    int rc = _unlink(path);
#else
    int rc = unlink(path);
#endif
    if (rc != 0 && errno != ENOENT) {
        (void)fprintf(stderr, "error[fs]: failed removing file '%s': %s\n", path, strerror(errno));
        return false;
    }
    return true;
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

static bool file_contains_substr(const char *path, const char *needle, bool *found) {
    FILE *f = open_regular(path);
    long sz;
    size_t len;
    char *buf;
    size_t nread;
    bool ok;

    if (f == NULL) {
        return false;
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        return false;
    }
    sz = ftell(f);
    if (sz < 0L || sz > 64L * 1024L * 1024L || fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        return false;
    }
    len = (size_t)sz;
    buf = (char *)malloc(len + 1u);
    if (buf == NULL) {
        (void)fclose(f);
        return false;
    }
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    ok = nread == len && ferror(f) == 0 && memchr(buf, '\0', len) == NULL;
    if (fclose(f) != 0) { ok = false; }
    buf[nread] = '\0';
    *found = ok && strstr(buf, needle) != NULL;
    free(buf);
    return ok;
}

#ifdef _WIN32

static bool win32_append_quoted(char *dst, size_t cap, size_t *pos, const char *arg) {
    size_t i;
    bool need_quotes = (arg[0] == '\0');

    /* Bound the slash doubling as well as the command buffer writes. */
    if (*pos >= cap || strlen(arg) >= cap - *pos) { return false; }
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
        if (alen >= cap - *pos) { return false; }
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

static bool os_spawn_capture(
    const char *const *argv,
    bool quiet,
    char *capture_buf,
    size_t capture_cap,
    size_t *capture_len,
    int *out_exit_code,
    bool capture_stderr,
    const char *stderr_path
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
    bool read_ok = true;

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

    if (!SetEnvironmentVariableA("SOURCE_DATE_EPOCH", "0")) {
        free(cmdline);
        return false;
    }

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
        if (!SetHandleInformation(pipe_r, HANDLE_FLAG_INHERIT, 0u)) {
            (void)CloseHandle(pipe_r);
            (void)CloseHandle(pipe_w);
            free(cmdline);
            return false;
        }
        si.dwFlags |= STARTF_USESTDHANDLES;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = pipe_w;
        si.hStdError = capture_stderr ? pipe_w : GetStdHandle(STD_ERROR_HANDLE);
    } else if (quiet && stderr_path == NULL) {
        SECURITY_ATTRIBUTES sa;
        sa.nLength = (DWORD)sizeof(sa);
        sa.lpSecurityDescriptor = NULL;
        sa.bInheritHandle = TRUE;
        nul_h = CreateFileA("NUL", GENERIC_WRITE, FILE_SHARE_WRITE, &sa, OPEN_EXISTING,
                            FILE_ATTRIBUTE_NORMAL, NULL);
        if (nul_h == INVALID_HANDLE_VALUE) {
            free(cmdline);
            return false;
        }
        si.dwFlags |= STARTF_USESTDHANDLES;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = nul_h;
        si.hStdError = nul_h;
    }

    if (stderr_path != NULL) {
        SECURITY_ATTRIBUTES sa;
        sa.nLength = (DWORD)sizeof(sa);
        sa.lpSecurityDescriptor = NULL;
        sa.bInheritHandle = TRUE;
        nul_h = CreateFileA(stderr_path, GENERIC_WRITE, FILE_SHARE_READ, &sa, OPEN_ALWAYS,
                            FILE_FLAG_OPEN_REPARSE_POINT, NULL);
        if (nul_h == INVALID_HANDLE_VALUE || !regular_handle(nul_h) || !SetEndOfFile(nul_h)) {
            if (nul_h != INVALID_HANDLE_VALUE) { (void)CloseHandle(nul_h); }
            if (pipe_r != NULL) { (void)CloseHandle(pipe_r); }
            if (pipe_w != NULL) { (void)CloseHandle(pipe_w); }
            (void)fprintf(stderr, "error[spawn]: cannot create regular log '%s'\n", stderr_path);
            free(cmdline);
            return false;
        }
        si.dwFlags |= STARTF_USESTDHANDLES;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = pipe_w != NULL ? pipe_w : nul_h;
        si.hStdError = nul_h;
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
            if (!ReadFile(pipe_r, tmp, (DWORD)sizeof(tmp), &got, NULL)) {
                read_ok = GetLastError() == ERROR_BROKEN_PIPE;
                break;
            }
            if (got == 0u) { break; }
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

    if (WaitForSingleObject(pi.hProcess, INFINITE) != WAIT_OBJECT_0 ||
        !GetExitCodeProcess(pi.hProcess, &exit_code)) { read_ok = false; }
    (void)CloseHandle(pi.hThread);
    (void)CloseHandle(pi.hProcess);

    if (!read_ok || exit_code > (DWORD)INT_MAX) { return false; }
    if (out_exit_code != NULL) {
        *out_exit_code = (int)exit_code;
    }
    return exit_code == 0u;
}

#else

static int spawn_redirect(int fd, int target) {
    int result;
    do { result = dup2(fd, target); } while (result < 0 && errno == EINTR);
    return result;
}

static bool os_spawn_capture(
    const char *const *argv,
    bool quiet,
    char *capture_buf,
    size_t capture_cap,
    size_t *capture_len,
    int *out_exit_code,
    bool capture_stderr,
    const char *stderr_path
) {
    int pipefd[2];
    bool use_pipe = (capture_buf != NULL && capture_cap > 0u);
    bool read_ok = true;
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
            if (spawn_redirect(pipefd[1], STDOUT_FILENO) < 0 ||
                (capture_stderr && spawn_redirect(pipefd[1], STDERR_FILENO) < 0)) {
                _exit(126);
            }
            if (pipefd[1] != STDOUT_FILENO && (!capture_stderr || pipefd[1] != STDERR_FILENO)) {
                (void)close(pipefd[1]);
            }
        }
        if (stderr_path != NULL) {
            struct stat st;
            int log_fd = open(stderr_path, O_WRONLY | O_CREAT | O_NOFOLLOW | O_NONBLOCK, 0666);
            if (log_fd < 0 || fstat(log_fd, &st) != 0 || !S_ISREG(st.st_mode)) {
                (void)fprintf(stderr, "error[spawn]: cannot open regular log '%s'\n", stderr_path);
                _exit(126);
            }
            if (ftruncate(log_fd, 0) != 0 ||
                (!use_pipe && spawn_redirect(log_fd, STDOUT_FILENO) < 0) ||
                spawn_redirect(log_fd, STDERR_FILENO) < 0) {
                (void)fprintf(stderr, "error[spawn]: cannot redirect log '%s': %s\n",
                              stderr_path, strerror(errno));
                _exit(126);
            }
            if (log_fd != STDOUT_FILENO && log_fd != STDERR_FILENO) {
                (void)close(log_fd);
            }
        } else if (!use_pipe && quiet) {
            int devnull = open("/dev/null", O_WRONLY);
            if (devnull < 0 || spawn_redirect(devnull, STDOUT_FILENO) < 0 ||
                spawn_redirect(devnull, STDERR_FILENO) < 0) { _exit(126); }
            if (devnull != STDOUT_FILENO && devnull != STDERR_FILENO) { (void)close(devnull); }
        }

        if (setenv("SOURCE_DATE_EPOCH", "0", 1) != 0) { _exit(126); }

        while (argv[i] != NULL && i + 1u < BOOTSTRAP_MAX_ARGV) {
            /* execvp takes mutable pointers but does not modify the strings. */
            exec_argv[i] = (char *)argv[i];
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
                (void)fprintf(stderr, "error[spawn]: read failed: %s\n", strerror(errno));
                read_ok = false;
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

    if (!read_ok) { return false; }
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

static bool os_spawn(
    const char *const *argv,
    bool quiet,
    char *capture_buf,
    size_t capture_cap,
    size_t *capture_len,
    int *out_exit_code
) {
    return os_spawn_capture(argv, quiet, capture_buf, capture_cap, capture_len, out_exit_code,
                            true, NULL);
}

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
    char bin[BOOTSTRAP_PATH_CAP];
    char version_line[1024];
    CompilerFamily family;
    bool available;
#ifdef _WIN32
    bool clang_msvc_target;
#endif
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

static void probe_compiler(const char *bin, CompilerInfo *out) {
    char cap[4096];
    size_t start, len;
    int rc = -1;
    bool ok = false;

    memset(out, 0, sizeof(*out));
    if (bin == NULL || bin[0] == '\0' || strlen(bin) >= sizeof(out->bin)) {
        return;
    }
    memcpy(out->bin, bin, strlen(bin) + 1u);

#ifdef _WIN32
    const char *base = bin + strlen(bin);
    while (base > bin && base[-1] != '/' && base[-1] != '\\') { --base; }
    if (_stricmp(base, "cl") == 0 || _stricmp(base, "cl.exe") == 0) {
        const char *argv_cl[2];
        argv_cl[0] = bin;
        argv_cl[1] = NULL;
        (void)os_spawn(argv_cl, false, cap, sizeof(cap), NULL, &rc);
        if (rc >= 0 && contains_ci(cap, "microsoft")) {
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

    start = strspn(cap, "\r\n");
    len = strcspn(cap + start, "\r\n");
    if (len >= sizeof(out->version_line) || start + len == sizeof(cap) - 1u) {
        (void)fprintf(stderr, "error[cc]: version line too long for '%s'\n", bin);
        return;
    }
    memcpy(out->version_line, cap + start, len);
    out->version_line[len] = '\0';
    out->available = true;
    if (contains_ci(out->version_line, "clang")) {
        out->family = CC_FAMILY_CLANG;
#ifdef _WIN32
        out->clang_msvc_target = contains_ci(cap, "windows-msvc");
#endif
    } else if (contains_ci(out->version_line, "tinycc") || contains_ci(out->version_line, "tcc")) {
        out->family = CC_FAMILY_TCC;
    } else if (contains_ci(out->version_line, "gcc") ||
               contains_ci(cap, "free software foundation")) {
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
#if defined(_WIN32) && (defined(__aarch64__) || defined(_M_ARM64))
            /* Prefer the native GNU ABI even when an MSVC-targeting clang is on PATH. */
            "aarch64-w64-mingw32-clang.exe",
#endif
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

typedef struct SourcePaths {
    const char **files;
    size_t count;
    size_t capacity;
} SourcePaths;

/* Directory identity is local to this walk. Never include machine-local
 * inode numbers in a source digest. */
#ifdef _WIN32
typedef BY_HANDLE_FILE_INFORMATION DirectoryInfo;
static bool directory_info(const char *path, DirectoryInfo *info) {
    HANDLE h = CreateFileA(path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS |
                           FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    BOOL ok;
    if (h == INVALID_HANDLE_VALUE) { return false; }
    ok = GetFileInformationByHandle(h, info);
    return CloseHandle(h) != 0 && ok != 0 &&
           (info->dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT))
               == FILE_ATTRIBUTE_DIRECTORY;
}
static bool same_directory(const DirectoryInfo *a, const DirectoryInfo *b) {
    return a->dwVolumeSerialNumber == b->dwVolumeSerialNumber &&
           a->nFileIndexHigh == b->nFileIndexHigh && a->nFileIndexLow == b->nFileIndexLow;
}
#else
typedef struct stat DirectoryInfo;
static bool directory_info(const char *path, DirectoryInfo *info) {
    return lstat(path, info) == 0 && S_ISDIR(info->st_mode);
}
static bool same_directory(const DirectoryInfo *a, const DirectoryInfo *b) {
    return a->st_dev == b->st_dev && a->st_ino == b->st_ino;
}
#endif

static DirectoryInfo output_dir_info;
static bool output_dir_known;

typedef struct SourceAncestor {
    DirectoryInfo info;
    const struct SourceAncestor *parent;
} SourceAncestor;

static bool walk_source_paths(SourcePaths *paths, const char *path, const SourceAncestor *parent) {
    PathKind kind = path_kind(path);
    bool directory = kind == PATH_DIRECTORY;
    if (!directory && kind != PATH_REGULAR && kind != PATH_LINK) {
        (void)fprintf(stderr, "error[sources]: %s '%s'\n",
                      kind == PATH_SPECIAL ? "unsupported special file" : "cannot inspect", path);
        return false;
    }
    if (!directory) {
        char *copy;
        if (paths->count == paths->capacity) {
            size_t cap = paths->capacity == 0u ? 128u : paths->capacity * 2u;
            const char **more;
            if (cap <= paths->capacity || cap > SIZE_MAX / sizeof(*more)) { return false; }
            more = (const char **)realloc(paths->files, cap * sizeof(*more));
            if (more == NULL) { return false; }
            paths->files = more;
            paths->capacity = cap;
        }
        copy = (char *)malloc(strlen(path) + 1u);
        if (copy == NULL) { return false; }
        paths->files[paths->count++] = strcpy(copy, path);
        return true;
    } else {
        bool ok = true;
        char child[BOOTSTRAP_PATH_CAP];
        SourceAncestor current;
        const SourceAncestor *ancestor;
        size_t depth = 0u;
        current.parent = parent;
        if (!directory_info(path, &current.info)) { return false; }
        if (output_dir_known && same_directory(&current.info, &output_dir_info)) {
            (void)fprintf(stderr, "error[sources]: --out-dir overlaps consumed source tree at '%s'\n", path);
            return false;
        }
        for (ancestor = parent; ancestor != NULL; ancestor = ancestor->parent) {
            if (same_directory(&ancestor->info, &current.info) || ++depth >= 128u) {
                (void)fprintf(stderr, "error[sources]: directory cycle or excessive depth at '%s'\n", path);
                return false;
            }
        }
#ifdef _WIN32
        WIN32_FIND_DATAA entry;
        HANDLE dir;
        if (!path_join2(child, sizeof(child), path, "*")) { return false; }
        dir = FindFirstFileA(child, &entry);
        if (dir == INVALID_HANDLE_VALUE) { return GetLastError() == ERROR_FILE_NOT_FOUND; }
#else
        int fd = open(path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        DIR *dir;
        struct stat opened;
        if (fd < 0) { return false; }
        if (fstat(fd, &opened) != 0 || !same_directory(&opened, &current.info)) {
            (void)close(fd);
            return false;
        }
        dir = fdopendir(fd);
        if (dir == NULL) { (void)close(fd); return false; }
#endif
        for (;;) {
#ifdef _WIN32
            const char *name = entry.cFileName;
#else
            struct dirent *entry;
            const char *name;
            errno = 0;
            entry = readdir(dir);
            if (entry == NULL) { ok = errno == 0; break; }
            name = entry->d_name;
#endif
            if (strcmp(name, ".") != 0 && strcmp(name, "..") != 0 &&
                (!path_join2(child, sizeof(child), path, name) ||
                 !walk_source_paths(paths, child, &current))) {
                (void)fprintf(stderr, "error[sources]: cannot collect %s/%s\n", path, name);
                ok = false;
                break;
            }
#ifdef _WIN32
            if (!FindNextFileA(dir, &entry)) { ok = GetLastError() == ERROR_NO_MORE_FILES; break; }
#endif
        }
#ifdef _WIN32
        if (FindClose(dir) == 0) { ok = false; }
#else
        if (closedir(dir) != 0) { ok = false; }
#endif
        return ok;
    }
}

static bool collect_source_paths(SourcePaths *paths, const char *path) {
    char root[BOOTSTRAP_PATH_CAP];
    size_t len = directory_name_length(path);
    if (len == 0u || len >= sizeof(root)) { return false; }
    memcpy(root, path, len);
    root[len] = '\0';
    return walk_source_paths(paths, root, NULL);
}

static int source_path_cmp(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

#include "bootstrap_cache.inc"

typedef struct ObjectCache {
    const char *out_dir;
    const Sha256Ctx *base;
    bool hit;
    bool error;
} ObjectCache;

static uint64_t elapsed_ms_since(uint64_t start) {
    uint64_t now = os_mono_ms();
    return start != 0u && now >= start ? now - start : UINT64_C(0);
}

static bool cc_compile_logged(
    const CompilerInfo *cc,
    const char *opt_flag,
    bool compile_only,
    const char *include_dir,
    const char *const *extra_flags,
    size_t extra_flag_count,
    const char *const *sources,
    size_t source_count,
    const char *out_path,
    const char *log_path,
    ObjectCache *cache
) {
    char key[65];
    const char *argv[BOOTSTRAP_MAX_ARGV];
    char inc_arg[BOOTSTRAP_PATH_CAP + 4u];
    char msvc_out[BOOTSTRAP_PATH_CAP + 8u];
    char msvc_obj_dir[BOOTSTRAP_PATH_CAP + 8u];
    size_t argc = 0u;
    size_t i;
    int rc = -1;

    /* Reserve the fixed arguments, including the terminator, before copying
     * either variable-length list. Windows Clang links with three extra flags. */
    if (source_count == 0u || source_count > BOOTSTRAP_MAX_ARGV - 11u ||
        extra_flag_count > BOOTSTRAP_MAX_ARGV - 11u - source_count) {
        (void)fprintf(stderr, "error[cc]: invalid argument count for '%s'\n", out_path);
        if (cache != NULL) { cache->error = true; }
        return false;
    }
    if (cc->family == CC_FAMILY_MSVC) {
        int n;
        argv[argc++] = cc->bin;
        argv[argc++] = "/nologo";
        /* /TC would also treat .o linker inputs as C sources. */
        if (compile_only) { argv[argc++] = "/TC"; }
        argv[argc++] = "/Zc:preprocessor";
        argv[argc++] = (strcmp(opt_flag, "-O0") == 0) ? "/Od" : "/O2";
        if (compile_only) {
            argv[argc++] = "/c";
            n = snprintf(msvc_out, sizeof(msvc_out), "/Fo%s", out_path);
        } else {
            /* /Fe only moves the binary. Keep cl's intermediate objects beside it. */
            const char *slash = strrchr(out_path, '/');
            const char *backslash = strrchr(out_path, '\\');
            if (backslash != NULL && (slash == NULL || backslash > slash)) { slash = backslash; }
            if (slash != NULL) {
                n = snprintf(msvc_obj_dir, sizeof(msvc_obj_dir), "/Fo%.*s\\",
                             (int)(slash - out_path), out_path);
                if (n < 0 || (size_t)n >= sizeof(msvc_obj_dir)) { return false; }
                argv[argc++] = msvc_obj_dir;
            }
            n = snprintf(msvc_out, sizeof(msvc_out), "/Fe%s", out_path);
        }
        if (n < 0 || (size_t)n >= sizeof(msvc_out)) { return false; }
        argv[argc++] = msvc_out;
        if (include_dir != NULL && include_dir[0] != '\0') {
            n = snprintf(inc_arg, sizeof(inc_arg), "/I%s", include_dir);
            if (n < 0 || (size_t)n >= sizeof(inc_arg)) { return false; }
            argv[argc++] = inc_arg;
        }
        for (i = 0u; i < extra_flag_count; i += 1u) {
            argv[argc++] = extra_flags[i];
        }
        for (i = 0u; i < source_count; i += 1u) {
            argv[argc++] = sources[i];
        }
        if (!compile_only) {
            argv[argc++] = "/link";
            argv[argc++] = "/STACK:" BOOTSTRAP_WINDOWS_STACK_RESERVE;
        }
        argv[argc] = NULL;
    } else {
        argv[argc++] = cc->bin;
        if (cc->family != CC_FAMILY_TCC) {
            argv[argc++] = "-std=c99";
        }
        argv[argc++] = opt_flag;
        for (i = 0u; i < extra_flag_count; i += 1u) {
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
            argv[argc++] = sources[i];
        }
#ifdef _WIN32
        if (!compile_only && cc->clang_msvc_target) {
            argv[argc++] = "-Wl,/STACK:" BOOTSTRAP_WINDOWS_STACK_RESERVE;
            argv[argc++] = "-Wl,/DEFAULTLIB:bcrypt.lib";
            argv[argc++] = "-Wl,/DEFAULTLIB:synchronization.lib";
        } else if (!compile_only && (cc->family == CC_FAMILY_CLANG || cc->family == CC_FAMILY_GCC)) {
            argv[argc++] = "-Wl,--stack," BOOTSTRAP_WINDOWS_STACK_RESERVE;
            /* GNU-style linkers need the Windows bridge's imports after the objects. */
            argv[argc++] = "-lbcrypt";
            argv[argc++] = "-lsynchronization";
        }
#else
        if (!compile_only) { argv[argc++] = "-lm"; }
#endif
        argv[argc++] = "-o";
        argv[argc++] = out_path;
        argv[argc] = NULL;
    }

    /* Derive the key from the very argv that will be executed. */
    if (cache != NULL && cache->out_dir != NULL) {
        if (!compile_only || source_count != 1u ||
            !cache_obj_key(cache->base, argv, sources[0], out_path, log_path, &rc, key) ||
            !cache_restore(cache->out_dir, "o", key, out_path, &cache->hit)) {
            cache->error = rc <= 0 || rc >= 126;
            if (cache->error) {
                (void)fprintf(stderr, "error[cache]: cannot prepare '%s' (exit %d)\n", out_path, rc);
            }
            return false;
        }
        if (cache->hit) { return true; }
    }
    if (!os_spawn_capture(argv, false, NULL, 0u, NULL, &rc, false, log_path)) {
        if (cache != NULL && (rc <= 0 || rc >= 126)) { cache->error = true; }
        if (log_path == NULL || (cache != NULL && cache->error)) {
            (void)fprintf(stderr, "error[cc]: compiler '%s' failed (exit %d) building '%s'\n",
                          cc->bin, rc, out_path);
        }
        return false;
    }
    if (cache != NULL && cache->out_dir != NULL) {
        char verified[65];
        /* Keep the compiler's native C input mode on every host. Recheck
         * its full preprocessed input before publishing, preserving cc_log. */
        if (!cache_obj_key(cache->base, argv, sources[0], out_path, NULL, &rc, verified) ||
            strcmp(verified, key) != 0) {
            (void)fprintf(stderr, "error[cache]: inputs changed or unreadable compiling '%s'\n",
                          sources[0]);
            cache->error = true;
            return false;
        }
        if (!cache_publish(cache->out_dir, "o", key, out_path)) {
            cache->error = true;
            return false;
        }
    }
    return true;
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
    return cc_compile_logged(cc, opt_flag, compile_only, include_dir, extra_flags,
                             extra_flag_count, sources, source_count, out_path, NULL, NULL);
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
    size_t i;
    for (i = 0u; i < source_count; ++i) {
        if (!os_is_file(sources[i])) {
            (void)fprintf(stderr, "error[cc]: expected regular input '%s'\n", sources[i]);
            return false;
        }
    }
    if (!clear_stage_output(out_path) ||
        !cc_compile_ext(cc, opt_flag, compile_only, include_dir, NULL, 0u,
                        sources, source_count, out_path)) { return false; }
    if (!os_is_file(out_path)) {
        (void)fprintf(stderr, "error[cc]: expected regular compiler output '%s'\n", out_path);
        return false;
    }
    return true;
}

/* =========================================================================
 * Bootstrap Configuration & Stage-0 Source Resolution
 * ========================================================================= */

typedef struct BootstrapCfg {
    const char *mblaze_dir;
    const char *mblaze_bin_override;
    const char *stage1_bin_override;
    const char *out_dir;
    const char *cc_override;
    const char *cc1_override;
    const char *cc2_override;
    unsigned int jobs;
    bool self_test;
    bool stage0_only;
    bool verify_stage0;
    bool verify_ddc;
    bool no_cache;
    bool subset_29;
    bool stage1_live;
    bool stage1_link;
    bool stage2_smoke;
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
        "process_pool.c",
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
        for (ci = 0u; ci < core_count; ci += 1u) {
            if (!file_contains_substr(paths[ci], OPTIONAL_MODS[i].header_inc, &referenced)) {
                (void)fprintf(stderr, "error[stage0]: cannot inspect '%s'\n", paths[ci]);
                return false;
            }
            if (referenced) { break; }
        }
        if (referenced) {
            if (!os_is_file(cand)) {
                (void)fprintf(stderr, "error[stage0]: expected regular source '%s'\n", cand);
                return false;
            }
            if (count >= max_paths) { return false; }
            memcpy(paths[count], cand, strlen(cand) + 1u);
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
    uint8_t digest[32],
    char out_sha_hex[65]
) {
    char src_storage[16][BOOTSTRAP_PATH_CAP];
    const char *src_ptrs[16];
    size_t src_count = 0u;
    size_t i;
    if (!collect_mblaze_sources(cfg->mblaze_dir, src_storage, 16u, &src_count)) {
        return false;
    }
    for (i = 0u; i < src_count; i += 1u) {
        src_ptrs[i] = src_storage[i];
    }

    if (!cc_compile(cc, opt_flag, false, NULL, src_ptrs, src_count, out_bin)) {
        return false;
    }
    return sha256_file(out_bin, digest, out_sha_hex);
}

/* =========================================================================
 * Stage-0 Smoke & Full verify_stage0 Suite
 * ========================================================================= */

static const char EXPECTED_HELLO[] = "hello from mblaze!\nanswer = 42, ok = true\n";

static bool matches_hello(const char *output, size_t len) {
    size_t i, pos = 0u;
    for (i = 0u; i < sizeof(EXPECTED_HELLO) - 1u; ++i) {
        if (EXPECTED_HELLO[i] == '\n' && pos < len && output[pos] == '\r') { ++pos; }
        if (pos == len || output[pos++] != EXPECTED_HELLO[i]) { return false; }
    }
    return pos == len;
}

static bool run_stage0_smoke(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *mblaze_bin
) {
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
    if (!os_is_file(hello_rs)) {
        (void)fprintf(stderr, "error[stage0-smoke]: expected regular input '%s'\n", hello_rs);
        return false;
    }
    if (!os_mkdir_p(tmp_dir) || !clear_stage_output(c_a) || !clear_stage_output(c_b)) {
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
        if (!os_spawn_capture(argv_run, false, stdout_buf, sizeof(stdout_buf), &stdout_len,
                              &rc, false, NULL)) {
            (void)fprintf(stderr, "error[stage0-smoke]: hello binary failed (exit %d)\n", rc);
            goto cleanup;
        }
    }

    if (!matches_hello(stdout_buf, stdout_len)) {
        (void)fprintf(stderr,
                      "FATAL[stage0-smoke]: unexpected output from 01_hello.rs\n"
                      "  expected: %s  actual  : %s",
                      EXPECTED_HELLO, stdout_buf);
        goto cleanup;
    }

    (void)printf("  PASS [stage0:smoke] 01_hello.rs deterministic C99 (sha256: %s)\n", hex_a);
    ok = true;

cleanup:
    if (!cfg->keep_temp) {
        (void)clear_stage_output(c_a);
        (void)clear_stage_output(c_b);
        (void)clear_stage_output(hello_bin);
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
    char jobs[16];
    const char *argv_run[8];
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
    if (!cc_compile(cc, "-O2", false, NULL, srcs, 1u, verify_bin)) { goto cleanup; }

    argv_run[0] = verify_bin;
    argv_run[1] = "--ladder";
    argv_run[2] = mblaze_bin;
    argv_run[3] = cfg->mblaze_dir;
    argv_run[4] = cc->bin;
    if (!format_text(jobs, sizeof(jobs), "%u", cfg->jobs > 64u ? 64u : cfg->jobs)) {
        goto cleanup;
    }
    argv_run[5] = "--jobs";
    argv_run[6] = jobs;
    argv_run[7] = NULL;

    if (!os_spawn(argv_run, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[verify-stage0]: verify_stage0 failed (exit %d)\n", rc);
        goto cleanup;
    }
    ok = true;

cleanup:
    if (!cfg->keep_temp) {
        (void)clear_stage_output(verify_bin);
    }
    return ok;
}

/* =========================================================================
 * Diverse Double-Compiling (DDC) Verification
 * ========================================================================= */

typedef struct DdcTarget {
    const char *label;
    const char *path; /* Fixture relative to mblaze, or workspace package directory. */
    enum { DDC_HELLO, DDC_WAVEE, DDC_LIBRARY } kind;
} DdcTarget;

static const DdcTarget DDC_TARGETS[] = {
    { "01_hello",            "tests/01_hello.rs",                  DDC_HELLO },
    { "18_live_real_crates", "tests/18_wavee_live_real_crates.rs", DDC_WAVEE },
    { "blaze-fixed",         "crates/blaze-fixed",                 DDC_LIBRARY },
    { "edition",             "crates/edition",                     DDC_LIBRARY },
    { "blaze-unicode",       "crates/blaze-unicode",               DDC_LIBRARY },
    { "blaze-phf",           "crates/blaze-phf",                   DDC_LIBRARY },
    { "blaze-int",           "crates/blaze-int",                   DDC_LIBRARY },
    { "rustc_lexer",         "crates/rustc_lexer",                 DDC_LIBRARY }
};

static bool transpile_ddc_target(
    const char *mblaze_bin,
    const DdcTarget *t,
    const char *mblaze_dir,
    const char *out_c
) {
    const char *argv[BOOTSTRAP_MAX_ARGV];
    char fixture[BOOTSTRAP_PATH_CAP];
    size_t argc = 0u;
    int rc = -1;

    argv[argc++] = mblaze_bin;
    if (t->kind == DDC_LIBRARY) {
        /* Resolve the library entry and all transitive externs from its manifest. */
        argv[argc++] = "--lib";
        argv[argc++] = "--workspace";
        argv[argc++] = t->path;
    } else {
        if (!path_join2(fixture, sizeof(fixture), mblaze_dir, t->path) || !os_is_file(fixture)) {
            (void)fprintf(stderr, "error[ddc]: cannot locate '%s' under '%s'\n", t->path, mblaze_dir);
            return false;
        }
        if (t->kind == DDC_WAVEE) {
            argv[argc++] = "--extern"; argv[argc++] = "edition=crates/edition/src/lib.rs";
            argv[argc++] = "--extern"; argv[argc++] = "blaze_phf=crates/blaze-phf/src/lib.rs";
            argv[argc++] = "--extern"; argv[argc++] = "blaze_int=crates/blaze-int/src/lib.rs";
            argv[argc++] = "--extern"; argv[argc++] = "blaze_unicode=crates/blaze-unicode/src/lib.rs";
            argv[argc++] = "--extern"; argv[argc++] = "rustc_lexer=crates/rustc_lexer/src/lib.rs";
        }
        argv[argc++] = fixture;
    }
    argv[argc++] = "-o";
    argv[argc++] = out_c;
    argv[argc] = NULL;

    if (!os_spawn(argv, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[ddc]: '%s' failed on '%s' (exit %d)\n",
                      mblaze_bin, t->path, rc);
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

    if (!build_stage0_mblaze(cfg, cc1, "-O0", out_mblaze_cc1, mdig1, sha_bin1)) {
        return false;
    }
    if (!build_stage0_mblaze(cfg, cc2, "-O2", out_mblaze_cc2, mdig2, sha_bin2)) {
        return false;
    }
    (void)printf("  mblaze-cc1: %s (sha256: %s)\n", out_mblaze_cc1, sha_bin1);
    (void)printf("  mblaze-cc2: %s (sha256: %s)\n", out_mblaze_cc2, sha_bin2);

    sha256_init(&manifest1);
    sha256_init(&manifest2);

    for (i = 0u; i < target_count; i += 1u) {
        const char *in_path = DDC_TARGETS[i].path;
        char c1_path[BOOTSTRAP_PATH_CAP];
        char c2_path[BOOTSTRAP_PATH_CAP];
        char compile_path[BOOTSTRAP_PATH_CAP];
        char o1_path[BOOTSTRAP_PATH_CAP];
        char o2_path[BOOTSTRAP_PATH_CAP];
        char fname[96];
        uint8_t d1[32];
        uint8_t d2[32];
        char h1[65];
        char h2[65];
        int n;

        n = snprintf(fname, sizeof(fname), "target_%lu.c", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(fname) ||
            !path_join2(compile_path, sizeof(compile_path), ddc_dir, fname) ||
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

        if (!clear_stage_output(compile_path) ||
            !clear_stage_output(c1_path) || !clear_stage_output(c2_path)) { return false; }
        if (!transpile_ddc_target(out_mblaze_cc1, &DDC_TARGETS[i], cfg->mblaze_dir, c1_path) ||
            !transpile_ddc_target(out_mblaze_cc2, &DDC_TARGETS[i], cfg->mblaze_dir, c2_path)) {
            if (!cfg->keep_temp) {
                (void)clear_stage_output(c1_path);
                (void)clear_stage_output(c2_path);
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

        /* __FILE__ can embed the full input path. Present both independently
         * generated files at the same path, retaining both originals for inspection. */
        {
            const char *inputs[] = { c1_path, c2_path };
            const char *outputs[] = { o1_path, o2_path };
            const char *src[] = { compile_path };
            size_t j;
            uint8_t od1[32];
            uint8_t od2[32];
            char oh1[65];
            char oh2[65];
            for (j = 0u; j < 2u; ++j) {
                bool compiled;
                if (rename(inputs[j], compile_path) != 0) {
                    (void)fprintf(stderr, "error[ddc]: cannot stage '%s': %s\n",
                                  inputs[j], strerror(errno));
                    return false;
                }
                compiled = cc_compile(cc2, "-O2", true, rt_dir, src, 1u, outputs[j]);
                if (rename(compile_path, inputs[j]) != 0) {
                    (void)fprintf(stderr, "error[ddc]: cannot restore '%s' from '%s': %s\n",
                                  inputs[j], compile_path, strerror(errno));
                    return false;
                }
                if (!compiled) { return false; }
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
            (void)clear_stage_output(c1_path);
            (void)clear_stage_output(c2_path);
            (void)clear_stage_output(o1_path);
            (void)clear_stage_output(o2_path);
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

typedef struct Stage1Crate Stage1Crate;

typedef struct ParallelCompileTask {
    char c_key[65];
    bool publish_c;
    char label[128];
    bool run_mblaze;
    bool strict_warnings;
    const char *mblaze_argv[BOOTSTRAP_MAX_ARGV];
    char c_path[BOOTSTRAP_PATH_CAP];
    char o_path[BOOTSTRAP_PATH_CAP];
    char mb_log[BOOTSTRAP_PATH_CAP];
    char cc_log[BOOTSTRAP_PATH_CAP];
    char status_path[BOOTSTRAP_PATH_CAP];
    const char *extra_include;
    const char *extra_cflags[BOOTSTRAP_MAX_EXTRA_FLAGS];
    size_t extra_cflag_count;
} ParallelCompileTask;

typedef enum CompileStatus {
    COMPILE_PASS_OBJ,
    COMPILE_FAIL_CC,
    COMPILE_FAIL_MB
} CompileStatus;

static const char *const COMPILE_STATUS_NAMES[] = {"PASS_OBJ", "FAIL_CC", "FAIL_MB"};

static bool write_compile_status(
    const ParallelCompileTask *task,
    CompileStatus status,
    uint64_t mblaze_ms,
    uint64_t cc_ms,
    const char *error
) {
    char tmp[BOOTSTRAP_PATH_CAP];
    FILE *f;
    int written;
    if (status != COMPILE_PASS_OBJ && error[0] == '\0') {
        error = status == COMPILE_FAIL_MB ? "command failed (see .mb.err)"
                                          : "command failed (see .cc.err)";
    }
    f = cache_temp(tmp, task->status_path);
    if (f == NULL) {
        (void)fprintf(stderr, "error[parallel]: cannot open '%s': %s\n",
                      task->status_path, strerror(errno));
        return false;
    }
    written = fprintf(f, "%s mblaze_ms=%llu cc_ms=%llu\n%s\n",
                      COMPILE_STATUS_NAMES[status], (unsigned long long)mblaze_ms,
                      (unsigned long long)cc_ms, error);
    if (fclose(f) != 0 || written < 0) {
        (void)fprintf(stderr, "error[parallel]: cannot write status '%s'\n", task->status_path);
        (void)clear_stage_output(tmp);
        return false;
    }
    return cache_commit(tmp, task->status_path);
}

typedef struct SourceReceipt {
    const char *driver;
    const char *generated;
    uint8_t digest[32];
} SourceReceipt;

static bool prepare_sources(ParallelCompileTask *tasks, size_t task_count,
                            const Stage1Crate *crates, size_t graph_count,
                            const char *rt_dir, SourceReceipt *receipt, bool verify);

typedef struct CompilePlan {
    const CompilerInfo *cc;
    const char *rt_dir;
    bool sanitize;
    bool strict_warnings;
    ParallelCompileTask *tasks;
    const char *cache_dir;
    Sha256Ctx object_base;
    size_t c_hits, c_misses, o_hits, o_misses;
    bool failed;
} CompilePlan;

/* A normal compiler error is data in live mode. A dead worker or a failed
 * cache operation must fail the entire plan, including in live mode. */
typedef struct WorkerReport {
    CompileStatus status;
    uint64_t mblaze_ms, cc_ms;
    bool c_hit, o_hit;
} WorkerReport;

static int compile_worker(void *ctx, size_t index, FILE *output) {
    const CompilePlan *plan = (const CompilePlan *)ctx;
    const ParallelCompileTask *task = &plan->tasks[index];
    const CompilerInfo *cc = plan->cc;
    ObjectCache cache = {plan->cache_dir, &plan->object_base, false, false};
    WorkerReport report = {COMPILE_FAIL_MB, 0u, 0u, false, false};
    const char *flags[BOOTSTRAP_MAX_EXTRA_FLAGS + 12u];
    const char *srcs[1];
    size_t fc = 0u;
    size_t i;
    int rc = -1;
    uint64_t start_ms;
    bool cc_ok;

    if (task->run_mblaze) {
        start_ms = os_mono_ms();
        if (plan->cache_dir != NULL &&
            !cache_restore(plan->cache_dir, "c", task->c_key, task->c_path, &report.c_hit)) {
            return 1;
        }
        if (!report.c_hit) {
            if (!os_spawn_capture(task->mblaze_argv, false, NULL, 0u, NULL, &rc,
                                  false, task->mb_log) || !os_is_file(task->c_path)) {
                if (rc <= 0 || rc >= 126) {
#ifdef _WIN32
                    (void)fprintf(stderr, "error[parallel]: mblaze failed producing '%s' (exit 0x%08x)\n",
                                  task->c_path, (unsigned int)rc);
#else
                    (void)fprintf(stderr, "error[parallel]: mblaze failed producing '%s' (exit %d)\n",
                                  task->c_path, rc);
#endif
                    return 1;
                }
                report.mblaze_ms = elapsed_ms_since(start_ms);
                return fwrite(&report, sizeof(report), 1u, output) == 1u ? 0 : 1;
            }
        }
        report.mblaze_ms = elapsed_ms_since(start_ms);
    }

    if (cc->family != CC_FAMILY_MSVC && cc->family != CC_FAMILY_TCC) {
        if (plan->strict_warnings || task->strict_warnings) {
            flags[fc++] = "-Wall";
            flags[fc++] = "-Wextra";
            flags[fc++] = "-Werror";
            flags[fc++] = "-Wpedantic";
            flags[fc++] = "-Wconversion";
            flags[fc++] = "-Wsign-conversion";
        }
        if (plan->sanitize) {
            flags[fc++] = "-fsanitize=address,undefined";
            flags[fc++] = "-fno-sanitize-recover=all";
        }
    }
    if (task->extra_include != NULL) {
        flags[fc++] = (cc->family == CC_FAMILY_MSVC) ? "/I" : "-I";
        flags[fc++] = task->extra_include;
    }
    if (task->extra_cflag_count > BOOTSTRAP_MAX_EXTRA_FLAGS) {
        (void)fprintf(stderr, "error[parallel]: too many flags for '%s'\n", task->label);
        return 1;
    }
    for (i = 0u; i < task->extra_cflag_count; i += 1u) {
        flags[fc++] = task->extra_cflags[i];
    }

    srcs[0] = task->c_path;
    if (!os_is_file(srcs[0])) {
        (void)fprintf(stderr, "error[parallel]: expected regular C source '%s'\n", srcs[0]);
        return 1;
    }
    start_ms = os_mono_ms();
    cc_ok = cc_compile_logged(cc, "-O2", true, plan->rt_dir, flags, fc, srcs, 1u,
                              task->o_path, task->cc_log, &cache);
    if (cache.error) { return 1; }
    if (!cc_ok) { (void)clear_stage_output(task->o_path); }
    if (cc_ok && !os_is_file(task->o_path)) {
        (void)fprintf(stderr, "error[parallel]: missing object '%s'\n", task->o_path);
        return 1;
    }
    report.status = cc_ok ? COMPILE_PASS_OBJ : COMPILE_FAIL_CC;
    report.cc_ms = elapsed_ms_since(start_ms);
    report.o_hit = cache.hit;
    return fwrite(&report, sizeof(report), 1u, output) == 1u ? 0 : 1;
}

static int consume_compile(void *ctx, size_t index, int status, FILE *output) {
    CompilePlan *plan = (CompilePlan *)ctx;
    const ParallelCompileTask *task = &plan->tasks[index];
    WorkerReport report;
    char error[512] = "";
    if (status != 0 || fread(&report, sizeof(report), 1u, output) != 1u) {
        (void)fprintf(stderr, "error[parallel]: worker for '%s' failed (exit %d)\n",
                      task->label, status);
        return 1;
    }
    if (task->run_mblaze) {
        if (report.c_hit) { plan->c_hits++; } else { plan->c_misses++; }
        plan->tasks[index].publish_c = plan->cache_dir != NULL && !report.c_hit &&
                                      report.status != COMPILE_FAIL_MB;
    }
    if (report.status != COMPILE_FAIL_MB) {
        if (report.o_hit) { plan->o_hits++; } else { plan->o_misses++; }
    }
    if (report.status != COMPILE_PASS_OBJ) {
        const char *path = report.status == COMPILE_FAIL_MB ? task->mb_log : task->cc_log;
        FILE *log = open_regular(path);
        plan->failed = true;
        (void)fprintf(stderr, "error[parallel]: crate task '%s' failed\n", task->label);
        if (log == NULL) {
            (void)fprintf(stderr, "error[parallel]: cannot read '%s'\n", path);
            return 1;
        } else {
            char buf[4096];
            size_t n;
            bool first = true;
            while ((n = fread(buf, 1u, sizeof(buf), log)) != 0u) {
                if (first) {
                    size_t len = n < sizeof(error) ? n : sizeof(error) - 1u;
                    memcpy(error, buf, len);
                    error[strcspn(error, "\r\n")] = '\0';
                    first = false;
                }
                if (fwrite(buf, 1u, n, stderr) != n) { (void)fclose(log); return 1; }
            }
            if (ferror(log)) { (void)fclose(log); return 1; }
            if (fclose(log) != 0) { return 1; }
        }
    }
    /* Only the parent commits PASS, and only after a clean worker exit. */
    return write_compile_status(task, report.status, report.mblaze_ms, report.cc_ms, error) ? 0 : 1;
}

static bool run_parallel_compile_tasks(
    const BootstrapCfg *cfg,
    const CompilerInfo *cc,
    const char *rt_dir,
    bool strict_warnings,
    ParallelCompileTask *tasks,
    size_t task_count,
    const Stage1Crate *crates,
    size_t graph_count,
    SourceReceipt *receipt,
    bool allow_compile_failures,
    uint64_t *out_elapsed_ms
) {
    uint64_t t0 = os_mono_ms();
    CompilePlan plan;
    bool ok;
    size_t ti;
    memset(&plan, 0, sizeof(plan));
    plan.cc = cc;
    plan.tasks = tasks;
    plan.rt_dir = rt_dir;
    plan.sanitize = cfg->sanitize;
    plan.strict_warnings = strict_warnings;

    if (out_elapsed_ms != NULL) { *out_elapsed_ms = 0u; }
    if (task_count == 0u) { return true; }
    /* Record paths are derived from unique object paths for every caller. Clear
     * the entire plan before dispatch so a dead worker cannot inherit a PASS. */
    for (ti = 0u; ti < task_count; ti += 1u) {
        ParallelCompileTask *t = &tasks[ti];
        if (!format_text(t->mb_log, sizeof(t->mb_log), "%s.mb.err", t->o_path) ||
            !format_text(t->cc_log, sizeof(t->cc_log), "%s.cc.err", t->o_path) ||
            !format_text(t->status_path, sizeof(t->status_path), "%s.status", t->o_path)) {
            return false;
        }
        if (!clear_stage_output(t->status_path) || !clear_stage_output(t->mb_log) ||
            !clear_stage_output(t->cc_log) || !clear_stage_output(t->o_path) ||
            (t->run_mblaze && !clear_stage_output(t->c_path))) {
            return false;
        }
    }
    if (cfg->sanitize && (cc->family == CC_FAMILY_MSVC || cc->family == CC_FAMILY_TCC)) {
        (void)fprintf(stderr, "error[parallel]: ASan/UBSan unsupported by '%s'\n", cc->bin);
        return false;
    }
    if (!cfg->no_cache && !cfg->verify_ddc) {
        plan.cache_dir = cfg->out_dir;
        if (!cache_obj_init(&plan.object_base, cc, rt_dir, cfg->sanitize)) {
            (void)fprintf(stderr, "error[cache]: cannot prepare compile keys\n");
            return false;
        }
    }
    if ((receipt != NULL || plan.cache_dir != NULL) &&
        !prepare_sources(tasks, task_count, crates, graph_count, rt_dir, receipt, false)) {
        return false;
    }
    ok = pool_run(task_count, cfg->jobs, &plan, compile_worker, consume_compile) == 0;
    if (plan.cache_dir != NULL) {
        (void)printf("  cache hits/misses: .c %lu/%lu .o %lu/%lu\n",
                     (unsigned long)plan.c_hits, (unsigned long)plan.c_misses,
                     (unsigned long)plan.o_hits, (unsigned long)plan.o_misses);
    }
    if (out_elapsed_ms != NULL) {
        *out_elapsed_ms = elapsed_ms_since(t0);
    }
    return ok && (allow_compile_failures || !plan.failed);
}

struct Stage1Crate {
    char name[128];
    char crate_dir[BOOTSTRAP_PATH_CAP];
    char lib_path[BOOTSTRAP_PATH_CAP];
    bool is_blaze_sys;
    /* Indexed by topological position. Includes the crate itself. */
    bool closure[BOOTSTRAP_MAX_CRATES];
    uint8_t features[32];
};

typedef struct CompileResult {
    CompileStatus status;
    bool linkable;
    uint64_t mblaze_ms;
    uint64_t cc_ms;
} CompileResult;

/* Numeric scanf conversions have undefined behavior on overflow. */
static bool read_status_time(char **cursor, const char *field, unsigned long long *value) {
    size_t len = strlen(field);
    char *start = *cursor;
    if (strncmp(start, field, len) != 0) { return false; }
    start += len;
    if (*start < '0' || *start > '9') { return false; }
    errno = 0;
    *value = strtoull(start, cursor, 10);
    return errno != ERANGE;
}

static bool read_compile_results(const ParallelCompileTask *tasks, size_t count,
                                 CompileResult *results, size_t *passed) {
    size_t i;
    bool ok = true;
    *passed = 0u;
    for (i = 0u; i < count; i += 1u) {
        FILE *f = open_regular(tasks[i].status_path);
        char record[640], *cursor = record, *error;
        unsigned long long mb_ms = 0u, cc_ms = 0u;
        size_t n = f != NULL ? fread(record, 1u, sizeof(record), f) : 0u;
        size_t s, kinds = sizeof(COMPILE_STATUS_NAMES) / sizeof(COMPILE_STATUS_NAMES[0]);
        bool valid = f != NULL && !ferror(f) && n > 0u && n < sizeof(record) &&
                     !memchr(record, '\0', n) && record[n - 1u] == '\n';
        if (f != NULL && fclose(f) != 0) { valid = false; }
        record[valid ? n : 0u] = '\0';
        for (s = 0u; s < kinds; ++s) {
            size_t len = strlen(COMPILE_STATUS_NAMES[s]);
            if (strncmp(record, COMPILE_STATUS_NAMES[s], len) == 0) {
                cursor += len;
                break;
            }
        }
        if (!valid || s == kinds ||
            !read_status_time(&cursor, " mblaze_ms=", &mb_ms) ||
            !read_status_time(&cursor, " cc_ms=", &cc_ms) ||
            *cursor != '\n' || strchr(cursor + 1, '\n') != record + n - 1u ||
            (s == (size_t)COMPILE_PASS_OBJ && !os_is_file(tasks[i].o_path))) {
            (void)fprintf(stderr, "error[parallel]: missing/invalid result for '%s': %s\n",
                          tasks[i].label, tasks[i].status_path);
            ok = false;
            continue;
        }
        error = cursor + 1;
        record[n - 1u] = '\0';
        results[i].status = (CompileStatus)s;
        results[i].linkable = s == (size_t)COMPILE_PASS_OBJ;
        results[i].mblaze_ms = (uint64_t)mb_ms;
        results[i].cc_ms = (uint64_t)cc_ms;
        if (results[i].linkable) { *passed += 1u; }
        (void)printf("  %s %s mblaze_ms=%llu cc_ms=%llu%s%s\n", COMPILE_STATUS_NAMES[s], tasks[i].label,
                     mb_ms, cc_ms, error[0] != '\0' ? " : " : "", error);
    }
    return ok;
}

#ifndef _WIN32
typedef struct ObjectSymbol {
    char *name;
    size_t owner;
} ObjectSymbol;

static int compare_object_symbols(const void *a, const void *b) {
    const ObjectSymbol *sa = (const ObjectSymbol *)a;
    const ObjectSymbol *sb = (const ObjectSymbol *)b;
    int order = strcmp(sa->name, sb->name);
    if (order != 0) { return order; }
    return sa->owner < sb->owner ? -1 : (sa->owner != sb->owner ? 1 : 0);
}

static int live_crate_priority(const char *label) {
    static const char *const PRIMARY[] = {
        "blaze_blake3", "blaze_own", "blaze_deflate", "blaze_zstd", "blaze_tar",
        "blaze_text", "blaze_paths", "blaze_semver", "blaze_data", "blaze_regex",
        "blaze_queue", "blaze_machine", "blaze_lex", "parser", "rustc_lexer",
        "blaze_sha256", "blaze_sfi_verify", "blaze_reclaim", "blaze_rng",
        "blaze_int", "blaze_fixed", "blaze_spin", "blaze_sys", "edition"
    };
    size_t i;
    for (i = 0u; i < sizeof(PRIMARY) / sizeof(PRIMARY[0]); i += 1u) {
        if (strcmp(label, PRIMARY[i]) == 0) {
            return (int)i;
        }
    }
    return 1000;
}
#endif

/* Audit the actual object ABI, not a guessed list of C declarations. Undefined
 * and weak symbols are not duplicate definitions. Common definitions are real
 * collisions too, except ASan's deliberately coalesced registration sentinel. */
static bool audit_object_collisions(const ParallelCompileTask *tasks, size_t count,
                                    CompileResult *results, const char *report_path,
                                    bool keep_priority_owner,
                                    size_t *collisions) {
#ifndef _WIN32
    ObjectSymbol *symbols = NULL;
    size_t used = 0u, i;
    const size_t capture_cap = 4u * 1024u * 1024u;
    char *capture = (char *)malloc(capture_cap);
#endif
    char tmp[BOOTSTRAP_PATH_CAP];
    FILE *report = clear_stage_output(report_path) ? cache_temp(tmp, report_path) : NULL;
    bool ok = false;
    *collisions = 0u;
    if (report == NULL) { goto cleanup; }
#ifdef _WIN32
    /* Native MSVC toolchains do not ship POSIX nm; linker enforces uniqueness. */
    (void)tasks;
    (void)count;
    (void)results;
    (void)keep_priority_owner;
    if (fprintf(report, "collisions=0 symbols=0 (win32-linker-checked)\n") < 0) { goto cleanup; }
    ok = true;
    goto cleanup;
#else
    size_t cap = 0u;
    if (capture == NULL) { goto cleanup; }
    for (i = 0u; i < count; i += 1u) {
        const char *args[] = {"nm", "-g", "-P", tasks[i].o_path, NULL};
        size_t len = 0u, pos = 0u;
        int rc = -1;
        if (!results[i].linkable) { continue; }
        if (!os_spawn_capture(args, false, capture, capture_cap, &len, &rc, false, NULL) ||
            len >= capture_cap - 1u || memchr(capture, '\0', len) != NULL) {
            (void)fprintf(stderr, "error[collision-audit]: nm failed/truncated for '%s' (exit %d)\n",
                          tasks[i].o_path, rc);
            goto cleanup;
        }
        while (pos < len) {
            size_t end = pos, name_end, type_pos;
            while (end < len && capture[end] != '\n') { end += 1u; }
            name_end = pos;
            while (name_end < end && capture[name_end] != ' ' && capture[name_end] != '\t') {
                name_end += 1u;
            }
            type_pos = name_end;
            while (type_pos < end && (capture[type_pos] == ' ' || capture[type_pos] == '\t')) {
                type_pos += 1u;
            }
            if (name_end > pos && type_pos < end &&
                strchr("TDBRSGCA", capture[type_pos]) != NULL) {
                size_t n = name_end - pos;
                char *name = (char *)malloc(n + 1u);
                if (name == NULL) { goto cleanup; }
                memcpy(name, capture + pos, n);
                name[n] = '\0';
                if (strcmp(name, "____asan_globals_registered") == 0 ||
                    strcmp(name, "___asan_globals_registered") == 0) {
                    free(name);
                } else {
                    if (used == cap) {
                        if (cap > SIZE_MAX / sizeof(*symbols) / 2u) {
                            free(name);
                            goto cleanup;
                        }
                        size_t next = cap == 0u ? 1024u : cap * 2u;
                        ObjectSymbol *grown = (ObjectSymbol *)realloc(symbols, next * sizeof(*symbols));
                        if (grown == NULL) { free(name); goto cleanup; }
                        symbols = grown;
                        cap = next;
                    }
                    symbols[used].name = name;
                    symbols[used].owner = i;
                    used += 1u;
                }
            }
            pos = end + 1u;
        }
    }
    if (used > 1u) { qsort(symbols, used, sizeof(*symbols), compare_object_symbols); }
    for (i = 0u; i < used;) {
        size_t end = i + 1u, k;
        while (end < used && strcmp(symbols[i].name, symbols[end].name) == 0) { end += 1u; }
        if (symbols[i].owner != symbols[end - 1u].owner) {
            size_t winner = symbols[i].owner;
            int winner_prio = live_crate_priority(tasks[winner].label);
            *collisions += 1u;
            if (keep_priority_owner) {
                for (k = i + 1u; k < end; k += 1u) {
                    size_t cand = symbols[k].owner;
                    int cand_prio = live_crate_priority(tasks[cand].label);
                    if (cand_prio < winner_prio) {
                        winner = cand;
                        winner_prio = cand_prio;
                    }
                }
            }
            if (fprintf(report, "%s", symbols[i].name) < 0) { goto cleanup; }
            for (k = i; k < end; k += 1u) {
                size_t owner = symbols[k].owner;
                if (!keep_priority_owner || owner != winner) {
                    results[owner].linkable = false;
                }
                if (fprintf(report, " %s%s", tasks[owner].label,
                            (keep_priority_owner && owner == winner) ? "(kept)" : "") < 0) {
                    goto cleanup;
                }
            }
            if (fputc('\n', report) == EOF) { goto cleanup; }
        }
        i = end;
    }
    if (fprintf(report, "collisions=%lu symbols=%lu\n", (unsigned long)*collisions,
                (unsigned long)used) < 0) { goto cleanup; }
    (void)printf("  collision-audit: %lu duplicate symbols (%s)\n",
                 (unsigned long)*collisions, report_path);
    ok = true;
#endif
cleanup:
    if (report != NULL) {
        if (fclose(report) != 0) { ok = false; }
        if (ok) { ok = cache_commit(tmp, report_path); }
        else { (void)clear_stage_output(tmp); }
    }
#ifndef _WIN32
    for (i = 0u; i < used; i += 1u) { free(symbols[i].name); }
    free(symbols);
    free(capture);
#endif
    if (!ok) { (void)fprintf(stderr, "error[collision-audit]: incomplete audit '%s'\n", report_path); }
    return ok;
}

/* Workspace graph paths are absolute. Validate the checkout boundary once,
 * before any hashing, and retain only the relative spelling in every key. */
static bool graph_relative_path(char *path, const char *cwd, size_t prefix) {
    char *start, *slash;
    if (strncmp(path, cwd, prefix) != 0 || path[prefix] != '/') { return false; }
    start = path + prefix + 1u;
#ifdef _WIN32
    if (strpbrk(start, "\\:") != NULL) { return false; }
#endif
    for (slash = start; ; ++slash) {
        char saved = *slash;
        bool ok;
        if (saved != '/' && saved != '\0') { continue; }
        *slash = '\0';
        ok = *start != '\0' && strcmp(start, ".") != 0 && strcmp(start, "..") != 0 &&
             (saved == '\0' || os_is_dir(path + prefix + 1u));
        *slash = saved;
        if (!ok) { return false; }
        if (saved == '\0') { break; }
        start = slash + 1;
    }
    memmove(path, path + prefix + 1u, strlen(path + prefix + 1u) + 1u);
    return true;
}

/* Each graph row is followed by three tab-separated fields: direct
 * dependency indices, package directory, and unified features. Dependencies
 * precede their users, so we can compute each closure in one forward pass. */
static bool graph_row_dependencies(Stage1Crate *crates, size_t index, const char *fields,
                                   const char *cwd, size_t prefix) {
    Stage1Crate *crate = &crates[index];
    const char *dir, *features;
    Sha256Ctx hash;
    if (*fields++ != '\t') { return false; }
    while (*fields != '\t') {
        char *end;
        unsigned long dep;
        size_t j;
        if (*fields < '0' || *fields > '9') { return false; }
        dep = strtoul(fields, &end, 10);
        if (dep >= index) { return false; }
        for (j = 0u; j <= dep; ++j) {
            if (crates[dep].closure[j]) { crate->closure[j] = true; }
        }
        fields = end;
        if (*fields == '\t') { break; }
        if (*fields != ',' || fields[1] == '\t') { return false; }
        ++fields;
    }
    crate->closure[index] = true;
    dir = fields + 1;
    features = strchr(dir, '\t');
    if (features == NULL || features == dir ||
        (size_t)(features - dir) >= sizeof(crate->crate_dir)) { return false; }
    memcpy(crate->crate_dir, dir, (size_t)(features - dir));
    if (!graph_relative_path(crate->crate_dir, cwd, prefix)) { return false; }
    if (!graph_relative_path(crate->lib_path, cwd, prefix) ||
        strncmp(crate->lib_path, crate->crate_dir, strlen(crate->crate_dir)) != 0 ||
        crate->lib_path[strlen(crate->crate_dir)] != '/') {
        (void)fprintf(stderr, "error[workspace]: [lib].path '%s' must stay inside package '%s'\n",
                      crate->lib_path, crate->crate_dir);
        return false;
    }
    if (!os_is_file(crate->lib_path)) {
        (void)fprintf(stderr, "error[workspace]: expected regular library '%s'\n", crate->lib_path);
        return false;
    }
    ++features;
    sha256_init(&hash);
    cache_string(&hash, features);
    cache_string(&hash, crate->lib_path);
    sha256_final(&hash, crate->features);
    return true;
}

static bool discover_workspace_crates(
    const char *mblaze_bin,
    const char *ws_dir,
    Stage1Crate *out_crates,
    size_t max_crates,
    size_t *out_count
) {
    const char *argv_graph[5];
    char cwd[BOOTSTRAP_PATH_CAP];
    size_t prefix;
    size_t cap = 1048576u;
    char *buf;
    size_t len = 0u;
    int rc = -1;
    size_t pos = 0u;
    size_t count = 0u;

    *out_count = 0u;
#ifdef _WIN32
    if (_getcwd(cwd, (int)sizeof(cwd)) == NULL) { return false; }
    for (prefix = 0u; cwd[prefix] != '\0'; ++prefix) {
        if (cwd[prefix] == '\\') { cwd[prefix] = '/'; }
    }
#else
    if (getcwd(cwd, sizeof(cwd)) == NULL) { return false; }
#endif
    prefix = strlen(cwd);
    if (prefix != 0u && cwd[prefix - 1u] == '/') { --prefix; }
    buf = (char *)malloc(cap);
    if (buf == NULL) {
        (void)fprintf(stderr, "error[workspace]: out of memory for graph capture\n");
        return false;
    }

    argv_graph[0] = mblaze_bin;
    argv_graph[1] = "--workspace";
    argv_graph[2] = ws_dir;
    argv_graph[3] = "--print-graph-deps";
    argv_graph[4] = NULL;

    if (!os_spawn_capture(argv_graph, false, buf, cap, &len, &rc, false, NULL)) {
        (void)fprintf(stderr, "error[workspace]: '%s --workspace %s --print-graph-deps' failed (exit %d)\n",
                      mblaze_bin, ws_dir, rc);
        free(buf);
        return false;
    }
    if (len >= cap - 1u || memchr(buf, '\0', len) != NULL ||
        (len > 0u && buf[len - 1u] != '\n')) {
        (void)fprintf(stderr, "error[workspace]: invalid or truncated workspace graph\n");
        free(buf);
        return false;
    }

    while (pos < len) {
        size_t line_end = pos;
        const char *line;
        char *colon;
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

        if (*line < '0' || *line > '9' || strtoul(line, &colon, 10) != count ||
            *colon != ':') { goto invalid_row; }
        name_start = colon + 1;
        while (*name_start == ' ') {
            name_start += 1;
        }
        lparen = strchr(name_start, '(');
        rparen = (lparen != NULL) ? strchr(lparen + 1, '\t') : NULL;
        if (rparen == NULL || rparen[-1] != ')') { goto invalid_row; }
        --rparen;
        if (rparen <= lparen + 1) { goto invalid_row; }
        name_end = lparen;
        while (name_end > name_start && name_end[-1] == ' ') {
            name_end -= 1;
        }
        name_len = (size_t)(name_end - name_start);
        path_len = (size_t)(rparen - (lparen + 1));
        if (name_len == 0u || name_len >= sizeof(out_crates[0].name) ||
            path_len == 0u || path_len >= sizeof(out_crates[0].lib_path)) {
            goto invalid_row;
        }
        if (path_len == 10u && memcmp(lparen + 1, "<bin-only>", 10u) == 0) {
            /* Only the root may be binary-only. Keep library row indices intact. */
            if (pos < len) { goto invalid_row; }
            continue;
        }
        if (strspn(name_start, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")
                != name_len ||
            strspn(name_start, "0123456789") != 0u) {
            (void)fprintf(stderr, "error[workspace]: invalid crate name on graph row '%s'\n", line);
            free(buf);
            return false;
        }
        if (count >= max_crates || count >= BOOTSTRAP_MAX_CRATES) {
            (void)fprintf(stderr, "error[workspace]: workspace crate count exceeds %lu\n",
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
        if (!graph_row_dependencies(out_crates, count, rparen + 1, cwd, prefix)) { goto invalid_row; }
        count += 1u;
        continue;

invalid_row:
        (void)fprintf(stderr, "error[workspace]: malformed graph row: %s\n", line);
        free(buf);
        return false;
    }

    free(buf);
    if (count == 0u) {
        (void)fprintf(stderr, "error[workspace]: discovered 0 crates from '%s'\n", ws_dir);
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
        cache_string(&ctx, paths[i]);
        if (!cache_hash_file(&ctx, paths[i])) { return false; }
    }
    sha256_final(&ctx, out_dig);
    return true;
}

/* Include every package file (also build scripts and include_bytes! inputs),
 * using sorted repository-relative paths, independent of checkout location
 * and directory enumeration order. Directory links remain leaves. */
#include "bootstrap_sources.inc"

static bool hash_workspace_sources(const Stage1Crate *deps, size_t count,
                                   const char *root_package,
                                   const char *const *extra, size_t extra_count,
                                   uint8_t out[32]) {
    SourcePaths paths = {NULL, 0u, 0u};
    size_t i, unique = 0u;
    bool ok = false;
    /* Include the entry package once, whether it has a library graph row
     * (blaze-bootstrap) or is listed as <bin-only> (blaze-cli). */
    if (!collect_source_paths(&paths, "Cargo.toml") ||
        !collect_source_paths(&paths, "Cargo.lock") ||
        !collect_source_paths(&paths, root_package)) { goto done; }
    for (i = 0u; i < extra_count; ++i) {
        if (!collect_source_paths(&paths, extra[i])) { goto done; }
    }
    for (i = 0u; i < count; ++i) {
        const char *root = deps[i].crate_dir;
        if (strcmp(root, root_package) == 0) { continue; }
        if (strncmp(root, "crates/", 7u) != 0 || strstr(root, "..") != NULL ||
            strchr(root + 7u, '/') != NULL || !collect_source_paths(&paths, root)) {
            (void)fprintf(stderr, "error[sources]: unsupported package path '%s'\n", root);
            goto done;
        }
    }
    if (paths.count == 0u) { goto done; }
    qsort(paths.files, paths.count, sizeof(*paths.files), source_path_cmp);
    for (i = 0u; i < paths.count; ++i) {
        if (unique != 0u && strcmp(paths.files[unique - 1u], paths.files[i]) == 0) {
            free((void *)paths.files[i]);
        } else {
            paths.files[unique++] = paths.files[i];
        }
    }
    paths.count = unique;
    ok = hash_source_manifest(paths.files, paths.count, out);
done:
    if (!ok) { (void)fprintf(stderr, "error[sources]: incomplete source closure for '%s'\n", root_package); }
    for (i = 0u; i < paths.count; ++i) { free((void *)paths.files[i]); }
    free(paths.files);
    return ok;
}

static bool hash_blaze_cli_sources(const char *mblaze_bin, uint8_t out[32]) {
    static const char root[] = "crates/blaze-cli";
    static const char *const extra[] = {"blaze.lock", "pins"};
    Stage1Crate *deps = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(*deps));
    size_t count = 0u;
    bool ok = deps != NULL &&
        discover_workspace_crates(mblaze_bin, root, deps, BOOTSTRAP_MAX_CRATES, &count) &&
        hash_workspace_sources(deps, count, root, extra, sizeof(extra) / sizeof(extra[0]), out);
    free(deps);
    return ok;
}

static bool write_binary_file(const char *path, const uint8_t *data, size_t len) {
    char tmp[BOOTSTRAP_PATH_CAP];
    FILE *f = cache_temp(tmp, path);
    size_t written;
    if (f == NULL) {
        (void)fprintf(stderr, "error[io]: cannot open '%s' for writing: %s\n",
                      path, strerror(errno));
        return false;
    }
    written = (len > 0u) ? fwrite(data, 1u, len, f) : 0u;
    if (fclose(f) != 0 || written != len) {
        (void)fprintf(stderr, "error[io]: short write on '%s'\n", path);
        (void)clear_stage_output(tmp);
        return false;
    }
    return cache_commit(tmp, path);
}

#ifdef _WIN32
/* MSVC may reject empty structs and Clang's MSVC ABI may give them storage.
 * Test the generated representation before compiling the full workspace. */
static bool check_stage1_layout(const CompilerInfo *cc, const char *dir) {
    static const char probe[] =
        "typedef struct PhantomData {} PhantomData;\n"
        "typedef char require_zero_size[sizeof(PhantomData) == 0 ? 1 : -1];\n";
    char source[BOOTSTRAP_PATH_CAP], object[BOOTSTRAP_PATH_CAP];
    const char *sources[] = {source};
    bool ok;
    if (!path_join2(source, sizeof(source), dir, "stage1_layout.c") ||
        !path_join2(object, sizeof(object), dir, "stage1_layout.obj") ||
        !clear_stage_output(source) || !clear_stage_output(object) ||
        !write_binary_file(source, (const uint8_t *)probe, sizeof(probe) - 1u)) {
        return false;
    }
    ok = cc_compile(cc, "-O0", true, NULL, sources, 1u, object);
    (void)clear_stage_output(source);
    (void)clear_stage_output(object);
    if (!ok) {
        (void)fprintf(stderr, "error[stage1]: '%s' failed the zero-size PhantomData layout check. "
                      "Set CC to the LLVM-MinGW clang.exe for your architecture or pass --cc.\n",
                      cc->bin);
    }
    return ok;
}
#endif

static bool emit_and_verify_hop_chain(
    const char *out_path,
    const MbBootstrapHop *hops,
    size_t hop_count,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    char out_tip_hex[65]
) {
    uint8_t wire[MB_HOP_HEADER_LEN + 8u * (MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN)];
    uint8_t readback[sizeof(wire) + 1u];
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
    st = mb_verify_bootstrap_receipt(wire, wire_len, expected_genesis_mblaze, tip_dig, &failed_hop);
    if (st != MB_HOP_OK) {
        (void)fprintf(stderr, "error[hop-chain]: refusing receipt at hop %u: %s\n",
                      (unsigned int)failed_hop, mb_hop_status_str(st));
        return false;
    }
    if (!write_binary_file(out_path, wire, wire_len)) {
        return false;
    }

    f = open_regular(out_path);
    if (f == NULL) {
        (void)fprintf(stderr, "error[hop-chain]: failed reopening '%s'\n", out_path);
        return false;
    }
    read_len = fread(readback, 1u, sizeof(readback), f);
    if (ferror(f) || !feof(f)) { read_len = 0u; }
    if (fclose(f) != 0 || read_len != wire_len || memcmp(readback, wire, wire_len) != 0) {
        (void)fprintf(stderr, "error[hop-chain]: readback mismatch on '%s'\n", out_path);
        return false;
    }

    st = mb_verify_bootstrap_receipt(readback, read_len, expected_genesis_mblaze, tip_dig, &failed_hop);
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
    CompileResult *results = NULL;
    const char **link_objs = NULL;
    const char *const extra[] = {rt_dir, STAGE1_ENTRY, pal_rs, std_shim_c, sys_bridge_c};
    const size_t extra_count = sizeof(extra) / sizeof(extra[0]);
    uint8_t after_build[32];
    size_t crate_count = 0u;
    size_t task_count = 0u;
    size_t i;
    uint64_t elapsed_ms = UINT64_C(0);
    char bin_hex[65];
    bool ok = false;
    size_t passed = 0u, collisions = 0u, compiled_crates = 0u;
    char audit_path[BOOTSTRAP_PATH_CAP];
    uint64_t link_start;

    (void)printf("\n=== Stage 1: Parallel Multi-Crate mblaze -> crates/blaze-bootstrap ===\n");

    if (!os_is_file(STAGE1_ENTRY)) {
        (void)fflush(stdout);
        (void)fprintf(stderr,
                      "error[stage1]: expected a regular source file at '%s'\n",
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
    if (!clear_stage_output(out_stage1_bin) ||
        !path_join2(audit_path, sizeof(audit_path), stage1_dir, "collisions.log")) {
        return false;
    }

    crates = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(Stage1Crate));
    if (crates == NULL) {
        (void)fprintf(stderr, "error[stage1]: out of memory for crate list\n");
        return false;
    }

    if (!discover_workspace_crates(mblaze_bin, STAGE1_WS, crates, BOOTSTRAP_MAX_CRATES, &crate_count)) {
        goto cleanup;
    }
    (void)printf("  discovered %lu workspace crates for Stage-1 blaze-bootstrap (jobs=%u)\n",
                 (unsigned long)crate_count, cfg->jobs);

    /* Tasks: crate_count libs + 1 main.rs bin + mblaze_std_shim.c + mblaze_sys_bridge.c */
    task_count = crate_count + 3u;
    tasks = (ParallelCompileTask *)calloc(task_count, sizeof(ParallelCompileTask));
    results = (CompileResult *)calloc(task_count, sizeof(*results));
    link_objs = (const char **)calloc(task_count, sizeof(const char *));
    if (tasks == NULL || results == NULL || link_objs == NULL) {
        (void)fprintf(stderr, "error[stage1]: out of memory for parallel compile plan\n");
        goto cleanup;
    }

    for (i = 0u; i < crate_count; i += 1u) {
        ParallelCompileTask *t = &tasks[i];
        size_t a = 0u;
        int n;
        if (!format_text(t->label, sizeof(t->label), "%s", crates[i].name)) { goto cleanup; }
        t->run_mblaze = true;
        n = snprintf(t->c_path, sizeof(t->c_path), "%s/%03lu_%s.c",
                     obj_dir, (unsigned long)i, crates[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->c_path)) { goto cleanup; }
        n = snprintf(t->o_path, sizeof(t->o_path), "%s/%03lu_%s.o",
                     obj_dir, (unsigned long)i, crates[i].name);
        if (n < 0 || (size_t)n >= sizeof(t->o_path)) { goto cleanup; }

        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--lib";
        t->mblaze_argv[a++] = "--max-errors";
        t->mblaze_argv[a++] = "1";
        if (crates[i].is_blaze_sys) {
            t->mblaze_argv[a++] = "--crate-name";
            t->mblaze_argv[a++] = "blaze_sys";
            t->mblaze_argv[a++] = pal_rs;
        } else {
            t->mblaze_argv[a++] = "--workspace";
            t->mblaze_argv[a++] = STAGE1_WS;
            t->mblaze_argv[a++] = "--workspace-pkg";
            t->mblaze_argv[a++] = crates[i].name;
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
        if (!format_text(t->label, sizeof(t->label), "blaze_bootstrap_bin")) { goto cleanup; }
        t->run_mblaze = true;
        if (!path_join2(t->c_path, sizeof(t->c_path), obj_dir, "blaze_bootstrap_bin.c") ||
            !path_join2(t->o_path, sizeof(t->o_path), obj_dir, "blaze_bootstrap_bin.o")) {
            goto cleanup;
        }
        t->mblaze_argv[a++] = mblaze_bin;
        t->mblaze_argv[a++] = "--max-errors";
        t->mblaze_argv[a++] = "1";
        t->mblaze_argv[a++] = "--workspace";
        t->mblaze_argv[a++] = STAGE1_WS;
        t->mblaze_argv[a++] = STAGE1_ENTRY;
        t->mblaze_argv[a++] = "-o";
        t->mblaze_argv[a++] = t->c_path;
        t->mblaze_argv[a] = NULL;
        link_objs[crate_count] = t->o_path;
    }

    /* Runtime shim 1: mblaze_std_shim.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 1u];
        if (!format_text(t->label, sizeof(t->label), "mblaze_std_shim")) { goto cleanup; }
        t->run_mblaze = false;
        t->strict_warnings = true;
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", std_shim_c)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_std_shim.o")) {
            goto cleanup;
        }
        link_objs[crate_count + 1u] = t->o_path;
    }

    /* Runtime shim 2: mblaze_sys_bridge.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 2u];
        if (!format_text(t->label, sizeof(t->label), "mblaze_sys_bridge")) { goto cleanup; }
        t->run_mblaze = false;
        t->strict_warnings = true;
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", sys_bridge_c)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_sys_bridge.o")) {
            goto cleanup;
        }
        link_objs[crate_count + 2u] = t->o_path;
    }

    /* Cover external modules, embedded data, the PAL and runtime headers.
     * Use the same sorted path + NUL + file digest framing as Stage 2. */
    if (!hash_workspace_sources(crates, crate_count, STAGE1_WS, extra, extra_count, out_source_dig)) {
        goto cleanup;
    }

    {
        bool pool_ok = run_parallel_compile_tasks(cfg, cc, rt_dir, false, tasks, task_count,
                                                  crates, crate_count, NULL, false, &elapsed_ms);
        bool records_ok = read_compile_results(tasks, task_count, results, &passed);
        for (i = 0u; i < crate_count; i += 1u) {
            if (results[i].linkable) { compiled_crates += 1u; }
        }
        (void)printf("blaze-bootstrap: %lu / %lu crates compiled to .o\n",
                     (unsigned long)compiled_crates, (unsigned long)crate_count);
        (void)fflush(stdout);
        if (!records_ok || !audit_object_collisions(tasks, task_count, results, audit_path,
                                                    false, &collisions)) { goto cleanup; }
        if (!pool_ok || passed != task_count || collisions != 0u) {
            (void)fprintf(stderr, "error[stage1-link]: refusing incomplete Stage-1 link "
                          "(%lu / %lu units, %lu duplicate symbols); see %s\n",
                          (unsigned long)passed, (unsigned long)task_count,
                          (unsigned long)collisions, obj_dir);
            goto cleanup;
        }
    }
    if (compiled_crates != crate_count) {
        goto cleanup;
    }
    (void)printf("  compiled %lu crates + bin + 2 runtime shims in parallel (%llu ms, jobs=%u)\n",
                 (unsigned long)crate_count, (unsigned long long)elapsed_ms, cfg->jobs);

    if (mblaze_ddc_cc2 != NULL && mblaze_ddc_cc2[0] != '\0') {
        char ddc_c2[BOOTSTRAP_PATH_CAP];
        const char *argv_mb2[7];
        uint8_t d1[32];
        uint8_t d2[32];
        char h1[65];
        char h2[65];
        int rc = -1;

        if (!path_join2(ddc_c2, sizeof(ddc_c2), obj_dir, "blaze_bootstrap_bin_cc2.c") ||
            !clear_stage_output(ddc_c2)) {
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
            (void)clear_stage_output(ddc_c2);
        }
    }

    link_start = os_mono_ms();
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

    if (!hash_workspace_sources(crates, crate_count, STAGE1_WS, extra, extra_count, after_build) ||
        memcmp(out_source_dig, after_build, sizeof(after_build)) != 0) {
        (void)fprintf(stderr, "error[stage1]: source inputs changed or could not be verified\n");
        goto cleanup;
    }
    if (!cfg->no_cache && !cfg->verify_ddc &&
        (!prepare_sources(tasks, task_count, crates, crate_count, rt_dir, NULL, true) ||
         !publish_generated_c(cfg->out_dir, tasks, task_count))) { goto cleanup; }
    if (!sha256_file(out_stage1_bin, out_stage1_dig, bin_hex)) {
        goto cleanup;
    }
    (void)printf("  linked %s (%lu object files, link_ms=%llu, sha256: %s)\n",
                 out_stage1_bin, (unsigned long)task_count,
                 (unsigned long long)elapsed_ms_since(link_start), bin_hex);
    ok = true;

cleanup:
    if (!ok) { (void)clear_stage_output(out_stage1_bin); }
    if (ok && !cfg->keep_temp && tasks != NULL) {
        for (i = 0u; i < task_count; i += 1u) {
            if (tasks[i].run_mblaze) {
                (void)clear_stage_output(tasks[i].c_path);
            }
            (void)clear_stage_output(tasks[i].o_path);
        }
    }
    free(results);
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
        "        if cur > self.cap { return Err(AllocError); }\n",
        "        let addr = unsafe { self.buf.add(cur) as usize };\n",
        "        let mask = align - 1usize;\n",
        "        let padding = (align - (addr & mask)) & mask;\n",
        "        if padding > self.cap - cur { return Err(AllocError); }\n",
        "        let aligned = cur + padding;\n",
        "        if size > self.cap - aligned { return Err(AllocError); }\n",
        "        let end = aligned + size;\n",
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
    char tmp[BOOTSTRAP_PATH_CAP];
    FILE *f = cache_temp(tmp, path);
    size_t i;
    if (f == NULL) {
        (void)fprintf(stderr, "error[subset29]: cannot write '%s'\n", path);
        return false;
    }
    for (i = 0u; i < sizeof(LINES) / sizeof(LINES[0]); i += 1u) {
        size_t len = strlen(LINES[i]);
        if (fwrite(LINES[i], 1u, len, f) != len) {
            (void)fclose(f);
            (void)clear_stage_output(tmp);
            return false;
        }
    }
    if (fclose(f) != 0) {
        (void)clear_stage_output(tmp);
        return false;
    }
    return cache_commit(tmp, path);
}

typedef struct Subset29CrateSpec {
    const char *name;
    const char *ws_dir;
    const char *dflags[4];
    size_t dflag_count;
} Subset29CrateSpec;

static const Subset29CrateSpec SUBSET29_CRATES[29] = {
    { "blaze_blake3",     "crates/blaze-blake3",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sha256",     "crates/blaze-sha256",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sha1",       "crates/blaze-sha1",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sfi_verify", "crates/blaze-sfi-verify", { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_unicode",    "crates/blaze-unicode",    { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_memchr",     "crates/blaze-memchr",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_leb128",     "crates/blaze-leb128",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_bitflags",   "crates/blaze-bitflags",   { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_int",        "crates/blaze-int",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_fixed",      "crates/blaze-fixed",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_text_size",  "crates/blaze-text-size",  { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_rng",        "crates/blaze-rng",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_phf",        "crates/blaze-phf",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_sniff",      "crates/blaze-sniff",      { NULL, NULL, NULL, NULL }, 0u },
    { "edition",          "crates/edition",          { NULL, NULL, NULL, NULL }, 0u },
    { "rustc_lexer",      "crates/rustc_lexer",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_query",      "crates/blaze-query",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_own",        "crates/blaze-own",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_hex",        "crates/blaze-hex",        { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_base64",     "crates/blaze-base64",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_zstd",       "crates/blaze-zstd",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_deflate",    "crates/blaze-deflate",    { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_glob",       "crates/blaze-glob",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_radix",      "crates/blaze-radix",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_paths",      "crates/blaze-paths",      { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_spin",       "crates/blaze-spin",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_data",       "crates/blaze-data",       { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_semver",     "crates/blaze-semver",     { NULL, NULL, NULL, NULL }, 0u },
    { "blaze_queue",      "crates/blaze-queue",      { NULL, NULL, NULL, NULL }, 0u }
};

/* Generated sources live under --out-dir. Bind their stable basename and
 * digest to the checked-in inputs, independent of the output location. */
static bool hash_generated_source(const char *path, uint8_t manifest[32]) {
    Sha256Ctx hash;
    const char *slash = strrchr(path, '/');
    sha256_init(&hash);
    cache_string(&hash, "mblaze-generated");
    sha256_update(&hash, manifest, 32u);
    cache_string(&hash, slash != NULL ? slash + 1 : path);
    if (!cache_hash_file(&hash, path)) { return false; }
    sha256_final(&hash, manifest);
    return true;
}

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
    const char *link_objs[sizeof(SUBSET29_CRATES) / sizeof(SUBSET29_CRATES[0]) + 4u];
    SourceReceipt before = {driver_c, qmono_rs, {0}}, after = {driver_c, qmono_rs, {0}};
    uint8_t bin_dig[32];
    char bin_hex[65];
    char tip_hex[65];
    uint64_t compile_ms = UINT64_C(0);
    uint64_t link_t0;
    uint64_t link_ms;
    MbBootstrapHop hop0;
    size_t i;
    bool ok = false;
    bool generated = false;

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
    if (!os_mkdir_p(obj_dir) || !clear_stage_output(hop_path) ||
        !clear_stage_output(live_bin)) {
        return false;
    }
    if (!os_is_file(driver_c)) {
        (void)fprintf(stderr, "error[subset29]: expected a regular driver file at '%s'\n", driver_c);
        return false;
    }

    /* Verify live Stage-1 blaze-bootstrap workspace graph discovery. */
    discovered = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(Stage1Crate));
    if (discovered == NULL) {
        return false;
    }
    if (path_kind("crates/blaze-bootstrap/Cargo.toml") != PATH_MISSING) {
        if (!discover_workspace_crates(mblaze_bin, "crates/blaze-bootstrap", discovered,
                                    BOOTSTRAP_MAX_CRATES, &discovered_count)) {
            goto cleanup;
        }
        (void)printf("  PASS [discover]: crates/blaze-bootstrap topological graph = %lu crates\n",
                     (unsigned long)discovered_count);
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

        if (!format_text(t->label, sizeof(t->label), "%s", SUBSET29_CRATES[i].name)) { goto cleanup; }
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
    }

    /* Task 29: monomorphized blaze-queue ArrayQueue<u64> live exercise */
    {
        ParallelCompileTask *t = &tasks[crate_count];
        size_t a = 0u;
        if (!format_text(t->label, sizeof(t->label), "queue_mono")) { goto cleanup; }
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
        if (!format_text(t->label, sizeof(t->label), "mblaze_std_shim")) { goto cleanup; }
        t->run_mblaze = false;
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", std_shim_c)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_std_shim.o")) { goto cleanup; }
        link_objs[crate_count + 1u] = t->o_path;
    }

    /* Task 31: mblaze_sys_bridge.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 2u];
        if (!format_text(t->label, sizeof(t->label), "mblaze_sys_bridge")) { goto cleanup; }
        t->run_mblaze = false;
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", sys_bridge_c)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "mblaze_sys_bridge.o")) { goto cleanup; }
        link_objs[crate_count + 2u] = t->o_path;
    }

    /* Task 32: link_real_crates_driver.c */
    {
        ParallelCompileTask *t = &tasks[crate_count + 3u];
        if (!format_text(t->label, sizeof(t->label), "link_real_crates_driver")) { goto cleanup; }
        t->run_mblaze = false;
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", driver_c)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "driver.o")) { goto cleanup; }
        link_objs[crate_count + 3u] = t->o_path;
    }

    if (!write_queue_mono_rs(qmono_rs)) { goto cleanup; }
    generated = true;
    if (!run_parallel_compile_tasks(cfg, cc, rt_dir, true, tasks, task_count,
                                    discovered, discovered_count, &before, false, &compile_ms)) {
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
    link_ms = elapsed_ms_since(link_t0);

    if (!sha256_file(live_bin, bin_dig, bin_hex)) {
        goto cleanup;
    }
    (void)printf("  PASS [parallel-29]: compiled 29/29 crates + 4 units in %llu ms (jobs=%u), linked in %llu ms\n"
                 "    binary: %s (sha256: %s)\n",
                 (unsigned long long)compile_ms, cfg->jobs, (unsigned long long)link_ms, live_bin, bin_hex);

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

    if (!prepare_sources(tasks, task_count, discovered, discovered_count, rt_dir, &after, true) ||
        memcmp(before.digest, after.digest, sizeof(before.digest)) != 0) {
        (void)fprintf(stderr, "error[subset29]: source inputs changed or could not be verified\n");
        goto cleanup;
    }
    if (!publish_generated_c(cfg->out_dir, tasks, task_count)) { goto cleanup; }
    /* Emit & cryptographically verify canonical BZHC01 BootstrapHop Merkle attestation */
    memset(&hop0, 0, sizeof(hop0));
    hop0.hop_index = 0u;
    memset(hop0.prev_hop_hash, 0, MB_HOP_HASH_LEN);
    memcpy(hop0.compiler_hash, stage0_dig, MB_HOP_HASH_LEN);
    memcpy(hop0.source_tree_hash, before.digest, MB_HOP_HASH_LEN);
    memcpy(hop0.output_seed_hash, bin_dig, MB_HOP_HASH_LEN);
    if (!mb_hop_version_tag_from_cstr(MB_RECEIPT_SUBSET, hop0.version_tag)) {
        goto cleanup;
    }
    if (!emit_and_verify_hop_chain(hop_path, &hop0, 1u, stage0_dig, tip_hex)) {
        goto cleanup;
    }

    ok = true;

cleanup:
    if (!ok) { (void)clear_stage_output(live_bin); (void)clear_stage_output(hop_path); }
    /* Planning can fail with a truncated pathname. Only remove complete paths. */
    if (!cfg->keep_temp && generated) {
        for (i = 0u; i < task_count; i += 1u) {
            if (tasks[i].run_mblaze) {
                (void)clear_stage_output(tasks[i].c_path);
            }
            (void)clear_stage_output(tasks[i].o_path);
        }
        (void)clear_stage_output(qmono_rs);
    }
    free(tasks);
    free(discovered);
    return ok;
}

/* Harness capabilities are compiled objects, never optimistic source probes.
 * Keep the required vocabulary here, and discover any new MB_HAVE_* guards in
 * the harness too so an added guard can never silently default to zero. */
static bool append_live_crate(Stage1Crate *crates, size_t *count, const char *name) {
    size_t i;
    char directory[128];
    Stage1Crate *crate;
    int n;
    for (i = 0u; i < *count; i += 1u) {
        if (strcmp(crates[i].name, name) == 0) { return true; }
    }
    if (*count >= BOOTSTRAP_MAX_CRATES || strlen(name) >= sizeof(directory) ||
        name[0] == '\0' ||
        strspn(name, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") != strlen(name) ||
        strspn(name, "0123456789") != 0u) { return false; }
    if (!format_text(directory, sizeof(directory), "%s", name)) { return false; }
    if (strncmp(name, "blaze_", 6u) == 0) {
        for (i = 0u; directory[i] != '\0'; i += 1u) {
            if (directory[i] == '_') { directory[i] = '-'; }
        }
    }
    crate = &crates[*count];
    if (!format_text(crate->name, sizeof(crate->name), "%s", name)) { return false; }
    n = snprintf(crate->crate_dir, sizeof(crate->crate_dir), "crates/%s", directory);
    if (n < 0 || (size_t)n >= sizeof(crate->crate_dir) ||
        !path_join3(crate->lib_path, sizeof(crate->lib_path), crate->crate_dir, "src", "lib.rs") ||
        !os_is_file(crate->lib_path)) {
        (void)fprintf(stderr, "error[stage1-live]: no crate source for MB_HAVE_%s\n", name);
        return false;
    }
    crate->is_blaze_sys = strcmp(name, "blaze_sys") == 0;
    *count += 1u;
    return true;
}

static bool collect_live_crates(Stage1Crate *crates, size_t *count, const char *harness) {
    static const char *const required[] = {
        "blaze_tar", "blaze_text", "blaze_semver", "blaze_data", "blaze_regex",
        "blaze_queue", "blaze_machine", "blaze_lex", "parser", "rustc_lexer"
    };
    FILE *f;
    static const char prefix[] = "MB_HAVE_";
    static const char ident[] = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_";
    size_t i, matched = 0u;
    int ch;
    bool ok = true;
    for (i = 0u; i < sizeof(required) / sizeof(required[0]); i += 1u) {
        if (!append_live_crate(crates, count, required[i])) { return false; }
    }
    f = open_regular(harness);
    if (f == NULL) {
        (void)fprintf(stderr, "error[stage1-live]: cannot read harness '%s': %s\n",
                      harness, strerror(errno));
        return false;
    }
    /* A fixed-size fgets chunk can split either the prefix or its name. */
    while ((ch = fgetc(f)) != EOF) {
        char name[sizeof(crates[0].name)];
        size_t len = 0u;
        if (ch == 0) { ok = false; break; }
        matched = ch == prefix[matched] ? matched + 1u : (ch == prefix[0] ? 1u : 0u);
        if (matched != sizeof(prefix) - 1u) { continue; }
        matched = 0u;
        while ((ch = fgetc(f)) != EOF && ch != 0 && strchr(ident, ch) != NULL) {
            if (len == sizeof(name) - 1u) { ok = false; break; }
            name[len++] = (char)ch;
        }
        name[len] = '\0';
        if (!ok || ch == 0 || !append_live_crate(crates, count, name)) { ok = false; break; }
    }
    if (ferror(f)) { ok = false; }
    if (fclose(f) != 0) { ok = false; }
    if (!ok) { (void)fprintf(stderr, "error[stage1-live]: cannot scan guards in '%s'\n", harness); }
    return ok;
}

static bool run_stage1_live(const BootstrapCfg *cfg, const CompilerInfo *cc,
                            const char *mblaze_bin, const uint8_t stage0_dig[32]) {
    static const char STAGE1_WS[] = "crates/blaze-bootstrap";
    char dir[BOOTSTRAP_PATH_CAP], obj_dir[BOOTSTRAP_PATH_CAP], rt[BOOTSTRAP_PATH_CAP];
    char pal[BOOTSTRAP_PATH_CAP], harness[BOOTSTRAP_PATH_CAP], mono_rs[BOOTSTRAP_PATH_CAP];
    char header[BOOTSTRAP_PATH_CAP], header_tmp[BOOTSTRAP_PATH_CAP];
    char binary[BOOTSTRAP_PATH_CAP], receipt[BOOTSTRAP_PATH_CAP], audit[BOOTSTRAP_PATH_CAP];
    char link_log[BOOTSTRAP_PATH_CAP], exec_log[BOOTSTRAP_PATH_CAP];
    Stage1Crate *crates = NULL;
    ParallelCompileTask *tasks = NULL;
    CompileResult *results = NULL;
    const char **objects = NULL;
    size_t graph_count = 0u, count = 0u, task_count = 0u, passed = 0u, collisions = 0u, linked = 0u, i;
    size_t graph_passed = 0u, extras_total = 0u, extras_passed = 0u, linkable_crates = 0u;
    uint64_t compile_ms = 0u, start, link_ms, exec_ms;
    SourceReceipt before = {harness, NULL, {0}}, after = {harness, NULL, {0}};
    uint8_t binary_digest[32];
    char binary_hex[65], tip[65];
    MbBootstrapHop hop;
    FILE *manifest = NULL;
    bool ok = false;
    int rc = -1;

    (void)printf("\n=== Stage-1 live workspace compile and subsystem checks (zero -D hacks) ===\n");
    if (!path_join2(dir, sizeof(dir), cfg->out_dir, "stage1_live") ||
        !path_join2(obj_dir, sizeof(obj_dir), dir, "obj") ||
        !path_join2(rt, sizeof(rt), cfg->mblaze_dir, "runtime") ||
        !path_join2(pal, sizeof(pal), rt, "blaze_sys_c99.rs") ||
        !path_join3(harness, sizeof(harness), cfg->mblaze_dir, "tests", "stage1_live_harness.c") ||
        !path_join3(mono_rs, sizeof(mono_rs), cfg->mblaze_dir, "tests", "stage1_live_mono.rs") ||
        !path_join2(header, sizeof(header), dir, "stage1_live_manifest.h") ||
        !path_join2_exe(binary, sizeof(binary), dir, "stage1_live") ||
        !path_join2(receipt, sizeof(receipt), dir, "bootstrap_chain.bzhc01") ||
        !path_join2(audit, sizeof(audit), dir, "collisions.log") ||
        !path_join2(link_log, sizeof(link_log), dir, "link.err") ||
        !path_join2(exec_log, sizeof(exec_log), dir, "exec.log") ||
        !os_mkdir_p(obj_dir)) { return false; }
    if (!clear_stage_output(binary) || !clear_stage_output(receipt) ||
        !clear_stage_output(header) || !clear_stage_output(link_log) ||
        !clear_stage_output(exec_log)) { return false; }
    crates = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(*crates));
    if (crates == NULL ||
        !discover_workspace_crates(mblaze_bin, STAGE1_WS, crates,
                                 BOOTSTRAP_MAX_CRATES, &graph_count)) { goto cleanup; }
    count = graph_count;
    if (!collect_live_crates(crates, &count, harness)) { goto cleanup; }
    extras_total = count - graph_count;
    task_count = count + 4u;
    tasks = (ParallelCompileTask *)calloc(task_count, sizeof(*tasks));
    results = (CompileResult *)calloc(task_count, sizeof(*results));
    objects = (const char **)calloc(task_count, sizeof(*objects));
    if (tasks == NULL || results == NULL || objects == NULL) { goto cleanup; }
    for (i = 0u; i < count + 3u; i += 1u) {
        ParallelCompileTask *t = &tasks[i];
        int n;
        if (i < count) {
            size_t a = 0u;
            if (!format_text(t->label, sizeof(t->label), "%s", crates[i].name)) { goto cleanup; }
            t->run_mblaze = true;
            n = snprintf(t->c_path, sizeof(t->c_path), "%s/%03lu_%s.c",
                         obj_dir, (unsigned long)i, t->label);
            if (n < 0 || (size_t)n >= sizeof(t->c_path)) { goto cleanup; }
            t->mblaze_argv[a++] = mblaze_bin;
            t->mblaze_argv[a++] = "--lib";
            t->mblaze_argv[a++] = "--max-errors";
            t->mblaze_argv[a++] = "1";
            if (crates[i].is_blaze_sys) {
                t->mblaze_argv[a++] = "--crate-name";
                t->mblaze_argv[a++] = "blaze_sys";
                t->mblaze_argv[a++] = pal;
            } else {
                t->mblaze_argv[a++] = "--workspace";
                if (i < graph_count) {
                    t->mblaze_argv[a++] = STAGE1_WS;
                    t->mblaze_argv[a++] = "--workspace-pkg";
                    t->mblaze_argv[a++] = crates[i].name;
                } else {
                    t->mblaze_argv[a++] = crates[i].crate_dir;
                }
            }
            t->mblaze_argv[a++] = "-o";
            t->mblaze_argv[a++] = t->c_path;
            t->mblaze_argv[a] = NULL;
        } else if (i < count + 2u) {
            const char *stem = i == count ? "mblaze_std_shim" : "mblaze_sys_bridge";
            char file[64];
            if (!format_text(t->label, sizeof(t->label), "%s", stem)) { goto cleanup; }
            if (!format_text(file, sizeof(file), "%s.c", stem)) { goto cleanup; }
            if (!path_join2(t->c_path, sizeof(t->c_path), rt, file)) { goto cleanup; }
            t->strict_warnings = true;
        } else {
            size_t a = 0u;
            if (!format_text(t->label, sizeof(t->label), "stage1_live_mono")) { goto cleanup; }
            t->run_mblaze = true;
            n = snprintf(t->c_path, sizeof(t->c_path), "%s/stage1_live_mono.c", obj_dir);
            if (n < 0 || (size_t)n >= sizeof(t->c_path)) { goto cleanup; }
            t->mblaze_argv[a++] = mblaze_bin;
            t->mblaze_argv[a++] = "--lib";
            t->mblaze_argv[a++] = "--max-errors";
            t->mblaze_argv[a++] = "1";
            t->mblaze_argv[a++] = "--crate-name";
            t->mblaze_argv[a++] = "stage1_live_mono";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_fixed=crates/blaze-fixed/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_int=crates/blaze-int/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_memchr=crates/blaze-memchr/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_own=crates/blaze-own/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_blake3=crates/blaze-blake3/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_hex=crates/blaze-hex/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_leb128=crates/blaze-leb128/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_swiss=crates/blaze-swiss/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_hash=crates/blaze-hash/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_ids=crates/blaze-ids/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_id=crates/blaze-id/src/lib.rs";
            t->mblaze_argv[a++] = "--extern"; t->mblaze_argv[a++] = "blaze_code=crates/blaze-code/src/lib.rs";
            t->mblaze_argv[a++] = mono_rs;
            t->mblaze_argv[a++] = "-o";
            t->mblaze_argv[a++] = t->c_path;
            t->mblaze_argv[a] = NULL;
        }
        n = snprintf(t->o_path, sizeof(t->o_path), "%s/%03lu_%s.o",
                     obj_dir, (unsigned long)i, t->label);
        if (n < 0 || (size_t)n >= sizeof(t->o_path)) { goto cleanup; }
    }
    /* A compile failure is data in live mode; a missing result is a pool error. */
    if (!run_parallel_compile_tasks(cfg, cc, rt, false, tasks, count + 3u,
                                    crates, graph_count, &before, true, &compile_ms)) { goto cleanup; }
    if (!read_compile_results(tasks, count + 3u, results, &passed)) { goto cleanup; }
    for (i = 0u; i < graph_count; i += 1u) {
        if (results[i].status == COMPILE_PASS_OBJ) { graph_passed += 1u; }
    }
    for (i = graph_count; i < count; i += 1u) {
        if (results[i].status == COMPILE_PASS_OBJ) { extras_passed += 1u; }
    }
    (void)printf("blaze-bootstrap: %lu / %lu crates compiled to .o\n",
                 (unsigned long)graph_passed, (unsigned long)graph_count);
    (void)printf("companion subsystems: %lu / %lu crates compiled to .o\n",
                 (unsigned long)extras_passed, (unsigned long)extras_total);
    if (!audit_object_collisions(tasks, count + 3u, results, audit, true, &collisions)) { goto cleanup; }
    if (!results[count].linkable || !results[count + 1u].linkable) {
        (void)fprintf(stderr, "error[stage1-live]: strict runtime shim build/audit failed\n");
        goto cleanup;
    }
    {
        for (i = 0u; i < count; i += 1u) {
            if (results[i].linkable) { linkable_crates += 1u; }
        }
        manifest = cache_temp(header_tmp, header);
        if (manifest == NULL) { goto cleanup; }
        if (fprintf(manifest,
                    "/* Generated from audited object results by bootstrap.c (zero -D hacks). */\n"
                    "#ifndef MB_STAGE1_LIVE_MANIFEST_H\n#define MB_STAGE1_LIVE_MANIFEST_H\n"
                    "#define MB_STAGE1_GRAPH_TOTAL %luu\n"
                    "#define MB_STAGE1_GRAPH_PASSED %luu\n"
                    "#define MB_STAGE1_EXTRAS_TOTAL %luu\n"
                    "#define MB_STAGE1_EXTRAS_PASSED %luu\n"
                    "#define MB_STAGE1_LINKED_CRATES %luu\n"
                    "#define MB_STAGE1_COLLISIONS %luu\n"
                    "#define MB_STAGE1_LIVE_MONO %d\n",
                    (unsigned long)graph_count, (unsigned long)graph_passed,
                    (unsigned long)extras_total, (unsigned long)extras_passed,
                    (unsigned long)linkable_crates, (unsigned long)collisions,
                    results[count + 2u].linkable ? 1 : 0) < 0) {
            goto cleanup;
        }
        for (i = 0u; i < count; i += 1u) {
            if (fprintf(manifest, "#define MB_HAVE_%s %d\n", crates[i].name,
                        results[i].linkable ? 1 : 0) < 0) { goto cleanup; }
        }
        if (fputs("#endif\n", manifest) < 0) { goto cleanup; }
        {
            int close_rc = fclose(manifest);
            manifest = NULL;
            if (close_rc != 0) { (void)clear_stage_output(header_tmp); goto cleanup; }
            if (!cache_commit(header_tmp, header) ||
                !hash_generated_source(header, before.digest)) { goto cleanup; }
        }
    }
    {
        ParallelCompileTask *t = &tasks[count + 3u];
        size_t harness_passed = 0u;
        if (!format_text(t->label, sizeof(t->label), "stage1_live_harness")) { goto cleanup; }
        if (!format_text(t->c_path, sizeof(t->c_path), "%s", harness)) { goto cleanup; }
        if (!path_join2(t->o_path, sizeof(t->o_path), obj_dir, "harness.o")) { goto cleanup; }
        t->extra_include = dir;
        t->strict_warnings = true;
        if (!run_parallel_compile_tasks(cfg, cc, rt, true, t, 1u, NULL, 0u, NULL, false, NULL) ||
            !read_compile_results(t, 1u, &results[count + 3u], &harness_passed) ||
            harness_passed != 1u) {
            (void)fprintf(stderr, "error[stage1-live]: strict harness compile failed; see %s\n", t->cc_log);
            goto cleanup;
        }
    }
    for (i = 0u; i < task_count; i += 1u) {
        if (results[i].linkable) { objects[linked++] = tasks[i].o_path; }
    }
    if (linkable_crates == 0u) {
        (void)fprintf(stderr, "error[stage1-live]: no collision-free crates to execute\n");
        goto cleanup;
    }
    start = os_mono_ms();
    {
        const char *flags[] = {"-fsanitize=address,undefined", "-fno-sanitize-recover=all"};
        if (!cc_compile_logged(cc, "-O2", false, NULL, flags, cfg->sanitize ? 2u : 0u,
                                objects, linked, binary, link_log, NULL)) {
            (void)fprintf(stderr, "error[stage1-live]: link failed; see %s\n", link_log);
            goto cleanup;
        }
    }
    link_ms = elapsed_ms_since(start);
    start = os_mono_ms();
    {
        const char *args[] = {binary, NULL};
        char output[65536] = {0};
        size_t len = 0u;
        bool ran = os_spawn_capture(args, false, output, sizeof(output), &len, &rc, true, NULL);
        if (!write_binary_file(exec_log, (const uint8_t *)output, len)) { goto cleanup; }
        (void)fputs(output, stdout);
        if (!ran || len == sizeof(output) - 1u) {
            (void)fprintf(stderr, "error[stage1-live]: execution failed/truncated (exit %d); see %s\n",
                          rc, exec_log);
            goto cleanup;
        }
    }
    exec_ms = elapsed_ms_since(start);
    if (!prepare_sources(tasks, count + 3u, crates, graph_count, rt, &after, true) ||
        !hash_generated_source(header, after.digest) ||
        memcmp(before.digest, after.digest, sizeof(before.digest)) != 0) {
        (void)fprintf(stderr, "error[stage1-live]: source inputs changed or could not be verified\n");
        goto cleanup;
    }
    if (!publish_generated_c(cfg->out_dir, tasks, count + 3u) ||
        !sha256_file(binary, binary_digest, binary_hex)) { goto cleanup; }
    memset(&hop, 0, sizeof(hop));
    memcpy(hop.compiler_hash, stage0_dig, 32u);
    memcpy(hop.source_tree_hash, before.digest, 32u);
    memcpy(hop.output_seed_hash, binary_digest, 32u);
    if (!mb_hop_version_tag_from_cstr(MB_RECEIPT_LIVE, hop.version_tag) ||
        !emit_and_verify_hop_chain(receipt, &hop, 1u, stage0_dig, tip)) { goto cleanup; }
    (void)printf("  stage1-live: %lu / %lu bootstrap + %lu / %lu companion compiled to .o; "
                 "%lu linked (0 -D hacks, %lu collisions), "
                 "compile_ms=%llu link_ms=%llu exec_ms=%llu\n  sha256: %s\n",
                 (unsigned long)graph_passed, (unsigned long)graph_count,
                 (unsigned long)extras_passed, (unsigned long)extras_total,
                 (unsigned long)linkable_crates, (unsigned long)collisions,
                 (unsigned long long)compile_ms, (unsigned long long)link_ms,
                 (unsigned long long)exec_ms, binary_hex);
    ok = true;
cleanup:
    if (manifest != NULL) {
        (void)fclose(manifest);
        (void)clear_stage_output(header_tmp);
    }
    if (!ok) { (void)clear_stage_output(binary); (void)clear_stage_output(receipt); }
    free(objects);
    free(results);
    free(tasks);
    free(crates);
    return ok;
}

static bool run_stage1_hello(const BootstrapCfg *cfg, const char *stage1_bin) {
    static const char manifest[] =
        "[package]\nname = \"stage1-hello\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n"
        "[[bin]]\nname = \"stage1-hello\"\npath = \"src/main.rs\"\n";
    /* The offline Stage-1 CLI always reads a lockfile next to the manifest. */
    static const char lockfile[] =
        "version = 4\n\n[[package]]\nname = \"stage1-hello\"\nversion = \"0.1.0\"\n";
    char smoke_dir[BOOTSTRAP_PATH_CAP];
    char pkg_dir[BOOTSTRAP_PATH_CAP];
    char src_dir[BOOTSTRAP_PATH_CAP];
    char manifest_path[BOOTSTRAP_PATH_CAP];
    char lock_path[BOOTSTRAP_PATH_CAP];
    char source_path[BOOTSTRAP_PATH_CAP];
    char main_path[BOOTSTRAP_PATH_CAP];
    char hello_bin[BOOTSTRAP_PATH_CAP];
    uint8_t source[4096];
    char output[512];
    FILE *f;
    size_t len, output_len;
    bool read_ok;
    uint64_t start_ms;
    int rc = -1;
    const char *const argv_help[] = { stage1_bin, "--help", NULL };
    const char *const argv_build[] = {
        stage1_bin, "build", "--manifest-path", manifest_path,
        "-p", "stage1-hello", "--bin", "stage1-hello", "-o", hello_bin, NULL
    };
    const char *const argv_run[] = { hello_bin, NULL };

    if (!os_spawn(argv_help, true, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[stage2-smoke]: '%s --help' failed (exit %d)\n",
                      stage1_bin, rc);
        return false;
    }
    if (!path_join2(smoke_dir, sizeof(smoke_dir), cfg->out_dir, "stage2_smoke") ||
        !path_join2(pkg_dir, sizeof(pkg_dir), smoke_dir, "hello_pkg") ||
        !path_join2(src_dir, sizeof(src_dir), pkg_dir, "src") ||
        !path_join2(manifest_path, sizeof(manifest_path), pkg_dir, "Cargo.toml") ||
        !path_join2(lock_path, sizeof(lock_path), pkg_dir, "Cargo.lock") ||
        !path_join2(main_path, sizeof(main_path), src_dir, "main.rs") ||
        !path_join3(source_path, sizeof(source_path), cfg->mblaze_dir, "tests", "01_hello.rs") ||
        !path_join2_exe(hello_bin, sizeof(hello_bin), smoke_dir, "hello") ||
        !os_mkdir_p(src_dir)) {
        (void)fprintf(stderr, "error[stage2-smoke]: cannot prepare hello package\n");
        return false;
    }

    f = open_regular(source_path);
    if (f == NULL) {
        (void)fprintf(stderr, "error[stage2-smoke]: cannot open '%s': %s\n",
                      source_path, strerror(errno));
        return false;
    }
    len = fread(source, 1u, sizeof(source), f);
    read_ok = fgetc(f) == EOF && feof(f) && !ferror(f);
    if (fclose(f) != 0 || !read_ok) {
        (void)fprintf(stderr, "error[stage2-smoke]: cannot read complete '%s'\n", source_path);
        return false;
    }
    if (!write_binary_file(manifest_path, (const uint8_t *)manifest, sizeof(manifest) - 1u) ||
        !write_binary_file(lock_path, (const uint8_t *)lockfile, sizeof(lockfile) - 1u) ||
        !write_binary_file(main_path, source, len) || !clear_stage_output(hello_bin)) {
        return false;
    }

    start_ms = os_mono_ms();
    if (!os_spawn(argv_build, false, NULL, 0u, NULL, &rc) || !os_is_file(hello_bin)) {
        (void)fprintf(stderr, "error[stage2-smoke]: failed to build '%s' (exit %d)\n",
                      hello_bin, rc);
        return false;
    }
    if (!os_spawn_capture(argv_run, false, output, sizeof(output), &output_len, &rc,
                          false, NULL)) {
        (void)fprintf(stderr, "error[stage2-smoke]: '%s' failed (exit %d)\n", hello_bin, rc);
        return false;
    }
    if (!matches_hello(output, output_len)) {
        (void)fprintf(stderr, "error[stage2-smoke]: unexpected stdout from '%s'\n"
                      "  expected: %s  actual: %s\n", hello_bin, EXPECTED_HELLO, output);
        return false;
    }
    (void)printf("  PASS [stage2-smoke] 01_hello.rs (hello_ms=%llu)\n",
                 (unsigned long long)elapsed_ms_since(start_ms));
    return true;
}

static bool run_stage_blaze_build(
    const BootstrapCfg *cfg,
    bool from_stage1,
    const char *driver_bin,
    char out_blaze_bin[BOOTSTRAP_PATH_CAP],
    uint8_t out_digest[32],
    char out_hex[65]
) {
    char dir[BOOTSTRAP_PATH_CAP];
    char jobs_str[32];
    const char *stage_label = from_stage1 ? "Stage 2" : "Stage 3";
    const char *stage_subdir = from_stage1 ? "stage2" : "stage3";
    const char *const argv_stage2[] = {
        driver_bin, "build", "--manifest-path", "Cargo.toml",
        "-p", "blaze-cli", "--bin", "blaze", "-o", out_blaze_bin, NULL
    };
    const char *const argv_stage3[] = {
        driver_bin, "build", "-p", "blaze-cli", "--bin", "blaze",
        "--aot-experimental", "--workers", jobs_str, "-o", out_blaze_bin, NULL
    };
    uint64_t start_ms, build_ms;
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

    if (!clear_stage_output(out_blaze_bin)) {
        return false;
    }
    start_ms = os_mono_ms();
    if (!os_spawn(from_stage1 ? argv_stage2 : argv_stage3, false, NULL, 0u, NULL, &rc)) {
        (void)fprintf(stderr, "error[%s]: '%s' failed building blaze-cli (exit %d)\n",
                      stage_label, driver_bin, rc);
        return false;
    }
    build_ms = elapsed_ms_since(start_ms);
    if (!os_is_file(out_blaze_bin)) {
        (void)fprintf(stderr, "error[%s]: expected output binary '%s' was not produced\n",
                      stage_label, out_blaze_bin);
        return false;
    }
    if (!sha256_file(out_blaze_bin, out_digest, out_hex)) {
        return false;
    }
    (void)printf("  built %s (%s_ms=%llu, sha256: %s)\n", out_blaze_bin, stage_subdir,
                 (unsigned long long)build_ms, out_hex);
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
                  "  --subset-29        Discover Stage-1 workspace graph, compile & link all 29 ready\n"
                  "                     real Blaze crates in parallel, run live, and emit a verified\n"
                  "                     BZHC01 BootstrapHop Merkle attestation receipt\n"
                  "  --stage1-live, --live-harness\n"
                  "                     Compile the workspace graph and run linked subsystems live\n"
                  "  --stage1, --stage1-link\n"
                  "                     Build and link the full Stage-1 bootstrap compiler\n"
                  "  --stage2-smoke     Run Stage-1 hello, build Stage 2/3 and verify the fixpoint\n"
                  "  --stage1-bin <p>   Use an existing Stage-1 compiler for --stage2-smoke\n"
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
                  "  -j, --jobs <N>     Workers, 1..1024 (default: online CPUs capped at 8)\n"
                  "  --no-cache         Disable C and object caching (automatic for --verify-ddc)\n"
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
    char output_root[BOOTSTRAP_PATH_CAP];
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
    const char *stage1_driver;
    uint8_t stage1_dig[32];
    uint8_t stage1_src_dig[32];
    uint8_t blaze_cli_src_dig[32], after_build[32];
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
    cfg.jobs = pool_jobs(0u);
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
        if (strcmp(arg, "--stage1-live") == 0 || strcmp(arg, "--live-harness") == 0) {
            cfg.stage1_live = true;
            continue;
        }
        if (strcmp(arg, "--stage1") == 0 || strcmp(arg, "--stage1-link") == 0) {
            cfg.stage1_link = true;
            continue;
        }
        if (strcmp(arg, "--stage2-smoke") == 0) {
            cfg.stage2_smoke = true;
            continue;
        }
        if (strcmp(arg, "--stage1-bin") == 0) {
            if (i + 1 >= argc || argv[i + 1][0] == '\0') {
                (void)fprintf(stderr, "error[cli]: '--stage1-bin' requires a binary path\n");
                return 2;
            }
            i += 1;
            cfg.stage1_bin_override = argv[i];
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
        if (strcmp(arg, "--no-cache") == 0) {
            cfg.no_cache = true;
            continue;
        }
        if (strcmp(arg, "--jobs") == 0 || strcmp(arg, "-j") == 0) {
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

    if (cfg.stage1_bin_override != NULL && (!cfg.stage2_smoke || cfg.stage1_link)) {
        (void)fprintf(stderr, "error[cli]: '--stage1-bin' requires '--stage2-smoke' "
                      "without '--stage1' or '--stage1-link'\n");
        return 2;
    }
    if ((cfg.stage1_live || cfg.stage1_link || cfg.stage2_smoke) &&
        (cfg.subset_29 || cfg.self_test || cfg.stage0_only)) {
        (void)fprintf(stderr, "error[cli]: Stage-1 and Stage-2 modes are incompatible with "
                      "'--smoke', '--subset-29', '--self-test', and '--stage0-only'\n");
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

    output_root_length = directory_name_length(cfg.out_dir);
    if (output_root_length == 0u || output_root_length >= sizeof(output_root)) {
        (void)fprintf(stderr, "error[bootstrap]: invalid output directory\n");
        return 1;
    }
    memcpy(output_root, cfg.out_dir, output_root_length);
    output_root[output_root_length] = '\0';
    cfg.out_dir = output_root;
    if (!path_join2(stage0_dir, sizeof(stage0_dir), cfg.out_dir, "stage0") ||
        !path_join2_exe(stage0_bin, sizeof(stage0_bin), stage0_dir, "mblaze")) {
        (void)fprintf(stderr, "error[stage0]: output path too long\n");
        return 1;
    }
    if (!os_mkdir_p(cfg.out_dir)) {
        return 1;
    }
    if (!directory_info(cfg.out_dir, &output_dir_info)) {
        (void)fprintf(stderr, "error[bootstrap]: cannot identify output directory '%s'\n", cfg.out_dir);
        return 1;
    }
    output_dir_known = true;
    if (!lock_output_dir(cfg.out_dir)) {
        (void)fprintf(stderr, "error[bootstrap]: cannot lock '%s'\n", cfg.out_dir);
        return 1;
    }
    if (!os_mkdir_p(stage0_dir)) { return 1; }

    (void)printf("\n=== Stage 0: C99 -> tools/mblaze ===\n");
    if (cfg.mblaze_bin_override != NULL && cfg.mblaze_bin_override[0] != '\0') {
        if (!local_binary(stage0_bin, sizeof(stage0_bin), cfg.mblaze_bin_override)) {
            (void)fprintf(stderr, "error[stage0]: --mblaze-bin '%s' not found\n",
                          cfg.mblaze_bin_override);
            return 1;
        }
        if (!sha256_file(stage0_bin, stage0_dig, stage0_sha)) {
            return 1;
        }
        (void)printf("  using prebuilt %s (sha256: %s)\n", stage0_bin, stage0_sha);
    } else {
        if (!build_stage0_mblaze(&cfg, &cc, "-O2", stage0_bin, stage0_dig, stage0_sha)) {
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

#ifdef _WIN32
    if ((cfg.stage1_live || cfg.stage1_bin_override == NULL) &&
        !check_stage1_layout(&cc, stage0_dir)) {
        return 1;
    }
#endif

    if (cfg.stage1_live) {
        if (!run_stage1_live(&cfg, &cc, stage0_bin, stage0_dig)) {
            return 1;
        }
        if (!cfg.stage1_link && !cfg.stage2_smoke) {
            return 0;
        }
    }

    if (!path_join2(hop_chain_path, sizeof(hop_chain_path), cfg.out_dir, "bootstrap_chain.bzhc01") ||
        !clear_stage_output(hop_chain_path)) {
        return 1;
    }
    if (cfg.stage1_bin_override != NULL) {
        if (!local_binary(stage1_bin, sizeof(stage1_bin), cfg.stage1_bin_override)) {
            (void)fprintf(stderr, "error[stage1]: invalid override '%s'\n", cfg.stage1_bin_override);
            return 1;
        }
        stage1_driver = stage1_bin;
        if (!sha256_file(stage1_driver, stage1_dig, NULL)) {
            return 1;
        }
        /* An externally supplied compiler is itself the available input artifact. */
        memcpy(stage1_src_dig, stage1_dig, sizeof(stage1_src_dig));
    } else {
        stage1_driver = stage1_bin;
        if (!run_stage1(&cfg, &cc, stage0_bin, cfg.verify_ddc ? ddc_bin2 : NULL,
                        stage1_bin, stage1_dig, stage1_src_dig)) {
            return 1;
        }
    }
    /* Stage 1 commits only to its artifact. Append a second hop only after
     * the two blaze-cli builds agree and their inputs still match. */
    {
        MbBootstrapHop hops[2];
        uint8_t hop0_dig[MB_HOP_HASH_LEN];

        const char *hop0_tag = (cfg.stage1_bin_override != NULL)
            ? MB_RECEIPT_OVERRIDE
            : MB_RECEIPT_STAGE1;
        memset(hops, 0, sizeof(hops));
        hops[0].hop_index = 0u;
        memset(hops[0].prev_hop_hash, 0, MB_HOP_HASH_LEN);
        memcpy(hops[0].compiler_hash, stage0_dig, MB_HOP_HASH_LEN);
        memcpy(hops[0].source_tree_hash, stage1_src_dig, MB_HOP_HASH_LEN);
        memcpy(hops[0].output_seed_hash, stage1_dig, MB_HOP_HASH_LEN);
        if (!mb_hop_version_tag_from_cstr(hop0_tag, hops[0].version_tag) ||
            !mb_hop_digest(&hops[0], hop0_dig)) {
            return 1;
        }

        if (cfg.stage1_link && !cfg.stage2_smoke) {
            return emit_and_verify_hop_chain(hop_chain_path, hops, 1u, stage0_dig, tip_hex) ? 0 : 1;
        }

        if ((cfg.stage2_smoke && !run_stage1_hello(&cfg, stage1_driver)) ||
            !hash_blaze_cli_sources(stage0_bin, blaze_cli_src_dig) ||
            !run_stage_blaze_build(&cfg, true, stage1_driver, stage2_bin, stage2_dig, stage2_hex) ||
            !run_stage_blaze_build(&cfg, false, stage2_bin, stage3_bin, stage3_dig, stage3_hex)) {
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

        if (!hash_blaze_cli_sources(stage0_bin, after_build) ||
            memcmp(blaze_cli_src_dig, after_build, 32u) != 0) {
            (void)fprintf(stderr, "FATAL[fixpoint]: blaze-cli inputs changed during build\n");
            return 1;
        }

        hops[1].hop_index = 1u;
        memcpy(hops[1].prev_hop_hash, hop0_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].compiler_hash, stage1_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].source_tree_hash, blaze_cli_src_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].output_seed_hash, stage2_dig, MB_HOP_HASH_LEN);
        memcpy(hops[1].stage2_eq_3_hash, stage3_dig, MB_HOP_HASH_LEN);
        if (!mb_hop_version_tag_from_cstr(MB_RECEIPT_FIXPOINT, hops[1].version_tag)) {
            return 1;
        }

        if (!emit_and_verify_hop_chain(hop_chain_path, hops, 2u, stage0_dig, tip_hex)) {
            return 1;
        }
    }

    (void)printf("FIXPOINT VERIFIED: sha256(stage2) == sha256(stage3) = %s\n", stage2_hex);
    return 0;
}
