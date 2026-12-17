/*
 * verify_chain.c — Zero-dependency ISO C99 Diverse Double-Compiling (DDC) &
 * SHA-256 bootstrap chain verifier for mblaze.
 *
 * Uses ONLY standard ISO C99 headers (<stdbool.h>, <stddef.h>, <stdint.h>,
 * <stdio.h>, <stdlib.h>, <string.h>) with a built-in FIPS 180-4 SHA-256
 * implementation (self-tested against NIST vectors on every invocation).
 *
 * Build:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
 *      tools/mblaze/src/verify_chain.c -o /tmp/verify_chain
 *
 * Usage:
 *   /tmp/verify_chain [--mblaze-dir tools/mblaze] [--cc1 clang] [--cc2 gcc] [--cc3 filcc]
 */
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------
 * Built-in FIPS 180-4 SHA-256 (pure ISO C99, zero external dependencies)
 * ------------------------------------------------------------------------- */

typedef struct MbSha256 {
    uint32_t state[8];
    uint64_t bit_len;
    uint8_t buf[64];
    size_t buf_len;
} MbSha256;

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

static uint32_t sha_rotr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(MbSha256 *ctx, const uint8_t block[64]) {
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
        uint32_t s0 = sha_rotr(w[i - 15u], 7u) ^ sha_rotr(w[i - 15u], 18u) ^ (w[i - 15u] >> 3u);
        uint32_t s1 = sha_rotr(w[i - 2u], 17u) ^ sha_rotr(w[i - 2u], 19u) ^ (w[i - 2u] >> 10u);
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
        uint32_t S1 = sha_rotr(e, 6u) ^ sha_rotr(e, 11u) ^ sha_rotr(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = sha_rotr(a, 2u) ^ sha_rotr(a, 13u) ^ sha_rotr(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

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

static void sha256_init(MbSha256 *ctx) {
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
    ctx->bit_len = UINT64_C(0);
    ctx->buf_len = 0u;
}

static void sha256_update(MbSha256 *ctx, const uint8_t *data, size_t len) {
    size_t i = 0u;
    ctx->bit_len += (uint64_t)len * UINT64_C(8);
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

static void sha256_final(MbSha256 *ctx, uint8_t out[32]) {
    size_t i;
    uint64_t bl = ctx->bit_len;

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

static bool sha256_self_test(void) {
    static const struct {
        const char *input;
        const char *expected_hex;
    } VECTORS[3] = {
        { "", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" },
        { "abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" },
        { "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
          "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" }
    };
    size_t i;
    for (i = 0u; i < 3u; i += 1u) {
        MbSha256 ctx;
        uint8_t dig[32];
        char hex[65];
        sha256_init(&ctx);
        sha256_update(&ctx, (const uint8_t *)VECTORS[i].input, strlen(VECTORS[i].input));
        sha256_final(&ctx, dig);
        sha256_to_hex(dig, hex);
        if (strcmp(hex, VECTORS[i].expected_hex) != 0) {
            (void)fprintf(stderr, "FATAL: built-in SHA-256 self-test failed on vector %lu\n", (unsigned long)i);
            return false;
        }
    }
    return true;
}

static bool sha256_file(const char *path, uint8_t out[32]) {
    FILE *f = fopen(path, "rb");
    MbSha256 ctx;
    uint8_t buf[4096];
    if (f == NULL) {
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
                (void)fclose(f);
                return false;
            }
            break;
        }
    }
    if (fclose(f) != 0) { return false; }
    sha256_final(&ctx, out);
    return true;
}

/* -------------------------------------------------------------------------
 * Compiler detection & DDC target definitions
 * ------------------------------------------------------------------------- */

typedef struct CompilerInfo {
    const char *bin;
    char quoted_bin[512];
    char version_line[256];
    const char *family;
    bool available;
} CompilerInfo;

/* Keep paths literal when passing a command to the macOS/Linux shell. */
static bool quote_path(char *dst, size_t cap, const char *path) {
    size_t pos = 0u;
    if (cap < 3u || path[0] == '\0') { return false; }
    dst[pos++] = '\'';
    while (*path != '\0') {
        if (*path == '\'') {
            if (cap - pos < 6u) { return false; }
            memcpy(dst + pos, "'\\''", 4u);
            pos += 4u;
        } else {
            if (cap - pos < 3u) { return false; }
            dst[pos++] = *path;
        }
        path++;
    }
    dst[pos++] = '\'';
    dst[pos] = '\0';
    return true;
}

static bool contains_ci(const char *hay, const char *needle) {
    size_t nlen = strlen(needle);
    size_t i;
    if (nlen == 0u) { return true; }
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
        if (j == nlen) { return true; }
    }
    return false;
}

/* Sizing and formatting evaluate the arguments twice. Keep them side-effect free. */
#define RUN_COMMAND(...) run_command(snprintf(NULL, 0, __VA_ARGS__), __VA_ARGS__)

static bool run_command(int need, const char *format, ...) {
    char *cmd;
    va_list args;
    int written;
    bool success;
    if (need < 0 || (uintmax_t)need >= SIZE_MAX) { return false; }
    cmd = malloc((size_t)need + 1u);
    if (cmd == NULL) { return false; }
    va_start(args, format);
    written = vsnprintf(cmd, (size_t)need + 1u, format, args);
    va_end(args);
    success = written == need && system(cmd) == 0;
    free(cmd);
    return success;
}

static void probe_compiler(const char *bin, CompilerInfo *out) {
    FILE *f;
    *out = (CompilerInfo){ .bin = bin, .family = "unknown" };
    if (bin == NULL || !quote_path(out->quoted_bin, sizeof(out->quoted_bin), bin)) {
        return;
    }
    if (!RUN_COMMAND("%s --version > /tmp/mblaze_vc_ccver.txt 2>&1", out->quoted_bin)) {
        /* Try -v for TinyCC */
        if (!RUN_COMMAND("%s -v > /tmp/mblaze_vc_ccver.txt 2>&1", out->quoted_bin)) {
            (void)remove("/tmp/mblaze_vc_ccver.txt");
            return;
        }
    }
    f = fopen("/tmp/mblaze_vc_ccver.txt", "rb");
    if (f != NULL) {
        if (fgets(out->version_line, (int)sizeof(out->version_line), f) != NULL) {
            size_t len = strlen(out->version_line);
            while (len > 0u && (out->version_line[len - 1u] == '\n' || out->version_line[len - 1u] == '\r')) {
                out->version_line[len - 1u] = '\0';
                len -= 1u;
            }
        } else {
            out->version_line[0] = '\0';
        }
        if (fclose(f) != 0) { out->version_line[0] = '\0'; }
    }
    (void)remove("/tmp/mblaze_vc_ccver.txt");
    if (out->version_line[0] == '\0') { return; }
    out->available = true;
    if (contains_ci(out->version_line, "fil-c") || contains_ci(out->version_line, "filc") || contains_ci(bin, "filcc")) {
        out->family = "filc";
    } else if (contains_ci(out->version_line, "clang")) {
        out->family = "clang";
    } else if (contains_ci(out->version_line, "tinycc") || contains_ci(out->version_line, "tcc")) {
        out->family = "tcc";
    } else if (contains_ci(out->version_line, "gcc") || contains_ci(out->version_line, "free software foundation")) {
        out->family = "gcc";
    } else if (contains_ci(out->version_line, "compcert")) {
        out->family = "compcert";
    } else {
        out->family = "other";
    }
}

static bool build_mblaze(
    const char *cc_bin,
    const char *opt_flag,
    const char *mblaze_dir,
    const char *out_bin
) {
    return RUN_COMMAND(
        "%s -std=c99 %s -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion "
        "%s/src/arena.c %s/src/diag.c %s/src/lexer.c %s/src/macro.c %s/src/clone.c "
        "%s/src/core_prelude.c %s/src/const_eval.c %s/src/trait_solver.c %s/src/workspace.c %s/src/process_pool.c "
        "%s/src/parser.c %s/src/resolve.c %s/src/emit_c99.c %s/src/main.c -lm -o %s",
        cc_bin, opt_flag,
        mblaze_dir, mblaze_dir,
        mblaze_dir, mblaze_dir, mblaze_dir, mblaze_dir,
        mblaze_dir, mblaze_dir, mblaze_dir, mblaze_dir,
        mblaze_dir, mblaze_dir, mblaze_dir, mblaze_dir,
        out_bin
    );
}

typedef struct ChainTarget {
    const char *rung;
    const char *path;
    bool is_lib;
    bool relative_to_mblaze_dir;
    int extern_mode; /* 0=none, 1=rung2, 2=wavee 5 crates, 3=blaze_unicode, 4=wavef 5 crates, 5=blaze_int */
    bool harness_obj;
} ChainTarget;

static const ChainTarget TARGETS[] = {
    { "Rung 0",  "tests/01_hello.rs",                          false, true,  0, false },
    { "Rung 0",  "tests/02_fib_loop.rs",                       false, true,  0, false },
    { "Rung 0",  "tests/03_enum_match.rs",                     false, true,  0, false },
    { "Rung 0",  "tests/04_struct_methods.rs",                 false, true,  0, false },
    { "Rung 0",  "tests/05_using_alloc.rs",                    false, true,  0, false },
    { "Rung 0",  "tests/06_modules_use.rs",                    false, true,  0, false },
    { "Rung 0",  "tests/07_generics_option_result.rs",         false, true,  0, false },
    { "Rung 0",  "tests/08_traits_dispatch.rs",                false, true,  0, false },
    { "Rung 0",  "tests/09_closures_for.rs",                   false, true,  0, false },
    { "Rung 0",  "tests/10_tuples_ptrs_qmark.rs",              false, true,  0, false },
    { "Rung 1",  "tests/11_rung1_macros_iflet_patterns.rs",    false, true,  0, false },
    { "Rung 1",  "tests/12_rung1_assoc_dyn_impl_trait.rs",     false, true,  0, false },
    { "Rung 1",  "tests/13_rung1_core_frame_vec_soa_cow.rs",   false, true,  0, false },
    { "Rung 1b", "tests/14_rung1b_syntax_2024_with_ranges.rs", false, true,  0, false },
    { "Rung 2",  "tests/15_rung2_extern_crates.rs",            false, true,  1, false },
    { "Wave D",  "tests/16_waved_offset_labels_slices.rs",     false, true,  0, false },
    { "Wave E",  "tests/17_wavee_full_crates.rs",              false, true,  0, false },
    { "Wave E",  "tests/18_wavee_live_real_crates.rs",         false, true,  2, false },
    { "Wave F",  "tests/19_wavef_engines_and_crates.rs",       false, true,  0, false },
    { "Wave F",  "tests/20_wavef_live_foundation_crates.rs",   false, true,  4, false },
    { "Wave G",  "tests/21_waveg_core_prelude_and_gats.rs",    false, true,  0, false },
    { "Wave G",  "tests/22_waveg_live_blake3_sha1_sfi_textsize_sniff.rs", false, true, 6, false },
    { "Wave H",  "tests/23_waveh_live_spine_crates.rs",        false, true,  7, false },
    { "Wave I",  "tests/24_wavei_live_deflate_glob_radix.rs",  false, true, 10, false },
    { "Wave J",  "tests/25_wavej_live_paths_spin_data_semver_queue.rs", false, true, 15, false },
    { "Wave K",  "tests/26_wavek_live_text_units_tar_cond.rs", false, true, 21, false },
    { "Wave K",  "tests/27_wavek_live_regex_roots_meter_reclaim_trace_machine.rs", false, true, 22, false },
    { "Rung 1a", "crates/blaze-mem/src/align.rs",              true,  false, 0, true  },
    { "Rung 1b", "crates/blaze-mem/src/racy.rs",               true,  false, 0, true  },
    { "Rung 1a", "crates/blaze-own/src/found.rs",              true,  false, 0, false },
    { "Rung 1a", "crates/blaze-own/src/disjoint_ranges.rs",    true,  false, 0, true  },
    { "Rung 1a", "crates/blaze-own/src/xxhash.rs",             true,  false, 0, true  },
    { "Rung 1b", "crates/blaze-own/src/error.rs",              true,  false, 0, false },
    { "Rung 1a", "crates/blaze-own/src/plant.rs",              true,  false, 0, false },
    { "Rung 1a", "crates/blaze-own/src/cow.rs",                true,  false, 0, false },
    { "Rung 1b", "crates/blaze-own/src/macros.rs",             true,  false, 0, false },
    { "Rung 1b", "crates/blaze-own/src/make.rs",               true,  false, 0, false },
    { "Rung 1b", "crates/blaze-own/src/sorted_slice.rs",       true,  false, 0, false },
    { "Rung 1b", "crates/blaze-fixed/src/brand.rs",            true,  false, 0, false },
    { "Rung 1a", "crates/blaze-fixed/src/planted.rs",          true,  false, 0, false },
    { "Rung 2a", "crates/blaze-format-core/src/placed.rs",     true,  false, 0, false },
    { "Rung 2a", "crates/blaze-format-core/src/planted.rs",    true,  false, 0, false },
    { "Rung 3a", "tests/line_break_root.rs",                   true,  true,  0, true  },
    { "Wave E",  "crates/blaze-fixed/src/lib.rs",              true,  false, 0, false },
    { "Wave E",  "crates/edition/src/lib.rs",                  true,  false, 0, false },
    { "Wave E",  "crates/blaze-unicode/src/lib.rs",            true,  false, 0, false },
    { "Wave E",  "crates/blaze-phf/src/lib.rs",                true,  false, 0, false },
    { "Wave E",  "crates/blaze-int/src/lib.rs",                true,  false, 0, false },
    { "Wave E",  "crates/rustc_lexer/src/lib.rs",              true,  false, 3, false },
    { "Wave F",  "crates/blaze-rng/src/lib.rs",                true,  false, 0, false },
    { "Wave F",  "crates/blaze-leb128/src/lib.rs",             true,  false, 0, false },
    { "Wave F",  "crates/blaze-memchr/src/lib.rs",             true,  false, 5, false },
    { "Wave F",  "crates/blaze-bitflags/src/lib.rs",           true,  false, 0, false },
    { "Wave F",  "crates/blaze-sha256/src/lib.rs",             true,  false, 0, false },
    { "Wave G",  "crates/blaze-blake3/src/lib.rs",             true,  false, 5, false },
    { "Wave G",  "crates/blaze-sha1/src/lib.rs",               true,  false, 0, false },
    { "Wave G",  "crates/blaze-sfi-verify/src/lib.rs",         true,  false, 0, false },
    { "Wave G",  "crates/blaze-text-size/src/lib.rs",          true,  false, 0, false },
    { "Wave G",  "crates/blaze-sniff/src/lib.rs",              true,  false, 0, false },
    { "Wave G",  "crates/blaze-query/src/lib.rs",              true,  false, 0, false },
    { "Wave H",  "crates/blaze-own/src/lib.rs",                true,  false, 8, false },
    { "Wave H",  "crates/blaze-hex/src/lib.rs",                true,  false, 9, false },
    { "Wave H",  "crates/blaze-base64/src/lib.rs",             true,  false, 9, false },
    { "Wave H",  "crates/blaze-zstd/src/lib.rs",               true,  false, 9, false },
    { "Wave I",  "crates/blaze-deflate/src/lib.rs",            true,  false, 9, false },
    { "Wave I",  "crates/blaze-glob/src/lib.rs",               true,  false, 9, false },
    { "Wave I",  "crates/blaze-radix/src/lib.rs",              true,  false, 0, false },
    { "Wave J",  "crates/blaze-paths/src/lib.rs",              true,  false, 0, false },
    { "Wave J",  "crates/blaze-spin/src/lib.rs",               true,  false, 11, false },
    { "Wave J",  "crates/blaze-data/src/lib.rs",               true,  false, 12, false },
    { "Wave J",  "crates/blaze-semver/src/lib.rs",             true,  false, 13, false },
    { "Wave J",  "crates/blaze-queue/src/lib.rs",              true,  false, 14, false },
    { "Wave K",  "crates/blaze-machine/src/lib.rs",            true,  false, 16, false },
    { "Wave K",  "crates/blaze-regex/src/lib.rs",              true,  false, 12, false },
    { "Wave K",  "crates/blaze-reclaim/src/lib.rs",            true,  false, 0,  false },
    { "Wave K",  "crates/blaze-trace/src/lib.rs",              true,  false, 9,  false },
    { "Wave K",  "crates/blaze-roots/src/lib.rs",              true,  false, 17, false },
    { "Wave K",  "crates/blaze-meter/src/lib.rs",              true,  false, 11, false },
    { "Wave K",  "crates/blaze-text/src/lib.rs",               true,  false, 18, false },
    { "Wave K",  "crates/blaze-units/src/lib.rs",              true,  false, 19, false },
    { "Wave K",  "crates/blaze-tar/src/lib.rs",                true,  false, 9,  false },
    { "Wave K",  "crates/blaze-cond/src/lib.rs",               true,  false, 20, false }
};

int main(int argc, char **argv) {
    const char *mblaze_dir = "tools/mblaze";
    char quoted_dir[2048];
    const char *arg_cc1 = NULL;
    const char *arg_cc2 = NULL;
    const char *arg_cc3 = NULL;
    CompilerInfo c1 = {0};
    CompilerInfo c2 = {0};
    CompilerInfo c3 = {0};
    bool has_cc3 = false;
    bool independent_families;
    bool three_way_independent = false;
    const char *bin_a = "/tmp/mblaze_ddc_a";
    const char *bin_b = "/tmp/mblaze_ddc_b";
    const char *bin_c = "/tmp/mblaze_ddc_c";
    size_t target_count = sizeof(TARGETS) / sizeof(TARGETS[0]);
    size_t i;
    MbSha256 manifest_a;
    MbSha256 manifest_b;
    MbSha256 manifest_c;
    uint8_t man_dig_a[32];
    uint8_t man_dig_b[32];
    uint8_t man_dig_c[32];
    char man_hex_a[65];
    char man_hex_b[65];
    char man_hex_c[65];
    int ai;

    for (ai = 1; ai < argc; ai += 1) {
        if (strcmp(argv[ai], "--mblaze-dir") == 0 && ai + 1 < argc) {
            ai += 1;
            mblaze_dir = argv[ai];
        } else if (strcmp(argv[ai], "--cc1") == 0 && ai + 1 < argc) {
            ai += 1;
            arg_cc1 = argv[ai];
        } else if (strcmp(argv[ai], "--cc2") == 0 && ai + 1 < argc) {
            ai += 1;
            arg_cc2 = argv[ai];
        } else if (strcmp(argv[ai], "--cc3") == 0 && ai + 1 < argc) {
            ai += 1;
            arg_cc3 = argv[ai];
        } else if (strcmp(argv[ai], "--help") == 0 || strcmp(argv[ai], "-h") == 0) {
            (void)printf("Usage: verify_chain [--mblaze-dir DIR] [--cc1 CC] [--cc2 CC] [--cc3 CC]\n");
            return 0;
        }
    }

    if (!quote_path(quoted_dir, sizeof(quoted_dir), mblaze_dir)) {
        (void)fprintf(stderr, "ERROR: empty or oversized mblaze directory\n");
        return 1;
    }
    if (!sha256_self_test()) {
        return 1;
    }

    /* Discover C compilers honestly */
    if (arg_cc1 != NULL) {
        probe_compiler(arg_cc1, &c1);
    } else {
        static const char *const CANDS[] = { "clang", "gcc", "cc", "tcc" };
        size_t ci;
        for (ci = 0u; ci < 4u; ci += 1u) {
            probe_compiler(CANDS[ci], &c1);
            if (c1.available) { break; }
        }
    }
    if (!c1.available) {
        (void)fprintf(stderr, "ERROR: no working C99 compiler found for CC1\n");
        return 1;
    }

    if (arg_cc2 != NULL) {
        probe_compiler(arg_cc2, &c2);
    } else {
        /* Prefer a genuinely independent compiler family for true DDC! */
        static const char *const CANDS[] = { "gcc", "gcc-14", "gcc-13", "tcc", "clang", "cc" };
        size_t ci;
        for (ci = 0u; ci < 6u; ci += 1u) {
            CompilerInfo probe;
            probe_compiler(CANDS[ci], &probe);
            if (probe.available && strcmp(probe.family, c1.family) != 0) {
                c2 = probe;
                break;
            }
        }
        if (!c2.available) {
            c2 = c1;
        }
    }
    if (!c2.available) {
        (void)fprintf(stderr, "ERROR: no working C99 compiler found for CC2\n");
        return 1;
    }

    if (arg_cc3 != NULL) {
        probe_compiler(arg_cc3, &c3);
        if (!c3.available) {
            (void)fprintf(stderr, "ERROR: no working C99 compiler found for CC3 (%s)\n", arg_cc3);
            return 1;
        }
        has_cc3 = true;
    }

    independent_families = (strcmp(c1.family, c2.family) != 0);
    if (has_cc3) {
        three_way_independent =
            (strcmp(c1.family, c2.family) != 0) &&
            (strcmp(c1.family, c3.family) != 0) &&
            (strcmp(c2.family, c3.family) != 0);
    }
    (void)printf("=== mblaze DDC Bootstrap Chain Verifier (pure ISO C99, built-in SHA-256) ===\n");
    (void)printf("  CC1 (%s): %s [%s]\n", c1.family, c1.bin, c1.version_line);
    (void)printf("  CC2 (%s): %s [%s]\n", c2.family, c2.bin, c2.version_line);
    if (has_cc3) {
        (void)printf("  CC3 (%s): %s [%s]\n", c3.family, c3.bin, c3.version_line);
    }
    if (has_cc3 && three_way_independent) {
        (void)printf("  DDC MODE: 3-WAY INDEPENDENT COMPILER FAMILIES (%s -O0 vs %s -O2 vs %s -O2)\n",
                     c1.family, c2.family, c3.family);
    } else if (independent_families) {
        if (has_cc3) {
            (void)printf("  DDC MODE: INDEPENDENT COMPILER FAMILIES (%s -O0 vs %s -O2 vs %s -O2)\n",
                         c1.family, c2.family, c3.family);
        } else {
            (void)printf("  DDC MODE: INDEPENDENT COMPILER FAMILIES (%s -O0 vs %s -O2)\n", c1.family, c2.family);
        }
    } else {
        (void)printf("  DDC MODE: SINGLE-FAMILY CROSS-OPT (%s -O0 vs %s -O2)\n", c1.bin, c2.bin);
        (void)printf("  NOTE    : Only one C compiler family (%s) is installed on this host.\n", c1.family);
        (void)printf("            Install an independent compiler (e.g. GNU gcc or tcc) and pass\n");
        (void)printf("            --cc1 clang --cc2 gcc-14 for full 2-family Diverse Double-Compiling.\n");
    }

    if (!build_mblaze(c1.quoted_bin, "-O0", quoted_dir, bin_a)) {
        (void)fprintf(stderr, "ERROR: failed to build mblaze_ddc_a with %s -O0\n", c1.bin);
        return 1;
    }
    if (!build_mblaze(c2.quoted_bin, "-O2", quoted_dir, bin_b)) {
        (void)fprintf(stderr, "ERROR: failed to build mblaze_ddc_b with %s -O2\n", c2.bin);
        (void)remove(bin_a);
        return 1;
    }
    if (has_cc3 && !build_mblaze(c3.quoted_bin, "-O2", quoted_dir, bin_c)) {
        (void)fprintf(stderr, "ERROR: failed to build mblaze_ddc_c with %s -O2\n", c3.bin);
        (void)remove(bin_a);
        (void)remove(bin_b);
        return 1;
    }

    sha256_init(&manifest_a);
    sha256_init(&manifest_b);
    sha256_init(&manifest_c);

    for (i = 0u; i < target_count; i += 1u) {
        char in_path[512];
        char quoted_input[4u * sizeof(in_path) + 3u];
        char ext_flags[2048u + sizeof(quoted_dir)];
        char out_a[256];
        char out_b[256];
        char out_c[256];
        uint8_t dig_a[32];
        uint8_t dig_b[32];
        uint8_t dig_c[32];
        char hex_a[65];
        char hex_b[65];
        char hex_c[65];
        int n;

        memset(dig_c, 0, sizeof(dig_c));
        hex_c[0] = '\0';

        if (TARGETS[i].relative_to_mblaze_dir) {
            n = snprintf(in_path, sizeof(in_path), "%s/%s", mblaze_dir, TARGETS[i].path);
        } else {
            n = snprintf(in_path, sizeof(in_path), "%s", TARGETS[i].path);
        }
        if (n < 0 || (size_t)n >= sizeof(in_path) ||
            !quote_path(quoted_input, sizeof(quoted_input), in_path)) {
            return 1;
        }
        if (TARGETS[i].extern_mode == 1) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern ext_fmt_core=%s/tests/ext_fmt_core.rs "
                         "--extern blaze_align=crates/blaze-mem/src/align.rs "
                         "--extern blaze_xxh=crates/blaze-own/src/xxhash.rs ",
                         quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 2) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern edition=crates/edition/src/lib.rs "
                         "--extern blaze_phf=crates/blaze-phf/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_unicode=crates/blaze-unicode/src/lib.rs "
                         "--extern rustc_lexer=crates/rustc_lexer/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 3) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_unicode=crates/blaze-unicode/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 4) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_rng=crates/blaze-rng/src/lib.rs "
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_leb128=crates/blaze-leb128/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_bitflags=crates/blaze-bitflags/src/lib.rs "
                         "--extern blaze_sha256=crates/blaze-sha256/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 5) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_int=crates/blaze-int/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 6) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                         "--extern blaze_sha1=crates/blaze-sha1/src/lib.rs "
                         "--extern blaze_sfi_verify=crates/blaze-sfi-verify/src/lib.rs "
                         "--extern blaze_text_size=crates/blaze-text-size/src/lib.rs "
                         "--extern blaze_sniff=crates/blaze-sniff/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 7) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_base64=crates/blaze-base64/src/lib.rs "
                         "--extern blaze_zstd=crates/blaze-zstd/src/lib.rs "
                         "--extern blaze_leb128=crates/blaze-leb128/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 8) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 9) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 10) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_deflate=crates/blaze-deflate/src/lib.rs "
                         "--extern blaze_glob=crates/blaze-glob/src/lib.rs "
                         "--extern blaze_radix=crates/blaze-radix/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 11) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 12) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 13) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_data=crates/blaze-data/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 14) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_spin=crates/blaze-spin/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 15) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_paths=crates/blaze-paths/src/lib.rs "
                         "--extern blaze_spin=crates/blaze-spin/src/lib.rs "
                         "--extern blaze_data=crates/blaze-data/src/lib.rs "
                         "--extern blaze_semver=crates/blaze-semver/src/lib.rs "
                         "--extern blaze_queue=crates/blaze-queue/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 16) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 17) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                         "--extern blaze_glob=crates/blaze-glob/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 18) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 19) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_text=crates/blaze-text/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 20) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs ");
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 21) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                         "--extern blaze_text=crates/blaze-text/src/lib.rs "
                         "--extern blaze_units=crates/blaze-units/src/lib.rs "
                         "--extern blaze_sha256=crates/blaze-sha256/src/lib.rs "
                         "--extern blaze_tar=crates/blaze-tar/src/lib.rs "
                         "--extern blaze_cond=crates/blaze-cond/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else if (TARGETS[i].extern_mode == 22) {
            n = snprintf(ext_flags, sizeof(ext_flags),
                         "--extern blaze_sys=%s/runtime/blaze_sys_c99.rs "
                         "--extern blaze_int=crates/blaze-int/src/lib.rs "
                         "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                         "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                         "--extern blaze_own=crates/blaze-own/src/lib.rs "
                         "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                         "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                         "--extern blaze_spin=crates/blaze-spin/src/lib.rs "
                         "--extern blaze_glob=crates/blaze-glob/src/lib.rs "
                         "--extern blaze_regex=crates/blaze-regex/src/lib.rs "
                         "--extern blaze_roots=crates/blaze-roots/src/lib.rs "
                         "--extern blaze_meter=crates/blaze-meter/src/lib.rs "
                         "--extern blaze_reclaim=crates/blaze-reclaim/src/lib.rs "
                         "--extern blaze_trace=crates/blaze-trace/src/lib.rs "
                         "--extern blaze_machine=crates/blaze-machine/src/lib.rs ", quoted_dir);
            if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return 1; }
        } else {
            ext_flags[0] = '\0';
        }
        n = snprintf(out_a, sizeof(out_a), "/tmp/mblaze_vc_a_%lu.c", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(out_a)) { return 1; }
        n = snprintf(out_b, sizeof(out_b), "/tmp/mblaze_vc_b_%lu.c", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(out_b)) { return 1; }
        n = snprintf(out_c, sizeof(out_c), "/tmp/mblaze_vc_c_%lu.c", (unsigned long)i);
        if (n < 0 || (size_t)n >= sizeof(out_c)) { return 1; }

        if (!RUN_COMMAND("%s %s%s%s -o %s",
                         bin_a, TARGETS[i].is_lib ? "--lib " : "", ext_flags, quoted_input, out_a)) {
            (void)fprintf(stderr, "FAIL [%s]: mblaze_ddc_a failed to transpile\n", in_path);
            return 1;
        }
        if (!RUN_COMMAND("%s %s%s%s -o %s",
                         bin_b, TARGETS[i].is_lib ? "--lib " : "", ext_flags, quoted_input, out_b)) {
            (void)fprintf(stderr, "FAIL [%s]: mblaze_ddc_b failed to transpile\n", in_path);
            (void)remove(out_a);
            return 1;
        }
        if (has_cc3) {
            if (!RUN_COMMAND("%s %s%s%s -o %s",
                             bin_c, TARGETS[i].is_lib ? "--lib " : "", ext_flags, quoted_input, out_c)) {
                (void)fprintf(stderr, "FAIL [%s]: mblaze_ddc_c (%s) failed to transpile\n", in_path, c3.bin);
                (void)remove(out_a);
                (void)remove(out_b);
                return 1;
            }
        }

        if (!sha256_file(out_a, dig_a) || !sha256_file(out_b, dig_b) || (has_cc3 && !sha256_file(out_c, dig_c))) {
            (void)fprintf(stderr, "FAIL [%s]: unable to hash generated C99\n", in_path);
            (void)remove(out_a);
            (void)remove(out_b);
            if (has_cc3) { (void)remove(out_c); }
            return 1;
        }
        sha256_to_hex(dig_a, hex_a);
        sha256_to_hex(dig_b, hex_b);
        if (has_cc3) {
            sha256_to_hex(dig_c, hex_c);
        }

        if (memcmp(dig_a, dig_b, 32u) != 0 || (has_cc3 && memcmp(dig_a, dig_c, 32u) != 0)) {
            if (has_cc3) {
                (void)fprintf(stderr, "MISMATCH [%s]:\n  A (%s): %s\n  B (%s): %s\n  C (%s): %s\n",
                              in_path, c1.family, hex_a, c2.family, hex_b, c3.family, hex_c);
                (void)remove(out_c);
            } else {
                (void)fprintf(stderr, "MISMATCH [%s]:\n  A: %s\n  B: %s\n", in_path, hex_a, hex_b);
            }
            (void)remove(out_a);
            (void)remove(out_b);
            return 1;
        }

        sha256_update(&manifest_a, (const uint8_t *)in_path, strlen(in_path));
        sha256_update(&manifest_a, dig_a, 32u);
        sha256_update(&manifest_b, (const uint8_t *)in_path, strlen(in_path));
        sha256_update(&manifest_b, dig_b, 32u);
        if (has_cc3) {
            sha256_update(&manifest_c, (const uint8_t *)in_path, strlen(in_path));
            sha256_update(&manifest_c, dig_c, 32u);
        }

        (void)printf("  [%s] %s  %s\n", TARGETS[i].rung, hex_a, in_path);

        /* Compile real-crate harness objects (align, racy, disjoint_ranges, xxhash) */
        if (TARGETS[i].harness_obj) {
            char o_path[256];
            n = snprintf(o_path, sizeof(o_path), "/tmp/mblaze_vc_leaf_%lu.o", (unsigned long)i);
            if (n < 0 || (size_t)n >= sizeof(o_path)) { return 1; }
            if (!RUN_COMMAND(
                "%s -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -I%s/runtime -c %s -o %s",
                c2.quoted_bin, quoted_dir, out_b, o_path
            )) {
                (void)fprintf(stderr, "FAIL [%s]: strict C99 compile failed\n", in_path);
                return 1;
            }
        }

        (void)remove(out_a);
        (void)remove(out_b);
        if (has_cc3) {
            (void)remove(out_c);
        }
    }

    /* Link & run 5-module real-crate harness dynamically from all TARGETS[i].harness_obj entries */
    {
        char objs[1024];
        size_t opos = 0u;
        int n;
        objs[0] = '\0';
        for (i = 0u; i < target_count; i += 1u) {
            if (TARGETS[i].harness_obj) {
                n = snprintf(objs + opos, sizeof(objs) - opos, " /tmp/mblaze_vc_leaf_%lu.o", (unsigned long)i);
                if (n < 0 || (size_t)n >= sizeof(objs) - opos) { return 1; }
                opos += (size_t)n;
            }
        }
        if (!RUN_COMMAND(
            "%s -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -I%s/runtime "
            "%s/tests/harness_rung1.c%s "
            "-o /tmp/mblaze_vc_harness && /tmp/mblaze_vc_harness",
            c2.quoted_bin, quoted_dir, quoted_dir, objs
        )) {
            (void)fprintf(stderr, "FAIL: real-crate harness failed\n");
            return 1;
        }
        for (i = 0u; i < target_count; i += 1u) {
            if (TARGETS[i].harness_obj) {
                char o_path[256];
                n = snprintf(o_path, sizeof(o_path), "/tmp/mblaze_vc_leaf_%lu.o", (unsigned long)i);
                if (n >= 0 && (size_t)n < sizeof(o_path)) {
                    (void)remove(o_path);
                }
            }
        }
        (void)remove("/tmp/mblaze_vc_harness");
    }

    (void)remove(bin_a);
    (void)remove(bin_b);
    if (has_cc3) {
        (void)remove(bin_c);
    }

    sha256_final(&manifest_a, man_dig_a);
    sha256_final(&manifest_b, man_dig_b);
    sha256_final(&manifest_c, man_dig_c);
    sha256_to_hex(man_dig_a, man_hex_a);
    sha256_to_hex(man_dig_b, man_hex_b);
    sha256_to_hex(man_dig_c, man_hex_c);

    if (memcmp(man_dig_a, man_dig_b, 32u) != 0 || (has_cc3 && memcmp(man_dig_a, man_dig_c, 32u) != 0)) {
        if (has_cc3) {
            (void)fprintf(stderr, "FATAL: aggregate manifest SHA-256 mismatch!\n  A: %s\n  B: %s\n  C: %s\n",
                          man_hex_a, man_hex_b, man_hex_c);
        } else {
            (void)fprintf(stderr, "FATAL: aggregate manifest SHA-256 mismatch!\n");
        }
        return 1;
    }

    (void)printf("  MANIFEST SHA-256 (%lu targets): %s\n", (unsigned long)target_count, man_hex_a);
    (void)printf("VERIFIED (SHA-256 match)\n");
    return 0;
}
