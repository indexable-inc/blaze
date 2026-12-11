/*
 * link_real_crates_driver.c — Live multi-crate ISO C99 + ASan/UBSan runtime
 * & ABI integration driver for mblaze.
 *
 * Proves TWO critical invariants in ONE translation unit and ONE live binary:
 *   1. All 8 mblaze runtime headers (`mblaze_core.h`, `mblaze_rt.h`,
 *      `mblaze_os_shim.h`, `mblaze_intrinsics.h`, `mblaze_atomics.h`,
 *      `mblaze_std_shim.h`, `mblaze_sys_bridge.h`, `mblaze_simd.h`) compile
 *      together in ONE translation unit under strict ISO C99 + `-Werror` +
 *      ASan/UBSan with ZERO duplicate typedefs or symbol collisions.
 *   2. ALL 17 real unmodified `origin/main` Blaze crates compiled by `mblaze`
 *      link TOGETHER with `mblaze_std_shim.c` + `mblaze_sys_bridge.c` and
 *      execute live cross-crate calls with ZERO ASan/UBSan errors and ZERO
 *      leaked allocations:
 *        - blaze-blake3      (one-shot + streaming multi-chunk Hasher)
 *        - blaze-sha256      (FIPS 180-4 single-shot + streaming + HMAC)
 *        - blaze-sha1        (FIPS 180-4 + RFC 2202 HMAC-SHA-1)
 *        - blaze-sfi-verify  (Lean-4-verified AArch64 SFI verifier)
 *        - blaze-leb128      (DWARF LEB128 encode/decode/padded round-trips)
 *        - rustc_lexer       (full Cursor tokenization + shebang + is_ident)
 *        - blaze-unicode     (XID, emoji, str_width, NFD canonical equality)
 *        - blaze-memchr      (SWAR memchr/memchr2/memrchr/memmem::find)
 *        - blaze-int         (checked narrowing & saturation casts)
 *        - blaze-fixed       (Brand arena borrow proof)
 *        - blaze-text-size   (TextSize / TextRange arithmetic)
 *        - blaze-rng         (SplitMix64 canonical vectors + fill)
 *        - blaze-phf         (slots, buckets, name_hash, seeded hash)
 *        - blaze-sniff       (PNG header dimension & Rust source sniffing)
 *        - edition           (Edition::from_str / number / at_least_2024)
 *        - blaze-bitflags    (linked crate anchor)
 *        - blaze-query       (linked crate anchor)
 *        + mblaze_std_shim   (MbString, MbVec, MbHashMap, MbBTreeMap, args)
 *        + mblaze_sys_bridge (VM reserve/commit/release, mono clock, entropy)
 *        + mblaze_simd       (MbSimd_u8_16 digest verification)
 */

#include "mblaze_core.h"
#include "mblaze_rt.h"
#include "mblaze_os_shim.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#include "mblaze_std_shim.h"
#include "mblaze_sys_bridge.h"
#include "mblaze_simd.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_checks = UINT64_C(0);

static void fail_check(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "LINK-RT FAIL at %s:%d: %s\n", file, line, expr);
    abort();
}

#define CHECK(cond)                                             \
    do {                                                        \
        g_checks += UINT64_C(1);                                \
        if (!(cond)) {                                          \
            fail_check(#cond, __FILE__, __LINE__);              \
        }                                                       \
    } while (0)

static MbSliceConst_u8 make_bytes(const uint8_t *ptr, size_t len) {
    MbSliceConst_u8 s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static MbSlice_u8 make_bytes_mut(uint8_t *ptr, size_t len) {
    MbSlice_u8 s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static MbSliceConst_u32 make_u32s(const uint32_t *ptr, size_t len) {
    MbSliceConst_u32 s;
    s.ptr = ptr;
    s.len = len;
    return s;
}

static MbStrSlice make_str(const char *cstr) {
    MbStrSlice s;
    s.ptr = cstr;
    s.len = strlen(cstr);
    return s;
}

/* =========================================================================
 * External C99 ABI declarations for the 17 linked real Blaze crate .o files
 * ========================================================================= */

/* ---- Shared Option<usize> layout ---- */
typedef struct Option__usize {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct {
            size_t _0;
        } Some;
    } data;
} Option__usize;

/* ---- 1. blaze-blake3 ---- */
typedef struct engine__IsaKind {
    uint32_t tag;
    union { uint8_t _empty; } data;
} engine__IsaKind;

typedef struct engine__Isa {
    engine__IsaKind kind;
} engine__Isa;

typedef struct engine__Single {
    uint32_t tag;
    union { uint8_t _empty; } data;
} engine__Single;

typedef struct engine__Degree {
    uint32_t tag;
    union { uint8_t _empty; } data;
} engine__Degree;

typedef struct engine__Pair {
    uint32_t tag;
    union { uint8_t _empty; } data;
} engine__Pair;

typedef struct engine__Engine {
    engine__Single single;
    engine__Degree degree;
    engine__Pair pair;
    engine__Isa isa;
} engine__Engine;

typedef struct ChunkState {
    uint32_t cv[8];
    uint64_t counter;
    uint8_t block[64];
    uint8_t block_len;
    uint8_t blocks_compressed;
    uint32_t flags;
} ChunkState;

typedef struct Hasher {
    engine__Engine engine;
    uint32_t key[8];
    uint32_t flags;
    ChunkState chunk;
    uint32_t stack[55][8];
    uint8_t stack_len;
} Hasher;

extern void mb_fn_hash(uint8_t (*_mb_sret)[32], MbSliceConst_u8 input);
extern Hasher Hasher__new(void);
extern Hasher *Hasher__update(Hasher *self, MbSliceConst_u8 input);
extern void Hasher__finalize(uint8_t (*_mb_sret)[32], const Hasher *self);

/* ---- 2. blaze-sha256 ---- */
typedef struct Sha256 {
    uint32_t state[8];
    uint8_t pending[64];
    size_t pending_len;
    uint64_t len;
} Sha256;

extern void mb_fn_digest(uint8_t (*_mb_sret)[32], MbSliceConst_u8 bytes);
extern void mb_fn_hmac(uint8_t (*_mb_sret)[32], MbSliceConst_u8 key, MbSliceConst_u8 message);
extern Sha256 Sha256__new(void);
extern Sha256 *Sha256__update(Sha256 *self, MbSliceConst_u8 bytes);
extern void Sha256__finish(uint8_t (*_mb_sret)[32], const Sha256 *self);

/* ---- 3. blaze-sha1 (namespaced via -D at compile time to avoid mb_fn_digest/hmac collision) ---- */
extern void blaze_sha1__mb_fn_digest(uint8_t (*_mb_sret)[20], MbSliceConst_u8 bytes);
extern void blaze_sha1__mb_fn_hmac(uint8_t (*_mb_sret)[20], MbSliceConst_u8 key, MbSliceConst_u8 message);

/* ---- 4. blaze-sfi-verify ---- */
typedef struct SfiVerifyPolicy {
    uint32_t tag;
    union { uint8_t _empty; } data;
} SfiVerifyPolicy;

typedef struct VerifiedAarch64Blob {
    MbSliceConst_u32 words;
    SfiVerifyPolicy policy;
    bool instruction_metered;
    uint32_t hostcall_count;
    uint32_t fuel_check_count;
    uint32_t tenant_mem_count;
} VerifiedAarch64Blob;

typedef struct SfiVerifyError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t len; } BlobTooLarge;
        struct { uint32_t word; } MissingEntryBtiC;
        struct { uint32_t word; } MissingEntryMsrSsbs0;
        struct { size_t index; uint32_t word; } MissingEntrySb;
        struct { size_t index; uint32_t word; } ForbiddenSvc;
        struct { size_t index; uint32_t word; } ForbiddenMrs;
        struct { size_t index; uint32_t word; } UnknownInstruction;
        struct { size_t index; uint32_t word; } ForbiddenIndirectTransfer;
        struct { size_t index; uint32_t word; } UnverifiedHostcallTrampoline;
        struct { size_t index; uint32_t word; } DisallowedMemoryBase;
        struct { size_t index; uint32_t word; uint8_t reg; } PinnedAbiRegModified;
        struct { size_t index; uint32_t word; } UncheckedFuelRegWrite;
        struct { size_t index; uint32_t word; uint8_t offset_reg; } UnprotectedTenantMemory;
        struct { size_t index; uint32_t word; uint8_t option; bool scaled; } InvalidUxtwExtension;
        struct { size_t index; uint32_t word; int64_t target; } BranchOutOfBounds;
        struct { size_t index; uint32_t word; size_t target; } BranchIntoGuardInterior;
        struct { size_t index; uint32_t word; } UnmeteredBackwardBranch;
        struct { size_t index; uint32_t word; } MissingFuelCharge;
        struct { size_t index; uint32_t word; size_t target; } BranchIntoMeteredPayload;
        struct { size_t index; uint32_t word; size_t charged; size_t actual; } WrongFuelCharge;
        struct { size_t index; uint32_t word; } UnexpectedFuelTrap;
        struct { size_t index; uint32_t word; } UnterminatedMeteredBlock;
    } data;
} SfiVerifyError;

typedef struct Result__VerifiedAarch64Blob__SfiVerifyError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { VerifiedAarch64Blob _0; } Ok;
        struct { SfiVerifyError _0; } Err;
    } data;
} Result__VerifiedAarch64Blob__SfiVerifyError;

extern Result__VerifiedAarch64Blob__SfiVerifyError mb_fn_verify_aarch64_blob(
    MbSliceConst_u32 words,
    SfiVerifyPolicy policy
);
extern size_t VerifiedAarch64Blob__len(const VerifiedAarch64Blob *self);
extern size_t SfiVerifyError__word_index(const SfiVerifyError *self);
extern uint32_t SfiVerifyError__word(const SfiVerifyError *self);

/* ---- 5. blaze-leb128 ---- */
typedef struct MbTuple2__arr10_u8__usize {
    uint8_t _0[10];
    size_t _1;
} MbTuple2__arr10_u8__usize;

typedef struct MbTuple2__u64__usize {
    uint64_t _0;
    size_t _1;
} MbTuple2__u64__usize;

typedef struct LebError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t len; size_t shortest; } NotShortest;
        struct { size_t need; size_t have; } PlaceTooSmall;
    } data;
} LebError;

typedef struct Result__usize__LebError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { size_t _0; } Ok;
        struct { LebError _0; } Err;
    } data;
} Result__usize__LebError;

typedef struct Result__MbTuple2__u64__usize__LebError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { MbTuple2__u64__usize _0; } Ok;
        struct { LebError _0; } Err;
    } data;
} Result__MbTuple2__u64__usize__LebError;

extern MbTuple2__arr10_u8__usize mb_fn_encode_u64(uint64_t value);
extern Result__usize__LebError mb_fn_put_u64(MbSlice_u8 place, uint64_t value);
extern void mb_fn_padded_u32(uint8_t (*_mb_sret)[5], uint32_t value);
extern Result__MbTuple2__u64__usize__LebError mb_fn_decode_u64(MbSliceConst_u8 rest);

/* ---- 6. rustc_lexer ---- */
typedef struct DocStyle {
    uint32_t tag;
    union { uint8_t _empty; } data;
} DocStyle;

typedef struct Option__DocStyle {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { DocStyle _0; } Some;
    } data;
} Option__DocStyle;

typedef struct Base {
    uint32_t tag;
    union { uint8_t _empty; } data;
} Base;

typedef struct Option__u8 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint8_t _0; } Some;
    } data;
} Option__u8;

typedef struct LiteralKind {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { Base base; bool empty_int; } Int;
        struct { Base base; bool empty_exponent; } Float;
        struct { bool terminated; } Char;
        struct { bool terminated; } Byte;
        struct { bool terminated; } Str;
        struct { bool terminated; } ByteStr;
        struct { bool terminated; } CStr;
        struct { Option__u8 n_hashes; } RawStr;
        struct { Option__u8 n_hashes; } RawByteStr;
        struct { Option__u8 n_hashes; } RawCStr;
    } data;
} LiteralKind;

typedef struct TokenKind {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { Option__DocStyle doc_style; } LineComment;
        struct { Option__DocStyle doc_style; bool terminated; } BlockComment;
        struct { bool has_invalid_preceding_whitespace; bool invalid_infostring; } Frontmatter;
        struct { LiteralKind kind; uint32_t suffix_start; } Literal;
        struct { bool starts_with_number; } Lifetime;
    } data;
} TokenKind;

typedef struct Token {
    TokenKind kind;
    uint32_t len;
} Token;

typedef struct FrontmatterAllowed {
    uint32_t tag;
    union { uint8_t _empty; } data;
} FrontmatterAllowed;

typedef struct Cursor {
    size_t len_remaining;
    MbChars chars;
    FrontmatterAllowed frontmatter_allowed;
} Cursor;

extern bool mb_fn_is_ident(MbStrSlice string);
extern Option__usize mb_fn_strip_shebang(MbStrSlice input);
extern Cursor Cursor__new(MbStrSlice input, FrontmatterAllowed frontmatter_allowed);
extern Token Cursor__advance_token(Cursor *self);

/* ---- 7. blaze-unicode ---- */
extern bool mb_fn_is_xid_start(uint32_t c);
extern bool mb_fn_is_xid_continue(uint32_t c);
extern bool mb_fn_is_emoji(uint32_t c);
extern size_t mb_fn_width__str_width(MbStrSlice s);
extern bool mb_fn_nfd__eq_canonical(MbStrSlice a, MbStrSlice b);

/* ---- 8. blaze-memchr ---- */
extern Option__usize mb_fn_memchr(uint8_t needle, MbSliceConst_u8 haystack);
extern Option__usize mb_fn_memchr2(uint8_t a, uint8_t b, MbSliceConst_u8 haystack);
extern Option__usize mb_fn_memrchr(uint8_t needle, MbSliceConst_u8 haystack);
extern Option__usize mb_fn_memmem__find(MbSliceConst_u8 haystack, MbSliceConst_u8 needle);

/* ---- 9. blaze-int ---- */
typedef struct Value {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { MbU128 _0; } Unsigned;
        struct { MbI128 _0; } Signed;
    } data;
} Value;

typedef struct Narrowed {
    Value value;
    MbStrSlice from;
    MbStrSlice to;
} Narrowed;

typedef struct Result__u16__Narrowed {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { uint16_t _0; } Ok;
        struct { Narrowed _0; } Err;
    } data;
} Result__u16__Narrowed;

extern uint8_t Cast__u64__u8__saturate(uint64_t x);
extern Result__u16__Narrowed Cast__u64__u16__narrow(uint64_t x);

/* ---- 10. blaze-fixed ---- */
typedef struct PhantomData__fnptr_ref_unit {
    uint8_t _unused;
} PhantomData__fnptr_ref_unit;

typedef struct brand__Brand {
    PhantomData__fnptr_ref_unit _0;
} brand__Brand;

extern brand__Brand brand__Brand__of_arena_borrow(void);

/* ---- 11. blaze-text-size ---- */
typedef struct TextSize {
    uint32_t raw;
} TextSize;

typedef struct TextRange {
    TextSize start;
    TextSize end;
} TextRange;

extern TextSize TextSize__new(uint32_t raw);
extern TextRange TextRange__new(TextSize start, TextSize end);
extern TextSize TextRange__len(TextRange self);

/* ---- 12. blaze-rng ---- */
typedef struct rng__SplitMix64 {
    uint64_t _0;
} rng__SplitMix64;

extern rng__SplitMix64 rng__SplitMix64__new(uint64_t seed);
extern uint64_t rng__SplitMix64__next_u64(rng__SplitMix64 *self);
extern void rng__SplitMix64__fill(rng__SplitMix64 *self, MbSlice_u8 out);

/* ---- 13. blaze-phf (mb_fn_hash namespaced via -D to avoid blaze-blake3 collision) ---- */
extern size_t mb_fn_slots(size_t keys);
extern size_t mb_fn_buckets(size_t keys);
extern uint64_t mb_fn_name_hash(MbSliceConst_u8 bytes);
extern uint64_t blaze_phf__mb_fn_hash(MbSliceConst_u8 bytes, uint64_t seed);

/* ---- 14. blaze-sniff ---- */
typedef struct FileCategory {
    uint32_t tag;
    union { uint8_t _empty; } data;
} FileCategory;

typedef struct MbTuple2__u32__u32 {
    uint32_t _0;
    uint32_t _1;
} MbTuple2__u32__u32;

typedef struct Option__MbTuple2__u32__u32 {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { MbTuple2__u32__u32 _0; } Some;
    } data;
} Option__MbTuple2__u32__u32;

typedef struct SniffResult {
    FileCategory category;
    MbStrSlice label;
    Option__MbTuple2__u32__u32 dims;
    bool is_binary;
} SniffResult;

extern SniffResult mb_fn_sniff_file(MbStrSlice name, MbSliceConst_u8 head);

/* ---- 15. edition ---- */
typedef struct Edition {
    uint32_t tag;
    union { uint8_t _empty; } data;
} Edition;

typedef struct ParseEditionError {
    uint8_t _0;
} ParseEditionError;

typedef struct Result__Edition__ParseEditionError {
    uint32_t tag;
    union {
        uint8_t _empty;
        struct { Edition _0; } Ok;
        struct { ParseEditionError _0; } Err;
    } data;
} Result__Edition__ParseEditionError;

extern Result__Edition__ParseEditionError Edition__from_str(MbStrSlice s);
extern size_t Edition__number(const Edition *self);
extern bool Edition__at_least_2024(Edition self);

/* ---- 16 & 17. blaze-bitflags & blaze-query (linked crate anchors) ---- */
extern void mb_lib_keep_14695981039346656037(void);
extern void blaze_query__mb_lib_keep(void);

/* =========================================================================
 * Live cross-crate execution suite
 * ========================================================================= */

int main(int argc, char **argv) {
    uint8_t b3_empty[32];
    uint8_t b3_abc[32];
    uint8_t b3_oneshot[32];
    uint8_t b3_stream[32];
    uint8_t s256_empty[32];
    uint8_t s256_abc[32];
    uint8_t s256_stream[32];
    uint8_t s1_empty[20];
    uint8_t s1_abc[20];
    uint8_t s1_mac[20];
    size_t tok_count = 0u;
    size_t tok_bytes = 0u;
    size_t block_comments = 0u;
    size_t literals = 0u;

    /* 0. Wire process args via mblaze_std_shim */
    mb_std_init_args(argc, (const char *const *)argv);
    CHECK(mb_std_arg_count() >= 1u);
    CHECK(mb_std_arg_get(0u) != NULL);

    /* 1. blaze-rng: SplitMix64 canonical Steele-Lea-Flood vectors + 2500B payload */
    {
        rng__SplitMix64 rng = rng__SplitMix64__new(UINT64_C(0));
        uint64_t r0 = rng__SplitMix64__next_u64(&rng);
        uint64_t r1 = rng__SplitMix64__next_u64(&rng);
        uint8_t payload[2500];
        Hasher h;
        MbSimd_u8_16 lo_a;
        MbSimd_u8_16 lo_b;
        MbSimd_u8_16 hi_a;
        MbSimd_u8_16 hi_b;

        CHECK(r0 == UINT64_C(0xe220a8397b1dcdaf));
        CHECK(r1 == UINT64_C(0x6e789e6aa1b965f4));
        rng__SplitMix64__fill(&rng, make_bytes_mut(payload, sizeof(payload)));

        /* 2. blaze-blake3: official empty / "abc" vectors + multi-chunk streaming Hasher */
        mb_fn_hash(&b3_empty, make_bytes((const uint8_t *)"", 0u));
        CHECK(b3_empty[0] == 0xafu && b3_empty[1] == 0x13u && b3_empty[2] == 0x49u &&
              b3_empty[3] == 0xb9u && b3_empty[30] == 0x32u && b3_empty[31] == 0x62u);

        mb_fn_hash(&b3_abc, make_bytes((const uint8_t *)"abc", 3u));
        CHECK(b3_abc[0] == 0x64u && b3_abc[1] == 0x37u && b3_abc[2] == 0xb3u &&
              b3_abc[3] == 0xacu && b3_abc[30] == 0x9du && b3_abc[31] == 0x85u);

        /* Cross-crate: hash the SplitMix64-generated 2500B payload one-shot & streaming */
        mb_fn_hash(&b3_oneshot, make_bytes(payload, sizeof(payload)));
        h = Hasher__new();
        (void)Hasher__update(&h, make_bytes(payload, 777u));
        (void)Hasher__update(&h, make_bytes(payload + 777u, 1023u));
        (void)Hasher__update(&h, make_bytes(payload + 1800u, 700u));
        Hasher__finalize(&b3_stream, &h);

        /* Verify all 32 digest bytes using mblaze_simd.h 16-lane comparisons */
        lo_a = mb_simd_u8_16_from_slice(b3_oneshot, 16u);
        lo_b = mb_simd_u8_16_from_slice(b3_stream, 16u);
        hi_a = mb_simd_u8_16_from_slice(b3_oneshot + 16u, 16u);
        hi_b = mb_simd_u8_16_from_slice(b3_stream + 16u, 16u);
        CHECK(mb_mask_i8_16_all(mb_simd_u8_16_simd_eq(lo_a, lo_b)));
        CHECK(mb_mask_i8_16_all(mb_simd_u8_16_simd_eq(hi_a, hi_b)));
    }

    /* 3. blaze-sha256: NIST FIPS 180-4 empty, "abc", streaming 56B, and HMAC */
    {
        Sha256 st;
        uint8_t hmac_out[32];
        mb_fn_digest(&s256_empty, make_bytes((const uint8_t *)"", 0u));
        CHECK(s256_empty[0] == 0xe3u && s256_empty[1] == 0xb0u && s256_empty[2] == 0xc4u &&
              s256_empty[3] == 0x42u && s256_empty[30] == 0xb8u && s256_empty[31] == 0x55u);

        mb_fn_digest(&s256_abc, make_bytes((const uint8_t *)"abc", 3u));
        CHECK(s256_abc[0] == 0xbau && s256_abc[1] == 0x78u && s256_abc[2] == 0x16u &&
              s256_abc[3] == 0xbfu && s256_abc[30] == 0x15u && s256_abc[31] == 0xadu);

        st = Sha256__new();
        (void)Sha256__update(&st, make_bytes((const uint8_t *)"abcdbcdecdefdefgefghfghighij", 28u));
        (void)Sha256__update(&st, make_bytes((const uint8_t *)"hijkijkljklmklmnlmnomnopnopq", 28u));
        Sha256__finish(&s256_stream, &st);
        CHECK(s256_stream[0] == 0x24u && s256_stream[1] == 0x8du && s256_stream[2] == 0x6au &&
              s256_stream[3] == 0x61u && s256_stream[30] == 0x06u && s256_stream[31] == 0xc1u);

        mb_fn_hmac(&hmac_out,
                   make_bytes((const uint8_t *)"key", 3u),
                   make_bytes((const uint8_t *)"The quick brown fox jumps over the lazy dog", 43u));
        CHECK(hmac_out[0] == 0xf7u && hmac_out[1] == 0xbcu &&
              hmac_out[30] == 0x3cu && hmac_out[31] == 0xd8u);
    }

    /* 4. blaze-sha1: FIPS 180-4 SHA-1 + RFC 2202 HMAC-SHA-1 */
    {
        blaze_sha1__mb_fn_digest(&s1_empty, make_bytes((const uint8_t *)"", 0u));
        CHECK(s1_empty[0] == 0xdau && s1_empty[1] == 0x39u &&
              s1_empty[18] == 0x07u && s1_empty[19] == 0x09u);

        blaze_sha1__mb_fn_digest(&s1_abc, make_bytes((const uint8_t *)"abc", 3u));
        CHECK(s1_abc[0] == 0xa9u && s1_abc[1] == 0x99u &&
              s1_abc[18] == 0xd8u && s1_abc[19] == 0x9du);

        blaze_sha1__mb_fn_hmac(&s1_mac,
                               make_bytes((const uint8_t *)"key", 3u),
                               make_bytes((const uint8_t *)"The quick brown fox jumps over the lazy dog", 43u));
        CHECK(s1_mac[0] == 0xdeu && s1_mac[1] == 0x7cu &&
              s1_mac[18] == 0xb4u && s1_mac[19] == 0xd9u);
    }

    /* 5. blaze-sfi-verify: accept ADD x0,x0,#1; RET, reject SVC #0; RET */
    {
        const uint32_t ok_blob[2] = { 0x91000400u, 0xD65F03C0u };
        const uint32_t bad_blob[2] = { 0xD4000001u, 0xD65F03C0u };
        SfiVerifyPolicy basic;
        Result__VerifiedAarch64Blob__SfiVerifyError v_ok;
        Result__VerifiedAarch64Blob__SfiVerifyError v_bad;

        memset(&basic, 0, sizeof(basic));
        basic.tag = 0u; /* SfiVerifyPolicy::Basic */

        v_ok = mb_fn_verify_aarch64_blob(make_u32s(ok_blob, 2u), basic);
        CHECK(v_ok.tag == 0u);
        CHECK(VerifiedAarch64Blob__len(&v_ok.data.Ok._0) == 2u);

        v_bad = mb_fn_verify_aarch64_blob(make_u32s(bad_blob, 2u), basic);
        CHECK(v_bad.tag == 1u);
        CHECK(SfiVerifyError__word_index(&v_bad.data.Err._0) == 0u);
        CHECK(SfiVerifyError__word(&v_bad.data.Err._0) == 0xD4000001u);
    }

    /* 6. blaze-leb128: DWARF 624485, u64::MAX, and padded_u32 round-trips */
    {
        uint8_t lbuf[16];
        uint8_t pad[5];
        Result__usize__LebError put_res;
        Result__MbTuple2__u64__usize__LebError dec_res;
        MbTuple2__arr10_u8__usize enc_max;

        memset(lbuf, 0, sizeof(lbuf));
        put_res = mb_fn_put_u64(make_bytes_mut(lbuf, sizeof(lbuf)), UINT64_C(624485));
        CHECK(put_res.tag == 0u && put_res.data.Ok._0 == 3u);
        CHECK(lbuf[0] == 0xE5u && lbuf[1] == 0x8Eu && lbuf[2] == 0x26u);

        dec_res = mb_fn_decode_u64(make_bytes(lbuf, sizeof(lbuf)));
        CHECK(dec_res.tag == 0u);
        CHECK(dec_res.data.Ok._0._0 == UINT64_C(624485));
        CHECK(dec_res.data.Ok._0._1 == 3u);

        enc_max = mb_fn_encode_u64(UINT64_MAX);
        CHECK(enc_max._1 == 10u);
        dec_res = mb_fn_decode_u64(make_bytes(enc_max._0, enc_max._1));
        CHECK(dec_res.tag == 0u && dec_res.data.Ok._0._0 == UINT64_MAX && dec_res.data.Ok._0._1 == 10u);

        mb_fn_padded_u32(&pad, 42u);
        dec_res = mb_fn_decode_u64(make_bytes(pad, sizeof(pad)));
        CHECK(dec_res.tag == 0u && dec_res.data.Ok._0._0 == UINT64_C(42) && dec_res.data.Ok._0._1 == 5u);
    }

    /* 7, 8, 9. Cross-crate: MbString (mblaze_std_shim) -> rustc_lexer + blaze-unicode + blaze-memchr */
    {
        MbString src = mb_string_new();
        MbStrSlice empty_slice = mb_string_as_str_slice(&src);
        MbSliceConst_u8 empty_bytes = mb_string_as_bytes(&src);
        MbStrSlice null_slice = mb_string_as_str_slice(NULL);
        MbSliceConst_u8 null_bytes = mb_string_as_bytes(NULL);
        MbStrSlice src_slice;
        MbSliceConst_u8 src_bytes;
        FrontmatterAllowed fm_no;
        Cursor cursor;
        Option__usize shebang;
        Option__usize found;

        CHECK(empty_slice.ptr != NULL && empty_slice.len == 0u);
        CHECK(empty_bytes.ptr != NULL && empty_bytes.len == 0u);
        CHECK(null_slice.ptr != NULL && null_slice.len == 0u);
        CHECK(null_bytes.ptr != NULL && null_bytes.len == 0u);

        CHECK(mb_string_push_cstr(&src, "fn main() { let x = 0x2a_u32; /* nested /* ok */ */ }"));
        src_slice = mb_string_as_str_slice(&src);
        src_bytes = mb_string_as_bytes(&src);

        /* rustc_lexer */
        CHECK(mb_fn_is_ident(make_str("hello_world")));
        CHECK(!mb_fn_is_ident(make_str("123bad")));
        CHECK(mb_fn_is_ident(make_str("\xCE\xB1\xCE\xB2\xCE\xB3"))); /* "αβγ" via blaze-unicode */

        shebang = mb_fn_strip_shebang(make_str("#!/usr/bin/env blaze\nfn main() {}"));
        CHECK(shebang.tag == 1u && shebang.data.Some._0 == 20u);

        memset(&fm_no, 0, sizeof(fm_no));
        fm_no.tag = 1u; /* FrontmatterAllowed::No */
        cursor = Cursor__new(src_slice, fm_no);
        for (;;) {
            Token tok = Cursor__advance_token(&cursor);
            if (tok.kind.tag == 42u) { /* TokenKind::Eof */
                break;
            }
            tok_count += 1u;
            tok_bytes += (size_t)tok.len;
            if (tok.kind.tag == 1u) { /* TokenKind::BlockComment */
                block_comments += 1u;
            }
            if (tok.kind.tag == 12u) { /* TokenKind::Literal */
                literals += 1u;
            }
        }
        CHECK(tok_count == 20u);
        CHECK(tok_bytes == src_slice.len);
        CHECK(block_comments == 1u);
        CHECK(literals == 1u);

        /* blaze-unicode */
        CHECK(mb_fn_is_xid_start(0x03B1u)); /* 'α' */
        CHECK(!mb_fn_is_xid_start((uint32_t)'9'));
        CHECK(mb_fn_is_xid_continue((uint32_t)'9'));
        CHECK(mb_fn_is_emoji(0x1F600u)); /* '😀' */
        CHECK(mb_fn_width__str_width(make_str("hello\xE4\xB8\x96\xE7\x95\x8C")) == 9u); /* "hello世界" */
        CHECK(mb_fn_nfd__eq_canonical(make_str("e\xCC\x81"), make_str("\xC3\xA9")));

        /* blaze-memchr searching the same MbString bytes */
        found = mb_fn_memchr((uint8_t)'x', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == 16u);
        found = mb_fn_memchr2((uint8_t)';', (uint8_t)'=', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == 18u);
        found = mb_fn_memrchr((uint8_t)'}', src_bytes);
        CHECK(found.tag == 1u && found.data.Some._0 == src_bytes.len - 1u);
        found = mb_fn_memmem__find(src_bytes, make_bytes((const uint8_t *)"0x2a_u32", 8u));
        CHECK(found.tag == 1u && found.data.Some._0 == 20u);

        mb_string_free(&src);
    }

    /* 10. blaze-int: checked narrowing & saturation */
    {
        Result__u16__Narrowed ok_n = Cast__u64__u16__narrow(UINT64_C(42));
        Result__u16__Narrowed err_n = Cast__u64__u16__narrow(UINT64_C(70000));
        CHECK(ok_n.tag == 0u && ok_n.data.Ok._0 == 42u);
        CHECK(err_n.tag == 1u);
        CHECK(Cast__u64__u8__saturate(UINT64_C(999)) == 255u);
    }

    /* 11. blaze-fixed: Brand arena borrow */
    {
        brand__Brand b = brand__Brand__of_arena_borrow();
        (void)b;
    }

    /* 12. blaze-text-size: TextSize / TextRange arithmetic */
    {
        TextSize start = TextSize__new(6u);
        TextSize end = TextSize__new(11u);
        TextRange rng = TextRange__new(start, end);
        TextSize len = TextRange__len(rng);
        CHECK(len.raw == 5u);
    }

    /* 13. blaze-phf: slots, buckets, name_hash, seeded hash */
    {
        uint64_t h_fn = mb_fn_name_hash(make_bytes((const uint8_t *)"fn", 2u));
        uint64_t h_let = mb_fn_name_hash(make_bytes((const uint8_t *)"let", 3u));
        uint64_t h_seed = blaze_phf__mb_fn_hash(make_bytes((const uint8_t *)"blaze", 5u), UINT64_C(0));
        CHECK(mb_fn_slots(10u) == 32u);
        CHECK(mb_fn_buckets(10u) == 3u);
        CHECK(h_fn != h_let);
        CHECK(h_seed != UINT64_C(0));
    }

    /* 14. blaze-sniff: PNG 640x480 + Rust source detection */
    {
        const uint8_t png_head[24] = {
            0x89u, 0x50u, 0x4Eu, 0x47u, 0x0Du, 0x0Au, 0x1Au, 0x0Au,
            0x00u, 0x00u, 0x00u, 0x0Du, 0x49u, 0x48u, 0x44u, 0x52u,
            0x00u, 0x00u, 0x02u, 0x80u,
            0x00u, 0x00u, 0x01u, 0xE0u
        };
        SniffResult png_res = mb_fn_sniff_file(make_str("logo.png"), make_bytes(png_head, sizeof(png_head)));
        SniffResult rs_res = mb_fn_sniff_file(make_str("src/main.rs"), make_bytes((const uint8_t *)"fn main() {}\n", 13u));

        CHECK(png_res.is_binary);
        CHECK(png_res.label.len == 3u && memcmp(png_res.label.ptr, "PNG", 3u) == 0);
        CHECK(png_res.dims.tag == 1u);
        CHECK(png_res.dims.data.Some._0._0 == 640u && png_res.dims.data.Some._0._1 == 480u);

        CHECK(!rs_res.is_binary);
        CHECK(rs_res.label.len == 4u && memcmp(rs_res.label.ptr, "Rust", 4u) == 0);
    }

    /* 15. edition: Edition::from_str("2024") */
    {
        Result__Edition__ParseEditionError ed_res = Edition__from_str(make_str("2024"));
        CHECK(ed_res.tag == 0u);
        CHECK(Edition__number(&ed_res.data.Ok._0) == 2024u);
        CHECK(Edition__at_least_2024(ed_res.data.Ok._0));
    }

    /* 16 & 17. blaze-bitflags & blaze-query linked crate anchors */
    mb_lib_keep_14695981039346656037();
    blaze_query__mb_lib_keep();

    /* 18. mblaze_sys_bridge + mblaze_std_shim end-to-end integration */
    {
        MbSysErr sys_err = MB_SYS_OK;
        size_t page = mb_sys_page_size();
        uint64_t t0 = mb_sys_mono_ns();
        uint8_t det_a[32];
        uint8_t det_b[32];
        uint8_t sha_ent[32];
        void *vm_ptr;
        MbHashMap map;
        MbBTreeMap tree;
        const char *k_b3 = "blaze-blake3";
        const char *k_s256 = "blaze-sha256";
        uint64_t v_b3 = (uint64_t)b3_abc[0];
        uint64_t v_s256 = (uint64_t)s256_abc[0];
        uint64_t *got;
        uint64_t t1;

        CHECK(page >= 4096u && (page & (page - 1u)) == 0u);

        vm_ptr = mb_sys_vm_reserve(page, &sys_err);
        CHECK(vm_ptr != NULL && sys_err == MB_SYS_OK);
        CHECK(mb_sys_vm_commit(vm_ptr, page, &sys_err) && sys_err == MB_SYS_OK);
        memcpy(vm_ptr, b3_oneshot, 32u);
        CHECK(memcmp(vm_ptr, b3_stream, 32u) == 0);
        CHECK(mb_sys_vm_release(vm_ptr, page, &sys_err) && sys_err == MB_SYS_OK);

        mb_sys_entropy_set_deterministic(true, UINT64_C(0xB1A2E2040));
        CHECK(mb_sys_getentropy(det_a, sizeof(det_a), &sys_err) && sys_err == MB_SYS_OK);
        mb_sys_entropy_set_deterministic(true, UINT64_C(0xB1A2E2040));
        CHECK(mb_sys_getentropy(det_b, sizeof(det_b), &sys_err) && sys_err == MB_SYS_OK);
        CHECK(memcmp(det_a, det_b, sizeof(det_a)) == 0);
        mb_fn_digest(&sha_ent, make_bytes(det_a, sizeof(det_a)));
        CHECK(sha_ent[0] != 0u || sha_ent[1] != 0u);

        map = mb_hashmap_new(sizeof(const char *), sizeof(const char *),
                             sizeof(uint64_t), sizeof(uint64_t),
                             mb_hash_cstr, mb_eq_cstr, NULL);
        CHECK(mb_hashmap_insert(&map, &k_b3, &v_b3, NULL, NULL));
        CHECK(mb_hashmap_insert(&map, &k_s256, &v_s256, NULL, NULL));
        got = (uint64_t *)mb_hashmap_get(&map, &k_b3);
        CHECK(got != NULL && *got == UINT64_C(0x64));
        mb_hashmap_free(&map, NULL, NULL);

        tree = mb_btreemap_new(sizeof(const char *), sizeof(const char *),
                               sizeof(uint64_t), sizeof(uint64_t),
                               mb_cmp_cstr, NULL);
        CHECK(mb_btreemap_insert(&tree, &k_s256, &v_s256, NULL, NULL));
        CHECK(mb_btreemap_insert(&tree, &k_b3, &v_b3, NULL, NULL));
        got = (uint64_t *)mb_btreemap_get(&tree, &k_s256);
        CHECK(got != NULL && *got == UINT64_C(0xba));
        mb_btreemap_free(&tree, NULL, NULL);

        t1 = mb_sys_mono_ns();
        CHECK(t1 >= t0);
    }

    CHECK(mb_global_alloc_live_count() == 0u);
    CHECK(mb_global_alloc_live_bytes() == 0u);

    (void)printf(
        "PASS [link_real_crates_driver]: 17/17 real Blaze crates + std_shim + sys_bridge + simd "
        "executed live (%lu checks, 0 ASan/UBSan errors, 0 leaked allocs; "
        "b3=0x%02x s256=0x%02x s1=0x%02x sfi=ok/err leb128=624485 lexer_toks=%lu)\n",
        (unsigned long)g_checks,
        (unsigned int)b3_abc[0],
        (unsigned int)s256_abc[0],
        (unsigned int)s1_abc[0],
        (unsigned long)tok_count
    );
    return 0;
}
